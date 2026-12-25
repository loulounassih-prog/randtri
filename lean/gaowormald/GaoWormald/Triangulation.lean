import GaoWormald.Final

/-!
# Triangulations as maximal sets of non-crossing diagonals

The polygon `[a, b]` has the vertices `a, a + 1, ..., b`. A diagonal is a pair `(i, j)` with
`a ≤ i`, `i + 2 ≤ j ≤ b`, other than the side `(a, b)`. A triangulation is a maximal set of
pairwise non-crossing diagonals.

`tri t a` is the triangulation of `[a, a + numNodes t + 1]` coded by the tree `t`: the root is the
triangle `(a, v, b)` with `v = a + numNodes l + 1`. We prove that `t ↦ tri t 1` is a bijection from
the trees with `m` nodes onto the triangulations of `[1, m + 2]`, and that it carries `maxDeg`
to the maximum number of diagonals at a vertex.
-/

open Finset

namespace GW

/-! ## Diagonals -/

/-- `(i, j)` is a diagonal of the polygon `[a, b]`. -/
def IsDiag (a b : ℕ) (e : ℕ × ℕ) : Prop := a ≤ e.1 ∧ e.1 + 2 ≤ e.2 ∧ e.2 ≤ b ∧ e ≠ (a, b)

instance (a b : ℕ) (e : ℕ × ℕ) : Decidable (IsDiag a b e) := by unfold IsDiag; infer_instance

/-- Two diagonals cross. -/
def Cross (e f : ℕ × ℕ) : Prop :=
  (e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2) ∨ (f.1 < e.1 ∧ e.1 < f.2 ∧ f.2 < e.2)

lemma cross_comm {e f : ℕ × ℕ} : Cross e f ↔ Cross f e := by unfold Cross; tauto

/-- All the diagonals of `[a, b]`. -/
def diags (a b : ℕ) : Finset (ℕ × ℕ) := ((Icc a b) ×ˢ (Icc a b)).filter (IsDiag a b)

lemma mem_diags {a b : ℕ} {e : ℕ × ℕ} : e ∈ diags a b ↔ IsDiag a b e := by
  simp only [diags, mem_filter, mem_product, mem_Icc, IsDiag]
  constructor
  · rintro ⟨-, h⟩; exact h
  · intro h; exact ⟨⟨⟨h.1, by omega⟩, ⟨by omega, h.2.2.1⟩⟩, h⟩

/-- Triangulations of `[a, b]`: maximal sets of pairwise non-crossing diagonals. -/
def IsTri (a b : ℕ) (D : Finset (ℕ × ℕ)) : Prop :=
  (∀ e ∈ D, IsDiag a b e) ∧ (∀ e ∈ D, ∀ f ∈ D, ¬ Cross e f) ∧
    ∀ e, IsDiag a b e → e ∉ D → ∃ f ∈ D, Cross e f

/-- The triangulations of the polygon with vertices `1, ..., n`. -/
noncomputable def Tri (n : ℕ) : Finset (Finset (ℕ × ℕ)) := by
  classical exact (diags 1 n).powerset.filter (IsTri 1 n)

lemma mem_Tri {n : ℕ} {D : Finset (ℕ × ℕ)} : D ∈ Tri n ↔ IsTri 1 n D := by
  classical
  unfold Tri
  rw [mem_filter, mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨fun e he => mem_diags.2 (h.1 e he), h⟩⟩

/-- The number of diagonals at the vertex `v`. -/
def deg (D : Finset (ℕ × ℕ)) (v : ℕ) : ℕ := (D.filter fun e => e.1 = v ∨ e.2 = v).card

/-! ## The coding by trees -/

/-- The triangulation of `[a, a + numNodes t + 1]` coded by `t`. -/
def tri : BT → ℕ → Finset (ℕ × ℕ)
  | .nil, _ => ∅
  | .node _ l r, a =>
    ((if 1 ≤ l.numNodes then {(a, a + l.numNodes + 1)} else ∅) ∪
      (if 1 ≤ r.numNodes then {(a + l.numNodes + 1, a + l.numNodes + r.numNodes + 2)} else ∅)) ∪
      (tri l a ∪ tri r (a + l.numNodes + 1))

lemma mem_tri_node {u : Unit} {l r : BT} {a : ℕ} {e : ℕ × ℕ} :
    e ∈ tri (.node u l r) a ↔
      (1 ≤ l.numNodes ∧ e = (a, a + l.numNodes + 1)) ∨
      (1 ≤ r.numNodes ∧ e = (a + l.numNodes + 1, a + l.numNodes + r.numNodes + 2)) ∨
      e ∈ tri l a ∨ e ∈ tri r (a + l.numNodes + 1) := by
  simp only [tri, mem_union]
  constructor
  · rintro ((h | h) | h | h)
    · split_ifs at h with h1
      · exact Or.inl ⟨h1, mem_singleton.1 h⟩
      · simp at h
    · split_ifs at h with h1
      · exact Or.inr (Or.inl ⟨h1, mem_singleton.1 h⟩)
      · simp at h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (⟨h1, rfl⟩ | ⟨h1, rfl⟩ | h | h)
    · left; left; rw [if_pos h1]; exact mem_singleton_self _
    · left; right; rw [if_pos h1]; exact mem_singleton_self _
    · right; left; exact h
    · right; right; exact h

/-- The elements of `tri t a` are diagonals of its polygon. -/
lemma tri_diag (t : BT) (a : ℕ) : ∀ e ∈ tri t a, IsDiag a (a + t.numNodes + 1) e := by
  induction t generalizing a with
  | nil => simp [tri]
  | node u l r ihl ihr =>
    intro e he
    rw [mem_tri_node] at he
    simp only [BinaryTree.numNodes, IsDiag]
    rcases he with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | h | h
    · refine ⟨le_rfl, by omega, by omega, ?_⟩
      intro h; simp only [Prod.mk.injEq] at h; omega
    · refine ⟨by omega, by omega, by omega, ?_⟩
      intro h; simp only [Prod.mk.injEq] at h; omega
    · have := ihl a e h
      simp only [IsDiag] at this
      refine ⟨this.1, this.2.1, by omega, ?_⟩
      intro h'; rw [h'] at this; simp at this
    · have := ihr (a + l.numNodes + 1) e h
      simp only [IsDiag] at this
      refine ⟨by omega, this.2.1, by omega, ?_⟩
      intro h'; rw [h'] at this; simp at this

lemma tri_noncross (t : BT) (a : ℕ) : ∀ e ∈ tri t a, ∀ f ∈ tri t a, ¬ Cross e f := by
  induction t generalizing a with
  | nil => simp [tri]
  | node u l r ihl ihr =>
    set v := a + l.numNodes + 1
    have hl := tri_diag l a
    have hr := tri_diag r v
    -- every element lies on one side of `v`
    have side : ∀ e ∈ tri (.node u l r) a,
        (e = (a, v)) ∨ (e = (v, v + r.numNodes + 1)) ∨ (e ∈ tri l a) ∨ (e ∈ tri r v) := by
      intro e he
      rw [mem_tri_node] at he
      rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | h | h
      · left; rfl
      · right; left; simp only [v]; congr 1; ring
      · right; right; left; exact h
      · right; right; right; exact h
    intro e he f hf
    have hcl : ∀ g ∈ tri l a, a ≤ g.1 ∧ g.2 ≤ v ∧ g ≠ (a, v) := fun g hg => by
      have := hl g hg; simp only [IsDiag] at this; exact ⟨this.1, this.2.2.1, this.2.2.2⟩
    have hcr : ∀ g ∈ tri r v, v ≤ g.1 ∧ g.1 + 2 ≤ g.2 ∧ g.2 ≤ v + r.numNodes + 1 ∧
        g ≠ (v, v + r.numNodes + 1) := fun g hg => by
      have := hr g hg; simp only [IsDiag] at this; exact this
    have hcl' : ∀ g ∈ tri l a, g.1 + 2 ≤ g.2 := fun g hg => (hl g hg).2.1
    rcases side e he with rfl | rfl | h1 | h1 <;> rcases side f hf with rfl | rfl | h2 | h2 <;>
      simp only [Cross, not_or, not_and, not_lt]
    all_goals first
      | omega
      | (have := hcl _ h1; have := hcl' _ h1; omega)
      | (have := hcl _ h2; have := hcl' _ h2; omega)
      | (have := hcr _ h1; omega)
      | (have := hcr _ h2; omega)
      | (have := hcl _ h1; have := hcl' _ h1; have := hcr _ h2; omega)
      | (have := hcl _ h2; have := hcl' _ h2; have := hcr _ h1; omega)
      | (have h := ihl a _ h1 _ h2; simp only [Cross, not_or, not_and, not_lt] at h; exact h)
      | (have h := ihr v _ h1 _ h2; simp only [Cross, not_or, not_and, not_lt] at h; exact h)

lemma tri_max (t : BT) (a : ℕ) :
    ∀ e, IsDiag a (a + t.numNodes + 1) e → e ∉ tri t a → ∃ f ∈ tri t a, Cross e f := by
  induction t generalizing a with
  | nil => intro e he; simp only [IsDiag, BinaryTree.numNodes] at he; omega
  | node u l r ihl ihr =>
    intro e he hnot
    set v := a + l.numNodes + 1 with hv
    simp only [IsDiag, BinaryTree.numNodes] at he
    obtain ⟨c, d⟩ := e
    simp only at he
    obtain ⟨h1, h2, h3, h4⟩ := he
    rcases le_or_gt d v with hd | hd
    · -- inside `[a, v]`
      have hne : (c, d) ≠ (a, v) := by
        intro h
        simp only [Prod.mk.injEq] at h
        exact hnot (mem_tri_node.2 (Or.inl ⟨by omega, by rw [h.1, h.2]⟩))
      obtain ⟨f, hf, hcr⟩ := ihl a (c, d) ⟨h1, h2, by omega, hne⟩
        (fun h => hnot (mem_tri_node.2 (Or.inr (Or.inr (Or.inl h)))))
      exact ⟨f, mem_tri_node.2 (Or.inr (Or.inr (Or.inl hf))), hcr⟩
    rcases le_or_gt v c with hc | hc
    · -- inside `[v, b]`
      have hne : (c, d) ≠ (v, v + r.numNodes + 1) := by
        intro h
        simp only [Prod.mk.injEq] at h
        exact hnot (mem_tri_node.2 (Or.inr (Or.inl ⟨by omega, by
          rw [h.1, h.2]; simp only [hv]; congr 1; ring⟩)))
      obtain ⟨f, hf, hcr⟩ := ihr v (c, d) ⟨hc, h2, by omega, hne⟩
        (fun h => hnot (mem_tri_node.2 (Or.inr (Or.inr (Or.inr h)))))
      exact ⟨f, mem_tri_node.2 (Or.inr (Or.inr (Or.inr hf))), hcr⟩
    -- straddling `v`
    rcases lt_or_eq_of_le h1 with hca | hca
    · refine ⟨(a, v), mem_tri_node.2 (Or.inl ⟨by omega, rfl⟩), ?_⟩
      simp only [Cross]; right; omega
    · subst hca
      have hdb : d < a + l.numNodes + r.numNodes + 1 + 1 := by
        rcases lt_or_eq_of_le h3 with h | h
        · omega
        · exact absurd (by rw [h]) h4
      refine ⟨(v, a + l.numNodes + r.numNodes + 2),
        mem_tri_node.2 (Or.inr (Or.inl ⟨by omega, rfl⟩)), ?_⟩
      simp only [Cross]; left; omega

lemma tri_isTri (t : BT) (a : ℕ) : IsTri a (a + t.numNodes + 1) (tri t a) :=
  ⟨tri_diag t a, tri_noncross t a, tri_max t a⟩

/-- The diagonals of `tri (node l r) a` inside `[a, v]` are those of `tri l a`. -/
lemma tri_restrict_left (l r : BT) (a : ℕ) :
    (tri (.node () l r) a).filter (fun e => e.2 ≤ a + l.numNodes + 1 ∧
      e ≠ (a, a + l.numNodes + 1)) = tri l a := by
  ext e
  rw [mem_filter, mem_tri_node]
  constructor
  · rintro ⟨h | h | h | h, h2, h3⟩
    · exact absurd h.2 h3
    · rw [h.2] at h2; simp only at h2; omega
    · exact h
    · have := tri_diag r _ e h; simp only [IsDiag] at this; omega
  · intro h
    have := tri_diag l a e h
    simp only [IsDiag] at this
    exact ⟨Or.inr (Or.inr (Or.inl h)), this.2.2.1, this.2.2.2⟩

lemma tri_restrict_right (l r : BT) (a : ℕ) :
    (tri (.node () l r) a).filter (fun e => a + l.numNodes + 1 ≤ e.1 ∧
      e ≠ (a + l.numNodes + 1, a + l.numNodes + r.numNodes + 2)) = tri r (a + l.numNodes + 1) := by
  ext e
  rw [mem_filter, mem_tri_node]
  constructor
  · rintro ⟨h | h | h | h, h2, h3⟩
    · rw [h.2] at h2; simp only at h2; omega
    · exact absurd h.2 h3
    · have := tri_diag l a e h; simp only [IsDiag] at this; omega
    · exact h
  · intro h
    have := tri_diag r _ e h
    simp only [IsDiag] at this
    refine ⟨Or.inr (Or.inr (Or.inr h)), this.1, ?_⟩
    have h' := this.2.2.2
    intro he; apply h'; rw [he]; congr 1; ring

lemma tri_inj (t₁ t₂ : BT) (a : ℕ) (hn : t₁.numNodes = t₂.numNodes)
    (h : tri t₁ a = tri t₂ a) : t₁ = t₂ := by
  induction t₁ generalizing t₂ a with
  | nil => cases t₂ with
    | nil => rfl
    | node => simp at hn
  | node u l₁ r₁ ihl ihr =>
    cases t₂ with
    | nil => simp at hn
    | node u' l₂ r₂ =>
      cases u; cases u'
      simp only [BinaryTree.numNodes] at hn
      have hl : l₁.numNodes = l₂.numNodes := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have h1 : (a + l₁.numNodes + 1, a + l₁.numNodes + r₁.numNodes + 2) ∈ tri (.node () l₁ r₁) a :=
            mem_tri_node.2 (Or.inr (Or.inl ⟨by omega, rfl⟩))
          have h2 : (a, a + l₂.numNodes + 1) ∈ tri (.node () l₂ r₂) a :=
            mem_tri_node.2 (Or.inl ⟨by omega, rfl⟩)
          rw [h] at h1
          exact tri_noncross _ a _ h1 _ h2 (by simp only [Cross]; right; omega)
        · have h1 : (a + l₂.numNodes + 1, a + l₂.numNodes + r₂.numNodes + 2) ∈
              tri (.node () l₂ r₂) a := mem_tri_node.2 (Or.inr (Or.inl ⟨by omega, rfl⟩))
          have h2 : (a, a + l₁.numNodes + 1) ∈ tri (.node () l₁ r₁) a :=
            mem_tri_node.2 (Or.inl ⟨by omega, rfl⟩)
          rw [h] at h2
          exact tri_noncross _ a _ h1 _ h2 (by simp only [Cross]; right; omega)
      have hr : r₁.numNodes = r₂.numNodes := by omega
      have hL : tri l₁ a = tri l₂ a := by
        rw [← tri_restrict_left l₁ r₁ a, ← tri_restrict_left l₂ r₂ a, h, hl]
      have hR : tri r₁ (a + l₁.numNodes + 1) = tri r₂ (a + l₁.numNodes + 1) := by
        have e1 := tri_restrict_right l₁ r₁ a
        have e2 := tri_restrict_right l₂ r₂ a
        rw [← hl, ← hr] at e2
        rw [← e1, ← e2, h]
      rw [ihl l₂ a hl hL, ihr r₂ _ hr hR]

/-- Every triangulation is coded by a tree. -/
lemma tri_surj (m : ℕ) : ∀ a D, IsTri a (a + m + 1) D → ∃ t ∈ trees m, tri t a = D := by
  classical
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro a D hD
  obtain ⟨hdiag, hnc, hmax⟩ := hD
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨.nil, by simp [trees, BinaryTree.treesOfNumNodesEq_zero], ?_⟩
    simp only [tri]
    symm
    rw [eq_empty_iff_forall_notMem]
    intro e he
    have := hdiag e he
    simp only [IsDiag] at this
    omega
  -- the apex `v` of the triangle on the side `(a, b)`
  have hS : ((Icc (a + 1) (a + m)).filter (fun w => w = a + 1 ∨ (a, w) ∈ D)).Nonempty :=
    ⟨a + 1, mem_filter.2 ⟨mem_Icc.2 ⟨le_rfl, by omega⟩, Or.inl rfl⟩⟩
  obtain ⟨v, hvdef⟩ : ∃ v, v = ((Icc (a + 1) (a + m)).filter
      (fun w => w = a + 1 ∨ (a, w) ∈ D)).max' hS := ⟨_, rfl⟩
  have hvS := ((Icc (a + 1) (a + m)).filter (fun w => w = a + 1 ∨ (a, w) ∈ D)).max'_mem hS
  rw [← hvdef, mem_filter, mem_Icc] at hvS
  obtain ⟨⟨hv1, hv2⟩, hv3⟩ := hvS
  have hvmax : ∀ w, (a, w) ∈ D → w ≤ v := by
    intro w hw
    have hd := hdiag _ hw
    simp only [IsDiag] at hd
    rw [hvdef]
    apply Finset.le_max'
    rw [mem_filter, mem_Icc]
    refine ⟨⟨by omega, ?_⟩, Or.inr hw⟩
    have : w ≠ a + m + 1 := fun h => hd.2.2.2 (by rw [h])
    omega
  -- no diagonal straddles `v`
  have hstr : ∀ e ∈ D, e.2 ≤ v ∨ v ≤ e.1 := by
    rintro ⟨c, d⟩ he
    by_contra hcon
    simp only [not_or, not_le] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hde := hdiag _ he
    simp only [IsDiag] at hde
    rcases lt_or_eq_of_le hde.1 with hlt | heq
    · have hav : (a, v) ∈ D := by
        rcases hv3 with h | h
        · omega
        · exact h
      exact hnc _ he (a, v) hav (by simp only [Cross]; right; omega)
    · subst heq
      have := hvmax d he
      omega
  have hvb : v + 2 ≤ a + m + 1 → (v, a + m + 1) ∈ D := by
    intro h
    by_contra hn
    obtain ⟨f, hf, hcr⟩ := hmax (v, a + m + 1) ⟨by omega, h, le_rfl, by
      intro h'; simp only [Prod.mk.injEq] at h'; omega⟩ hn
    have hfd := hdiag f hf
    simp only [IsDiag] at hfd
    have := hstr f hf
    simp only [Cross] at hcr
    omega
  have hav : a + 2 ≤ v → (a, v) ∈ D := by
    intro h
    rcases hv3 with h' | h'
    · omega
    · exact h'
  -- the two sub-triangulations
  set Dl := D.filter (fun e => e.2 ≤ v ∧ e ≠ (a, v)) with hDl
  set Dr := D.filter (fun e => v ≤ e.1 ∧ e ≠ (v, a + m + 1)) with hDr
  have hTl : IsTri a v Dl := by
    refine ⟨fun e he => ?_, fun e he f hf => hnc e (mem_filter.1 he).1 f (mem_filter.1 hf).1,
      fun e he hn => ?_⟩
    · rw [mem_filter] at he
      have := hdiag e he.1
      simp only [IsDiag] at this ⊢
      exact ⟨this.1, this.2.1, he.2.1, he.2.2⟩
    · simp only [IsDiag] at he
      have heD : e ∉ D := fun h => hn (mem_filter.2 ⟨h, he.2.2.1, he.2.2.2⟩)
      obtain ⟨f, hf, hcr⟩ := hmax e ⟨he.1, he.2.1, by omega, by
        intro h'; rw [h'] at he; simp only at he; omega⟩ heD
      refine ⟨f, mem_filter.2 ⟨hf, ?_, ?_⟩, hcr⟩
      · have := hstr f hf
        simp only [Cross] at hcr
        omega
      · intro h'; rw [h'] at hcr; simp only [Cross] at hcr; omega
  have hTr : IsTri v (a + m + 1) Dr := by
    refine ⟨fun e he => ?_, fun e he f hf => hnc e (mem_filter.1 he).1 f (mem_filter.1 hf).1,
      fun e he hn => ?_⟩
    · rw [mem_filter] at he
      have := hdiag e he.1
      simp only [IsDiag] at this ⊢
      exact ⟨he.2.1, this.2.1, this.2.2.1, he.2.2⟩
    · simp only [IsDiag] at he
      have heD : e ∉ D := fun h => hn (mem_filter.2 ⟨h, he.1, he.2.2.2⟩)
      obtain ⟨f, hf, hcr⟩ := hmax e ⟨by omega, he.2.1, he.2.2.1, by
        intro h'; rw [h'] at he; simp only at he; omega⟩ heD
      refine ⟨f, mem_filter.2 ⟨hf, ?_, ?_⟩, hcr⟩
      · have := hstr f hf
        have hfd := hdiag f hf
        simp only [IsDiag] at hfd
        simp only [Cross] at hcr
        omega
      · intro h'; rw [h'] at hcr; simp only [Cross] at hcr; omega
  obtain ⟨tl, htl, htlD⟩ := ih (v - a - 1) (by omega) a Dl (by
    rw [show a + (v - a - 1) + 1 = v by omega]; exact hTl)
  obtain ⟨tr, htr, htrD⟩ := ih (a + m - v) (by omega) v Dr (by
    rw [show v + (a + m - v) + 1 = a + m + 1 by omega]; exact hTr)
  rw [mem_trees] at htl htr
  refine ⟨.node () tl tr, by rw [mem_trees]; simp only [BinaryTree.numNodes]; omega, ?_⟩
  ext ⟨c, d⟩
  rw [mem_tri_node, htl, htr, show a + (v - a - 1) + 1 = v by omega,
    show a + (v - a - 1) + (a + m - v) + 2 = a + m + 1 by omega]
  rw [← htl, htlD, htrD]
  constructor
  · rintro (⟨h1, h⟩ | ⟨h1, h⟩ | h | h)
    · rw [h]; exact hav (by omega)
    · rw [h]; exact hvb (by omega)
    · exact (mem_filter.1 h).1
    · exact (mem_filter.1 h).1
  · intro he
    have hde := hdiag _ he
    simp only [IsDiag] at hde
    rcases hstr _ he with h | h
    · by_cases hcd : (c, d) = (a, v)
      · left; simp only [Prod.mk.injEq] at hcd; exact ⟨by omega, by rw [hcd.1, hcd.2]⟩
      · right; right; left; exact mem_filter.2 ⟨he, h, hcd⟩
    · by_cases hcd : (c, d) = (v, a + m + 1)
      · right; left; simp only [Prod.mk.injEq] at hcd; exact ⟨by omega, by rw [hcd.1, hcd.2]⟩
      · right; right; right; exact mem_filter.2 ⟨he, h, hcd⟩

/-! ## Degrees -/

lemma deg_union {A B : Finset (ℕ × ℕ)} (h : Disjoint A B) (w : ℕ) :
    deg (A ∪ B) w = deg A w + deg B w := by
  unfold deg
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h)]

lemma deg_ite_singleton (P : Prop) [Decidable P] (e : ℕ × ℕ) (w : ℕ) :
    deg (if P then {e} else ∅) w = if P ∧ (e.1 = w ∨ e.2 = w) then 1 else 0 := by
  unfold deg
  split_ifs with h1 h2 h2
  · rw [filter_singleton, if_pos h2.2, card_singleton]
  · rw [filter_singleton, if_neg (fun h => h2 ⟨h1, h⟩), card_empty]
  · exact absurd h2.1 h1
  · simp

lemma deg_eq_zero_of {D : Finset (ℕ × ℕ)} {w : ℕ} (h : ∀ e ∈ D, e.1 ≠ w ∧ e.2 ≠ w) : deg D w = 0 := by
  unfold deg
  rw [card_eq_zero, filter_eq_empty_iff]
  intro e he h'
  rcases h' with h' | h'
  · exact (h e he).1 h'
  · exact (h e he).2 h'

lemma deg_tri_node (l r : BT) (a w : ℕ) :
    deg (tri (.node () l r) a) w =
      (if 1 ≤ l.numNodes ∧ (a = w ∨ a + l.numNodes + 1 = w) then 1 else 0) +
      (if 1 ≤ r.numNodes ∧ (a + l.numNodes + 1 = w ∨ a + l.numNodes + r.numNodes + 2 = w)
        then 1 else 0) +
      deg (tri l a) w + deg (tri r (a + l.numNodes + 1)) w := by
  have hl := tri_diag l a
  have hr := tri_diag r (a + l.numNodes + 1)
  have d1 : Disjoint (if 1 ≤ l.numNodes then {(a, a + l.numNodes + 1)} else ∅)
      (if 1 ≤ r.numNodes then {(a + l.numNodes + 1, a + l.numNodes + r.numNodes + 2)}
        else (∅ : Finset (ℕ × ℕ))) := by
    split_ifs <;> simp [Prod.ext_iff] <;> omega
  have d2 : Disjoint ((if 1 ≤ l.numNodes then {(a, a + l.numNodes + 1)} else ∅) ∪
      (if 1 ≤ r.numNodes then {(a + l.numNodes + 1, a + l.numNodes + r.numNodes + 2)}
        else (∅ : Finset (ℕ × ℕ)))) (tri l a ∪ tri r (a + l.numNodes + 1)) := by
    rw [disjoint_left]
    intro e he he'
    rw [mem_union] at he he'
    rcases he with he | he <;> split_ifs at he <;> simp only [mem_singleton, notMem_empty] at he
    all_goals first
      | exact he
      | (subst he
         rcases he' with h | h
         · have := hl _ h; simp [IsDiag] at this <;> omega
         · have := hr _ h; simp [IsDiag] at this <;> omega)
  have d3 : Disjoint (tri l a) (tri r (a + l.numNodes + 1)) := by
    rw [disjoint_left]
    intro e he he'
    have := hl e he; have := hr e he'
    simp only [IsDiag] at *
    omega
  show deg (((if 1 ≤ l.numNodes then {(a, a + l.numNodes + 1)} else ∅) ∪
      (if 1 ≤ r.numNodes then {(a + l.numNodes + 1, a + l.numNodes + r.numNodes + 2)} else ∅)) ∪
      (tri l a ∪ tri r (a + l.numNodes + 1))) w = _
  rw [deg_union d2, deg_union d1, deg_union d3, deg_ite_singleton, deg_ite_singleton]
  ring

lemma deg_tri_out_left (t : BT) (a w : ℕ) (h : a + t.numNodes + 1 < w) : deg (tri t a) w = 0 :=
  deg_eq_zero_of fun e he => by
    have := tri_diag t a e he; simp only [IsDiag] at this; omega

lemma deg_tri_out_right (t : BT) (a w : ℕ) (h : w < a) : deg (tri t a) w = 0 :=
  deg_eq_zero_of fun e he => by
    have := tri_diag t a e he; simp only [IsDiag] at this; omega

lemma leftSpine_pos (t : BT) : 0 < leftSpine t ↔ 0 < t.numNodes := by
  cases t <;> simp [leftSpine, BinaryTree.numNodes]

lemma rightSpine_pos (t : BT) : 0 < rightSpine t ↔ 0 < t.numNodes := by
  cases t <;> simp [rightSpine, BinaryTree.numNodes]

/-- The vertex `a` (vertex `1` of the polygon when `a = 1`) has degree `leftSpine t - 1`. -/
lemma deg_tri_first (t : BT) (a : ℕ) : deg (tri t a) a = leftSpine t - 1 := by
  induction t generalizing a with
  | nil => simp [tri, deg]
  | node u l r ihl _ =>
    cases u
    rw [deg_tri_node, ihl, deg_tri_out_right r _ a (by omega), leftSpine_node]
    have := leftSpine_pos l
    split_ifs <;> omega

/-- The last vertex has degree `rightSpine t - 1`. -/
lemma deg_tri_last (t : BT) (a : ℕ) : deg (tri t a) (a + t.numNodes + 1) = rightSpine t - 1 := by
  induction t generalizing a with
  | nil => simp [tri, deg]
  | node u l r _ ihr =>
    cases u
    have e : (BinaryTree.node () l r).numNodes = l.numNodes + r.numNodes + 1 := rfl
    rw [e, show a + (l.numNodes + r.numNodes + 1) + 1 = a + l.numNodes + 1 + r.numNodes + 1 by ring,
      deg_tri_node, deg_tri_out_left l a _ (by omega), ihr, rightSpine_node]
    have := rightSpine_pos r
    split_ifs <;> omega

/-- The vertex `a + p + 1` has degree `degAt t p`. -/
lemma deg_tri_mid (t : BT) (a p : ℕ) (hp : p < t.numNodes) :
    deg (tri t a) (a + p + 1) = degAt t p := by
  induction t generalizing a p with
  | nil => simp at hp
  | node u l r ihl ihr =>
    cases u
    have hp' : p < l.numNodes + r.numNodes + 1 := hp
    rw [deg_tri_node]
    rcases lt_trichotomy p l.numNodes with h | rfl | h
    · have key : degAt (.node () l r) p = degAt l p := by
        simp only [degAt, pairAt, fringeAt_node_lt h]
      rw [key, ← ihl a p h, deg_tri_out_right r _ _ (by omega)]
      split_ifs <;> omega
    · have key : degAt (.node () l r) l.numNodes = rightSpine l + leftSpine r := by
        simp only [degAt, pairAt, fringeAt_node_eq, rootPair]
      rw [key, deg_tri_last l a, deg_tri_first r]
      have := rightSpine_pos l
      have := leftSpine_pos r
      split_ifs <;> omega
    · have key : degAt (.node () l r) p = degAt r (p - l.numNodes - 1) := by
        simp only [degAt, pairAt, fringeAt_node_gt h]
      rw [key, ← ihr (a + l.numNodes + 1) (p - l.numNodes - 1) (by omega),
        show a + l.numNodes + 1 + (p - l.numNodes - 1) + 1 = a + p + 1 by omega,
        deg_tri_out_left l a _ (by omega)]
      split_ifs <;> omega

/-! ## The bijection and the theorem for triangulations -/

lemma tri_mem_Tri {t : BT} {m : ℕ} (ht : t ∈ trees m) : tri t 1 ∈ Tri (m + 2) := by
  rw [mem_Tri]
  have := tri_isTri t 1
  rw [mem_trees.1 ht, show 1 + m + 1 = m + 2 by ring] at this
  exact this

lemma tri_injOn (m : ℕ) : Set.InjOn (fun t => tri t 1) (trees m : Set BT) := by
  intro t₁ h₁ t₂ h₂ h
  exact tri_inj t₁ t₂ 1 (by rw [mem_trees.1 (mem_coe.1 h₁), mem_trees.1 (mem_coe.1 h₂)]) h

/-- Every triangulation of the `(m + 2)`-gon is `tri t 1` for a tree `t` with `m` nodes. -/
lemma Tri_eq_image (m : ℕ) : Tri (m + 2) = (trees m).image (fun t => tri t 1) := by
  ext D
  rw [mem_image]
  constructor
  · intro hD
    rw [mem_Tri] at hD
    exact tri_surj m 1 D (by rw [show 1 + m + 1 = m + 2 by ring]; exact hD)
  · rintro ⟨t, ht, rfl⟩
    exact tri_mem_Tri ht

/-- The `(m + 2)`-gon has `catalan m` triangulations. -/
theorem card_Tri (m : ℕ) : (Tri (m + 2)).card = catalan m := by
  rw [Tri_eq_image, card_image_of_injOn (tri_injOn m), card_trees]

/-- The maximum number of diagonals at a vertex of a triangulation of `[1, n]`. -/
def maxDegTri (n : ℕ) (D : Finset (ℕ × ℕ)) : ℕ := (Icc 1 n).sup (deg D)

lemma maxDegTri_tri_lt_iff (t : BT) (k : ℕ) :
    maxDegTri (t.numNodes + 2) (tri t 1) < k ↔ maxDeg t < k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rw [maxDegTri, Finset.sup_lt_iff (by simpa using hk), maxDeg_lt_iff]
  have hf := deg_tri_first t 1
  have hl := deg_tri_last t 1
  rw [show 1 + t.numNodes + 1 = t.numNodes + 2 by ring] at hl
  constructor
  · intro h
    refine ⟨?_, ?_, fun p hp => ?_⟩
    · rw [← hf]; exact h 1 (mem_Icc.2 ⟨le_rfl, by omega⟩)
    · rw [← hl]; exact h _ (mem_Icc.2 ⟨by omega, le_rfl⟩)
    · rw [← deg_tri_mid t 1 p hp]; exact h _ (mem_Icc.2 ⟨by omega, by omega⟩)
  · rintro ⟨h1, h2, h3⟩ v hv
    rw [mem_Icc] at hv
    rcases Nat.lt_or_ge v 2 with hv2 | hv2
    · rw [show v = 1 by omega, hf]; exact h1
    · rcases Nat.lt_or_ge v (t.numNodes + 2) with hv3 | hv3
      · rw [show v = 1 + (v - 2) + 1 by omega, deg_tri_mid t 1 (v - 2) (by omega)]
        exact h3 _ (by omega)
      · rw [show v = t.numNodes + 2 by omega, hl]; exact h2

lemma card_Tri_filter (m k : ℕ) :
    ((Tri (m + 2)).filter (fun D => maxDegTri (m + 2) D < k)).card =
      ((trees m).filter (fun t => maxDeg t < k)).card := by
  rw [Tri_eq_image, filter_image]
  rw [card_image_of_injOn ((tri_injOn m).mono (by simp only [coe_filter]; intro t ht; exact ht.1))]
  congr 1
  ext t
  simp only [mem_filter, Function.comp]
  constructor
  · rintro ⟨ht, h⟩
    refine ⟨ht, ?_⟩
    rw [← mem_trees.1 ht] at h
    exact (maxDegTri_tri_lt_iff t k).1 h
  · rintro ⟨ht, h⟩
    refine ⟨ht, ?_⟩
    rw [← mem_trees.1 ht]
    exact (maxDegTri_tri_lt_iff t k).2 h

/-- **Gao–Wormald for triangulations.** For a uniform triangulation of the convex `n`-gon,
the probability that no vertex carries `k` diagonals or more is `(1 - q k) ^ n + o(1)`,
uniformly in `k`, with `q k = (k + 2) / 2 ^ (k + 1)`. -/
theorem gao_wormald_tri : ∀ ε > 0, ∃ N0 : ℕ, ∀ n ≥ N0, ∀ k : ℕ,
    |(((Tri n).filter (fun D => maxDegTri n D < k)).card : ℝ) / (Tri n).card - (1 - q k) ^ n|
      < ε := by
  intro ε hε
  obtain ⟨N0, hN0⟩ := gao_wormald ε hε
  refine ⟨N0 + 2, fun n hn k => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have := hN0 m (by omega) k
  rw [card_Tri_filter, card_Tri]
  exact this

end GW
