import GaoWormald.Basic

/-!
# Grafting and contracting fringe subtrees

`graft t a θ` replaces the leaf of index `a` of `t` by the tree `θ`. Every tree whose fringe
subtree at a given position is `θ` is obtained this way, in exactly one way. This gives the
exact number of trees with prescribed, pairwise separated, fringe subtrees
(Lemma 3.2 (i) of the paper).
-/

open Finset

namespace GW

/-- Replace the leaf of index `a` (in-order, 0-based) by `θ`. -/
def graft : BT → ℕ → BT → BT
  | .nil, _, θ => θ
  | .node u l r, a, θ =>
    if a ≤ l.numNodes then .node u (graft l a θ) r
    else .node u l (graft r (a - l.numNodes - 1) θ)

lemma numNodes_graft (t : BT) (a : ℕ) (θ : BT) (ha : a ≤ t.numNodes) :
    (graft t a θ).numNodes = t.numNodes + θ.numNodes := by
  induction t generalizing a with
  | nil => simp [graft]
  | node u l r ihl ihr =>
    simp only [graft]
    split_ifs with h
    · simp [ihl a h]; omega
    · simp only [BinaryTree.numNodes] at ha ⊢
      rw [ihr _ (by omega)]; omega

lemma fringeAt_graft (t : BT) (a : ℕ) (A B : BT) (ha : a ≤ t.numNodes) :
    fringeAt (graft t a (.node () A B)) (a + A.numNodes) = .node () A B := by
  induction t generalizing a with
  | nil =>
    simp only [BinaryTree.numNodes, Nat.le_zero] at ha
    subst ha
    simp [graft, fringeAt]
  | node u l r ihl ihr =>
    simp only [graft]
    split_ifs with h
    · have hlt : a + A.numNodes < (graft l a (.node () A B)).numNodes := by
        rw [numNodes_graft _ _ _ h]; simp; omega
      simp only [fringeAt, if_pos hlt]
      exact ihl a h
    · simp only [BinaryTree.numNodes] at ha
      have h1 : ¬ a + A.numNodes < l.numNodes := by omega
      have h2 : ¬ a + A.numNodes = l.numNodes := by omega
      simp only [fringeAt, if_neg h1, if_neg h2]
      have : a + A.numNodes - l.numNodes - 1 = (a - l.numNodes - 1) + A.numNodes := by omega
      rw [this]
      exact ihr _ (by omega)

lemma fringeAt_ne_nil_lt {t : BT} {p : ℕ} (h : fringeAt t p ≠ .nil) : p < t.numNodes := by
  induction t generalizing p with
  | nil => simp [fringeAt] at h
  | node u l r ihl ihr =>
    simp only [fringeAt] at h
    simp only [BinaryTree.numNodes]
    split_ifs at h with h1 h2
    · omega
    · omega
    · have := ihr h; omega

/-- Contraction: a tree with fringe subtree `θ` at position `p` is a graft. -/
lemma exists_graft {t : BT} {p : ℕ} {A B : BT} (h : fringeAt t p = .node () A B) :
    A.numNodes ≤ p ∧ ∃ t', t'.numNodes + (A.numNodes + B.numNodes + 1) = t.numNodes ∧
      p - A.numNodes ≤ t'.numNodes ∧ t = graft t' (p - A.numNodes) (.node () A B) := by
  induction t generalizing p with
  | nil => simp [fringeAt] at h
  | node u l r ihl ihr =>
    simp only [fringeAt] at h
    split_ifs at h with h1 h2
    · obtain ⟨hA, t', hn, ha, rfl⟩ := ihl h
      refine ⟨hA, .node u t' r, by simp; omega, by simp; omega, ?_⟩
      simp only [graft]
      rw [if_pos (show p - A.numNodes ≤ t'.numNodes from ha)]
    · subst h2
      cases u
      simp only [BinaryTree.node.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨le_rfl, .nil, by simp, by simp, by simp [graft]⟩
    · obtain ⟨hA, t', hn, ha, hr⟩ := ihr h
      refine ⟨by omega, .node u l t', by simp; omega, by simp; omega, ?_⟩
      have hp : ¬ p - A.numNodes ≤ l.numNodes := by omega
      simp only [graft, if_neg hp, hr]
      congr 2
      omega

lemma graft_inj {t₁ t₂ : BT} {a : ℕ} {θ : BT} (hn : t₁.numNodes = t₂.numNodes)
    (h₁ : a ≤ t₁.numNodes) (h : graft t₁ a θ = graft t₂ a θ) : t₁ = t₂ := by
  induction t₁ generalizing t₂ a with
  | nil =>
    cases t₂ with
    | nil => rfl
    | node => simp at hn
  | node u l r ihl ihr =>
    cases t₂ with
    | nil => simp at hn
    | node u' l' r' =>
      cases u; cases u'
      simp only [BinaryTree.numNodes] at hn h₁
      simp only [graft] at h
      split_ifs at h with ha ha' ha''
      · simp only [BinaryTree.node.injEq, true_and] at h
        obtain ⟨hl, rfl⟩ := h
        have := congrArg BinaryTree.numNodes hl
        rw [numNodes_graft _ _ _ ha, numNodes_graft _ _ _ ha'] at this
        rw [ihl (by omega) ha hl]
      · simp only [BinaryTree.node.injEq, true_and] at h
        have := congrArg BinaryTree.numNodes h.1
        rw [numNodes_graft _ _ _ ha] at this
        omega
      · simp only [BinaryTree.node.injEq, true_and] at h
        have := congrArg BinaryTree.numNodes h.1
        rw [numNodes_graft _ _ _ ha''] at this
        omega
      · simp only [BinaryTree.node.injEq, true_and] at h
        obtain ⟨rfl, hr⟩ := h
        rw [ihr (by omega) (by omega) hr]

/-- Grafting does not change the fringe subtrees that lie entirely to the left. -/
lemma fringeAt_graft_left (t : BT) (a q : ℕ) (θ C D : BT) (ha : a ≤ t.numNodes)
    (hq : q + D.numNodes + 1 < a) :
    fringeAt (graft t a θ) q = .node () C D ↔ fringeAt t q = .node () C D := by
  induction t generalizing a q with
  | nil => simp at ha; omega
  | node u l r ihl ihr =>
    simp only [BinaryTree.numNodes] at ha
    simp only [graft]
    split_ifs with h
    · -- the graft is in the left subtree
      have hn := numNodes_graft l a θ h
      simp only [fringeAt]
      by_cases h1 : q < l.numNodes
      · have h1' : q < (graft l a θ).numNodes := by omega
        rw [if_pos h1', if_pos h1]
        exact ihl a q h hq
      · exfalso
        -- the fringe at q would contain the leaf a; impossible
        omega
    · simp only [fringeAt]
      split_ifs with h1 h2
      · rfl
      · subst h2
        cases u
        simp only [BinaryTree.node.injEq, true_and]
        constructor
        · rintro ⟨rfl, hD⟩
          have := congrArg BinaryTree.numNodes hD
          rw [numNodes_graft _ _ _ (by omega)] at this
          omega
        · rintro ⟨rfl, rfl⟩
          omega
      · exact ihr _ _ (by omega) (by omega)

/-! ## Counting trees with prescribed fringe subtrees -/

/-- Contracting the fringe subtree `θ = node A B` at position `p`: the trees with this fringe
subtree and an event `E` that is invariant under the graft are counted by the contracted trees. -/
lemma card_fringeAt_and (m p : ℕ) (A B : BT) (E : BT → Prop) [DecidablePred E]
    (hA : A.numNodes ≤ p) (hB : p + B.numNodes < m)
    (hE : ∀ t', t'.numNodes = m - (A.numNodes + B.numNodes + 1) →
      (E (graft t' (p - A.numNodes) (.node () A B)) ↔ E t')) :
    ((trees m).filter fun t => fringeAt t p = .node () A B ∧ E t).card =
      ((trees (m - (A.numNodes + B.numNodes + 1))).filter E).card := by
  set j := A.numNodes + B.numNodes + 1
  set a := p - A.numNodes
  have himg : (trees m).filter (fun t => fringeAt t p = .node () A B ∧ E t) =
      ((trees (m - j)).filter E).image fun t' => graft t' a (.node () A B) := by
    ext t
    simp only [mem_filter, mem_trees, mem_image]
    constructor
    · rintro ⟨hm, h, hEt⟩
      obtain ⟨-, t', hn, ha, rfl⟩ := exists_graft h
      exact ⟨t', ⟨by omega, (hE t' (by omega)).1 hEt⟩, rfl⟩
    · rintro ⟨t', ⟨ht', hEt'⟩, rfl⟩
      refine ⟨?_, ?_, (hE t' ht').2 hEt'⟩
      · rw [numNodes_graft _ _ _ (by omega)]; simp [j] at ht' ⊢; omega
      · have := fringeAt_graft t' a A B (by omega)
        rwa [show a + A.numNodes = p by omega] at this
  rw [himg, card_image_of_injOn]
  intro t₁ h₁ t₂ h₂ h
  simp only [coe_filter, mem_trees, Set.mem_setOf_eq] at h₁ h₂
  exact graft_inj (h₁.1.trans h₂.1.symm) (by omega) h

/-- The trees with `m` nodes and fringe subtree `θ = node A B` at position `p`. -/
lemma card_fringeAt_eq (m p : ℕ) (A B : BT) (hA : A.numNodes ≤ p)
    (hB : p + B.numNodes < m) :
    ((trees m).filter fun t => fringeAt t p = .node () A B).card =
      catalan (m - (A.numNodes + B.numNodes + 1)) := by
  have := card_fringeAt_and m p A B (fun _ => True) hA hB (fun _ _ => Iff.rfl)
  simp only [and_true, filter_true_of_mem (fun _ _ => trivial)] at this
  rw [this, card_trees]

/-- The number of nodes of the pocket `node A B`. -/
abbrev pocketSize (A B : BT) : ℕ := A.numNodes + B.numNodes + 1

/-- **Lemma 3.2 (i).** The trees with `m` nodes and prescribed, pairwise separated, fringe
subtrees `node (A q) (B q)` at the positions `q ∈ P`. -/
lemma card_fringeAt_family (m : ℕ) (P : Finset ℕ) (A B : ℕ → BT)
    (hA : ∀ q ∈ P, (A q).numNodes ≤ q)
    (hB : ∀ q ∈ P, q + (B q).numNodes < m)
    (hsep : ∀ q ∈ P, ∀ q' ∈ P, q < q' → q + (B q).numNodes + 1 < q' - (A q').numNodes) :
    ((trees m).filter fun t => ∀ q ∈ P, fringeAt t q = .node () (A q) (B q)).card =
      catalan (m - ∑ q ∈ P, pocketSize (A q) (B q)) := by
  induction P using Finset.induction_on_max generalizing m with
  | empty => simp [card_trees]
  | insert x s hlt ih =>
    have hxs : x ∉ s := fun hx => lt_irrefl x (hlt x hx)
    have hA' : ∀ q ∈ s, (A q).numNodes ≤ q := fun q hq => hA q (mem_insert_of_mem hq)
    have hxA := hA x (mem_insert_self x s)
    have hxB := hB x (mem_insert_self x s)
    have hsep' : ∀ q ∈ s, q + (B q).numNodes + 1 < x - (A x).numNodes :=
      fun q hq => hsep q (mem_insert_of_mem hq) x (mem_insert_self x s) (hlt q hq)
    have heq : ((trees m).filter fun t => ∀ q ∈ insert x s,
        fringeAt t q = .node () (A q) (B q)) =
        (trees m).filter fun t => fringeAt t x = .node () (A x) (B x) ∧
          ∀ q ∈ s, fringeAt t q = .node () (A q) (B q) := by
      ext t; simp
    rw [heq, card_fringeAt_and m x (A x) (B x) _ hxA hxB, sum_insert hxs,
      ih (m - pocketSize (A x) (B x)) hA']
    · congr 1; omega
    · intro q hq; have := hsep' q hq; simp only [pocketSize]; omega
    · intro q hq q' hq' h
      exact hsep q (mem_insert_of_mem hq) q' (mem_insert_of_mem hq') h
    · intro t' ht'
      refine forall₂_congr fun q hq => ?_
      exact fringeAt_graft_left t' _ q _ _ _ (by omega) (hsep' q hq)

end GW
