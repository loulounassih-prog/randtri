import GaoWormald.Pockets
import GaoWormald.Graft

/-!
# Fringe subtrees: shape, laminarity, and one-position probabilities

* The fringe subtree at position `p` of `t` spans the positions `[p - |A|, p + |B|]` when it is
  `node A B`; a fringe subtree of a fringe subtree is a fringe subtree (`fringeAt_fringeAt`);
  two fringe subtrees are nested or separated by a gap (`laminar`, Lemma D4).
* `P_m(E(fringe at p)) ≤ Σ_j w_E(j) ζ(m - j) / ζ m`, where `w_E(j)` is the weight of the trees with
  `j` nodes satisfying `E`, and the expected number of positions where `E` holds.
* Consequences: the probability that a given vertex is marked is at most `Mk k`.
-/

open Finset

namespace GW

/-! ## Shape of fringe subtrees -/

lemma fringeAt_node_lt {u : Unit} {l r : BT} {p : ℕ} (h : p < l.numNodes) :
    fringeAt (.node u l r) p = fringeAt l p := by simp [fringeAt, h]

lemma fringeAt_node_eq (u : Unit) (l r : BT) :
    fringeAt (.node u l r) l.numNodes = .node u l r := by simp [fringeAt]

lemma fringeAt_node_gt {u : Unit} {l r : BT} {p : ℕ} (h : l.numNodes < p) :
    fringeAt (.node u l r) p = fringeAt r (p - l.numNodes - 1) := by
  simp [fringeAt, show ¬ p < l.numNodes by omega, show p ≠ l.numNodes by omega]

lemma fringeAt_spec {t : BT} {p : ℕ} {A B : BT} (h : fringeAt t p = .node () A B) :
    A.numNodes ≤ p ∧ p + B.numNodes < t.numNodes := by
  obtain ⟨hA, t', hn, ha, -⟩ := exists_graft h
  exact ⟨hA, by omega⟩

lemma fringeAt_ne_nil {t : BT} {p : ℕ} (h : p < t.numNodes) : fringeAt t p ≠ .nil := by
  induction t generalizing p with
  | nil => simp at h
  | node u l r ihl ihr =>
    rcases lt_trichotomy p l.numNodes with h1 | rfl | h1
    · rw [fringeAt_node_lt h1]; exact ihl h1
    · rw [fringeAt_node_eq]; simp
    · rw [fringeAt_node_gt h1]; simp only [BinaryTree.numNodes] at h; exact ihr (by omega)

lemma exists_fringeAt_eq {t : BT} {p : ℕ} (h : p < t.numNodes) :
    ∃ A B, fringeAt t p = .node () A B := by
  have := fringeAt_ne_nil h
  cases hf : fringeAt t p with
  | nil => exact absurd hf this
  | node u A B => exact ⟨A, B, by cases u; rfl⟩

lemma fringeAt_eq_nil {t : BT} {p : ℕ} (h : t.numNodes ≤ p) : fringeAt t p = .nil := by
  by_contra h'
  have := fringeAt_ne_nil_lt h'
  omega

lemma numNodes_fringeAt_le (t : BT) (p : ℕ) : (fringeAt t p).numNodes ≤ t.numNodes := by
  induction t generalizing p with
  | nil => simp [fringeAt]
  | node u l r ihl ihr =>
    simp only [BinaryTree.numNodes]
    rcases lt_trichotomy p l.numNodes with h1 | rfl | h1
    · rw [fringeAt_node_lt h1]; have := ihl p; omega
    · rw [fringeAt_node_eq]; simp
    · rw [fringeAt_node_gt h1]; have := ihr (p - l.numNodes - 1); omega

/-- A fringe subtree of a fringe subtree. -/
lemma fringeAt_fringeAt {t : BT} {p q : ℕ} {A B : BT} (h : fringeAt t p = .node () A B)
    (hq1 : p ≤ q + A.numNodes) (hq2 : q ≤ p + B.numNodes) :
    fringeAt t q = fringeAt (.node () A B) (q + A.numNodes - p) := by
  induction t generalizing p q with
  | nil => simp [fringeAt] at h
  | node u l r ihl ihr =>
    rcases lt_trichotomy p l.numNodes with h1 | rfl | h1
    · rw [fringeAt_node_lt h1] at h
      have hs := fringeAt_spec h
      rw [fringeAt_node_lt (show q < l.numNodes by omega)]
      exact ihl h hq1 hq2
    · rw [fringeAt_node_eq] at h
      cases u
      simp only [BinaryTree.node.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [Nat.add_sub_cancel]
    · rw [fringeAt_node_gt h1] at h
      have hs := fringeAt_spec h
      rw [fringeAt_node_gt (show l.numNodes < q by omega), ihr h (by omega) (by omega)]
      congr 1; omega

/-- **Laminarity.** Two fringe subtrees are nested or separated by at least one position. -/
lemma laminar {t : BT} {p q : ℕ} {A B C D : BT} (hp : fringeAt t p = .node () A B)
    (hq : fringeAt t q = .node () C D) :
    (p ≤ q + A.numNodes ∧ q ≤ p + B.numNodes) ∨ (q ≤ p + C.numNodes ∧ p ≤ q + D.numNodes) ∨
      p + B.numNodes + 1 < q - C.numNodes ∨ q + D.numNodes + 1 < p - A.numNodes := by
  induction t generalizing p q with
  | nil => simp [fringeAt] at hp
  | node u l r ihl ihr =>
    have hsp := fringeAt_spec hp
    have hsq := fringeAt_spec hq
    simp only [BinaryTree.numNodes] at hsp hsq
    rcases lt_trichotomy p l.numNodes with h1 | h1 | h1
    · rcases lt_trichotomy q l.numNodes with h2 | h2 | h2
      · rw [fringeAt_node_lt h1] at hp; rw [fringeAt_node_lt h2] at hq; exact ihl hp hq
      · subst h2; rw [fringeAt_node_eq] at hq; cases u
        simp only [BinaryTree.node.injEq, true_and] at hq; obtain ⟨rfl, rfl⟩ := hq
        right; left; omega
      · rw [fringeAt_node_lt h1] at hp; rw [fringeAt_node_gt h2] at hq
        have := fringeAt_spec hp; have := fringeAt_spec hq
        right; right; left; omega
    · subst h1; rw [fringeAt_node_eq] at hp; cases u
      simp only [BinaryTree.node.injEq, true_and] at hp; obtain ⟨rfl, rfl⟩ := hp
      left; omega
    · rcases lt_trichotomy q l.numNodes with h2 | h2 | h2
      · rw [fringeAt_node_gt h1] at hp; rw [fringeAt_node_lt h2] at hq
        have := fringeAt_spec hp; have := fringeAt_spec hq
        right; right; right; omega
      · subst h2; rw [fringeAt_node_eq] at hq; cases u
        simp only [BinaryTree.node.injEq, true_and] at hq; obtain ⟨rfl, rfl⟩ := hq
        right; left; omega
      · rw [fringeAt_node_gt h1] at hp; rw [fringeAt_node_gt h2] at hq
        have h3 := fringeAt_spec hp; have h4 := fringeAt_spec hq
        rcases ihr hp hq with h | h | h | h
        · left; omega
        · right; left; omega
        · right; right; left; omega
        · right; right; right; omega

/-! ## One position -/

lemma card_fringeAt_eq_le (m p : ℕ) (θ : BT) :
    ((trees m).filter fun t => fringeAt t p = θ).card ≤ catalan (m - θ.numNodes) := by
  cases θ with
  | nil => simp only [BinaryTree.numNodes, Nat.sub_zero, ← card_trees]; exact card_filter_le _ _
  | node u A B =>
    cases u
    by_cases h : A.numNodes ≤ p ∧ p + B.numNodes < m
    · rw [card_fringeAt_eq m p A B h.1 h.2]; rfl
    · rw [card_eq_zero.2]; · exact Nat.zero_le _
      rw [filter_eq_empty_iff]
      intro t ht hf
      have := fringeAt_spec hf
      rw [mem_trees] at ht
      exact h ⟨this.1, ht ▸ this.2⟩

lemma card_fringeAt_mem_le (m p : ℕ) (S : Finset BT) :
    ((trees m).filter fun t => fringeAt t p ∈ S).card ≤ ∑ θ ∈ S, catalan (m - θ.numNodes) := by
  calc ((trees m).filter fun t => fringeAt t p ∈ S).card
      ≤ (S.biUnion fun θ => (trees m).filter fun t => fringeAt t p = θ).card := by
        refine card_le_card fun t ht => ?_
        rw [mem_filter] at ht
        rw [mem_biUnion]
        exact ⟨_, ht.2, mem_filter.2 ⟨ht.1, rfl⟩⟩
    _ ≤ ∑ θ ∈ S, ((trees m).filter fun t => fringeAt t p = θ).card := card_biUnion_le
    _ ≤ ∑ θ ∈ S, catalan (m - θ.numNodes) := sum_le_sum fun θ _ => card_fringeAt_eq_le m p θ

lemma catalan_ratio (m j : ℕ) (h : j ≤ m) :
    (catalan (m - j) : ℝ) / catalan m = (1 / 4 : ℝ) ^ j * (ζ (m - j) / ζ m) := by
  have h1 : (catalan (m - j) : ℝ) = ζ (m - j) * 4 ^ (m - j) := by
    unfold ζ; field_simp
  have h2 : (catalan m : ℝ) = ζ m * 4 ^ m := by unfold ζ; field_simp
  rw [h1, h2]
  have hz := ζ_pos m
  have h4 : (4 : ℝ) ^ m = 4 ^ (m - j) * 4 ^ j := by rw [← pow_add, Nat.sub_add_cancel h]
  rw [h4, one_div_pow]
  field_simp

/-- The weight of the trees with `j` nodes satisfying `E`. -/
noncomputable def wE (E : BT → Prop) [DecidablePred E] (j : ℕ) : ℝ :=
  ∑ θ ∈ trees j, if E θ then wt θ else 0

lemma wE_nonneg (E : BT → Prop) [DecidablePred E] (j : ℕ) : 0 ≤ wE E j :=
  sum_nonneg fun θ _ => by split_ifs <;> simp [(wt_pos θ).le]

lemma card_filter_trees_eq (E : BT → Prop) [DecidablePred E] (j : ℕ) :
    (((trees j).filter E).card : ℝ) = wE E j * 4 ^ j := by
  rw [wE, ← sum_filter, sum_congr rfl fun θ hθ => by
    rw [wt, mem_trees.1 (mem_filter.1 hθ).1], sum_const, nsmul_eq_mul, mul_assoc,
    ← mul_pow]
  norm_num

/-- The set of trees with at most `m` nodes satisfying `E`. -/
def treesE (E : BT → Prop) [DecidablePred E] (m : ℕ) : Finset BT :=
  (range (m + 1)).biUnion fun j => (trees j).filter E

lemma mem_treesE {E : BT → Prop} [DecidablePred E] {m : ℕ} {θ : BT} :
    θ ∈ treesE E m ↔ θ.numNodes ≤ m ∧ E θ := by
  simp [treesE]

lemma sum_treesE {M : Type*} [AddCommMonoid M] (E : BT → Prop) [DecidablePred E] (m : ℕ)
    (f : BT → M) :
    ∑ θ ∈ treesE E m, f θ = ∑ j ∈ range (m + 1), ∑ θ ∈ (trees j).filter E, f θ := by
  rw [treesE, sum_biUnion]
  intro a _ b _ hab
  simp only [Function.onFun]
  rw [disjoint_left]
  intro t ha hb
  exact hab ((mem_trees.1 (mem_filter.1 ha).1).symm.trans (mem_trees.1 (mem_filter.1 hb).1))

/-- `P_m(E(fringe at p)) ≤ Σ_j wE(j) ζ(m - j) / ζ m`. -/
lemma prob_fringeAt_le (m p : ℕ) (E : BT → Prop) [DecidablePred E] :
    (((trees m).filter fun t => E (fringeAt t p)).card : ℝ) / catalan m ≤
      ∑ j ∈ range (m + 1), wE E j * (ζ (m - j) / ζ m) := by
  have hsub : ((trees m).filter fun t => E (fringeAt t p)) =
      (trees m).filter fun t => fringeAt t p ∈ treesE E m := by
    refine filter_congr fun t ht => ?_
    rw [mem_treesE]
    exact ⟨fun h => ⟨(numNodes_fringeAt_le t p).trans (mem_trees.1 ht).le, h⟩, fun h => h.2⟩
  have hc : 0 < (catalan m : ℝ) := by exact_mod_cast catalan_pos' m
  rw [hsub, div_le_iff₀ hc]
  have := card_fringeAt_mem_le m p (treesE E m)
  refine (Nat.cast_le.2 this).trans ?_
  push_cast
  rw [sum_treesE, sum_mul]
  refine le_of_eq (sum_congr rfl fun j hj => ?_)
  rw [mem_range] at hj
  rw [sum_congr rfl fun θ hθ => by rw [mem_trees.1 (mem_filter.1 hθ).1], sum_const, nsmul_eq_mul,
    card_filter_trees_eq]
  have := catalan_ratio m j (by omega)
  rw [div_eq_iff hc.ne'] at this
  rw [this, one_div_pow]
  field_simp

/-- Expected number of positions whose fringe subtree satisfies `E` (for `E nil` false). -/
lemma sum_prob_fringeAt_le (m : ℕ) (E : BT → Prop) [DecidablePred E] (hE : ¬ E .nil) :
    ∑ p ∈ range m, (((trees m).filter fun t => E (fringeAt t p)).card : ℝ) / catalan m ≤
      ∑ j ∈ range (m + 1), ((m + 1 - j : ℕ) : ℝ) * wE E j * (ζ (m - j) / ζ m) := by
  have hc : 0 < (catalan m : ℝ) := by exact_mod_cast catalan_pos' m
  rw [← sum_div, div_le_iff₀ hc]
  -- count position by position
  have hpos : ∀ θ ∈ treesE E m, ∑ p ∈ range m,
      (((trees m).filter fun t => fringeAt t p = θ).card : ℝ) ≤
      ((m + 1 - θ.numNodes : ℕ) : ℝ) * catalan (m - θ.numNodes) := by
    intro θ hθ
    rw [mem_treesE] at hθ
    cases θ with
    | nil => exact absurd hθ.2 hE
    | node u A B =>
      cases u
      have hcount : ∀ p ∈ range m, (((trees m).filter fun t => fringeAt t p = .node () A B).card : ℝ) =
          if A.numNodes ≤ p ∧ p + B.numNodes < m then (catalan (m - (A.numNodes + B.numNodes + 1)) : ℝ)
          else 0 := by
        intro p _
        split_ifs with h
        · rw [card_fringeAt_eq m p A B h.1 h.2]
        · rw [card_eq_zero.2]; · simp
          rw [filter_eq_empty_iff]
          intro t ht hf
          have := fringeAt_spec hf
          rw [mem_trees] at ht
          exact h ⟨this.1, ht ▸ this.2⟩
      rw [sum_congr rfl hcount, ← sum_filter, sum_const, nsmul_eq_mul]
      simp only [BinaryTree.numNodes] at hθ ⊢
      have hcard : ((range m).filter fun p => A.numNodes ≤ p ∧ p + B.numNodes < m).card =
          m + 1 - (A.numNodes + B.numNodes + 1) := by
        have e : ((range m).filter fun p => A.numNodes ≤ p ∧ p + B.numNodes < m) =
            Ico A.numNodes (m - B.numNodes) := by
          ext p; simp only [mem_filter, mem_range, mem_Ico]; omega
        rw [e, Nat.card_Ico]; omega
      rw [hcard]
  calc ∑ p ∈ range m, (((trees m).filter fun t => E (fringeAt t p)).card : ℝ)
      ≤ ∑ p ∈ range m, ∑ θ ∈ treesE E m, (((trees m).filter fun t => fringeAt t p = θ).card : ℝ) := by
        refine sum_le_sum fun p _ => ?_
        have hsub : ((trees m).filter fun t => E (fringeAt t p)) =
            (trees m).filter fun t => fringeAt t p ∈ treesE E m := by
          refine filter_congr fun t ht => ?_
          rw [mem_treesE]
          exact ⟨fun h => ⟨(numNodes_fringeAt_le t p).trans (mem_trees.1 ht).le, h⟩, fun h => h.2⟩
        rw [hsub]
        have : ((trees m).filter fun t => fringeAt t p ∈ treesE E m).card ≤
            ∑ θ ∈ treesE E m, ((trees m).filter fun t => fringeAt t p = θ).card := by
          calc _ ≤ ((treesE E m).biUnion fun θ => (trees m).filter fun t => fringeAt t p = θ).card := by
                refine card_le_card fun t ht => ?_
                rw [mem_filter] at ht
                exact mem_biUnion.2 ⟨_, ht.2, mem_filter.2 ⟨ht.1, rfl⟩⟩
            _ ≤ _ := card_biUnion_le
        exact_mod_cast this
    _ = ∑ θ ∈ treesE E m, ∑ p ∈ range m,
          (((trees m).filter fun t => fringeAt t p = θ).card : ℝ) := sum_comm
    _ ≤ ∑ θ ∈ treesE E m, ((m + 1 - θ.numNodes : ℕ) : ℝ) * catalan (m - θ.numNodes) :=
        sum_le_sum hpos
    _ = (∑ j ∈ range (m + 1), ((m + 1 - j : ℕ) : ℝ) * wE E j * (ζ (m - j) / ζ m)) * catalan m := by
        rw [sum_treesE, sum_mul]
        refine sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        rw [sum_congr rfl fun θ hθ => by rw [mem_trees.1 (mem_filter.1 hθ).1], sum_const,
          nsmul_eq_mul, card_filter_trees_eq]
        have := catalan_ratio m j (by omega)
        rw [div_eq_iff hc.ne'] at this
        rw [this, one_div_pow]
        field_simp

end GW
