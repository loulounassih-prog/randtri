import GaoWormald.GenPoisson

/-!
# A target: which pairs `(x, y)` mark a vertex

A vertex whose numbers of diagonals towards smaller and larger vertices are `(x, y)` is *marked*
when `G (x, y) = true`. In the tree, the vertex `p + 2` has the pair `rootPair (fringeAt t p)`.
The target is *bounded* by `k ≤ x + y ≤ K`.

* `qG G K`: the weight `∑_{(x, y) ∈ G} 2^-(x+y+2)` of the target, `x + y ≤ K`;
* `PkG G L`: the local marked pockets, and the bounds `qG (1 - K / √(3T+1)) ≤ qS (PkG G L) ≤ qG`;
* the marked pockets of `G` are marked for `{x + y ≥ k}`, so the bounds of the first proof apply.
-/

open Finset

namespace GW.Gen

/-- The number of pairs of the target with `x + y = d`. -/
def cG (G : ℕ × ℕ → Bool) (d : ℕ) : ℕ := ((antidiagonal d).filter fun p => G p = true).card

/-- The pocket `θ` is marked by the target `G`. -/
abbrev mkG (G : ℕ × ℕ → Bool) (θ : BT) : Prop := G (rootPair θ) = true

/-- The weight of the target, for the pairs with `x + y ≤ K`. -/
noncomputable def qG (G : ℕ × ℕ → Bool) (K : ℕ) : ℝ :=
  ∑ d ∈ range (K + 1), (cG G d : ℝ) / 2 ^ (d + 2)

/-- All pairs of the target have `k ≤ x + y ≤ K`. -/
def Bounded (G : ℕ × ℕ → Bool) (k K : ℕ) : Prop := ∀ x y, G (x, y) = true → k ≤ x + y ∧ x + y ≤ K

/-- The local marked pockets. -/
abbrev PkG (G : ℕ × ℕ → Bool) (L : ℕ) : Finset BT := treesE (mkG G) L

lemma qG_nonneg (G : ℕ × ℕ → Bool) (K : ℕ) : 0 ≤ qG G K := sum_nonneg fun _ _ => by positivity

lemma cG_le (G : ℕ × ℕ → Bool) (d : ℕ) : cG G d ≤ d + 1 := by
  unfold cG
  exact (card_filter_le _ _).trans (by rw [Finset.Nat.card_antidiagonal])

lemma cG_eq_zero {G : ℕ × ℕ → Bool} {k K : ℕ} (hG : Bounded G k K) {d : ℕ} (hd : d < k ∨ K < d) :
    cG G d = 0 := by
  unfold cG
  rw [card_eq_zero, filter_eq_empty_iff]
  intro p hp hGp
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  have := hG p.1 p.2 hGp
  omega

lemma mkG_mk {G : ℕ × ℕ → Bool} {k K : ℕ} (hG : Bounded G k K) {θ : BT} (h : mkG G θ) : mk k θ := by
  have := hG (rootPair θ).1 (rootPair θ).2 h
  exact this.1

lemma PkG_subset {G : ℕ × ℕ → Bool} {k K : ℕ} (hG : Bounded G k K) (L : ℕ) : PkG G L ⊆ Pk k L :=
  fun θ h => by
    rw [mem_treesE] at h
    exact mem_Pk.2 ⟨h.1, mkG_mk hG h.2⟩

lemma shape_PkG {G : ℕ × ℕ → Bool} {k K : ℕ} (hG : Bounded G k K) (hk : 1 ≤ k) (L : ℕ) :
    Shape L (PkG G L) := fun θ h => Pk_shape hk (PkG_subset hG L h)

/-- Two close marked vertices: the bound of the first proof applies. -/
lemma sum_DPG_le {G : ℕ × ℕ → Bool} {k K : ℕ} (hG : Bounded G k K) (hk : 1 ≤ k) (L a b : ℕ)
    (hab : a ≠ b) : ∑ θ ∈ DP (PkG G L) a b, wt θ ≤ Bk k := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun θ _ _ => (wt_pos θ).le)
    (sum_DP_le k L a b hk hab)
  intro θ hθ
  simp only [DP, mem_filter] at hθ
  simp only [GW.DP, mem_filter]
  exact ⟨PkG_subset hG L hθ.1, hθ.2.1, hθ.2.2.1, PkG_subset hG L hθ.2.2.2⟩

/-! ## The weight of the marked pockets -/

/-- The weight of the marked pockets with `j` nodes. -/
noncomputable def muG (G : ℕ × ℕ → Bool) (j : ℕ) : ℝ := ∑ θ ∈ trees j, if mkG G θ then wt θ else 0

lemma qS_PkG (G : ℕ × ℕ → Bool) (L : ℕ) : qS (PkG G L) = ∑ j ∈ range (L + 1), muG G j := by
  rw [qS, sum_treesE]
  exact sum_congr rfl fun j _ => by rw [muG, sum_filter]

lemma muG_zero {G : ℕ × ℕ → Bool} {k K : ℕ} (hG : Bounded G k K) (hk : 1 ≤ k) : muG G 0 = 0 := by
  rw [muG, trees, BinaryTree.treesOfNumNodesEq_zero, sum_singleton, if_neg]
  intro h
  have := hG _ _ h
  omega

/-- Regrouping a sum over a square by the antidiagonals. -/
lemma sum_square_antidiagonal {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → ℕ → M)
    (hf : ∀ x y, N ≤ x + y → f x y = 0) :
    ∑ x ∈ range N, ∑ y ∈ range N, f x y = ∑ s ∈ range N, ∑ p ∈ antidiagonal s, f p.1 p.2 := by
  rw [sum_range_antidiagonal]
  refine sum_congr rfl fun x hx => (sum_subset (range_subset_range.2 (by omega)) ?_).symm
  intro y hy hy'
  simp only [mem_range, not_lt] at hy hy'
  exact hf x y (by rw [mem_range] at hx; omega)

/-- The exact weight of the marked pockets with `n + 1` nodes. -/
lemma muG_succ (G : ℕ × ℕ → Bool) (n : ℕ) :
    muG G (n + 1) = ∑ d ∈ range (n + 1), (cG G d : ℝ) / 4 * Rw d n := by
  have hmaps : ∀ θ ∈ trees (n + 1), rootPair θ ∈ range (n + 1) ×ˢ range (n + 1) := by
    intro θ hθ
    rw [mem_trees] at hθ
    cases θ with
    | nil => simp at hθ
    | node u A B =>
      simp only [BinaryTree.numNodes] at hθ
      simp only [rootPair, mem_product, mem_range]
      have := rightSpine_le A; have := leftSpine_le B
      constructor <;> omega
  rw [muG, ← sum_fiberwise_of_maps_to hmaps, sum_product]
  have h2 : ∀ x y, ∑ θ ∈ (trees (n + 1)).filter (fun θ => rootPair θ = (x, y)),
      (if mkG G θ then wt θ else 0) = if G (x, y) = true then 1 / 4 * Rw (x + y) n else 0 := by
    intro x y
    rw [← sum_rootPair, sum_filter]
    split_ifs with h
    · refine sum_congr rfl fun θ _ => ?_
      by_cases h1 : rootPair θ = (x, y)
      · simp [mkG, h1, h]
      · simp [h1]
    · refine sum_eq_zero fun θ _ => ?_
      by_cases h1 : rootPair θ = (x, y)
      · simp [mkG, h1, h]
      · simp [h1]
  simp only [h2]
  rw [sum_square_antidiagonal (n + 1) (fun x y => if G (x, y) = true then 1 / 4 * Rw (x + y) n else 0)
    (fun x y hxy => by
      have : ¬ x + y ≤ n := by omega
      simp [Rw_eq, this])]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_congr rfl fun p hp => by rw [HasAntidiagonal.mem_antidiagonal.1 hp], ← sum_filter, sum_const,
    nsmul_eq_mul, cG]
  ring

/-- The marked pockets with at most `J` nodes, regrouped by `d = x + y`. -/
lemma sum_muG_eq {G : ℕ × ℕ → Bool} {k K : ℕ} (hG : Bounded G k K) (hk : 1 ≤ k) (J : ℕ) :
    ∑ j ∈ range (J + 1), muG G j = ∑ d ∈ range J, (cG G d : ℝ) / 4 *
      ((1 / 4 : ℝ) ^ d * ∑ s ∈ range (J - d), Fz d s) := by
  rw [sum_range_succ', muG_zero hG hk, add_zero]
  simp only [muG_succ]
  calc ∑ n ∈ range J, ∑ d ∈ range (n + 1), (cG G d : ℝ) / 4 * Rw d n
      = ∑ n ∈ range J, ∑ d ∈ range J, (cG G d : ℝ) / 4 * Rw d n := by
        refine sum_congr rfl fun n hn => sum_subset (range_subset_range.2 (by
          rw [mem_range] at hn; omega)) ?_
        intro d _ hd
        simp only [mem_range, not_lt] at hd
        have : ¬ d ≤ n := by omega
        simp [Rw_eq, this]
    _ = ∑ d ∈ range J, ∑ n ∈ range J, (cG G d : ℝ) / 4 * Rw d n := sum_comm
    _ = _ := by
        refine sum_congr rfl fun d _ => ?_
        rw [← mul_sum, sum_Rw_eq]

lemma quarter_two (d : ℕ) : (1 / 4 : ℝ) ^ d * 2 ^ d = 1 / 2 ^ d := by
  rw [← mul_pow, show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num, one_div_pow]

/-- The local marked pockets weigh at most `qG`. -/
lemma qS_PkG_le {G : ℕ × ℕ → Bool} {k K : ℕ} (hG : Bounded G k K) (hk : 1 ≤ k) (L : ℕ) :
    qS (PkG G L) ≤ qG G K := by
  rw [qS_PkG, sum_muG_eq hG hk L]
  have hterm : ∀ d ∈ range L, (cG G d : ℝ) / 4 * ((1 / 4 : ℝ) ^ d * ∑ s ∈ range (L - d), Fz d s) ≤
      (cG G d : ℝ) / 2 ^ (d + 2) := by
    intro d _
    have h1 := sum_Fz_le d (L - d)
    calc (cG G d : ℝ) / 4 * ((1 / 4 : ℝ) ^ d * ∑ s ∈ range (L - d), Fz d s)
        ≤ (cG G d : ℝ) / 4 * ((1 / 4 : ℝ) ^ d * 2 ^ d) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
      _ = (cG G d : ℝ) / 2 ^ (d + 2) := by rw [quarter_two, pow_add]; ring
  refine (sum_le_sum hterm).trans ?_
  unfold qG
  rcases le_or_gt L (K + 1) with h | h
  · exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 h) fun _ _ _ => by positivity
  · refine le_of_eq (sum_subset (range_subset_range.2 h.le) ?_).symm
    intro d hd hd'
    simp only [mem_range, not_lt] at hd hd'
    rw [cG_eq_zero hG (Or.inr (by omega))]
    simp

/-- The local marked pockets weigh at least `qG (1 - K / √(3T+1))`. -/
lemma qS_PkG_ge {G : ℕ × ℕ → Bool} {k K : ℕ} (hG : Bounded G k K) (hk : 1 ≤ k) (L T : ℕ)
    (hL : (K + 1) * (T + 1) ≤ L) :
    qG G K * (1 - K / Real.sqrt (3 * T + 1)) ≤ qS (PkG G L) := by
  rw [qS_PkG, sum_muG_eq hG hk L]
  have hKL : K + 1 ≤ L := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hL
  have hs := Real.sqrt_pos.2 (show (0 : ℝ) < 3 * T + 1 by positivity)
  have hterm : ∀ d ∈ range (K + 1), (cG G d : ℝ) / 2 ^ (d + 2) * (1 - K / Real.sqrt (3 * T + 1)) ≤
      (cG G d : ℝ) / 4 * ((1 / 4 : ℝ) ^ d * ∑ s ∈ range (L - d), Fz d s) := by
    intro d hd
    rw [mem_range] at hd
    have hF := sum_Fz_ge d T (L - d) (by
      have : d * T + d ≤ (K + 1) * (T + 1) := by nlinarith
      omega) (by omega)
    have hdK : (d : ℝ) / Real.sqrt (3 * T + 1) ≤ K / Real.sqrt (3 * T + 1) :=
      div_le_div_of_nonneg_right (by exact_mod_cast (show d ≤ K by omega)) hs.le
    calc (cG G d : ℝ) / 2 ^ (d + 2) * (1 - K / Real.sqrt (3 * T + 1))
        ≤ (cG G d : ℝ) / 2 ^ (d + 2) * (1 - d / Real.sqrt (3 * T + 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (cG G d : ℝ) / 4 * ((1 / 4 : ℝ) ^ d * (2 ^ d * (1 - d / Real.sqrt (3 * T + 1)))) := by
          rw [← mul_assoc ((1 / 4 : ℝ) ^ d), quarter_two, pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF (by positivity))
          (by positivity)
  have hsum := sum_le_sum hterm
  rw [← sum_mul] at hsum
  refine hsum.trans ?_
  refine sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hKL) fun d _ _ => ?_
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (sum_nonneg fun _ _ => Fz_nonneg _ _))

/-- A bounded target weighs at most `q k`. -/
lemma qG_le_q {G : ℕ × ℕ → Bool} {k K : ℕ} (hG : Bounded G k K) : qG G K ≤ q k := by
  refine le_trans (sum_le_sum fun d _ => ?_) (sum_ind_le_q k (K + 1))
  by_cases h : k ≤ d
  · rw [if_pos h]
    exact div_le_div_of_nonneg_right (by exact_mod_cast cG_le G d) (by positivity)
  · rw [if_neg h, cG_eq_zero hG (Or.inl (by omega))]
    simp

lemma qG_le_one {G : ℕ × ℕ → Bool} {k K : ℕ} (hG : Bounded G k K) : qG G K ≤ 1 :=
  (qG_le_q hG).trans (q_le_one k)

/-- Each pair of the target weighs at most `qG`. -/
lemma pow_le_qG (G : ℕ × ℕ → Bool) {K x y : ℕ} (hxy : x + y ≤ K) (h : G (x, y) = true) :
    1 / 2 ^ (x + y + 2) ≤ qG G K := by
  have hc : 1 ≤ cG G (x + y) := by
    unfold cG
    exact card_pos.2 ⟨(x, y), mem_filter.2 ⟨HasAntidiagonal.mem_antidiagonal.2 rfl, h⟩⟩
  calc (1 : ℝ) / 2 ^ (x + y + 2) ≤ (cG G (x + y) : ℝ) / 2 ^ (x + y + 2) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ ≤ qG G K := single_le_sum (f := fun d => (cG G d : ℝ) / 2 ^ (d + 2))
        (fun _ _ => by positivity) (mem_range.2 (by omega))

end GW.Gen
