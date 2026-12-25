import GaoWormald.Sums
import Mathlib.Algebra.BigOperators.Field

/-!
# Weights of spines and pockets

* `treesLt N`: the trees with fewer than `N` nodes, and the bound obtained by splitting a sum over
  them at the root;
* the trees with a spine of length `x` weigh at most `2^(-x)`, those with a right spine of length
  `x` and a left spine of length `y` at most `2^(-(x + y))`;
* `mu k j`: weight of the marked pockets (`k ≤ x + y`) with `j` nodes. The local ones weigh at
  most `q k` in total, and at least `q k` minus an explicit error; `mu k j ≤ Ck k · j^(-3/2)`.
-/

open Finset

namespace GW

/-! ## Spines are shorter than trees -/

lemma rightSpine_le (t : BT) : rightSpine t ≤ t.numNodes := by
  induction t with
  | nil => simp
  | node u l r _ ihr => simp only [rightSpine, BinaryTree.numNodes]; omega

lemma leftSpine_le (t : BT) : leftSpine t ≤ t.numNodes := by
  induction t with
  | nil => simp
  | node u l r ihl _ => simp only [leftSpine, BinaryTree.numNodes]; omega

lemma rightSpine_eq_zero {t : BT} : rightSpine t = 0 ↔ t = .nil := by
  cases t <;> simp [rightSpine]

lemma leftSpine_eq_zero {t : BT} : leftSpine t = 0 ↔ t = .nil := by
  cases t <;> simp [leftSpine]

/-! ## Trees with fewer than `N` nodes -/

/-- The trees with fewer than `N` nodes. -/
def treesLt (N : ℕ) : Finset BT := (range N).biUnion trees

@[simp] lemma mem_treesLt {t : BT} {N : ℕ} : t ∈ treesLt N ↔ t.numNodes < N := by
  simp [treesLt]

lemma sum_treesLt {M : Type*} [AddCommMonoid M] (N : ℕ) (f : BT → M) :
    ∑ t ∈ treesLt N, f t = ∑ a ∈ range N, ∑ t ∈ trees a, f t := by
  rw [treesLt, sum_biUnion]
  intro a _ b _ hab
  simp only [Function.onFun]
  rw [disjoint_left]
  intro t ha hb
  exact hab ((mem_trees.1 ha).symm.trans (mem_trees.1 hb))

lemma sum_treesLt_succ_le (N : ℕ) (f : BT → ℝ) (hf : ∀ t, 0 ≤ f t) :
    ∑ t ∈ treesLt (N + 1), f t ≤
      f .nil + ∑ l ∈ treesLt N, ∑ r ∈ treesLt N, f (.node () l r) := by
  have h0 : ∑ t ∈ trees 0, f t = f .nil := by
    simp [trees, BinaryTree.treesOfNumNodesEq_zero]
  rw [sum_treesLt, sum_range_succ', h0, add_comm]
  refine add_le_add_right ?_ _
  simp only [sum_trees_succ]
  rw [sum_range_antidiagonal (fun a b => ∑ l ∈ trees a, ∑ r ∈ trees b, f (.node () l r))]
  rw [sum_treesLt]
  simp only [sum_treesLt]
  calc ∑ a ∈ range N, ∑ b ∈ range (N - a), ∑ l ∈ trees a, ∑ r ∈ trees b, f (.node () l r)
      ≤ ∑ a ∈ range N, ∑ b ∈ range N, ∑ l ∈ trees a, ∑ r ∈ trees b, f (.node () l r) :=
        sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
          fun _ _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hf _
    _ = ∑ a ∈ range N, ∑ l ∈ trees a, ∑ b ∈ range N, ∑ r ∈ trees b, f (.node () l r) :=
        sum_congr rfl fun a _ => sum_comm

lemma sum_treesLt_wt_le (N : ℕ) : ∑ t ∈ treesLt N, wt t ≤ 2 := by
  rw [sum_treesLt]; simp only [sum_wt_trees]; exact sum_ζ_le_two N

/-! ## Spine sums -/

lemma sum_shift_le (N x : ℕ) (f : ℕ → ℝ) (hf : ∀ s, 0 ≤ f s) :
    ∑ i ∈ range N, (if x ≤ i then f (i - x) else 0) ≤ ∑ s ∈ range N, f s := by
  rw [← sum_filter]
  rcases le_or_gt x N with h | h
  · have e : (range N).filter (fun i => x ≤ i) = Ico x N := by
      ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
    rw [e, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun _ _ _ => hf _
  · have e : (range N).filter (fun i => x ≤ i) = ∅ := by
      rw [filter_eq_empty_iff]; intro i hi; rw [mem_range] at hi; omega
    rw [e, sum_empty]; exact sum_nonneg fun _ _ => hf _

lemma sum_Rw_le (N x : ℕ) : ∑ i ∈ range N, Rw x i ≤ (1 / 2 : ℝ) ^ x := by
  simp only [Rw_eq]
  calc ∑ i ∈ range N, (if x ≤ i then (1 / 4 : ℝ) ^ x * Fz x (i - x) else 0)
      = (1 / 4 : ℝ) ^ x * ∑ i ∈ range N, (if x ≤ i then Fz x (i - x) else 0) := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by split_ifs <;> simp
    _ ≤ (1 / 4 : ℝ) ^ x * ∑ s ∈ range N, Fz x s :=
        mul_le_mul_of_nonneg_left (sum_shift_le N x _ (Fz_nonneg x)) (by positivity)
    _ ≤ (1 / 4 : ℝ) ^ x * 2 ^ x := mul_le_mul_of_nonneg_left (sum_Fz_le x N) (by positivity)
    _ = (1 / 2 : ℝ) ^ x := by rw [← mul_pow]; norm_num

lemma sum_treesLt_rightSpine_le (N x : ℕ) :
    ∑ t ∈ treesLt N, (if rightSpine t = x then wt t else 0) ≤ (1 / 2 : ℝ) ^ x := by
  rw [sum_treesLt]; simp only [sum_rightSpine]; exact sum_Rw_le N x

lemma sum_treesLt_leftSpine_le (N y : ℕ) :
    ∑ t ∈ treesLt N, (if leftSpine t = y then wt t else 0) ≤ (1 / 2 : ℝ) ^ y := by
  rw [sum_treesLt]; simp only [sum_leftSpine]; exact sum_Rw_le N y

/-- Trees with a right spine of length `x` and a left spine of length `y`. -/
lemma sum_treesLt_two_spines_le (N x y : ℕ) :
    ∑ t ∈ treesLt N, (if rightSpine t = x ∧ leftSpine t = y then wt t else 0) ≤
      (1 / 2 : ℝ) ^ (x + y) := by
  cases N with
  | zero => simp only [treesLt, range_zero, biUnion_empty, sum_empty]; positivity
  | succ N =>
    refine (sum_treesLt_succ_le N _ fun t => by split_ifs <;> simp [(wt_pos t).le]).trans ?_
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · have : ∀ l r : BT, (if rightSpine (.node () l r) = 0 ∧ leftSpine (.node () l r) = y
          then wt (.node () l r) else 0) = 0 := fun l r => by simp
      simp only [this, sum_const_zero, add_zero]
      split_ifs with h
      · rw [← h.2]; simp [wt]
      · positivity
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · have : ∀ l r : BT, (if rightSpine (.node () l r) = x ∧ leftSpine (.node () l r) = 0
          then wt (.node () l r) else 0) = 0 := fun l r => by simp
      simp only [this, sum_const_zero, add_zero]
      split_ifs with h
      · rw [← h.1]; simp [wt]
      · positivity
    obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
    obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
    rw [if_neg (by simp), zero_add]
    calc ∑ l ∈ treesLt N, ∑ r ∈ treesLt N, (if rightSpine (.node () l r) = x' + 1 ∧
          leftSpine (.node () l r) = y' + 1 then wt (.node () l r) else 0)
        = 1 / 4 * ((∑ l ∈ treesLt N, if leftSpine l = y' then wt l else 0) *
            (∑ r ∈ treesLt N, if rightSpine r = x' then wt r else 0)) := by
          rw [sum_mul_sum, mul_sum]
          refine sum_congr rfl fun l _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun r _ => ?_
          simp only [rightSpine_node, leftSpine_node, add_left_inj, wt_node]
          split_ifs <;> simp_all
      _ ≤ 1 / 4 * ((1 / 2 : ℝ) ^ y' * (1 / 2 : ℝ) ^ x') := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (sum_treesLt_leftSpine_le N y')
            (sum_treesLt_rightSpine_le N x') (sum_nonneg fun r _ => by split_ifs <;>
              simp [(wt_pos r).le]) (by positivity)) (by norm_num)
      _ = (1 / 2 : ℝ) ^ (x' + 1 + (y' + 1)) := by ring

/-! ## Marked pockets -/

/-- A pocket is marked when its pair `(x, y)` has `k ≤ x + y`. -/
abbrev mk (k : ℕ) (θ : BT) : Prop := k ≤ (rootPair θ).1 + (rootPair θ).2

lemma not_mk_nil {k : ℕ} (hk : 1 ≤ k) : ¬ mk k .nil := by simp [mk, rootPair]; omega

/-- Weight of the marked pockets with `j` nodes. -/
noncomputable def mu (k j : ℕ) : ℝ := ∑ θ ∈ trees j, if mk k θ then wt θ else 0

lemma mu_nonneg (k j : ℕ) : 0 ≤ mu k j :=
  sum_nonneg fun θ _ => by split_ifs <;> simp [(wt_pos θ).le]

lemma mu_zero {k : ℕ} (hk : 1 ≤ k) : mu k 0 = 0 := by
  simp [mu, trees, BinaryTree.treesOfNumNodesEq_zero, not_mk_nil hk]

/-- A square sum of a function of `x + y` that vanishes beyond the square. -/
lemma sum_square_eq (N : ℕ) (g : ℕ → ℝ) (hg : ∀ e, N ≤ e → g e = 0) :
    ∑ x ∈ range N, ∑ y ∈ range N, g (x + y) = ∑ e ∈ range N, ((e : ℝ) + 1) * g e := by
  calc ∑ x ∈ range N, ∑ y ∈ range N, g (x + y) = ∑ x ∈ range N, ∑ y ∈ range (N - x), g (x + y) := by
        refine sum_congr rfl fun x hx => (sum_subset (range_subset_range.2 (by omega)) ?_).symm
        intro y hy hy'
        simp only [mem_range, not_lt] at hy hy'
        exact hg _ (by omega)
    _ = ∑ e ∈ range N, ∑ p ∈ antidiagonal e, g (p.1 + p.2) :=
        (sum_range_antidiagonal (fun a b => g (a + b)) N).symm
    _ = ∑ e ∈ range N, ((e : ℝ) + 1) * g e := by
        refine sum_congr rfl fun e _ => ?_
        rw [sum_congr rfl fun p hp => by rw [mem_antidiagonal.1 hp], sum_const,
          Finset.Nat.card_antidiagonal, nsmul_eq_mul]
        push_cast; ring

/-- The exact weight of the marked pockets with `n + 1` nodes. -/
lemma mu_succ (k n : ℕ) :
    mu k (n + 1) = ∑ d ∈ range (n + 1), (if k ≤ d then ((d : ℝ) + 1) / 4 * Rw d n else 0) := by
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
  rw [mu, ← sum_fiberwise_of_maps_to hmaps, sum_product]
  have h2 : ∀ x y, ∑ θ ∈ (trees (n + 1)).filter (fun θ => rootPair θ = (x, y)),
      (if mk k θ then wt θ else 0) = if k ≤ x + y then 1 / 4 * Rw (x + y) n else 0 := by
    intro x y
    rw [← sum_rootPair, sum_filter]
    split_ifs with h
    · refine sum_congr rfl fun θ _ => ?_
      split_ifs with h1 h2 <;> simp_all [mk]
    · refine sum_eq_zero fun θ _ => ?_
      split_ifs with h1 h2 <;> simp_all [mk]; omega
  simp only [h2]
  rw [sum_square_eq (n + 1) (fun e => if k ≤ e then 1 / 4 * Rw e n else 0)]
  · refine sum_congr rfl fun d _ => ?_
    split_ifs <;> ring
  · intro e he
    have : ¬ e ≤ n := by omega
    simp [Rw_eq, this]

lemma sum_Rw_eq (J d : ℕ) :
    ∑ n ∈ range J, Rw d n = (1 / 4 : ℝ) ^ d * ∑ s ∈ range (J - d), Fz d s := by
  simp only [Rw_eq]
  rw [← sum_filter, mul_sum]
  rcases le_or_gt d J with h | h
  · have e : (range J).filter (fun i => d ≤ i) = Ico d J := by
      ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
    rw [e, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
  · have e : (range J).filter (fun i => d ≤ i) = ∅ := by
      rw [filter_eq_empty_iff]; intro i hi; rw [mem_range] at hi; omega
    rw [e, sum_empty, show J - d = 0 by omega, range_zero, sum_empty]

/-- The marked pockets with at most `J` nodes, regrouped by `d = x + y`. -/
lemma sum_mu_eq (k J : ℕ) (hk : 1 ≤ k) :
    ∑ j ∈ range (J + 1), mu k j = ∑ d ∈ range J, (if k ≤ d then ((d : ℝ) + 1) / 4 *
      ((1 / 4 : ℝ) ^ d * ∑ s ∈ range (J - d), Fz d s) else 0) := by
  rw [sum_range_succ', mu_zero hk, add_zero]
  simp only [mu_succ]
  calc ∑ n ∈ range J, ∑ d ∈ range (n + 1), (if k ≤ d then ((d : ℝ) + 1) / 4 * Rw d n else 0)
      = ∑ n ∈ range J, ∑ d ∈ range J, (if k ≤ d then ((d : ℝ) + 1) / 4 * Rw d n else 0) := by
        refine sum_congr rfl fun n hn => sum_subset (range_subset_range.2 (by
          rw [mem_range] at hn; omega)) ?_
        intro d _ hd
        simp only [mem_range, not_lt] at hd
        have : ¬ d ≤ n := by omega
        simp [Rw_eq, this]
    _ = ∑ d ∈ range J, ∑ n ∈ range J, (if k ≤ d then ((d : ℝ) + 1) / 4 * Rw d n else 0) := sum_comm
    _ = _ := by
        refine sum_congr rfl fun d _ => ?_
        split_ifs
        · rw [← mul_sum, sum_Rw_eq]
        · simp

/-- The local marked pockets weigh at most `q k`. -/
lemma sum_mu_le (k J : ℕ) (hk : 1 ≤ k) : ∑ j ∈ range (J + 1), mu k j ≤ q k := by
  rw [sum_mu_eq k J hk]
  refine le_trans (sum_le_sum fun d _ => ?_) (sum_ind_le_q k J)
  split_ifs
  · have h1 := sum_Fz_le d (J - d)
    calc ((d : ℝ) + 1) / 4 * ((1 / 4 : ℝ) ^ d * ∑ s ∈ range (J - d), Fz d s)
        ≤ ((d : ℝ) + 1) / 4 * ((1 / 4 : ℝ) ^ d * 2 ^ d) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
      _ = ((d : ℝ) + 1) / 2 ^ (d + 2) := by
          rw [show (1 / 4 : ℝ) ^ d * 2 ^ d = 1 / 2 ^ d by
            rw [← mul_pow, show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num, one_div_pow], pow_add]
          ring
  · exact le_rfl

/-- The local marked pockets weigh at least `q k` minus an explicit error. Here `D (T + 1) ≤ J`. -/
lemma sum_mu_ge (k J D T : ℕ) (hk : 1 ≤ k) (hkD : k ≤ D) (hD : D * (T + 1) ≤ J) :
    q k - q D - 75 * ((k : ℝ) + 1) ^ 4 / 2 ^ k / Real.sqrt (3 * T + 1) ≤
      ∑ j ∈ range (J + 1), mu k j := by
  rw [sum_mu_eq k J hk]
  have hDJ : D ≤ J := le_trans (Nat.le_mul_of_pos_right D (by omega)) hD
  have hs := Real.sqrt_pos.2 (show (0 : ℝ) < 3 * T + 1 by positivity)
  -- lower bound of each term with `d < D`
  have hterm : ∀ d ∈ range D, (if k ≤ d then ((d : ℝ) + 1) / 2 ^ (d + 2) else 0) -
      (if k ≤ d then ((d : ℝ) + 1) ^ 4 / 2 ^ d else 0) / (4 * Real.sqrt (3 * T + 1)) ≤
      (if k ≤ d then ((d : ℝ) + 1) / 4 * ((1 / 4 : ℝ) ^ d * ∑ s ∈ range (J - d), Fz d s) else 0) := by
    intro d hd
    rw [mem_range] at hd
    split_ifs with h
    · have hF := sum_Fz_ge d T (J - d) (by
        have : d * T + d ≤ D * (T + 1) := by nlinarith
        omega) (by omega)
      have hd0 : (0 : ℝ) ≤ d := by positivity
      have hu : (1 / 4 : ℝ) ^ d * 2 ^ d = (1 / 2) ^ d := by
        rw [← mul_pow, show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num]
      have h2d : (2 : ℝ) ^ (d + 2) = 4 * 2 ^ d := by rw [pow_add]; ring
      have hinv : (1 / 2 : ℝ) ^ d = 1 / 2 ^ d := by rw [one_div, inv_pow, one_div]
      have hpos : (0 : ℝ) < (1 / 2) ^ d := by positivity
      have hdd : ((d : ℝ) + 1) * d ≤ ((d : ℝ) + 1) ^ 4 := by
        have : ((d : ℝ) + 1) * d ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith
        have : ((d : ℝ) + 1) ^ 2 ≤ ((d : ℝ) + 1) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
        linarith
      calc ((d : ℝ) + 1) / 2 ^ (d + 2) - ((d : ℝ) + 1) ^ 4 / 2 ^ d / (4 * Real.sqrt (3 * T + 1))
          = ((d : ℝ) + 1) / 4 * (1 / 2) ^ d -
              ((d : ℝ) + 1) ^ 4 / 4 * (1 / 2) ^ d / Real.sqrt (3 * T + 1) := by
            rw [h2d, hinv]; ring
        _ ≤ ((d : ℝ) + 1) / 4 * (1 / 2) ^ d -
              ((d : ℝ) + 1) * d / 4 * (1 / 2) ^ d / Real.sqrt (3 * T + 1) := by
            have : ((d : ℝ) + 1) * d / 4 * (1 / 2) ^ d / Real.sqrt (3 * T + 1) ≤
                ((d : ℝ) + 1) ^ 4 / 4 * (1 / 2) ^ d / Real.sqrt (3 * T + 1) := by
              refine div_le_div_of_nonneg_right ?_ hs.le
              exact mul_le_mul_of_nonneg_right (by linarith) hpos.le
            linarith
        _ = ((d : ℝ) + 1) / 4 * ((1 / 4 : ℝ) ^ d * (2 ^ d * (1 - d / Real.sqrt (3 * T + 1)))) := by
            rw [← mul_assoc ((1 / 4 : ℝ) ^ d), hu]; ring
        _ ≤ ((d : ℝ) + 1) / 4 * ((1 / 4 : ℝ) ^ d * ∑ s ∈ range (J - d), Fz d s) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF (by positivity))
              (by positivity)
    · simp
  have hsum := sum_le_sum hterm
  rw [sum_sub_distrib, sum_ind_eq_q k D hkD, ← sum_div] at hsum
  have hpow := sum_pow4_le k D
  have h4 : (∑ d ∈ range D, (if k ≤ d then ((d : ℝ) + 1) ^ 4 / 2 ^ d else 0)) /
      (4 * Real.sqrt (3 * T + 1)) ≤ 75 * ((k : ℝ) + 1) ^ 4 / 2 ^ k / Real.sqrt (3 * T + 1) := by
    rw [show 75 * ((k : ℝ) + 1) ^ 4 / 2 ^ k / Real.sqrt (3 * T + 1) =
      (300 * ((k : ℝ) + 1) ^ 4 / 2 ^ k) / (4 * Real.sqrt (3 * T + 1)) by field_simp; ring]
    exact div_le_div_of_nonneg_right hpow (by positivity)
  have hrest : ∑ d ∈ range D, (if k ≤ d then ((d : ℝ) + 1) / 4 *
      ((1 / 4 : ℝ) ^ d * ∑ s ∈ range (J - d), Fz d s) else 0) ≤
      ∑ d ∈ range J, (if k ≤ d then ((d : ℝ) + 1) / 4 *
      ((1 / 4 : ℝ) ^ d * ∑ s ∈ range (J - d), Fz d s) else 0) :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hDJ) fun d _ _ => by
      split_ifs
      · exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
          (sum_nonneg fun _ _ => Fz_nonneg _ _))
      · exact le_rfl
  linarith

/-- The constant of the point bound for pockets. -/
noncomputable def Ck (k : ℕ) : ℝ := 300 / 8 * ((k : ℝ) + 1) ^ 4 / 2 ^ k

lemma Ck_nonneg (k : ℕ) : 0 ≤ Ck k := by unfold Ck; positivity

/-- Point bound for marked pockets: `mu k (n + 1) ≤ Ck k · n^(-3/2)`. -/
lemma mu_succ_le (k n : ℕ) (hk : 1 ≤ k) : mu k (n + 1) ≤ Ck k * Bf n := by
  rw [mu_succ]
  have key : ∀ d ∈ range (n + 1), (if k ≤ d then ((d : ℝ) + 1) / 4 * Rw d n else 0) ≤
      Bf n / 8 * (if k ≤ d then ((d : ℝ) + 1) ^ 4 / 2 ^ d else 0) := by
    intro d hd
    rw [mem_range] at hd
    split_ifs with h
    · have hd1 : 1 ≤ d := le_trans hk h
      rw [Rw_eq, if_pos (by omega)]
      have hF := Fz_le d hd1 (n - d)
      rw [show ((n - d : ℕ) : ℝ) + d = n by rw [Nat.cast_sub (by omega)]; ring] at hF
      have hd0 : (0 : ℝ) ≤ d := by positivity
      have hB : 0 ≤ Bf n := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [Bf]
        · exact (Bf_pos (by exact_mod_cast hn)).le
      calc ((d : ℝ) + 1) / 4 * ((1 / 4 : ℝ) ^ d * Fz d (n - d))
          ≤ ((d : ℝ) + 1) / 4 * ((1 / 4 : ℝ) ^ d * (1 / 2 * (d : ℝ) ^ 3 * 2 ^ d * Bf n)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF (by positivity)) (by positivity)
        _ = Bf n / 8 * (((d : ℝ) + 1) * (d : ℝ) ^ 3 / 2 ^ d) := by
            rw [show (1 / 4 : ℝ) ^ d * (1 / 2 * (d : ℝ) ^ 3 * 2 ^ d * Bf n) =
              ((1 / 4 : ℝ) ^ d * 2 ^ d) * (1 / 2 * (d : ℝ) ^ 3 * Bf n) by ring,
              show (1 / 4 : ℝ) ^ d * 2 ^ d = 1 / 2 ^ d by
            rw [← mul_pow, show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num, one_div_pow]]
            ring
        _ ≤ Bf n / 8 * (((d : ℝ) + 1) ^ 4 / 2 ^ d) := by
            refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity))
              (by positivity)
            have : (d : ℝ) ^ 3 ≤ ((d : ℝ) + 1) ^ 3 := pow_le_pow_left₀ hd0 (by linarith) 3
            nlinarith
    · simp
  refine (sum_le_sum key).trans ?_
  rw [← mul_sum]
  have hB : 0 ≤ Bf n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Bf]
    · exact (Bf_pos (by exact_mod_cast hn)).le
  calc Bf n / 8 * ∑ d ∈ range (n + 1), (if k ≤ d then ((d : ℝ) + 1) ^ 4 / 2 ^ d else 0)
      ≤ Bf n / 8 * (300 * ((k : ℝ) + 1) ^ 4 / 2 ^ k) :=
        mul_le_mul_of_nonneg_left (sum_pow4_le k (n + 1)) (by positivity)
    _ = Ck k * Bf n := by unfold Ck; ring

end GW
