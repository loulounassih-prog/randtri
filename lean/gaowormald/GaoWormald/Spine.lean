import GaoWormald.Basic
import GaoWormald.Estimates
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Spines, pockets and forests as weighted sums

Each tree `t` gets the weight `wt t = 4^(-numNodes t)`, so that the trees with `i` nodes weigh `ζ i`
in total. Two generating series organise the sums:

* `Zs = Σ ζ i X^i`; the coefficient `Fz K s` of `Zs^K` is the total weight of the forests of `K`
  trees with `s` nodes in all;
* `Ws = X Zs / 4`; the coefficient `Rw x i` of `Ws^x` is the weight of the trees with `i` nodes and
  right (or left) spine of length `x`.

The pocket of a vertex is the fringe subtree at its apex node; the pockets with a given pair of
spines `(x, y)` and `n + 1` nodes weigh `Rw (x + y) n / 4`.
-/

open Finset PowerSeries

namespace GW

/-! ## Weights -/

/-- The weight `4^(-numNodes t)` of a tree. -/
noncomputable def wt (t : BT) : ℝ := (1 / 4 : ℝ) ^ t.numNodes

lemma wt_pos (t : BT) : 0 < wt t := by unfold wt; positivity

lemma wt_node (l r : BT) : wt (.node () l r) = 1 / 4 * (wt l * wt r) := by
  simp only [wt, BinaryTree.numNodes, pow_succ, pow_add]; ring

lemma sum_wt_trees (i : ℕ) : ∑ t ∈ trees i, wt t = ζ i := by
  rw [sum_congr rfl (fun t ht => by rw [wt, mem_trees.1 ht]), sum_const, card_trees,
    nsmul_eq_mul, ζ, one_div, inv_pow, div_eq_mul_inv]

/-! ## Generating series -/

/-- `Σ ζ i X^i`. -/
noncomputable def Zs : PowerSeries ℝ := PowerSeries.mk ζ

/-- `X Zs / 4`. -/
noncomputable def Ws : PowerSeries ℝ := X * (C (1 / 4 : ℝ) * Zs)

/-- Weight of the forests of `K` trees with `s` nodes in all. -/
noncomputable def Fz (K s : ℕ) : ℝ := coeff s (Zs ^ K)

/-- Weight of the trees with `i` nodes and a spine of length `x`. -/
noncomputable def Rw (x i : ℕ) : ℝ := coeff i (Ws ^ x)

lemma Fz_zero (s : ℕ) : Fz 0 s = if s = 0 then 1 else 0 := by
  simp [Fz, coeff_one]

lemma Fz_succ (K s : ℕ) : Fz (K + 1) s = ∑ p ∈ antidiagonal s, ζ p.1 * Fz K p.2 := by
  rw [Fz, pow_succ', coeff_mul]
  simp [Zs, Fz, coeff_mk]

lemma Fz_add (x y s : ℕ) : ∑ p ∈ antidiagonal s, Fz x p.1 * Fz y p.2 = Fz (x + y) s := by
  rw [Fz, pow_add, coeff_mul]; rfl

lemma Fz_nonneg (K s : ℕ) : 0 ≤ Fz K s := by
  induction K generalizing s with
  | zero => rw [Fz_zero]; split_ifs <;> norm_num
  | succ K ih =>
    rw [Fz_succ]
    exact sum_nonneg fun p _ => mul_nonneg (ζ_pos _).le (ih _)

lemma Fz_one (s : ℕ) : Fz 1 s = ζ s := by
  rw [Fz_succ, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => ζ a * Fz 0 b)]
  rw [sum_eq_single s]
  · simp [Fz_zero]
  · intro b hb hbs
    rw [Fz_zero, if_neg (by rw [mem_range] at hb; omega), mul_zero]
  · intro h; exact absurd (self_mem_range_succ s) h

lemma Rw_eq (x i : ℕ) : Rw x i = if x ≤ i then (1 / 4 : ℝ) ^ x * Fz x (i - x) else 0 := by
  have h : Ws ^ x = X ^ x * (C ((1 / 4 : ℝ) ^ x) * Zs ^ x) := by
    simp only [Ws, mul_pow, map_pow]
  rw [Rw, h, coeff_X_pow_mul']
  split_ifs <;> simp only [coeff_C_mul, Fz]

lemma Rw_nonneg (x i : ℕ) : 0 ≤ Rw x i := by
  rw [Rw_eq]; split_ifs
  · exact mul_nonneg (by positivity) (Fz_nonneg _ _)
  · exact le_rfl

lemma Rw_add (x y n : ℕ) : ∑ p ∈ antidiagonal n, Rw x p.1 * Rw y p.2 = Rw (x + y) n := by
  rw [Rw, pow_add, coeff_mul]; rfl

lemma Rw_zero_succ (x : ℕ) : Rw (x + 1) 0 = 0 := by
  rw [Rw_eq, if_neg (by omega)]

lemma Rw_zero_left (i : ℕ) : Rw 0 i = if i = 0 then 1 else 0 := by
  simp [Rw, coeff_one]

lemma Rw_succ_succ (x n : ℕ) :
    Rw (x + 1) (n + 1) = 1 / 4 * ∑ p ∈ antidiagonal n, ζ p.1 * Rw x p.2 := by
  rw [Rw, pow_succ', Ws, mul_assoc, coeff_succ_X_mul, mul_assoc, coeff_C_mul, coeff_mul]
  simp only [Zs, coeff_mk]
  rfl

lemma Rw_succ_succ' (x n : ℕ) :
    Rw (x + 1) (n + 1) = 1 / 4 * ∑ p ∈ antidiagonal n, Rw x p.1 * ζ p.2 := by
  rw [Rw_succ_succ, ← Finset.Nat.sum_antidiagonal_swap]
  congr 1
  exact sum_congr rfl fun p _ => by simp [mul_comm]

/-! ## Spine sums -/

lemma sum_rightSpine (x i : ℕ) :
    ∑ t ∈ trees i, (if rightSpine t = x then wt t else 0) = Rw x i := by
  induction x generalizing i with
  | zero =>
    cases i with
    | zero => simp [trees, BinaryTree.treesOfNumNodesEq_zero, Rw_zero_left, wt]
    | succ n =>
      rw [sum_trees_succ, Rw_zero_left, if_neg (by omega)]
      exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by simp
  | succ x ih =>
    cases i with
    | zero => simp [trees, BinaryTree.treesOfNumNodesEq_zero, Rw_zero_succ x]
    | succ n =>
      rw [sum_trees_succ, Rw_succ_succ, mul_sum]
      refine sum_congr rfl fun p _ => ?_
      simp only [rightSpine_node, add_left_inj, wt_node]
      rw [← sum_wt_trees, ← ih, sum_mul, mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun r _ => ?_
      split_ifs <;> ring

lemma sum_leftSpine (y i : ℕ) :
    ∑ t ∈ trees i, (if leftSpine t = y then wt t else 0) = Rw y i := by
  induction y generalizing i with
  | zero =>
    cases i with
    | zero => simp [trees, BinaryTree.treesOfNumNodesEq_zero, Rw_zero_left, wt]
    | succ n =>
      rw [sum_trees_succ, Rw_zero_left, if_neg (by omega)]
      exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by simp
  | succ y ih =>
    cases i with
    | zero => simp [trees, BinaryTree.treesOfNumNodesEq_zero, Rw_zero_succ y]
    | succ n =>
      rw [sum_trees_succ, Rw_succ_succ', mul_sum]
      refine sum_congr rfl fun p _ => ?_
      simp only [leftSpine_node, add_left_inj, wt_node]
      rw [← sum_wt_trees, ← ih, sum_mul, mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun r _ => ?_
      split_ifs <;> ring

/-- The pockets with spines `(x, y)` and `n + 1` nodes weigh `Rw (x + y) n / 4`. -/
lemma sum_rootPair (x y n : ℕ) :
    ∑ t ∈ trees (n + 1), (if rootPair t = (x, y) then wt t else 0) = 1 / 4 * Rw (x + y) n := by
  rw [sum_trees_succ, ← Rw_add, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_rightSpine, ← sum_leftSpine, sum_mul, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  simp only [rootPair, Prod.mk.injEq, wt_node]
  split_ifs <;> simp_all

end GW
