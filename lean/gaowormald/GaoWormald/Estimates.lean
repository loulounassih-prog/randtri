import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Elementary estimates on Catalan numbers

`ζ m := catalan m / 4^m` is, up to a factor `2`, the probability that the critical binary
Galton–Watson tree has `m` internal nodes. We prove `ζ m ≍ (m + 1)^(-3/2)` with explicit
constants, the exact partial sums of `ζ`, and the ratio `ζ (m + 1) / ζ m`.
-/

open Finset

namespace GW

/-! ## Central binomial coefficients -/

lemma centralBinom_sq_mul_le (n : ℕ) : n.centralBinom ^ 2 * (3 * n + 1) ≤ 16 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.succ_mul_centralBinom_succ n
    have key : (n + 1) ^ 2 * ((n + 1).centralBinom ^ 2 * (3 * (n + 1) + 1)) ≤
        (n + 1) ^ 2 * 16 ^ (n + 1) := by
      have e : (n + 1) ^ 2 * ((n + 1).centralBinom ^ 2 * (3 * (n + 1) + 1)) =
          (2 * (2 * n + 1)) ^ 2 * n.centralBinom ^ 2 * (3 * n + 4) := by
        calc (n + 1) ^ 2 * ((n + 1).centralBinom ^ 2 * (3 * (n + 1) + 1))
            = ((n + 1) * (n + 1).centralBinom) ^ 2 * (3 * n + 4) := by ring
          _ = (2 * (2 * n + 1) * n.centralBinom) ^ 2 * (3 * n + 4) := by rw [h]
          _ = _ := by ring
      rw [e, pow_succ]
      have hp : (2 * (2 * n + 1)) ^ 2 * (3 * n + 4) ≤ 16 * ((n + 1) ^ 2 * (3 * n + 1)) := by
        nlinarith
      calc (2 * (2 * n + 1)) ^ 2 * n.centralBinom ^ 2 * (3 * n + 4)
          = ((2 * (2 * n + 1)) ^ 2 * (3 * n + 4)) * n.centralBinom ^ 2 := by ring
        _ ≤ (16 * ((n + 1) ^ 2 * (3 * n + 1))) * n.centralBinom ^ 2 :=
            Nat.mul_le_mul_right _ hp
        _ = (n + 1) ^ 2 * 16 * (n.centralBinom ^ 2 * (3 * n + 1)) := by ring
        _ ≤ (n + 1) ^ 2 * 16 * 16 ^ n := Nat.mul_le_mul_left _ ih
        _ = (n + 1) ^ 2 * (16 ^ n * 16) := by ring
    exact Nat.le_of_mul_le_mul_left key (by positivity)

lemma sixteen_pow_le (n : ℕ) (hn : 1 ≤ n) : 16 ^ n ≤ 4 * n * n.centralBinom ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h := Nat.succ_mul_centralBinom_succ n
    have key : (n + 1) * 16 ^ (n + 1) ≤ (n + 1) * (4 * (n + 1) * (n + 1).centralBinom ^ 2) := by
      have e : (n + 1) * (4 * (n + 1) * (n + 1).centralBinom ^ 2) =
          4 * (2 * (2 * n + 1)) ^ 2 * n.centralBinom ^ 2 := by
        calc (n + 1) * (4 * (n + 1) * (n + 1).centralBinom ^ 2)
            = 4 * ((n + 1) * (n + 1).centralBinom) ^ 2 := by ring
          _ = 4 * (2 * (2 * n + 1) * n.centralBinom) ^ 2 := by rw [h]
          _ = _ := by ring
      rw [e, pow_succ]
      have hp : 16 * (n + 1) * (4 * n) ≤ 4 * (2 * (2 * n + 1)) ^ 2 := by nlinarith
      calc (n + 1) * (16 ^ n * 16) = 16 * (n + 1) * 16 ^ n := by ring
        _ ≤ 16 * (n + 1) * (4 * n * n.centralBinom ^ 2) := Nat.mul_le_mul_left _ ih
        _ = (16 * (n + 1) * (4 * n)) * n.centralBinom ^ 2 := by ring
        _ ≤ (4 * (2 * (2 * n + 1)) ^ 2) * n.centralBinom ^ 2 := Nat.mul_le_mul_right _ hp
    exact Nat.le_of_mul_le_mul_left key (by positivity)

/-! ## The sequence `ζ` -/

/-- `ζ m = catalan m / 4^m`. -/
noncomputable def ζ (m : ℕ) : ℝ := (catalan m : ℝ) / 4 ^ m

lemma catalan_pos' (m : ℕ) : 0 < catalan m := by
  have h := succ_mul_catalan_eq_centralBinom m
  have hc := Nat.centralBinom_pos m
  rcases Nat.eq_zero_or_pos (catalan m) with h0 | h0
  · rw [h0, mul_zero] at h; omega
  · exact h0

lemma ζ_pos (m : ℕ) : 0 < ζ m := by
  unfold ζ
  have := catalan_pos' m
  positivity

lemma ζ_eq (m : ℕ) : ζ m = (m.centralBinom : ℝ) / 4 ^ m / (m + 1) := by
  unfold ζ
  have h := succ_mul_catalan_eq_centralBinom m
  have h' : ((m : ℝ) + 1) * catalan m = m.centralBinom := by exact_mod_cast h
  have hm : (m + 1 : ℝ) ≠ 0 := by positivity
  rw [← h']
  field_simp

lemma ζ_succ (m : ℕ) : ζ (m + 1) = ζ m * ((2 * m + 1) / (2 * m + 4)) := by
  rw [ζ_eq, ζ_eq]
  have h := Nat.succ_mul_centralBinom_succ m
  have h' : ((m + 1 : ℕ) : ℝ) * (m + 1).centralBinom = 2 * (2 * m + 1) * m.centralBinom := by
    exact_mod_cast h
  have hm : (m + 1 : ℝ) ≠ 0 := by positivity
  have hc : ((m + 1).centralBinom : ℝ) = 2 * (2 * m + 1) * m.centralBinom / (m + 1) := by
    rw [eq_div_iff hm]; push_cast at h'; linarith
  rw [hc]
  push_cast
  field_simp
  ring

lemma ζ_succ_le (m : ℕ) : ζ (m + 1) ≤ ζ m := by
  rw [ζ_succ]
  have := ζ_pos m
  have : (2 * (m : ℝ) + 1) / (2 * m + 4) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  nlinarith

lemma ζ_antitone : Antitone ζ := antitone_nat_of_succ_le ζ_succ_le

/-- `ζ m ≤ (m + 1)^(-3/2)`. -/
lemma ζ_le (m : ℕ) : ζ m ≤ 1 / ((m + 1) * Real.sqrt (m + 1)) := by
  rw [ζ_eq]
  have hc := centralBinom_sq_mul_le m
  have hc' : ((m.centralBinom : ℝ)) ^ 2 * (3 * m + 1) ≤ 16 ^ m := by exact_mod_cast hc
  have h4 : (0 : ℝ) < 4 ^ m := by positivity
  have hs : 0 < Real.sqrt (m + 1) := Real.sqrt_pos.2 (by positivity)
  -- (c / 4^m) * sqrt (m+1) ≤ 1
  have key : (m.centralBinom : ℝ) / 4 ^ m * Real.sqrt (m + 1) ≤ 1 := by
    have hsq : (Real.sqrt (m + 1)) ^ 2 = m + 1 := Real.sq_sqrt (by positivity)
    have hx : 0 ≤ (m.centralBinom : ℝ) / 4 ^ m * Real.sqrt (m + 1) := by positivity
    have : ((m.centralBinom : ℝ) / 4 ^ m * Real.sqrt (m + 1)) ^ 2 ≤ 1 := by
      rw [mul_pow, div_pow, hsq, show ((4 : ℝ) ^ m) ^ 2 = 16 ^ m by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      nlinarith
    nlinarith
  have e : (m.centralBinom : ℝ) / 4 ^ m / (↑m + 1) =
      ((m.centralBinom : ℝ) / 4 ^ m * Real.sqrt (m + 1)) / ((↑m + 1) * Real.sqrt (↑m + 1)) := by
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_right key (by positivity)

/-- `ζ m ≥ (1/2) (m + 1)^(-3/2)`. -/
lemma le_ζ (m : ℕ) : 1 / (2 * ((m + 1) * Real.sqrt (m + 1))) ≤ ζ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [ζ]; norm_num
  rw [ζ_eq]
  have hc := sixteen_pow_le m hm
  have hc' : (16 : ℝ) ^ m ≤ 4 * m * (m.centralBinom : ℝ) ^ 2 := by exact_mod_cast hc
  have h4 : (0 : ℝ) < 4 ^ m := by positivity
  have hs : 0 < Real.sqrt (m + 1) := Real.sqrt_pos.2 (by positivity)
  have hsq : (Real.sqrt (m + 1)) ^ 2 = m + 1 := Real.sq_sqrt (by positivity)
  -- 1 ≤ 2 * (c / 4^m) * sqrt (m + 1)
  have key : 1 ≤ 2 * ((m.centralBinom : ℝ) / 4 ^ m) * Real.sqrt (m + 1) := by
    have hx : 0 ≤ 2 * ((m.centralBinom : ℝ) / 4 ^ m) * Real.sqrt (m + 1) := by positivity
    have : 1 ≤ (2 * ((m.centralBinom : ℝ) / 4 ^ m) * Real.sqrt (m + 1)) ^ 2 := by
      rw [mul_pow, mul_pow, div_pow, hsq, show ((4 : ℝ) ^ m) ^ 2 = 16 ^ m by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      rw [show (2 : ℝ) ^ 2 * ((m.centralBinom : ℝ) ^ 2 / 16 ^ m) * (↑m + 1)
        = 4 * (m.centralBinom : ℝ) ^ 2 * (↑m + 1) / 16 ^ m by ring]
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    nlinarith
  have e : (m.centralBinom : ℝ) / 4 ^ m / (↑m + 1) =
      (2 * ((m.centralBinom : ℝ) / 4 ^ m) * Real.sqrt (m + 1)) /
        (2 * ((↑m + 1) * Real.sqrt (↑m + 1))) := by
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_right key (by positivity)

/-! ## Partial sums -/

lemma sum_ζ (M : ℕ) : ∑ i ∈ range M, ζ i = 2 - 2 * (M.centralBinom : ℝ) / 4 ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ih]
    have h := Nat.succ_mul_centralBinom_succ M
    have h' : ((M + 1 : ℕ) : ℝ) * (M + 1).centralBinom = 2 * (2 * M + 1) * M.centralBinom := by
      exact_mod_cast h
    rw [ζ_eq]
    have hm : (M + 1 : ℝ) ≠ 0 := by positivity
    have hc : ((M + 1).centralBinom : ℝ) = 2 * (2 * M + 1) * M.centralBinom / (M + 1) := by
      rw [eq_div_iff hm]; push_cast at h'; linarith
    rw [hc, pow_succ]
    field_simp
    ring

lemma sum_ζ_le_two (M : ℕ) : ∑ i ∈ range M, ζ i ≤ 2 := by
  rw [sum_ζ]
  have : 0 ≤ 2 * (M.centralBinom : ℝ) / 4 ^ M := by positivity
  linarith

/-- `c_M / 4^M ≤ (3M + 1)^(-1/2)`. -/
lemma centralBinom_div_le (M : ℕ) :
    (M.centralBinom : ℝ) / 4 ^ M ≤ 1 / Real.sqrt (3 * M + 1) := by
  have hc := centralBinom_sq_mul_le M
  have hc' : ((M.centralBinom : ℝ)) ^ 2 * (3 * M + 1) ≤ 16 ^ M := by exact_mod_cast hc
  have hs : 0 < Real.sqrt (3 * M + 1) := Real.sqrt_pos.2 (by positivity)
  have hsq : (Real.sqrt (3 * M + 1)) ^ 2 = 3 * M + 1 := Real.sq_sqrt (by positivity)
  rw [le_div_iff₀ hs]
  have hx : 0 ≤ (M.centralBinom : ℝ) / 4 ^ M * Real.sqrt (3 * M + 1) := by positivity
  have : ((M.centralBinom : ℝ) / 4 ^ M * Real.sqrt (3 * M + 1)) ^ 2 ≤ 1 := by
    rw [mul_pow, div_pow, hsq, show ((4 : ℝ) ^ M) ^ 2 = 16 ^ M by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    linarith
  nlinarith

/-- The tail of `ζ`: `Σ_{M ≤ i < M'} ζ i ≤ 2 (3M + 1)^(-1/2)`. -/
lemma sum_ζ_Ico_le (M M' : ℕ) :
    ∑ i ∈ Ico M M', ζ i ≤ 2 / Real.sqrt (3 * M + 1) := by
  rcases le_or_gt M M' with h | h
  · rw [sum_Ico_eq_sub _ h, sum_ζ, sum_ζ]
    have h1 := centralBinom_div_le M
    have h2 : 0 ≤ 2 * (M'.centralBinom : ℝ) / 4 ^ M' := by positivity
    have e : 2 * (M.centralBinom : ℝ) / 4 ^ M = 2 * ((M.centralBinom : ℝ) / 4 ^ M) := by ring
    have e' : 2 / Real.sqrt (3 * M + 1) = 2 * (1 / Real.sqrt (3 * M + 1)) := by ring
    linarith
  · rw [Ico_eq_empty (by omega), sum_empty]
    positivity

/-! ## Ratios -/

/-- `ζ (a + J) ≤ ζ a`, and conversely `ζ a ≤ (1 + 3/(2a+1))^J ζ (a + J)`. -/
lemma ζ_le_mul_ζ_add (a J : ℕ) :
    ζ a ≤ (1 + 3 / (2 * a + 1)) ^ J * ζ (a + J) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [← add_assoc, ζ_succ, pow_succ]
    have hpos := ζ_pos (a + J)
    have hr : 1 ≤ (1 + 3 / (2 * (a : ℝ) + 1)) * ((2 * ((a + J : ℕ) : ℝ) + 1) /
        (2 * ((a + J : ℕ) : ℝ) + 4)) := by
      push_cast
      have ha : (0 : ℝ) ≤ a := by positivity
      have hJ : (0 : ℝ) ≤ J := by positivity
      rw [show (1 : ℝ) + 3 / (2 * a + 1) = (2 * a + 4) / (2 * a + 1) by field_simp; ring]
      rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
      nlinarith
    calc ζ a ≤ (1 + 3 / (2 * a + 1)) ^ J * ζ (a + J) := ih
      _ ≤ (1 + 3 / (2 * a + 1)) ^ J * ((1 + 3 / (2 * a + 1)) *
            ((2 * ((a + J : ℕ) : ℝ) + 1) / (2 * ((a + J : ℕ) : ℝ) + 4)) * ζ (a + J)) := by
          gcongr
          nlinarith
      _ = _ := by push_cast; ring

end GW
