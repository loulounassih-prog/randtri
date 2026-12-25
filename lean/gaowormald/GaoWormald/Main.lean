import GaoWormald.Poisson

/-!
# The Gao–Wormald theorem

`master`: an explicit bound on `|P_m(maxDeg < k) - (1 - q k)^(m + 2)|` for all parameters.
`regime`: in the range `η ≤ (m + 2) q k ≤ Λ`, with `L = (k + 1)^10`, it tends to `0`.
`gao_wormald`: the theorem, for all `k` at once, by monotonicity in `k`.
-/

open Finset

namespace GW

/-! ## Comparing powers -/

lemma abs_pow_sub_pow_le {a b : ℝ} (ha0 : 0 ≤ a) (_ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (N : ℕ) : |a ^ N - b ^ N| ≤ N * |a - b| := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : a ^ (N + 1) - b ^ (N + 1) = a * (a ^ N - b ^ N) + b ^ N * (a - b) := by ring
    rw [e]
    calc |a * (a ^ N - b ^ N) + b ^ N * (a - b)|
        ≤ |a * (a ^ N - b ^ N)| + |b ^ N * (a - b)| := abs_add_le _ _
      _ = a * |a ^ N - b ^ N| + b ^ N * |a - b| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg (pow_nonneg hb0 N)]
      _ ≤ 1 * (N * |a - b|) + 1 * |a - b| := by
          gcongr
          exact pow_le_one₀ hb0 hb1
      _ = ((N + 1 : ℕ) : ℝ) * |a - b| := by push_cast; ring

lemma one_sub_pow_ge {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (N : ℕ) : 1 - N * x ≤ (1 - x) ^ N := by
  have := one_add_mul_le_pow (a := -x) (by linarith) N
  rw [← sub_eq_add_neg] at this
  linarith

lemma card_Ipos (m L : ℕ) (h : 2 * L ≤ m) : (Ipos m L).card = m - 2 * L := by
  rw [Ipos, Nat.card_Ico]; omega

/-! ## The master inequality -/

/-- All error terms together. -/
noncomputable def errTot (m k L R D T : ℕ) : ℝ :=
  (2 * Sk k + 2 * L * Mk k +
      (6 * (m + 1) * (Ck k * (4 / Real.sqrt (3 * (L - 1 : ℕ) + 1))) +
        32 * Ck k * Real.sqrt (m + 1))) +
    (Ipos m L).card * (4 * L) * (Rat m (2 * L) * (qL k L ^ 2 + 2 * Bk k)) +
    errC m k L R +
    ((Ipos m L).card * (q D + 75 * ((k : ℝ) + 1) ^ 4 / 2 ^ k / Real.sqrt (3 * T + 1)) +
      (2 * L + 2) * q k)

theorem master (m k L R D T : ℕ) (hk : 1 ≤ k) (hL : 1 ≤ L) (hm1 : 1 ≤ m)
    (hmR : (2 * R + 3) * L ≤ m) (hkD : k ≤ D) (hDT : D * (T + 1) ≤ L) :
    |Pr m (fun t => maxDeg t < k) - (1 - q k) ^ (m + 2)| ≤ errTot m k L R D T := by
  have h2L : 2 * L ≤ m := le_trans (Nat.mul_le_mul_right _ (by omega)) hmR
  have hA := stepA m k L hk hL hm1
  have hB := stepB m k L hk h2L
  have hC := stepC m k L R hk hmR
  -- Step E
  set N := (Ipos m L).card
  set x := qL k L
  have hx0 : 0 ≤ x := qL_nonneg k L
  have hxq : x ≤ q k := qL_le k L hk
  have hq1 : q k ≤ 1 := q_le_one k
  have hq0 := (q_pos k).le
  have hxlow := sum_mu_ge k L D T hk hkD hDT
  rw [← qL_eq] at hxlow
  have hNval : N = m - 2 * L := card_Ipos m L h2L
  have hNm : N ≤ m + 2 := by omega
  have hE1 : |(1 - x) ^ N - (1 - q k) ^ N| ≤
      N * (q D + 75 * ((k : ℝ) + 1) ^ 4 / 2 ^ k / Real.sqrt (3 * T + 1)) := by
    refine (abs_pow_sub_pow_le (by linarith) (by linarith) (by linarith) (by linarith) N).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hE2 : |(1 - q k) ^ N - (1 - q k) ^ (m + 2)| ≤ (2 * L + 2) * q k := by
    have e : (1 - q k) ^ (m + 2) = (1 - q k) ^ N * (1 - q k) ^ (m + 2 - N) := by
      rw [← pow_add, Nat.add_sub_cancel' hNm]
    rw [e]
    have h1 : (1 - q k) ^ (m + 2 - N) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h2 := one_sub_pow_ge hq0 hq1 (m + 2 - N)
    have h3 : (0 : ℝ) ≤ (1 - q k) ^ N := pow_nonneg (by linarith) N
    have h4 : (1 - q k) ^ N ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hcast : ((m + 2 - N : ℕ) : ℝ) ≤ 2 * L + 2 := by
      have : m + 2 - N = 2 * L + 2 := by omega
      rw [this]; push_cast; rfl
    rw [abs_le]
    constructor
    · nlinarith
    · have : (1 - q k) ^ N - (1 - q k) ^ N * (1 - q k) ^ (m + 2 - N) ≤
          ((m + 2 - N : ℕ) : ℝ) * q k := by nlinarith
      nlinarith
  unfold errTot
  calc |Pr m (fun t => maxDeg t < k) - (1 - q k) ^ (m + 2)|
      ≤ |Pr m (fun t => maxDeg t < k) - Pr m (fun t => ∀ p ∈ Ipos m L, ¬ Ev k L p t)| +
        |Pr m (fun t => ∀ p ∈ Ipos m L, ¬ Ev k L p t) -
          Pr m (fun t => ∀ p ∈ Ipos m L, ¬ Ev' k L (Ipos m L) p t)| +
        |Pr m (fun t => ∀ p ∈ Ipos m L, ¬ Ev' k L (Ipos m L) p t) - (1 - x) ^ N| +
        (|(1 - x) ^ N - (1 - q k) ^ N| + |(1 - q k) ^ N - (1 - q k) ^ (m + 2)|) := by
        have := abs_sub_le (Pr m (fun t => maxDeg t < k))
          (Pr m (fun t => ∀ p ∈ Ipos m L, ¬ Ev k L p t)) ((1 - q k) ^ (m + 2))
        have := abs_sub_le (Pr m (fun t => ∀ p ∈ Ipos m L, ¬ Ev k L p t))
          (Pr m (fun t => ∀ p ∈ Ipos m L, ¬ Ev' k L (Ipos m L) p t)) ((1 - q k) ^ (m + 2))
        have := abs_sub_le (Pr m (fun t => ∀ p ∈ Ipos m L, ¬ Ev' k L (Ipos m L) p t))
          ((1 - x) ^ N) ((1 - q k) ^ (m + 2))
        have := abs_sub_le ((1 - x) ^ N) ((1 - q k) ^ N) ((1 - q k) ^ (m + 2))
        linarith
    _ ≤ _ := add_le_add (add_le_add (add_le_add hA hB) hC) (add_le_add hE1 hE2)

end GW
