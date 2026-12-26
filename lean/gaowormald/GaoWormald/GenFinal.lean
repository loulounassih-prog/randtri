import GaoWormald.GenMain
import GaoWormald.Final

/-!
# Rare vertices for a bounded target: the limit

For a target bounded by `k ≤ x + y ≤ K` that contains a pair with `x + y = k`, with
`(K + 1)^6 ≤ 2^k` and `(m + 2) qG ≤ Λ`, we take `T + 1 = (K + 1)^2 (k + 1)` and
`L = (K + 1)^3 (k + 1) + (k + 1)^10`. When `m` is large compared with `L`, every error term of
`masterG` is small when `k` is large; when `m` is not, both probabilities are close to `1`.
-/

open Finset Filter Topology

namespace GW.Gen

/-! ## Two small quantities -/

/-- The quantity `(k + 2)^18 / 2^(k/2)`. -/
noncomputable def Xk (k : ℕ) : ℝ := ((k : ℝ) + 2) ^ 18 / Real.sqrt (2 ^ k)

/-- The quantity `1 / √(k + 1)`. -/
noncomputable def Yk (k : ℕ) : ℝ := 1 / Real.sqrt ((k : ℝ) + 1)

lemma Xk_nonneg (k : ℕ) : 0 ≤ Xk k := by unfold Xk; positivity

lemma Yk_nonneg (k : ℕ) : 0 ≤ Yk k := by unfold Yk; positivity

lemma sqrt_two_pow_pos (k : ℕ) : 0 < Real.sqrt (2 ^ k) := Real.sqrt_pos.2 (by positivity)

lemma sqrt_two_pow_sq (k : ℕ) : Real.sqrt (2 ^ k) * Real.sqrt (2 ^ k) = 2 ^ k :=
  Real.mul_self_sqrt (by positivity)

lemma one_le_sqrt_two_pow (k : ℕ) : 1 ≤ Real.sqrt (2 ^ k) := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_le_sqrt (one_le_pow₀ (by norm_num))

lemma sqrt_two_pow_le (k : ℕ) : Real.sqrt (2 ^ k) ≤ 2 ^ k := by
  have h1 := one_le_sqrt_two_pow k
  have h2 := sqrt_two_pow_sq k
  nlinarith

/-- `(k + 2)^a / 2^k ≤ Xk k` for `a ≤ 18`. -/
lemma pow_div_two_pow_le_Xk (k a : ℕ) (ha : a ≤ 18) : ((k : ℝ) + 2) ^ a / 2 ^ k ≤ Xk k := by
  unfold Xk
  calc ((k : ℝ) + 2) ^ a / 2 ^ k ≤ ((k : ℝ) + 2) ^ 18 / 2 ^ k :=
        div_le_div_of_nonneg_right (k2_pow_mono k ha) (by positivity)
    _ ≤ ((k : ℝ) + 2) ^ 18 / Real.sqrt (2 ^ k) :=
        div_le_div_of_nonneg_left (by positivity) (sqrt_two_pow_pos k) (sqrt_two_pow_le k)

/-- `(k + 2)^a / 2^(k/2) ≤ Xk k` for `a ≤ 18`. -/
lemma pow_div_sqrt_le_Xk (k a : ℕ) (ha : a ≤ 18) :
    ((k : ℝ) + 2) ^ a / Real.sqrt (2 ^ k) ≤ Xk k :=
  div_le_div_of_nonneg_right (k2_pow_mono k ha) (sqrt_two_pow_pos k).le

lemma Xk_small (c ε : ℝ) (hε : 0 < ε) : ∃ K0 : ℕ, ∀ k ≥ K0, c * Xk k ≤ ε := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h := tendsto_pow_const_div_const_pow_of_one_lt 18 h1
  have h2 : Tendsto (fun k : ℕ => (((k + 2 : ℕ) : ℝ)) ^ 18 / Real.sqrt 2 ^ (k + 2)) atTop (𝓝 0) :=
    h.comp (tendsto_add_atTop_nat 2)
  have h3 : Tendsto (fun k : ℕ => |c| * 2 * ((((k + 2 : ℕ) : ℝ)) ^ 18 / Real.sqrt 2 ^ (k + 2)))
      atTop (𝓝 0) := by simpa using h2.const_mul (|c| * 2)
  obtain ⟨K0, hK0⟩ := eventually_atTop.1 ((tendsto_order.1 h3).2 ε hε)
  refine ⟨K0, fun k hk => ?_⟩
  have hk' := hK0 k hk
  have e1 : Real.sqrt (2 ^ k) = Real.sqrt 2 ^ k := by
    rw [show (2 : ℝ) ^ k = (Real.sqrt 2 ^ k) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)], Real.sqrt_sq (by positivity)]
  have e2 : Real.sqrt 2 ^ (k + 2) = 2 * Real.sqrt 2 ^ k := by
    rw [pow_add, Real.sq_sqrt (by norm_num)]; ring
  have hX : Xk k = 2 * ((((k + 2 : ℕ) : ℝ)) ^ 18 / Real.sqrt 2 ^ (k + 2)) := by
    unfold Xk
    rw [e1, e2]
    push_cast
    field_simp
  calc c * Xk k ≤ |c| * Xk k := mul_le_mul_of_nonneg_right (le_abs_self c) (Xk_nonneg k)
    _ = |c| * 2 * ((((k + 2 : ℕ) : ℝ)) ^ 18 / Real.sqrt 2 ^ (k + 2)) := by rw [hX]; ring
    _ ≤ ε := hk'.le

lemma Yk_small (c ε : ℝ) (hε : 0 < ε) : ∃ K0 : ℕ, ∀ k ≥ K0, c * Yk k ≤ ε := by
  obtain ⟨K0, hK0⟩ := exists_nat_gt ((|c| / ε) ^ 2)
  refine ⟨K0, fun k hk => ?_⟩
  have hk' : ((|c| / ε) ^ 2) < (k : ℝ) + 1 := by
    have : (K0 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hs : |c| / ε < Real.sqrt ((k : ℝ) + 1) := by
    rw [show |c| / ε = Real.sqrt ((|c| / ε) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_lt_sqrt (by positivity) hk'
  have hs0 : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  unfold Yk
  calc c * (1 / Real.sqrt ((k : ℝ) + 1)) ≤ |c| / Real.sqrt ((k : ℝ) + 1) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right (le_abs_self c) hs0.le
    _ ≤ ε := by
        rw [div_le_iff₀ hs0]
        rw [div_lt_iff₀ hε] at hs
        linarith

/-! ## When `m` is small: everything is close to `1` -/

/-- If a vertex is marked, some vertex has at least `k` diagonals. -/
lemma one_sub_Pr_NoMark_le (m k K : ℕ) (G : ℕ × ℕ → Bool) (hG : Bounded G k K) (hk : 1 ≤ k)
    (hm : 1 ≤ m) : 1 - Pr m (NoMark G) ≤ 2 * Sk k + m * Mk k := by
  have h := Pr_le_add m (fun _ => True) (NoMark G)
  rw [Pr_true] at h
  have hcov : ∀ t ∈ trees m, (True ∧ ¬ NoMark G t) →
      (k + 1 ≤ leftSpine t ∨ k + 1 ≤ rightSpine t) ∨ ∃ p ∈ range m, mk k (fringeAt t p) := by
    intro t ht ⟨_, hnm⟩
    have htm := mem_trees.1 ht
    by_cases hl : G (0, leftSpine t - 1) = true
    · have := hG _ _ hl; left; left; omega
    by_cases hr : G (rightSpine t - 1, 0) = true
    · have := hG _ _ hr; left; right; omega
    have : ∃ p < m, G (rootPair (fringeAt t p)) = true := by
      by_contra hc
      simp only [not_exists, not_and, Bool.not_eq_true] at hc hl hr
      exact hnm ⟨hl, hr, fun p hp => hc p (by omega)⟩
    obtain ⟨p, hpm, hp⟩ := this
    right; exact ⟨p, mem_range.2 hpm, mkG_mk hG hp⟩
  have h2 : Pr m (fun t => True ∧ ¬ NoMark G t) ≤ 2 * Sk k + m * Mk k := by
    calc _ ≤ _ := Pr_mono m hcov
      _ ≤ _ := Pr_or_le m _ _
      _ ≤ (Sk k + Sk k) + ∑ p ∈ range m, Pr m (fun t => mk k (fringeAt t p)) :=
          add_le_add ((Pr_or_le m _ _).trans
            (add_le_add (prob_leftSpine_le m k hm) (prob_rightSpine_le m k hm)))
            (Pr_exists_le m _ _)
      _ ≤ (Sk k + Sk k) + ∑ _p ∈ range m, Mk k :=
          add_le_add le_rfl (sum_le_sum fun p _ => prob_mk_le m p k hk)
      _ = 2 * Sk k + m * Mk k := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  linarith

/-- When `m` is small, both sides are close to `1`. -/
lemma caseA (m k K : ℕ) (G : ℕ × ℕ → Bool) (hG : Bounded G k K) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    |Pr m (NoMark G) - (1 - qG G K) ^ (m + 2)| ≤ 2 * Sk k + ((m : ℝ) + 2) * (Mk k + q k) := by
  have h1 := one_sub_Pr_NoMark_le m k K G hG hk hm
  have hP1 := Pr_le_one m (NoMark G)
  have hy0 := qG_nonneg G K
  have hy1 := qG_le_one hG
  have hyq := qG_le_q hG
  have hQ1 : (1 - qG G K) ^ (m + 2) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hQ := one_sub_pow_ge hy0 hy1 (m + 2)
  have hMk := Mk_nonneg k
  push_cast at hQ
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

/-! ## When `m` is large: the error terms -/

/-- The coefficient of `Xk k` in the error. -/
noncomputable def cX (Λ : ℝ) (R : ℕ) : ℝ :=
  (2 * R + 2) * Λ ^ (2 * R + 1) * (8 + (2 * R + 1) * 13000000 * Λ) + 7006 + 13002432 * Λ

lemma L_le (k K : ℕ) (hP : ((K : ℝ) + 1) ^ 3 ≤ Real.sqrt (2 ^ k)) :
    (((K + 1) ^ 3 * (k + 1) + (k + 1) ^ 10 : ℕ) : ℝ) ≤
      Real.sqrt (2 ^ k) * ((k : ℝ) + 2) + ((k : ℝ) + 2) ^ 10 := by
  push_cast
  have h1 : ((k : ℝ) + 1) ≤ (k : ℝ) + 2 := by linarith
  have h2 : ((k : ℝ) + 1) ^ 10 ≤ ((k : ℝ) + 2) ^ 10 := pow_le_pow_left₀ (by positivity) h1 10
  have h3 : ((K : ℝ) + 1) ^ 3 * ((k : ℝ) + 1) ≤ Real.sqrt (2 ^ k) * ((k : ℝ) + 2) :=
    mul_le_mul hP h1 (by positivity) (sqrt_two_pow_pos k).le
  linarith

lemma L_poly_le (k K a : ℕ) (ha : a ≤ 8) (hP : ((K : ℝ) + 1) ^ 3 ≤ Real.sqrt (2 ^ k)) :
    (((K + 1) ^ 3 * (k + 1) + (k + 1) ^ 10 : ℕ) : ℝ) * (((k : ℝ) + 2) ^ a / 2 ^ k) ≤ 2 * Xk k := by
  have hL := L_le k K hP
  set s := Real.sqrt (2 ^ k)
  have hs0 : 0 < s := sqrt_two_pow_pos k
  have hss : s * s = 2 ^ k := sqrt_two_pow_sq k
  have hpos : 0 ≤ ((k : ℝ) + 2) ^ a / 2 ^ k := by positivity
  have e1 : s * ((k : ℝ) + 2) * (((k : ℝ) + 2) ^ a / 2 ^ k) = ((k : ℝ) + 2) ^ (a + 1) / s := by
    rw [← hss, pow_succ]; field_simp
  have e2 : ((k : ℝ) + 2) ^ 10 * (((k : ℝ) + 2) ^ a / 2 ^ k) = ((k : ℝ) + 2) ^ (a + 10) / 2 ^ k := by
    rw [pow_add]; ring
  have h1 := pow_div_sqrt_le_Xk k (a + 1) (by omega)
  have h2 := pow_div_two_pow_le_Xk k (a + 10) (by omega)
  calc _ ≤ (s * ((k : ℝ) + 2) + ((k : ℝ) + 2) ^ 10) * (((k : ℝ) + 2) ^ a / 2 ^ k) :=
        mul_le_mul_of_nonneg_right hL hpos
    _ = ((k : ℝ) + 2) ^ (a + 1) / s + ((k : ℝ) + 2) ^ (a + 10) / 2 ^ k := by rw [add_mul, e1, e2]
    _ ≤ 2 * Xk k := by linarith

lemma sqrt_le_self' {Λ : ℝ} (hΛ : 1 ≤ Λ) : Real.sqrt Λ ≤ Λ := by
  calc Real.sqrt Λ ≤ Real.sqrt (Λ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = Λ := Real.sqrt_sq (by linarith)

set_option maxHeartbeats 2000000 in
/-- **The error terms** when `m` is large compared with `L`. -/
theorem errG_le (m k K R M : ℕ) (Λ : ℝ) (G : ℕ × ℕ → Bool) (hG : Bounded G k K) (hk : 1 ≤ k)
    (hΛ : 1 ≤ Λ) (hM : 6 ≤ M) (hP : ((K : ℝ) + 1) ^ 3 ≤ Real.sqrt (2 ^ k))
    (hm4 : (m : ℝ) + 2 ≤ 4 * Λ * 2 ^ k) (hmq : ((m : ℝ) + 2) * qG G K ≤ Λ)
    (hmL : M * ((2 * R + 3) * ((K + 1) ^ 3 * (k + 1) + (k + 1) ^ 10)) ≤ m) :
    errG m k K ((K + 1) ^ 3 * (k + 1) + (k + 1) ^ 10) R ((K + 1) ^ 2 * (k + 1) - 1) G ≤
      (Λ ^ (2 * R + 1) / (2 * R + 1).factorial + Λ ^ (2 * R + 2) / (2 * R + 2).factorial) +
        (2 * R + 2) * Λ ^ (2 * R + 1) * (6 / M) + cX Λ R * Xk k + 58369 * (Λ * Yk k) := by
  have hLpoly := fun a ha => L_poly_le k K a ha hP
  set L := (K + 1) ^ 3 * (k + 1) + (k + 1) ^ 10 with hLdef
  set T := (K + 1) ^ 2 * (k + 1) - 1 with hTdef
  clear_value L T
  set S := PkG G L with hSdef
  set N := (Ipos m L).card with hNdef
  set x := qS S with hxdef
  set y := qG G K with hydef
  set X := Xk k with hXdef
  set Y := Yk k with hYdef
  set s := Real.sqrt (2 ^ k) with hsdef
  have hs0 : 0 < s := sqrt_two_pow_pos k
  have hss : s * s = 2 ^ k := sqrt_two_pow_sq k
  have hX0 : 0 ≤ X := Xk_nonneg k
  have hY0 : 0 ≤ Y := Yk_nonneg k
  have hP2 : (0 : ℝ) < 2 ^ k := by positivity
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hL1 : 1 ≤ L := by have : 1 ≤ (k + 1) ^ 10 := Nat.one_le_pow _ _ (by omega); omega
  have hML : 18 * L ≤ m := by
    have h18 : 18 ≤ M * (2 * R + 3) := le_trans (by norm_num) (Nat.mul_le_mul hM (by omega : 3 ≤ 2 * R + 3))
    calc 18 * L ≤ (M * (2 * R + 3)) * L := Nat.mul_le_mul_right _ h18
      _ = M * ((2 * R + 3) * L) := by ring
      _ ≤ m := hmL
  have h2L : 2 * L ≤ m := by omega
  have hNval : N = m - 2 * L := card_Ipos m L h2L
  have hNm : (N : ℝ) ≤ (m : ℝ) + 2 := by
    have : N ≤ m := by omega
    have : (N : ℝ) ≤ m := by exact_mod_cast this
    linarith
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hy0 : 0 ≤ y := qG_nonneg G K
  have hxy : x ≤ y := qS_PkG_le hG hk L
  have hx0 : 0 ≤ x := qS_nonneg S
  have hyq : y ≤ q k := qG_le_q hG
  have hq := q_le' k
  have hyk : y ≤ ((k : ℝ) + 2) / 2 ^ k := hyq.trans hq
  have hNy : (N : ℝ) * y ≤ Λ := le_trans (mul_le_mul_of_nonneg_right hNm hy0) hmq
  have hNx : (N : ℝ) * x ≤ Λ := le_trans (mul_le_mul_of_nonneg_left hxy hN0) hNy
  have hNx0 : 0 ≤ (N : ℝ) * x := mul_nonneg hN0 hx0
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  -- the factors `Rat`
  have hRat2 : Rat m (2 * L) ≤ 2 := by
    have h := Rat_sub_one_le m (2 * L) (by omega)
    have : 6 * ((2 * L : ℕ) : ℝ) / m ≤ 1 := by
      rw [div_le_one hm0]
      have : 12 * L ≤ m := by omega
      push_cast; exact_mod_cast (by omega : 6 * (2 * L) ≤ m)
    linarith
  have hRatR : Rat m ((2 * R + 3) * L) - 1 ≤ 6 / M := by
    have h3 : 3 * ((2 * R + 3) * L) ≤ m :=
      le_trans (Nat.mul_le_mul_right _ (by omega)) hmL
    have h := Rat_sub_one_le m ((2 * R + 3) * L) h3
    refine h.trans ?_
    have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    rw [div_le_div_iff₀ hm0 hM0]
    have : ((M * ((2 * R + 3) * L) : ℕ) : ℝ) ≤ m := by exact_mod_cast hmL
    push_cast at this ⊢
    nlinarith
  have hRatR2 : Rat m ((2 * R + 3) * L) ≤ 2 := by
    have : (6 : ℝ) / M ≤ 1 := by
      rw [div_le_one (by exact_mod_cast (show 0 < M by omega))]
      exact_mod_cast hM
    linarith
  have hRat0 := one_le_Rat m (2 * L)
  have hRatR0 := one_le_Rat m ((2 * R + 3) * L)
  -- the pairs of close marked vertices
  have hBk := Bk_le' k
  have hBk0 := Bk_nonneg k
  have hW : (N : ℝ) * (x ^ 2 + 2 * Bk k) ≤ 800001 * Λ * (((k : ℝ) + 2) ^ 8 / 2 ^ k) := by
    have h1 : (N : ℝ) * x ^ 2 ≤ Λ * (((k : ℝ) + 2) ^ 8 / 2 ^ k) := by
      have : (N : ℝ) * x ^ 2 ≤ (N * y) * y := by
        have : x ^ 2 ≤ y * y := by nlinarith
        nlinarith
      have h8 : ((k : ℝ) + 2) / 2 ^ k ≤ ((k : ℝ) + 2) ^ 8 / 2 ^ k :=
        div_le_div_of_nonneg_right (by simpa using k2_pow_mono k (show 1 ≤ 8 by norm_num)) hP2.le
      nlinarith
    have h2 : (N : ℝ) * (2 * Bk k) ≤ 800000 * Λ * (((k : ℝ) + 2) ^ 8 / 2 ^ k) := by
      have : (N : ℝ) * (2 * Bk k) ≤ (4 * Λ * 2 ^ k) * (2 * (10 ^ 5 * ((k : ℝ) + 2) ^ 8 / (2 ^ k) ^ 2)) :=
        mul_le_mul (hNm.trans hm4) (by linarith) (by linarith) (by positivity)
      refine this.trans (le_of_eq ?_)
      field_simp
      ring
    nlinarith
  -- the terms
  have hA1 : 2 * Sk k ≤ 1800 * X := by
    have := Sk_le' k
    have := pow_div_two_pow_le_Xk k 4 (by norm_num)
    have e : 900 * ((k : ℝ) + 2) ^ 4 / 2 ^ k = 900 * (((k : ℝ) + 2) ^ 4 / 2 ^ k) := by ring
    linarith
  have hA2 : 2 * (L : ℝ) * Mk k ≤ 5200 * X := by
    have h1 := Mk_le' k
    have h2 := hLpoly 4 (by norm_num)
    have : 2 * (L : ℝ) * Mk k ≤ 2 * (L : ℝ) * (1300 * ((k : ℝ) + 2) ^ 4 / 2 ^ k) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have e : 2 * (L : ℝ) * (1300 * ((k : ℝ) + 2) ^ 4 / 2 ^ k) =
        2600 * ((L : ℝ) * (((k : ℝ) + 2) ^ 4 / 2 ^ k)) := by ring
    linarith
  have hA3 : 6 * ((m : ℝ) + 1) * (Ck k * (4 / Real.sqrt (3 * ((L - 1 : ℕ) : ℝ) + 1))) ≤
      58368 * (Λ * Y) := by
    have hsq : ((k : ℝ) + 1) ^ 5 ≤ Real.sqrt (3 * ((L - 1 : ℕ) : ℝ) + 1) := by
      refine sqrt_pow_ge k 5 _ ?_
      have hL' : (((k + 1) ^ 10 : ℕ) : ℝ) ≤ L := by exact_mod_cast (by omega : (k + 1) ^ 10 ≤ L)
      rw [Nat.cast_sub hL1]
      push_cast at hL' ⊢
      have : (1 : ℝ) ≤ L := by exact_mod_cast hL1
      linarith
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hfrac : 4 / Real.sqrt (3 * ((L - 1 : ℕ) : ℝ) + 1) ≤ 4 / ((k : ℝ) + 1) ^ 5 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
    have hCk := Ck_le' k
    have hm1 : (m : ℝ) + 1 ≤ 4 * Λ * 2 ^ k := by linarith
    have h1 : 6 * ((m : ℝ) + 1) * (Ck k * (4 / Real.sqrt (3 * ((L - 1 : ℕ) : ℝ) + 1))) ≤
        6 * (4 * Λ * 2 ^ k) * ((38 * ((k : ℝ) + 2) ^ 4 / 2 ^ k) * (4 / ((k : ℝ) + 1) ^ 5)) := by
      have hc0 := Ck_nonneg k
      refine mul_le_mul (by linarith) (mul_le_mul hCk hfrac (by positivity) (by positivity))
        (mul_nonneg hc0 (by positivity)) (by positivity)
    have e : 6 * (4 * Λ * 2 ^ k) * ((38 * ((k : ℝ) + 2) ^ 4 / 2 ^ k) * (4 / ((k : ℝ) + 1) ^ 5)) =
        3648 * Λ * (((k : ℝ) + 2) ^ 4 / ((k : ℝ) + 1) ^ 5) := by field_simp; ring
    have h2 : ((k : ℝ) + 2) ^ 4 / ((k : ℝ) + 1) ^ 5 ≤ 16 * Y := by
      have h4 : ((k : ℝ) + 2) ^ 4 ≤ 16 * ((k : ℝ) + 1) ^ 4 := by
        have : ((k : ℝ) + 2) ≤ 2 * ((k : ℝ) + 1) := by linarith
        calc ((k : ℝ) + 2) ^ 4 ≤ (2 * ((k : ℝ) + 1)) ^ 4 := pow_le_pow_left₀ (by positivity) this 4
          _ = 16 * ((k : ℝ) + 1) ^ 4 := by ring
      have hsk : Real.sqrt ((k : ℝ) + 1) ≤ (k : ℝ) + 1 := by
        have := sqrt_le_self' (show (1 : ℝ) ≤ (k : ℝ) + 1 by linarith)
        exact this
      have hsk0 : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.2 hk1
      calc ((k : ℝ) + 2) ^ 4 / ((k : ℝ) + 1) ^ 5 ≤ 16 * ((k : ℝ) + 1) ^ 4 / ((k : ℝ) + 1) ^ 5 :=
            div_le_div_of_nonneg_right h4 (by positivity)
        _ = 16 * (1 / ((k : ℝ) + 1)) := by field_simp
        _ ≤ 16 * Y := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact div_le_div_of_nonneg_left (by norm_num) hsk0 hsk
    have hΛ0 : 0 ≤ Λ := by linarith
    nlinarith
  have hA4 : 32 * Ck k * Real.sqrt ((m : ℝ) + 1) ≤ 2432 * (Λ * X) := by
    have hsm : Real.sqrt ((m : ℝ) + 1) ≤ 2 * Λ * s := by
      have h1 : Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt (4 * Λ * 2 ^ k) :=
        Real.sqrt_le_sqrt (by linarith)
      have h2 : Real.sqrt (4 * Λ * 2 ^ k) = 2 * Real.sqrt Λ * s := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h3 := sqrt_le_self' hΛ
      rw [h2] at h1
      nlinarith
    have hCk := Ck_le' k
    have hc0 := Ck_nonneg k
    have h1 : 32 * Ck k * Real.sqrt ((m : ℝ) + 1) ≤
        32 * (38 * ((k : ℝ) + 2) ^ 4 / 2 ^ k) * (2 * Λ * s) :=
      mul_le_mul (by linarith) hsm (Real.sqrt_nonneg _) (by positivity)
    have e : 32 * (38 * ((k : ℝ) + 2) ^ 4 / 2 ^ k) * (2 * Λ * s) =
        2432 * (Λ * (((k : ℝ) + 2) ^ 4 / s)) := by rw [← hss]; field_simp; ring
    have h2 := pow_div_sqrt_le_Xk k 4 (by norm_num)
    have hΛ0 : 0 ≤ Λ := by linarith
    nlinarith
  have hA5 : (N : ℝ) * (4 * L) * (Rat m (2 * L) * (x ^ 2 + 2 * Bk k)) ≤ 13000000 * (Λ * X) := by
    have h8 := hLpoly 8 le_rfl
    have hW0 : 0 ≤ (N : ℝ) * (x ^ 2 + 2 * Bk k) := by positivity
    have e : (N : ℝ) * (4 * L) * (Rat m (2 * L) * (x ^ 2 + 2 * Bk k)) =
        4 * L * Rat m (2 * L) * ((N : ℝ) * (x ^ 2 + 2 * Bk k)) := by ring
    rw [e]
    have h1 : 4 * (L : ℝ) * Rat m (2 * L) * ((N : ℝ) * (x ^ 2 + 2 * Bk k)) ≤
        4 * L * 2 * (800001 * Λ * (((k : ℝ) + 2) ^ 8 / 2 ^ k)) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hRat2 (by positivity)) hW hW0 (by positivity)
    have e2 : 4 * (L : ℝ) * 2 * (800001 * Λ * (((k : ℝ) + 2) ^ 8 / 2 ^ k)) =
        6400008 * Λ * ((L : ℝ) * (((k : ℝ) + 2) ^ 8 / 2 ^ k)) := by ring
    have hΛ0 : 0 ≤ Λ := by linarith
    nlinarith
  have hA6 : errC m S (Bk k) L R ≤
      (Λ ^ (2 * R + 1) / (2 * R + 1).factorial + Λ ^ (2 * R + 2) / (2 * R + 2).factorial) +
        (2 * R + 2) * Λ ^ (2 * R + 1) * (6 / M) +
        ((2 * R + 2) * Λ ^ (2 * R + 1) * (8 + (2 * R + 1) * 13000000 * Λ)) * X := by
    unfold errC
    have hmax : max 1 ((N : ℝ) * x) ^ (2 * R + 1) ≤ Λ ^ (2 * R + 1) :=
      pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) (max_le hΛ hNx) _
    have hin1 : 4 * (L : ℝ) * x ≤ 8 * X := by
      have h1 := hLpoly 1 (by norm_num)
      rw [pow_one] at h1
      have : 4 * (L : ℝ) * x ≤ 4 * ((L : ℝ) * (((k : ℝ) + 2) / 2 ^ k)) := by
        have := mul_le_mul_of_nonneg_left (hxy.trans hyk) (show (0 : ℝ) ≤ 4 * L by positivity)
        linarith
      linarith
    have hin2 : (2 * R + 1 : ℝ) * (4 * L) * Rat m ((2 * R + 3) * L) * N * (x ^ 2 + 2 * Bk k) ≤
        (2 * R + 1) * (13000000 * (Λ * X)) := by
      have h8 := hLpoly 8 le_rfl
      have hW0 : 0 ≤ (N : ℝ) * (x ^ 2 + 2 * Bk k) := by positivity
      have e : (2 * R + 1 : ℝ) * (4 * L) * Rat m ((2 * R + 3) * L) * N * (x ^ 2 + 2 * Bk k) =
          (2 * R + 1) * (4 * L * Rat m ((2 * R + 3) * L) * ((N : ℝ) * (x ^ 2 + 2 * Bk k))) := by ring
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 : 4 * (L : ℝ) * Rat m ((2 * R + 3) * L) * ((N : ℝ) * (x ^ 2 + 2 * Bk k)) ≤
          4 * L * 2 * (800001 * Λ * (((k : ℝ) + 2) ^ 8 / 2 ^ k)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hRatR2 (by positivity)) hW hW0 (by positivity)
      have hΛ0 : 0 ≤ Λ := by linarith
      nlinarith
    have hinner : (Rat m ((2 * R + 3) * L) - 1) + 4 * L * x +
        (2 * R + 1) * (4 * L) * Rat m ((2 * R + 3) * L) * N * (x ^ 2 + 2 * Bk k) ≤
        6 / M + 8 * X + (2 * R + 1) * 13000000 * (Λ * X) := by linarith
    have hinner0 : 0 ≤ (Rat m ((2 * R + 3) * L) - 1) + 4 * L * x +
        (2 * R + 1) * (4 * L) * Rat m ((2 * R + 3) * L) * N * (x ^ 2 + 2 * Bk k) := by
      have : 0 ≤ (2 * R + 1 : ℝ) * (4 * L) * Rat m ((2 * R + 3) * L) * N * (x ^ 2 + 2 * Bk k) := by
        positivity
      have : 0 ≤ 4 * (L : ℝ) * x := by positivity
      linarith
    have hfirst : (2 * R + 2 : ℝ) * max 1 ((N : ℝ) * x) ^ (2 * R + 1) *
        ((Rat m ((2 * R + 3) * L) - 1) + 4 * L * x +
          (2 * R + 1) * (4 * L) * Rat m ((2 * R + 3) * L) * N * (x ^ 2 + 2 * Bk k)) ≤
        (2 * R + 2) * Λ ^ (2 * R + 1) * (6 / M + 8 * X + (2 * R + 1) * 13000000 * (Λ * X)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hmax (by positivity)) hinner hinner0 (by positivity)
    have hf1 : ((N : ℝ) * x) ^ (2 * R + 1) / (2 * R + 1).factorial ≤
        Λ ^ (2 * R + 1) / (2 * R + 1).factorial :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hNx0 hNx _) (by positivity)
    have hf2 : ((N : ℝ) * x) ^ (2 * R + 2) / (2 * R + 2).factorial ≤
        Λ ^ (2 * R + 2) / (2 * R + 2).factorial :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hNx0 hNx _) (by positivity)
    have e : (2 * R + 2 : ℝ) * Λ ^ (2 * R + 1) * (6 / M + 8 * X + (2 * R + 1) * 13000000 * (Λ * X)) =
        (2 * R + 2) * Λ ^ (2 * R + 1) * (6 / M) +
          ((2 * R + 2) * Λ ^ (2 * R + 1) * (8 + (2 * R + 1) * 13000000 * Λ)) * X := by ring
    linarith
  have hA7 : (N : ℝ) * (y * (K / Real.sqrt (3 * T + 1))) + (2 * L + 2) * y ≤ Λ * Y + 6 * X := by
    have hT : ((T : ℕ) : ℝ) + 1 = ((K : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) := by
      have : 1 ≤ (K + 1) ^ 2 * (k + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
      rw [hTdef, Nat.cast_sub this]; push_cast; ring
    have hsT : ((K : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) ≤ Real.sqrt (3 * T + 1) := by
      have h1 : Real.sqrt (((K : ℝ) + 1) ^ 2 * ((k : ℝ) + 1)) =
          ((K : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      rw [← h1, ← hT]
      have hT0 : (0 : ℝ) ≤ T := by positivity
      exact Real.sqrt_le_sqrt (by linarith)
    have hsk0 : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hKY : (K : ℝ) / Real.sqrt (3 * T + 1) ≤ Y := by
      have h0 : 0 < ((K : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) := by positivity
      calc (K : ℝ) / Real.sqrt (3 * T + 1) ≤ (K : ℝ) / (((K : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) :=
            div_le_div_of_nonneg_left (by positivity) h0 hsT
        _ ≤ ((K : ℝ) + 1) / (((K : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) :=
            div_le_div_of_nonneg_right (by linarith) h0.le
        _ = Y := by rw [hYdef, Yk]; field_simp
    have hKY0 : 0 ≤ (K : ℝ) / Real.sqrt (3 * T + 1) := by positivity
    have h1 : (N : ℝ) * (y * (K / Real.sqrt (3 * T + 1))) ≤ Λ * Y := by
      rw [← mul_assoc]
      exact mul_le_mul hNy hKY hKY0 (by linarith)
    have h2 : (2 * (L : ℝ) + 2) * y ≤ 6 * X := by
      have hl := hLpoly 1 (by norm_num)
      rw [pow_one] at hl
      have hk1 := pow_div_two_pow_le_Xk k 1 (by norm_num)
      rw [pow_one] at hk1
      have : (2 * (L : ℝ) + 2) * y ≤ (2 * (L : ℝ) + 2) * (((k : ℝ) + 2) / 2 ^ k) :=
        mul_le_mul_of_nonneg_left hyk (by positivity)
      have e : (2 * (L : ℝ) + 2) * (((k : ℝ) + 2) / 2 ^ k) =
          2 * ((L : ℝ) * (((k : ℝ) + 2) / 2 ^ k)) + 2 * (((k : ℝ) + 2) / 2 ^ k) := by ring
      linarith
    linarith
  -- all together
  unfold errG
  have ecX : cX Λ R * X = ((2 * R + 2) * Λ ^ (2 * R + 1) * (8 + (2 * R + 1) * 13000000 * Λ)) * X +
      7006 * X + 13002432 * (Λ * X) := by unfold cX; ring
  have e4L : (2 * (L : ℝ) * Mk k) = 2 * L * Mk k := rfl
  push_cast at hA1 hA2 hA3 hA4 hA5 hA6 hA7 ⊢
  linarith

/-! ## The limit for a bounded target -/

set_option maxHeartbeats 4000000 in
/-- **Rare vertices, for a bounded target.** If the target contains a pair with `x + y = k`, is
bounded by `k ≤ x + y ≤ K` with `(K + 1)^6 ≤ 2^k`, and `(m + 2) qG ≤ Λ`, then
`P(no marked vertex)` is close to `(1 - qG)^(m + 2)` as soon as `k` is large. -/
theorem rareG (Λ : ℝ) (hΛ : 1 ≤ Λ) (ε : ℝ) (hε : 0 < ε) :
    ∃ k0 : ℕ, ∀ m k K : ℕ, ∀ G : ℕ × ℕ → Bool, 1 ≤ m → Bounded G k K → k0 ≤ k →
      (∃ x y, x + y = k ∧ G (x, y) = true) → ((K : ℝ) + 1) ^ 6 ≤ 2 ^ k →
      ((m : ℝ) + 2) * qG G K ≤ Λ → |Pr m (NoMark G) - (1 - qG G K) ^ (m + 2)| ≤ ε := by
  obtain ⟨R, hR⟩ := ev_factorial Λ (ε / 4) (by linarith)
  set c6 : ℝ := (2 * R + 2) * Λ ^ (2 * R + 1) * 6 with hc6
  have hc60 : 0 ≤ c6 := by have : (0 : ℝ) ≤ Λ := by linarith
                           positivity
  obtain ⟨M0, hM0⟩ := exists_nat_ge (4 * c6 / ε)
  set M := max 6 M0 with hMdef
  have hM6 : 6 ≤ M := le_max_left _ _
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hMc : (2 * R + 2) * Λ ^ (2 * R + 1) * (6 / M) ≤ ε / 4 := by
    have h1 : 4 * c6 / ε ≤ M := hM0.trans (by exact_mod_cast le_max_right 6 M0)
    rw [div_le_iff₀ hε] at h1
    have : (2 * R + 2) * Λ ^ (2 * R + 1) * (6 / M) = c6 / M := by rw [hc6]; ring
    rw [this, div_le_iff₀ hMpos]
    linarith
  obtain ⟨k1, hk1⟩ := Xk_small (cX Λ R) (ε / 8) (by linarith)
  obtain ⟨k2, hk2⟩ := Yk_small (58369 * Λ) (ε / 8) (by linarith)
  set CA : ℝ := 1800 + 2604 * ((M : ℝ) * (2 * R + 3) + 2) with hCA
  obtain ⟨k3, hk3⟩ := Xk_small CA ε hε
  refine ⟨max 1 (max k1 (max k2 k3)), fun m k K G hm hG hk0 hpair hKk hmq => ?_⟩
  have hk : 1 ≤ k := le_trans (le_max_left _ _) hk0
  have hkk1 : k1 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk0
  have hkk2 : k2 ≤ k := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hk0
  have hkk3 : k3 ≤ k := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hk0
  -- `m + 2 ≤ 4 Λ 2^k`
  obtain ⟨x, y, hxy, hGxy⟩ := hpair
  have hqlow : 1 / 2 ^ (k + 2) ≤ qG G K := by
    have := pow_le_qG G (hG x y hGxy).2 hGxy
    rwa [hxy] at this
  have hm4 : (m : ℝ) + 2 ≤ 4 * Λ * 2 ^ k := by
    have h2 : (0 : ℝ) < 2 ^ (k + 2) := by positivity
    have : ((m : ℝ) + 2) * (1 / 2 ^ (k + 2)) ≤ Λ :=
      le_trans (mul_le_mul_of_nonneg_left hqlow (by positivity)) hmq
    rw [mul_one_div, div_le_iff₀ h2, pow_add] at this
    linarith
  have hP : ((K : ℝ) + 1) ^ 3 ≤ Real.sqrt (2 ^ k) := by
    rw [show ((K : ℝ) + 1) ^ 3 = Real.sqrt ((((K : ℝ) + 1) ^ 3) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by rw [← pow_mul]; exact hKk)
  set L := (K + 1) ^ 3 * (k + 1) + (k + 1) ^ 10 with hLdef
  have hL1 : 1 ≤ L := by have : 1 ≤ (k + 1) ^ 10 := Nat.one_le_pow _ _ (by omega); omega
  by_cases hbig : M * ((2 * R + 3) * L) ≤ m
  · -- `m` is large: the master inequality
    have hmR : (2 * R + 3) * L ≤ m := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hbig
    have hKT : (K + 1) * ((K + 1) ^ 2 * (k + 1) - 1 + 1) ≤ L := by
      have : 1 ≤ (K + 1) ^ 2 * (k + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
      rw [Nat.sub_add_cancel this, hLdef]
      calc (K + 1) * ((K + 1) ^ 2 * (k + 1)) = (K + 1) ^ 3 * (k + 1) := by ring
        _ ≤ _ := Nat.le_add_right _ _
    have h1 := masterG m k K L R ((K + 1) ^ 2 * (k + 1) - 1) G hG hk hL1 hm hmR hKT
    have h2 := errG_le m k K R M Λ G hG hk hΛ hM6 hP hm4 hmq hbig
    have h3 := hk1 k hkk1
    have h4 := hk2 k hkk2
    have e : 58369 * (Λ * Yk k) = 58369 * Λ * Yk k := by ring
    linarith
  · -- `m` is small: both sides are close to `1`
    have hA := caseA m k K G hG hk hm
    have hmL : (m : ℝ) + 2 ≤ ((M : ℝ) * (2 * R + 3) + 2) * L := by
      have : m < M * ((2 * R + 3) * L) := not_le.1 hbig
      have h' : ((m : ℕ) : ℝ) + 1 ≤ ((M * ((2 * R + 3) * L) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h'
      have : (1 : ℝ) ≤ L := by exact_mod_cast hL1
      nlinarith
    have hMq : Mk k + q k ≤ 1302 * (((k : ℝ) + 2) ^ 4 / 2 ^ k) := by
      have h1 := Mk_le' k
      have h2 := q_le' k
      have h3 : ((k : ℝ) + 2) / 2 ^ k ≤ ((k : ℝ) + 2) ^ 4 / 2 ^ k :=
        div_le_div_of_nonneg_right (by simpa using k2_pow_mono k (show 1 ≤ 4 by norm_num))
          (by positivity)
      have e : 1300 * ((k : ℝ) + 2) ^ 4 / 2 ^ k = 1300 * (((k : ℝ) + 2) ^ 4 / 2 ^ k) := by ring
      have hA0 : (0 : ℝ) ≤ ((k : ℝ) + 2) ^ 4 / 2 ^ k := by positivity
      linarith
    have hLX := L_poly_le k K 4 (by norm_num) hP
    rw [← hLdef] at hLX
    have hS := Sk_le' k
    have hSX := pow_div_two_pow_le_Xk k 4 (by norm_num)
    have hMq0 : 0 ≤ Mk k + q k := by have := Mk_nonneg k; have := q_pos k; linarith
    have hC0 : (0 : ℝ) ≤ (M : ℝ) * (2 * R + 3) + 2 := by positivity
    have h1 : ((m : ℝ) + 2) * (Mk k + q k) ≤
        ((M : ℝ) * (2 * R + 3) + 2) * (1302 * ((L : ℝ) * (((k : ℝ) + 2) ^ 4 / 2 ^ k))) := by
      calc ((m : ℝ) + 2) * (Mk k + q k) ≤ (((M : ℝ) * (2 * R + 3) + 2) * L) *
            (1302 * (((k : ℝ) + 2) ^ 4 / 2 ^ k)) := mul_le_mul hmL hMq hMq0 (by positivity)
        _ = _ := by ring
    have h2 : ((M : ℝ) * (2 * R + 3) + 2) * (1302 * ((L : ℝ) * (((k : ℝ) + 2) ^ 4 / 2 ^ k))) ≤
        ((M : ℝ) * (2 * R + 3) + 2) * (1302 * (2 * Xk k)) :=
      mul_le_mul_of_nonneg_left (by linarith) hC0
    have h3 := hk3 k hkk3
    have e1 : 900 * ((k : ℝ) + 2) ^ 4 / 2 ^ k = 900 * (((k : ℝ) + 2) ^ 4 / 2 ^ k) := by ring
    have e2 : CA * Xk k = 1800 * Xk k + ((M : ℝ) * (2 * R + 3) + 2) * (1302 * (2 * Xk k)) := by
      rw [hCA]; ring
    linarith

end GW.Gen
