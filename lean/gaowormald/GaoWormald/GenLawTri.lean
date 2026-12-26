import GaoWormald.GenLaw
import GaoWormald.GenTri

/-!
# The law of the number of marked vertices, for any common target (Theorem 3.1)

`rare_common_j`: for any target `G`, `P(cntMark G = j) = binP (m + 2) (pG G) j + o(1)` for each
`j ≤ J`, uniformly in `G`. `rare_common_tv`: the total variation distance between the law of the
number of marked vertices and the binomial law `Bin(m + 2, pG G)` tends to `0`.
`rare_common_tri_tv`: the same for uniform triangulations.
-/

open Finset

namespace GW.Gen

/-! ## Cutting the target -/

lemma pG_le_one (G : ℕ × ℕ → Bool) : pG G ≤ 1 := by
  rw [← tsum_wpair, pG]
  exact Summable.tsum_le_tsum (fun z => by split_ifs <;> simp [wpair_nonneg]) (summable_ind G)
    summable_wpair

lemma cut_err_le (m K : ℕ) (hmsK : (m : ℝ) + 2 ≤ Real.sqrt (2 ^ K)) :
    2 * Sk (K + 1) + m * Mk (K + 1) + ((m : ℝ) + 2) * q (K + 1) ≤ 3101 * Xk K := by
  have hs0 := sqrt_two_pow_pos K
  have hss := sqrt_two_pow_sq K
  have hP2 : (0 : ℝ) < 2 ^ K := by positivity
  have hK3 : (((K + 1 : ℕ) : ℝ) + 2) ^ 4 ≤ ((K : ℝ) + 2) ^ 18 := by
    push_cast
    have h1 : (K : ℝ) + 1 + 2 ≤ ((K : ℝ) + 2) ^ 2 := by nlinarith
    calc ((K : ℝ) + 1 + 2) ^ 4 ≤ (((K : ℝ) + 2) ^ 2) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
      _ = ((K : ℝ) + 2) ^ 8 := by ring
      _ ≤ ((K : ℝ) + 2) ^ 18 := k2_pow_mono K (by norm_num)
  have hA : (((K + 1 : ℕ) : ℝ) + 2) ^ 4 / 2 ^ (K + 1) ≤ Xk K / Real.sqrt (2 ^ K) := by
    rw [Xk, div_div, hss]
    exact div_le_div₀ (by positivity) hK3 hP2 (pow_le_pow_right₀ (by norm_num) (Nat.le_succ K))
  have hXs : Xk K / Real.sqrt (2 ^ K) ≤ Xk K := div_le_self (Xk_nonneg K)
    (one_le_sqrt_two_pow K)
  have hS := Sk_le' (K + 1)
  have hMk := Mk_le' (K + 1)
  have hq := q_le' (K + 1)
  have hq4 : ((((K + 1 : ℕ) : ℝ) + 2)) / 2 ^ (K + 1) ≤
      (((K + 1 : ℕ) : ℝ) + 2) ^ 4 / 2 ^ (K + 1) :=
    div_le_div_of_nonneg_right (by simpa using k2_pow_mono (K + 1) (show 1 ≤ 4 by norm_num))
      (by positivity)
  have hA0 : 0 ≤ (((K + 1 : ℕ) : ℝ) + 2) ^ 4 / 2 ^ (K + 1) := by positivity
  have hmm : (m : ℝ) ≤ (m : ℝ) + 2 := by linarith
  have h1 : 2 * Sk (K + 1) ≤ 1800 * Xk K := by
    have e : 900 * (((K + 1 : ℕ) : ℝ) + 2) ^ 4 / 2 ^ (K + 1) =
        900 * ((((K + 1 : ℕ) : ℝ) + 2) ^ 4 / 2 ^ (K + 1)) := by ring
    linarith
  have h2 : (m : ℝ) * Mk (K + 1) + ((m : ℝ) + 2) * q (K + 1) ≤ 1301 * Xk K := by
    have hMk0 := Mk_nonneg (K + 1)
    have hq0 := (q_pos (K + 1)).le
    have e : 1300 * (((K + 1 : ℕ) : ℝ) + 2) ^ 4 / 2 ^ (K + 1) =
        1300 * ((((K + 1 : ℕ) : ℝ) + 2) ^ 4 / 2 ^ (K + 1)) := by ring
    have h3 : (m : ℝ) * Mk (K + 1) + ((m : ℝ) + 2) * q (K + 1) ≤
        ((m : ℝ) + 2) * (1301 * ((((K + 1 : ℕ) : ℝ) + 2) ^ 4 / 2 ^ (K + 1))) := by
      have : (m : ℝ) * Mk (K + 1) ≤ ((m : ℝ) + 2) * Mk (K + 1) :=
        mul_le_mul_of_nonneg_right hmm hMk0
      nlinarith
    have h4 : ((m : ℝ) + 2) * (1301 * ((((K + 1 : ℕ) : ℝ) + 2) ^ 4 / 2 ^ (K + 1))) ≤
        Real.sqrt (2 ^ K) * (1301 * (Xk K / Real.sqrt (2 ^ K))) :=
      mul_le_mul hmsK (by linarith) (by positivity) hs0.le
    have e2 : Real.sqrt (2 ^ K) * (1301 * (Xk K / Real.sqrt (2 ^ K))) = 1301 * Xk K := by
      field_simp
    linarith
  linarith

lemma cntMark_trunc_eq (G : ℕ × ℕ → Bool) (K : ℕ) (t : BT) (h1 : leftSpine t ≤ K + 1)
    (h2 : rightSpine t ≤ K + 1)
    (h3 : ∀ p < t.numNodes, (rootPair (fringeAt t p)).1 + (rootPair (fringeAt t p)).2 ≤ K) :
    cntMark (trunc G K) t = cntMark G t := by
  have e : ∀ z : ℕ × ℕ, z.1 + z.2 ≤ K → trunc G K z = G z := fun z hz => by simp [trunc, hz]
  unfold cntMark
  rw [e _ (by simp only; omega), e _ (by simp only; omega)]
  congr 1
  refine congrArg card (filter_congr fun p hp => ?_)
  rw [e _ (h3 p (mem_range.1 hp))]

lemma Pr_trunc_ne_le (m K : ℕ) (G : ℕ × ℕ → Bool) (hm : 1 ≤ m) :
    Pr m (fun t => cntMark G t ≠ cntMark (trunc G K) t) ≤ 2 * Sk (K + 1) + m * Mk (K + 1) := by
  have hcov : ∀ t ∈ trees m, cntMark G t ≠ cntMark (trunc G K) t →
      (K + 1 + 1 ≤ leftSpine t ∨ K + 1 + 1 ≤ rightSpine t) ∨
        ∃ p ∈ range m, mk (K + 1) (fringeAt t p) := by
    intro t ht hne
    have htm := mem_trees.1 ht
    by_contra hc
    simp only [not_or, not_le, not_exists, not_and, mk, not_le] at hc
    obtain ⟨⟨hl, hr⟩, hp⟩ := hc
    exact hne (cntMark_trunc_eq G K t (by omega) (by omega)
      (fun p hpm => by have := hp p (mem_range.2 (by omega)); omega)).symm
  calc _ ≤ _ := Pr_mono m hcov
    _ ≤ _ := Pr_or_le m _ _
    _ ≤ (Sk (K + 1) + Sk (K + 1)) + ∑ p ∈ range m, Pr m (fun t => mk (K + 1) (fringeAt t p)) :=
        add_le_add ((Pr_or_le m _ _).trans
          (add_le_add (prob_leftSpine_le m (K + 1) hm) (prob_rightSpine_le m (K + 1) hm)))
          (Pr_exists_le m _ _)
    _ ≤ (Sk (K + 1) + Sk (K + 1)) + ∑ _p ∈ range m, Mk (K + 1) :=
        add_le_add le_rfl (sum_le_sum fun p _ => prob_mk_le m p (K + 1) (by omega))
    _ = 2 * Sk (K + 1) + m * Mk (K + 1) := by rw [sum_const, card_range, nsmul_eq_mul]; ring

lemma cntMark_false (G : ℕ × ℕ → Bool) (hG : ∀ z, G z = false) (t : BT) : cntMark G t = 0 := by
  rw [cntMark_eq_zero_iff]
  exact ⟨hG _, hG _, fun p _ => hG _⟩

lemma binP_zero_right (n j : ℕ) : binP n 0 j = if j = 0 then 1 else 0 := by
  unfold binP
  split_ifs with h
  · subst h; simp
  · rw [zero_pow h]; ring

/-! ## Exactly `j` marked vertices -/

set_option maxHeartbeats 4000000 in
/-- **Theorem 3.1 of the paper for one target, value by value.** -/
theorem rare_common_j (Λ : ℝ) (hΛ : 1 ≤ Λ) (J : ℕ) : ∀ ε > 0, ∃ M0 : ℕ, ∀ m ≥ M0,
    ∀ G : ℕ × ℕ → Bool, Real.log m ^ 9 * pG G ≤ 1 → ((m : ℝ) + 2) * pG G ≤ Λ → ∀ j ≤ J,
      |Pr m (fun t => cntMark G t = j) - binP (m + 2) (pG G) j| ≤ ε := by
  intro ε hε
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  set cJ : ℝ := 1 + 2 * Λ ^ J with hcJ
  have hcJ1 : 1 ≤ cJ := by have : 0 ≤ Λ ^ J := by positivity
                           linarith
  obtain ⟨k0, hk0⟩ := rareGj Λ hΛ (ε / 2) (by linarith) J
  obtain ⟨K1, hK1⟩ := Xk_small (3101 * cJ) (ε / 2) (by linarith)
  obtain ⟨M1, hM1⟩ := exists_nat_ge (Real.exp (max 26 (2 ^ (k0 + 2))))
  refine ⟨max (2 ^ K1) (max M1 1), fun m hm G hlog hmq j hjJ => ?_⟩
  have hmK1 : 2 ^ K1 ≤ m := le_trans (le_max_left _ _) hm
  have hmM1 : M1 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hm1 : 1 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlogm : max 26 (2 ^ (k0 + 2)) ≤ Real.log m := by
    rw [Real.le_log_iff_exp_le hm0]
    exact hM1.trans (by exact_mod_cast hmM1)
  have hlog26 : (26 : ℝ) ≤ Real.log m := le_trans (le_max_left _ _) hlogm
  have hlogk0 : (2 : ℝ) ^ (k0 + 2) ≤ Real.log m := le_trans (le_max_right _ _) hlogm
  -- the cutting level
  set K := 2 * Nat.log 2 (m + 2) + 2 with hKdef
  have hsq := cut_sq m
  rw [← hKdef] at hsq
  have hmsK : (m : ℝ) + 2 ≤ Real.sqrt (2 ^ K) := by
    rw [show (m : ℝ) + 2 = Real.sqrt (((m : ℝ) + 2) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt hsq
  have hKK1 : K1 ≤ K := by
    have := Nat.le_log_of_pow_le (b := 2) (by norm_num) (show 2 ^ K1 ≤ m + 2 by omega)
    omega
  have hKlog := cut_le_log m (by linarith)
  rw [← hKdef] at hKlog
  -- the cut target
  set Gc := trunc G K with hGc
  have hq1 : pG G - qG Gc K ≤ q (K + 1) := pG_sub_le G K
  have hq2 : qG Gc K ≤ pG G := qG_trunc_le G K
  have hqc0 : 0 ≤ qG Gc K := qG_nonneg Gc K
  have hp0 := pG_nonneg G
  have hp1 : pG G ≤ 1 := pG_le_one G
  -- the error of the cut
  have hcut := cut_err_le m K hmsK
  have hX := hK1 K hKK1
  -- comparing the binomial laws
  have hbin : |binP (m + 2) (qG Gc K) j - binP (m + 2) (pG G) j| ≤
      2 * Λ ^ J * (((m : ℝ) + 2) * q (K + 1)) := by
    refine (abs_binP_sub_binP_x hqc0 hq2 hp1 (m + 2) j).trans ?_
    push_cast
    have h1 : max 1 (((m : ℝ) + 2) * pG G) ^ j ≤ Λ ^ J :=
      (max_pow_mono _ hjJ).trans (pow_le_pow_left₀ (by positivity) (max_le hΛ hmq) J)
    have h2 : ((m : ℝ) + 2) * (pG G - qG Gc K) ≤ ((m : ℝ) + 2) * q (K + 1) :=
      mul_le_mul_of_nonneg_left hq1 (by positivity)
    have h3 : 0 ≤ ((m : ℝ) + 2) * (pG G - qG Gc K) := mul_nonneg (by positivity) (by linarith)
    have := mul_le_mul h1 h2 h3 (by positivity)
    linarith
  -- the cut event
  have hev : |Pr m (fun t => cntMark G t = j) - Pr m (fun t => cntMark Gc t = j)| ≤
      2 * Sk (K + 1) + m * Mk (K + 1) :=
    (Pr_eq_sub_le m j _ _).trans (Pr_trunc_ne_le m K G hm1)
  -- the main term
  have hmain : |Pr m (fun t => cntMark Gc t = j) - binP (m + 2) (qG Gc K) j| ≤ ε / 2 := by
    by_cases hempty : ∃ d, ∃ z : ℕ × ℕ, z.1 + z.2 = d ∧ Gc z = true
    · classical
      set k := Nat.find hempty with hkdef
      obtain ⟨z, hz, hGz⟩ := Nat.find_spec hempty
      have hbd : Bounded Gc k K := by
        intro x y hxy
        refine ⟨Nat.find_min' hempty ⟨(x, y), rfl, hxy⟩, trunc_bounded_above G K x y hxy⟩
      have hzK : z.1 + z.2 ≤ K := trunc_bounded_above G K z.1 z.2 hGz
      have hqk : 1 / 2 ^ (k + 2) ≤ qG Gc K := by
        have := pow_le_qG Gc (x := z.1) (y := z.2) hzK hGz
        rwa [hz] at this
      have h2k : Real.log m ^ 9 ≤ 2 ^ (k + 2) := by
        have h1 : Real.log m ^ 9 * (1 / 2 ^ (k + 2)) ≤ 1 :=
          le_trans (mul_le_mul_of_nonneg_left (hqk.trans hq2) (by positivity)) hlog
        rw [mul_one_div, div_le_one (by positivity)] at h1
        exact h1
      have hkk0 : k0 ≤ k := by
        have h1 : Real.log m ≤ Real.log m ^ 9 := by
          have : (1 : ℝ) ≤ Real.log m := by linarith
          calc Real.log m = Real.log m ^ 1 := (pow_one _).symm
            _ ≤ Real.log m ^ 9 := pow_le_pow_right₀ this (by norm_num)
        have h2 : (2 : ℝ) ^ (k0 + 2) ≤ 2 ^ (k + 2) := by linarith
        have := (pow_le_pow_iff_right₀ (show (1 : ℝ) < 2 by norm_num)).1 h2
        omega
      have hK6 : ((K : ℝ) + 1) ^ 6 ≤ 2 ^ k := by
        have hl0 : (0 : ℝ) ≤ Real.log m := by linarith
        have h1 : ((K : ℝ) + 1) ^ 6 ≤ (4 * Real.log m) ^ 6 := by
          push_cast at hKlog
          exact pow_le_pow_left₀ (by positivity) hKlog 6
        have h2 : (4 * Real.log m) ^ 6 ≤ Real.log m ^ 9 / 4 := by
          have h3 : (26 : ℝ) ^ 3 ≤ Real.log m ^ 3 := pow_le_pow_left₀ (by norm_num) hlog26 3
          have h4 : (0 : ℝ) ≤ Real.log m ^ 6 := by positivity
          have e : (4 * Real.log m) ^ 6 = 4096 * Real.log m ^ 6 := by ring
          have e2 : Real.log m ^ 9 = Real.log m ^ 3 * Real.log m ^ 6 := by ring
          rw [e, e2]
          nlinarith
        have h3 : Real.log m ^ 9 / 4 ≤ 2 ^ k := by
          rw [pow_add] at h2k
          linarith
        linarith
      have hmqc : ((m : ℝ) + 2) * qG Gc K ≤ Λ :=
        le_trans (mul_le_mul_of_nonneg_left hq2 (by positivity)) hmq
      exact hk0 m k K Gc hm1 hbd hkk0 ⟨z.1, z.2, hz, hGz⟩ hK6 hmqc j hjJ
    · simp only [not_exists, not_and] at hempty
      have hGc : ∀ z, Gc z = false := fun z => by
        by_contra h
        exact hempty _ z rfl (by simpa using h)
      have hq0 : qG Gc K = 0 := by
        unfold qG
        refine sum_eq_zero fun d _ => ?_
        have : cG Gc d = 0 := by
          unfold cG
          rw [card_eq_zero, filter_eq_empty_iff]
          intro p _ h; rw [hGc p] at h; exact Bool.false_ne_true h
        rw [this]; simp
      have hX0 : ∀ t, cntMark Gc t = 0 := cntMark_false Gc hGc
      rw [hq0, binP_zero_right]
      by_cases hj0 : j = 0
      · subst hj0
        have : Pr m (fun t => cntMark Gc t = 0) = 1 := by
          rw [← Pr_true m]
          unfold Pr; congr 3; ext t; simp [hX0 t]
        rw [this, if_pos rfl]; simp; linarith
      · have : Pr m (fun t => cntMark Gc t = j) = 0 := by
          unfold Pr
          rw [div_eq_zero_iff]; left
          rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
          intro t _ h; rw [hX0 t] at h; exact hj0 h.symm
        rw [this, if_neg hj0]; simp; linarith
  -- all together
  have hcJX : 2 * Sk (K + 1) + m * Mk (K + 1) + 2 * Λ ^ J * (((m : ℝ) + 2) * q (K + 1)) ≤ ε / 2 := by
    have hS0 := Sk_nonneg (K + 1)
    have hM0 := Mk_nonneg (K + 1)
    have hq0 := (q_pos (K + 1)).le
    have hΛJ : 0 ≤ Λ ^ J := by positivity
    have h1 : 0 ≤ 2 * Sk (K + 1) + m * Mk (K + 1) := by positivity
    have h2 : 0 ≤ ((m : ℝ) + 2) * q (K + 1) := by positivity
    have e : 3101 * cJ * Xk K = cJ * (3101 * Xk K) := by ring
    have h3 : cJ * (2 * Sk (K + 1) + m * Mk (K + 1) + ((m : ℝ) + 2) * q (K + 1)) ≤ cJ * (3101 * Xk K) :=
      mul_le_mul_of_nonneg_left hcut (by linarith)
    have h4 : 2 * Sk (K + 1) + m * Mk (K + 1) + 2 * Λ ^ J * (((m : ℝ) + 2) * q (K + 1)) ≤
        cJ * (2 * Sk (K + 1) + m * Mk (K + 1) + ((m : ℝ) + 2) * q (K + 1)) := by
      rw [hcJ]
      nlinarith
    linarith
  calc |Pr m (fun t => cntMark G t = j) - binP (m + 2) (pG G) j|
      ≤ |Pr m (fun t => cntMark G t = j) - Pr m (fun t => cntMark Gc t = j)| +
        |Pr m (fun t => cntMark Gc t = j) - binP (m + 2) (qG Gc K) j| +
        |binP (m + 2) (qG Gc K) j - binP (m + 2) (pG G) j| := by
        have := abs_sub_le (Pr m (fun t => cntMark G t = j)) (Pr m (fun t => cntMark Gc t = j))
          (binP (m + 2) (pG G) j)
        have := abs_sub_le (Pr m (fun t => cntMark Gc t = j)) (binP (m + 2) (qG Gc K) j)
          (binP (m + 2) (pG G) j)
        linarith
    _ ≤ (2 * Sk (K + 1) + m * Mk (K + 1)) + ε / 2 + 2 * Λ ^ J * (((m : ℝ) + 2) * q (K + 1)) :=
        add_le_add (add_le_add hev hmain) hbin
    _ ≤ ε := by linarith

/-! ## Total variation -/

/-- **Theorem 3.1 of the paper for one target.** The total variation distance between the law of
the number of marked vertices and the binomial law `Bin(m + 2, pG G)` tends to `0`, uniformly over
the targets with `(log m)^9 pG ≤ 1` and `(m + 2) pG ≤ Λ`. -/
theorem rare_common_tv (Λ : ℝ) (hΛ : 1 ≤ Λ) : ∀ ε > 0, ∃ M0 : ℕ, ∀ m ≥ M0,
    ∀ G : ℕ × ℕ → Bool, Real.log m ^ 9 * pG G ≤ 1 → ((m : ℝ) + 2) * pG G ≤ Λ →
      ∑ j ∈ range (m + 2 + 1), |Pr m (fun t => cntMark G t = j) - binP (m + 2) (pG G) j| ≤ ε := by
  intro ε hε
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  -- the tail of the binomial law
  have h := FloorSemiring.tendsto_pow_div_factorial_atTop Λ
  obtain ⟨J0, hJ0⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 h).2 (ε / 4) (by linarith))
  set J := J0 with hJ
  have hJt : Λ ^ (J + 1) / (J + 1).factorial < ε / 4 := hJ0 (J + 1) (by omega)
  obtain ⟨M0, hM0⟩ := rare_common_j Λ hΛ J (ε / (4 * (J + 1))) (by positivity)
  refine ⟨M0, fun m hm G hlog hmq => ?_⟩
  have hp0 := pG_nonneg G
  have hp1 : pG G ≤ 1 := pG_le_one G
  set a : ℕ → ℝ := fun j => Pr m (fun t => cntMark G t = j)
  set b : ℕ → ℝ := fun j => binP (m + 2) (pG G) j
  have hsa : ∑ j ∈ range (m + 2 + 1), a j = 1 :=
    sum_Pr_eq m (m + 2) (cntMark G) fun t ht => by
      have := cntMark_le G t; rw [mem_trees.1 ht] at this; exact this
  have hsb : ∑ j ∈ range (m + 2 + 1), b j = 1 := sum_binP (m + 2) (pG G)
  have htv := tv_le (m + 2) J a b (fun j => Pr_nonneg m _) (fun j => binP_nonneg hp0 hp1 _ j) hsa hsb
  have hlow : ∑ j ∈ (range (m + 2 + 1)).filter (fun j => j ≤ J), |a j - b j| ≤ ε / 4 := by
    calc ∑ j ∈ (range (m + 2 + 1)).filter (fun j => j ≤ J), |a j - b j|
        ≤ ∑ _j ∈ (range (m + 2 + 1)).filter (fun j => j ≤ J), ε / (4 * (J + 1)) :=
          sum_le_sum fun j hj => hM0 m hm G hlog hmq j (mem_filter.1 hj).2
      _ = ((range (m + 2 + 1)).filter (fun j => j ≤ J)).card * (ε / (4 * (J + 1))) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (J + 1) * (ε / (4 * (J + 1))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : ((range (m + 2 + 1)).filter (fun j => j ≤ J)).card ≤ J + 1 := by
            calc _ ≤ (range (J + 1)).card := card_le_card fun j hj => by
                  rw [mem_filter] at hj; rw [mem_range]; omega
              _ = J + 1 := card_range _
          exact_mod_cast this
      _ = ε / 4 := by field_simp
  have hhigh : ∑ j ∈ (range (m + 2 + 1)).filter (fun j => J < j), b j ≤ ε / 4 := by
    refine (binP_tail_le hp0 hp1 (m + 2) J).trans ?_
    have h1 : (((m + 2 : ℕ) : ℝ) * pG G) ^ (J + 1) ≤ Λ ^ (J + 1) := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      push_cast; exact hmq
    have h2 := div_le_div_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (J + 1).factorial)
    linarith
  linarith

end GW.Gen

namespace GW

/-! ## For triangulations -/

/-- The number of vertices of `D` marked by `G`. -/
def markTri (G : ℕ × ℕ → Bool) (n : ℕ) (D : Finset (ℕ × ℕ)) : ℕ :=
  ((Icc 1 n).filter fun v => G (pairTri D v) = true).card

lemma pairTri_first (t : BT) : pairTri (tri t 1) 1 = (0, leftSpine t - 1) := by
  simp only [pairTri, degLo_tri_first, degHi_tri_first]

lemma pairTri_last (t : BT) : pairTri (tri t 1) (t.numNodes + 2) = (rightSpine t - 1, 0) := by
  have h1 := degLo_tri_last t 1
  have h2 := degHi_tri_last t 1
  rw [show 1 + t.numNodes + 1 = t.numNodes + 2 by ring] at h1 h2
  simp only [pairTri, h1, h2]

lemma pairTri_mid (t : BT) (p : ℕ) (hp : p < t.numNodes) :
    pairTri (tri t 1) (p + 2) = rootPair (fringeAt t p) := by
  have := pair_tri_mid t 1 p hp
  rw [show 1 + p + 1 = p + 2 by ring] at this
  exact this

lemma markTri_tri (G : ℕ × ℕ → Bool) (t : BT) :
    markTri G (t.numNodes + 2) (tri t 1) = Gen.cntMark G t := by
  unfold markTri Gen.cntMark
  set f : ℕ → ℕ := fun v => if G (pairTri (tri t 1) v) = true then 1 else 0 with hf
  rw [card_filter, card_filter]
  have e1 : ∑ v ∈ Icc 1 (t.numNodes + 2), f v =
      f 1 + ∑ k ∈ range t.numNodes, f (k + 2) + f (t.numNodes + 2) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range,
      show t.numNodes + 2 + 1 - 1 = t.numNodes + 1 + 1 by omega, sum_range_succ, sum_range_succ']
    simp only [add_zero, show ∀ k, 1 + (k + 1) = k + 2 from fun k => by ring]
    ring
  rw [e1]
  have e2 : ∑ k ∈ range t.numNodes, f (k + 2) =
      ∑ k ∈ range t.numNodes, (if G (rootPair (fringeAt t k)) = true then 1 else 0) := by
    refine sum_congr rfl fun k hk => ?_
    simp only [hf, pairTri_mid t k (mem_range.1 hk)]
  rw [e2]
  have e3 : f 1 = if G (0, leftSpine t - 1) = true then 1 else 0 := by
    simp only [hf, pairTri_first]
  have e4 : f (t.numNodes + 2) = if G (rightSpine t - 1, 0) = true then 1 else 0 := by
    simp only [hf, pairTri_last]
  rw [e3, e4]
  ring

lemma card_Tri_markTri (G : ℕ × ℕ → Bool) (m j : ℕ) :
    ((Tri (m + 2)).filter (fun D => markTri G (m + 2) D = j)).card =
      ((trees m).filter (fun t => Gen.cntMark G t = j)).card := by
  rw [Tri_eq_image, filter_image]
  rw [card_image_of_injOn ((tri_injOn m).mono (by simp only [coe_filter]; intro t ht; exact ht.1))]
  congr 1
  ext t
  simp only [mem_filter]
  constructor
  · rintro ⟨ht, h⟩
    refine ⟨ht, ?_⟩
    rw [← mem_trees.1 ht, markTri_tri] at h
    exact h
  · rintro ⟨ht, h⟩
    refine ⟨ht, ?_⟩
    rw [← mem_trees.1 ht, markTri_tri]
    exact h

/-- **Theorem 3.1 of the paper (one common target) for triangulations.** For a uniform
triangulation of the convex `n`-gon and any target `G`, with `pG G = ∑_{(x, y) ∈ G} 2^-(x+y+2)`,
`(log n)^9 pG ≤ 1` and `n pG ≤ Λ`, the total variation distance between the law of the number of
marked vertices and `Bin(n, pG G)` tends to `0`, uniformly in `G`. -/
theorem rare_common_tri_tv (Λ : ℝ) (hΛ : 1 ≤ Λ) : ∀ ε > 0, ∃ N0 : ℕ, ∀ n ≥ N0,
    ∀ G : ℕ × ℕ → Bool, Real.log n ^ 9 * Gen.pG G ≤ 1 → (n : ℝ) * Gen.pG G ≤ Λ →
      ∑ j ∈ range (n + 1), |(((Tri n).filter (fun D => markTri G n D = j)).card : ℝ) / (Tri n).card -
        binP n (Gen.pG G) j| ≤ ε := by
  intro ε hε
  obtain ⟨M0, hM0⟩ := Gen.rare_common_tv Λ hΛ ε hε
  refine ⟨M0 + 3, fun n hn G hlog hmq => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hp0 := Gen.pG_nonneg G
  have hlog' : Real.log m ^ 9 * Gen.pG G ≤ 1 := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have h0 : 0 ≤ Real.log m := Real.log_nonneg hm1
    have h1 : Real.log m ≤ Real.log ((m + 2 : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) (by push_cast; linarith)
    have : Real.log m ^ 9 ≤ Real.log ((m + 2 : ℕ) : ℝ) ^ 9 := pow_le_pow_left₀ h0 h1 9
    nlinarith
  have hmq' : ((m : ℝ) + 2) * Gen.pG G ≤ Λ := by push_cast at hmq; exact hmq
  have := hM0 m (by omega) G hlog' hmq'
  refine le_trans (le_of_eq ?_) this
  refine sum_congr rfl fun j _ => ?_
  rw [card_Tri_markTri, card_Tri]
  rfl

end GW
