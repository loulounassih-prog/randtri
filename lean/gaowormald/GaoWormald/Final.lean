import GaoWormald.Main

/-!
# The limit

In the range `η ≤ (m + 2) q k ≤ Λ` we take `L = (k + 1)^10`, `D = 2 k`, `T = (k + 1)^8 - 1`.
Then every error term of `master` is bounded by a function of `k` alone that tends to `0`, and
`k → ∞` when `m → ∞` in this range. The other values of `k` follow by monotonicity.
-/

open Finset Filter Topology

namespace GW

/-! ## Small terms -/

lemma ev_small (a : ℕ) (c ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, c * ((k : ℝ) + 2) ^ a / 2 ^ k ≤ ε := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt a (one_lt_two (α := ℝ))
  have h2 : Tendsto (fun k : ℕ => (((k + 2 : ℕ) : ℝ)) ^ a / 2 ^ (k + 2)) atTop (𝓝 0) :=
    h.comp (tendsto_add_atTop_nat 2)
  have h3 : Tendsto (fun k : ℕ => (4 * |c|) * ((((k + 2 : ℕ) : ℝ)) ^ a / 2 ^ (k + 2))) atTop
      (𝓝 ((4 * |c|) * 0)) := h2.const_mul _
  rw [mul_zero] at h3
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((tendsto_order.1 h3).2 ε hε)
  refine ⟨K, fun k hk => ?_⟩
  have := hK k hk
  have e : (4 * |c|) * ((((k + 2 : ℕ) : ℝ)) ^ a / 2 ^ (k + 2)) = |c| * ((k : ℝ) + 2) ^ a / 2 ^ k := by
    push_cast; rw [pow_add]; field_simp; ring
  rw [e] at this
  calc c * ((k : ℝ) + 2) ^ a / 2 ^ k ≤ |c| * ((k : ℝ) + 2) ^ a / 2 ^ k := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
    _ ≤ ε := this.le

lemma ev_small_inv (c ε : ℝ) (hε : 0 < ε) : ∃ K : ℕ, ∀ k ≥ K, c / ((k : ℝ) + 1) ≤ ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt (|c| / ε)
  refine ⟨K, fun k hk => ?_⟩
  have hk' : (K : ℝ) ≤ k := by exact_mod_cast hk
  rw [div_le_iff₀ (by positivity)]
  have : |c| < ε * ((k : ℝ) + 1) := by
    rw [div_lt_iff₀ hε] at hK; nlinarith
  linarith [le_abs_self c]

lemma ev_factorial (x ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℕ, x ^ (2 * R + 1) / (2 * R + 1).factorial +
      x ^ (2 * R + 2) / (2 * R + 2).factorial ≤ ε := by
  have h := FloorSemiring.tendsto_pow_div_factorial_atTop x
  obtain ⟨n, hn⟩ := eventually_atTop.1 ((tendsto_order.1 h).2 (ε / 2) (by linarith))
  refine ⟨n, ?_⟩
  have h1 := hn (2 * n + 1) (by omega)
  have h2 := hn (2 * n + 2) (by omega)
  linarith

/-! ## The constants in terms of `P = 2^k` -/

lemma q_le' (k : ℕ) : q k ≤ ((k : ℝ) + 2) / 2 ^ k := by
  unfold q
  rw [pow_succ]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by
    have : (0 : ℝ) < 2 ^ k := by positivity
    linarith)

lemma Ck_le' (k : ℕ) : Ck k ≤ 38 * ((k : ℝ) + 2) ^ 4 / 2 ^ k := by
  unfold Ck
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have : ((k : ℝ) + 1) ^ 4 ≤ ((k : ℝ) + 2) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
  have : (0 : ℝ) ≤ ((k : ℝ) + 2) ^ 4 := by positivity
  linarith

lemma Sk_le' (k : ℕ) : Sk k ≤ 900 * ((k : ℝ) + 2) ^ 4 / 2 ^ k := by
  unfold Sk
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have : ((k : ℝ) + 1) ^ 4 ≤ ((k : ℝ) + 2) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
  nlinarith

lemma one_le_k2 (k : ℕ) : (1 : ℝ) ≤ (k : ℝ) + 2 := by
  have : (0 : ℝ) ≤ k := by positivity
  linarith

lemma k2_pow_mono (k : ℕ) {a b : ℕ} (h : a ≤ b) : ((k : ℝ) + 2) ^ a ≤ ((k : ℝ) + 2) ^ b :=
  pow_le_pow_right₀ (one_le_k2 k) h

lemma Mk_le' (k : ℕ) : Mk k ≤ 1300 * ((k : ℝ) + 2) ^ 4 / 2 ^ k := by
  unfold Mk
  have h1 := q_le' k
  have h2 := Ck_le' k
  have h3 := k2_pow_mono k (show 1 ≤ 4 by norm_num)
  rw [pow_one] at h3
  have hP : (0 : ℝ) < 2 ^ k := by positivity
  have : 6 * q k + 32 * Ck k ≤ 6 * (((k : ℝ) + 2) ^ 4 / 2 ^ k) + 32 * (38 * ((k : ℝ) + 2) ^ 4 / 2 ^ k) := by
    have : ((k : ℝ) + 2) / 2 ^ k ≤ ((k : ℝ) + 2) ^ 4 / 2 ^ k := div_le_div_of_nonneg_right h3 hP.le
    linarith
  refine this.trans ?_
  have h0 : (0 : ℝ) ≤ ((k : ℝ) + 2) ^ 4 / 2 ^ k := by positivity
  calc 6 * (((k : ℝ) + 2) ^ 4 / 2 ^ k) + 32 * (38 * ((k : ℝ) + 2) ^ 4 / 2 ^ k)
      = 1222 * (((k : ℝ) + 2) ^ 4 / 2 ^ k) := by ring
    _ ≤ 1300 * (((k : ℝ) + 2) ^ 4 / 2 ^ k) := by linarith
    _ = 1300 * ((k : ℝ) + 2) ^ 4 / 2 ^ k := by ring

lemma Bk_le' (k : ℕ) : Bk k ≤ 10 ^ 5 * ((k : ℝ) + 2) ^ 8 / (2 ^ k) ^ 2 := by
  unfold Bk
  have h1 := q_le' k
  have h2 := Mk_le' k
  have h3 := k2_pow_mono k (show 1 ≤ 4 by norm_num)
  rw [pow_one] at h3
  have hP : (0 : ℝ) < 2 ^ k := by positivity
  have h4 : 2 * q k + Mk k ≤ 1302 * ((k : ℝ) + 2) ^ 4 / 2 ^ k := by
    have : ((k : ℝ) + 2) / 2 ^ k ≤ ((k : ℝ) + 2) ^ 4 / 2 ^ k := div_le_div_of_nonneg_right h3 hP.le
    have e : 1302 * ((k : ℝ) + 2) ^ 4 / 2 ^ k =
        2 * (((k : ℝ) + 2) ^ 4 / 2 ^ k) + 1300 * ((k : ℝ) + 2) ^ 4 / 2 ^ k := by ring
    linarith
  have h5 : 75 * ((k : ℝ) + 1) ^ 4 / 2 ^ k ≤ 75 * ((k : ℝ) + 2) ^ 4 / 2 ^ k := by
    refine div_le_div_of_nonneg_right ?_ hP.le
    have : ((k : ℝ) + 1) ^ 4 ≤ ((k : ℝ) + 2) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
    linarith
  have h6 : 0 ≤ 2 * q k + Mk k := by have := q_pos k; have := Mk_nonneg k; linarith
  calc 75 * ((k : ℝ) + 1) ^ 4 / 2 ^ k * (2 * q k + Mk k)
      ≤ 75 * ((k : ℝ) + 2) ^ 4 / 2 ^ k * (1302 * ((k : ℝ) + 2) ^ 4 / 2 ^ k) :=
        mul_le_mul h5 h4 h6 (by positivity)
    _ = 97650 * ((k : ℝ) + 2) ^ 8 / (2 ^ k) ^ 2 := by ring
    _ ≤ 10 ^ 5 * ((k : ℝ) + 2) ^ 8 / (2 ^ k) ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have : (0 : ℝ) ≤ ((k : ℝ) + 2) ^ 8 := by positivity
        nlinarith

/-! ## `Rat` close to `1` -/

lemma Rat_sub_one_le (m S : ℕ) (h : 3 * S ≤ m) :
    Rat m S - 1 ≤ 6 * S / m := by
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · simp [Rat]
  have hm : 0 < m := by omega
  unfold Rat
  set a : ℝ := 3 / (2 * ((m - S : ℕ) : ℝ) + 1) with ha
  have ha0 : 0 ≤ a := by positivity
  have hden : (m : ℝ) ≤ 2 * ((m - S : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega)]
    have : (3 * S : ℝ) ≤ m := by exact_mod_cast h
    linarith
  have haS : a * S ≤ 3 * S / m := by
    rw [ha, div_mul_eq_mul_div, mul_comm]
    exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hm) hden
  have haS1 : a * S ≤ 1 := by
    refine haS.trans ?_
    rw [div_le_one (by exact_mod_cast hm)]
    exact_mod_cast h
  have h1 : (1 + a) ^ S ≤ Real.exp (a * S) := by
    rw [mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp a]) S
  have hS0 : 0 ≤ a * S := mul_nonneg ha0 (Nat.cast_nonneg S)
  have h2 := Real.abs_exp_sub_one_le (x := a * S) (by rw [abs_of_nonneg hS0]; exact haS1)
  have h3 := (abs_le.1 h2).2
  rw [abs_of_nonneg hS0] at h3
  have : 6 * (S : ℝ) / m = 2 * (3 * S / m) := by ring
  linarith

/-! ## The error terms in the range `η ≤ (m + 2) q k ≤ Λ` -/

/-- The polynomial constant. -/
noncomputable def Cpol (Λ η : ℝ) (R : ℕ) : ℝ :=
  4400 + 2 * 10 ^ 6 * Λ +
    (2 * R + 2) * Λ ^ (2 * R + 1) * (6 * (2 * R + 3) / η + 4 + (2 * R + 1) * (2 * 10 ^ 6 * Λ)) +
    Λ + 4

lemma sqrt_pow_ge (k e : ℕ) (x : ℝ) (hx : ((k : ℝ) + 1) ^ (2 * e) ≤ x) :
    ((k : ℝ) + 1) ^ e ≤ Real.sqrt x := by
  rw [show ((k : ℝ) + 1) ^ e = Real.sqrt ((((k : ℝ) + 1) ^ e) ^ 2) by
    rw [Real.sqrt_sq (by positivity)]]
  exact Real.sqrt_le_sqrt (by rw [← pow_mul, mul_comm]; exact hx)

set_option maxHeartbeats 4000000 in
theorem errTot_le (m k R : ℕ) (Λ η : ℝ) (hΛ : 1 ≤ Λ) (hη : 0 < η) (hk : 1 ≤ k)
    (hw1 : ((m : ℝ) + 2) * q k ≤ Λ) (hmlow : η * 2 ^ k ≤ (m : ℝ) * ((k : ℝ) + 2))
    (hm6 : 6 * ((2 * R + 3) * (k + 1) ^ 10) ≤ m) :
    errTot m k ((k + 1) ^ 10) R (2 * k) ((k + 1) ^ 8 - 1) ≤
      (Λ ^ (2 * R + 1) / (2 * R + 1).factorial + Λ ^ (2 * R + 2) / (2 * R + 2).factorial) +
      Cpol Λ η R * ((k : ℝ) + 2) ^ 18 / 2 ^ k + 1050 * Λ / ((k : ℝ) + 1) +
      32 * Ck k * Real.sqrt (m + 1) := by
  set L := (k + 1) ^ 10 with hLdef
  set P : ℝ := 2 ^ k with hPdef
  set w : ℝ := (m : ℝ) + 2 with hwdef
  set N := (Ipos m L).card
  set x := qL k L
  have hP : 0 < P := by positivity
  have hk2 := one_le_k2 k
  have hq0 := (q_pos k).le
  have hx0 : 0 ≤ x := qL_nonneg k L
  have hxq : x ≤ q k := qL_le k L hk
  have hqP := q_le' k
  have hL1 : 1 ≤ L := Nat.one_le_pow _ _ (by omega)
  have h18 : 18 * L ≤ m := by
    have := Nat.mul_le_mul_right L (show 18 ≤ 6 * (2 * R + 3) by omega)
    calc 18 * L ≤ 6 * (2 * R + 3) * L := this
      _ = 6 * ((2 * R + 3) * L) := by ring
      _ ≤ m := hm6
  have hLr : (L : ℝ) = ((k : ℝ) + 1) ^ 10 := by rw [hLdef]; push_cast; ring
  have hLk : (L : ℝ) ≤ ((k : ℝ) + 2) ^ 10 := by
    rw [hLr]; exact pow_le_pow_left₀ (by positivity) (by linarith) 10
  have h2Lm : 2 * L ≤ m := by omega
  have hNw : (N : ℝ) ≤ w := by
    have hNval : N = m - 2 * L := card_Ipos m L h2Lm
    have : N ≤ m := by omega
    have : (N : ℝ) ≤ m := by exact_mod_cast this
    rw [hwdef]; linarith
  have hN0 : (0 : ℝ) ≤ N := by positivity
  -- `w / P ≤ 2 Λ / (k + 2)` and `w / P ≤ Λ`
  have hwq : w * ((k : ℝ) + 2) ≤ 2 * Λ * P := by
    unfold q at hw1
    rw [pow_succ, ← hPdef] at hw1
    rw [mul_div_assoc', div_le_iff₀ (by positivity)] at hw1
    linarith
  have hwP : w / P ≤ 2 * Λ / ((k : ℝ) + 2) := by
    rw [div_le_div_iff₀ hP (by positivity)]; linarith
  have hwP' : w / P ≤ Λ := by
    refine hwP.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    calc 2 * Λ = Λ * 2 := by ring
      _ ≤ Λ * ((k : ℝ) + 2) := mul_le_mul_of_nonneg_left this (by linarith)
  have hNx : (N : ℝ) * x ≤ Λ := by
    calc (N : ℝ) * x ≤ w * q k := mul_le_mul hNw hxq hx0 (by positivity)
      _ ≤ Λ := hw1
  have hNx0 : 0 ≤ (N : ℝ) * x := by positivity
  have hBk := Bk_le' k
  have hBk0 := Bk_nonneg k
  have hRat2 : Rat m (2 * L) ≤ 2 := by
    have := Rat_sub_one_le m (2 * L) (by omega)
    have h12 : 6 * ((2 * L : ℕ) : ℝ) / m ≤ 1 := by
      have hm0 : (0 : ℝ) < m := by
        have : 0 < m := by omega
        exact_mod_cast this
      rw [div_le_one hm0]
      have : 6 * (2 * L) ≤ m := by omega
      exact_mod_cast this
    linarith
  -- the common product `w (q^2 + 2 Bk)`
  have hprod : w * (q k ^ 2 + 2 * Bk k) ≤ (2 * 10 ^ 5 + 1) * Λ * ((k : ℝ) + 2) ^ 8 / P := by
    have h1 : w * q k ^ 2 ≤ Λ * ((k : ℝ) + 2) ^ 8 / P := by
      have : q k ^ 2 ≤ (((k : ℝ) + 2) / P) ^ 2 := pow_le_pow_left₀ hq0 hqP 2
      calc w * q k ^ 2 ≤ w * (((k : ℝ) + 2) / P) ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
        _ = (w / P) * (((k : ℝ) + 2) ^ 2 / P) := by ring
        _ ≤ Λ * (((k : ℝ) + 2) ^ 8 / P) := by
            refine mul_le_mul hwP' (div_le_div_of_nonneg_right (k2_pow_mono k (by norm_num))
              hP.le) (by positivity) (by linarith)
        _ = Λ * ((k : ℝ) + 2) ^ 8 / P := by ring
    have h2 : w * Bk k ≤ 10 ^ 5 * Λ * ((k : ℝ) + 2) ^ 8 / P := by
      calc w * Bk k ≤ w * (10 ^ 5 * ((k : ℝ) + 2) ^ 8 / P ^ 2) :=
            mul_le_mul_of_nonneg_left hBk (by positivity)
        _ = (w / P) * (10 ^ 5 * ((k : ℝ) + 2) ^ 8 / P) := by field_simp
        _ ≤ Λ * (10 ^ 5 * ((k : ℝ) + 2) ^ 8 / P) :=
            mul_le_mul_of_nonneg_right hwP' (by positivity)
        _ = 10 ^ 5 * Λ * ((k : ℝ) + 2) ^ 8 / P := by ring
    have e1 : (2 * 10 ^ 5 + 1) * Λ * ((k : ℝ) + 2) ^ 8 / P =
        Λ * ((k : ℝ) + 2) ^ 8 / P + 2 * (10 ^ 5 * Λ * ((k : ℝ) + 2) ^ 8 / P) := by ring
    have e2 : w * (q k ^ 2 + 2 * Bk k) = w * q k ^ 2 + 2 * (w * Bk k) := by ring
    rw [e1, e2]
    linarith
  -- Step B, for any value of the ratio between `1` and `2`
  have hBgen : ∀ ρ : ℝ, 1 ≤ ρ → ρ ≤ 2 → (N : ℝ) * (4 * L) * (ρ * (x ^ 2 + 2 * Bk k)) ≤
      2 * 10 ^ 6 * Λ * (((k : ℝ) + 2) ^ 18 / P) := by
    intro ρ hρ1 hρ2
    have hx2 : x ^ 2 + 2 * Bk k ≤ q k ^ 2 + 2 * Bk k := by
      have := pow_le_pow_left₀ hx0 hxq 2; linarith
    calc (N : ℝ) * (4 * L) * (ρ * (x ^ 2 + 2 * Bk k))
        ≤ w * (4 * ((k : ℝ) + 2) ^ 10) * (2 * (q k ^ 2 + 2 * Bk k)) := by
          have hq2 : 0 ≤ q k ^ 2 + 2 * Bk k := by positivity
          have hx2' : 0 ≤ x ^ 2 + 2 * Bk k := by positivity
          refine mul_le_mul (mul_le_mul hNw (by linarith) (by positivity) (by positivity))
            ?_ (by positivity) (by positivity)
          exact mul_le_mul hρ2 hx2 hx2' (by norm_num)
    _ = 8 * ((k : ℝ) + 2) ^ 10 * (w * (q k ^ 2 + 2 * Bk k)) := by ring
    _ ≤ 8 * ((k : ℝ) + 2) ^ 10 * ((2 * 10 ^ 5 + 1) * Λ * ((k : ℝ) + 2) ^ 8 / P) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 8 * (2 * 10 ^ 5 + 1) * Λ * ((k : ℝ) + 2) ^ 18 / P := by ring
    _ ≤ 2 * 10 ^ 6 * Λ * (((k : ℝ) + 2) ^ 18 / P) := by
          have : 0 ≤ Λ * (((k : ℝ) + 2) ^ 18 / P) := by positivity
          have e : 8 * (2 * 10 ^ 5 + 1) * Λ * ((k : ℝ) + 2) ^ 18 / P =
            1600008 * (Λ * (((k : ℝ) + 2) ^ 18 / P)) := by ring
          have e' : 2 * 10 ^ 6 * Λ * (((k : ℝ) + 2) ^ 18 / P) =
            2000000 * (Λ * (((k : ℝ) + 2) ^ 18 / P)) := by ring
          rw [e, e']
          linarith
  have hB := hBgen _ (one_le_Rat m (2 * L)) hRat2
  have hk18 : ∀ a ≤ 18, ((k : ℝ) + 2) ^ a / P ≤ ((k : ℝ) + 2) ^ 18 / P := fun a ha =>
    div_le_div_of_nonneg_right (k2_pow_mono k ha) hP.le
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk12 : (k : ℝ) + 1 ≤ (k : ℝ) + 2 := by linarith
  -- Step A
  have hA1 : 2 * Sk k ≤ 1800 * (((k : ℝ) + 2) ^ 18 / P) := by
    have := Sk_le' k
    have h := hk18 4 (by norm_num)
    have e : 900 * ((k : ℝ) + 2) ^ 4 / 2 ^ k = 900 * (((k : ℝ) + 2) ^ 4 / P) := by ring
    rw [e] at this; linarith
  have hA2 : 2 * (L : ℝ) * Mk k ≤ 2600 * (((k : ℝ) + 2) ^ 18 / P) := by
    have := Mk_le' k
    have hM0 := Mk_nonneg k
    have h := hk18 14 (by norm_num)
    calc 2 * (L : ℝ) * Mk k ≤ 2 * ((k : ℝ) + 2) ^ 10 * (1300 * ((k : ℝ) + 2) ^ 4 / 2 ^ k) :=
          mul_le_mul (by linarith) this hM0 (by positivity)
      _ = 2600 * (((k : ℝ) + 2) ^ 14 / P) := by ring
      _ ≤ 2600 * (((k : ℝ) + 2) ^ 18 / P) := by linarith
  have hsq5 : ((k : ℝ) + 1) ^ 5 ≤ Real.sqrt (3 * ((L - 1 : ℕ) : ℝ) + 1) := by
    refine sqrt_pow_ge k 5 _ ?_
    rw [Nat.cast_sub hL1, hLr]
    have : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 10 := one_le_pow₀ (by linarith)
    norm_num; linarith
  have hA3 : 6 * ((m : ℝ) + 1) * (Ck k * (4 / Real.sqrt (3 * ((L - 1 : ℕ) : ℝ) + 1))) ≤
      900 * Λ / ((k : ℝ) + 1) := by
    have hs : 0 < Real.sqrt (3 * ((L - 1 : ℕ) : ℝ) + 1) := lt_of_lt_of_le (by positivity) hsq5
    have hC : Ck k * (4 / Real.sqrt (3 * ((L - 1 : ℕ) : ℝ) + 1)) ≤ 150 / (P * ((k : ℝ) + 1)) := by
      have e : Ck k * (4 / Real.sqrt (3 * ((L - 1 : ℕ) : ℝ) + 1)) =
          150 * ((k : ℝ) + 1) ^ 4 / (P * Real.sqrt (3 * ((L - 1 : ℕ) : ℝ) + 1)) := by
        unfold Ck; rw [← hPdef]; field_simp; ring
      rw [e]
      calc 150 * ((k : ℝ) + 1) ^ 4 / (P * Real.sqrt (3 * ((L - 1 : ℕ) : ℝ) + 1))
          ≤ 150 * ((k : ℝ) + 1) ^ 4 / (P * ((k : ℝ) + 1) ^ 5) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left hsq5 hP.le)
        _ = 150 / (P * ((k : ℝ) + 1)) := by field_simp
    calc 6 * ((m : ℝ) + 1) * (Ck k * (4 / Real.sqrt (3 * ((L - 1 : ℕ) : ℝ) + 1)))
        ≤ 6 * w * (150 / (P * ((k : ℝ) + 1))) :=
          mul_le_mul (by rw [hwdef]; linarith) hC
            (mul_nonneg (Ck_nonneg k) (by positivity)) (by positivity)
      _ = 900 * (w / P) / ((k : ℝ) + 1) := by field_simp; ring
      _ ≤ 900 * Λ / ((k : ℝ) + 1) := by
          refine div_le_div_of_nonneg_right ?_ hk1.le; linarith
  -- Step C
  set S := (2 * R + 3) * L with hSdef
  have hmpos : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hSr : (S : ℝ) = (2 * R + 3) * L := by rw [hSdef]; push_cast; ring
  have hRK1 := one_le_Rat m S
  have hRK2 : Rat m S ≤ 2 := by
    have h1 := Rat_sub_one_le m S (by omega)
    have : 6 * (S : ℝ) / m ≤ 1 := by
      rw [div_le_one hmpos]; exact_mod_cast hm6
    linarith
  have hX0 : 0 ≤ ((k : ℝ) + 2) ^ 18 / P := by positivity
  have hRKsub : Rat m S - 1 ≤ 6 * (2 * R + 3) / η * (((k : ℝ) + 2) ^ 18 / P) := by
    have h1 := Rat_sub_one_le m S (by omega)
    have h2 : 6 * (S : ℝ) / m ≤ 6 * S * ((k : ℝ) + 2) / (η * P) := by
      rw [div_le_div_iff₀ hmpos (by positivity)]
      have h6 : (0 : ℝ) ≤ 6 * S := by positivity
      have := mul_le_mul_of_nonneg_left hmlow h6
      calc 6 * (S : ℝ) * (η * P) = 6 * S * (η * P) := rfl
        _ ≤ 6 * S * (m * ((k : ℝ) + 2)) := this
        _ = 6 * S * ((k : ℝ) + 2) * m := by ring
    have h3 : 6 * (S : ℝ) * ((k : ℝ) + 2) / (η * P) ≤
        6 * (2 * R + 3) / η * (((k : ℝ) + 2) ^ 18 / P) := by
      have hLk2 : (L : ℝ) * ((k : ℝ) + 2) ≤ ((k : ℝ) + 2) ^ 18 := by
        calc (L : ℝ) * ((k : ℝ) + 2) ≤ ((k : ℝ) + 2) ^ 10 * ((k : ℝ) + 2) :=
              mul_le_mul_of_nonneg_right hLk (by positivity)
          _ = ((k : ℝ) + 2) ^ 11 := by ring
          _ ≤ ((k : ℝ) + 2) ^ 18 := k2_pow_mono k (by norm_num)
      rw [hSr]
      have e : 6 * ((2 * (R : ℝ) + 3) * L) * ((k : ℝ) + 2) / (η * P) =
          6 * (2 * R + 3) / η * ((L * ((k : ℝ) + 2)) / P) := by field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hLk2 hP.le) (by positivity)
    linarith
  have hM1 : max 1 ((N : ℝ) * x) ≤ Λ := max_le hΛ hNx
  have hM1p : max 1 ((N : ℝ) * x) ^ (2 * R + 1) ≤ Λ ^ (2 * R + 1) :=
    pow_le_pow_left₀ (by positivity) hM1 _
  have hLx : 4 * (L : ℝ) * x ≤ 4 * (((k : ℝ) + 2) ^ 18 / P) := by
    have : (L : ℝ) * x ≤ ((k : ℝ) + 2) ^ 18 / P := by
      calc (L : ℝ) * x ≤ ((k : ℝ) + 2) ^ 10 * (((k : ℝ) + 2) / P) :=
            mul_le_mul hLk (hxq.trans hqP) hx0 (by positivity)
        _ = ((k : ℝ) + 2) ^ 11 / P := by ring
        _ ≤ ((k : ℝ) + 2) ^ 18 / P := hk18 11 (by norm_num)
    linarith
  have hbr : (Rat m S - 1) + 4 * L * x + (2 * R + 1) * (4 * L) * Rat m S * N *
      (x ^ 2 + 2 * Bk k) ≤
      (6 * (2 * R + 3) / η + 4 + (2 * R + 1) * (2 * 10 ^ 6 * Λ)) * (((k : ℝ) + 2) ^ 18 / P) := by
    have h3 := hBgen _ hRK1 hRK2
    have e : (2 * R + 1) * (4 * L) * Rat m S * N * (x ^ 2 + 2 * Bk k) =
        (2 * (R : ℝ) + 1) * ((N : ℝ) * (4 * L) * (Rat m S * (x ^ 2 + 2 * Bk k))) := by ring
    rw [e]
    have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 2 * R + 1 by positivity)
    have e2 : (2 * (R : ℝ) + 1) * (2 * 10 ^ 6 * Λ * (((k : ℝ) + 2) ^ 18 / P)) =
        (2 * R + 1) * (2 * 10 ^ 6 * Λ) * (((k : ℝ) + 2) ^ 18 / P) := by ring
    rw [e2] at h4
    have e3 : (6 * (2 * R + 3) / η + 4 + (2 * R + 1) * (2 * 10 ^ 6 * Λ)) *
        (((k : ℝ) + 2) ^ 18 / P) = 6 * (2 * R + 3) / η * (((k : ℝ) + 2) ^ 18 / P) +
        4 * (((k : ℝ) + 2) ^ 18 / P) + (2 * R + 1) * (2 * 10 ^ 6 * Λ) * (((k : ℝ) + 2) ^ 18 / P) := by
      ring
    rw [e3]
    linarith
  have hbr0 : 0 ≤ (Rat m S - 1) + 4 * L * x + (2 * R + 1) * (4 * L) * Rat m S * N *
      (x ^ 2 + 2 * Bk k) := by
    have : 0 ≤ (2 * (R : ℝ) + 1) * (4 * L) * Rat m S * N * (x ^ 2 + 2 * Bk k) := by positivity
    have : 0 ≤ 4 * (L : ℝ) * x := by positivity
    linarith
  have hC : errC m k L R ≤
      (Λ ^ (2 * R + 1) / (2 * R + 1).factorial + Λ ^ (2 * R + 2) / (2 * R + 2).factorial) +
      (2 * R + 2) * Λ ^ (2 * R + 1) *
        (6 * (2 * R + 3) / η + 4 + (2 * R + 1) * (2 * 10 ^ 6 * Λ)) * (((k : ℝ) + 2) ^ 18 / P) := by
    unfold errC
    have t1 : ((N : ℝ) * x) ^ (2 * R + 1) / ((2 * R + 1).factorial : ℝ) ≤
        Λ ^ (2 * R + 1) / ((2 * R + 1).factorial : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hNx0 hNx _) (by positivity)
    have t2 : ((N : ℝ) * x) ^ (2 * R + 2) / ((2 * R + 2).factorial : ℝ) ≤
        Λ ^ (2 * R + 2) / ((2 * R + 2).factorial : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hNx0 hNx _) (by positivity)
    have t3 : (2 * (R : ℝ) + 2) * (max 1 ((N : ℝ) * x) ^ (2 * R + 1) *
        ((Rat m S - 1) + 4 * L * x + (2 * R + 1) * (4 * L) * Rat m S * N * (x ^ 2 + 2 * Bk k))) ≤
        (2 * R + 2) * (Λ ^ (2 * R + 1) * ((6 * (2 * R + 3) / η + 4 + (2 * R + 1) * (2 * 10 ^ 6 * Λ)) *
          (((k : ℝ) + 2) ^ 18 / P))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul hM1p hbr hbr0 (by positivity)) (by positivity)
    have e : (2 * (R : ℝ) + 2) * (Λ ^ (2 * R + 1) * ((6 * (2 * R + 3) / η + 4 +
        (2 * R + 1) * (2 * 10 ^ 6 * Λ)) * (((k : ℝ) + 2) ^ 18 / P))) =
        (2 * R + 2) * Λ ^ (2 * R + 1) * (6 * (2 * R + 3) / η + 4 + (2 * R + 1) * (2 * 10 ^ 6 * Λ)) *
          (((k : ℝ) + 2) ^ 18 / P) := by ring
    rw [hSdef] at t3
    linarith
  -- Step E
  have hT1 : 1 ≤ (k + 1) ^ 8 := Nat.one_le_pow _ _ (by omega)
  have hsq4 : ((k : ℝ) + 1) ^ 4 ≤ Real.sqrt (3 * (((k + 1) ^ 8 - 1 : ℕ) : ℝ) + 1) := by
    refine sqrt_pow_ge k 4 _ ?_
    rw [Nat.cast_sub hT1]
    push_cast
    have : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 8 := one_le_pow₀ (by linarith)
    norm_num; linarith
  have hq2k : q (2 * k) = ((k : ℝ) + 1) / P ^ 2 := by
    unfold q
    rw [hPdef, ← pow_mul, show 2 * k + 1 = k * 2 + 1 by ring, pow_succ]
    push_cast
    field_simp
  have hE1 : (N : ℝ) * q (2 * k) ≤ Λ * (((k : ℝ) + 2) ^ 18 / P) := by
    rw [hq2k]
    calc (N : ℝ) * (((k : ℝ) + 1) / P ^ 2) ≤ w * (((k : ℝ) + 1) / P ^ 2) :=
          mul_le_mul_of_nonneg_right hNw (by positivity)
      _ = (w / P) * (((k : ℝ) + 1) / P) := by field_simp
      _ ≤ Λ * (((k : ℝ) + 2) ^ 18 / P) := by
          refine mul_le_mul hwP' (div_le_div_of_nonneg_right ?_ hP.le) (by positivity)
            (by linarith)
          calc ((k : ℝ) + 1) ≤ ((k : ℝ) + 2) ^ 1 := by rw [pow_one]; linarith
            _ ≤ ((k : ℝ) + 2) ^ 18 := k2_pow_mono k (by norm_num)
  have hE2 : (N : ℝ) * (75 * ((k : ℝ) + 1) ^ 4 / 2 ^ k /
      Real.sqrt (3 * (((k + 1) ^ 8 - 1 : ℕ) : ℝ) + 1)) ≤ 150 * Λ / ((k : ℝ) + 1) := by
    have hs : 0 < Real.sqrt (3 * (((k + 1) ^ 8 - 1 : ℕ) : ℝ) + 1) :=
      lt_of_lt_of_le (by positivity) hsq4
    have h1 : 75 * ((k : ℝ) + 1) ^ 4 / 2 ^ k / Real.sqrt (3 * (((k + 1) ^ 8 - 1 : ℕ) : ℝ) + 1) ≤
        75 / P := by
      rw [← hPdef, div_div]
      calc 75 * ((k : ℝ) + 1) ^ 4 / (P * Real.sqrt (3 * (((k + 1) ^ 8 - 1 : ℕ) : ℝ) + 1))
          ≤ 75 * ((k : ℝ) + 1) ^ 4 / (P * ((k : ℝ) + 1) ^ 4) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left hsq4 hP.le)
        _ = 75 / P := by field_simp
    calc (N : ℝ) * (75 * ((k : ℝ) + 1) ^ 4 / 2 ^ k /
          Real.sqrt (3 * (((k + 1) ^ 8 - 1 : ℕ) : ℝ) + 1)) ≤ w * (75 / P) :=
          mul_le_mul hNw h1 (by positivity) (by positivity)
      _ = 75 * (w / P) := mul_div_left_comm _ _ _
      _ ≤ 75 * (2 * Λ / ((k : ℝ) + 2)) := mul_le_mul_of_nonneg_left hwP (by norm_num)
      _ ≤ 150 * Λ / ((k : ℝ) + 1) := by
          rw [show 75 * (2 * Λ / ((k : ℝ) + 2)) = 150 * Λ / ((k : ℝ) + 2) by ring]
          exact div_le_div_of_nonneg_left (by positivity) hk1 hk12
  have hE3 : (2 * (L : ℝ) + 2) * q k ≤ 4 * (((k : ℝ) + 2) ^ 18 / P) := by
    have h1 : 2 * (L : ℝ) + 2 ≤ 4 * ((k : ℝ) + 2) ^ 10 := by
      have : (1 : ℝ) ≤ ((k : ℝ) + 2) ^ 10 := one_le_pow₀ hk2
      linarith
    calc (2 * (L : ℝ) + 2) * q k ≤ 4 * ((k : ℝ) + 2) ^ 10 * (((k : ℝ) + 2) / P) :=
          mul_le_mul h1 hqP hq0 (by positivity)
      _ = 4 * (((k : ℝ) + 2) ^ 11 / P) := by ring
      _ ≤ 4 * (((k : ℝ) + 2) ^ 18 / P) := by linarith [hk18 11 (by norm_num)]
  -- all together
  unfold errTot
  have eP : Cpol Λ η R * ((k : ℝ) + 2) ^ 18 / 2 ^ k =
      4400 * (((k : ℝ) + 2) ^ 18 / P) + 2 * 10 ^ 6 * Λ * (((k : ℝ) + 2) ^ 18 / P) +
      (2 * R + 2) * Λ ^ (2 * R + 1) *
        (6 * (2 * R + 3) / η + 4 + (2 * R + 1) * (2 * 10 ^ 6 * Λ)) * (((k : ℝ) + 2) ^ 18 / P) +
      Λ * (((k : ℝ) + 2) ^ 18 / P) + 4 * (((k : ℝ) + 2) ^ 18 / P) := by
    unfold Cpol; rw [← hPdef]; ring
  have eq1 : 1050 * Λ / ((k : ℝ) + 1) = 900 * Λ / ((k : ℝ) + 1) + 150 * Λ / ((k : ℝ) + 1) := by
    ring
  rw [eP, eq1]
  have hEsum : (N : ℝ) * (q (2 * k) + 75 * ((k : ℝ) + 1) ^ 4 / 2 ^ k /
      Real.sqrt (3 * (((k + 1) ^ 8 - 1 : ℕ) : ℝ) + 1)) =
      (N : ℝ) * q (2 * k) + (N : ℝ) * (75 * ((k : ℝ) + 1) ^ 4 / 2 ^ k /
      Real.sqrt (3 * (((k + 1) ^ 8 - 1 : ℕ) : ℝ) + 1)) := by ring
  rw [hEsum]
  have e4 : 4400 * (((k : ℝ) + 2) ^ 18 / P) =
      1800 * (((k : ℝ) + 2) ^ 18 / P) + 2600 * (((k : ℝ) + 2) ^ 18 / P) := by ring
  rw [e4]
  linarith [hA1, hA2, hA3, hB, hC, hE1, hE2, hE3]

/-! ## The range `η ≤ (m + 2) q k ≤ Λ` -/

lemma sqrt_term_sq_le (m k : ℕ) (Λ : ℝ) (hw : ((m : ℝ) + 2) ≤ Λ * 2 ^ k) :
    (32 * Ck k * Real.sqrt (m + 1)) ^ 2 ≤ 1440000 * Λ * ((k : ℝ) + 2) ^ 8 / 2 ^ k := by
  have hP : (0 : ℝ) < 2 ^ k := by positivity
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  unfold Ck
  have h1 : ((k : ℝ) + 1) ^ 8 ≤ ((k : ℝ) + 2) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
  have hΛ : 0 ≤ Λ := by
    have : (0 : ℝ) < Λ * 2 ^ k := lt_of_lt_of_le (by positivity) hw
    exact (pos_of_mul_pos_left this hP.le).le
  have e : (32 * (300 / 8 * ((k : ℝ) + 1) ^ 4 / 2 ^ k)) ^ 2 * ((m : ℝ) + 1) =
      1440000 * ((k : ℝ) + 1) ^ 8 * (((m : ℝ) + 1) / 2 ^ k) / 2 ^ k := by
    field_simp; ring
  rw [e]
  refine div_le_div_of_nonneg_right ?_ hP.le
  have h2 : ((m : ℝ) + 1) / 2 ^ k ≤ Λ := by rw [div_le_iff₀ hP]; linarith
  calc 1440000 * ((k : ℝ) + 1) ^ 8 * (((m : ℝ) + 1) / 2 ^ k)
      ≤ 1440000 * ((k : ℝ) + 2) ^ 8 * Λ := by
        refine mul_le_mul (by linarith) h2 (by positivity) (by positivity)
    _ = 1440000 * Λ * ((k : ℝ) + 2) ^ 8 := by ring

set_option maxHeartbeats 1000000 in
theorem regime (η Λ : ℝ) (hη : 0 < η) (hΛ : 1 ≤ Λ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ M0 : ℕ, ∀ m ≥ M0, ∀ k : ℕ, η ≤ ((m : ℝ) + 2) * q k → ((m : ℝ) + 2) * q k ≤ Λ →
      |Pr m (fun t => maxDeg t < k) - (1 - q k) ^ (m + 2)| ≤ δ := by
  obtain ⟨R, hR⟩ := ev_factorial Λ (δ / 4) (by linarith)
  obtain ⟨K1, hK1⟩ := ev_small 18 (Cpol Λ η R) (δ / 4) (by linarith)
  obtain ⟨K2, hK2⟩ := ev_small_inv (1050 * Λ) (δ / 4) (by linarith)
  obtain ⟨K3, hK3⟩ := ev_small 8 (1440000 * Λ) ((δ / 4) ^ 2) (by positivity)
  obtain ⟨K4, hK4⟩ := ev_small 1 2 η hη
  obtain ⟨K5, hK5⟩ := ev_small 11 (6 * (2 * R + 3) / η) 1 one_pos
  set K := max (max (max K1 K2) (max K3 K4)) (max K5 1) with hKdef
  refine ⟨⌈Λ * 2 ^ K⌉₊, fun m hm k hlow hup => ?_⟩
  have hP : (0 : ℝ) < 2 ^ k := by positivity
  -- `m + 2 ≤ Λ 2^k`
  have hw : ((m : ℝ) + 2) ≤ Λ * 2 ^ k := by
    have hq : 1 / 2 ^ k ≤ q k := by
      unfold q
      rw [pow_succ, div_le_div_iff₀ hP (by positivity)]
      have : (0 : ℝ) ≤ k := by positivity
      nlinarith
    have : ((m : ℝ) + 2) * (1 / 2 ^ k) ≤ Λ :=
      le_trans (mul_le_mul_of_nonneg_left hq (by positivity)) hup
    rw [mul_one_div, div_le_iff₀ hP] at this
    exact this
  -- `k ≥ K`
  have hkK : K ≤ k := by
    by_contra hk
    rw [not_le] at hk
    have h1 : (2 : ℝ) ^ k ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hk.le
    have h2 : Λ * 2 ^ K ≤ (m : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hm)
    have : ((m : ℝ) + 2) ≤ Λ * 2 ^ K := hw.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
    linarith
  have hk1 : 1 ≤ k := le_trans (by omega) hkK
  have hkK1 : K1 ≤ k := le_trans (by omega) hkK
  have hkK2 : K2 ≤ k := le_trans (by omega) hkK
  have hkK3 : K3 ≤ k := le_trans (by omega) hkK
  have hkK4 : K4 ≤ k := le_trans (by omega) hkK
  have hkK5 : K5 ≤ k := le_trans (by omega) hkK
  -- `η 2^k ≤ m (k + 2)`
  have hmlow : η * 2 ^ k ≤ (m : ℝ) * ((k : ℝ) + 2) := by
    have h1 : 2 * η * 2 ^ k ≤ ((m : ℝ) + 2) * ((k : ℝ) + 2) := by
      unfold q at hlow
      rw [mul_div_assoc', le_div_iff₀ (by positivity), pow_succ] at hlow
      linarith
    have h2 := hK4 k hkK4
    rw [pow_one, div_le_iff₀ hP] at h2
    nlinarith
  -- `6 (2 R + 3) (k + 1)^10 ≤ m`
  have hm6 : 6 * ((2 * R + 3) * (k + 1) ^ 10) ≤ m := by
    have h1 := hK5 k hkK5
    rw [div_le_iff₀ hP, one_mul] at h1
    have h2 : 6 * (2 * (R : ℝ) + 3) * ((k : ℝ) + 2) ^ 11 ≤ η * 2 ^ k := by
      have e : 6 * (2 * (R : ℝ) + 3) / η * ((k : ℝ) + 2) ^ 11 * η =
          6 * (2 * (R : ℝ) + 3) * ((k : ℝ) + 2) ^ 11 := by field_simp
      have := mul_le_mul_of_nonneg_right h1 hη.le
      rw [e] at this; linarith
    have h3 : 6 * (2 * (R : ℝ) + 3) * ((k : ℝ) + 1) ^ 10 * ((k : ℝ) + 2) ≤
        (m : ℝ) * ((k : ℝ) + 2) := by
      have : ((k : ℝ) + 1) ^ 10 * ((k : ℝ) + 2) ≤ ((k : ℝ) + 2) ^ 11 := by
        calc ((k : ℝ) + 1) ^ 10 * ((k : ℝ) + 2) ≤ ((k : ℝ) + 2) ^ 10 * ((k : ℝ) + 2) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 10)
                (by positivity)
          _ = ((k : ℝ) + 2) ^ 11 := by ring
      nlinarith
    have h4 : 6 * (2 * (R : ℝ) + 3) * ((k : ℝ) + 1) ^ 10 ≤ (m : ℝ) :=
      le_of_mul_le_mul_right h3 (by positivity)
    have h5 : 6 * (2 * R + 3) * (k + 1) ^ 10 ≤ m := by exact_mod_cast h4
    rw [mul_assoc] at h5
    exact h5
  have hT : 2 * k * ((k + 1) ^ 8 - 1 + 1) ≤ (k + 1) ^ 10 := by
    rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))]
    have h2k : 2 * k ≤ (k + 1) ^ 2 := by
      calc 2 * k ≤ 2 * k + (k * k + 1) := Nat.le_add_right _ _
        _ = (k + 1) ^ 2 := by ring
    calc 2 * k * (k + 1) ^ 8 ≤ (k + 1) ^ 2 * (k + 1) ^ 8 := Nat.mul_le_mul_right _ h2k
      _ = (k + 1) ^ 10 := by ring
  have hX1 : 1 ≤ (2 * R + 3) * (k + 1) ^ 10 :=
    Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega))
  have hmaster := master m k ((k + 1) ^ 10) R (2 * k) ((k + 1) ^ 8 - 1) hk1
    (Nat.one_le_pow _ _ (by omega)) (by omega) (by omega) (by omega) hT
  have herr := errTot_le m k R Λ η hΛ hη hk1 hup hmlow hm6
  have hsq := sqrt_term_sq_le m k Λ hw
  have hsq2 : 32 * Ck k * Real.sqrt (m + 1) ≤ δ / 4 := by
    have h1 := (hsq.trans (hK3 k hkK3))
    have h0 : 0 ≤ 32 * Ck k * Real.sqrt (m + 1) := by have := Ck_nonneg k; positivity
    exact (pow_le_pow_iff_left₀ h0 (by linarith) two_ne_zero).1 h1
  have h1 := hK1 k hkK1
  have h2 := hK2 k hkK2
  linarith

/-! ## The theorem -/

lemma Pr_maxDeg_mono (m : ℕ) {k k' : ℕ} (h : k ≤ k') :
    Pr m (fun t => maxDeg t < k) ≤ Pr m (fun t => maxDeg t < k') :=
  Pr_mono m fun _ _ ht => lt_of_lt_of_le ht h

lemma one_sub_pow_le_inv {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (N : ℕ) :
    (1 - x) ^ N ≤ 1 / (1 + N * x) := by
  rw [le_div_iff₀ (by positivity)]
  have h1 := one_add_mul_le_pow (a := x) (by linarith) N
  have h2 : (1 - x) ^ N * (1 + x) ^ N ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  calc (1 - x) ^ N * (1 + N * x) ≤ (1 - x) ^ N * (1 + x) ^ N :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith) N)
    _ ≤ 1 := h2

lemma exists_q_le (n Λ : ℝ) (hn : 0 ≤ n) (hΛ : 0 < Λ) : ∃ j, n * q j ≤ Λ := by
  obtain ⟨K, hK⟩ := ev_small 1 n Λ hΛ
  refine ⟨K, ?_⟩
  have h := hK K le_rfl
  rw [pow_one] at h
  calc n * q K ≤ n * (((K : ℝ) + 2) / 2 ^ K) := mul_le_mul_of_nonneg_left (q_le' K) hn
    _ = n * ((K : ℝ) + 2) / 2 ^ K := by ring
    _ ≤ Λ := h

/-- **The Gao–Wormald theorem**, for the uniform binary tree with `m` internal nodes, which codes
the uniform triangulation of the polygon with `n = m + 2` vertices. -/
theorem gao_wormald : ∀ ε > 0, ∃ N0 : ℕ, ∀ m ≥ N0, ∀ k : ℕ,
    |Pr m (fun t => maxDeg t < k) - (1 - q k) ^ (m + 2)| < ε := by
  classical
  intro ε hε
  set ε' := min ε 1 with hε'
  have hε'0 : 0 < ε' := lt_min hε one_pos
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  have hε'ε : ε' ≤ ε := min_le_left _ _
  set η := ε' / 8 with hηdef
  set Λ := 16 / ε' + 1 with hΛdef
  have hη : 0 < η := by positivity
  have h16 : 16 ≤ 16 / ε' := by rw [le_div_iff₀ hε'0]; linarith
  have hΛ1 : 1 ≤ Λ := by linarith
  have h2ηΛ : 2 * η ≤ Λ := by linarith
  have hηΛ2 : η ≤ Λ / 2 := by linarith
  have hinv : 1 / (1 + Λ / 2) ≤ ε' / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 16 / ε' * ε' = 16 := div_mul_cancel₀ _ hε'0.ne'
    nlinarith
  obtain ⟨M0, hM0⟩ := regime η Λ hη hΛ1 (ε' / 4) (by positivity)
  refine ⟨M0, fun m hm k => ?_⟩
  set n : ℝ := (m : ℝ) + 2 with hndef
  have hn : 2 ≤ n := by rw [hndef]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hnat : ((m + 2 : ℕ) : ℝ) = n := by rw [hndef]; push_cast; ring
  have hq0 : ∀ j, 0 ≤ q j := fun j => (q_pos j).le
  have hq1 : ∀ j, q j ≤ 1 := q_le_one
  have hPr0 : ∀ j, 0 ≤ Pr m (fun t => maxDeg t < j) := fun j => Pr_nonneg m _
  have hPr1 : ∀ j, Pr m (fun t => maxDeg t < j) ≤ 1 := fun j => Pr_le_one m _
  have hpow0 : ∀ j, 0 ≤ (1 - q j) ^ (m + 2) := fun j => pow_nonneg (by linarith [hq1 j]) _
  have hpow1 : ∀ j, (1 - q j) ^ (m + 2) ≤ 1 := fun j =>
    pow_le_one₀ (by linarith [hq1 j]) (by linarith [hq0 j])
  by_cases hA : η ≤ n * q k ∧ n * q k ≤ Λ
  · exact lt_of_le_of_lt (hM0 m hm k hA.1 hA.2) (by linarith)
  rcases not_and_or.1 hA with hlow | hhigh
  · -- `n q_k < η`: compare with the last `k₁ < k` in the range
    rw [not_le] at hlow
    have h0 : η ≤ n * q 0 := by rw [q_zero, mul_one]; linarith
    set k1 := Nat.findGreatest (fun j => η ≤ n * q j) k with hk1def
    have hk1 : η ≤ n * q k1 := Nat.findGreatest_spec (P := fun j => η ≤ n * q j)
      (Nat.zero_le k) h0
    have hk1k : k1 ≤ k := Nat.findGreatest_le k
    have hk1lt : k1 < k := by
      rcases lt_or_eq_of_le hk1k with h | h
      · exact h
      · rw [h] at hk1; linarith
    have hnext : ¬ η ≤ n * q (k1 + 1) :=
      Nat.findGreatest_is_greatest (P := fun j => η ≤ n * q j) (n := k) (k := k1 + 1)
        (by rw [← hk1def]; omega) (by omega)
    rw [not_le] at hnext
    have hhalf := half_q_le_q_succ k1
    have hk1up : n * q k1 ≤ Λ := by nlinarith
    have hreg := hM0 m hm k1 hk1 hk1up
    rw [abs_le] at hreg
    have hmono := Pr_maxDeg_mono m hk1lt.le
    have hb1 := one_sub_pow_ge (hq0 k1) (hq1 k1) (m + 2)
    have hb2 := one_sub_pow_ge (hq0 k) (hq1 k) (m + 2)
    rw [hnat] at hb1 hb2
    have hk1up' : n * q k1 ≤ 2 * η := by nlinarith
    rw [abs_lt]
    constructor
    · linarith [hpow1 k]
    · linarith [hPr1 k]
  · -- `n q_k > Λ`: compare with the first `k₀ > k` in the range
    rw [not_le] at hhigh
    have hex : ∃ j, n * q j ≤ Λ := exists_q_le n Λ (by linarith) (by linarith)
    set k0 := Nat.find hex with hk0def
    have hk0 : n * q k0 ≤ Λ := Nat.find_spec hex
    have hkk0 : k < k0 := by
      by_contra h
      rw [not_lt] at h
      have := q_anti h
      have : n * q k ≤ n * q k0 := mul_le_mul_of_nonneg_left this (by linarith)
      linarith
    have hprev : ¬ n * q (k0 - 1) ≤ Λ := Nat.find_min hex (by omega)
    rw [not_le] at hprev
    have hhalf := half_q_le_q_succ (k0 - 1)
    rw [Nat.sub_add_cancel (by omega)] at hhalf
    have hk0low : Λ / 2 ≤ n * q k0 := by nlinarith
    have hreg := hM0 m hm k0 (by linarith) hk0
    rw [abs_le] at hreg
    have hmono := Pr_maxDeg_mono m hkk0.le
    have hi1 := one_sub_pow_le_inv (hq0 k0) (hq1 k0) (m + 2)
    have hi2 := one_sub_pow_le_inv (hq0 k) (hq1 k) (m + 2)
    rw [hnat] at hi1 hi2
    have hi1' : 1 / (1 + n * q k0) ≤ 1 / (1 + Λ / 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have hi2' : 1 / (1 + n * q k) ≤ 1 / (1 + Λ / 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    rw [abs_lt]
    constructor
    · linarith [hPr0 k]
    · linarith [hpow0 k]

end GW
