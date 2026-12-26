import GaoWormald.Bonf

/-!
# Binomial probabilities, and Bonferroni for "exactly `j`"

* `binP n x j = C(n, j) x^j (1 - x)^(n - j)`: they sum to `1`, and their tail beyond `J` is at most
  `C(n, J + 1) x^(J + 1)` (factorial moment).
* `bonferroni_eq`: for events `E p`, `p ∈ I`, on a finite set, the alternating partial sums
  `Σ_{s ≤ K} (-1)^s C(j + s, j) S_(j + s)` lie on one side of `#{exactly j of the E p}`, the side
  given by the parity of `K`.
* `Tj`: the same sums for independent events, `C(N, j) x^j Tb x (N - j) K`.
* `binP` moves little when `x` or `n` moves little.
* `tv_le`: the total variation between two laws on `[0, n]` is controlled by the first `J + 1`
  terms and one tail.
-/

open Finset

namespace GW

/-! ## Binomial probabilities -/

/-- `P(Bin(n, x) = j)`. -/
noncomputable def binP (n : ℕ) (x : ℝ) (j : ℕ) : ℝ := (n.choose j : ℝ) * x ^ j * (1 - x) ^ (n - j)

lemma binP_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n j : ℕ) : 0 ≤ binP n x j := by
  unfold binP
  have : 0 ≤ 1 - x := by linarith
  positivity

lemma sum_binP (n : ℕ) (x : ℝ) : ∑ j ∈ range (n + 1), binP n x j = 1 := by
  have h := add_pow x (1 - x) n
  rw [show x + (1 - x) = 1 by ring, one_pow] at h
  rw [h]
  unfold binP
  exact sum_congr rfl fun j _ => by ring

lemma choose_mul_choose (j e s : ℕ) :
    (j + s).choose j * (j + e).choose (j + s) = (j + e).choose j * e.choose s := by
  have h := Nat.choose_mul (n := j + e) (k := j + s) (s := j) (by omega)
  rw [show j + e - j = e by omega, show j + s - j = s by omega] at h
  rw [mul_comm, h]

/-- The factorial moments of the binomial law. -/
lemma sum_choose_mul_binP (n r : ℕ) (x : ℝ) :
    ∑ j ∈ range (n + 1), (j.choose r : ℝ) * binP n x j = (n.choose r : ℝ) * x ^ r := by
  rcases lt_or_ge n r with h | h
  · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul]
    refine sum_eq_zero fun j hj => ?_
    rw [mem_range] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega : j < r), Nat.cast_zero, zero_mul]
  · obtain ⟨d, rfl⟩ : ∃ d, n = r + d := ⟨n - r, by omega⟩
    rw [show r + d + 1 = r + (d + 1) by ring, sum_range_add]
    rw [sum_eq_zero (fun j hj => by
      rw [mem_range] at hj
      rw [Nat.choose_eq_zero_of_lt hj, Nat.cast_zero, zero_mul]), zero_add]
    have key : ∀ i ∈ range (d + 1), (((r + i).choose r : ℕ) : ℝ) * binP (r + d) x (r + i) =
        ((r + d).choose r : ℝ) * x ^ r * (x ^ i * (1 - x) ^ (d - i) * (d.choose i : ℝ)) := by
      intro i hi
      rw [mem_range] at hi
      unfold binP
      have hc : (((r + i).choose r : ℕ) : ℝ) * (((r + d).choose (r + i) : ℕ) : ℝ) =
          ((r + d).choose r : ℝ) * (d.choose i : ℝ) := by
        exact_mod_cast choose_mul_choose r d i
      rw [show r + d - (r + i) = d - i by omega, pow_add]
      linear_combination (x ^ r * x ^ i * (1 - x) ^ (d - i)) * hc
    rw [sum_congr rfl key, ← mul_sum, ← add_pow, show x + (1 - x) = 1 by ring, one_pow, mul_one]

/-- The tail of the binomial law. -/
lemma binP_tail_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n J : ℕ) :
    ∑ j ∈ (range (n + 1)).filter (fun j => J < j), binP n x j ≤
      ((n : ℝ) * x) ^ (J + 1) / (J + 1).factorial := by
  have h1 : ∑ j ∈ (range (n + 1)).filter (fun j => J < j), binP n x j ≤
      (n.choose (J + 1) : ℝ) * x ^ (J + 1) := by
    rw [← sum_choose_mul_binP n (J + 1) x, sum_filter]
    refine sum_le_sum fun j _ => ?_
    have hb := binP_nonneg hx0 hx1 n j
    split_ifs with h
    · have h1 : (1 : ℝ) ≤ (j.choose (J + 1) : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.choose_pos (by omega)).ne'
      nlinarith
    · exact mul_nonneg (Nat.cast_nonneg _) hb
  have h2 := Nat.choose_le_pow_div (α := ℝ) (J + 1) n
  calc _ ≤ (n.choose (J + 1) : ℝ) * x ^ (J + 1) := h1
    _ ≤ (n : ℝ) ^ (J + 1) / (J + 1).factorial * x ^ (J + 1) :=
        mul_le_mul_of_nonneg_right h2 (pow_nonneg hx0 _)
    _ = _ := by rw [mul_pow]; ring

/-! ## Total variation from the first terms -/

lemma tv_le (n J : ℕ) (a b : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (hsa : ∑ j ∈ range (n + 1), a j = 1) (hsb : ∑ j ∈ range (n + 1), b j = 1) :
    ∑ j ∈ range (n + 1), |a j - b j| ≤
      2 * ∑ j ∈ (range (n + 1)).filter (fun j => j ≤ J), |a j - b j| +
        2 * ∑ j ∈ (range (n + 1)).filter (fun j => J < j), b j := by
  set s := range (n + 1)
  have split : ∀ f : ℕ → ℝ, ∑ j ∈ s, f j =
      ∑ j ∈ s.filter (fun j => j ≤ J), f j + ∑ j ∈ s.filter (fun j => J < j), f j := by
    intro f
    rw [← sum_filter_add_sum_filter_not s (fun j => j ≤ J)]
    congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [mem_filter, not_le]
  have h1 := split (fun j => |a j - b j|)
  have h2 := split a
  have h3 := split b
  have h4 : ∑ j ∈ s.filter (fun j => J < j), |a j - b j| ≤
      ∑ j ∈ s.filter (fun j => J < j), a j + ∑ j ∈ s.filter (fun j => J < j), b j := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have := ha j
    have := hb j
    rw [abs_le]
    constructor <;> linarith
  have h5 : ∑ j ∈ s.filter (fun j => j ≤ J), (b j - a j) ≤
      ∑ j ∈ s.filter (fun j => j ≤ J), |a j - b j| :=
    sum_le_sum fun j _ => by rw [abs_sub_comm]; exact le_abs_self _
  rw [sum_sub_distrib] at h5
  have h6 : 0 ≤ ∑ j ∈ s.filter (fun j => j ≤ J), |a j - b j| :=
    sum_nonneg fun _ _ => abs_nonneg _
  have h7 : 0 ≤ ∑ j ∈ s.filter (fun j => J < j), b j := sum_nonneg fun j _ => hb j
  linarith

/-! ## Bonferroni for exactly `j` events -/

lemma alt_choose_mul (c j K : ℕ) :
    ∑ s ∈ range (K + 1), (-1 : ℝ) ^ s * ((j + s).choose j : ℝ) * (c.choose (j + s) : ℝ) =
      if c < j then 0 else (c.choose j : ℝ) *
        (if c = j then 1 else (-1) ^ K * ((c - j - 1).choose K : ℝ)) := by
  split_ifs with h1 h2
  · refine sum_eq_zero fun s _ => ?_
    rw [Nat.choose_eq_zero_of_lt (by omega : c < j + s)]
    simp
  · subst h2
    rw [sum_range_succ', sum_eq_zero (fun s _ => by
      rw [Nat.choose_eq_zero_of_lt (by omega : c < c + (s + 1))]; simp)]
    simp
  · obtain ⟨e, rfl⟩ : ∃ e, c = j + e := ⟨c - j, by omega⟩
    have := alt_choose e K
    rw [if_neg (by omega)] at this
    rw [show j + e - j - 1 = e - 1 by omega, ← this, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    have h' : ((j + s).choose j : ℝ) * ((j + e).choose (j + s) : ℝ) =
        ((j + e).choose j : ℝ) * (e.choose s : ℝ) := by
      exact_mod_cast choose_mul_choose j e s
    linear_combination (-1 : ℝ) ^ s * h'

/-- **Bonferroni for exactly `j` events.** -/
lemma bonferroni_eq {Ω : Type*} (S : Finset Ω) (I : Finset ℕ) (E : ℕ → Ω → Prop)
    [∀ p, DecidablePred (E p)] (j K : ℕ) :
    0 ≤ (-1 : ℝ) ^ K * (∑ s ∈ range (K + 1), (-1 : ℝ) ^ s * ((j + s).choose j : ℝ) *
      ∑ J ∈ I.powersetCard (j + s), ((S.filter fun t => ∀ p ∈ J, E p t).card : ℝ) -
      ((S.filter fun t => (I.filter fun p => E p t).card = j).card : ℝ)) := by
  classical
  simp only [sum_powersetCard_card, mul_sum]
  rw [sum_comm]
  have e1 : ∀ t ∈ S, ∑ s ∈ range (K + 1), (-1 : ℝ) ^ s * ((j + s).choose j : ℝ) *
      ((I.filter fun p => E p t).card.choose (j + s) : ℝ) =
      if (I.filter fun p => E p t).card < j then 0 else
        ((I.filter fun p => E p t).card.choose j : ℝ) *
          (if (I.filter fun p => E p t).card = j then 1 else
            (-1) ^ K * (((I.filter fun p => E p t).card - j - 1).choose K : ℝ)) :=
    fun t _ => alt_choose_mul _ j K
  rw [sum_congr rfl e1]
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter, ← sum_sub_distrib, mul_sum]
  refine sum_nonneg fun t _ => ?_
  set c := (I.filter fun p => E p t).card
  by_cases h1 : c < j
  · rw [if_pos h1, if_neg (by omega)]; simp
  · rw [if_neg h1]
    by_cases h2 : c = j
    · rw [if_pos h2, if_pos h2, h2, Nat.choose_self]; simp
    · rw [if_neg h2, if_neg h2]
      simp only [Nat.cast_zero, sub_zero, ← mul_assoc]
      rw [mul_comm ((-1 : ℝ) ^ K) (c.choose j : ℝ), mul_assoc (c.choose j : ℝ), ← pow_add,
        ← two_mul, pow_mul]
      norm_num
      positivity

/-! ## The same sums for independent events -/

/-- `Σ_{s ≤ K} (-1)^s C(j + s, j) C(N, j + s) x^(j + s)`. -/
noncomputable def Tj (x : ℝ) (N j K : ℕ) : ℝ :=
  ∑ s ∈ range (K + 1), (-1 : ℝ) ^ s * ((j + s).choose j : ℝ) * ((N.choose (j + s) : ℝ) * x ^ (j + s))

lemma Tj_eq (x : ℝ) (N j K : ℕ) : Tj x N j K = (N.choose j : ℝ) * x ^ j * Tb x (N - j) K := by
  unfold Tj Tb
  rcases lt_or_ge N j with h | h
  · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul, zero_mul]
    refine sum_eq_zero fun s _ => ?_
    rw [Nat.choose_eq_zero_of_lt (by omega : N < j + s)]
    simp
  · obtain ⟨e, rfl⟩ : ∃ e, N = j + e := ⟨N - j, by omega⟩
    rw [show j + e - j = e by omega, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    have h' : ((j + s).choose j : ℝ) * ((j + e).choose (j + s) : ℝ) =
        ((j + e).choose j : ℝ) * (e.choose s : ℝ) := by
      exact_mod_cast choose_mul_choose j e s
    rw [pow_add]
    linear_combination ((-1 : ℝ) ^ s * x ^ j * x ^ s) * h'

lemma choose_mul_pow_le {x : ℝ} (hx0 : 0 ≤ x) (N j : ℕ) :
    (N.choose j : ℝ) * x ^ j ≤ ((N : ℝ) * x) ^ j := by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow N j) (pow_nonneg hx0 _)

lemma abs_binP_sub_Tj {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (N j K : ℕ) :
    |binP N x j - Tj x N j K| ≤ ((N : ℝ) * x) ^ j * (((N : ℝ) * x) ^ (K + 1) / (K + 1).factorial) := by
  have e : binP N x j - Tj x N j K =
      ((N.choose j : ℝ) * x ^ j) * ((1 - x) ^ (N - j) - Tb x (N - j) K) := by
    rw [Tj_eq]; unfold binP; ring
  rw [e, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul (choose_mul_pow_le hx0 N j) ?_ (abs_nonneg _) (by positivity)
  refine (abs_sub_Tb_le x hx0 hx1 (N - j) K).trans ?_
  have h1 := Nat.choose_le_pow_div (α := ℝ) (K + 1) (N - j)
  have h2 : ((N - j : ℕ) : ℝ) ^ (K + 1) ≤ (N : ℝ) ^ (K + 1) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le N j) _
  calc ((N - j).choose (K + 1) : ℝ) * x ^ (K + 1)
      ≤ ((N - j : ℕ) : ℝ) ^ (K + 1) / (K + 1).factorial * x ^ (K + 1) :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg hx0 _)
    _ ≤ (N : ℝ) ^ (K + 1) / (K + 1).factorial * x ^ (K + 1) := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx0 _)
        exact div_le_div_of_nonneg_right h2 (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-! ## Moving `x` and `n` -/

lemma pow_sub_pow_le_mul {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (j : ℕ) :
    y ^ (j + 1) - x ^ (j + 1) ≤ (j + 1) * y ^ j * (y - x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hy : 0 ≤ y := le_trans hx hxy
    have e : y ^ (j + 1 + 1) - x ^ (j + 1 + 1) = y * (y ^ (j + 1) - x ^ (j + 1)) + x ^ (j + 1) * (y - x) := by
      ring
    have h1 : y * (y ^ (j + 1) - x ^ (j + 1)) ≤ y * ((j + 1) * y ^ j * (y - x)) :=
      mul_le_mul_of_nonneg_left ih hy
    have h3 : x ^ (j + 1) * (y - x) ≤ y ^ (j + 1) * (y - x) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hxy _) (by linarith)
    calc y ^ (j + 1 + 1) - x ^ (j + 1 + 1)
        ≤ y * ((j + 1) * y ^ j * (y - x)) + y ^ (j + 1) * (y - x) := by rw [e]; linarith
      _ = ((j + 1 : ℕ) + 1 : ℝ) * y ^ (j + 1) * (y - x) := by push_cast; ring

lemma one_le_max_pow (a : ℝ) (j : ℕ) : 1 ≤ max 1 a ^ j := one_le_pow₀ (le_max_left _ _)

lemma le_max_pow {a : ℝ} (ha : 0 ≤ a) (j : ℕ) : a ^ j ≤ max 1 a ^ j :=
  pow_le_pow_left₀ ha (le_max_right _ _) j

lemma max_pow_mono (a : ℝ) {i j : ℕ} (h : i ≤ j) : max 1 a ^ i ≤ max 1 a ^ j :=
  pow_le_pow_right₀ (le_max_left _ _) h

/-- `binP` is `2 max(1, N y)^j N`-Lipschitz in `x ≤ y`. -/
lemma abs_binP_sub_binP_x {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) (N j : ℕ) :
    |binP N x j - binP N y j| ≤ 2 * max 1 ((N : ℝ) * y) ^ j * ((N : ℝ) * (y - x)) := by
  have hy : 0 ≤ y := le_trans hx hxy
  have hNy : 0 ≤ (N : ℝ) * y := by positivity
  have hd : 0 ≤ (N : ℝ) * (y - x) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hA1 := one_le_max_pow ((N : ℝ) * y) j
  rcases lt_or_ge N j with hNj | hNj
  · rw [binP, binP, Nat.choose_eq_zero_of_lt hNj]
    simp only [Nat.cast_zero, zero_mul, sub_self, abs_zero]
    exact mul_nonneg (by positivity) hd
  set a := N - j with ha
  -- the second factor
  have hB : (1 - x) ^ a - (1 - y) ^ a ≤ N * (y - x) := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · rw [h0]; simp only [pow_zero, sub_self]; exact hd
    · obtain ⟨b, hb⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      rw [hb]
      have := pow_sub_pow_le_mul (x := 1 - y) (y := 1 - x) (by linarith) (by linarith) b
      have h1 : (1 - x) ^ b ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have h2 : ((b : ℝ) + 1) ≤ N := by
        have : b + 1 ≤ N := by omega
        exact_mod_cast this
      have h3 : 0 ≤ (1 - x) - (1 - y) := by linarith
      calc (1 - x) ^ (b + 1) - (1 - y) ^ (b + 1) ≤ ((b : ℝ) + 1) * (1 - x) ^ b * ((1 - x) - (1 - y)) :=
            this
        _ ≤ (N : ℝ) * 1 * ((1 - x) - (1 - y)) := by
            refine mul_le_mul_of_nonneg_right ?_ h3
            exact mul_le_mul h2 h1 (pow_nonneg (by linarith) b) (Nat.cast_nonneg _)
        _ = N * (y - x) := by ring
  have hB0 : 0 ≤ (1 - x) ^ a - (1 - y) ^ a := by
    have : (1 - y) ^ a ≤ (1 - x) ^ a := pow_le_pow_left₀ (by linarith) (by linarith) a
    linarith
  -- the first factor
  have hAj : (N.choose j : ℝ) * (y ^ j - x ^ j) ≤ max 1 ((N : ℝ) * y) ^ j * ((N : ℝ) * (y - x)) := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0]; simp only [pow_zero, sub_self, mul_zero, one_mul]; exact hd
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have h1 := pow_sub_pow_le_mul hx hxy i
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      have hc : ((M + 1).choose (i + 1) : ℝ) * ((i : ℝ) + 1) = ((M : ℝ) + 1) * (M.choose i : ℝ) := by
        have := Nat.add_one_mul_choose_eq M i
        have h' : (((M + 1) * M.choose i : ℕ) : ℝ) = (((M + 1).choose (i + 1) * (i + 1) : ℕ) : ℝ) := by
          rw [this]
        push_cast at h'
        linarith
      have hci : (M.choose i : ℝ) * y ^ i ≤ (((M + 1 : ℕ) : ℝ) * y) ^ i := by
        refine (choose_mul_pow_le hy M i).trans (pow_le_pow_left₀ (by positivity) ?_ i)
        push_cast
        exact mul_le_mul_of_nonneg_right (by linarith) hy
      have hmx : (((M + 1 : ℕ) : ℝ) * y) ^ i ≤ max 1 (((M + 1 : ℕ) : ℝ) * y) ^ (i + 1) :=
        (le_max_pow (by positivity) i).trans (max_pow_mono _ (by omega))
      have hyx : 0 ≤ y - x := by linarith
      calc ((M + 1).choose (i + 1) : ℝ) * (y ^ (i + 1) - x ^ (i + 1))
          ≤ ((M + 1).choose (i + 1) : ℝ) * (((i : ℝ) + 1) * y ^ i * (y - x)) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ = ((M : ℝ) + 1) * ((M.choose i : ℝ) * y ^ i) * (y - x) := by
            linear_combination (y ^ i * (y - x)) * hc
        _ ≤ ((M : ℝ) + 1) * (((M + 1 : ℕ) : ℝ) * y) ^ i * (y - x) := by
            refine mul_le_mul_of_nonneg_right ?_ hyx
            exact mul_le_mul_of_nonneg_left hci (by positivity)
        _ ≤ ((M : ℝ) + 1) * max 1 (((M + 1 : ℕ) : ℝ) * y) ^ (i + 1) * (y - x) := by
            refine mul_le_mul_of_nonneg_right ?_ hyx
            exact mul_le_mul_of_nonneg_left hmx (by positivity)
        _ = _ := by push_cast; ring
  have hCy : (N.choose j : ℝ) * y ^ j ≤ max 1 ((N : ℝ) * y) ^ j :=
    (choose_mul_pow_le hy N j).trans (le_max_pow hNy j)
  have hxj : x ^ j ≤ y ^ j := pow_le_pow_left₀ hx hxy j
  have e : binP N x j - binP N y j = (N.choose j : ℝ) * (x ^ j - y ^ j) * (1 - x) ^ a +
      (N.choose j : ℝ) * y ^ j * ((1 - x) ^ a - (1 - y) ^ a) := by
    unfold binP; rw [← ha]; ring
  have hxa0 : 0 ≤ (1 - x) ^ a := pow_nonneg (by linarith) a
  have hxa1 : (1 - x) ^ a ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hC0 : (0 : ℝ) ≤ N.choose j := Nat.cast_nonneg _
  have t1 : |(N.choose j : ℝ) * (x ^ j - y ^ j) * (1 - x) ^ a| ≤
      max 1 ((N : ℝ) * y) ^ j * ((N : ℝ) * (y - x)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hC0, abs_of_nonneg hxa0, abs_sub_comm,
      abs_of_nonneg (by linarith)]
    calc (N.choose j : ℝ) * (y ^ j - x ^ j) * (1 - x) ^ a ≤ (N.choose j : ℝ) * (y ^ j - x ^ j) * 1 :=
          mul_le_mul_of_nonneg_left hxa1 (mul_nonneg hC0 (by linarith))
      _ ≤ _ := by rw [mul_one]; exact hAj
  have t2 : |(N.choose j : ℝ) * y ^ j * ((1 - x) ^ a - (1 - y) ^ a)| ≤
      max 1 ((N : ℝ) * y) ^ j * ((N : ℝ) * (y - x)) := by
    rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hB0]
    exact mul_le_mul hCy hB hB0 (by positivity)
  rw [e]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add t1 t2
    _ = _ := by ring

lemma choose_add_le (N d j : ℕ) : (N + d).choose (j + 1) ≤ N.choose (j + 1) + d * (N + d).choose j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show N + (d + 1) = N + d + 1 by ring]
    have h3 := Nat.choose_succ_succ' (N + d) j
    have h1 : (N + d).choose j ≤ (N + d + 1).choose j := Nat.choose_le_choose j (by omega)
    have h2 : d * (N + d).choose j ≤ d * (N + d + 1).choose j := Nat.mul_le_mul_left d h1
    have h5 : (d + 1) * (N + d + 1).choose j = d * (N + d + 1).choose j + (N + d + 1).choose j := by
      ring
    omega

/-- `binP` moves by at most `2 max(1, (N + d) y)^j d y` when `n` goes from `N` to `N + d`. -/
lemma abs_binP_sub_binP_n {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (N d j : ℕ) :
    |binP N y j - binP (N + d) y j| ≤ 2 * max 1 (((N + d : ℕ) : ℝ) * y) ^ j * (d * y) := by
  set A := max 1 (((N + d : ℕ) : ℝ) * y)
  have hA1 := one_le_max_pow (((N + d : ℕ) : ℝ) * y) j
  have hdy : 0 ≤ (d : ℝ) * y := by positivity
  have hq0 : 0 ≤ 1 - y := by linarith
  have hq1 : 1 - y ≤ 1 := by linarith
  have hC : (N.choose j : ℝ) ≤ ((N + d).choose j : ℝ) := by
    exact_mod_cast Nat.choose_le_choose j (by omega)
  have hpow : (1 - y) ^ (N + d - j) ≤ (1 - y) ^ (N - j) := pow_le_pow_of_le_one hq0 hq1 (by omega)
  -- binP (N + d) - binP N ≤ (C(N + d, j) - C(N, j)) y^j
  have hup : binP (N + d) y j - binP N y j ≤ A ^ j * (d * y) := by
    have h1 : binP (N + d) y j - binP N y j ≤ (((N + d).choose j : ℝ) - N.choose j) * y ^ j := by
      unfold binP
      have hp0 : 0 ≤ (1 - y) ^ (N + d - j) := pow_nonneg hq0 _
      have hp1 : (1 - y) ^ (N + d - j) ≤ 1 := pow_le_one₀ hq0 hq1
      have hyj : 0 ≤ y ^ j := pow_nonneg hy0 j
      have a1 := mul_le_mul_of_nonneg_left hpow (mul_nonneg (Nat.cast_nonneg (N.choose j)) hyj)
      have a2 : (((N + d).choose j : ℝ) - N.choose j) * y ^ j * (1 - y) ^ (N + d - j) ≤
          (((N + d).choose j : ℝ) - N.choose j) * y ^ j :=
        mul_le_of_le_one_right (mul_nonneg (by linarith) hyj) hp1
      linarith
    refine h1.trans ?_
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0]; simp only [Nat.choose_zero_right, Nat.cast_one, sub_self, zero_mul]; positivity
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have h2 : (((N + d).choose (i + 1) : ℕ) : ℝ) - (N.choose (i + 1) : ℝ) ≤
          (d : ℝ) * ((N + d).choose i : ℝ) := by
        have := choose_add_le N d i
        have h' : (((N + d).choose (i + 1) : ℕ) : ℝ) ≤ ((N.choose (i + 1) + d * (N + d).choose i : ℕ) : ℝ) := by
          exact_mod_cast this
        push_cast at h'
        linarith
      have h3 : ((N + d).choose i : ℝ) * y ^ i ≤ A ^ (i + 1) :=
        ((choose_mul_pow_le hy0 (N + d) i).trans (le_max_pow (by positivity) i)).trans
          (max_pow_mono _ (by omega))
      calc ((((N + d).choose (i + 1) : ℕ) : ℝ) - (N.choose (i + 1) : ℝ)) * y ^ (i + 1)
          ≤ (d : ℝ) * ((N + d).choose i : ℝ) * y ^ (i + 1) :=
            mul_le_mul_of_nonneg_right h2 (pow_nonneg hy0 _)
        _ = (d * y) * (((N + d).choose i : ℝ) * y ^ i) := by rw [pow_succ]; ring
        _ ≤ (d * y) * A ^ (i + 1) := mul_le_mul_of_nonneg_left h3 hdy
        _ = _ := by ring
  -- binP N - binP (N + d) ≤ C(N, j) y^j d y
  have hlo : binP N y j - binP (N + d) y j ≤ A ^ j * (d * y) := by
    rcases lt_or_ge N j with hNj | hNj
    · have : binP N y j = 0 := by rw [binP, Nat.choose_eq_zero_of_lt hNj]; simp
      rw [this]
      have := binP_nonneg hy0 hy1 (N + d) j
      have : 0 ≤ A ^ j * (d * y) := by positivity
      linarith
    have e : (1 - y) ^ (N + d - j) = (1 - y) ^ (N - j) * (1 - y) ^ d := by
      rw [← pow_add]; congr 1; omega
    have h1 : 1 - (d : ℝ) * y ≤ (1 - y) ^ d := by
      have := one_add_mul_le_pow (a := -y) (by linarith) d
      rw [← sub_eq_add_neg] at this
      linarith
    have h2 : (0 : ℝ) ≤ (1 - y) ^ (N - j) := pow_nonneg hq0 _
    have h3 : (1 - y) ^ (N - j) ≤ 1 := pow_le_one₀ hq0 hq1
    have h4 : (N.choose j : ℝ) * y ^ j ≤ A ^ j := by
      refine (choose_mul_pow_le hy0 N j).trans ((pow_le_pow_left₀ (by positivity) ?_ j).trans
        (le_max_pow (by positivity) j))
      push_cast
      exact mul_le_mul_of_nonneg_right (by linarith) hy0
    have h5 : 0 ≤ (N.choose j : ℝ) * y ^ j := by positivity
    have h6 : binP N y j - binP (N + d) y j =
        ((N.choose j : ℝ) * y ^ j) * ((1 - y) ^ (N - j) * (1 - (1 - y) ^ d)) -
          (((N + d).choose j : ℝ) - N.choose j) * y ^ j * (1 - y) ^ (N + d - j) := by
      unfold binP; rw [e]; ring
    have h7 : 0 ≤ (((N + d).choose j : ℝ) - N.choose j) * y ^ j * (1 - y) ^ (N + d - j) := by
      have : 0 ≤ ((N + d).choose j : ℝ) - N.choose j := by linarith
      positivity
    have h8 : (1 - y) ^ (N - j) * (1 - (1 - y) ^ d) ≤ d * y := by
      have : 0 ≤ 1 - (1 - y) ^ d := by
        have : (1 - y) ^ d ≤ 1 := pow_le_one₀ hq0 hq1
        linarith
      nlinarith
    have h9 : 0 ≤ (1 - y) ^ (N - j) * (1 - (1 - y) ^ d) := by
      have : (1 - y) ^ d ≤ 1 := pow_le_one₀ hq0 hq1
      have : 0 ≤ 1 - (1 - y) ^ d := by linarith
      positivity
    rw [h6]
    have := mul_le_mul h4 h8 h9 (by positivity)
    linarith
  rw [abs_le]
  constructor <;> nlinarith

end GW
