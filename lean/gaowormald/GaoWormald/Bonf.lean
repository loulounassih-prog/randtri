import Mathlib

/-!
# Bonferroni inequalities

* For events `E p`, `p ∈ I`, on a finite set `Ω`: the alternating partial sums of the binomial
  moments `S_r = Σ_{|J| = r} #{∀ p ∈ J, E p}` lie above (`K` even) or below (`K` odd) the number
  of points where no `E p` holds.
* The same for independent events: `(1 - x)^N` lies within `C(N, K + 1) x^(K + 1)` of the
  alternating partial sum `Σ_{r ≤ K} (-1)^r C(N, r) x^r`, on the side given by the parity of `K`.
-/

open Finset

namespace GW

lemma alt_choose_succ (N K : ℕ) :
    ∑ r ∈ range (K + 1), (-1 : ℝ) ^ r * ((N + 1).choose r : ℝ) = (-1) ^ K * (N.choose K : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ]
    push_cast
    ring

lemma alt_choose (N K : ℕ) :
    ∑ r ∈ range (K + 1), (-1 : ℝ) ^ r * (N.choose r : ℝ) =
      if N = 0 then 1 else (-1) ^ K * ((N - 1).choose K : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [if_pos rfl, sum_range_succ']
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    rw [sum_eq_zero fun r _ => by simp]
    ring
  · rw [if_neg (by omega)]
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [alt_choose_succ, Nat.add_sub_cancel]

/-- Binomial moments as sums over the points. -/
lemma sum_powersetCard_card {Ω : Type*} (S : Finset Ω) (I : Finset ℕ) (E : ℕ → Ω → Prop)
    [∀ p, DecidablePred (E p)] (r : ℕ) :
    ∑ J ∈ I.powersetCard r, ((S.filter fun t => ∀ p ∈ J, E p t).card : ℝ) =
      ∑ t ∈ S, ((I.filter fun p => E p t).card.choose r : ℝ) := by
  classical
  have h1 : ∀ J : Finset ℕ, ((S.filter fun t => ∀ p ∈ J, E p t).card : ℝ) =
      ∑ t ∈ S, (if ∀ p ∈ J, E p t then (1 : ℝ) else 0) := by
    intro J; rw [card_filter]; push_cast; rfl
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 1
  rw [← card_powersetCard]
  congr 1
  ext J
  simp only [mem_filter, mem_powersetCard, subset_iff]
  constructor
  · rintro ⟨⟨hJ, hc⟩, h⟩
    exact ⟨fun p hp => ⟨hJ hp, h p hp⟩, hc⟩
  · rintro ⟨hJ, hc⟩
    exact ⟨⟨fun p hp => (hJ hp).1, hc⟩, fun p hp => (hJ hp).2⟩

/-- **Bonferroni.** `(-1)^K (Σ_{r ≤ K} (-1)^r S_r - #{no E}) ≥ 0`. -/
lemma bonferroni {Ω : Type*} (S : Finset Ω) (I : Finset ℕ) (E : ℕ → Ω → Prop)
    [∀ p, DecidablePred (E p)] (K : ℕ) :
    0 ≤ (-1 : ℝ) ^ K * (∑ r ∈ range (K + 1), (-1 : ℝ) ^ r *
      ∑ J ∈ I.powersetCard r, ((S.filter fun t => ∀ p ∈ J, E p t).card : ℝ) -
      ((S.filter fun t => ∀ p ∈ I, ¬ E p t).card : ℝ)) := by
  classical
  simp only [sum_powersetCard_card, mul_sum]
  rw [sum_comm]
  simp only [← mul_sum, alt_choose]
  have hN0 : ∀ t, (I.filter fun p => E p t).card = 0 ↔ ∀ p ∈ I, ¬ E p t := by
    intro t
    rw [card_eq_zero, filter_eq_empty_iff]
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter, ← sum_sub_distrib, mul_sum]
  refine sum_nonneg fun t _ => ?_
  by_cases h : (I.filter fun p => E p t).card = 0
  · rw [if_pos h, if_pos ((hN0 t).1 h)]; simp
  · rw [if_neg h, if_neg (fun h' => h ((hN0 t).2 h'))]
    simp only [Nat.cast_zero, sub_zero, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num

/-! ## Independent events -/

/-- Alternating partial sums of the binomial expansion of `(1 - x)^N`. -/
noncomputable def Tb (x : ℝ) (N K : ℕ) : ℝ :=
  ∑ r ∈ range (K + 1), (-1 : ℝ) ^ r * (N.choose r : ℝ) * x ^ r

lemma Tb_zero_left (x : ℝ) (K : ℕ) : Tb x 0 K = 1 := by
  rw [Tb, sum_range_succ']
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  rw [sum_eq_zero fun r _ => by simp]
  ring

lemma Tb_zero_right (x : ℝ) (N : ℕ) : Tb x N 0 = 1 := by simp [Tb]

lemma Tb_succ_succ (x : ℝ) (N K : ℕ) : Tb x (N + 1) (K + 1) = Tb x N (K + 1) - x * Tb x N K := by
  simp only [Tb]
  rw [sum_range_succ' _ (K + 1), sum_range_succ' _ (K + 1), mul_sum]
  simp only [Nat.choose_succ_succ, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  push_cast
  have : ∀ s ∈ range (K + 1), (-1 : ℝ) ^ (s + 1) * ((N.choose s : ℝ) + (N.choose (s + 1) : ℝ)) *
      x ^ (s + 1) = (-1 : ℝ) ^ (s + 1) * (N.choose (s + 1) : ℝ) * x ^ (s + 1) -
      x * ((-1 : ℝ) ^ s * (N.choose s : ℝ) * x ^ s) := fun s _ => by ring
  rw [sum_congr rfl this, sum_sub_distrib]
  ring

/-- **Bonferroni for independent events.** -/
lemma Tb_bound (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (N K : ℕ) :
    0 ≤ (-1 : ℝ) ^ (K + 1) * ((1 - x) ^ N - Tb x N K) ∧
      (-1 : ℝ) ^ (K + 1) * ((1 - x) ^ N - Tb x N K) ≤ (N.choose (K + 1) : ℝ) * x ^ (K + 1) := by
  induction N generalizing K with
  | zero => simp [Tb_zero_left]
  | succ N ih =>
    cases K with
    | zero =>
      rw [Tb_zero_right]
      have h1 : (1 - x) ^ (N + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have h2 := one_add_mul_le_pow (a := -x) (by linarith) (N + 1)
      rw [← sub_eq_add_neg] at h2
      constructor
      · simp; linarith
      · simp only [zero_add, pow_one, Nat.choose_one_right]
        push_cast at h2 ⊢
        linarith
    | succ K =>
      rw [Tb_succ_succ]
      obtain ⟨a1, a2⟩ := ih (K + 1)
      obtain ⟨b1, b2⟩ := ih K
      have e : (-1 : ℝ) ^ (K + 1 + 1) * ((1 - x) ^ (N + 1) - (Tb x N (K + 1) - x * Tb x N K)) =
          (-1 : ℝ) ^ (K + 1 + 1) * ((1 - x) ^ N - Tb x N (K + 1)) +
            x * ((-1 : ℝ) ^ (K + 1) * ((1 - x) ^ N - Tb x N K)) := by
        rw [pow_succ (1 - x) N]; ring
      rw [e]
      constructor
      · have := mul_nonneg hx0 b1
        linarith
      · rw [show N + 1 = N + 1 from rfl, Nat.choose_succ_succ (N) (K + 1)]
        push_cast
        have := mul_le_mul_of_nonneg_left b2 hx0
        calc (-1 : ℝ) ^ (K + 1 + 1) * ((1 - x) ^ N - Tb x N (K + 1)) +
              x * ((-1 : ℝ) ^ (K + 1) * ((1 - x) ^ N - Tb x N K))
            ≤ (N.choose (K + 1 + 1) : ℝ) * x ^ (K + 1 + 1) + x * ((N.choose (K + 1) : ℝ) * x ^ (K + 1)) :=
              add_le_add a2 this
          _ = ((N.choose (K + 1) : ℝ) + (N.choose (K + 1 + 1) : ℝ)) * x ^ (K + 1 + 1) := by ring

lemma abs_sub_Tb_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (N K : ℕ) :
    |(1 - x) ^ N - Tb x N K| ≤ (N.choose (K + 1) : ℝ) * x ^ (K + 1) := by
  obtain ⟨h1, h2⟩ := Tb_bound x hx0 hx1 N K
  rcases neg_one_pow_eq_or ℝ (K + 1) with h | h <;> rw [h] at h1 h2
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

end GW
