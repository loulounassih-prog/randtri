import GaoWormald.Spine

/-!
# Bounds on forests

`Fz K s` is the weight of the forests of `K` trees with `s` nodes in all. We prove
* `Σ_{s < S} Fz K s ≤ 2^K`, and the lower bound `2^K (1 - K (3T + 1)^(-1/2))` once `K T ≤ S`;
* the point bound `Fz K s ≤ (1/2) K^3 2^K (s + K)^(-3/2)` (Lemma 2.1 of the paper, with a worse
  power of `K`, which costs only a power of `log n` later).
-/

open Finset

namespace GW

/-! ## Sums over antidiagonals -/

lemma sum_range_antidiagonal {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) (S : ℕ) :
    ∑ s ∈ range S, ∑ p ∈ antidiagonal s, f p.1 p.2 =
      ∑ a ∈ range S, ∑ b ∈ range (S - a), f a b := by
  induction S with
  | zero => simp
  | succ S ih =>
    have h1 : ∀ a ∈ range (S + 1), ∑ b ∈ range (S + 1 - a), f a b =
        ∑ b ∈ range (S - a), f a b + f a (S - a) := by
      intro a ha
      rw [mem_range] at ha
      rw [show S + 1 - a = (S - a) + 1 by omega, sum_range_succ]
    rw [sum_congr rfl h1, sum_add_distrib,
      sum_range_succ (fun a => ∑ b ∈ range (S - a), f a b), Nat.sub_self, range_zero, sum_empty,
      add_zero, sum_range_succ, ih, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => f a b) S]

lemma sum_antidiagonal_snd {M : Type*} [AddCommMonoid M] (f : ℕ → M) (s : ℕ) :
    ∑ p ∈ antidiagonal s, f p.2 = ∑ b ∈ range (s + 1), f b := by
  rw [← Finset.Nat.sum_antidiagonal_swap]
  simpa using Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a _ => f a) s

lemma sum_antidiagonal_fst {M : Type*} [AddCommMonoid M] (f : ℕ → M) (s : ℕ) :
    ∑ p ∈ antidiagonal s, f p.1 = ∑ a ∈ range (s + 1), f a := by
  simpa using Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a _ => f a) s

lemma sum_ζ_range_le (S : ℕ) : ∑ i ∈ range S, ζ i ≤ 2 := sum_ζ_le_two S

/-! ## Partial sums of forests -/

lemma sum_Fz_le (K S : ℕ) : ∑ s ∈ range S, Fz K s ≤ 2 ^ K := by
  induction K generalizing S with
  | zero =>
    simp only [Fz_zero, sum_ite_eq', mem_range, pow_zero]
    split_ifs <;> norm_num
  | succ K ih =>
    simp only [Fz_succ]
    rw [sum_range_antidiagonal (fun a b => ζ a * Fz K b)]
    calc ∑ a ∈ range S, ∑ b ∈ range (S - a), ζ a * Fz K b
        ≤ ∑ a ∈ range S, ζ a * 2 ^ K := by
          refine sum_le_sum fun a _ => ?_
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (ih _) (ζ_pos a).le
      _ = (∑ a ∈ range S, ζ a) * 2 ^ K := by rw [sum_mul]
      _ ≤ 2 * 2 ^ K := mul_le_mul_of_nonneg_right (sum_ζ_le_two S) (by positivity)
      _ = 2 ^ (K + 1) := by ring

lemma sum_Fz_mono (K : ℕ) {S S' : ℕ} (h : S ≤ S') :
    ∑ s ∈ range S, Fz K s ≤ ∑ s ∈ range S', Fz K s :=
  sum_le_sum_of_subset_of_nonneg (range_subset_range.2 h) fun _ _ _ => Fz_nonneg _ _

lemma pow_sum_ζ_le_sum_Fz (K T S : ℕ) (h : K * T ≤ S) (hS : 1 ≤ S) :
    (∑ a ∈ range T, ζ a) ^ K ≤ ∑ s ∈ range S, Fz K s := by
  induction K generalizing S with
  | zero =>
    simp only [Fz_zero, sum_ite_eq', mem_range, pow_zero]
    rw [if_pos (by omega)]
  | succ K ih =>
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · rw [range_zero, sum_empty, zero_pow (by omega)]
      exact sum_nonneg fun _ _ => Fz_nonneg _ _
    simp only [Fz_succ]
    rw [sum_range_antidiagonal (fun a b => ζ a * Fz K b)]
    have hih := ih (S + 1 - T) (by rw [Nat.succ_mul] at h; omega) (by rw [Nat.succ_mul] at h; omega)
    calc (∑ a ∈ range T, ζ a) ^ (K + 1)
        = ∑ a ∈ range T, ζ a * (∑ a ∈ range T, ζ a) ^ K := by rw [pow_succ', sum_mul]
      _ ≤ ∑ a ∈ range T, ζ a * ∑ b ∈ range (S - a), Fz K b := by
          refine sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (ζ_pos a).le
          rw [mem_range] at ha
          exact hih.trans (sum_Fz_mono K (by omega))
      _ ≤ ∑ a ∈ range S, ζ a * ∑ b ∈ range (S - a), Fz K b := by
          refine sum_le_sum_of_subset_of_nonneg (range_subset_range.2 ?_) fun a _ _ =>
            mul_nonneg (ζ_pos a).le (sum_nonneg fun _ _ => Fz_nonneg _ _)
          rw [Nat.succ_mul] at h; omega
      _ = ∑ a ∈ range S, ∑ b ∈ range (S - a), ζ a * Fz K b := by simp only [mul_sum]

lemma sum_ζ_range_ge (T : ℕ) : 2 * (1 - 1 / Real.sqrt (3 * T + 1)) ≤ ∑ i ∈ range T, ζ i := by
  rw [sum_ζ]
  have := centralBinom_div_le T
  have e : 2 * (T.centralBinom : ℝ) / 4 ^ T = 2 * ((T.centralBinom : ℝ) / 4 ^ T) := by ring
  rw [e]; linarith

lemma one_div_sqrt_le_one (T : ℕ) : 1 / Real.sqrt (3 * T + 1) ≤ 1 := by
  have hT : (0 : ℝ) ≤ T := by positivity
  rw [div_le_one (Real.sqrt_pos.2 (by positivity))]
  exact Real.one_le_sqrt.2 (by linarith)

/-- Lower bound on the partial sums of forests. -/
lemma sum_Fz_ge (K T S : ℕ) (h : K * T ≤ S) (hS : 1 ≤ S) :
    2 ^ K * (1 - K / Real.sqrt (3 * T + 1)) ≤ ∑ s ∈ range S, Fz K s := by
  refine le_trans ?_ (pow_sum_ζ_le_sum_Fz K T S h hS)
  set e := 1 / Real.sqrt (3 * T + 1) with he
  have he1 : e ≤ 1 := one_div_sqrt_le_one T
  have he0 : 0 ≤ e := by rw [he]; positivity
  have hb := one_add_mul_le_pow (a := -e) (by linarith) K
  calc 2 ^ K * (1 - K / Real.sqrt (3 * T + 1)) = 2 ^ K * (1 + K * (-e)) := by
        rw [he]; ring
    _ ≤ 2 ^ K * (1 + -e) ^ K := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (2 * (1 - e)) ^ K := by rw [mul_pow]; ring
    _ ≤ (∑ a ∈ range T, ζ a) ^ K :=
        pow_le_pow_left₀ (by linarith) (sum_ζ_range_ge T) K

/-! ## The function `x^(-3/2)` -/

/-- `x^(-3/2)`. -/
noncomputable def Bf (x : ℝ) : ℝ := 1 / (x * Real.sqrt x)

lemma Bf_pos {x : ℝ} (hx : 0 < x) : 0 < Bf x := by
  unfold Bf; have := Real.sqrt_pos.2 hx; positivity

lemma mul_sqrt_mono {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : a * Real.sqrt a ≤ b * Real.sqrt b :=
  mul_le_mul h (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _) (ha.trans h)

lemma Bf_anti {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : Bf y ≤ Bf x := by
  unfold Bf
  have h1 : 0 < x * Real.sqrt x := mul_pos hx (Real.sqrt_pos.2 hx)
  exact one_div_le_one_div_of_le h1 (mul_sqrt_mono hx.le h)

/-- Scaling: if `a v ≤ b u` then `a^(3/2) u^(-3/2) ≤ b^(3/2) v^(-3/2)`. -/
lemma Bf_scale {a b u v : ℝ} (ha : 0 < a) (hu : 0 < u) (hv : 0 < v) (h : a * v ≤ b * u) :
    a * Real.sqrt a * Bf u ≤ b * Real.sqrt b * Bf v := by
  have hb : 0 < b := by
    by_contra hb; rw [not_lt] at hb
    have : b * u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb hu.le
    nlinarith [mul_pos ha hv]
  have hsu := Real.sqrt_pos.2 hu
  have hsv := Real.sqrt_pos.2 hv
  unfold Bf
  rw [mul_one_div, mul_one_div, div_le_div_iff₀ (mul_pos hu hsu) (mul_pos hv hsv)]
  have key := mul_sqrt_mono (mul_pos ha hv).le h
  rw [Real.sqrt_mul ha.le, Real.sqrt_mul hb.le] at key
  nlinarith [key]

lemma ζ_le_Bf (m : ℕ) : ζ m ≤ Bf (m + 1) := by
  have := ζ_le m; unfold Bf; exact this

lemma Bf_le_two_ζ (m : ℕ) : Bf (m + 1) ≤ 2 * ζ m := by
  have := le_ζ m
  unfold Bf
  have h : 1 / (2 * ((↑m + 1) * Real.sqrt (↑m + 1))) = (1 / ((↑m + 1) * Real.sqrt (↑m + 1))) / 2 := by
    rw [div_div, mul_comm]
  rw [h] at this; linarith

lemma one_add_mul_sqrt_le (K : ℝ) (hK : 0 ≤ K) :
    1 + K * Real.sqrt K ≤ (K + 1) * Real.sqrt (K + 1) := by
  have h1 : Real.sqrt K ≤ Real.sqrt (K + 1) := Real.sqrt_le_sqrt (by linarith)
  have h2 : 1 ≤ Real.sqrt (K + 1) := Real.one_le_sqrt.2 (by linarith)
  nlinarith

/-- The point bound for forests. -/
lemma Fz_le (K : ℕ) (hK : 1 ≤ K) (s : ℕ) :
    Fz K s ≤ 1 / 2 * (K : ℝ) ^ 3 * 2 ^ K * Bf (s + K) := by
  induction K, hK using Nat.le_induction generalizing s with
  | base =>
    rw [Fz_one]
    have := ζ_le_Bf s
    norm_num; linarith
  | succ K hK ih =>
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    set v : ℝ := s + K + 1 with hv
    have hv0 : 0 < v := by positivity
    set c := (K + 1 : ℝ) * Real.sqrt (K + 1) with hc
    have hc0 : 0 ≤ c := by positivity
    rw [Fz_succ, ← sum_filter_add_sum_filter_not (antidiagonal s) (fun p => s ≤ (K + 1) * p.1)]
    -- the first tree is large
    have part1 : ∑ p ∈ (antidiagonal s).filter (fun p => s ≤ (K + 1) * p.1), ζ p.1 * Fz K p.2 ≤
        c * Bf v * 2 ^ K := by
      calc _ ≤ ∑ p ∈ (antidiagonal s).filter (fun p => s ≤ (K + 1) * p.1), c * Bf v * Fz K p.2 := by
            refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_right ?_ (Fz_nonneg _ _)
            rw [mem_filter] at hp
            have h1 := ζ_le_Bf p.1
            have h2 : (1 : ℝ) * Real.sqrt 1 * Bf (p.1 + 1) ≤ (K + 1) * Real.sqrt (K + 1) * Bf v := by
              refine Bf_scale one_pos (by positivity) hv0 ?_
              have : (s : ℝ) ≤ (K + 1) * p.1 := by exact_mod_cast hp.2
              rw [hv]; nlinarith
            simp only [Real.sqrt_one, mul_one, one_mul] at h2
            linarith
        _ ≤ ∑ p ∈ antidiagonal s, c * Bf v * Fz K p.2 :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ =>
              mul_nonneg (mul_nonneg hc0 (Bf_pos hv0).le) (Fz_nonneg _ _)
        _ = c * Bf v * ∑ b ∈ range (s + 1), Fz K b := by
            rw [← mul_sum, sum_antidiagonal_snd (fun b => Fz K b)]
        _ ≤ c * Bf v * 2 ^ K :=
            mul_le_mul_of_nonneg_left (sum_Fz_le K _) (mul_nonneg hc0 (Bf_pos hv0).le)
    -- the other trees are large
    have part2 : ∑ p ∈ (antidiagonal s).filter (fun p => ¬ s ≤ (K + 1) * p.1), ζ p.1 * Fz K p.2 ≤
        2 * (1 / 2 * 2 ^ K * (K * Real.sqrt K) * (c * Bf v)) := by
      calc _ ≤ ∑ p ∈ (antidiagonal s).filter (fun p => ¬ s ≤ (K + 1) * p.1),
            ζ p.1 * (1 / 2 * 2 ^ K * (K * Real.sqrt K) * (c * Bf v)) := by
            refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (ζ_pos _).le
            rw [mem_filter, mem_antidiagonal] at hp
            have hb : (K : ℝ) * v ≤ (K + 1) * (p.2 + K) := by
              have : (K + 1) * p.1 < s := by omega
              have e : p.2 = s - p.1 := by omega
              have h' : K * (s + K + 1) ≤ (K + 1) * (p.2 + K) := by
                rw [e]; zify [show p.1 ≤ s by omega]; nlinarith
              rw [hv]; exact_mod_cast h'
            have h2 := Bf_scale hK' (by positivity) hv0 hb
            have h3 := ih p.2
            have hsq : (K : ℝ) ^ 3 = K * Real.sqrt K * (K * Real.sqrt K) := by
              have := Real.mul_self_sqrt hK'.le
              nlinarith
            rw [hsq] at h3
            calc Fz K p.2 ≤ 1 / 2 * (K * Real.sqrt K * (K * Real.sqrt K)) * 2 ^ K * Bf (p.2 + K) := h3
              _ = 1 / 2 * 2 ^ K * (K * Real.sqrt K) * (K * Real.sqrt K * Bf (p.2 + K)) := by ring
              _ ≤ 1 / 2 * 2 ^ K * (K * Real.sqrt K) * (c * Bf v) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  rw [hc]; exact_mod_cast h2
        _ ≤ ∑ p ∈ antidiagonal s, ζ p.1 * (1 / 2 * 2 ^ K * (K * Real.sqrt K) * (c * Bf v)) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ =>
              mul_nonneg (ζ_pos _).le (by have := (Bf_pos hv0).le; positivity)
        _ = (∑ a ∈ range (s + 1), ζ a) * (1 / 2 * 2 ^ K * (K * Real.sqrt K) * (c * Bf v)) := by
            rw [← sum_mul, sum_antidiagonal_fst (fun a => ζ a)]
        _ ≤ 2 * (1 / 2 * 2 ^ K * (K * Real.sqrt K) * (c * Bf v)) :=
            mul_le_mul_of_nonneg_right (sum_ζ_le_two _) (by have := (Bf_pos hv0).le; positivity)
    have hkey := one_add_mul_sqrt_le (K : ℝ) hK'.le
    have hsq1 := Real.mul_self_sqrt (show (0 : ℝ) ≤ K + 1 by positivity)
    have hB := (Bf_pos hv0).le
    have e : ((s : ℕ) : ℝ) + ((K + 1 : ℕ) : ℝ) = v := by rw [hv]; push_cast; ring
    rw [e]
    have : c * Bf v * 2 ^ K + 2 * (1 / 2 * 2 ^ K * (K * Real.sqrt K) * (c * Bf v)) =
        2 ^ K * Bf v * (c * (1 + K * Real.sqrt K)) := by ring
    have hc2 : c * (1 + K * Real.sqrt K) ≤ ((K : ℝ) + 1) ^ 3 := by
      calc c * (1 + K * Real.sqrt K) ≤ c * c := mul_le_mul_of_nonneg_left hkey hc0
        _ = (K + 1) ^ 2 * (Real.sqrt (K + 1) * Real.sqrt (K + 1)) := by rw [hc]; ring
        _ = ((K : ℝ) + 1) ^ 3 := by rw [hsq1]; ring
    calc _ ≤ c * Bf v * 2 ^ K + 2 * (1 / 2 * 2 ^ K * (K * Real.sqrt K) * (c * Bf v)) :=
          add_le_add part1 part2
      _ = 2 ^ K * Bf v * (c * (1 + K * Real.sqrt K)) := this
      _ ≤ 2 ^ K * Bf v * ((K : ℝ) + 1) ^ 3 := mul_le_mul_of_nonneg_left hc2 (by positivity)
      _ = 1 / 2 * ((K + 1 : ℕ) : ℝ) ^ 3 * 2 ^ (K + 1) * Bf v := by push_cast; ring

end GW
