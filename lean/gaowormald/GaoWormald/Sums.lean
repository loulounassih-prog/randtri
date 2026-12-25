import GaoWormald.Forest

/-!
# Elementary sums

The tail `q k = P(G + G' ≥ k) = (k + 2) / 2^(k + 1)`, the fourth moment of the geometric tail,
square sums regrouped along antidiagonals, and the sums `Σ (i + 1)^(-1/2)`.
-/

open Finset

namespace GW

/-! ## The tail `q k` -/

/-- `q k = P(G + G' ≥ k) = (k + 2) / 2^(k + 1)`. -/
noncomputable def q (k : ℕ) : ℝ := (k + 2) / 2 ^ (k + 1)

lemma q_pos (k : ℕ) : 0 < q k := by unfold q; positivity

lemma q_succ_le (k : ℕ) : q (k + 1) ≤ q k := by
  unfold q
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ 2 (k + 1)]
  push_cast
  have : (0 : ℝ) < 2 ^ (k + 1) := by positivity
  nlinarith

lemma half_q_le_q_succ (k : ℕ) : q k / 2 ≤ q (k + 1) := by
  unfold q
  rw [div_div, ← pow_succ]
  push_cast
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

lemma q_anti : Antitone q := antitone_nat_of_succ_le q_succ_le

lemma q_zero : q 0 = 1 := by norm_num [q]

lemma q_le_one (k : ℕ) : q k ≤ 1 := q_zero ▸ q_anti (Nat.zero_le k)

lemma sum_Ico_q (k M : ℕ) :
    ∑ e ∈ Ico k (k + M), ((e : ℝ) + 1) / 2 ^ (e + 2) = q k - q (k + M) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [← add_assoc, sum_Ico_succ_top (by omega), ih]
    unfold q
    push_cast
    rw [show k + M + 2 = (k + M + 1) + 1 by ring, pow_succ]
    field_simp
    ring

/-- `Σ_{k ≤ e < M} (e + 1) 2^(-(e + 2)) ≤ q k`. -/
lemma sum_ind_le_q (k M : ℕ) :
    ∑ e ∈ range M, (if k ≤ e then ((e : ℝ) + 1) / 2 ^ (e + 2) else 0) ≤ q k := by
  rw [← sum_filter]
  rcases le_or_gt k M with h | h
  · have e : (range M).filter (fun e => k ≤ e) = Ico k (k + (M - k)) := by
      ext e; simp only [mem_filter, mem_range, mem_Ico]; omega
    rw [e, sum_Ico_q]
    linarith [q_pos (k + (M - k))]
  · have e : (range M).filter (fun e => k ≤ e) = ∅ := by
      rw [filter_eq_empty_iff]; intro e he; rw [mem_range] at he; omega
    rw [e, sum_empty]; exact (q_pos k).le

/-- Exact version, used for the lower bounds. -/
lemma sum_ind_eq_q (k M : ℕ) (h : k ≤ M) :
    ∑ e ∈ range M, (if k ≤ e then ((e : ℝ) + 1) / 2 ^ (e + 2) else 0) = q k - q M := by
  rw [← sum_filter]
  have e : (range M).filter (fun e => k ≤ e) = Ico k (k + (M - k)) := by
    ext e; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [e, sum_Ico_q, show k + (M - k) = M by omega]

/-! ## Fourth moments -/

/-- `Q4 u = Σ_{j ≥ 0} (u + j)^4 2^(-j)`. -/
noncomputable def Q4 (u : ℝ) : ℝ := 2 * u ^ 4 + 8 * u ^ 3 + 36 * u ^ 2 + 104 * u + 150

lemma sum_Ico_pow4 (k M : ℕ) :
    ∑ e ∈ Ico k (k + M), ((e : ℝ) + 1) ^ 4 / 2 ^ e =
      Q4 (k + 1) / 2 ^ k - Q4 (k + M + 1) / 2 ^ (k + M) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [← add_assoc, sum_Ico_succ_top (by omega), ih]
    unfold Q4
    push_cast
    rw [pow_succ]
    field_simp
    ring

lemma Q4_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Q4 u := by unfold Q4; positivity

lemma Q4_le {u : ℝ} (hu : 1 ≤ u) : Q4 u ≤ 300 * u ^ 4 := by
  unfold Q4
  have h1 : u ≤ u ^ 2 := by nlinarith
  have h2 : u ^ 2 ≤ u ^ 3 := by nlinarith
  have h3 : u ^ 3 ≤ u ^ 4 := by nlinarith
  nlinarith

/-- `Σ_{e ≥ k} (e + 1)^4 2^(-e) ≤ 300 (k + 1)^4 2^(-k)`. -/
lemma sum_pow4_le (k M : ℕ) :
    ∑ e ∈ range M, (if k ≤ e then ((e : ℝ) + 1) ^ 4 / 2 ^ e else 0) ≤
      300 * ((k : ℝ) + 1) ^ 4 / 2 ^ k := by
  rw [← sum_filter]
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hk : (1 : ℝ) ≤ k + 1 := by linarith
  have hQ : Q4 (k + 1) / 2 ^ k ≤ 300 * ((k : ℝ) + 1) ^ 4 / 2 ^ k :=
    div_le_div_of_nonneg_right (Q4_le hk) (by positivity)
  rcases le_or_gt k M with h | h
  · have e : (range M).filter (fun e => k ≤ e) = Ico k (k + (M - k)) := by
      ext e; simp only [mem_filter, mem_range, mem_Ico]; omega
    rw [e, sum_Ico_pow4]
    have : 0 ≤ Q4 ((k : ℝ) + (M - k : ℕ) + 1) / 2 ^ (k + (M - k)) :=
      div_nonneg (Q4_nonneg (by positivity)) (by positivity)
    linarith
  · have e : (range M).filter (fun e => k ≤ e) = ∅ := by
      rw [filter_eq_empty_iff]; intro e he; rw [mem_range] at he; omega
    rw [e, sum_empty]; positivity

/-! ## Square sums -/

/-- A sum over a square, regrouped along the antidiagonals. -/
lemma sum_square_le (N : ℕ) (g : ℕ → ℝ) (hg : ∀ e, 0 ≤ g e) :
    ∑ x ∈ range N, ∑ y ∈ range N, g (x + y) ≤ ∑ e ∈ range (2 * N), ((e : ℝ) + 1) * g e := by
  calc ∑ x ∈ range N, ∑ y ∈ range N, g (x + y)
      ≤ ∑ x ∈ range (2 * N), ∑ y ∈ range (2 * N - x), g (x + y) := by
        refine (sum_le_sum fun x hx => ?_).trans
          (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun x _ _ =>
            sum_nonneg fun _ _ => hg _)
        rw [mem_range] at hx
        exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun _ _ _ => hg _
    _ = ∑ e ∈ range (2 * N), ∑ p ∈ antidiagonal e, g (p.1 + p.2) :=
        (sum_range_antidiagonal (fun a b => g (a + b)) (2 * N)).symm
    _ = ∑ e ∈ range (2 * N), ((e : ℝ) + 1) * g e := by
        refine sum_congr rfl fun e _ => ?_
        rw [sum_congr rfl fun p hp => by rw [mem_antidiagonal.1 hp], sum_const,
          Finset.Nat.card_antidiagonal, nsmul_eq_mul]
        push_cast; ring

/-- `Σ_{x + y ≥ k} 2^(-(x + y)) ≤ 4 q k`. -/
lemma sum_square_geom_le (N k : ℕ) :
    ∑ x ∈ range N, ∑ y ∈ range N, (if k ≤ x + y then (1 / 2 : ℝ) ^ (x + y) else 0) ≤ 4 * q k := by
  refine (sum_square_le N (fun e => if k ≤ e then (1 / 2 : ℝ) ^ e else 0)
    (fun e => by split_ifs <;> positivity)).trans ?_
  have := sum_ind_le_q k (2 * N)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this (by norm_num))
  rw [mul_sum]
  refine sum_congr rfl fun e _ => ?_
  split_ifs
  · rw [pow_add, one_div, inv_pow]; field_simp; ring
  · ring

/-- `Σ_{x + y ≥ k} (x + y)^3 2^(-(x + y)) ≤ 300 (k + 1)^4 2^(-k)`. -/
lemma sum_square_cube_le (N k : ℕ) :
    ∑ x ∈ range N, ∑ y ∈ range N,
      (if k ≤ x + y then ((x + y : ℕ) : ℝ) ^ 3 * (1 / 2 : ℝ) ^ (x + y) else 0) ≤
      300 * ((k : ℝ) + 1) ^ 4 / 2 ^ k := by
  refine (sum_square_le N (fun e => if k ≤ e then ((e : ℕ) : ℝ) ^ 3 * (1 / 2 : ℝ) ^ e else 0)
    (fun e => by split_ifs <;> positivity)).trans ?_
  refine le_trans (sum_le_sum fun e _ => ?_) (sum_pow4_le k (2 * N))
  split_ifs
  · have he : (0 : ℝ) ≤ e := by positivity
    rw [one_div, inv_pow, ← div_eq_mul_inv, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : ((e : ℝ)) ^ 3 ≤ ((e : ℝ) + 1) ^ 3 := pow_le_pow_left₀ he (by linarith) 3
    nlinarith
  · simp

/-! ## Sums of `(i + 1)^(-1/2)` and of `Bf` -/

lemma sum_inv_sqrt_le (N : ℕ) : ∑ i ∈ range N, 1 / Real.sqrt (i + 1) ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    have ha := Real.sqrt_nonneg (N : ℝ)
    have hb : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hab : Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have ha2 := Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity)
    have hb2 := Real.sq_sqrt (show (0 : ℝ) ≤ N + 1 by positivity)
    have key : 1 / Real.sqrt ((N : ℝ) + 1) ≤ 2 * (Real.sqrt ((N : ℝ) + 1) - Real.sqrt N) := by
      rw [div_le_iff₀ hb]; nlinarith
    push_cast
    linarith

/-- The tail of `Bf`. -/
lemma sum_Bf_Ico_le (M M' : ℕ) :
    ∑ i ∈ Ico M M', Bf ((i : ℝ) + 1) ≤ 4 / Real.sqrt (3 * M + 1) := by
  calc ∑ i ∈ Ico M M', Bf ((i : ℝ) + 1) ≤ ∑ i ∈ Ico M M', 2 * ζ i :=
        sum_le_sum fun i _ => Bf_le_two_ζ i
    _ = 2 * ∑ i ∈ Ico M M', ζ i := by rw [mul_sum]
    _ ≤ 2 * (2 / Real.sqrt (3 * M + 1)) := mul_le_mul_of_nonneg_left (sum_ζ_Ico_le M M') (by norm_num)
    _ = 4 / Real.sqrt (3 * M + 1) := by ring

end GW
