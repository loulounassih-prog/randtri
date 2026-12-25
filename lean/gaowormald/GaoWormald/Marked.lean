import GaoWormald.Fringe

/-!
# Marked vertices: one vertex, expected numbers, the two extreme vertices

For `k ≥ 1` (all constants explicit):
* `P_m(the vertex p + 2 is marked) ≤ Mk k = 6 q k + 32 Ck k` (Lemma 2.2 of the paper);
* the expected number of marked vertices is at most `6 (m + 1) q k + 32 Ck k √(m + 1)`;
* the expected number of marked vertices whose pocket has more than `L` nodes is at most
  `24 (m + 1) Ck k / √(3 L - 2) + 32 Ck k √(m + 1)` (Lemma 3.3, in expectation);
* the vertices `1` and `m + 2` are marked with probability at most `Sk k = 900 (k + 1)^4 2^(-k)`.
-/

open Finset

namespace GW

/-! ## Ratios of `ζ` -/

lemma sqrt_two_le : Real.sqrt 2 ≤ 3 / 2 := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

lemma ζ_sub_le (m j : ℕ) (hj : j ≤ m) (h : 2 * j ≤ m + 1) : ζ (m - j) ≤ 6 * ζ m := by
  have h1 := ζ_le_Bf (m - j)
  have h2 : (1 : ℝ) * Real.sqrt 1 * Bf ((m - j : ℕ) + 1) ≤ 2 * Real.sqrt 2 * Bf (m + 1) := by
    refine Bf_scale one_pos (by positivity) (by positivity) ?_
    have : ((m - j : ℕ) : ℝ) = m - j := by rw [Nat.cast_sub hj]
    rw [this]
    have : (2 * j : ℝ) ≤ m + 1 := by exact_mod_cast h
    linarith
  have h3 := Bf_le_two_ζ m
  have h4 := sqrt_two_le
  have hB : 0 ≤ Bf ((m : ℝ) + 1) := (Bf_pos (by positivity)).le
  simp only [Real.sqrt_one, mul_one, one_mul] at h2
  have hz := ζ_pos m
  nlinarith

lemma Bf_le_ζ (m n : ℕ) (hn : 1 ≤ n) (h : m + 1 ≤ 4 * n) : Bf n ≤ 16 * ζ m := by
  have h2 : (1 : ℝ) * Real.sqrt 1 * Bf n ≤ 4 * Real.sqrt 4 * Bf (m + 1) := by
    refine Bf_scale one_pos (by exact_mod_cast hn) (by positivity) ?_
    have : ((m : ℝ) + 1) ≤ 4 * n := by exact_mod_cast h
    linarith
  rw [show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    at h2
  have h3 := Bf_le_two_ζ m
  simp only [Real.sqrt_one, mul_one, one_mul] at h2
  linarith

lemma mu_one {k : ℕ} (hk : 1 ≤ k) : mu k 1 = 0 := by
  rw [mu_succ]; simp; omega

/-- A large marked pocket weighs at most `16 Ck k ζ m`. -/
lemma mu_le_ζ (k m j : ℕ) (hk : 1 ≤ k) (hj : j ≤ m) (h : m + 1 < 2 * j) :
    mu k j ≤ 16 * Ck k * ζ m := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [mu_one hk]; have := ζ_pos m; have := Ck_nonneg k; positivity
  have h1 := mu_succ_le k n hk
  have h2 := Bf_le_ζ m n hn (by omega)
  have := Ck_nonneg k
  calc mu k (n + 1) ≤ Ck k * Bf n := h1
    _ ≤ Ck k * (16 * ζ m) := mul_le_mul_of_nonneg_left h2 this
    _ = 16 * Ck k * ζ m := by ring

/-! ## One vertex -/

/-- The bound on the probability that a given vertex is marked. -/
noncomputable def Mk (k : ℕ) : ℝ := 6 * q k + 32 * Ck k

/-- One position, for an event `E` that implies the mark. -/
lemma prob_fringeAt_le_of_mk (m p k : ℕ) (hk : 1 ≤ k) (E : BT → Prop) [DecidablePred E]
    (hE : ∀ θ, E θ → mk k θ) :
    (((trees m).filter fun t => E (fringeAt t p)).card : ℝ) / catalan m ≤
      6 * ∑ j ∈ range (m + 1), wE E j + 32 * Ck k := by
  refine (prob_fringeAt_le m p E).trans ?_
  have hwE : ∀ j, wE E j ≤ mu k j := fun j => sum_le_sum fun θ _ => by
    by_cases h : E θ
    · simp [h, hE θ h]
    · simp only [h, if_false]; split_ifs <;> simp [(wt_pos θ).le]
  have hz := ζ_pos m
  rw [← sum_filter_add_sum_filter_not (range (m + 1)) (fun j => 2 * j ≤ m + 1)]
  refine add_le_add ?_ ?_
  · calc ∑ j ∈ (range (m + 1)).filter (fun j => 2 * j ≤ m + 1), wE E j * (ζ (m - j) / ζ m)
        ≤ ∑ j ∈ (range (m + 1)).filter (fun j => 2 * j ≤ m + 1), wE E j * 6 := by
          refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (wE_nonneg E j)
          rw [mem_filter, mem_range] at hj
          rw [div_le_iff₀ hz]
          exact ζ_sub_le m j (by omega) hj.2
      _ ≤ ∑ j ∈ range (m + 1), wE E j * 6 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ =>
            mul_nonneg (wE_nonneg E j) (by norm_num)
      _ = 6 * ∑ j ∈ range (m + 1), wE E j := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  · calc ∑ j ∈ (range (m + 1)).filter (fun j => ¬ 2 * j ≤ m + 1), wE E j * (ζ (m - j) / ζ m)
        ≤ ∑ j ∈ (range (m + 1)).filter (fun j => ¬ 2 * j ≤ m + 1), 16 * Ck k * ζ (m - j) := by
          refine sum_le_sum fun j hj => ?_
          rw [mem_filter, mem_range] at hj
          have h1 := (hwE j).trans (mu_le_ζ k m j hk (by omega) (by omega))
          rw [mul_div_assoc', div_le_iff₀ hz]
          have := (ζ_pos (m - j)).le
          nlinarith
      _ ≤ ∑ j ∈ range (m + 1), 16 * Ck k * ζ (m - j) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ =>
            mul_nonneg (by have := Ck_nonneg k; positivity) (ζ_pos _).le
      _ = 16 * Ck k * ∑ j ∈ range (m + 1), ζ j := by
          rw [← mul_sum, ← sum_range_reflect]
          congr 1
          exact sum_congr rfl fun j hj => by rw [mem_range] at hj; congr 1; omega
      _ ≤ 16 * Ck k * 2 := mul_le_mul_of_nonneg_left (sum_ζ_le_two _)
          (by have := Ck_nonneg k; positivity)
      _ = 32 * Ck k := by ring

/-- **One vertex.** -/
lemma prob_mk_le (m p k : ℕ) (hk : 1 ≤ k) :
    (((trees m).filter fun t => mk k (fringeAt t p)).card : ℝ) / catalan m ≤ Mk k := by
  refine (prob_fringeAt_le_of_mk m p k hk (mk k) fun _ h => h).trans ?_
  have : ∑ j ∈ range (m + 1), wE (mk k) j ≤ q k := sum_mu_le k m hk
  unfold Mk; linarith

/-! ## Expected numbers -/

/-- Expected number of positions where `E` holds, for an event `E` that implies the mark. -/
lemma expect_le_of_mk (m k : ℕ) (hk : 1 ≤ k) (E : BT → Prop) [DecidablePred E]
    (hE : ∀ θ, E θ → mk k θ) :
    ∑ p ∈ range m, (((trees m).filter fun t => E (fringeAt t p)).card : ℝ) / catalan m ≤
      6 * (m + 1) * ∑ j ∈ range (m + 1), wE E j + 32 * Ck k * Real.sqrt (m + 1) := by
  have hnil : ¬ E .nil := fun h => not_mk_nil hk (hE _ h)
  refine (sum_prob_fringeAt_le m E hnil).trans ?_
  have hwE : ∀ j, wE E j ≤ mu k j := fun j => sum_le_sum fun θ _ => by
    by_cases h : E θ
    · simp [h, hE θ h]
    · simp only [h, if_false]; split_ifs <;> simp [(wt_pos θ).le]
  have hz := ζ_pos m
  rw [← sum_filter_add_sum_filter_not (range (m + 1)) (fun j => 2 * j ≤ m + 1)]
  refine add_le_add ?_ ?_
  · calc ∑ j ∈ (range (m + 1)).filter (fun j => 2 * j ≤ m + 1),
          ((m + 1 - j : ℕ) : ℝ) * wE E j * (ζ (m - j) / ζ m)
        ≤ ∑ j ∈ (range (m + 1)).filter (fun j => 2 * j ≤ m + 1), ((m : ℝ) + 1) * wE E j * 6 := by
          refine sum_le_sum fun j hj => ?_
          rw [mem_filter, mem_range] at hj
          have h1 : ζ (m - j) / ζ m ≤ 6 := by
            rw [div_le_iff₀ hz]; exact ζ_sub_le m j (by omega) hj.2
          have h2 : ((m + 1 - j : ℕ) : ℝ) ≤ m + 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast; have : (0 : ℝ) ≤ j := by positivity
            linarith
          have := wE_nonneg E j
          have := (ζ_pos (m - j)).le
          have : 0 ≤ ζ (m - j) / ζ m := by positivity
          calc ((m + 1 - j : ℕ) : ℝ) * wE E j * (ζ (m - j) / ζ m)
              ≤ ((m : ℝ) + 1) * wE E j * (ζ (m - j) / ζ m) := by gcongr
            _ ≤ ((m : ℝ) + 1) * wE E j * 6 := by gcongr
      _ ≤ ∑ j ∈ range (m + 1), ((m : ℝ) + 1) * wE E j * 6 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ =>
            mul_nonneg (mul_nonneg (by positivity) (wE_nonneg E j)) (by norm_num)
      _ = 6 * (m + 1) * ∑ j ∈ range (m + 1), wE E j := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  · calc ∑ j ∈ (range (m + 1)).filter (fun j => ¬ 2 * j ≤ m + 1),
          ((m + 1 - j : ℕ) : ℝ) * wE E j * (ζ (m - j) / ζ m)
        ≤ ∑ j ∈ (range (m + 1)).filter (fun j => ¬ 2 * j ≤ m + 1),
            16 * Ck k * (1 / Real.sqrt ((m - j : ℕ) + 1)) := by
          refine sum_le_sum fun j hj => ?_
          rw [mem_filter, mem_range] at hj
          have h1 := (hwE j).trans (mu_le_ζ k m j hk (by omega) (by omega))
          have h2 := ζ_le_Bf (m - j)
          have hcast : ((m + 1 - j : ℕ) : ℝ) = ((m - j : ℕ) : ℝ) + 1 := by
            rw [show m + 1 - j = (m - j) + 1 by omega]; push_cast; ring
          have hx : (0 : ℝ) < ((m - j : ℕ) : ℝ) + 1 := by positivity
          have hs := Real.sqrt_pos.2 hx
          have h3 : (((m - j : ℕ) : ℝ) + 1) * ζ (m - j) ≤ 1 / Real.sqrt ((m - j : ℕ) + 1) := by
            calc (((m - j : ℕ) : ℝ) + 1) * ζ (m - j) ≤ (((m - j : ℕ) : ℝ) + 1) * Bf ((m - j : ℕ) + 1) :=
                  mul_le_mul_of_nonneg_left h2 hx.le
              _ = 1 / Real.sqrt ((m - j : ℕ) + 1) := by unfold Bf; field_simp
          rw [hcast]
          have hw := wE_nonneg E j
          have hC := Ck_nonneg k
          calc (((m - j : ℕ) : ℝ) + 1) * wE E j * (ζ (m - j) / ζ m)
              = wE E j / ζ m * ((((m - j : ℕ) : ℝ) + 1) * ζ (m - j)) := by ring
            _ ≤ 16 * Ck k * ((((m - j : ℕ) : ℝ) + 1) * ζ (m - j)) := by
                refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hx.le (ζ_pos _).le)
                rw [div_le_iff₀ hz]; exact h1
            _ ≤ 16 * Ck k * (1 / Real.sqrt ((m - j : ℕ) + 1)) :=
                mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ ∑ j ∈ range (m + 1), 16 * Ck k * (1 / Real.sqrt ((m - j : ℕ) + 1)) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ =>
            mul_nonneg (by have := Ck_nonneg k; positivity) (by positivity)
      _ = 16 * Ck k * ∑ i ∈ range (m + 1), 1 / Real.sqrt ((i : ℕ) + 1) := by
          rw [← mul_sum, ← sum_range_reflect]
          congr 1
          exact sum_congr rfl fun j hj => by
            rw [mem_range] at hj
            simp only [show m + 1 - 1 - j = m - j by omega, show m - (m - j) = j by omega]
      _ ≤ 16 * Ck k * (2 * Real.sqrt ((m + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sqrt_le (m + 1)) (by have := Ck_nonneg k; positivity)
      _ = 32 * Ck k * Real.sqrt (m + 1) := by push_cast; ring

/-- Expected number of marked vertices. -/
lemma expect_mk_le (m k : ℕ) (hk : 1 ≤ k) :
    ∑ p ∈ range m, (((trees m).filter fun t => mk k (fringeAt t p)).card : ℝ) / catalan m ≤
      6 * (m + 1) * q k + 32 * Ck k * Real.sqrt (m + 1) := by
  refine (expect_le_of_mk m k hk (mk k) fun _ h => h).trans ?_
  have : ∑ j ∈ range (m + 1), wE (mk k) j ≤ q k := sum_mu_le k m hk
  have : (0 : ℝ) ≤ 6 * (m + 1) := by positivity
  nlinarith

lemma sum_Bf_Ico_le' (L M : ℕ) (hL : 1 ≤ L) :
    ∑ n ∈ Ico L M, Bf n ≤ 4 / Real.sqrt (3 * (L - 1 : ℕ) + 1) := by
  rcases le_or_gt L M with h | h
  · have := sum_Bf_Ico_le (L - 1) (M - 1)
    rw [sum_Ico_eq_sum_range] at this ⊢
    rw [show M - 1 - (L - 1) = M - L by omega] at this
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) this
    congr 1; push_cast [Nat.cast_sub hL]; ring
  · rw [Ico_eq_empty (by omega), sum_empty]; positivity

/-- Expected number of marked vertices whose pocket has more than `L` nodes. -/
lemma expect_nonlocal_le (m k L : ℕ) (hk : 1 ≤ k) (hL : 1 ≤ L) :
    ∑ p ∈ range m, (((trees m).filter fun t =>
        mk k (fringeAt t p) ∧ L < (fringeAt t p).numNodes).card : ℝ) / catalan m ≤
      6 * (m + 1) * (Ck k * (4 / Real.sqrt (3 * (L - 1 : ℕ) + 1))) +
        32 * Ck k * Real.sqrt (m + 1) := by
  refine (expect_le_of_mk m k hk (fun θ => mk k θ ∧ L < θ.numNodes) fun _ h => h.1).trans ?_
  refine add_le_add (mul_le_mul_of_nonneg_left ?_
    (by positivity : (0 : ℝ) ≤ 6 * ((m : ℝ) + 1))) le_rfl
  rw [sum_range_succ']
  have h0 : wE (fun θ => mk k θ ∧ L < θ.numNodes) 0 = 0 := by
    simp [wE, trees, BinaryTree.treesOfNumNodesEq_zero, not_mk_nil hk]
  rw [h0, add_zero]
  have hterm : ∀ n ∈ range m, wE (fun θ => mk k θ ∧ L < θ.numNodes) (n + 1) ≤
      if L ≤ n then Ck k * Bf n else 0 := by
    intro n _
    split_ifs with h
    · refine le_trans (sum_le_sum fun θ _ => ?_) (mu_succ_le k n hk)
      by_cases h1 : mk k θ ∧ L < θ.numNodes
      · simp [h1, h1.1]
      · simp only [h1, if_false]; split_ifs <;> simp [(wt_pos θ).le]
    · refine le_of_eq (sum_eq_zero fun θ hθ => ?_)
      rw [mem_trees] at hθ
      rw [if_neg (by omega)]
  refine (sum_le_sum hterm).trans ?_
  rw [← sum_filter]
  have e : (range m).filter (fun n => L ≤ n) = Ico L m := by
    ext n; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [e, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_Bf_Ico_le' L m hL) (Ck_nonneg k)

/-! ## The vertices `1` and `m + 2` -/

lemma prob_eq_sum_wt (m : ℕ) (E : BT → Prop) [DecidablePred E] :
    (((trees m).filter E).card : ℝ) / catalan m = (∑ t ∈ trees m, if E t then wt t else 0) / ζ m := by
  have := card_filter_trees_eq E m
  rw [this, wE]
  unfold ζ
  have : (0 : ℝ) < catalan m := by exact_mod_cast catalan_pos' m
  field_simp

/-- The bound for the two extreme vertices. -/
noncomputable def Sk (k : ℕ) : ℝ := 900 * ((k : ℝ) + 1) ^ 4 / 2 ^ k

lemma Sk_nonneg (k : ℕ) : 0 ≤ Sk k := by unfold Sk; positivity

lemma sum_spine_ge_le (m k : ℕ) (hm : 1 ≤ m) (sp : BT → ℕ) (hsp : ∀ t, sp t ≤ t.numNodes)
    (hR : ∀ x, ∑ t ∈ trees m, (if sp t = x then wt t else 0) = Rw x m) :
    (((trees m).filter fun t => k + 1 ≤ sp t).card : ℝ) / catalan m ≤ Sk k := by
  rw [prob_eq_sum_wt]
  have hmaps : ∀ t ∈ trees m, sp t ∈ range (m + 1) := fun t ht => by
    rw [mem_range]; have := hsp t; rw [mem_trees.1 ht] at this; omega
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ x ∈ range (m + 1), ∑ t ∈ (trees m).filter (fun t => sp t = x),
      (if k + 1 ≤ sp t then wt t else 0) = if k + 1 ≤ x then Rw x m else 0 := by
    intro x _
    rw [← hR x, sum_filter]
    split_ifs with h
    · exact sum_congr rfl fun t _ => by split_ifs <;> simp_all
    · exact sum_eq_zero fun t _ => by split_ifs <;> simp_all; omega
  rw [sum_congr rfl hfib]
  have hz := ζ_pos m
  have hBm : Bf m ≤ 6 * ζ m := by
    have h2 : (1 : ℝ) * Real.sqrt 1 * Bf m ≤ 2 * Real.sqrt 2 * Bf (m + 1) := by
      refine Bf_scale one_pos (by exact_mod_cast hm) (by positivity) ?_
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have h3 := Bf_le_two_ζ m
    have h4 := sqrt_two_le
    have hB : 0 ≤ Bf ((m : ℝ) + 1) := (Bf_pos (by positivity)).le
    simp only [Real.sqrt_one, mul_one, one_mul] at h2
    nlinarith
  have hterm : ∀ x ∈ range (m + 1), (if k + 1 ≤ x then Rw x m else 0) ≤
      Bf m / 2 * (if k ≤ x then ((x : ℝ) + 1) ^ 4 / 2 ^ x else 0) := by
    intro x hx
    rw [mem_range] at hx
    split_ifs with h1 h2
    · rw [Rw_eq, if_pos (by omega)]
      have hF := Fz_le x (by omega) (m - x)
      rw [show ((m - x : ℕ) : ℝ) + x = m by rw [Nat.cast_sub (by omega)]; ring] at hF
      have hx0 : (0 : ℝ) ≤ x := by positivity
      have hB : 0 ≤ Bf m := (Bf_pos (by exact_mod_cast hm)).le
      calc (1 / 4 : ℝ) ^ x * Fz x (m - x) ≤ (1 / 4 : ℝ) ^ x * (1 / 2 * (x : ℝ) ^ 3 * 2 ^ x * Bf m) :=
            mul_le_mul_of_nonneg_left hF (by positivity)
        _ = Bf m / 2 * ((x : ℝ) ^ 3 / 2 ^ x) := by
            rw [show (1 / 4 : ℝ) ^ x * (1 / 2 * (x : ℝ) ^ 3 * 2 ^ x * Bf m) =
              ((1 / 4 : ℝ) ^ x * 2 ^ x) * (1 / 2 * (x : ℝ) ^ 3 * Bf m) by ring,
              show (1 / 4 : ℝ) ^ x * 2 ^ x = 1 / 2 ^ x by
                rw [← mul_pow, show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num, one_div_pow]]
            ring
        _ ≤ Bf m / 2 * (((x : ℝ) + 1) ^ 4 / 2 ^ x) := by
            refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity))
              (by positivity)
            have : (x : ℝ) ^ 3 ≤ ((x : ℝ) + 1) ^ 3 := pow_le_pow_left₀ hx0 (by linarith) 3
            nlinarith
    · omega
    · have hB : 0 ≤ Bf m := (Bf_pos (by exact_mod_cast hm)).le
      positivity
    · simp
  rw [div_le_iff₀ hz]
  calc ∑ x ∈ range (m + 1), (if k + 1 ≤ x then Rw x m else 0)
      ≤ ∑ x ∈ range (m + 1), Bf m / 2 * (if k ≤ x then ((x : ℝ) + 1) ^ 4 / 2 ^ x else 0) :=
        sum_le_sum hterm
    _ = Bf m / 2 * ∑ x ∈ range (m + 1), (if k ≤ x then ((x : ℝ) + 1) ^ 4 / 2 ^ x else 0) := by
        rw [mul_sum]
    _ ≤ Bf m / 2 * (300 * ((k : ℝ) + 1) ^ 4 / 2 ^ k) :=
        mul_le_mul_of_nonneg_left (sum_pow4_le k (m + 1))
          (by have := (Bf_pos (show (0 : ℝ) < m by exact_mod_cast hm)).le; positivity)
    _ ≤ 6 * ζ m / 2 * (300 * ((k : ℝ) + 1) ^ 4 / 2 ^ k) := by gcongr
    _ = Sk k * ζ m := by unfold Sk; ring

lemma prob_leftSpine_le (m k : ℕ) (hm : 1 ≤ m) :
    (((trees m).filter fun t => k + 1 ≤ leftSpine t).card : ℝ) / catalan m ≤ Sk k :=
  sum_spine_ge_le m k hm leftSpine leftSpine_le (fun y => sum_leftSpine y m)

lemma prob_rightSpine_le (m k : ℕ) (hm : 1 ≤ m) :
    (((trees m).filter fun t => k + 1 ≤ rightSpine t).card : ℝ) / catalan m ≤ Sk k :=
  sum_spine_ge_le m k hm rightSpine rightSpine_le (fun x => sum_rightSpine x m)

end GW
