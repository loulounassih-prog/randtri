import GaoWormald.GenFinal

/-!
# Rare vertices for any common target (Theorem 3.1 of the paper, `P(X = 0)`, one target)

`pG G = ∑_{(x, y) ∈ G} 2^-(x+y+2)` is the probability that `(D⁻, D⁺) ∈ G` for independent geometric
laws of parameter `1/2`. We cut the target at `x + y ≤ K` with `2^K ≈ (m + 2)^2`, and apply
`rareG` to the cut target.
-/

open Finset Filter Topology

namespace GW.Gen

/-! ## The weight of a target -/

/-- `P(D⁻ = x, D⁺ = y) = 2^-(x+y+2)`. -/
noncomputable def wpair (z : ℕ × ℕ) : ℝ := (1 / 2 : ℝ) ^ (z.1 + z.2 + 2)

lemma wpair_nonneg (z : ℕ × ℕ) : 0 ≤ wpair z := by unfold wpair; positivity

lemma wpair_eq (z : ℕ × ℕ) : wpair z = 1 / 4 * ((1 / 2 : ℝ) ^ z.1 * (1 / 2 : ℝ) ^ z.2) := by
  unfold wpair; rw [pow_add, pow_add]; ring

lemma summable_wpair : Summable wpair := by
  have h := summable_geometric_two.mul_of_nonneg summable_geometric_two
    (fun _ => by positivity) (fun _ => by positivity)
  have := h.mul_left (1 / 4)
  exact this.congr fun z => (wpair_eq z).symm

lemma tsum_wpair : ∑' z, wpair z = 1 := by
  have hn : Summable fun n : ℕ => ‖(1 / 2 : ℝ) ^ n‖ := by
    simpa only [norm_pow, norm_div, norm_one, Real.norm_ofNat] using summable_geometric_two
  have h := tsum_mul_tsum_of_summable_norm hn hn
  rw [tsum_geometric_two] at h
  simp only [wpair_eq]
  rw [tsum_mul_left, ← h]
  norm_num

/-- The weight of the target `G`. -/
noncomputable def pG (G : ℕ × ℕ → Bool) : ℝ := ∑' z, if G z = true then wpair z else 0

lemma summable_ind (G : ℕ × ℕ → Bool) : Summable fun z => if G z = true then wpair z else 0 :=
  Summable.of_nonneg_of_le (fun z => by split_ifs <;> simp [wpair_nonneg])
    (fun z => by split_ifs <;> simp [wpair_nonneg]) summable_wpair

lemma pG_nonneg (G : ℕ × ℕ → Bool) : 0 ≤ pG G :=
  tsum_nonneg fun z => by split_ifs <;> simp [wpair_nonneg]

/-! ## Cutting a target -/

/-- The pairs of `G` with `x + y ≤ K`. -/
def trunc (G : ℕ × ℕ → Bool) (K : ℕ) : ℕ × ℕ → Bool := fun z => G z && decide (z.1 + z.2 ≤ K)

/-- The pairs with `x + y ≤ K`. -/
def box (K : ℕ) : Finset (ℕ × ℕ) := (range (K + 1)).biUnion fun d => antidiagonal d

lemma mem_box {K : ℕ} {z : ℕ × ℕ} : z ∈ box K ↔ z.1 + z.2 ≤ K := by
  simp only [box, mem_biUnion, mem_range, HasAntidiagonal.mem_antidiagonal]
  constructor
  · rintro ⟨d, hd, h⟩; omega
  · intro h; exact ⟨_, by omega, rfl⟩

lemma sum_box {M : Type*} [AddCommMonoid M] (K : ℕ) (f : ℕ × ℕ → M) :
    ∑ z ∈ box K, f z = ∑ d ∈ range (K + 1), ∑ p ∈ antidiagonal d, f p := by
  rw [box, sum_biUnion]
  intro d _ d' _ hdd'
  rw [Function.onFun, disjoint_left]
  intro p hp hp'
  rw [HasAntidiagonal.mem_antidiagonal] at hp hp'
  exact hdd' (hp.symm.trans hp')

lemma qG_trunc_eq (G : ℕ × ℕ → Bool) (K : ℕ) :
    qG (trunc G K) K = ∑ z ∈ box K, if G z = true then wpair z else 0 := by
  rw [sum_box, qG]
  refine sum_congr rfl fun d hd => ?_
  rw [mem_range] at hd
  have hw : ∀ p ∈ antidiagonal d, (if G p = true then wpair p else 0) =
      if trunc G K p = true then (1 / 2 : ℝ) ^ (d + 2) else 0 := by
    intro p hp
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    have : trunc G K p = G p := by simp [trunc, show p.1 + p.2 ≤ K by omega]
    rw [this, wpair, hp]
  rw [sum_congr rfl hw, ← sum_filter, sum_const, nsmul_eq_mul, cG]
  rw [one_div_pow, div_eq_mul_inv, one_div]

lemma sum_box_wpair (K : ℕ) : ∑ z ∈ box K, wpair z = 1 - q (K + 1) := by
  rw [sum_box]
  have h := sum_ind_eq_q 0 (K + 1) (by omega)
  have hq0 : q 0 = 1 := by unfold q; norm_num
  rw [hq0] at h
  rw [← h]
  refine sum_congr rfl fun d _ => ?_
  rw [if_pos (Nat.zero_le d)]
  have : ∀ p ∈ antidiagonal d, wpair p = 1 / 2 ^ (d + 2) := by
    intro p hp
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    rw [wpair, hp, one_div_pow]
  rw [sum_congr rfl this, sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
  push_cast; ring

lemma qG_trunc_le (G : ℕ × ℕ → Bool) (K : ℕ) : qG (trunc G K) K ≤ pG G := by
  rw [qG_trunc_eq]
  exact (summable_ind G).sum_le_tsum _ (fun z _ => by split_ifs <;> simp [wpair_nonneg])

lemma pG_sub_le (G : ℕ × ℕ → Bool) (K : ℕ) : pG G - qG (trunc G K) K ≤ q (K + 1) := by
  have h1 := (summable_ind G).sum_add_tsum_compl (s := box K)
  have h2 := summable_wpair.sum_add_tsum_compl (s := box K)
  rw [tsum_wpair, sum_box_wpair] at h2
  have h3 : ∑' z : ↑((box K : Set (ℕ × ℕ))ᶜ), (if G z = true then wpair z else 0) ≤
      ∑' z : ↑((box K : Set (ℕ × ℕ))ᶜ), wpair z := by
    refine Summable.tsum_le_tsum (fun z => ?_) ((summable_ind G).subtype _)
      (summable_wpair.subtype _)
    split_ifs <;> simp [wpair_nonneg]
  rw [qG_trunc_eq, pG, ← h1]
  linarith

lemma trunc_bounded_above (G : ℕ × ℕ → Bool) (K : ℕ) (x y : ℕ) (h : trunc G K (x, y) = true) :
    x + y ≤ K := by
  simp only [trunc, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

lemma trunc_le (G : ℕ × ℕ → Bool) (K : ℕ) (z : ℕ × ℕ) (h : trunc G K z = true) : G z = true := by
  simp only [trunc, Bool.and_eq_true] at h
  exact h.1

/-! ## Cutting the event -/

lemma NoMark_trunc (G : ℕ × ℕ → Bool) (K : ℕ) (t : BT) (h : NoMark G t) : NoMark (trunc G K) t := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun p hp => ?_⟩
  · simp [trunc, h1]
  · simp [trunc, h2]
  · simp [trunc, h3 p hp]

lemma Pr_trunc_le (m K : ℕ) (G : ℕ × ℕ → Bool) (hm : 1 ≤ m) :
    Pr m (NoMark (trunc G K)) ≤ Pr m (NoMark G) + (2 * Sk (K + 1) + m * Mk (K + 1)) := by
  refine (Pr_le_add m (NoMark (trunc G K)) (NoMark G)).trans (add_le_add le_rfl ?_)
  have hcov : ∀ t ∈ trees m, (NoMark (trunc G K) t ∧ ¬ NoMark G t) →
      (K + 1 + 1 ≤ leftSpine t ∨ K + 1 + 1 ≤ rightSpine t) ∨
        ∃ p ∈ range m, mk (K + 1) (fringeAt t p) := by
    intro t ht ⟨⟨h1, h2, h3⟩, hnm⟩
    have htm := mem_trees.1 ht
    by_cases hl : G (0, leftSpine t - 1) = true
    · have : ¬ (0 + (leftSpine t - 1) ≤ K) := by
        intro hK; simp [trunc, hl] at h1; omega
      left; left; omega
    by_cases hr : G (rightSpine t - 1, 0) = true
    · have : ¬ (rightSpine t - 1 + 0 ≤ K) := by
        intro hK; simp [trunc, hr] at h2; omega
      left; right; omega
    have : ∃ p < m, G (rootPair (fringeAt t p)) = true := by
      by_contra hc
      simp only [not_exists, not_and, Bool.not_eq_true] at hc hl hr
      exact hnm ⟨hl, hr, fun p hp => hc p (by omega)⟩
    obtain ⟨p, hpm, hp⟩ := this
    have hK : ¬ ((rootPair (fringeAt t p)).1 + (rootPair (fringeAt t p)).2 ≤ K) := by
      intro hK
      have := h3 p (by omega)
      simp [trunc, hp, hK] at this
    right; exact ⟨p, mem_range.2 hpm, by simp only [mk]; omega⟩
  calc _ ≤ _ := Pr_mono m hcov
    _ ≤ _ := Pr_or_le m _ _
    _ ≤ (Sk (K + 1) + Sk (K + 1)) + ∑ p ∈ range m, Pr m (fun t => mk (K + 1) (fringeAt t p)) :=
        add_le_add ((Pr_or_le m _ _).trans
          (add_le_add (prob_leftSpine_le m (K + 1) hm) (prob_rightSpine_le m (K + 1) hm)))
          (Pr_exists_le m _ _)
    _ ≤ (Sk (K + 1) + Sk (K + 1)) + ∑ _p ∈ range m, Mk (K + 1) :=
        add_le_add le_rfl (sum_le_sum fun p _ => prob_mk_le m p (K + 1) (by omega))
    _ = 2 * Sk (K + 1) + m * Mk (K + 1) := by rw [sum_const, card_range, nsmul_eq_mul]; ring

lemma Pr_trunc_ge (m K : ℕ) (G : ℕ × ℕ → Bool) : Pr m (NoMark G) ≤ Pr m (NoMark (trunc G K)) :=
  Pr_mono m fun t _ h => NoMark_trunc G K t h

/-! ## The theorem -/

/-- The cutting level `K = 2 log₂(m + 2) + 2`: `(m + 2)^2 ≤ 2^K`. -/
lemma cut_sq (m : ℕ) : ((m : ℝ) + 2) ^ 2 ≤ 2 ^ (2 * Nat.log 2 (m + 2) + 2) := by
  have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (m + 2)
  have h' : ((m + 2 : ℕ) : ℝ) ≤ 2 ^ (Nat.log 2 (m + 2) + 1) := by exact_mod_cast h.le
  push_cast at h'
  calc ((m : ℝ) + 2) ^ 2 ≤ (2 ^ (Nat.log 2 (m + 2) + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) h' 2
    _ = 2 ^ (2 * Nat.log 2 (m + 2) + 2) := by rw [← pow_mul]; ring_nf

/-- The cutting level is at most `4 log m`. -/
lemma cut_le_log (m : ℕ) (hm : 8 ≤ Real.log m) :
    ((2 * Nat.log 2 (m + 2) + 2 : ℕ) : ℝ) + 1 ≤ 4 * Real.log m := by
  set j := Nat.log 2 (m + 2)
  have hm0 : (0 : ℝ) < m := by
    by_contra h
    have : (m : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg m)
    rw [this, Real.log_zero] at hm
    linarith
  have hm1 : (1 : ℝ) ≤ m := by
    have : 0 < m := by exact_mod_cast hm0
    exact_mod_cast this
  have h2j : ((2 : ℝ) ^ j) ≤ (m : ℝ) + 2 := by
    have := Nat.pow_log_le_self 2 (show m + 2 ≠ 0 by omega)
    exact_mod_cast this
  have hlog : (j : ℝ) * Real.log 2 ≤ Real.log ((m : ℝ) + 2) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h2j
  have h3 : Real.log ((m : ℝ) + 2) ≤ Real.log m + 2 := by
    have : Real.log ((m : ℝ) + 2) ≤ Real.log (3 * m) := Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) hm0.ne'] at this
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have hl2 := Real.log_two_gt_d9
  have hj : (j : ℝ) * 0.69 ≤ Real.log m + 2 := by
    have : (j : ℝ) * 0.69 ≤ (j : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg j)
    linarith
  push_cast
  nlinarith

set_option maxHeartbeats 2000000 in
/-- **Theorem 3.1 of the paper, `P(X = 0)`, for a common target.** Let `G` be any set of pairs
`(x, y)`, and say that a vertex is marked when its numbers of diagonals towards smaller and larger
vertices form a pair of `G`. If `(log m)^9 pG ≤ 1` and `(m + 2) pG ≤ Λ`, then the probability that no
vertex of a uniform triangulation of the `(m + 2)`-gon is marked is `(1 - pG)^(m + 2) + o(1)`,
uniformly in `G`. -/
theorem rare_common (Λ : ℝ) (hΛ : 1 ≤ Λ) : ∀ ε > 0, ∃ M0 : ℕ, ∀ m ≥ M0, ∀ G : ℕ × ℕ → Bool,
    Real.log m ^ 9 * pG G ≤ 1 → ((m : ℝ) + 2) * pG G ≤ Λ →
      |Pr m (NoMark G) - (1 - pG G) ^ (m + 2)| ≤ ε := by
  intro ε hε
  obtain ⟨k0, hk0⟩ := rareG Λ hΛ (ε / 2) (by linarith)
  obtain ⟨K1, hK1⟩ := Xk_small 3101 (ε / 4) (by linarith)
  obtain ⟨M1, hM1⟩ := exists_nat_ge (Real.exp (max 26 (2 ^ (k0 + 2))))
  refine ⟨max (2 ^ K1) (max M1 1), fun m hm G hlog hmq => ?_⟩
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
  -- the error of the cut
  have hcut : 2 * Sk (K + 1) + m * Mk (K + 1) + ((m : ℝ) + 2) * q (K + 1) ≤ ε / 4 := by
    have hX := hK1 K hKK1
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
  -- comparing the powers
  have hpow : |(1 - qG Gc K) ^ (m + 2) - (1 - pG G) ^ (m + 2)| ≤ ((m : ℝ) + 2) * q (K + 1) := by
    have hp1 : pG G ≤ 1 := by
      have : (m : ℝ) + 2 ≥ 1 := by linarith
      by_contra h
      push_neg at h
      have : ((m : ℝ) + 2) * pG G > Λ := by
        have h3 : (Real.log m) ^ 9 ≥ 1 := one_le_pow₀ (by linarith)
        nlinarith
      linarith
    refine (abs_pow_sub_pow_le (by linarith) (by linarith) (by linarith) (by linarith) _).trans ?_
    push_cast
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_of_nonneg (by linarith)]
    linarith
  -- the cut event
  have hev : |Pr m (NoMark G) - Pr m (NoMark Gc)| ≤ 2 * Sk (K + 1) + m * Mk (K + 1) := by
    have h1 := Pr_trunc_le m K G hm1
    have h2 := Pr_trunc_ge m K G
    rw [abs_le]; constructor <;> linarith
  -- the main term
  have hmain : |Pr m (NoMark Gc) - (1 - qG Gc K) ^ (m + 2)| ≤ ε / 2 := by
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
      exact hk0 m k K Gc hm1 hbd hkk0 ⟨z.1, z.2, hz, hGz⟩ hK6 hmqc
    · simp only [not_exists, not_and] at hempty
      have hGc : ∀ z, Gc z = false := fun z => by
        by_contra h
        exact hempty _ z rfl (by simpa using h)
      have hP : Pr m (NoMark Gc) = 1 := by
        rw [← Pr_true m]
        refine le_antisymm (Pr_le_one m _ |>.trans (by rw [Pr_true])) ?_
        exact Pr_mono m fun t _ _ => ⟨hGc _, hGc _, fun p _ => hGc _⟩
      have hq0 : qG Gc K = 0 := by
        unfold qG
        refine sum_eq_zero fun d _ => ?_
        have : cG Gc d = 0 := by
          unfold cG
          rw [card_eq_zero, filter_eq_empty_iff]
          intro p _ h; rw [hGc p] at h; exact Bool.false_ne_true h
        rw [this]; simp
      rw [hP, hq0]
      simp; linarith
  -- all together
  calc |Pr m (NoMark G) - (1 - pG G) ^ (m + 2)|
      ≤ |Pr m (NoMark G) - Pr m (NoMark Gc)| + |Pr m (NoMark Gc) - (1 - qG Gc K) ^ (m + 2)| +
        |(1 - qG Gc K) ^ (m + 2) - (1 - pG G) ^ (m + 2)| := by
        have := abs_sub_le (Pr m (NoMark G)) (Pr m (NoMark Gc)) ((1 - pG G) ^ (m + 2))
        have := abs_sub_le (Pr m (NoMark Gc)) ((1 - qG Gc K) ^ (m + 2)) ((1 - pG G) ^ (m + 2))
        linarith
    _ ≤ (2 * Sk (K + 1) + m * Mk (K + 1)) + ε / 2 + ((m : ℝ) + 2) * q (K + 1) :=
        add_le_add (add_le_add hev hmain) hpow
    _ ≤ ε := by linarith

end GW.Gen
