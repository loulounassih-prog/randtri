import GaoWormald.GenBin
import GaoWormald.GenFinal

/-!
# The law of the number of marked vertices, for a bounded target

`cntMark G t` is the number of vertices marked by `G` in the triangulation coded by `t`.
`masterGj`: an explicit bound on `|P_m(cntMark G = j) - binP (m + 2) (qG G K) j|`, by the steps of
`masterG`, with Bonferroni for exactly `j` events in Step C. `rareGj`: the limit, for `j ≤ J`.
-/

open Finset

namespace GW.Gen

/-! ## Counting the marked vertices -/

/-- The number of vertices marked by `G`. -/
def cntMark (G : ℕ × ℕ → Bool) (t : BT) : ℕ :=
  (if G (0, leftSpine t - 1) = true then 1 else 0) + (if G (rightSpine t - 1, 0) = true then 1 else 0) +
    ((range t.numNodes).filter fun p => G (rootPair (fringeAt t p)) = true).card

lemma cntMark_le (G : ℕ × ℕ → Bool) (t : BT) : cntMark G t ≤ t.numNodes + 2 := by
  unfold cntMark
  have := card_filter_le (range t.numNodes) (fun p => G (rootPair (fringeAt t p)) = true)
  rw [card_range] at this
  split_ifs <;> omega

lemma cntMark_eq_zero_iff (G : ℕ × ℕ → Bool) (t : BT) : cntMark G t = 0 ↔ NoMark G t := by
  unfold cntMark NoMark
  rw [Nat.add_eq_zero_iff, Nat.add_eq_zero_iff, card_eq_zero, filter_eq_empty_iff]
  simp only [mem_range, Bool.not_eq_true]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨?_, ?_, fun p hp => ?_⟩
    · by_contra h; simp [h] at h1
    · by_contra h; simp [h] at h2
    · have := h3 hp; simpa using this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨by simp [h1], by simp [h2]⟩, fun p hp => by have := @h3 p hp; simp [this]⟩

/-- The probabilities of the values of a bounded count add up to `1`. -/
lemma sum_Pr_eq (m n : ℕ) (f : BT → ℕ) (hf : ∀ t ∈ trees m, f t ≤ n) :
    ∑ j ∈ range (n + 1), Pr m (fun t => f t = j) = 1 := by
  unfold Pr
  rw [← sum_div]
  have h := card_eq_sum_card_fiberwise (f := f) (s := trees m) (t := range (n + 1))
    (fun t ht => mem_range.2 (Nat.lt_succ_of_le (hf t ht)))
  have h' : ((trees m).card : ℝ) = ∑ j ∈ range (n + 1), (((trees m).filter fun t => f t = j).card : ℝ) := by
    exact_mod_cast h
  rw [← h', card_trees]
  exact div_self (catalan_pos_real m).ne'

lemma Pr_eq_sub_le (m j : ℕ) (f g : BT → ℕ) :
    |Pr m (fun t => f t = j) - Pr m (fun t => g t = j)| ≤ Pr m (fun t => f t ≠ g t) := by
  have h1 := Pr_le_add m (fun t => f t = j) (fun t => g t = j)
  have h2 := Pr_le_add m (fun t => g t = j) (fun t => f t = j)
  have h3 : Pr m (fun t => f t = j ∧ ¬ g t = j) ≤ Pr m (fun t => f t ≠ g t) :=
    Pr_mono m fun t _ h => by omega
  have h4 : Pr m (fun t => g t = j ∧ ¬ f t = j) ≤ Pr m (fun t => f t ≠ g t) :=
    Pr_mono m fun t _ h => by omega
  rw [abs_le]; constructor <;> linarith

/-! ## Step A: all marked vertices are local, inside, and not at the ends -/

/-- The local marked vertices of `I`. -/
def XE (S : Finset BT) (I : Finset ℕ) (t : BT) : ℕ := (I.filter fun p => Ev S p t).card

/-- The isolated local marked vertices of `I`. -/
def XE' (S : Finset BT) (L : ℕ) (I : Finset ℕ) (t : BT) : ℕ := (I.filter fun p => Ev' S L I p t).card

/-- The error of Step A. -/
noncomputable def errA (m k L : ℕ) : ℝ :=
  2 * Sk k + 2 * L * Mk k +
    (6 * (m + 1) * (Ck k * (4 / Real.sqrt (3 * (L - 1 : ℕ) + 1))) + 32 * Ck k * Real.sqrt (m + 1))

lemma stepAj (m k K L : ℕ) (G : ℕ × ℕ → Bool) (hG : Bounded G k K) (hk : 1 ≤ k) (hL : 1 ≤ L)
    (hm : 1 ≤ m) :
    Pr m (fun t => cntMark G t ≠ XE (PkG G L) (Ipos m L) t) ≤ errA m k L := by
  have hcov : ∀ t ∈ trees m, cntMark G t ≠ XE (PkG G L) (Ipos m L) t →
      ((k + 1 ≤ leftSpine t ∨ k + 1 ≤ rightSpine t) ∨
        (∃ p ∈ range m \ Ipos m L, mk k (fringeAt t p))) ∨
        ∃ p ∈ range m, mk k (fringeAt t p) ∧ L < (fringeAt t p).numNodes := by
    intro t ht hne
    have htm := mem_trees.1 ht
    by_cases hl : G (0, leftSpine t - 1) = true
    · have := hG _ _ hl
      left; left; left; omega
    by_cases hr : G (rightSpine t - 1, 0) = true
    · have := hG _ _ hr
      left; left; right; omega
    by_cases hex : ∃ p < m, G (rootPair (fringeAt t p)) = true ∧
        ¬ (p ∈ Ipos m L ∧ Ev (PkG G L) p t)
    · obtain ⟨p, hpm, hp, hnot⟩ := hex
      have hmk : mk k (fringeAt t p) := mkG_mk hG hp
      by_cases hpI : p ∈ Ipos m L
      · right
        refine ⟨p, mem_range.2 hpm, hmk, ?_⟩
        by_contra hloc
        exact hnot ⟨hpI, mem_treesE.2 ⟨not_lt.1 hloc, hp⟩⟩
      · left; right; exact ⟨p, mem_sdiff.2 ⟨mem_range.2 hpm, hpI⟩, hmk⟩
    · exfalso
      apply hne
      push_neg at hex
      unfold cntMark XE
      rw [if_neg hl, if_neg hr, zero_add, zero_add, htm]
      congr 1
      ext p
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨hpm, hp⟩
        exact hex p hpm hp
      · rintro ⟨hpI, hev⟩
        refine ⟨by have := mem_Ipos.1 hpI; omega, ?_⟩
        have hmk := (mem_treesE.1 hev).2
        exact hmk
  have hA3 : Pr m (fun t => ∃ p ∈ range m \ Ipos m L, mk k (fringeAt t p)) ≤ 2 * L * Mk k := by
    refine (Pr_exists_le m _ _).trans ?_
    calc ∑ p ∈ range m \ Ipos m L, Pr m (fun t => mk k (fringeAt t p))
        ≤ ∑ _p ∈ range m \ Ipos m L, Mk k := sum_le_sum fun p _ => prob_mk_le m p k hk
      _ = (range m \ Ipos m L).card * Mk k := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 * L * Mk k := by
          refine mul_le_mul_of_nonneg_right ?_ (Mk_nonneg k)
          exact_mod_cast card_range_sdiff_Ipos m L
  have hA4 : Pr m (fun t => ∃ p ∈ range m, mk k (fringeAt t p) ∧ L < (fringeAt t p).numNodes) ≤
      6 * (m + 1) * (Ck k * (4 / Real.sqrt (3 * (L - 1 : ℕ) + 1))) +
        32 * Ck k * Real.sqrt (m + 1) :=
    (Pr_exists_le m _ _).trans (expect_nonlocal_le m k L hk hL)
  have hA1 : Pr m (fun t => k + 1 ≤ leftSpine t) ≤ Sk k := prob_leftSpine_le m k hm
  have hA2 : Pr m (fun t => k + 1 ≤ rightSpine t) ≤ Sk k := prob_rightSpine_le m k hm
  unfold errA
  calc _ ≤ _ := Pr_mono m hcov
    _ ≤ _ := Pr_or_le m _ _
    _ ≤ _ := add_le_add (Pr_or_le m _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add (Pr_or_le m _ _) le_rfl) le_rfl
    _ ≤ Sk k + Sk k + 2 * L * Mk k + (6 * (m + 1) * (Ck k * (4 / Real.sqrt (3 * (L - 1 : ℕ) + 1))) +
        32 * Ck k * Real.sqrt (m + 1)) := add_le_add (add_le_add (add_le_add hA1 hA2) hA3) hA4
    _ = _ := by ring

/-! ## Step B: the local marked vertices are isolated -/

lemma stepBj (m L : ℕ) (S : Finset BT) (hS : Shape L S) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ a b, a ≠ b → ∑ θ ∈ DP S a b, wt θ ≤ B) (hm : 2 * L ≤ m) :
    Pr m (fun t => XE S (Ipos m L) t ≠ XE' S L (Ipos m L) t) ≤
      (Ipos m L).card * (4 * L) * (Rat m (2 * L) * (qS S ^ 2 + 2 * B)) := by
  set I := Ipos m L
  have hpair : ∀ p ∈ I, ∀ b ∈ close I L p,
      Pr m (fun t => Ev S p t ∧ Ev S b t) ≤ Rat m (2 * L) * (qS S ^ 2 + 2 * B) := by
    intro p hp b hb
    simp only [close, mem_filter] at hb
    have := prob_pair_le m L S hS ∅ p b (Ne.symm hb.2.1) (by simp [Sep]) (by simp) (by simp)
      (by
        intro q hq
        simp only [insert_empty_eq, mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact mem_Ipos.1 hp
        · exact mem_Ipos.1 hb.1) (by simpa using hm) B hB
    rw [card_empty, pow_zero, mul_one, zero_add] at this
    calc Pr m (fun t => Ev S p t ∧ Ev S b t)
        ≤ Pr m (fun t => (∀ p' ∈ (∅ : Finset ℕ), Ev S p' t) ∧ Ev S p t ∧ Ev S b t) :=
          Pr_mono m fun t _ h => ⟨by simp, h⟩
      _ ≤ _ := this
  have hcov : ∀ t ∈ trees m, XE S I t ≠ XE' S L I t →
      ∃ p ∈ I, ∃ b ∈ close I L p, Ev S p t ∧ Ev S b t := by
    intro t _ hne
    by_contra hc
    simp only [not_exists, not_and] at hc
    apply hne
    unfold XE XE'
    congr 1
    ext p
    simp only [mem_filter]
    constructor
    · rintro ⟨hp, hev⟩
      exact ⟨hp, hev, fun b hb hevb => hc p hp b hb hev hevb⟩
    · rintro ⟨hp, hev, _⟩
      exact ⟨hp, hev⟩
  refine (Pr_mono m hcov).trans ((Pr_exists_le m _ _).trans ?_)
  calc ∑ p ∈ I, Pr m (fun t => ∃ b ∈ close I L p, Ev S p t ∧ Ev S b t)
      ≤ ∑ p ∈ I, ∑ b ∈ close I L p, Pr m (fun t => Ev S p t ∧ Ev S b t) :=
        sum_le_sum fun p _ => Pr_exists_le m _ _
    _ ≤ ∑ p ∈ I, ∑ _b ∈ close I L p, Rat m (2 * L) * (qS S ^ 2 + 2 * B) :=
        sum_le_sum fun p hp => sum_le_sum fun b hb => hpair p hp b hb
    _ ≤ ∑ _p ∈ I, (4 * L : ℝ) * (Rat m (2 * L) * (qS S ^ 2 + 2 * B)) := by
        refine sum_le_sum fun p _ => ?_
        rw [sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by linarith [one_le_Rat m (2 * L)])
          (by have := hB0; positivity))
        exact_mod_cast card_close_le I L p
    _ = I.card * (4 * L) * (Rat m (2 * L) * (qS S ^ 2 + 2 * B)) := by
        rw [sum_const, nsmul_eq_mul]; ring

/-! ## Step C: exactly `j` isolated vertices -/

/-- The error on one binomial moment (`abs_Sr_sub_le`). -/
noncomputable def ESr (m : ℕ) (S : Finset BT) (B : ℝ) (L R : ℕ) : ℝ :=
  max 1 ((Ipos m L).card * qS S) ^ (2 * R + 1) *
    ((Rat m ((2 * R + 3) * L) - 1) + 4 * L * qS S +
      (2 * R + 1) * (4 * L) * Rat m ((2 * R + 3) * L) * (Ipos m L).card * (qS S ^ 2 + 2 * B))

lemma ESr_nonneg (m : ℕ) (S : Finset BT) (B : ℝ) (hB0 : 0 ≤ B) (L R : ℕ) : 0 ≤ ESr m S B L R := by
  unfold ESr
  have := one_le_Rat m ((2 * R + 3) * L)
  have hx := qS_nonneg S
  have : (0 : ℝ) ≤ 4 * L * qS S := by positivity
  have : (0 : ℝ) ≤ (2 * R + 1) * (4 * L) * Rat m ((2 * R + 3) * L) * (Ipos m L).card *
      (qS S ^ 2 + 2 * B) := by positivity
  have : (0 : ℝ) ≤ max 1 (((Ipos m L).card : ℝ) * qS S) ^ (2 * R + 1) := by positivity
  have : (0 : ℝ) ≤ (Rat m ((2 * R + 3) * L) - 1) + 4 * L * qS S +
      (2 * R + 1) * (4 * L) * Rat m ((2 * R + 3) * L) * (Ipos m L).card * (qS S ^ 2 + 2 * B) := by
    linarith
  positivity

lemma errC_eq (m : ℕ) (S : Finset BT) (B : ℝ) (L R : ℕ) :
    errC m S B L R = (2 * R + 2) * ESr m S B L R +
      (((Ipos m L).card * qS S) ^ (2 * R + 1) / (2 * R + 1).factorial +
        ((Ipos m L).card * qS S) ^ (2 * R + 2) / (2 * R + 2).factorial) := by
  unfold errC ESr; ring

/-- The binomial tails of Step C. -/
noncomputable def tailF (x : ℝ) (R : ℕ) : ℝ :=
  x ^ (2 * R + 1) / (2 * R + 1).factorial + x ^ (2 * R + 2) / (2 * R + 2).factorial

lemma tailF_nonneg {x : ℝ} (hx : 0 ≤ x) (R : ℕ) : 0 ≤ tailF x R := by unfold tailF; positivity

lemma tailF_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (R : ℕ) : tailF x R ≤ tailF y R := by
  unfold tailF
  have h1 := pow_le_pow_left₀ hx hxy (2 * R + 1)
  have h2 := pow_le_pow_left₀ hx hxy (2 * R + 2)
  have := div_le_div_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (2 * R + 1).factorial)
  have := div_le_div_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) (2 * R + 2).factorial)
  linarith

theorem stepCj (m L : ℕ) (S : Finset BT) (hS : Shape L S) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ a b, a ≠ b → ∑ θ ∈ DP S a b, wt θ ≤ B) (hq1 : qS S ≤ 1) (R R0 j : ℕ)
    (hj : j + 2 * R0 + 1 ≤ 2 * R + 1) (hm : (2 * R + 3) * L ≤ m) :
    |Pr m (fun t => XE' S L (Ipos m L) t = j) - binP (Ipos m L).card (qS S) j| ≤
      (2 * R + 2) * 2 ^ (2 * R + 1) * ESr m S B L R +
        (((Ipos m L).card : ℝ) * qS S) ^ j * tailF ((Ipos m L).card * qS S) R0 := by
  set I := Ipos m L
  set N := I.card
  set x := qS S
  set P := Pr m (fun t => XE' S L I t = j)
  set E := ESr m S B L R
  have hx0 : 0 ≤ x := qS_nonneg S
  have hx1 : x ≤ 1 := hq1
  have hc := catalan_pos_real m
  have hE0 : 0 ≤ E := ESr_nonneg m S B hB0 L R
  -- Bonferroni, in probabilities
  have hbon : ∀ K, 0 ≤ (-1 : ℝ) ^ K * (∑ s ∈ range (K + 1), (-1 : ℝ) ^ s * ((j + s).choose j : ℝ) *
      Sr m S L (j + s) - P) := by
    intro K
    have h := bonferroni_eq (trees m) I (fun p t => Ev' S L I p t) j K
    have e : (-1 : ℝ) ^ K * (∑ s ∈ range (K + 1), (-1 : ℝ) ^ s * ((j + s).choose j : ℝ) *
        Sr m S L (j + s) - P) =
        (-1 : ℝ) ^ K * (∑ s ∈ range (K + 1), (-1 : ℝ) ^ s * ((j + s).choose j : ℝ) *
          ∑ J ∈ I.powersetCard (j + s), (((trees m).filter fun t => ∀ p ∈ J, Ev' S L I p t).card : ℝ) -
          (((trees m).filter fun t => (I.filter fun p => Ev' S L I p t).card = j).card : ℝ)) /
          catalan m := by
      simp only [Sr, Pr, P, I, XE']
      rw [mul_div_assoc, sub_div, sum_div]
      congr 2
      refine sum_congr rfl fun s _ => ?_
      rw [mul_div_assoc, sum_div]
    rw [e]
    exact div_nonneg h hc.le
  -- the moments against the binomial ones
  have hD : ∀ K ≤ 2 * R0 + 1, |∑ s ∈ range (K + 1), (-1 : ℝ) ^ s * ((j + s).choose j : ℝ) *
      Sr m S L (j + s) - Tj x N j K| ≤ (2 * R + 2) * 2 ^ (2 * R + 1) * E := by
    intro K hK
    have e : ∑ s ∈ range (K + 1), (-1 : ℝ) ^ s * ((j + s).choose j : ℝ) * Sr m S L (j + s) -
        Tj x N j K = ∑ s ∈ range (K + 1), (-1 : ℝ) ^ s * ((j + s).choose j : ℝ) *
          (Sr m S L (j + s) - (N.choose (j + s) : ℝ) * x ^ (j + s)) := by
      rw [Tj, ← sum_sub_distrib]
      exact sum_congr rfl fun s _ => by ring
    rw [e]
    calc |∑ s ∈ range (K + 1), (-1 : ℝ) ^ s * ((j + s).choose j : ℝ) *
          (Sr m S L (j + s) - (N.choose (j + s) : ℝ) * x ^ (j + s))|
        ≤ ∑ s ∈ range (K + 1), |(-1 : ℝ) ^ s * ((j + s).choose j : ℝ) *
          (Sr m S L (j + s) - (N.choose (j + s) : ℝ) * x ^ (j + s))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s ∈ range (K + 1), 2 ^ (2 * R + 1) * E := by
          refine sum_le_sum fun s hs => ?_
          rw [mem_range] at hs
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (Nat.cast_nonneg _)]
          have h1 : ((j + s).choose j : ℝ) ≤ 2 ^ (2 * R + 1) := by
            have := Nat.choose_le_two_pow (j + s) j
            have h' : 2 ^ (j + s) ≤ 2 ^ (2 * R + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            exact_mod_cast this.trans h'
          exact mul_le_mul h1 (abs_Sr_sub_le m L S hS B hB0 hB R (j + s) (by omega) hm)
            (abs_nonneg _) (by positivity)
      _ = (K + 1) * (2 ^ (2 * R + 1) * E) := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ (2 * R + 2) * (2 ^ (2 * R + 1) * E) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : (K : ℝ) ≤ 2 * R0 + 1 := by exact_mod_cast hK
          have : (2 * R0 + 1 : ℝ) ≤ 2 * R + 1 := by
            have : 2 * R0 + 1 ≤ 2 * R + 1 := by omega
            exact_mod_cast this
          linarith
      _ = _ := by ring
  -- the binomial tails
  have hNx : 0 ≤ (N : ℝ) * x := by positivity
  have htail : ∀ K, |binP N x j - Tj x N j K| ≤
      ((N : ℝ) * x) ^ j * (((N : ℝ) * x) ^ (K + 1) / (K + 1).factorial) :=
    fun K => abs_binP_sub_Tj hx0 hx1 N j K
  -- the two sides
  have hup := hbon (2 * R0)
  rw [pow_mul, neg_one_sq, one_pow, one_mul] at hup
  have hlo := hbon (2 * R0 + 1)
  rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul] at hlo
  have hD1 := abs_le.1 (hD (2 * R0) (by omega))
  have hD2 := abs_le.1 (hD (2 * R0 + 1) le_rfl)
  have ht1 := abs_le.1 (htail (2 * R0))
  have ht2 := abs_le.1 (htail (2 * R0 + 1))
  have hT : ((N : ℝ) * x) ^ j * tailF ((N : ℝ) * x) R0 =
      ((N : ℝ) * x) ^ j * (((N : ℝ) * x) ^ (2 * R0 + 1) / (2 * R0 + 1).factorial) +
        ((N : ℝ) * x) ^ j * (((N : ℝ) * x) ^ (2 * R0 + 1 + 1) / (2 * R0 + 1 + 1).factorial) := by
    unfold tailF; ring
  have hT1 : 0 ≤ ((N : ℝ) * x) ^ j * (((N : ℝ) * x) ^ (2 * R0 + 1) / (2 * R0 + 1).factorial) := by
    positivity
  have hT2 : 0 ≤ ((N : ℝ) * x) ^ j * (((N : ℝ) * x) ^ (2 * R0 + 1 + 1) / (2 * R0 + 1 + 1).factorial) := by
    positivity
  rw [hT, abs_le]
  constructor <;> linarith

/-! ## The master inequality for exactly `j` marked vertices -/

/-- The error of the master inequality for exactly `j` marked vertices. -/
noncomputable def errGj (m k K L R T R0 j : ℕ) (G : ℕ × ℕ → Bool) : ℝ :=
  errA m k L +
    (Ipos m L).card * (4 * L) * (Rat m (2 * L) * (qS (PkG G L) ^ 2 + 2 * Bk k)) +
    ((2 * R + 2) * 2 ^ (2 * R + 1) * ESr m (PkG G L) (Bk k) L R +
      (((Ipos m L).card : ℝ) * qS (PkG G L)) ^ j * tailF ((Ipos m L).card * qS (PkG G L)) R0) +
    2 * max 1 (((m : ℝ) + 2) * qG G K) ^ j *
      ((Ipos m L).card * (qG G K * (K / Real.sqrt (3 * T + 1))) + (2 * L + 2) * qG G K)

/-- **The master inequality** for exactly `j` vertices marked by a target bounded by
`k ≤ x + y ≤ K`. -/
theorem masterGj (m k K L R T R0 j : ℕ) (G : ℕ × ℕ → Bool) (hG : Bounded G k K) (hk : 1 ≤ k)
    (hL : 1 ≤ L) (hm1 : 1 ≤ m) (hmR : (2 * R + 3) * L ≤ m) (hKT : (K + 1) * (T + 1) ≤ L)
    (hj : j + 2 * R0 + 1 ≤ 2 * R + 1) :
    |Pr m (fun t => cntMark G t = j) - binP (m + 2) (qG G K) j| ≤ errGj m k K L R T R0 j G := by
  have h2L : 2 * L ≤ m := le_trans (Nat.mul_le_mul_right _ (by omega)) hmR
  set S := PkG G L with hSdef
  have hS := shape_PkG hG hk L
  have hB0 := Bk_nonneg k
  have hB : ∀ a b, a ≠ b → ∑ θ ∈ DP S a b, wt θ ≤ Bk k := fun a b hab =>
    sum_DPG_le hG hk L a b hab
  have hy0 := qG_nonneg G K
  have hy1 := qG_le_one hG
  have hxy : qS S ≤ qG G K := qS_PkG_le hG hk L
  have hx0 : 0 ≤ qS S := qS_nonneg S
  have hxlow := qS_PkG_ge hG hk L T hKT
  have hA := stepAj m k K L G hG hk hL hm1
  have hBs := stepBj m L S hS (Bk k) hB0 hB h2L
  have hC := stepCj m L S hS (Bk k) hB0 hB (hxy.trans hy1) R R0 j hj hmR
  set I := Ipos m L
  set N := I.card
  set x := qS S
  set y := qG G K
  have hNval : N = m - 2 * L := card_Ipos m L h2L
  have hNm : N + (2 * L + 2) = m + 2 := by omega
  set A := max 1 (((m : ℝ) + 2) * y)
  have hA1 : 1 ≤ A ^ j := one_le_max_pow _ j
  have hE1 : |binP N x j - binP N y j| ≤ 2 * A ^ j * (N * (y * (K / Real.sqrt (3 * T + 1)))) := by
    refine (abs_binP_sub_binP_x hx0 hxy hy1 N j).trans ?_
    have h1 : max 1 ((N : ℝ) * y) ^ j ≤ A ^ j := by
      refine pow_le_pow_left₀ (by positivity) (max_le_max le_rfl ?_) j
      refine mul_le_mul_of_nonneg_right ?_ hy0
      have : (N : ℝ) ≤ m + 2 := by
        have : N ≤ m + 2 := by omega
        exact_mod_cast this
      exact this
    have h2 : (N : ℝ) * (y - x) ≤ N * (y * (K / Real.sqrt (3 * T + 1))) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      nlinarith
    have h3 : 0 ≤ (N : ℝ) * (y - x) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have := mul_le_mul h1 h2 h3 (by positivity)
    linarith
  have hE2 : |binP N y j - binP (m + 2) y j| ≤ 2 * A ^ j * ((2 * L + 2) * y) := by
    have h := abs_binP_sub_binP_n hy0 hy1 N (2 * L + 2) j
    rw [hNm] at h
    push_cast at h
    exact h
  have hAj := Pr_eq_sub_le m j (cntMark G) (XE S I)
  have hBj := Pr_eq_sub_le m j (XE S I) (XE' S L I)
  unfold errGj
  calc |Pr m (fun t => cntMark G t = j) - binP (m + 2) y j|
      ≤ |Pr m (fun t => cntMark G t = j) - Pr m (fun t => XE S I t = j)| +
        |Pr m (fun t => XE S I t = j) - Pr m (fun t => XE' S L I t = j)| +
        |Pr m (fun t => XE' S L I t = j) - binP N x j| +
        (|binP N x j - binP N y j| + |binP N y j - binP (m + 2) y j|) := by
        have := abs_sub_le (Pr m (fun t => cntMark G t = j)) (Pr m (fun t => XE S I t = j))
          (binP (m + 2) y j)
        have := abs_sub_le (Pr m (fun t => XE S I t = j)) (Pr m (fun t => XE' S L I t = j))
          (binP (m + 2) y j)
        have := abs_sub_le (Pr m (fun t => XE' S L I t = j)) (binP N x j) (binP (m + 2) y j)
        have := abs_sub_le (binP N x j) (binP N y j) (binP (m + 2) y j)
        linarith
    _ ≤ errA m k L + (N * (4 * L) * (Rat m (2 * L) * (x ^ 2 + 2 * Bk k))) +
        ((2 * R + 2) * 2 ^ (2 * R + 1) * ESr m S (Bk k) L R + ((N : ℝ) * x) ^ j * tailF (N * x) R0) +
        (2 * A ^ j * (N * (y * (K / Real.sqrt (3 * T + 1)))) + 2 * A ^ j * ((2 * L + 2) * y)) :=
        add_le_add (add_le_add (add_le_add (hAj.trans hA) (hBj.trans hBs)) hC) (add_le_add hE1 hE2)
    _ = _ := by ring

/-! ## The error, compared with that of `masterG` -/

lemma errA_nonneg (m k L : ℕ) : 0 ≤ errA m k L := by
  unfold errA
  have := Sk_nonneg k; have := Mk_nonneg k; have := Ck_nonneg k
  positivity

lemma errGj_le (m k K L R T R0 j : ℕ) (G : ℕ × ℕ → Bool) (hG : Bounded G k K) :
    errGj m k K L R T R0 j G ≤
      (1 + 2 ^ (2 * R + 1) + 2 * max 1 (((m : ℝ) + 2) * qG G K) ^ j) * errG m k K L R T G +
        (((Ipos m L).card : ℝ) * qS (PkG G L)) ^ j * tailF ((Ipos m L).card * qS (PkG G L)) R0 := by
  have hB0 := Bk_nonneg k
  have hy0 := qG_nonneg G K
  have hx0 := qS_nonneg (PkG G L)
  set N := (Ipos m L).card
  set x := qS (PkG G L)
  set y := qG G K
  set c := max 1 (((m : ℝ) + 2) * y) ^ j
  have hc1 : 1 ≤ c := one_le_max_pow _ j
  set gA := errA m k L
  set gB := (N : ℝ) * (4 * L) * (Rat m (2 * L) * (x ^ 2 + 2 * Bk k))
  set gE := (N : ℝ) * (y * (K / Real.sqrt (3 * T + 1))) + (2 * L + 2) * y
  set e := ESr m (PkG G L) (Bk k) L R
  set tR := ((N : ℝ) * x) ^ (2 * R + 1) / (2 * R + 1).factorial +
    ((N : ℝ) * x) ^ (2 * R + 2) / (2 * R + 2).factorial
  have hgA : 0 ≤ gA := errA_nonneg m k L
  have hgB : 0 ≤ gB := by
    have := one_le_Rat m (2 * L)
    positivity
  have hgE : 0 ≤ gE := by positivity
  have he : 0 ≤ e := ESr_nonneg m (PkG G L) (Bk k) hB0 L R
  have htR : 0 ≤ tR := by positivity
  have hG' : errG m k K L R T G = gA + gB + ((2 * R + 2) * e + tR) + gE := by
    unfold errG
    rw [errC_eq]
    simp only [gA, gB, gE, e, tR, errA]
    ring
  have hGj : errGj m k K L R T R0 j G = gA + gB + ((2 * R + 2) * 2 ^ (2 * R + 1) * e +
      ((N : ℝ) * x) ^ j * tailF (N * x) R0) + 2 * c * gE := by
    unfold errGj
    simp only [gA, gB, gE, e, c]
    ring
  rw [hGj, hG']
  have h2R : (1 : ℝ) ≤ 2 ^ (2 * R + 1) := one_le_pow₀ (by norm_num)
  have hRe : 0 ≤ (2 * R + 2 : ℝ) * e := by positivity
  nlinarith

lemma errG_nonneg (m k K L R T : ℕ) (G : ℕ × ℕ → Bool) : 0 ≤ errG m k K L R T G := by
  have hB0 := Bk_nonneg k
  have hy0 := qG_nonneg G K
  have hx0 := qS_nonneg (PkG G L)
  have hgA := errA_nonneg m k L
  have he := ESr_nonneg m (PkG G L) (Bk k) hB0 L R
  have := one_le_Rat m (2 * L)
  have hgB : (0 : ℝ) ≤ (Ipos m L).card * (4 * L) * (Rat m (2 * L) * (qS (PkG G L) ^ 2 + 2 * Bk k)) := by
    positivity
  have hgC : 0 ≤ errC m (PkG G L) (Bk k) L R := by
    rw [errC_eq]; positivity
  have hgE : (0 : ℝ) ≤ (Ipos m L).card * (qG G K * (K / Real.sqrt (3 * T + 1))) + (2 * L + 2) * qG G K := by
    positivity
  have e : errG m k K L R T G = errA m k L +
      (Ipos m L).card * (4 * L) * (Rat m (2 * L) * (qS (PkG G L) ^ 2 + 2 * Bk k)) +
      errC m (PkG G L) (Bk k) L R +
      ((Ipos m L).card * (qG G K * (K / Real.sqrt (3 * T + 1))) + (2 * L + 2) * qG G K) := by
    unfold errG errA; ring
  rw [e]
  linarith

/-! ## When `m` is small -/

lemma add_le_one_of_sum {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (n : ℕ)
    (hs : ∑ j ∈ range (n + 1), a j = 1) (hzero : ∀ j, n < j → a j = 0) {j : ℕ} (hj : j ≠ 0) :
    a j + a 0 ≤ 1 := by
  rcases lt_or_ge n j with h | h
  · rw [hzero j h, zero_add, ← hs]
    exact single_le_sum (fun i _ => ha i) (mem_range.2 (by omega))
  · rw [← hs, ← sum_pair hj]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => ha i)
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp only [mem_range] <;> omega

lemma caseAj (m k K j : ℕ) (G : ℕ × ℕ → Bool) (hG : Bounded G k K) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    |Pr m (fun t => cntMark G t = j) - binP (m + 2) (qG G K) j| ≤
      2 * Sk k + ((m : ℝ) + 2) * (Mk k + q k) := by
  have hP0 : Pr m (fun t => cntMark G t = 0) = Pr m (NoMark G) := by
    unfold Pr; congr 3; ext t; simp only [mem_filter, cntMark_eq_zero_iff]
  have hb0 : binP (m + 2) (qG G K) 0 = (1 - qG G K) ^ (m + 2) := by simp [binP]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [hP0, hb0]; exact caseA m k K G hG hk hm
  have h1 := one_sub_Pr_NoMark_le m k K G hG hk hm
  have hy0 := qG_nonneg G K
  have hy1 := qG_le_one hG
  have hyq := qG_le_q hG
  have hQ := one_sub_pow_ge hy0 hy1 (m + 2)
  push_cast at hQ
  -- the two laws put little mass away from `0`
  have hPa : Pr m (fun t => cntMark G t = j) + Pr m (fun t => cntMark G t = 0) ≤ 1 :=
    add_le_one_of_sum (a := fun i => Pr m (fun t => cntMark G t = i)) (fun i => Pr_nonneg m _) (m + 2)
      (sum_Pr_eq m (m + 2) (cntMark G) fun t ht => by
        have := cntMark_le G t; rw [mem_trees.1 ht] at this; exact this)
      (fun i hi => by
        unfold Pr
        rw [div_eq_zero_iff]; left
        rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
        intro t ht h
        have := cntMark_le G t; rw [mem_trees.1 ht] at this; omega) (by omega)
  have hPb : binP (m + 2) (qG G K) j + binP (m + 2) (qG G K) 0 ≤ 1 :=
    add_le_one_of_sum (a := fun i => binP (m + 2) (qG G K) i) (fun i => binP_nonneg hy0 hy1 _ i)
      (m + 2) (sum_binP (m + 2) (qG G K))
      (fun i hi => by rw [binP, Nat.choose_eq_zero_of_lt hi]; simp) (by omega)
  rw [hP0] at hPa
  rw [hb0] at hPb
  have hPj := Pr_nonneg m (fun t => cntMark G t = j)
  have hbj := binP_nonneg hy0 hy1 (m + 2) j
  have hMk := Mk_nonneg k
  have : ((m : ℝ) + 2) * qG G K ≤ ((m : ℝ) + 2) * q k := mul_le_mul_of_nonneg_left hyq (by positivity)
  have : (m : ℝ) * Mk k ≤ ((m : ℝ) + 2) * Mk k := mul_le_mul_of_nonneg_right (by linarith) hMk
  rw [abs_le]; constructor <;> nlinarith

/-! ## The limit for a bounded target -/

lemma ev_factorial' (x ε : ℝ) (hε : 0 < ε) : ∃ R1 : ℕ, ∀ R ≥ R1, tailF x R ≤ ε := by
  have h := FloorSemiring.tendsto_pow_div_factorial_atTop x
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 h).2 (ε / 2) (by linarith))
  refine ⟨n, fun R hR => ?_⟩
  have h1 := hn (2 * R + 1) (by omega)
  have h2 := hn (2 * R + 2) (by omega)
  unfold tailF
  linarith

lemma tailF_two (Λ : ℝ) (hΛ : 0 ≤ Λ) (R : ℕ) :
    2 ^ (2 * R + 2) * tailF Λ R ≤ 2 * tailF (2 * Λ) R := by
  unfold tailF
  have e1 : (2 * Λ) ^ (2 * R + 1) = 2 ^ (2 * R + 1) * Λ ^ (2 * R + 1) := mul_pow 2 Λ _
  have e2 : (2 * Λ) ^ (2 * R + 2) = 2 ^ (2 * R + 2) * Λ ^ (2 * R + 2) := mul_pow 2 Λ _
  rw [e1, e2, pow_succ (2 : ℝ) (2 * R + 1)]
  have h1 : (0 : ℝ) ≤ 2 ^ (2 * R + 1) * Λ ^ (2 * R + 1) / (2 * R + 1).factorial := by positivity
  have h2 : (0 : ℝ) ≤ 2 ^ (2 * R + 1) * Λ ^ (2 * R + 2) / (2 * R + 2).factorial := by positivity
  have e3 : 2 ^ (2 * R + 1) * 2 * (Λ ^ (2 * R + 1) / ((2 * R + 1).factorial : ℝ) +
      Λ ^ (2 * R + 2) / (2 * R + 2).factorial) =
      2 * (2 ^ (2 * R + 1) * Λ ^ (2 * R + 1) / (2 * R + 1).factorial) +
        2 * (2 ^ (2 * R + 1) * Λ ^ (2 * R + 2) / (2 * R + 2).factorial) := by ring
  rw [e3]
  have e4 : 2 * (2 ^ (2 * R + 1) * Λ ^ (2 * R + 1) / ((2 * R + 1).factorial : ℝ) +
      2 ^ (2 * R + 1) * 2 * Λ ^ (2 * R + 2) / (2 * R + 2).factorial) =
      2 * (2 ^ (2 * R + 1) * Λ ^ (2 * R + 1) / (2 * R + 1).factorial) +
        2 * (2 * (2 ^ (2 * R + 1) * Λ ^ (2 * R + 2) / (2 * R + 2).factorial)) := by ring
  rw [e4]
  linarith

set_option maxHeartbeats 10000000 in
/-- **Rare vertices, for a bounded target: the law of the number of marked vertices.** -/
theorem rareGj (Λ : ℝ) (hΛ : 1 ≤ Λ) (ε : ℝ) (hε : 0 < ε) (J : ℕ) :
    ∃ k0 : ℕ, ∀ m k K : ℕ, ∀ G : ℕ × ℕ → Bool, 1 ≤ m → Bounded G k K → k0 ≤ k →
      (∃ x y, x + y = k ∧ G (x, y) = true) → ((K : ℝ) + 1) ^ 6 ≤ 2 ^ k →
      ((m : ℝ) + 2) * qG G K ≤ Λ → ∀ j ≤ J,
        |Pr m (fun t => cntMark G t = j) - binP (m + 2) (qG G K) j| ≤ ε := by
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  set cJ : ℝ := 1 + Λ ^ J with hcJ
  have hcJ1 : 1 ≤ cJ := by have : 0 ≤ Λ ^ J := by positivity
                           linarith
  obtain ⟨R1, hR1⟩ := ev_factorial' (2 * Λ) (ε / (16 * cJ)) (by positivity)
  obtain ⟨R2, hR2⟩ := ev_factorial' Λ (ε / (4 * cJ)) (by positivity)
  set R0 := max R1 R2 with hR0
  set R := R0 + J with hRdef
  -- the constant in front of `errG`
  set c : ℝ := 2 ^ (2 * R + 2) * cJ with hc
  have hc0 : 0 ≤ c := by positivity
  have htR : c * tailF Λ R ≤ ε / 8 := by
    have h1 := tailF_two Λ hΛ0 R
    have h2 := hR1 R (by omega)
    have h3 : 0 ≤ tailF Λ R := tailF_nonneg hΛ0 R
    calc c * tailF Λ R = cJ * (2 ^ (2 * R + 2) * tailF Λ R) := by rw [hc]; ring
      _ ≤ cJ * (2 * tailF (2 * Λ) R) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ cJ * (2 * (ε / (16 * cJ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith); linarith
      _ = ε / 8 := by field_simp; ring
  have htR0 : Λ ^ J * tailF Λ R0 ≤ ε / 4 := by
    have h2 := hR2 R0 (le_max_right _ _)
    have h3 : 0 ≤ tailF Λ R0 := tailF_nonneg hΛ0 R0
    calc Λ ^ J * tailF Λ R0 ≤ cJ * tailF Λ R0 := mul_le_mul_of_nonneg_right (by linarith) h3
      _ ≤ cJ * (ε / (4 * cJ)) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = ε / 4 := by field_simp
  set c6 : ℝ := c * ((2 * R + 2) * Λ ^ (2 * R + 1) * 6) with hc6
  have hc60 : 0 ≤ c6 := by positivity
  obtain ⟨M0, hM0⟩ := exists_nat_ge (8 * c6 / ε)
  set M := max 6 M0 with hMdef
  have hM6 : 6 ≤ M := le_max_left _ _
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hMc : c * ((2 * R + 2) * Λ ^ (2 * R + 1) * (6 / M)) ≤ ε / 8 := by
    have h1 : 8 * c6 / ε ≤ M := hM0.trans (by exact_mod_cast le_max_right 6 M0)
    rw [div_le_iff₀ hε] at h1
    have : c * ((2 * R + 2) * Λ ^ (2 * R + 1) * (6 / M)) = c6 / M := by rw [hc6]; ring
    rw [this, div_le_iff₀ hMpos]
    linarith
  obtain ⟨k1, hk1⟩ := Xk_small (c * cX Λ R) (ε / 8) (by linarith)
  obtain ⟨k2, hk2⟩ := Yk_small (c * (58369 * Λ)) (ε / 8) (by linarith)
  set CA : ℝ := 1800 + 2604 * ((M : ℝ) * (2 * R + 3) + 2) with hCA
  obtain ⟨k3, hk3⟩ := Xk_small CA ε hε
  refine ⟨max 1 (max k1 (max k2 k3)), fun m k K G hm hG hk0 hpair hKk hmq j hjJ => ?_⟩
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
    have hj : j + 2 * R0 + 1 ≤ 2 * R + 1 := by omega
    have h1 := masterGj m k K L R ((K + 1) ^ 2 * (k + 1) - 1) R0 j G hG hk hL1 hm hmR hKT hj
    have h2 := errG_le m k K R M Λ G hG hk hΛ hM6 hP hm4 hmq hbig
    have h3 := errGj_le m k K L R ((K + 1) ^ 2 * (k + 1) - 1) R0 j G hG
    have h4 := hk1 k hkk1
    have h5 := hk2 k hkk2
    -- the factors
    have hy0 := qG_nonneg G K
    have hNx : (((Ipos m L).card : ℝ) * qS (PkG G L)) ≤ Λ := by
      have hxy' := qS_PkG_le hG hk L
      have hN : ((Ipos m L).card : ℝ) ≤ (m : ℝ) + 2 := by
        have : (Ipos m L).card ≤ m + 2 := by
          rw [card_Ipos m L (le_trans (Nat.mul_le_mul_right _ (by omega)) hmR)]; omega
        exact_mod_cast this
      calc (((Ipos m L).card : ℝ) * qS (PkG G L)) ≤ ((m : ℝ) + 2) * qG G K :=
            mul_le_mul hN hxy' (qS_nonneg _) (by positivity)
        _ ≤ Λ := hmq
    have hNx0 : 0 ≤ (((Ipos m L).card : ℝ) * qS (PkG G L)) := by
      have := qS_nonneg (PkG G L); positivity
    have hpowj : (((Ipos m L).card : ℝ) * qS (PkG G L)) ^ j ≤ Λ ^ J := by
      calc (((Ipos m L).card : ℝ) * qS (PkG G L)) ^ j ≤ max 1 (((Ipos m L).card : ℝ) * qS (PkG G L)) ^ j :=
            le_max_pow hNx0 j
        _ ≤ max 1 (((Ipos m L).card : ℝ) * qS (PkG G L)) ^ J := max_pow_mono _ hjJ
        _ ≤ Λ ^ J := pow_le_pow_left₀ (by positivity) (max_le hΛ hNx) J
    have htail0 : (((Ipos m L).card : ℝ) * qS (PkG G L)) ^ j *
        tailF ((Ipos m L).card * qS (PkG G L)) R0 ≤ Λ ^ J * tailF Λ R0 :=
      mul_le_mul hpowj (tailF_mono hNx0 hNx R0) (tailF_nonneg hNx0 R0) (by positivity)
    have hcoef : 1 + 2 ^ (2 * R + 1) + 2 * max 1 (((m : ℝ) + 2) * qG G K) ^ j ≤ c := by
      have hA : max 1 (((m : ℝ) + 2) * qG G K) ^ j ≤ Λ ^ J :=
        (max_pow_mono _ hjJ).trans (pow_le_pow_left₀ (by positivity) (max_le hΛ hmq) J)
      have h2R : (1 : ℝ) ≤ 2 ^ (2 * R + 1) := one_le_pow₀ (by norm_num)
      have e : (2 : ℝ) ^ (2 * R + 2) = 2 * 2 ^ (2 * R + 1) := by rw [pow_succ]; ring
      have hΛJ : 0 ≤ Λ ^ J := by positivity
      have h3 : Λ ^ J ≤ 2 ^ (2 * R + 1) * Λ ^ J := le_mul_of_one_le_left hΛJ h2R
      rw [hc, hcJ, e]
      linarith
    have herrG0 := errG_nonneg m k K L R ((K + 1) ^ 2 * (k + 1) - 1) G
    have h6 : (1 + 2 ^ (2 * R + 1) + 2 * max 1 (((m : ℝ) + 2) * qG G K) ^ j) *
        errG m k K L R ((K + 1) ^ 2 * (k + 1) - 1) G ≤ c * errG m k K L R ((K + 1) ^ 2 * (k + 1) - 1) G :=
      mul_le_mul_of_nonneg_right hcoef herrG0
    have h7 : c * errG m k K L R ((K + 1) ^ 2 * (k + 1) - 1) G ≤
        c * ((Λ ^ (2 * R + 1) / (2 * R + 1).factorial + Λ ^ (2 * R + 2) / (2 * R + 2).factorial) +
          (2 * R + 2) * Λ ^ (2 * R + 1) * (6 / M) + cX Λ R * Xk k + 58369 * (Λ * Yk k)) :=
      mul_le_mul_of_nonneg_left h2 hc0
    have e : c * ((Λ ^ (2 * R + 1) / (2 * R + 1).factorial + Λ ^ (2 * R + 2) / (2 * R + 2).factorial) +
          (2 * R + 2) * Λ ^ (2 * R + 1) * (6 / M) + cX Λ R * Xk k + 58369 * (Λ * Yk k)) =
        c * tailF Λ R + c * ((2 * R + 2) * Λ ^ (2 * R + 1) * (6 / M)) + c * cX Λ R * Xk k +
          c * (58369 * Λ) * Yk k := by unfold tailF; ring
    linarith
  · -- `m` is small: both laws are close to the point mass at `0`
    have hA := caseAj m k K j G hG hk hm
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
