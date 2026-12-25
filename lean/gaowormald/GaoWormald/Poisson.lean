import GaoWormald.Family
import GaoWormald.Bonf

/-!
# The Poisson part (Theorem 3.1 of the paper, for the targets `{x + y ≥ k}`)

Positions `I = [L, m - L)`. A vertex is counted when it is marked and local (`Ev`), and isolated
when moreover no other marked local vertex of `I` lies within `2 L` (`Ev'`).

* Step A: `P(maxDeg < k)` is close to `P(no Ev)`;
* Step B: `P(no Ev)` is close to `P(no Ev')`;
* Step C: `P(no Ev')` is close to `(1 - qL)^|I|`, by the Bonferroni inequalities on both sides.
-/

open Finset

namespace GW

/-! ## Probabilities -/

/-- The uniform probability on the trees with `m` nodes. -/
noncomputable def Pr (m : ℕ) (E : BT → Prop) [DecidablePred E] : ℝ :=
  (((trees m).filter E).card : ℝ) / catalan m

lemma catalan_pos_real (m : ℕ) : (0 : ℝ) < catalan m := by exact_mod_cast catalan_pos' m

lemma Pr_nonneg (m : ℕ) (E : BT → Prop) [DecidablePred E] : 0 ≤ Pr m E := by
  unfold Pr; have := catalan_pos_real m; positivity

lemma Pr_le_one (m : ℕ) (E : BT → Prop) [DecidablePred E] : Pr m E ≤ 1 := by
  unfold Pr
  rw [div_le_one (catalan_pos_real m), ← card_trees]
  exact_mod_cast card_filter_le _ _

lemma Pr_mono (m : ℕ) {E F : BT → Prop} [DecidablePred E] [DecidablePred F]
    (h : ∀ t ∈ trees m, E t → F t) : Pr m E ≤ Pr m F := by
  unfold Pr
  refine div_le_div_of_nonneg_right ?_ (catalan_pos_real m).le
  exact_mod_cast card_le_card fun t ht => by
    rw [mem_filter] at ht ⊢; exact ⟨ht.1, h t ht.1 ht.2⟩

lemma Pr_or_le (m : ℕ) (E F : BT → Prop) [DecidablePred E] [DecidablePred F] :
    Pr m (fun t => E t ∨ F t) ≤ Pr m E + Pr m F := by
  unfold Pr
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (catalan_pos_real m).le
  rw [filter_or]
  exact_mod_cast card_union_le _ _

lemma Pr_exists_le {ι : Type*} (m : ℕ) (s : Finset ι) (E : ι → BT → Prop)
    [∀ i, DecidablePred (E i)] :
    Pr m (fun t => ∃ i ∈ s, E i t) ≤ ∑ i ∈ s, Pr m (E i) := by
  classical
  unfold Pr
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ (catalan_pos_real m).le
  have : ((trees m).filter fun t => ∃ i ∈ s, E i t) = s.biUnion fun i => (trees m).filter (E i) := by
    ext t; simp only [mem_filter, mem_biUnion]; tauto
  rw [this]
  exact_mod_cast card_biUnion_le

lemma Pr_le_add (m : ℕ) (E F : BT → Prop) [DecidablePred E] [DecidablePred F] :
    Pr m E ≤ Pr m F + Pr m (fun t => E t ∧ ¬ F t) := by
  refine (Pr_mono m (F := fun t => F t ∨ (E t ∧ ¬ F t)) fun t _ h => ?_).trans (Pr_or_le m _ _)
  by_cases hF : F t
  · exact Or.inl hF
  · exact Or.inr ⟨h, hF⟩

lemma Pr_true (m : ℕ) : Pr m (fun _ => True) = 1 := by
  unfold Pr
  rw [filter_true_of_mem (fun _ _ => trivial), card_trees]
  exact div_self (catalan_pos_real m).ne'

/-! ## Positions -/

/-- The positions far from both ends. -/
def Ipos (m L : ℕ) : Finset ℕ := Ico L (m - L)

lemma mem_Ipos {m L p : ℕ} : p ∈ Ipos m L ↔ L ≤ p ∧ p + L < m := by
  simp only [Ipos, mem_Ico]; omega

lemma card_range_sdiff_Ipos (m L : ℕ) : (range m \ Ipos m L).card ≤ 2 * L := by
  have : range m \ Ipos m L ⊆ range L ∪ Ico (m - L) m := by
    intro p hp
    simp only [mem_sdiff, mem_range, Ipos, mem_Ico] at hp
    simp only [mem_union, mem_range, mem_Ico]
    omega
  refine (card_le_card this).trans ((card_union_le _ _).trans ?_)
  simp only [card_range, Nat.card_Ico]
  omega

/-- The positions close to `p`. -/
def close (I : Finset ℕ) (L p : ℕ) : Finset ℕ := I.filter fun b => b ≠ p ∧ ¬ far (2 * L) p b

lemma card_close_le (I : Finset ℕ) (L p : ℕ) : (close I L p).card ≤ 4 * L := by
  have : close I L p ⊆ (Icc (p - 2 * L) (p + 2 * L)).erase p := by
    intro b hb
    have hb' := (mem_filter.1 hb).2
    simp only [far, not_or, not_lt] at hb'
    simp only [mem_erase, mem_Icc]
    omega
  refine (card_le_card this).trans ?_
  rw [card_erase_of_mem (by simp only [mem_Icc]; omega), Nat.card_Icc]
  omega

/-- A marked local vertex with no other marked local vertex of `I` within `2 L`. -/
abbrev Ev' (k L : ℕ) (I : Finset ℕ) (p : ℕ) (t : BT) : Prop :=
  Ev k L p t ∧ ∀ b ∈ close I L p, ¬ Ev k L b t

/-! ## Step A: only local vertices of `I` matter -/

lemma stepA (m k L : ℕ) (hk : 1 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m) :
    |Pr m (fun t => maxDeg t < k) - Pr m (fun t => ∀ p ∈ Ipos m L, ¬ Ev k L p t)| ≤
      2 * Sk k + 2 * L * Mk k +
        (6 * (m + 1) * (Ck k * (4 / Real.sqrt (3 * (L - 1 : ℕ) + 1))) +
          32 * Ck k * Real.sqrt (m + 1)) := by
  have h1 : Pr m (fun t => maxDeg t < k) ≤ Pr m (fun t => ∀ p ∈ Ipos m L, ¬ Ev k L p t) := by
    refine Pr_mono m fun t ht h p hp hev => ?_
    rw [maxDeg_lt_iff] at h
    have hp' := mem_Ipos.1 hp
    have := h.2.2 p (by rw [mem_trees.1 ht]; omega)
    have hmk := (mem_Pk.1 hev).2
    simp only [degAt, pairAt] at this
    exact absurd hmk (by simp only [mk]; omega)
  have h2 : Pr m (fun t => ∀ p ∈ Ipos m L, ¬ Ev k L p t) ≤ Pr m (fun t => maxDeg t < k) +
      (2 * Sk k + 2 * L * Mk k + (6 * (m + 1) * (Ck k * (4 / Real.sqrt (3 * (L - 1 : ℕ) + 1))) +
        32 * Ck k * Real.sqrt (m + 1))) := by
    refine (Pr_le_add m _ (fun t => maxDeg t < k)).trans (add_le_add le_rfl ?_)
    -- the bad event is covered by four families of events
    have hcov : ∀ t ∈ trees m, ((∀ p ∈ Ipos m L, ¬ Ev k L p t) ∧ ¬ maxDeg t < k) →
        ((k + 1 ≤ leftSpine t ∨ k + 1 ≤ rightSpine t) ∨
          (∃ p ∈ range m \ Ipos m L, mk k (fringeAt t p))) ∨
          ∃ p ∈ range m, mk k (fringeAt t p) ∧ L < (fringeAt t p).numNodes := by
      intro t ht ⟨hE, hmax⟩
      rw [maxDeg_lt_iff, mem_trees.1 ht] at hmax
      by_cases hl : leftSpine t - 1 < k
      · by_cases hr : rightSpine t - 1 < k
        · have : ∃ p < m, ¬ degAt t p < k := by
            by_contra hc
            simp only [not_exists, not_and, not_not] at hc
            exact hmax ⟨hl, hr, hc⟩
          obtain ⟨p, hpm, hp⟩ := this
          have hmk : mk k (fringeAt t p) := by simp only [degAt, pairAt] at hp; simp only [mk]; omega
          by_cases hpI : p ∈ Ipos m L
          · right
            refine ⟨p, mem_range.2 hpm, hmk, ?_⟩
            by_contra hloc
            exact hE p hpI (mem_Pk.2 ⟨not_lt.1 hloc, hmk⟩)
          · left; right; exact ⟨p, mem_sdiff.2 ⟨mem_range.2 hpm, hpI⟩, hmk⟩
        · left; left; right; omega
      · left; left; left; omega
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
    calc _ ≤ _ := Pr_mono m hcov
      _ ≤ _ := Pr_or_le m _ _
      _ ≤ _ := add_le_add (Pr_or_le m _ _) le_rfl
      _ ≤ _ := add_le_add (add_le_add (Pr_or_le m _ _) le_rfl) le_rfl
      _ ≤ Sk k + Sk k + 2 * L * Mk k + (6 * (m + 1) * (Ck k * (4 / Real.sqrt (3 * (L - 1 : ℕ) + 1))) +
          32 * Ck k * Real.sqrt (m + 1)) := add_le_add (add_le_add (add_le_add hA1 hA2) hA3) hA4
      _ = _ := by ring
  rw [abs_le]
  constructor <;> linarith

/-! ## Step B: isolated vertices -/

lemma stepB (m k L : ℕ) (hk : 1 ≤ k) (hm : 2 * L ≤ m) :
    |Pr m (fun t => ∀ p ∈ Ipos m L, ¬ Ev k L p t) -
      Pr m (fun t => ∀ p ∈ Ipos m L, ¬ Ev' k L (Ipos m L) p t)| ≤
      (Ipos m L).card * (4 * L) * (Rat m (2 * L) * (qL k L ^ 2 + 2 * Bk k)) := by
  set I := Ipos m L
  have h1 : Pr m (fun t => ∀ p ∈ I, ¬ Ev k L p t) ≤ Pr m (fun t => ∀ p ∈ I, ¬ Ev' k L I p t) :=
    Pr_mono m fun t _ h p hp h' => h p hp h'.1
  have hpair : ∀ p ∈ I, ∀ b ∈ close I L p,
      Pr m (fun t => Ev k L p t ∧ Ev k L b t) ≤ Rat m (2 * L) * (qL k L ^ 2 + 2 * Bk k) := by
    intro p hp b hb
    simp only [close, mem_filter] at hb
    have := prob_pair_le m k L hk ∅ p b (Ne.symm hb.2.1) (by simp [Sep]) (by simp) (by simp)
      (by
        intro q hq
        simp only [insert_empty_eq, mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact mem_Ipos.1 hp
        · exact mem_Ipos.1 hb.1) (by simpa using hm)
    rw [card_empty, pow_zero, mul_one, zero_add] at this
    calc Pr m (fun t => Ev k L p t ∧ Ev k L b t)
        ≤ Pr m (fun t => (∀ p' ∈ (∅ : Finset ℕ), Ev k L p' t) ∧ Ev k L p t ∧ Ev k L b t) :=
          Pr_mono m fun t _ h => ⟨by simp, h⟩
      _ ≤ _ := this
  have h2 : Pr m (fun t => ∀ p ∈ I, ¬ Ev' k L I p t) ≤ Pr m (fun t => ∀ p ∈ I, ¬ Ev k L p t) +
      I.card * (4 * L) * (Rat m (2 * L) * (qL k L ^ 2 + 2 * Bk k)) := by
    refine (Pr_le_add m _ (fun t => ∀ p ∈ I, ¬ Ev k L p t)).trans (add_le_add le_rfl ?_)
    have hcov : ∀ t ∈ trees m, ((∀ p ∈ I, ¬ Ev' k L I p t) ∧ ¬ ∀ p ∈ I, ¬ Ev k L p t) →
        ∃ p ∈ I, ∃ b ∈ close I L p, Ev k L p t ∧ Ev k L b t := by
      intro t _ ⟨h', h''⟩
      simp only [not_forall, not_not] at h''
      obtain ⟨p, hp, hev⟩ := h''
      have := h' p hp
      simp only [Ev', not_and, not_forall, not_not] at this
      obtain ⟨b, hb, hevb⟩ := this hev
      exact ⟨p, hp, b, hb, hev, hevb⟩
    refine (Pr_mono m hcov).trans ((Pr_exists_le m _ _).trans ?_)
    calc ∑ p ∈ I, Pr m (fun t => ∃ b ∈ close I L p, Ev k L p t ∧ Ev k L b t)
        ≤ ∑ p ∈ I, ∑ b ∈ close I L p, Pr m (fun t => Ev k L p t ∧ Ev k L b t) :=
          sum_le_sum fun p _ => Pr_exists_le m _ _
      _ ≤ ∑ p ∈ I, ∑ _b ∈ close I L p, Rat m (2 * L) * (qL k L ^ 2 + 2 * Bk k) :=
          sum_le_sum fun p hp => sum_le_sum fun b hb => hpair p hp b hb
      _ ≤ ∑ _p ∈ I, (4 * L : ℝ) * (Rat m (2 * L) * (qL k L ^ 2 + 2 * Bk k)) := by
          refine sum_le_sum fun p _ => ?_
          rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by linarith [one_le_Rat m (2 * L)])
            (by have := Bk_nonneg k; positivity))
          exact_mod_cast card_close_le I L p
      _ = I.card * (4 * L) * (Rat m (2 * L) * (qL k L ^ 2 + 2 * Bk k)) := by
          rw [sum_const, nsmul_eq_mul]; ring
  rw [abs_le]; constructor <;> linarith

/-! ## Step C: one family of isolated vertices -/

lemma Rat_mono (m : ℕ) {S S' : ℕ} (h : S ≤ S') : Rat m S ≤ Rat m S' := by
  unfold Rat
  have hb : 3 / (2 * ((m - S : ℕ) : ℝ) + 1) ≤ 3 / (2 * ((m - S' : ℕ) : ℝ) + 1) := by
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    have : ((m - S' : ℕ) : ℝ) ≤ ((m - S : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le_sub_left h m
    linarith
  have h0 : (0 : ℝ) ≤ 3 / (2 * ((m - S : ℕ) : ℝ) + 1) := by positivity
  calc (1 + 3 / (2 * ((m - S : ℕ) : ℝ) + 1)) ^ S ≤ (1 + 3 / (2 * ((m - S' : ℕ) : ℝ) + 1)) ^ S :=
        pow_le_pow_left₀ (by linarith) (by linarith) S
    _ ≤ (1 + 3 / (2 * ((m - S' : ℕ) : ℝ) + 1)) ^ S' := pow_le_pow_right₀ (by linarith) h

lemma far_mono {D D' p q : ℕ} (h : D ≤ D') (hf : far D' p q) : far D p q := by
  unfold far at *; omega

lemma far_of_far_close {L p p' b : ℕ} (h1 : far (4 * L) p' p) (h2 : ¬ far (2 * L) p b) :
    far (2 * L) p' b := by
  unfold far at *; omega

lemma Sep_mono {D D' : ℕ} {J : Finset ℕ} (h : D ≤ D') (hJ : Sep D' J) : Sep D J :=
  fun p hp p' hp' hne => far_mono h (hJ p hp p' hp' hne)

/-- Upper bound for a family of isolated vertices. -/
lemma prob_Ev'_le (m k L : ℕ) (hk : 1 ≤ k) (J : Finset ℕ) (hJ : J ⊆ Ipos m L)
    (hm : J.card * L ≤ m) :
    Pr m (fun t => ∀ p ∈ J, Ev' k L (Ipos m L) p t) ≤ Rat m (J.card * L) * qL k L ^ J.card := by
  by_cases hsep : Sep (2 * L) J
  · exact (Pr_mono m fun t _ h p hp => (h p hp).1).trans
      (prob_sep_le m k L hk J hsep (fun q hq => mem_Ipos.1 (hJ hq)) hm)
  · unfold Sep at hsep
    simp only [not_forall] at hsep
    obtain ⟨p, hp, p', hp', hne, hfar⟩ := hsep
    have h0 : Pr m (fun t => ∀ p ∈ J, Ev' k L (Ipos m L) p t) = 0 := by
      unfold Pr
      rw [filter_eq_empty_iff.2, card_empty]
      · simp
      · intro t _ h
        have h1 := (h p hp).2 p' (mem_filter.2 ⟨hJ hp', Ne.symm hne, hfar⟩)
        exact h1 (h p' hp').1
    rw [h0]
    exact mul_nonneg (by linarith [one_le_Rat m (J.card * L)]) (pow_nonneg (qL_nonneg k L) _)

/-- Lower bound for a `4 L`-separated family of isolated vertices. -/
lemma prob_Ev'_ge (m k L : ℕ) (hk : 1 ≤ k) (J : Finset ℕ) (hJ : J ⊆ Ipos m L)
    (hsep : Sep (4 * L) J) (hm : (J.card + 1) * L ≤ m) :
    qL k L ^ J.card - J.card * (4 * L) * (Rat m ((J.card + 1) * L) * qL k L ^ (J.card - 1) *
      (qL k L ^ 2 + 2 * Bk k)) ≤ Pr m (fun t => ∀ p ∈ J, Ev' k L (Ipos m L) p t) := by
  set I := Ipos m L
  have hge := prob_sep_ge m k L hk J (Sep_mono (by omega) hsep) (fun q hq => mem_Ipos.1 (hJ hq))
    (le_trans (Nat.mul_le_mul_right _ (by omega)) hm)
  have hadd := Pr_le_add m (fun t => ∀ p ∈ J, Ev k L p t) (fun t => ∀ p ∈ J, Ev' k L I p t)
  have hcov : ∀ t ∈ trees m, ((∀ p ∈ J, Ev k L p t) ∧ ¬ ∀ p ∈ J, Ev' k L I p t) →
      ∃ p ∈ J, ∃ b ∈ close I L p, (∀ p' ∈ J.erase p, Ev k L p' t) ∧ Ev k L p t ∧ Ev k L b t := by
    intro t _ ⟨h1, h2⟩
    simp only [not_forall] at h2
    obtain ⟨p, hp, h3⟩ := h2
    simp only [Ev', not_and, not_forall, not_not] at h3
    obtain ⟨b, hb, hevb⟩ := h3 (h1 p hp)
    exact ⟨p, hp, b, hb, fun p' hp' => h1 p' (mem_of_mem_erase hp'), h1 p hp, hevb⟩
  have hbound : ∀ p ∈ J, ∀ b ∈ close I L p,
      Pr m (fun t => (∀ p' ∈ J.erase p, Ev k L p' t) ∧ Ev k L p t ∧ Ev k L b t) ≤
        Rat m ((J.card + 1) * L) * qL k L ^ (J.card - 1) * (qL k L ^ 2 + 2 * Bk k) := by
    intro p hp b hb
    have hbI := (mem_filter.1 hb).1
    have hbp := (mem_filter.1 hb).2
    have hcard : (J.erase p).card = J.card - 1 := card_erase_of_mem hp
    have hJ1 : 1 ≤ J.card := card_pos.2 ⟨p, hp⟩
    have := prob_pair_le m k L hk (J.erase p) p b (Ne.symm hbp.1)
      (fun x hx y hy hxy => far_mono (by omega) (hsep x (mem_of_mem_erase hx) y
        (mem_of_mem_erase hy) hxy))
      (fun x hx => far_mono (by omega) (hsep x (mem_of_mem_erase hx) p hp (ne_of_mem_erase hx)))
      (fun x hx => far_of_far_close (hsep x (mem_of_mem_erase hx) p hp (ne_of_mem_erase hx)) hbp.2)
      (by
        intro q hq
        simp only [mem_insert] at hq
        rcases hq with rfl | rfl | hq
        · exact mem_Ipos.1 (hJ hp)
        · exact mem_Ipos.1 hbI
        · exact mem_Ipos.1 (hJ (mem_of_mem_erase hq)))
      (by rw [hcard]; convert hm using 2; omega)
    rw [hcard, show J.card - 1 + 2 = J.card + 1 by omega] at this
    exact this
  have hsum : Pr m (fun t => (∀ p ∈ J, Ev k L p t) ∧ ¬ ∀ p ∈ J, Ev' k L I p t) ≤
      J.card * (4 * L) * (Rat m ((J.card + 1) * L) * qL k L ^ (J.card - 1) *
        (qL k L ^ 2 + 2 * Bk k)) := by
    refine (Pr_mono m hcov).trans ((Pr_exists_le m _ _).trans ?_)
    have hc0 : 0 ≤ Rat m ((J.card + 1) * L) * qL k L ^ (J.card - 1) * (qL k L ^ 2 + 2 * Bk k) := by
      have := one_le_Rat m ((J.card + 1) * L); have := qL_nonneg k L; have := Bk_nonneg k
      positivity
    calc ∑ p ∈ J, Pr m (fun t => ∃ b ∈ close I L p,
          (∀ p' ∈ J.erase p, Ev k L p' t) ∧ Ev k L p t ∧ Ev k L b t)
        ≤ ∑ p ∈ J, ∑ b ∈ close I L p, Pr m (fun t =>
            (∀ p' ∈ J.erase p, Ev k L p' t) ∧ Ev k L p t ∧ Ev k L b t) :=
          sum_le_sum fun p _ => Pr_exists_le m _ _
      _ ≤ ∑ p ∈ J, ∑ _b ∈ close I L p,
            Rat m ((J.card + 1) * L) * qL k L ^ (J.card - 1) * (qL k L ^ 2 + 2 * Bk k) :=
          sum_le_sum fun p hp => sum_le_sum fun b hb => hbound p hp b hb
      _ ≤ ∑ _p ∈ J, (4 * L : ℝ) *
            (Rat m ((J.card + 1) * L) * qL k L ^ (J.card - 1) * (qL k L ^ 2 + 2 * Bk k)) := by
          refine sum_le_sum fun p _ => ?_
          rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ hc0
          exact_mod_cast card_close_le I L p
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  unfold Pr at hge hadd hsum ⊢
  linarith

/-- Families that are not `D`-separated are rare. -/
lemma card_not_sep_le (I : Finset ℕ) (D r : ℕ) (hr : 2 ≤ r) :
    ((I.powersetCard r).filter fun J => ¬ Sep D J).card ≤ I.card * D * I.card ^ (r - 2) := by
  classical
  set T := I.biUnion fun p => ((I.filter fun p' => p < p' ∧ p' ≤ p + D)).biUnion fun p' =>
    (I.powersetCard r).filter fun J => p ∈ J ∧ p' ∈ J with hT
  have hsub : ((I.powersetCard r).filter fun J => ¬ Sep D J) ⊆ T := by
    intro J hJ
    rw [mem_filter, mem_powersetCard] at hJ
    obtain ⟨⟨hJI, hJc⟩, hns⟩ := hJ
    unfold Sep at hns
    simp only [not_forall] at hns
    obtain ⟨p, hp, p', hp', hne, hfar⟩ := hns
    unfold far at hfar
    simp only [hT, mem_biUnion, mem_filter, mem_powersetCard]
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨p, hJI hp, p', ⟨hJI hp', h, by omega⟩, ⟨hJI, hJc⟩, hp, hp'⟩
    · exact ⟨p', hJI hp', p, ⟨hJI hp, h, by omega⟩, ⟨hJI, hJc⟩, hp', hp⟩
  have hpair : ∀ p p', p ≠ p' →
      ((I.powersetCard r).filter fun J => p ∈ J ∧ p' ∈ J).card ≤ I.card ^ (r - 2) := by
    intro p p' hne
    refine le_trans ?_ (Nat.choose_le_pow I.card (r - 2))
    rw [← card_powersetCard]
    refine card_le_card_of_injOn (fun J => (J.erase p).erase p') ?_ ?_
    · intro J hJ
      rw [mem_coe, mem_filter, mem_powersetCard] at hJ
      rw [mem_coe, mem_powersetCard]
      refine ⟨fun x hx => hJ.1.1 (mem_of_mem_erase (mem_of_mem_erase hx)), ?_⟩
      rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hne, hJ.2.2⟩), card_erase_of_mem hJ.2.1, hJ.1.2]
      omega
    · intro J1 hJ1 J2 hJ2 h
      rw [mem_coe, mem_filter, mem_powersetCard] at hJ1 hJ2
      have e : ∀ J : Finset ℕ, p ∈ J → p' ∈ J → J = insert p (insert p' ((J.erase p).erase p')) := by
        intro J hp hp'
        rw [insert_erase (mem_erase.2 ⟨Ne.symm hne, hp'⟩), insert_erase hp]
      rw [e J1 hJ1.2.1 hJ1.2.2, e J2 hJ2.2.1 hJ2.2.2]
      simp only at h
      rw [h]
  calc ((I.powersetCard r).filter fun J => ¬ Sep D J).card ≤ T.card := card_le_card hsub
    _ ≤ ∑ p ∈ I, ∑ p' ∈ I.filter (fun p' => p < p' ∧ p' ≤ p + D),
          ((I.powersetCard r).filter fun J => p ∈ J ∧ p' ∈ J).card :=
        card_biUnion_le.trans (sum_le_sum fun p _ => card_biUnion_le)
    _ ≤ ∑ _p ∈ I, D * I.card ^ (r - 2) := by
        refine sum_le_sum fun p _ => ?_
        calc ∑ p' ∈ I.filter (fun p' => p < p' ∧ p' ≤ p + D),
              ((I.powersetCard r).filter fun J => p ∈ J ∧ p' ∈ J).card
            ≤ ∑ _p' ∈ I.filter (fun p' => p < p' ∧ p' ≤ p + D), I.card ^ (r - 2) :=
              sum_le_sum fun p' hp' => hpair p p' (by
                have := (mem_filter.1 hp').2.1; omega)
          _ = (I.filter (fun p' => p < p' ∧ p' ≤ p + D)).card * I.card ^ (r - 2) := by
              rw [sum_const, smul_eq_mul]
          _ ≤ D * I.card ^ (r - 2) := by
              refine Nat.mul_le_mul_right _ ?_
              have : I.filter (fun p' => p < p' ∧ p' ≤ p + D) ⊆ Ioc p (p + D) := by
                intro x hx; rw [mem_filter] at hx; rw [mem_Ioc]; exact hx.2
              exact (card_le_card this).trans (by rw [Nat.card_Ioc]; omega)
    _ = I.card * D * I.card ^ (r - 2) := by rw [sum_const, smul_eq_mul]; ring

/-- The binomial moments of the isolated vertices. -/
noncomputable def Sr (m k L r : ℕ) : ℝ :=
  ∑ J ∈ (Ipos m L).powersetCard r, Pr m (fun t => ∀ p ∈ J, Ev' k L (Ipos m L) p t)

lemma Sr_le (m k L r : ℕ) (hk : 1 ≤ k) (hm : r * L ≤ m) :
    Sr m k L r ≤ ((Ipos m L).card.choose r : ℝ) * (Rat m (r * L) * qL k L ^ r) := by
  unfold Sr
  calc ∑ J ∈ (Ipos m L).powersetCard r, Pr m (fun t => ∀ p ∈ J, Ev' k L (Ipos m L) p t)
      ≤ ∑ _J ∈ (Ipos m L).powersetCard r, Rat m (r * L) * qL k L ^ r := by
        refine sum_le_sum fun J hJ => ?_
        rw [mem_powersetCard] at hJ
        have := prob_Ev'_le m k L hk J hJ.1 (by rw [hJ.2]; exact hm)
        rwa [hJ.2] at this
    _ = _ := by rw [sum_const, card_powersetCard, nsmul_eq_mul]

lemma Sr_ge (m k L r : ℕ) (hk : 1 ≤ k) (hm : (r + 1) * L ≤ m) :
    ((Ipos m L).card.choose r : ℝ) * qL k L ^ r -
      (((Ipos m L).powersetCard r).filter fun J => ¬ Sep (4 * L) J).card * qL k L ^ r -
      ((Ipos m L).card.choose r : ℝ) * (r * (4 * L) * (Rat m ((r + 1) * L) * qL k L ^ (r - 1) *
        (qL k L ^ 2 + 2 * Bk k))) ≤ Sr m k L r := by
  classical
  set I := Ipos m L
  set c : ℝ := r * (4 * L) * (Rat m ((r + 1) * L) * qL k L ^ (r - 1) * (qL k L ^ 2 + 2 * Bk k))
    with hc
  have hc0 : 0 ≤ c := by
    have := one_le_Rat m ((r + 1) * L); have := qL_nonneg k L; have := Bk_nonneg k; positivity
  have hsplit := card_filter_add_card_filter_not (s := I.powersetCard r)
    (fun J => Sep (4 * L) J)
  rw [card_powersetCard] at hsplit
  have hS : ∑ J ∈ (I.powersetCard r).filter (fun J => Sep (4 * L) J), (qL k L ^ r - c) ≤ Sr m k L r := by
    unfold Sr
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun J => Sep (4 * L) J) (I.powersetCard r)) fun J _ _ => Pr_nonneg m _)
    refine sum_le_sum fun J hJ => ?_
    rw [mem_filter, mem_powersetCard] at hJ
    have := prob_Ev'_ge m k L hk J hJ.1.1 hJ.2 (by rw [hJ.1.2]; exact hm)
    rw [hJ.1.2] at this
    exact this
  rw [sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hS
  have hcast : (((I.powersetCard r).filter fun J => Sep (4 * L) J).card : ℝ) =
      (I.card.choose r : ℝ) - (((I.powersetCard r).filter fun J => ¬ Sep (4 * L) J).card : ℝ) := by
    rw [← hsplit]; push_cast; ring
  have hle : (((I.powersetCard r).filter fun J => Sep (4 * L) J).card : ℝ) ≤ I.card.choose r := by
    rw [hcast]; have : (0 : ℝ) ≤ (((I.powersetCard r).filter fun J => ¬ Sep (4 * L) J).card : ℝ) :=
      by positivity
    linarith
  rw [hcast] at hS
  have := mul_le_mul_of_nonneg_right hle hc0
  rw [hcast] at this
  nlinarith

lemma sep_of_card_le_one (D : ℕ) (J : Finset ℕ) (h : J.card ≤ 1) : Sep D J := by
  intro p hp p' hp' hne
  exact absurd (card_le_one.1 h p hp p' hp') hne

/-- The error on one binomial moment. -/
lemma abs_Sr_sub_le (m k L R r : ℕ) (hk : 1 ≤ k) (hr : r ≤ 2 * R + 1)
    (hm : (2 * R + 3) * L ≤ m) :
    |Sr m k L r - ((Ipos m L).card.choose r : ℝ) * qL k L ^ r| ≤
      max 1 ((Ipos m L).card * qL k L) ^ (2 * R + 1) *
        ((Rat m ((2 * R + 3) * L) - 1) + 4 * L * qL k L +
          (2 * R + 1) * (4 * L) * Rat m ((2 * R + 3) * L) * (Ipos m L).card *
            (qL k L ^ 2 + 2 * Bk k)) := by
  set N := (Ipos m L).card
  set x := qL k L
  set A := max 1 (N * x) with hA
  set RK := Rat m ((2 * R + 3) * L)
  have hx := qL_nonneg k L
  have hA1 : 1 ≤ A := le_max_left _ _
  have hNx : (N : ℝ) * x ≤ A := le_max_right _ _
  have hNx0 : 0 ≤ (N : ℝ) * x := by positivity
  have hpow : ∀ j ≤ 2 * R + 1, ((N : ℝ) * x) ^ j ≤ A ^ (2 * R + 1) := fun j hj =>
    (pow_le_pow_left₀ hNx0 hNx j).trans (pow_le_pow_right₀ hA1 hj)
  have hCx : ((N.choose r : ℕ) : ℝ) * x ^ r ≤ ((N : ℝ) * x) ^ r := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow N r) (pow_nonneg hx r)
  have hRK1 : 1 ≤ RK := one_le_Rat m _
  have hBk := Bk_nonneg k
  have hE0 : 0 ≤ (RK - 1) + 4 * L * x + (2 * R + 1) * (4 * L) * RK * N * (x ^ 2 + 2 * Bk k) := by
    have : 0 ≤ (2 * R + 1 : ℝ) * (4 * L) * RK * N * (x ^ 2 + 2 * Bk k) := by positivity
    have : 0 ≤ 4 * (L : ℝ) * x := by positivity
    linarith
  have hAp : 0 ≤ A ^ (2 * R + 1) := by positivity
  -- upper bound
  have hup := Sr_le m k L r hk (le_trans (Nat.mul_le_mul_right _ (by omega)) hm)
  have hRr : Rat m (r * L) ≤ RK := Rat_mono m (Nat.mul_le_mul_right _ (by omega))
  have h1 : Sr m k L r - (N.choose r : ℝ) * x ^ r ≤ A ^ (2 * R + 1) * (RK - 1) := by
    have : Sr m k L r - (N.choose r : ℝ) * x ^ r ≤ (RK - 1) * ((N.choose r : ℝ) * x ^ r) := by
      have := mul_le_mul_of_nonneg_right hRr (show 0 ≤ (N.choose r : ℝ) * x ^ r by positivity)
      nlinarith
    refine this.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hCx.trans (hpow r hr)) (by linarith)
  -- lower bound
  have hlow := Sr_ge m k L r hk (le_trans (Nat.mul_le_mul_right _ (by omega)) hm)
  have hRr' : Rat m ((r + 1) * L) ≤ RK := Rat_mono m (Nat.mul_le_mul_right _ (by omega))
  have h2 : ((((Ipos m L).powersetCard r).filter fun J => ¬ Sep (4 * L) J).card : ℝ) * x ^ r ≤
      A ^ (2 * R + 1) * (4 * L * x) := by
    rcases lt_or_ge r 2 with hr2 | hr2
    · have : (((Ipos m L).powersetCard r).filter fun J => ¬ Sep (4 * L) J) = ∅ := by
        rw [filter_eq_empty_iff]
        intro J hJ
        rw [mem_powersetCard] at hJ
        exact not_not.2 (sep_of_card_le_one _ J (by omega))
      rw [this, card_empty, Nat.cast_zero, zero_mul]
      positivity
    · have hc := card_not_sep_le (Ipos m L) (4 * L) r hr2
      have hc' : ((((Ipos m L).powersetCard r).filter fun J => ¬ Sep (4 * L) J).card : ℝ) ≤
          N * (4 * L) * (N : ℝ) ^ (r - 2) := by exact_mod_cast hc
      calc ((((Ipos m L).powersetCard r).filter fun J => ¬ Sep (4 * L) J).card : ℝ) * x ^ r
          ≤ N * (4 * L) * (N : ℝ) ^ (r - 2) * x ^ r := mul_le_mul_of_nonneg_right hc' (by positivity)
        _ = 4 * L * x * ((N : ℝ) * x) ^ (r - 1) := by
            obtain ⟨j, rfl⟩ : ∃ j, r = j + 2 := ⟨r - 2, by omega⟩
            rw [show j + 2 - 2 = j by omega, show j + 2 - 1 = j + 1 by omega]
            ring
        _ ≤ 4 * L * x * A ^ (2 * R + 1) :=
            mul_le_mul_of_nonneg_left (hpow _ (by omega)) (by positivity)
        _ = A ^ (2 * R + 1) * (4 * L * x) := by ring
  have h3 : ((N.choose r : ℕ) : ℝ) * (r * (4 * L) * (Rat m ((r + 1) * L) * x ^ (r - 1) *
      (x ^ 2 + 2 * Bk k))) ≤
      A ^ (2 * R + 1) * ((2 * R + 1) * (4 * L) * RK * N * (x ^ 2 + 2 * Bk k)) := by
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · simp only [Nat.cast_zero, zero_mul, mul_zero]
      positivity
    · have hC1 : ((N.choose r : ℕ) : ℝ) * x ^ (r - 1) ≤ N * ((N : ℝ) * x) ^ (r - 1) := by
        have : ((N.choose r : ℕ) : ℝ) ≤ (N : ℝ) ^ r := by exact_mod_cast Nat.choose_le_pow N r
        calc ((N.choose r : ℕ) : ℝ) * x ^ (r - 1) ≤ (N : ℝ) ^ r * x ^ (r - 1) :=
              mul_le_mul_of_nonneg_right this (pow_nonneg hx _)
          _ = N * ((N : ℝ) * x) ^ (r - 1) := by
              rw [show r = (r - 1) + 1 by omega, pow_succ, show r - 1 + 1 - 1 = r - 1 by omega,
                mul_pow]; ring
      have hr' : (r : ℝ) ≤ 2 * R + 1 := by exact_mod_cast hr
      calc ((N.choose r : ℕ) : ℝ) * (r * (4 * L) * (Rat m ((r + 1) * L) * x ^ (r - 1) *
            (x ^ 2 + 2 * Bk k)))
          = (r * (4 * L)) * Rat m ((r + 1) * L) * (x ^ 2 + 2 * Bk k) *
              (((N.choose r : ℕ) : ℝ) * x ^ (r - 1)) := by ring
        _ ≤ ((2 * R + 1) * (4 * L)) * RK * (x ^ 2 + 2 * Bk k) * (N * ((N : ℝ) * x) ^ (r - 1)) := by
            gcongr
            have := one_le_Rat m ((r + 1) * L); linarith
        _ ≤ ((2 * R + 1) * (4 * L)) * RK * (x ^ 2 + 2 * Bk k) * (N * A ^ (2 * R + 1)) := by
            gcongr
            exact hpow _ (by omega)
        _ = A ^ (2 * R + 1) * ((2 * R + 1) * (4 * L) * RK * N * (x ^ 2 + 2 * Bk k)) := by ring
  rw [abs_le]
  constructor
  · have : 0 ≤ A ^ (2 * R + 1) * (RK - 1) := mul_nonneg hAp (by linarith)
    nlinarith
  · have : 0 ≤ A ^ (2 * R + 1) * (4 * L * x) := by positivity
    have : 0 ≤ A ^ (2 * R + 1) * ((2 * R + 1) * (4 * L) * RK * N * (x ^ 2 + 2 * Bk k)) := by
      positivity
    nlinarith

/-- The error term of Step C. -/
noncomputable def errC (m k L R : ℕ) : ℝ :=
  (2 * R + 2) * (max 1 ((Ipos m L).card * qL k L) ^ (2 * R + 1) *
      ((Rat m ((2 * R + 3) * L) - 1) + 4 * L * qL k L +
        (2 * R + 1) * (4 * L) * Rat m ((2 * R + 3) * L) * (Ipos m L).card *
          (qL k L ^ 2 + 2 * Bk k))) +
    ((Ipos m L).card * qL k L) ^ (2 * R + 1) / (2 * R + 1).factorial +
    ((Ipos m L).card * qL k L) ^ (2 * R + 2) / (2 * R + 2).factorial

/-- **Step C.** -/
theorem stepC (m k L R : ℕ) (hk : 1 ≤ k) (hm : (2 * R + 3) * L ≤ m) :
    |Pr m (fun t => ∀ p ∈ Ipos m L, ¬ Ev' k L (Ipos m L) p t) - (1 - qL k L) ^ (Ipos m L).card| ≤
      errC m k L R := by
  set I := Ipos m L
  set N := I.card
  set x := qL k L
  set P := Pr m (fun t => ∀ p ∈ I, ¬ Ev' k L I p t)
  set E := max 1 ((N : ℝ) * x) ^ (2 * R + 1) *
      ((Rat m ((2 * R + 3) * L) - 1) + 4 * L * x +
        (2 * R + 1) * (4 * L) * Rat m ((2 * R + 3) * L) * N * (x ^ 2 + 2 * Bk k)) with hE
  have hx0 : 0 ≤ x := qL_nonneg k L
  have hx1 : x ≤ 1 := (qL_le k L hk).trans (q_le_one k)
  have hc := catalan_pos_real m
  -- Bonferroni, in probabilities
  have hbon : ∀ K, 0 ≤ (-1 : ℝ) ^ K * (∑ r ∈ range (K + 1), (-1 : ℝ) ^ r * Sr m k L r - P) := by
    intro K
    have h := bonferroni (trees m) I (fun p t => Ev' k L I p t) K
    have e : (-1 : ℝ) ^ K * (∑ r ∈ range (K + 1), (-1 : ℝ) ^ r * Sr m k L r - P) =
        (-1 : ℝ) ^ K * (∑ r ∈ range (K + 1), (-1 : ℝ) ^ r *
          ∑ J ∈ I.powersetCard r, (((trees m).filter fun t => ∀ p ∈ J, Ev' k L I p t).card : ℝ) -
          (((trees m).filter fun t => ∀ p ∈ I, ¬ Ev' k L I p t).card : ℝ)) / catalan m := by
      simp only [Sr, Pr, P, I]
      rw [mul_div_assoc, sub_div, sum_div]
      congr 2
      refine sum_congr rfl fun r _ => ?_
      rw [mul_div_assoc, sum_div]
    rw [e]
    exact div_nonneg h hc.le
  -- the moments against the binomial ones
  have hD : ∀ K ≤ 2 * R + 1,
      |∑ r ∈ range (K + 1), (-1 : ℝ) ^ r * Sr m k L r - Tb x N K| ≤ (2 * R + 2) * E := by
    intro K hK
    have e : ∑ r ∈ range (K + 1), (-1 : ℝ) ^ r * Sr m k L r - Tb x N K =
        ∑ r ∈ range (K + 1), (-1 : ℝ) ^ r * (Sr m k L r - (N.choose r : ℝ) * x ^ r) := by
      rw [Tb, ← sum_sub_distrib]
      exact sum_congr rfl fun r _ => by ring
    rw [e]
    calc |∑ r ∈ range (K + 1), (-1 : ℝ) ^ r * (Sr m k L r - (N.choose r : ℝ) * x ^ r)|
        ≤ ∑ r ∈ range (K + 1), |(-1 : ℝ) ^ r * (Sr m k L r - (N.choose r : ℝ) * x ^ r)| :=
          abs_sum_le_sum_abs _ _
      _ = ∑ r ∈ range (K + 1), |Sr m k L r - (N.choose r : ℝ) * x ^ r| := by
          refine sum_congr rfl fun r _ => ?_
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ ≤ ∑ _r ∈ range (K + 1), E := by
          refine sum_le_sum fun r hr => ?_
          rw [mem_range] at hr
          exact abs_Sr_sub_le m k L R r hk (by omega) hm
      _ = (K + 1) * E := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ (2 * R + 2) * E := by
          have hE0 : 0 ≤ E := by
            rw [hE]
            have := one_le_Rat m ((2 * R + 3) * L); have := Bk_nonneg k
            have : (0 : ℝ) ≤ 4 * L * x := by positivity
            have : (0 : ℝ) ≤ (2 * R + 1) * (4 * L) * Rat m ((2 * R + 3) * L) * N * (x ^ 2 + 2 * Bk k) :=
              by positivity
            have : (0 : ℝ) ≤ max 1 ((N : ℝ) * x) ^ (2 * R + 1) := by positivity
            have : (0 : ℝ) ≤ (Rat m ((2 * R + 3) * L) - 1) + 4 * L * x +
              (2 * R + 1) * (4 * L) * Rat m ((2 * R + 3) * L) * N * (x ^ 2 + 2 * Bk k) := by linarith
            positivity
          refine mul_le_mul_of_nonneg_right ?_ hE0
          have : (K : ℝ) ≤ 2 * R + 1 := by exact_mod_cast hK
          linarith
  -- the binomial tails
  have htail : ∀ K, |(1 - x) ^ N - Tb x N K| ≤ ((N : ℝ) * x) ^ (K + 1) / (K + 1).factorial := by
    intro K
    refine (abs_sub_Tb_le x hx0 hx1 N K).trans ?_
    have := Nat.choose_le_pow_div (α := ℝ) (K + 1) N
    rw [mul_pow, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right this (pow_nonneg hx0 _)
  -- the two sides
  have hup := hbon (2 * R)
  rw [pow_mul, neg_one_sq, one_pow, one_mul] at hup
  have hlo := hbon (2 * R + 1)
  rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul] at hlo
  have hD1 := abs_le.1 (hD (2 * R) (by omega))
  have hD2 := abs_le.1 (hD (2 * R + 1) le_rfl)
  have ht1 := abs_le.1 (htail (2 * R))
  have ht2 := abs_le.1 (htail (2 * R + 1))
  unfold errC
  rw [abs_le]
  constructor <;> nlinarith

end GW
