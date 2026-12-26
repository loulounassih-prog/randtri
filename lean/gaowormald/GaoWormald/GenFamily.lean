import GaoWormald.Family

/-!
# Separated families, for any set of local pockets

The same statements as in `Family.lean`, where the set `Pk k L` of local marked pockets is replaced
by any set `S` of pockets with at most `L` nodes (`Shape L S`), so that any target can be used.
-/

open Finset

namespace GW.Gen

/-- Every pocket of `S` is a node with at most `L` nodes. -/
def Shape (L : ℕ) (S : Finset BT) : Prop :=
  ∀ θ ∈ S, θ = .node () (lc θ) (rc θ) ∧ (lc θ).numNodes + (rc θ).numNodes + 1 ≤ L

lemma numNodes_le_of_shape {L : ℕ} {S : Finset BT} (hS : Shape L S) {θ : BT} (h : θ ∈ S) :
    θ.numNodes ≤ L := by
  obtain ⟨h1, h2⟩ := hS θ h
  have := congrArg BinaryTree.numNodes h1
  simp only [BinaryTree.numNodes] at this
  omega

/-- The weight of the pockets of `S`. -/
noncomputable def qS (S : Finset BT) : ℝ := ∑ θ ∈ S, wt θ

lemma qS_nonneg (S : Finset BT) : 0 ≤ qS S := sum_nonneg fun θ _ => (wt_pos θ).le

/-- The vertex `p + 2` is marked and local. -/
abbrev Ev (S : Finset BT) (p : ℕ) (t : BT) : Prop := fringeAt t p ∈ S


lemma sep_of_far {L : ℕ} {S : Finset BT} (hS : Shape L S) {q q' : ℕ} {θ θ' : BT} (hθ : θ ∈ S)
    (hθ' : θ' ∈ S) (h : q + 2 * L < q') :
    q + (rc θ).numNodes + 1 < q' - (lc θ').numNodes := by
  have h1 := (hS _ hθ).2
  have h2 := (hS _ hθ').2
  omega

lemma good_of (m L : ℕ) (S : Finset BT) (hS : Shape L S) (P : Finset ℕ) (θ : P → BT)
    (hθ : ∀ q, θ q ∈ S) (hpos : ∀ q ∈ P, L ≤ q ∧ q + L < m)
    (hsep : ∀ q q' : P, (q : ℕ) < q' → far (2 * L) q q' ∨
      (q : ℕ) + (rc (θ q)).numNodes + 1 < q' - (lc (θ q')).numNodes) :
    Good m P θ := by
  refine ⟨fun q => ?_, fun q q' hqq' => ?_⟩
  · have h1 := hS _ (hθ q)
    have h2 := hpos q q.2
    exact ⟨h1.1, by omega, by omega⟩
  · rcases hsep q q' hqq' with h | h
    · rcases h with h | h
      · exact sep_of_far hS (hθ q) (hθ q') h
      · omega
    · exact h

lemma size_le (L : ℕ) (S : Finset BT) (hS : Shape L S) (P : Finset ℕ) (θ : P → BT) (hθ : ∀ q, θ q ∈ S) :
    ∑ q, (θ q).numNodes ≤ P.card * L := by
  calc ∑ q, (θ q).numNodes ≤ ∑ _q : P, L := sum_le_sum fun q _ => numNodes_le_of_shape hS (hθ q)
    _ = P.card * L := by rw [sum_const, card_univ, Fintype.card_coe, smul_eq_mul]

lemma prod_const_qS (S : Finset BT) (P : Finset ℕ) :
    ∏ _q : P, ∑ θ ∈ S, wt θ = qS S ^ P.card := by
  rw [prod_const, card_univ, Fintype.card_coe, qS]

/-! ## Separated families (Step 2) -/


lemma ev_iff_fr (S : Finset BT) (J : Finset ℕ) (t : BT) :
    (∀ p ∈ J, Ev S p t) ↔ fr t J ∈ Fintype.piFinset fun _ : J => S := by
  rw [Fintype.mem_piFinset]
  exact ⟨fun h q => h q q.2, fun h p hp => h ⟨p, hp⟩⟩

lemma good_sep (m L : ℕ) (S : Finset BT) (hS : Shape L S) (J : Finset ℕ) (hJ : Sep (2 * L) J)
    (hpos : ∀ q ∈ J, L ≤ q ∧ q + L < m) (θ : J → BT) (hθ : ∀ q, θ q ∈ S) : Good m J θ :=
  good_of m L S hS J θ hθ hpos fun q q' h =>
    Or.inl (hJ q q.2 q' q'.2 (fun e => by rw [e] at h; exact lt_irrefl _ h))

/-- **Step 2.** A separated family of local marked vertices. -/
lemma prob_sep_le (m L : ℕ) (S : Finset BT) (hS : Shape L S) (J : Finset ℕ) (hJ : Sep (2 * L) J)
    (hpos : ∀ q ∈ J, L ≤ q ∧ q + L < m) (hm : J.card * L ≤ m) :
    (((trees m).filter fun t => ∀ p ∈ J, Ev S p t).card : ℝ) / catalan m ≤
      Rat m (J.card * L) * qS S ^ J.card := by
  have := prob_fr_le m J (fun _ => S) (Fintype.piFinset fun _ => S) subset_rfl
    (fun θ hθ => good_sep m L S hS J hJ hpos θ (Fintype.mem_piFinset.1 hθ))
    (J.card * L) (fun θ hθ => size_le L S hS J θ (Fintype.mem_piFinset.1 hθ)) hm
  rw [prod_const_qS] at this
  simp only [ev_iff_fr]
  exact this

lemma prob_sep_ge (m L : ℕ) (S : Finset BT) (hS : Shape L S) (J : Finset ℕ) (hJ : Sep (2 * L) J)
    (hpos : ∀ q ∈ J, L ≤ q ∧ q + L < m) (hm : J.card * L ≤ m) :
    qS S ^ J.card ≤
      (((trees m).filter fun t => ∀ p ∈ J, Ev S p t).card : ℝ) / catalan m := by
  have := prob_fr_ge m J (fun _ => S)
    (fun θ hθ => good_sep m L S hS J hJ hpos θ (Fintype.mem_piFinset.1 hθ))
    (fun θ hθ => (size_le L S hS J θ (Fintype.mem_piFinset.1 hθ)).trans hm)
  rw [prod_const_qS] at this
  simp only [ev_iff_fr]
  exact this

/-! ## Two close vertices (Step 3) -/

/-- The local marked pockets of `a` that contain `b`, where `b` is marked and local too. -/
def DP (S : Finset BT) (a b : ℕ) : Finset BT :=
  (S).filter fun θ => a ≤ b + (lc θ).numNodes ∧ b ≤ a + (rc θ).numNodes ∧
    fringeAt θ (b + (lc θ).numNodes - a) ∈ S

lemma DP_subset (S : Finset BT) (a b : ℕ) : DP S a b ⊆ S := filter_subset _ _

/-- `Π_{q ∈ insert a M}` of a factor that is special at `a`. -/
lemma prod_insert_special (M : Finset ℕ) (a : ℕ) (haM : a ∉ M) (x y : ℝ) :
    ∏ q : (insert a M : Finset ℕ), (if (q : ℕ) = a then x else y) = x * y ^ M.card := by
  rw [Finset.prod_coe_sort (insert a M) (fun q => if q = a then x else y), prod_insert haM,
    if_pos rfl]
  congr 1
  rw [prod_congr rfl fun q hq => if_neg (by rintro rfl; exact haM hq), prod_const]

/-- **Step 3.** A separated family plus one close pair. -/
lemma prob_pair_le (m L : ℕ) (S : Finset BT) (hS : Shape L S) (M : Finset ℕ) (a b : ℕ) (hab : a ≠ b)
    (hM : Sep (2 * L) M) (hMa : ∀ p ∈ M, far (2 * L) p a) (hMb : ∀ p ∈ M, far (2 * L) p b)
    (hpos : ∀ q ∈ insert a (insert b M), L ≤ q ∧ q + L < m) (hm : (M.card + 2) * L ≤ m)
    (B : ℝ) (hB : ∀ a b, a ≠ b → ∑ θ ∈ DP S a b, wt θ ≤ B) :
    (((trees m).filter fun t => (∀ p ∈ M, Ev S p t) ∧ Ev S a t ∧ Ev S b t).card : ℝ) /
      catalan m ≤ Rat m ((M.card + 2) * L) * qS S ^ M.card * (qS S ^ 2 + 2 * B) := by
  classical
  have haM : a ∉ M := fun h => by
    rcases hMa a h with h' | h' <;> omega
  have hbM : b ∉ M := fun h => by
    rcases hMb b h with h' | h' <;> omega
  have hcard2 : (insert a (insert b M)).card = M.card + 2 := by
    rw [card_insert_of_notMem (by simp [hab, haM]), card_insert_of_notMem hbM]
  have hcarda : (insert a M).card = M.card + 1 := card_insert_of_notMem haM
  have hcardb : (insert b M).card = M.card + 1 := card_insert_of_notMem hbM
  set P2 : Finset ℕ := insert a (insert b M) with hP2
  have ha2 : a ∈ P2 := mem_insert_self a _
  have hb2 : b ∈ P2 := mem_insert_of_mem (mem_insert_self b M)
  set TD : Finset (P2 → BT) := (Fintype.piFinset fun _ : P2 => S).filter fun θ =>
    a + (rc (θ ⟨a, ha2⟩)).numNodes + 1 < b - (lc (θ ⟨b, hb2⟩)).numNodes ∨
      b + (rc (θ ⟨b, hb2⟩)).numNodes + 1 < a - (lc (θ ⟨a, ha2⟩)).numNodes with hTD
  set SA : ↥(insert a M) → Finset BT :=
    fun q => if (q : ℕ) = a then DP S a b else S with hSA
  set SB : ↥(insert b M) → Finset BT :=
    fun q => if (q : ℕ) = b then DP S b a else S with hSB
  -- the three events cover the pair event
  have hcover : ((trees m).filter fun t => (∀ p ∈ M, Ev S p t) ∧ Ev S a t ∧ Ev S b t) ⊆
      ((trees m).filter fun t => fr t P2 ∈ TD) ∪
        ((trees m).filter fun t => fr t (insert a M) ∈ Fintype.piFinset SA) ∪
        ((trees m).filter fun t => fr t (insert b M) ∈ Fintype.piFinset SB) := by
    intro t ht
    rw [mem_filter] at ht
    obtain ⟨htm, hMev, hae, hbe⟩ := ht
    have hA := (hS _ hae).1
    have hC := (hS _ hbe).1
    simp only [mem_union, mem_filter]
    rcases laminar hA hC with h | h | h | h
    · -- `b` lies in the pocket of `a`
      left; right
      refine ⟨htm, Fintype.mem_piFinset.2 fun q => ?_⟩
      simp only [fr, hSA]
      split_ifs with hq
      · rw [hq]
        refine mem_filter.2 ⟨hae, h.1, h.2, ?_⟩
        have key := fringeAt_fringeAt hA h.1 h.2
        rw [← hA] at key
        rw [← key]; exact hbe
      · rcases mem_insert.1 q.2 with hq' | hq'
        · exact absurd hq' hq
        · exact hMev q hq'
    · -- `a` lies in the pocket of `b`
      right
      refine ⟨htm, Fintype.mem_piFinset.2 fun q => ?_⟩
      simp only [fr, hSB]
      split_ifs with hq
      · rw [hq]
        refine mem_filter.2 ⟨hbe, h.1, h.2, ?_⟩
        have key := fringeAt_fringeAt hC h.1 h.2
        rw [← hC] at key
        rw [← key]; exact hae
      · rcases mem_insert.1 q.2 with hq' | hq'
        · exact absurd hq' hq
        · exact hMev q hq'
    all_goals
      left; left
      refine ⟨htm, mem_filter.2 ⟨Fintype.mem_piFinset.2 fun q => ?_, ?_⟩⟩
      · rcases mem_insert.1 q.2 with hq | hq
        · simp only [fr, hq]; exact hae
        rcases mem_insert.1 hq with hq | hq
        · simp only [fr, hq]; exact hbe
        · exact hMev q hq
      · simp only [fr]
        omega
  -- the three probabilities
  have hsizeP2 : ∀ θ : P2 → BT, (∀ q, θ q ∈ S) → ∑ q, (θ q).numNodes ≤ (M.card + 2) * L :=
    fun θ hθ => (size_le L S hS P2 θ hθ).trans (by rw [hcard2])
  have hD : (((trees m).filter fun t => fr t P2 ∈ TD).card : ℝ) / catalan m ≤
      Rat m ((M.card + 2) * L) * qS S ^ (M.card + 2) := by
    have := prob_fr_le m P2 (fun _ => S) TD (filter_subset _ _) (fun θ hθ => by
        rw [mem_filter, Fintype.mem_piFinset] at hθ
        refine good_of m L S hS P2 θ hθ.1 hpos fun q q' hqq' => ?_
        rcases mem_insert.1 q.2 with hq | hq <;> rcases mem_insert.1 q'.2 with hq' | hq'
        · omega
        · rcases mem_insert.1 hq' with hq' | hq'
          · right
            have e1 : q = ⟨a, ha2⟩ := Subtype.ext hq
            have e2 : q' = ⟨b, hb2⟩ := Subtype.ext hq'
            rw [e1, e2] at hqq' ⊢
            rcases hθ.2 with h | h
            · exact h
            · simp only at hqq'; omega
          · left; rw [hq]; exact far_comm.1 (hMa q' hq')
        · rcases mem_insert.1 hq with hq | hq
          · right
            have e1 : q = ⟨b, hb2⟩ := Subtype.ext hq
            have e2 : q' = ⟨a, ha2⟩ := Subtype.ext hq'
            rw [e1, e2] at hqq' ⊢
            rcases hθ.2 with h | h
            · simp only at hqq'; omega
            · exact h
          · left; rw [hq']; exact hMa q hq
        · rcases mem_insert.1 hq with hq | hq <;> rcases mem_insert.1 hq' with hq' | hq'
          · omega
          · left; rw [hq]; exact far_comm.1 (hMb q' hq')
          · left; rw [hq']; exact hMb q hq
          · left; exact hM q hq q' hq' (fun e => by rw [e] at hqq'; exact lt_irrefl _ hqq'))
      ((M.card + 2) * L) (fun θ hθ => hsizeP2 θ (Fintype.mem_piFinset.1 (mem_filter.1 hθ).1)) hm
    rwa [prod_const_qS, hcard2] at this
  have hNa : (((trees m).filter fun t => fr t (insert a M) ∈ Fintype.piFinset SA).card : ℝ) /
      catalan m ≤ Rat m ((M.card + 2) * L) * (B * qS S ^ M.card) := by
    have hSAPk : ∀ q, SA q ⊆ S := fun q => by
      simp only [hSA]; split_ifs
      · exact DP_subset S a b
      · exact subset_rfl
    have := prob_fr_le m (insert a M) SA (Fintype.piFinset SA) subset_rfl (fun θ hθ => by
        rw [Fintype.mem_piFinset] at hθ
        refine good_of m L S hS _ θ (fun q => hSAPk q (hθ q))
          (fun q hq => hpos q (by rcases mem_insert.1 hq with h | h
                                  · rw [h]; exact mem_insert_self a _
                                  · exact mem_insert_of_mem (mem_insert_of_mem h)))
          fun q q' hqq' => Or.inl ?_
        rcases mem_insert.1 q.2 with hq | hq <;> rcases mem_insert.1 q'.2 with hq' | hq'
        · omega
        · rw [hq]; exact far_comm.1 (hMa q' hq')
        · rw [hq']; exact hMa q hq
        · exact hM q hq q' hq' (fun e => by rw [e] at hqq'; exact lt_irrefl _ hqq'))
      ((M.card + 2) * L) (fun θ hθ => by
        rw [Fintype.mem_piFinset] at hθ
        refine (size_le L S hS _ θ fun q => hSAPk q (hθ q)).trans ?_
        rw [hcarda]; exact Nat.mul_le_mul_right _ (by omega)) hm
    refine this.trans (mul_le_mul_of_nonneg_left ?_
      (by linarith [one_le_Rat m ((M.card + 2) * L)]))
    have e : ∏ q : (insert a M : Finset ℕ), ∑ θ ∈ SA q, wt θ =
        ∏ q : (insert a M : Finset ℕ),
          (if (q : ℕ) = a then ∑ θ ∈ DP S a b, wt θ else qS S) := by
      refine prod_congr rfl fun q _ => ?_
      simp only [hSA]; split_ifs <;> rfl
    rw [e, prod_insert_special M a haM]
    exact mul_le_mul_of_nonneg_right (hB a b hab)
      (pow_nonneg (qS_nonneg S) _)
  have hNb : (((trees m).filter fun t => fr t (insert b M) ∈ Fintype.piFinset SB).card : ℝ) /
      catalan m ≤ Rat m ((M.card + 2) * L) * (B * qS S ^ M.card) := by
    have hSBPk : ∀ q, SB q ⊆ S := fun q => by
      simp only [hSB]; split_ifs
      · exact DP_subset S b a
      · exact subset_rfl
    have := prob_fr_le m (insert b M) SB (Fintype.piFinset SB) subset_rfl (fun θ hθ => by
        rw [Fintype.mem_piFinset] at hθ
        refine good_of m L S hS _ θ (fun q => hSBPk q (hθ q))
          (fun q hq => hpos q (by rcases mem_insert.1 hq with h | h
                                  · rw [h]; exact mem_insert_of_mem (mem_insert_self b M)
                                  · exact mem_insert_of_mem (mem_insert_of_mem h)))
          fun q q' hqq' => Or.inl ?_
        rcases mem_insert.1 q.2 with hq | hq <;> rcases mem_insert.1 q'.2 with hq' | hq'
        · omega
        · rw [hq]; exact far_comm.1 (hMb q' hq')
        · rw [hq']; exact hMb q hq
        · exact hM q hq q' hq' (fun e => by rw [e] at hqq'; exact lt_irrefl _ hqq'))
      ((M.card + 2) * L) (fun θ hθ => by
        rw [Fintype.mem_piFinset] at hθ
        refine (size_le L S hS _ θ fun q => hSBPk q (hθ q)).trans ?_
        rw [hcardb]; exact Nat.mul_le_mul_right _ (by omega)) hm
    refine this.trans (mul_le_mul_of_nonneg_left ?_
      (by linarith [one_le_Rat m ((M.card + 2) * L)]))
    have e : ∏ q : (insert b M : Finset ℕ), ∑ θ ∈ SB q, wt θ =
        ∏ q : (insert b M : Finset ℕ),
          (if (q : ℕ) = b then ∑ θ ∈ DP S b a, wt θ else qS S) := by
      refine prod_congr rfl fun q _ => ?_
      simp only [hSB]; split_ifs <;> rfl
    rw [e, prod_insert_special M b hbM]
    exact mul_le_mul_of_nonneg_right (hB b a (Ne.symm hab))
      (pow_nonneg (qS_nonneg S) _)
  have hc : (0 : ℝ) < catalan m := by exact_mod_cast catalan_pos' m
  have hcard := card_le_card hcover
  have hu : (((trees m).filter fun t => fr t P2 ∈ TD) ∪
        ((trees m).filter fun t => fr t (insert a M) ∈ Fintype.piFinset SA) ∪
        ((trees m).filter fun t => fr t (insert b M) ∈ Fintype.piFinset SB)).card ≤
      ((trees m).filter fun t => fr t P2 ∈ TD).card +
        ((trees m).filter fun t => fr t (insert a M) ∈ Fintype.piFinset SA).card +
        ((trees m).filter fun t => fr t (insert b M) ∈ Fintype.piFinset SB).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have h1 : (((trees m).filter fun t => (∀ p ∈ M, Ev S p t) ∧ Ev S a t ∧ Ev S b t).card : ℝ)
      / catalan m ≤ (((trees m).filter fun t => fr t P2 ∈ TD).card : ℝ) / catalan m +
        (((trees m).filter fun t => fr t (insert a M) ∈ Fintype.piFinset SA).card : ℝ) / catalan m +
        (((trees m).filter fun t => fr t (insert b M) ∈ Fintype.piFinset SB).card : ℝ) / catalan m := by
    rw [← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hc.le
    exact_mod_cast hcard.trans hu
  refine h1.trans ?_
  have := add_le_add (add_le_add hD hNa) hNb
  refine this.trans (le_of_eq ?_)
  ring


end GW.Gen
