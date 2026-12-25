import GaoWormald.Nested

/-!
# Cutting out several pockets at once

* `card_fr_mem`: the trees whose tuple of fringe subtrees at the positions of `P` lies in a set `T`
  of admissible tuples, counted exactly (Lemma 3.2 (i));
* `prob_fr_le`, `prob_fr_ge`: the corresponding probabilities lie between `Π_q w(S q)` and
  `Rat m S · Π_q w(S q)`, with `Rat m S → 1` when `S = o(m)`;
* the local marked pockets `Pk k L` and their weight `qL k L`;
* separated families of local marked vertices (Step 2 of the paper) and a separated family plus
  one close pair (Step 3, in the only form we need).
-/

open Finset

namespace GW

/-! ## Tuples of fringe subtrees -/

/-- The tuple of fringe subtrees at the positions of `P`. -/
def fr (t : BT) (P : Finset ℕ) : P → BT := fun q => fringeAt t q

/-- Tuples of pockets that can be cut out simultaneously from a tree with `m` nodes. -/
def Good (m : ℕ) (P : Finset ℕ) (θ : P → BT) : Prop :=
  (∀ q : P, θ q = .node () (lc (θ q)) (rc (θ q)) ∧ (lc (θ q)).numNodes ≤ q ∧
      (q : ℕ) + (rc (θ q)).numNodes < m) ∧
    ∀ q q' : P, (q : ℕ) < q' → (q : ℕ) + (rc (θ q)).numNodes + 1 < q' - (lc (θ q')).numNodes

lemma card_fr_eq (m : ℕ) (P : Finset ℕ) (θ : P → BT) (hθ : Good m P θ) :
    ((trees m).filter fun t => fr t P = θ).card = catalan (m - ∑ q, (θ q).numNodes) := by
  classical
  set A : ℕ → BT := fun q => if h : q ∈ P then lc (θ ⟨q, h⟩) else .nil with hA
  set B : ℕ → BT := fun q => if h : q ∈ P then rc (θ ⟨q, h⟩) else .nil with hB
  have hAq : ∀ q : P, A q = lc (θ q) := fun q => by simp [hA, q.2]
  have hBq : ∀ q : P, B q = rc (θ q) := fun q => by simp [hB, q.2]
  have heq : ((trees m).filter fun t => fr t P = θ) =
      (trees m).filter fun t => ∀ q ∈ P, fringeAt t q = .node () (A q) (B q) := by
    refine filter_congr fun t _ => ?_
    constructor
    · intro h q hq
      have := congrFun h ⟨q, hq⟩
      simp only [fr] at this
      rw [this, (hθ.1 ⟨q, hq⟩).1, hAq ⟨q, hq⟩, hBq ⟨q, hq⟩]
    · intro h
      funext q
      simp only [fr]
      rw [h q q.2, hAq q, hBq q, ← (hθ.1 q).1]
  rw [heq, card_fringeAt_family]
  · congr 2
    rw [← Finset.sum_coe_sort P]
    refine sum_congr rfl fun q _ => ?_
    rw [hAq q, hBq q]
    conv_rhs => rw [(hθ.1 q).1]
    simp [pocketSize]
  · intro q hq; rw [hAq ⟨q, hq⟩]; exact (hθ.1 ⟨q, hq⟩).2.1
  · intro q hq; rw [hBq ⟨q, hq⟩]; exact (hθ.1 ⟨q, hq⟩).2.2
  · intro q hq q' hq' h
    rw [hBq ⟨q, hq⟩, hAq ⟨q', hq'⟩]
    exact hθ.2 ⟨q, hq⟩ ⟨q', hq'⟩ h

lemma card_fr_mem (m : ℕ) (P : Finset ℕ) (T : Finset (P → BT)) (hT : ∀ θ ∈ T, Good m P θ) :
    ((trees m).filter fun t => fr t P ∈ T).card =
      ∑ θ ∈ T, catalan (m - ∑ q, (θ q).numNodes) := by
  classical
  have H : ∀ t ∈ (trees m).filter (fun t => fr t P ∈ T), fr t P ∈ T :=
    fun t ht => (mem_filter.1 ht).2
  rw [card_eq_sum_card_fiberwise H]
  refine sum_congr rfl fun θ hθ => ?_
  rw [filter_filter, ← card_fr_eq m P θ (hT θ hθ)]
  congr 1
  exact filter_congr fun t _ => ⟨fun h => h.2, fun h => ⟨h ▸ hθ, h⟩⟩

/-! ## The ratio `ζ (m - s) / ζ m` -/

/-- `Rat m S = (1 + 3 / (2 (m - S) + 1))^S`, an upper bound for `ζ (m - s) / ζ m`, `s ≤ S`. -/
noncomputable def Rat (m S : ℕ) : ℝ := (1 + 3 / (2 * ((m - S : ℕ) : ℝ) + 1)) ^ S

lemma one_le_Rat (m S : ℕ) : 1 ≤ Rat m S := by
  have : (0 : ℝ) ≤ 3 / (2 * ((m - S : ℕ) : ℝ) + 1) := by positivity
  unfold Rat; exact one_le_pow₀ (by linarith)

lemma ζ_sub_le_Rat (m s S : ℕ) (hs : s ≤ S) (hS : S ≤ m) : ζ (m - s) ≤ Rat m S * ζ m := by
  have h1 := ζ_le_mul_ζ_add (m - s) s
  rw [Nat.sub_add_cancel (hs.trans hS)] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (ζ_pos m).le)
  unfold Rat
  have hb : 3 / (2 * ((m - s : ℕ) : ℝ) + 1) ≤ 3 / (2 * ((m - S : ℕ) : ℝ) + 1) := by
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    have : ((m - S : ℕ) : ℝ) ≤ ((m - s : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le_sub_left hs m
    linarith
  have h0 : (0 : ℝ) ≤ 3 / (2 * ((m - s : ℕ) : ℝ) + 1) := by positivity
  calc (1 + 3 / (2 * ((m - s : ℕ) : ℝ) + 1)) ^ s ≤ (1 + 3 / (2 * ((m - S : ℕ) : ℝ) + 1)) ^ s :=
        pow_le_pow_left₀ (by linarith) (by linarith) s
    _ ≤ (1 + 3 / (2 * ((m - S : ℕ) : ℝ) + 1)) ^ S :=
        pow_le_pow_right₀ (by linarith) hs

/-! ## Probabilities of tuple events -/

lemma prob_fr_eq (m : ℕ) (P : Finset ℕ) (T : Finset (P → BT)) (hT : ∀ θ ∈ T, Good m P θ)
    (hsize : ∀ θ ∈ T, ∑ q, (θ q).numNodes ≤ m) :
    (((trees m).filter fun t => fr t P ∈ T).card : ℝ) / catalan m =
      ∑ θ ∈ T, (∏ q, wt (θ q)) * (ζ (m - ∑ q, (θ q).numNodes) / ζ m) := by
  rw [card_fr_mem m P T hT]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun θ hθ => ?_
  rw [catalan_ratio m _ (hsize θ hθ)]
  congr 1
  simp only [wt]
  rw [prod_pow_eq_pow_sum]

lemma prob_fr_le (m : ℕ) (P : Finset ℕ) (S : P → Finset BT) (T : Finset (P → BT))
    (hTS : T ⊆ Fintype.piFinset S) (hT : ∀ θ ∈ T, Good m P θ)
    (Smax : ℕ) (hsize : ∀ θ ∈ T, ∑ q, (θ q).numNodes ≤ Smax) (hSm : Smax ≤ m) :
    (((trees m).filter fun t => fr t P ∈ T).card : ℝ) / catalan m ≤
      Rat m Smax * ∏ q, ∑ θ ∈ S q, wt θ := by
  rw [prob_fr_eq m P T hT fun θ hθ => (hsize θ hθ).trans hSm, prod_univ_sum, mul_sum]
  have hR := one_le_Rat m Smax
  calc ∑ θ ∈ T, (∏ q, wt (θ q)) * (ζ (m - ∑ q, (θ q).numNodes) / ζ m)
      ≤ ∑ θ ∈ T, Rat m Smax * ∏ q, wt (θ q) := by
        refine sum_le_sum fun θ hθ => ?_
        have h1 := ζ_sub_le_Rat m _ Smax (hsize θ hθ) hSm
        have hz := ζ_pos m
        have hp : 0 ≤ ∏ q, wt (θ q) := prod_nonneg fun q _ => (wt_pos _).le
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ hp
        rw [div_le_iff₀ hz]; exact h1
    _ ≤ ∑ θ ∈ Fintype.piFinset S, Rat m Smax * ∏ q, wt (θ q) :=
        sum_le_sum_of_subset_of_nonneg hTS fun θ _ _ =>
          mul_nonneg (by linarith) (prod_nonneg fun q _ => (wt_pos _).le)

lemma prob_fr_ge (m : ℕ) (P : Finset ℕ) (S : P → Finset BT)
    (hT : ∀ θ ∈ Fintype.piFinset S, Good m P θ)
    (hsize : ∀ θ ∈ Fintype.piFinset S, ∑ q, (θ q).numNodes ≤ m) :
    ∏ q, ∑ θ ∈ S q, wt θ ≤
      (((trees m).filter fun t => fr t P ∈ Fintype.piFinset S).card : ℝ) / catalan m := by
  rw [prob_fr_eq m P _ hT hsize, prod_univ_sum]
  refine sum_le_sum fun θ hθ => ?_
  have hz := ζ_pos m
  have h1 : 1 ≤ ζ (m - ∑ q, (θ q).numNodes) / ζ m := by
    rw [le_div_iff₀ hz, one_mul]; exact ζ_antitone (Nat.sub_le _ _)
  have hp : 0 ≤ ∏ q, wt (θ q) := prod_nonneg fun q _ => (wt_pos _).le
  nlinarith

/-! ## Local marked pockets -/

/-- The local marked pockets: marked, with at most `L` nodes. -/
abbrev Pk (k L : ℕ) : Finset BT := treesE (mk k) L

lemma mem_Pk {k L : ℕ} {θ : BT} : θ ∈ Pk k L ↔ θ.numNodes ≤ L ∧ mk k θ := mem_treesE

lemma Pk_shape {k L : ℕ} (hk : 1 ≤ k) {θ : BT} (h : θ ∈ Pk k L) :
    θ = .node () (lc θ) (rc θ) ∧ (lc θ).numNodes + (rc θ).numNodes + 1 ≤ L := by
  rw [mem_Pk] at h
  cases θ with
  | nil => exact absurd h.2 (not_mk_nil hk)
  | node u A B => cases u; exact ⟨rfl, by simpa using h.1⟩

lemma Pk_subset_treesLt (k L : ℕ) : Pk k L ⊆ treesLt (L + 1) := fun θ h => by
  rw [mem_Pk] at h; rw [mem_treesLt]; omega

/-- The weight of the local marked pockets. -/
noncomputable def qL (k L : ℕ) : ℝ := ∑ θ ∈ Pk k L, wt θ

lemma qL_eq (k L : ℕ) : qL k L = ∑ j ∈ range (L + 1), mu k j := by
  rw [qL, sum_treesE]
  exact sum_congr rfl fun j _ => by rw [mu, sum_filter]

lemma qL_nonneg (k L : ℕ) : 0 ≤ qL k L := sum_nonneg fun θ _ => (wt_pos θ).le

lemma qL_le (k L : ℕ) (hk : 1 ≤ k) : qL k L ≤ q k := by rw [qL_eq]; exact sum_mu_le k L hk

/-- The vertex `p + 2` is marked and local. -/
abbrev Ev (k L p : ℕ) (t : BT) : Prop := fringeAt t p ∈ Pk k L

/-- Two positions at distance more than `D`. -/
def far (D p q : ℕ) : Prop := p + D < q ∨ q + D < p

instance (D p q : ℕ) : Decidable (far D p q) := by unfold far; infer_instance

lemma far_comm {D p q : ℕ} : far D p q ↔ far D q p := by unfold far; tauto

lemma sep_of_far {k L : ℕ} (hk : 1 ≤ k) {q q' : ℕ} {θ θ' : BT} (hθ : θ ∈ Pk k L)
    (hθ' : θ' ∈ Pk k L) (h : q + 2 * L < q') :
    q + (rc θ).numNodes + 1 < q' - (lc θ').numNodes := by
  have h1 := (Pk_shape hk hθ).2
  have h2 := (Pk_shape hk hθ').2
  omega

lemma good_of (m k L : ℕ) (hk : 1 ≤ k) (P : Finset ℕ) (θ : P → BT)
    (hθ : ∀ q, θ q ∈ Pk k L) (hpos : ∀ q ∈ P, L ≤ q ∧ q + L < m)
    (hsep : ∀ q q' : P, (q : ℕ) < q' → far (2 * L) q q' ∨
      (q : ℕ) + (rc (θ q)).numNodes + 1 < q' - (lc (θ q')).numNodes) :
    Good m P θ := by
  refine ⟨fun q => ?_, fun q q' hqq' => ?_⟩
  · have h1 := Pk_shape hk (hθ q)
    have h2 := hpos q q.2
    exact ⟨h1.1, by omega, by omega⟩
  · rcases hsep q q' hqq' with h | h
    · rcases h with h | h
      · exact sep_of_far hk (hθ q) (hθ q') h
      · omega
    · exact h

lemma size_le (k L : ℕ) (hk : 1 ≤ k) (P : Finset ℕ) (θ : P → BT) (hθ : ∀ q, θ q ∈ Pk k L) :
    ∑ q, (θ q).numNodes ≤ P.card * L := by
  calc ∑ q, (θ q).numNodes ≤ ∑ _q : P, L := sum_le_sum fun q _ => (mem_Pk.1 (hθ q)).1
    _ = P.card * L := by rw [sum_const, card_univ, Fintype.card_coe, smul_eq_mul]

lemma prod_const_qL (k L : ℕ) (P : Finset ℕ) :
    ∏ _q : P, ∑ θ ∈ Pk k L, wt θ = qL k L ^ P.card := by
  rw [prod_const, card_univ, Fintype.card_coe, qL]

/-! ## Separated families (Step 2) -/

/-- Pairwise far positions. -/
def Sep (D : ℕ) (J : Finset ℕ) : Prop := ∀ p ∈ J, ∀ p' ∈ J, p ≠ p' → far D p p'

instance (D : ℕ) (J : Finset ℕ) : Decidable (Sep D J) := by unfold Sep; infer_instance

lemma ev_iff_fr (k L : ℕ) (J : Finset ℕ) (t : BT) :
    (∀ p ∈ J, Ev k L p t) ↔ fr t J ∈ Fintype.piFinset fun _ : J => Pk k L := by
  rw [Fintype.mem_piFinset]
  exact ⟨fun h q => h q q.2, fun h p hp => h ⟨p, hp⟩⟩

lemma good_sep (m k L : ℕ) (hk : 1 ≤ k) (J : Finset ℕ) (hJ : Sep (2 * L) J)
    (hpos : ∀ q ∈ J, L ≤ q ∧ q + L < m) (θ : J → BT) (hθ : ∀ q, θ q ∈ Pk k L) : Good m J θ :=
  good_of m k L hk J θ hθ hpos fun q q' h =>
    Or.inl (hJ q q.2 q' q'.2 (fun e => by rw [e] at h; exact lt_irrefl _ h))

/-- **Step 2.** A separated family of local marked vertices. -/
lemma prob_sep_le (m k L : ℕ) (hk : 1 ≤ k) (J : Finset ℕ) (hJ : Sep (2 * L) J)
    (hpos : ∀ q ∈ J, L ≤ q ∧ q + L < m) (hm : J.card * L ≤ m) :
    (((trees m).filter fun t => ∀ p ∈ J, Ev k L p t).card : ℝ) / catalan m ≤
      Rat m (J.card * L) * qL k L ^ J.card := by
  have := prob_fr_le m J (fun _ => Pk k L) (Fintype.piFinset fun _ => Pk k L) subset_rfl
    (fun θ hθ => good_sep m k L hk J hJ hpos θ (Fintype.mem_piFinset.1 hθ))
    (J.card * L) (fun θ hθ => size_le k L hk J θ (Fintype.mem_piFinset.1 hθ)) hm
  rw [prod_const_qL] at this
  simp only [ev_iff_fr]
  exact this

lemma prob_sep_ge (m k L : ℕ) (hk : 1 ≤ k) (J : Finset ℕ) (hJ : Sep (2 * L) J)
    (hpos : ∀ q ∈ J, L ≤ q ∧ q + L < m) (hm : J.card * L ≤ m) :
    qL k L ^ J.card ≤
      (((trees m).filter fun t => ∀ p ∈ J, Ev k L p t).card : ℝ) / catalan m := by
  have := prob_fr_ge m J (fun _ => Pk k L)
    (fun θ hθ => good_sep m k L hk J hJ hpos θ (Fintype.mem_piFinset.1 hθ))
    (fun θ hθ => (size_le k L hk J θ (Fintype.mem_piFinset.1 hθ)).trans hm)
  rw [prod_const_qL] at this
  simp only [ev_iff_fr]
  exact this

/-! ## Two close vertices (Step 3) -/

/-- The local marked pockets of `a` that contain `b`, where `b` is marked and local too. -/
def DP (k L a b : ℕ) : Finset BT :=
  (Pk k L).filter fun θ => a ≤ b + (lc θ).numNodes ∧ b ≤ a + (rc θ).numNodes ∧
    fringeAt θ (b + (lc θ).numNodes - a) ∈ Pk k L

lemma DP_subset (k L a b : ℕ) : DP k L a b ⊆ Pk k L := filter_subset _ _

/-- **Lemma 3.4** in the form used: such pockets weigh at most `Bk k`. -/
lemma sum_DP_le (k L a b : ℕ) (hk : 1 ≤ k) (hab : a ≠ b) : ∑ θ ∈ DP k L a b, wt θ ≤ Bk k := by
  rw [DP, sum_filter]
  rcases lt_or_gt_of_ne hab with h | h
  · refine le_trans ?_ (sum_DPB_le k L (b - a) hk (by omega))
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (Pk_subset_treesLt k L)
      fun θ _ _ => ite_wt_nonneg _ θ)
    refine sum_le_sum fun θ hθ => ?_
    by_cases hc : a ≤ b + (lc θ).numNodes ∧ b ≤ a + (rc θ).numNodes ∧
        fringeAt θ (b + (lc θ).numNodes - a) ∈ Pk k L
    · rw [if_pos hc]
      obtain ⟨A, B, rfl⟩ : ∃ A B, θ = .node () A B := ⟨_, _, (Pk_shape hk hθ).1⟩
      have hmk := (mem_Pk.1 hθ).2
      simp only [lc_node, rc_node] at hc
      have h2 := (mem_Pk.1 hc.2.2).2
      rw [fringeAt_node_gt (show A.numNodes < b + A.numNodes - a by omega),
        show b + A.numNodes - a - A.numNodes - 1 = b - a - 1 by omega] at h2
      have hcond : mk k (.node () A B) ∧ b - a ≤ (rc (.node () A B)).numNodes ∧
          mk k (fringeAt (rc (.node () A B)) (b - a - 1)) :=
        ⟨hmk, by simp only [rc_node]; omega, by simp only [rc_node]; exact h2⟩
      rw [if_pos hcond]
    · rw [if_neg hc]; exact ite_wt_nonneg _ θ
  · refine le_trans ?_ (sum_DPA_le k L (a - b) hk (by omega))
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (Pk_subset_treesLt k L)
      fun θ _ _ => ite_wt_nonneg _ θ)
    refine sum_le_sum fun θ hθ => ?_
    by_cases hc : a ≤ b + (lc θ).numNodes ∧ b ≤ a + (rc θ).numNodes ∧
        fringeAt θ (b + (lc θ).numNodes - a) ∈ Pk k L
    · rw [if_pos hc]
      obtain ⟨A, B, rfl⟩ : ∃ A B, θ = .node () A B := ⟨_, _, (Pk_shape hk hθ).1⟩
      have hmk := (mem_Pk.1 hθ).2
      simp only [lc_node, rc_node] at hc
      have h2 := (mem_Pk.1 hc.2.2).2
      rw [fringeAt_node_lt (show b + A.numNodes - a < A.numNodes by omega),
        show b + A.numNodes - a = A.numNodes - (a - b) by omega] at h2
      have hcond : mk k (.node () A B) ∧ a - b ≤ (lc (.node () A B)).numNodes ∧
          mk k (fringeAt (lc (.node () A B)) ((lc (.node () A B)).numNodes - (a - b))) :=
        ⟨hmk, by simp only [lc_node]; omega, by simp only [lc_node]; exact h2⟩
      rw [if_pos hcond]
    · rw [if_neg hc]; exact ite_wt_nonneg _ θ

/-- `Π_{q ∈ insert a M}` of a factor that is special at `a`. -/
lemma prod_insert_special (M : Finset ℕ) (a : ℕ) (haM : a ∉ M) (x y : ℝ) :
    ∏ q : (insert a M : Finset ℕ), (if (q : ℕ) = a then x else y) = x * y ^ M.card := by
  rw [Finset.prod_coe_sort (insert a M) (fun q => if q = a then x else y), prod_insert haM,
    if_pos rfl]
  congr 1
  rw [prod_congr rfl fun q hq => if_neg (by rintro rfl; exact haM hq), prod_const]

/-- **Step 3.** A separated family plus one close pair. -/
lemma prob_pair_le (m k L : ℕ) (hk : 1 ≤ k) (M : Finset ℕ) (a b : ℕ) (hab : a ≠ b)
    (hM : Sep (2 * L) M) (hMa : ∀ p ∈ M, far (2 * L) p a) (hMb : ∀ p ∈ M, far (2 * L) p b)
    (hpos : ∀ q ∈ insert a (insert b M), L ≤ q ∧ q + L < m) (hm : (M.card + 2) * L ≤ m) :
    (((trees m).filter fun t => (∀ p ∈ M, Ev k L p t) ∧ Ev k L a t ∧ Ev k L b t).card : ℝ) /
      catalan m ≤ Rat m ((M.card + 2) * L) * qL k L ^ M.card * (qL k L ^ 2 + 2 * Bk k) := by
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
  set TD : Finset (P2 → BT) := (Fintype.piFinset fun _ : P2 => Pk k L).filter fun θ =>
    a + (rc (θ ⟨a, ha2⟩)).numNodes + 1 < b - (lc (θ ⟨b, hb2⟩)).numNodes ∨
      b + (rc (θ ⟨b, hb2⟩)).numNodes + 1 < a - (lc (θ ⟨a, ha2⟩)).numNodes with hTD
  set SA : ↥(insert a M) → Finset BT :=
    fun q => if (q : ℕ) = a then DP k L a b else Pk k L with hSA
  set SB : ↥(insert b M) → Finset BT :=
    fun q => if (q : ℕ) = b then DP k L b a else Pk k L with hSB
  -- the three events cover the pair event
  have hcover : ((trees m).filter fun t => (∀ p ∈ M, Ev k L p t) ∧ Ev k L a t ∧ Ev k L b t) ⊆
      ((trees m).filter fun t => fr t P2 ∈ TD) ∪
        ((trees m).filter fun t => fr t (insert a M) ∈ Fintype.piFinset SA) ∪
        ((trees m).filter fun t => fr t (insert b M) ∈ Fintype.piFinset SB) := by
    intro t ht
    rw [mem_filter] at ht
    obtain ⟨htm, hMev, hae, hbe⟩ := ht
    have hA := (Pk_shape hk hae).1
    have hC := (Pk_shape hk hbe).1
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
  have hsizeP2 : ∀ θ : P2 → BT, (∀ q, θ q ∈ Pk k L) → ∑ q, (θ q).numNodes ≤ (M.card + 2) * L :=
    fun θ hθ => (size_le k L hk P2 θ hθ).trans (by rw [hcard2])
  have hD : (((trees m).filter fun t => fr t P2 ∈ TD).card : ℝ) / catalan m ≤
      Rat m ((M.card + 2) * L) * qL k L ^ (M.card + 2) := by
    have := prob_fr_le m P2 (fun _ => Pk k L) TD (filter_subset _ _) (fun θ hθ => by
        rw [mem_filter, Fintype.mem_piFinset] at hθ
        refine good_of m k L hk P2 θ hθ.1 hpos fun q q' hqq' => ?_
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
    rwa [prod_const_qL, hcard2] at this
  have hNa : (((trees m).filter fun t => fr t (insert a M) ∈ Fintype.piFinset SA).card : ℝ) /
      catalan m ≤ Rat m ((M.card + 2) * L) * (Bk k * qL k L ^ M.card) := by
    have hSAPk : ∀ q, SA q ⊆ Pk k L := fun q => by
      simp only [hSA]; split_ifs
      · exact DP_subset k L a b
      · exact subset_rfl
    have := prob_fr_le m (insert a M) SA (Fintype.piFinset SA) subset_rfl (fun θ hθ => by
        rw [Fintype.mem_piFinset] at hθ
        refine good_of m k L hk _ θ (fun q => hSAPk q (hθ q))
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
        refine (size_le k L hk _ θ fun q => hSAPk q (hθ q)).trans ?_
        rw [hcarda]; exact Nat.mul_le_mul_right _ (by omega)) hm
    refine this.trans (mul_le_mul_of_nonneg_left ?_
      (by linarith [one_le_Rat m ((M.card + 2) * L)]))
    have e : ∏ q : (insert a M : Finset ℕ), ∑ θ ∈ SA q, wt θ =
        ∏ q : (insert a M : Finset ℕ),
          (if (q : ℕ) = a then ∑ θ ∈ DP k L a b, wt θ else qL k L) := by
      refine prod_congr rfl fun q _ => ?_
      simp only [hSA]; split_ifs <;> rfl
    rw [e, prod_insert_special M a haM]
    exact mul_le_mul_of_nonneg_right (sum_DP_le k L a b hk hab)
      (pow_nonneg (qL_nonneg k L) _)
  have hNb : (((trees m).filter fun t => fr t (insert b M) ∈ Fintype.piFinset SB).card : ℝ) /
      catalan m ≤ Rat m ((M.card + 2) * L) * (Bk k * qL k L ^ M.card) := by
    have hSBPk : ∀ q, SB q ⊆ Pk k L := fun q => by
      simp only [hSB]; split_ifs
      · exact DP_subset k L b a
      · exact subset_rfl
    have := prob_fr_le m (insert b M) SB (Fintype.piFinset SB) subset_rfl (fun θ hθ => by
        rw [Fintype.mem_piFinset] at hθ
        refine good_of m k L hk _ θ (fun q => hSBPk q (hθ q))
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
        refine (size_le k L hk _ θ fun q => hSBPk q (hθ q)).trans ?_
        rw [hcardb]; exact Nat.mul_le_mul_right _ (by omega)) hm
    refine this.trans (mul_le_mul_of_nonneg_left ?_
      (by linarith [one_le_Rat m ((M.card + 2) * L)]))
    have e : ∏ q : (insert b M : Finset ℕ), ∑ θ ∈ SB q, wt θ =
        ∏ q : (insert b M : Finset ℕ),
          (if (q : ℕ) = b then ∑ θ ∈ DP k L b a, wt θ else qL k L) := by
      refine prod_congr rfl fun q _ => ?_
      simp only [hSB]; split_ifs <;> rfl
    rw [e, prod_insert_special M b hbM]
    exact mul_le_mul_of_nonneg_right (sum_DP_le k L b a hk (Ne.symm hab))
      (pow_nonneg (qL_nonneg k L) _)
  have hc : (0 : ℝ) < catalan m := by exact_mod_cast catalan_pos' m
  have hcard := card_le_card hcover
  have hu : (((trees m).filter fun t => fr t P2 ∈ TD) ∪
        ((trees m).filter fun t => fr t (insert a M) ∈ Fintype.piFinset SA) ∪
        ((trees m).filter fun t => fr t (insert b M) ∈ Fintype.piFinset SB)).card ≤
      ((trees m).filter fun t => fr t P2 ∈ TD).card +
        ((trees m).filter fun t => fr t (insert a M) ∈ Fintype.piFinset SA).card +
        ((trees m).filter fun t => fr t (insert b M) ∈ Fintype.piFinset SB).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have h1 : (((trees m).filter fun t => (∀ p ∈ M, Ev k L p t) ∧ Ev k L a t ∧ Ev k L b t).card : ℝ)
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

end GW
