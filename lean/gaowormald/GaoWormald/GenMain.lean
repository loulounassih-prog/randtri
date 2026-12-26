import GaoWormald.GenTarget
import GaoWormald.Main

/-!
# The master inequality for a bounded target

`NoMark G t`: no vertex of the triangulation coded by `t` is marked by `G` (vertex `1` has the pair
`(0, deg 1)`, the last vertex `(deg, 0)`, the vertex `p + 2` the pair `rootPair (fringeAt t p)`).

`masterG`: an explicit bound on `|P_m(NoMark G) - (1 - qG G K)^(m + 2)|`, for a target bounded by
`k ≤ x + y ≤ K`. The steps are those of `Poisson.lean` and `Main.lean`, with the set of local marked
pockets `PkG G L`.
-/

open Finset

namespace GW.Gen

/-- No vertex is marked by the target `G`. -/
def NoMark (G : ℕ × ℕ → Bool) (t : BT) : Prop :=
  G (0, leftSpine t - 1) = false ∧ G (rightSpine t - 1, 0) = false ∧
    ∀ p < t.numNodes, G (rootPair (fringeAt t p)) = false

instance (G : ℕ × ℕ → Bool) : DecidablePred (NoMark G) := fun t => by
  unfold NoMark; infer_instance

/-- **Step A** for a bounded target. -/
lemma stepAG (m k K L : ℕ) (G : ℕ × ℕ → Bool) (hG : Bounded G k K) (hk : 1 ≤ k) (hL : 1 ≤ L)
    (hm : 1 ≤ m) :
    |Pr m (NoMark G) - Pr m (fun t => ∀ p ∈ Ipos m L, ¬ Ev (PkG G L) p t)| ≤
      2 * Sk k + 2 * L * Mk k +
        (6 * (m + 1) * (Ck k * (4 / Real.sqrt (3 * (L - 1 : ℕ) + 1))) +
          32 * Ck k * Real.sqrt (m + 1)) := by
  have h1 : Pr m (NoMark G) ≤ Pr m (fun t => ∀ p ∈ Ipos m L, ¬ Ev (PkG G L) p t) := by
    refine Pr_mono m fun t ht h p hp hev => ?_
    have hp' := mem_Ipos.1 hp
    have h3 := h.2.2 p (by rw [mem_trees.1 ht]; omega)
    have hmk := (mem_treesE.1 hev).2
    rw [mkG, h3] at hmk
    exact Bool.false_ne_true hmk
  have h2 : Pr m (fun t => ∀ p ∈ Ipos m L, ¬ Ev (PkG G L) p t) ≤ Pr m (NoMark G) +
      (2 * Sk k + 2 * L * Mk k + (6 * (m + 1) * (Ck k * (4 / Real.sqrt (3 * (L - 1 : ℕ) + 1))) +
        32 * Ck k * Real.sqrt (m + 1))) := by
    refine (Pr_le_add m _ (NoMark G)).trans (add_le_add le_rfl ?_)
    have hcov : ∀ t ∈ trees m, ((∀ p ∈ Ipos m L, ¬ Ev (PkG G L) p t) ∧ ¬ NoMark G t) →
        ((k + 1 ≤ leftSpine t ∨ k + 1 ≤ rightSpine t) ∨
          (∃ p ∈ range m \ Ipos m L, mk k (fringeAt t p))) ∨
          ∃ p ∈ range m, mk k (fringeAt t p) ∧ L < (fringeAt t p).numNodes := by
      intro t ht ⟨hE, hnm⟩
      have htm := mem_trees.1 ht
      by_cases hl : G (0, leftSpine t - 1) = true
      · have := hG _ _ hl
        left; left; left; omega
      by_cases hr : G (rightSpine t - 1, 0) = true
      · have := hG _ _ hr
        left; left; right; omega
      have : ∃ p < m, G (rootPair (fringeAt t p)) = true := by
        by_contra hc
        simp only [not_exists, not_and, Bool.not_eq_true] at hc hl hr
        exact hnm ⟨hl, hr, fun p hp => hc p (by omega)⟩
      obtain ⟨p, hpm, hp⟩ := this
      have hmk : mk k (fringeAt t p) := mkG_mk hG hp
      by_cases hpI : p ∈ Ipos m L
      · right
        refine ⟨p, mem_range.2 hpm, hmk, ?_⟩
        by_contra hloc
        exact hE p hpI (mem_treesE.2 ⟨not_lt.1 hloc, hp⟩)
      · left; right; exact ⟨p, mem_sdiff.2 ⟨mem_range.2 hpm, hpI⟩, hmk⟩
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

/-- All error terms together. -/
noncomputable def errG (m k K L R T : ℕ) (G : ℕ × ℕ → Bool) : ℝ :=
  (2 * Sk k + 2 * L * Mk k +
      (6 * (m + 1) * (Ck k * (4 / Real.sqrt (3 * (L - 1 : ℕ) + 1))) +
        32 * Ck k * Real.sqrt (m + 1))) +
    (Ipos m L).card * (4 * L) * (Rat m (2 * L) * (qS (PkG G L) ^ 2 + 2 * Bk k)) +
    errC m (PkG G L) (Bk k) L R +
    ((Ipos m L).card * (qG G K * (K / Real.sqrt (3 * T + 1))) + (2 * L + 2) * qG G K)

/-- **The master inequality** for a target bounded by `k ≤ x + y ≤ K`. -/
theorem masterG (m k K L R T : ℕ) (G : ℕ × ℕ → Bool) (hG : Bounded G k K) (hk : 1 ≤ k)
    (hL : 1 ≤ L) (hm1 : 1 ≤ m) (hmR : (2 * R + 3) * L ≤ m) (hKT : (K + 1) * (T + 1) ≤ L) :
    |Pr m (NoMark G) - (1 - qG G K) ^ (m + 2)| ≤ errG m k K L R T G := by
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
  have hA := stepAG m k K L G hG hk hL hm1
  have hBs := stepB m L S hS (Bk k) hB0 hB h2L
  have hC := stepC m L S hS (Bk k) hB0 hB (hxy.trans hy1) R hmR
  set N := (Ipos m L).card
  set x := qS S
  set y := qG G K
  have hNval : N = m - 2 * L := card_Ipos m L h2L
  have hNm : N ≤ m + 2 := by omega
  have hE1 : |(1 - x) ^ N - (1 - y) ^ N| ≤ N * (y * (K / Real.sqrt (3 * T + 1))) := by
    refine (abs_pow_sub_pow_le (by linarith) (by linarith) (by linarith) (by linarith) N).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_of_nonneg (by linarith)]
    nlinarith
  have hE2 : |(1 - y) ^ N - (1 - y) ^ (m + 2)| ≤ (2 * L + 2) * y := by
    have e : (1 - y) ^ (m + 2) = (1 - y) ^ N * (1 - y) ^ (m + 2 - N) := by
      rw [← pow_add, Nat.add_sub_cancel' hNm]
    rw [e]
    have h1 : (1 - y) ^ (m + 2 - N) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h2 := one_sub_pow_ge hy0 hy1 (m + 2 - N)
    have h3 : (0 : ℝ) ≤ (1 - y) ^ N := pow_nonneg (by linarith) N
    have h4 : (1 - y) ^ N ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hcast : ((m + 2 - N : ℕ) : ℝ) ≤ 2 * L + 2 := by
      have : m + 2 - N = 2 * L + 2 := by omega
      rw [this]; push_cast; rfl
    rw [abs_le]
    constructor
    · nlinarith
    · have : (1 - y) ^ N - (1 - y) ^ N * (1 - y) ^ (m + 2 - N) ≤
          ((m + 2 - N : ℕ) : ℝ) * y := by nlinarith
      nlinarith
  unfold errG
  calc |Pr m (NoMark G) - (1 - y) ^ (m + 2)|
      ≤ |Pr m (NoMark G) - Pr m (fun t => ∀ p ∈ Ipos m L, ¬ Ev S p t)| +
        |Pr m (fun t => ∀ p ∈ Ipos m L, ¬ Ev S p t) -
          Pr m (fun t => ∀ p ∈ Ipos m L, ¬ Ev' S L (Ipos m L) p t)| +
        |Pr m (fun t => ∀ p ∈ Ipos m L, ¬ Ev' S L (Ipos m L) p t) - (1 - x) ^ N| +
        (|(1 - x) ^ N - (1 - y) ^ N| + |(1 - y) ^ N - (1 - y) ^ (m + 2)|) := by
        have := abs_sub_le (Pr m (NoMark G))
          (Pr m (fun t => ∀ p ∈ Ipos m L, ¬ Ev S p t)) ((1 - y) ^ (m + 2))
        have := abs_sub_le (Pr m (fun t => ∀ p ∈ Ipos m L, ¬ Ev S p t))
          (Pr m (fun t => ∀ p ∈ Ipos m L, ¬ Ev' S L (Ipos m L) p t)) ((1 - y) ^ (m + 2))
        have := abs_sub_le (Pr m (fun t => ∀ p ∈ Ipos m L, ¬ Ev' S L (Ipos m L) p t))
          ((1 - x) ^ N) ((1 - y) ^ (m + 2))
        have := abs_sub_le ((1 - x) ^ N) ((1 - y) ^ N) ((1 - y) ^ (m + 2))
        linarith
    _ ≤ _ := add_le_add (add_le_add (add_le_add hA hBs) hC) (add_le_add hE1 hE2)

end GW.Gen
