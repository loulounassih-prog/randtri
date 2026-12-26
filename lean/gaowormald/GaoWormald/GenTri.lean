import GaoWormald.GenRare
import GaoWormald.Triangulation

/-!
# Rare vertices of a triangulation, for any common target

At a vertex `v` of a triangulation `D` of `[1, n]`, `degLo D v` counts the diagonals towards the
smaller vertices and `degHi D v` those towards the larger ones. Through the coding `t ↦ tri t 1`,
the pair at the vertex `1` is `(0, leftSpine t - 1)`, at the vertex `n` it is
`(rightSpine t - 1, 0)`, and at the vertex `p + 2` it is `rootPair (fringeAt t p)`.
-/

open Finset

namespace GW

/-! ## Counting the diagonals of a triangulation that satisfy a condition -/

/-- The number of diagonals of `D` that satisfy `f`. -/
def cnt (f : ℕ × ℕ → Prop) [DecidablePred f] (D : Finset (ℕ × ℕ)) : ℕ := (D.filter f).card

lemma cnt_union (f : ℕ × ℕ → Prop) [DecidablePred f] {A B : Finset (ℕ × ℕ)} (h : Disjoint A B) :
    cnt f (A ∪ B) = cnt f A + cnt f B := by
  unfold cnt
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h)]

lemma cnt_ite_singleton (f : ℕ × ℕ → Prop) [DecidablePred f] (P : Prop) [Decidable P] (e : ℕ × ℕ) :
    cnt f (if P then {e} else ∅) = if P ∧ f e then 1 else 0 := by
  unfold cnt
  split_ifs with h1 h2 h2
  · rw [filter_singleton, if_pos h2.2, card_singleton]
  · rw [filter_singleton, if_neg (fun h => h2 ⟨h1, h⟩), card_empty]
  · exact absurd h2.1 h1
  · simp

lemma cnt_eq_zero_of (f : ℕ × ℕ → Prop) [DecidablePred f] {D : Finset (ℕ × ℕ)}
    (h : ∀ e ∈ D, ¬ f e) : cnt f D = 0 := by
  unfold cnt
  rw [card_eq_zero, filter_eq_empty_iff]
  exact h

lemma cnt_tri_node (f : ℕ × ℕ → Prop) [DecidablePred f] (l r : BT) (a : ℕ) :
    cnt f (tri (.node () l r) a) =
      (if 1 ≤ l.numNodes ∧ f (a, a + l.numNodes + 1) then 1 else 0) +
      (if 1 ≤ r.numNodes ∧ f (a + l.numNodes + 1, a + l.numNodes + r.numNodes + 2) then 1 else 0) +
      cnt f (tri l a) + cnt f (tri r (a + l.numNodes + 1)) := by
  have hl := tri_diag l a
  have hr := tri_diag r (a + l.numNodes + 1)
  have d1 : Disjoint (if 1 ≤ l.numNodes then {(a, a + l.numNodes + 1)} else ∅)
      (if 1 ≤ r.numNodes then {(a + l.numNodes + 1, a + l.numNodes + r.numNodes + 2)}
        else (∅ : Finset (ℕ × ℕ))) := by
    split_ifs <;> simp [Prod.ext_iff] <;> omega
  have d2 : Disjoint ((if 1 ≤ l.numNodes then {(a, a + l.numNodes + 1)} else ∅) ∪
      (if 1 ≤ r.numNodes then {(a + l.numNodes + 1, a + l.numNodes + r.numNodes + 2)}
        else (∅ : Finset (ℕ × ℕ)))) (tri l a ∪ tri r (a + l.numNodes + 1)) := by
    rw [disjoint_left]
    intro e he he'
    rw [mem_union] at he he'
    rcases he with he | he <;> split_ifs at he <;> simp only [mem_singleton, notMem_empty] at he
    all_goals first
      | exact he
      | (subst he
         rcases he' with h | h
         · have := hl _ h; simp [IsDiag] at this <;> omega
         · have := hr _ h; simp [IsDiag] at this <;> omega)
  have d3 : Disjoint (tri l a) (tri r (a + l.numNodes + 1)) := by
    rw [disjoint_left]
    intro e he he'
    have := hl e he; have := hr e he'
    simp only [IsDiag] at *
    omega
  show cnt f (((if 1 ≤ l.numNodes then {(a, a + l.numNodes + 1)} else ∅) ∪
      (if 1 ≤ r.numNodes then {(a + l.numNodes + 1, a + l.numNodes + r.numNodes + 2)} else ∅)) ∪
      (tri l a ∪ tri r (a + l.numNodes + 1))) = _
  rw [cnt_union f d2, cnt_union f d1, cnt_union f d3, cnt_ite_singleton, cnt_ite_singleton]
  ring

/-! ## The two halves of the degree -/

/-- The number of diagonals from `v` to smaller vertices. -/
def degLo (D : Finset (ℕ × ℕ)) (v : ℕ) : ℕ := cnt (fun e => e.2 = v) D

/-- The number of diagonals from `v` to larger vertices. -/
def degHi (D : Finset (ℕ × ℕ)) (v : ℕ) : ℕ := cnt (fun e => e.1 = v) D

lemma degLo_tri_out (t : BT) (a w : ℕ) (h : w ≤ a + 1 ∨ a + t.numNodes + 1 < w) :
    degLo (tri t a) w = 0 :=
  cnt_eq_zero_of _ fun e he => by
    have := tri_diag t a e he; simp only [IsDiag] at this; omega

lemma degHi_tri_out (t : BT) (a w : ℕ) (h : w < a ∨ a + t.numNodes ≤ w) :
    degHi (tri t a) w = 0 :=
  cnt_eq_zero_of _ fun e he => by
    have := tri_diag t a e he; simp only [IsDiag] at this; omega

lemma degHi_tri_first (t : BT) (a : ℕ) : degHi (tri t a) a = leftSpine t - 1 := by
  induction t generalizing a with
  | nil => simp [tri, degHi, cnt]
  | node u l r ihl _ =>
    cases u
    unfold degHi at ihl ⊢
    rw [cnt_tri_node, ihl, leftSpine_node]
    have h0 : cnt (fun e : ℕ × ℕ => e.1 = a) (tri r (a + l.numNodes + 1)) = 0 :=
      degHi_tri_out r _ a (by omega)
    rw [h0]
    have := leftSpine_pos l
    dsimp only
    split_ifs <;> omega

lemma degLo_tri_last (t : BT) (a : ℕ) :
    degLo (tri t a) (a + t.numNodes + 1) = rightSpine t - 1 := by
  induction t generalizing a with
  | nil => simp [tri, degLo, cnt]
  | node u l r _ ihr =>
    cases u
    have e : (BinaryTree.node () l r).numNodes = l.numNodes + r.numNodes + 1 := rfl
    rw [e, show a + (l.numNodes + r.numNodes + 1) + 1 = a + l.numNodes + 1 + r.numNodes + 1 by ring]
    unfold degLo at ihr ⊢
    rw [cnt_tri_node, ihr, rightSpine_node]
    have h0 : cnt (fun e : ℕ × ℕ => e.2 = a + l.numNodes + 1 + r.numNodes + 1) (tri l a) = 0 :=
      degLo_tri_out l a _ (by omega)
    rw [h0]
    have := rightSpine_pos r
    dsimp only
    split_ifs <;> omega

lemma degLo_tri_first (t : BT) (a : ℕ) : degLo (tri t a) a = 0 :=
  degLo_tri_out t a a (by omega)

lemma degHi_tri_last (t : BT) (a : ℕ) : degHi (tri t a) (a + t.numNodes + 1) = 0 :=
  degHi_tri_out t a _ (by omega)

/-- The vertex `a + p + 1` carries the pair `rootPair (fringeAt t p)`. -/
lemma pair_tri_mid (t : BT) (a p : ℕ) (hp : p < t.numNodes) :
    (degLo (tri t a) (a + p + 1), degHi (tri t a) (a + p + 1)) = rootPair (fringeAt t p) := by
  induction t generalizing a p with
  | nil => simp at hp
  | node u l r ihl ihr =>
    cases u
    have hp' : p < l.numNodes + r.numNodes + 1 := hp
    unfold degLo degHi at ihl ihr ⊢
    rw [cnt_tri_node, cnt_tri_node]
    rcases lt_trichotomy p l.numNodes with h | rfl | h
    · rw [fringeAt_node_lt h, ← ihl a p h]
      have h1 : cnt (fun e : ℕ × ℕ => e.2 = a + p + 1) (tri r (a + l.numNodes + 1)) = 0 :=
        degLo_tri_out r _ _ (by omega)
      have h2 : cnt (fun e : ℕ × ℕ => e.1 = a + p + 1) (tri r (a + l.numNodes + 1)) = 0 :=
        degHi_tri_out r _ _ (by omega)
      rw [h1, h2]
      simp only [Prod.mk.injEq]
      constructor <;> (split_ifs <;> omega)
    · rw [fringeAt_node_eq]
      have h1 := degLo_tri_last l a
      have h2 := degLo_tri_first r (a + l.numNodes + 1)
      have h3 := degHi_tri_last l a
      have h4 := degHi_tri_first r (a + l.numNodes + 1)
      unfold degLo at h1 h2
      unfold degHi at h3 h4
      rw [h1, h2, h3, h4]
      have := rightSpine_pos l
      have := leftSpine_pos r
      simp only [rootPair, Prod.mk.injEq, and_true]
      constructor <;> (split_ifs <;> omega)
    · rw [fringeAt_node_gt h, ← ihr (a + l.numNodes + 1) (p - l.numNodes - 1) (by omega),
        show a + l.numNodes + 1 + (p - l.numNodes - 1) + 1 = a + p + 1 by omega]
      have h1 : cnt (fun e : ℕ × ℕ => e.2 = a + p + 1) (tri l a) = 0 :=
        degLo_tri_out l a _ (by omega)
      have h2 : cnt (fun e : ℕ × ℕ => e.1 = a + p + 1) (tri l a) = 0 :=
        degHi_tri_out l a _ (by omega)
      rw [h1, h2]
      simp only [Prod.mk.injEq]
      constructor <;> (split_ifs <;> omega)

/-- The pair `(D⁻, D⁺)` at the vertex `v`. -/
def pairTri (D : Finset (ℕ × ℕ)) (v : ℕ) : ℕ × ℕ := (degLo D v, degHi D v)

/-- No vertex of the triangulation `D` of `[1, n]` carries a pair of the target `G`. -/
def NoMarkTri (G : ℕ × ℕ → Bool) (n : ℕ) (D : Finset (ℕ × ℕ)) : Prop :=
  ∀ v ∈ Icc 1 n, G (pairTri D v) = false

instance (G : ℕ × ℕ → Bool) (n : ℕ) : DecidablePred (NoMarkTri G n) := fun D => by
  unfold NoMarkTri; infer_instance

lemma noMarkTri_iff (G : ℕ × ℕ → Bool) (t : BT) :
    NoMarkTri G (t.numNodes + 2) (tri t 1) ↔ Gen.NoMark G t := by
  have hf : pairTri (tri t 1) 1 = (0, leftSpine t - 1) := by
    simp only [pairTri, degLo_tri_first, degHi_tri_first]
  have hl : pairTri (tri t 1) (t.numNodes + 2) = (rightSpine t - 1, 0) := by
    have h1 := degLo_tri_last t 1
    have h2 := degHi_tri_last t 1
    rw [show 1 + t.numNodes + 1 = t.numNodes + 2 by ring] at h1 h2
    simp only [pairTri, h1, h2]
  have hm : ∀ p < t.numNodes, pairTri (tri t 1) (p + 2) = rootPair (fringeAt t p) := by
    intro p hp
    have := pair_tri_mid t 1 p hp
    rw [show 1 + p + 1 = p + 2 by ring] at this
    exact this
  constructor
  · intro h
    refine ⟨?_, ?_, fun p hp => ?_⟩
    · rw [← hf]; exact h 1 (mem_Icc.2 ⟨le_rfl, by omega⟩)
    · rw [← hl]; exact h _ (mem_Icc.2 ⟨by omega, le_rfl⟩)
    · rw [← hm p hp]; exact h _ (mem_Icc.2 ⟨by omega, by omega⟩)
  · rintro ⟨h1, h2, h3⟩ v hv
    rw [mem_Icc] at hv
    rcases Nat.lt_or_ge v 2 with hv2 | hv2
    · rw [show v = 1 by omega, hf]; exact h1
    · rcases Nat.lt_or_ge v (t.numNodes + 2) with hv3 | hv3
      · rw [show v = v - 2 + 2 by omega, hm (v - 2) (by omega)]
        exact h3 _ (by omega)
      · rw [show v = t.numNodes + 2 by omega, hl]; exact h2

lemma card_Tri_noMark (G : ℕ × ℕ → Bool) (m : ℕ) :
    ((Tri (m + 2)).filter (NoMarkTri G (m + 2))).card =
      ((trees m).filter (Gen.NoMark G)).card := by
  rw [Tri_eq_image, filter_image]
  rw [card_image_of_injOn ((tri_injOn m).mono (by simp only [coe_filter]; intro t ht; exact ht.1))]
  congr 1
  ext t
  simp only [mem_filter]
  constructor
  · rintro ⟨ht, h⟩
    refine ⟨ht, ?_⟩
    rw [← mem_trees.1 ht] at h
    exact (noMarkTri_iff G t).1 h
  · rintro ⟨ht, h⟩
    refine ⟨ht, ?_⟩
    rw [← mem_trees.1 ht]
    exact (noMarkTri_iff G t).2 h

/-- **Theorem 3.1 of the paper (`P(X = 0)`, one target) for triangulations.** Let `G` be a set of
pairs `(x, y)`, and call a vertex of a triangulation marked when it has `x` diagonals towards
smaller vertices and `y` towards larger ones with `(x, y) ∈ G`. Let
`pG G = ∑_{(x, y) ∈ G} 2^-(x+y+2)`. For a uniform triangulation of the convex `n`-gon, if
`(log n)^9 pG ≤ 1` and `n pG ≤ Λ`, the probability that no vertex is marked is
`(1 - pG)^n + o(1)`, uniformly in `G`. -/
theorem rare_common_tri (Λ : ℝ) (hΛ : 1 ≤ Λ) : ∀ ε > 0, ∃ N0 : ℕ, ∀ n ≥ N0,
    ∀ G : ℕ × ℕ → Bool, Real.log n ^ 9 * Gen.pG G ≤ 1 → (n : ℝ) * Gen.pG G ≤ Λ →
      |(((Tri n).filter (NoMarkTri G n)).card : ℝ) / (Tri n).card - (1 - Gen.pG G) ^ n| ≤ ε := by
  intro ε hε
  obtain ⟨M0, hM0⟩ := Gen.rare_common Λ hΛ ε hε
  refine ⟨M0 + 3, fun n hn G hlog hmq => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hp0 := Gen.pG_nonneg G
  have hlog' : Real.log m ^ 9 * Gen.pG G ≤ 1 := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have h0 : 0 ≤ Real.log m := Real.log_nonneg hm1
    have h1 : Real.log m ≤ Real.log ((m + 2 : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) (by push_cast; linarith)
    have : Real.log m ^ 9 ≤ Real.log ((m + 2 : ℕ) : ℝ) ^ 9 := pow_le_pow_left₀ h0 h1 9
    nlinarith
  have hmq' : ((m : ℝ) + 2) * Gen.pG G ≤ Λ := by push_cast at hmq; exact hmq
  have := hM0 m (by omega) G hlog' hmq'
  rw [card_Tri_noMark, card_Tri]
  exact this

end GW
