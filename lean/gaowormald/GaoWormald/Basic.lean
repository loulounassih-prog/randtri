import Mathlib.Combinatorics.Enumerative.Catalan.Tree

/-!
# Binary trees and the degrees of a triangulation

A binary tree with `m` internal nodes codes a triangulation of the polygon with `m + 2`
vertices `1, ..., m + 2` and root side `(1, m + 2)`. Leaf `j` (0-based) is the side
`(j + 1, j + 2)`. The internal node at in-order position `p` is the triangle whose apex is the
vertex `p + 2`. Its left subtree ends at the side `(p + 1, p + 2)`.

The pair `(deg⁻, deg⁺)` of the vertex `p + 2` (diagonals to smaller, to larger vertices) is
`(rightSpine l, leftSpine r)`, where `l` and `r` are the subtrees of its apex node.
-/

open Finset

namespace GW

/-- Binary trees with unlabelled nodes. -/
abbrev BT := BinaryTree Unit

/-- The trees with `m` internal nodes. -/
abbrev trees (m : ℕ) : Finset BT := BinaryTree.treesOfNumNodesEq m

@[simp] lemma mem_trees {t : BT} {m : ℕ} : t ∈ trees m ↔ t.numNodes = m :=
  BinaryTree.mem_treesOfNumNodesEq

lemma card_trees (m : ℕ) : (trees m).card = catalan m :=
  BinaryTree.treesOfNumNodesEq_card_eq_catalan m

/-- Sums over the trees with `n + 1` internal nodes split at the root. -/
lemma sum_trees_succ {R : Type*} [AddCommMonoid R] (n : ℕ) (f : BT → R) :
    ∑ t ∈ trees (n + 1), f t =
      ∑ ij ∈ antidiagonal n, ∑ l ∈ trees ij.1, ∑ r ∈ trees ij.2, f (.node () l r) := by
  rw [trees, BinaryTree.treesOfNumNodesEq_succ, sum_biUnion]
  · refine sum_congr rfl fun ij _ => ?_
    rw [sum_map, sum_product]
    rfl
  · intro x _ y _ hxy
    simp only [Function.onFun]
    rw [disjoint_left]
    intro t ht ht'
    simp only [mem_map, mem_product] at ht ht'
    obtain ⟨⟨l, r⟩, ⟨hl, hr⟩, rfl⟩ := ht
    obtain ⟨⟨l', r'⟩, ⟨hl', hr'⟩, h⟩ := ht'
    have h' : BinaryTree.node () l' r' = BinaryTree.node () l r := h
    simp only [BinaryTree.node.injEq, true_and] at h'
    obtain ⟨rfl, rfl⟩ := h'
    apply hxy
    simp only [BinaryTree.mem_treesOfNumNodesEq] at hl hr hl' hr'
    exact Prod.ext (hl.symm.trans hl') (hr.symm.trans hr')

/-! ## Spines -/

/-- Number of internal nodes on the leftmost branch. -/
def leftSpine : BT → ℕ
  | .nil => 0
  | .node _ l _ => leftSpine l + 1

/-- Number of internal nodes on the rightmost branch. -/
def rightSpine : BT → ℕ
  | .nil => 0
  | .node _ _ r => rightSpine r + 1

@[simp] lemma leftSpine_nil : leftSpine .nil = 0 := rfl
@[simp] lemma leftSpine_node (l r : BT) : leftSpine (.node () l r) = leftSpine l + 1 := rfl
@[simp] lemma rightSpine_nil : rightSpine .nil = 0 := rfl
@[simp] lemma rightSpine_node (l r : BT) : rightSpine (.node () l r) = rightSpine r + 1 := rfl

/-! ## Vertices, their apex nodes and their degrees -/

/-- The pair `(deg⁻, deg⁺)` read at the root of a tree. -/
def rootPair : BT → ℕ × ℕ
  | .nil => (0, 0)
  | .node _ l r => (rightSpine l, leftSpine r)

/-- The subtree rooted at the internal node of in-order position `p`
(the pocket of the vertex `p + 2`). -/
def fringeAt : BT → ℕ → BT
  | .nil, _ => .nil
  | .node u l r, p =>
    if p < l.numNodes then fringeAt l p
    else if p = l.numNodes then .node u l r
    else fringeAt r (p - l.numNodes - 1)

/-- The pair `(deg⁻, deg⁺)` of the vertex `p + 2`. -/
def pairAt (t : BT) (p : ℕ) : ℕ × ℕ := rootPair (fringeAt t p)

/-- The degree of the vertex `p + 2`, for `p < numNodes t`. -/
def degAt (t : BT) (p : ℕ) : ℕ := (pairAt t p).1 + (pairAt t p).2

/-- The maximum degree of the triangulation coded by `t` (number of diagonals at a vertex).
The vertex `1` has degree `leftSpine t - 1`, the vertex `m + 2` has degree `rightSpine t - 1`. -/
def maxDeg (t : BT) : ℕ :=
  max (max (leftSpine t - 1) (rightSpine t - 1))
    ((range t.numNodes).sup fun p => degAt t p)

lemma maxDeg_lt_iff (t : BT) (k : ℕ) :
    maxDeg t < k ↔ leftSpine t - 1 < k ∧ rightSpine t - 1 < k ∧
      ∀ p < t.numNodes, degAt t p < k := by
  unfold maxDeg
  constructor
  · intro h
    refine ⟨lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) h,
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) h, fun p hp => ?_⟩
    refine lt_of_le_of_lt ?_ h
    exact le_trans (le_sup (f := fun p => degAt t p) (mem_range.2 hp)) (le_max_right _ _)
  · rintro ⟨h1, h2, h3⟩
    refine max_lt (max_lt h1 h2) ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact absurd h1 (Nat.not_lt_zero _)
    · exact (Finset.sup_lt_iff hk).2 fun p hp => h3 p (mem_range.1 hp)

end GW
