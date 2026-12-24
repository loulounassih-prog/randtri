import RandTri
/-! Lists the axioms used by each theorem (only Lean's three standard ones may appear, never
`sorryAx`), and tests the definitions on the triangulation of Figure 2. -/
open RandTri
#print axioms cyclic_lemma
#print axioms reading
#print axioms shifted_walk
#print axioms strictAnti_zero
#print axioms reversal
#print axioms Tri.noncrossing
#print axioms Tri.length_edges
#print axioms Tri.deg_eq
#print axioms Tri.deg_first
#print axioms Tri.deg_last
#print axioms Tri.deg_reading
#print axioms Tri.deg_reading'
#print axioms Tri.injective
#print axioms Tri.surjective
#print axioms three_points
#print axioms shift_after
#print axioms bonferroni
open Tri in
/-- Figure 2 of the paper: diagonals 1-9, 2-9, 2-5, 3-5, 5-9, 5-7, 7-9 on ten vertices. -/
def fig2 : Tri :=
  tri (tri edge (tri (tri edge (tri edge edge)) (tri (tri edge edge) (tri edge edge)))) edge
#eval (fig2.edges 1).filter (fun e => e.2 - e.1 ≠ 1 ∧ e ≠ (1, 10))
#eval (List.range 10).map fig2.deg      -- degrees of the vertices 1, …, 10
#eval (List.range 9).map fig2.blue      -- numbers of blue children
#guard fig2.deg 4 = 4 ∧ fig2.blue 4 = 2 ∧ fig2.ends 4 = 2  -- the vertex 5: 2 + 2
