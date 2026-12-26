import GaoWormald
/-! The statement, the axioms it uses (only Lean's three standard ones may appear, never
`sorryAx`), and a few tests of the definitions on small polygons. -/
open GW

#check @gao_wormald_tri
#print axioms gao_wormald_tri
#print axioms gao_wormald
#print axioms card_Tri
#check @rare_common_tri
#print axioms rare_common_tri
#check @rare_common_tri_tv
#print axioms rare_common_tri_tv

-- the hexagon: 6 of its 14 triangulations have a vertex with 3 diagonals
#guard ((trees 4).filter (fun t => maxDeg t = 3)).card = 6
-- the heptagon: every triangulation has 7 - 3 = 4 diagonals, all of them diagonals of [1, 7]
#guard ∀ t ∈ trees 5, (tri t 1).card = 4 ∧ ∀ e ∈ tri t 1, e ∈ diags 1 7
-- the degrees read on the tree are the numbers of diagonals at the vertices
#guard ∀ t ∈ trees 5, maxDegTri 7 (tri t 1) = maxDeg t
-- each diagonal at a vertex goes either to a smaller or to a larger vertex
#guard ∀ t ∈ trees 5, ∀ v ∈ List.range 9, degLo (tri t 1) v + degHi (tri t 1) v = deg (tri t 1) v
-- the vertex 1 has no smaller neighbour by a diagonal, the vertex 7 no larger one
#guard ∀ t ∈ trees 5, degLo (tri t 1) 1 = 0 ∧ degHi (tri t 1) 7 = 0
-- the vertices marked by the target `x + y ≥ 3` are those with at least 3 diagonals
#guard ∀ t ∈ trees 5, markTri (fun z => decide (3 ≤ z.1 + z.2)) 7 (tri t 1) =
  ((Finset.Icc 1 7).filter fun v => 3 ≤ deg (tri t 1) v).card
