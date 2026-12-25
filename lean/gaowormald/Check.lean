import GaoWormald
/-! The statement, the axioms it uses (only Lean's three standard ones may appear, never
`sorryAx`), and a few tests of the definitions on small polygons. -/
open GW

#check @gao_wormald_tri
#print axioms gao_wormald_tri
#print axioms gao_wormald
#print axioms card_Tri

-- the hexagon: 6 of its 14 triangulations have a vertex with 3 diagonals
#guard ((trees 4).filter (fun t => maxDeg t = 3)).card = 6
-- the heptagon: every triangulation has 7 - 3 = 4 diagonals, all of them diagonals of [1, 7]
#guard ∀ t ∈ trees 5, (tri t 1).card = 4 ∧ ∀ e ∈ tri t 1, e ∈ diags 1 7
-- the degrees read on the tree are the numbers of diagonals at the vertices
#guard ∀ t ∈ trees 5, maxDegTri 7 (tri t 1) = maxDeg t
