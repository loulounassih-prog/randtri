import RandTri.Count
import RandTri.Walks
/-!
# The blue tree and the degree formula (Propositions 2.1 and 3.2)

A triangulation of a polygon with base `(a, b)` is either the single edge (`b = a + 1`) or the
triangle `(a, c, b)` on the base, with a triangulation on each of the two other sides.
The vertices are numbered `0, …, m` (they are `1, …, n` in the paper, with `m = n - 1`).
-/
namespace RandTri

inductive Tri
  | edge : Tri
  | tri : Tri → Tri → Tri

namespace Tri

/-- Number of sides other than the base; the vertices are `0, …, size`. -/
def size : Tri → Nat
  | edge => 1
  | tri l r => l.size + r.size

theorem size_pos : ∀ t : Tri, 0 < t.size
  | edge => by simp [size]
  | tri l r => by have := size_pos l; simp only [size]; omega

/-- All edges (sides included) of the triangulation drawn on the vertices `a, …, a + size`. -/
def edges : Tri → Nat → List (Nat × Nat)
  | edge, a => [(a, a + 1)]
  | tri l r, a => (a, a + (l.size + r.size)) :: (edges l a ++ edges r (a + l.size))

/-- The numbers of children in the blue tree, in depth-first order: the apex `c` of the triangle
on the base is the last child of the first vertex. -/
def blue : Tri → Nat → Nat
  | edge, _ => 0
  | tri l r, i => if i = 0 then blue l 0 + 1 else if i < l.size then blue l i
                  else blue r (i - l.size)

/-- Number of edges from `i` to a larger vertex. -/
def up (t : Tri) (a i : Nat) : Nat := (t.edges a).countP (fun e => e.1 = i)
/-- Number of edges from `i` to a smaller vertex. -/
def down (t : Tri) (a i : Nat) : Nat := (t.edges a).countP (fun e => e.2 = i)

/-- Edges stay in the range of the polygon and go from smaller to larger. -/
theorem edges_range : ∀ (t : Tri) (a : Nat) (e : Nat × Nat), e ∈ t.edges a →
    a ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ a + t.size
  | edge, a, e, h => by
    simp only [edges, List.mem_singleton] at h; subst h; simp [size]
  | tri l r, a, e, h => by
    have hl := size_pos l
    have hr := size_pos r
    simp only [edges, List.mem_cons, List.mem_append] at h
    simp only [size]
    rcases h with h | h | h
    · subst h; simp; omega
    · have := edges_range l a e h; omega
    · have := edges_range r _ e h; omega

/-- The edges do not cross. -/
theorem noncrossing : ∀ (t : Tri) (a : Nat) (e f : Nat × Nat), e ∈ t.edges a → f ∈ t.edges a →
    ¬ (e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2)
  | edge, a, e, f, he, hf => by
    simp only [edges, List.mem_singleton] at he hf; subst he; subst hf; omega
  | tri l r, a, e, f, he, hf => by
    have he' := edges_range _ _ _ he
    have hf' := edges_range _ _ _ hf
    simp only [size] at he' hf'
    simp only [edges, List.mem_cons, List.mem_append] at he hf
    rcases he with he | he | he <;> rcases hf with hf | hf | hf
    · subst he; subst hf; omega
    · subst he; simp only at *; omega
    · subst he; simp only at *; omega
    · subst hf; simp only at *; omega
    · exact noncrossing l a e f he hf
    · have := edges_range _ _ _ he; have := edges_range _ _ _ hf; omega
    · subst hf; simp only at *; omega
    · have := edges_range _ _ _ he; have := edges_range _ _ _ hf; omega
    · exact noncrossing r _ e f he hf

/-- A polygon with `n = size + 1` vertices has `2 n - 3` edges, hence `n - 3` diagonals:
the maximal number for non-crossing edges. -/
theorem length_edges : ∀ (t : Tri) (a : Nat), (t.edges a).length + 1 = 2 * t.size
  | edge, _ => by simp [edges, size]
  | tri l r, a => by
    have h1 := length_edges l a
    have h2 := length_edges r (a + l.size)
    simp only [edges, List.length_cons, List.length_append, size]; omega

/-! ### Partial sums of the blue tree -/

theorem S_l (l r : Tri) : ∀ i, 0 < i → i ≤ l.size →
    S (tri l r).blue i = S l.blue i + 1
  | 1, _, _ => by simp [S, blue]
  | i + 2, _, h => by
    have ih := S_l l r (i + 1) (by omega) (by omega)
    have hb : (tri l r).blue (i + 1) = l.blue (i + 1) := by
      simp only [blue]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [S_succ _ (i + 1), S_succ _ (i + 1), ih, hb]; omega

mutual
/-- The blue sequence is a Łukasiewicz word: `-1` at the end… -/
theorem S_end : ∀ t : Tri, S t.blue t.size = -1
  | edge => by simp [S, blue, size]
  | tri l r => by
    have h := S_r l r r.size
    rw [S_end r] at h
    simpa only [size] using h
theorem S_r (l r : Tri) : ∀ j, S (tri l r).blue (l.size + j) = S r.blue j
  | 0 => by
    have := S_l l r l.size (size_pos l) (Nat.le_refl _)
    rw [S_end l] at this
    simpa [S] using this
  | j + 1 => by
    have ih := S_r l r j
    have hl := size_pos l
    have hb : (tri l r).blue (l.size + j) = r.blue j := by
      simp only [blue]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      congr 1; omega
    rw [← Nat.add_assoc, S_succ, S_succ, ih, hb]
end

/-- … and non-negative before. -/
theorem S_nonneg : ∀ (t : Tri) (i : Nat), i < t.size → 0 ≤ S t.blue i
  | edge, i, h => by
    simp only [size] at h
    have : i = 0 := by omega
    subst this; simp [S]
  | tri l r, i, h => by
    simp only [size] at h
    by_cases h0 : i = 0
    · subst h0; simp [S]
    · by_cases h1 : i ≤ l.size
      · rw [S_l l r i (by omega) h1]
        by_cases h2 : i = l.size
        · subst h2; rw [S_end]; omega
        · have := S_nonneg l i (by omega); omega
      · have := S_nonneg r (i - l.size) (by omega)
        have e := S_r l r (i - l.size)
        have e' : l.size + (i - l.size) = i := by omega
        rw [e'] at e; omega

/-! ### Larger and smaller neighbours -/

theorem up_eq : ∀ (t : Tri) (a i : Nat), i < t.size → t.up a (a + i) = t.blue i + 1
  | edge, a, i, h => by
    simp only [size] at h
    have : i = 0 := by omega
    subst this; simp [up, edges, blue]
  | tri l r, a, i, h => by
    have hl := size_pos l
    simp only [size] at h
    have key : (tri l r).up a (a + i)
        = l.up a (a + i) + r.up (a + l.size) (a + i) + if i = 0 then 1 else 0 := by
      simp only [up, edges, List.countP_cons, List.countP_append]
      by_cases h0 : i = 0 <;> simp [h0]
    have r0 : i < l.size → r.up (a + l.size) (a + i) = 0 := by
      intro hi
      simp only [up, List.countP_eq_zero]
      intro e he; have := edges_range _ _ _ he
      simp; omega
    have l0 : l.size ≤ i → l.up a (a + i) = 0 := by
      intro hi
      simp only [up, List.countP_eq_zero]
      intro e he; have := edges_range _ _ _ he
      simp; omega
    rw [key]
    by_cases h1 : i < l.size
    · rw [r0 h1, up_eq l a i h1]
      by_cases h0 : i = 0
      · subst h0; simp [blue]
      · simp [blue, h0, h1]
    · rw [l0 (by omega)]
      have e : a + i = (a + l.size) + (i - l.size) := by omega
      rw [e, up_eq r (a + l.size) (i - l.size) (by omega)]
      have h0 : i ≠ 0 := by omega
      simp [blue, h0, h1]

/-- Number of vertices whose subtree ends just before `i`: `#{s : e(s) = i - 1}`. -/
def ends (t : Tri) (i : Nat) : Nat := cnt (fun s => EndsAt t.blue s i) i

/-- The root's subtree is the whole tree. -/
theorem endsAt_zero (t : Tri) (i : Nat) (h : i ≤ t.size) :
    EndsAt t.blue 0 i ↔ i = t.size := by
  have hs := size_pos t
  constructor
  · rintro ⟨_, h2, _⟩
    by_cases e : i = t.size
    · exact e
    · have := S_nonneg t i (by omega)
      simp only [S] at h2; omega
  · intro e; subst e
    refine ⟨hs, by simp [S, S_end], fun q hq _ => ?_⟩
    have := S_nonneg t q hq
    simpa [S] using this

theorem endsAt_l (l r : Tri) (s i : Nat) (hs : 0 < s) (hi : i ≤ l.size) :
    EndsAt (tri l r).blue s i ↔ EndsAt l.blue s i := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [S_l l r i (by omega) hi, S_l l r s hs (by omega)] at h2
    refine ⟨h1, by omega, fun q hq hsq => ?_⟩
    have := h3 q hq hsq
    rw [S_l l r q (by omega) (by omega), S_l l r s hs (by omega)] at this
    omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, fun q hq hsq => ?_⟩
    · rw [S_l l r i (by omega) hi, S_l l r s hs (by omega)]; omega
    · have := h3 q hq hsq
      rw [S_l l r q (by omega) (by omega), S_l l r s hs (by omega)]; omega

theorem endsAt_r (l r : Tri) (s i : Nat) :
    EndsAt (tri l r).blue (l.size + s) (l.size + i) ↔ EndsAt r.blue s i := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [S_r, S_r] at h2
    refine ⟨by omega, h2, fun q hq hsq => ?_⟩
    have := h3 (l.size + q) (by omega) (by omega)
    rwa [S_r, S_r] at this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by omega, by rw [S_r, S_r]; exact h2, fun q hq hsq => ?_⟩
    have := h3 (q - l.size) (by omega) (by omega)
    have e : q = l.size + (q - l.size) := by omega
    rw [e, S_r, S_r]; exact this

/-- A subtree of the left part that does not contain the root does not cross `c`. -/
theorem endsAt_cross (l r : Tri) (s j : Nat) (h0 : 0 < s) (hs : s < l.size) (hj : 0 < j) :
    ¬ EndsAt (tri l r).blue s (l.size + j) := by
  rintro ⟨_, _, h3⟩
  have a := h3 l.size (by omega) hs
  have b := S_nonneg l s hs
  rw [S_l l r s h0 (by omega), S_l l r l.size (size_pos l) (Nat.le_refl _), S_end l] at a
  omega

/-- Smaller neighbours: one per subtree that ends just before `i`, plus the parent `m(i)`. -/
theorem down_eq : ∀ (t : Tri) (a i : Nat), 0 < i → i ≤ t.size →
    t.down a (a + i) = t.ends i + if i = t.size then 0 else 1
  | edge, a, i, h0, h => by
    simp only [size] at h
    have : i = 1 := by omega
    subst this
    simp [down, edges, ends, cnt, size, EndsAt, S, blue]
  | tri l r, a, i, h0, h => by
    have hl := size_pos l
    have hr := size_pos r
    have hz := endsAt_zero (tri l r) i h
    simp only [size] at h hz ⊢
    have key : (tri l r).down a (a + i)
        = l.down a (a + i) + r.down (a + l.size) (a + i)
          + if i = l.size + r.size then 1 else 0 := by
      simp only [down, edges, List.countP_cons, List.countP_append]
      by_cases e : i = l.size + r.size
      · simp [e]
      · have : ¬ (l.size + r.size = i) := fun x => e x.symm
        simp [e, this]
    by_cases h1 : i ≤ l.size
    · -- the part on the left of `c`
      have r0 : r.down (a + l.size) (a + i) = 0 := by
        simp only [down, List.countP_eq_zero]
        intro e he; have := edges_range _ _ _ he
        simp; omega
      have hz' := endsAt_zero l i h1
      obtain ⟨k, rfl⟩ : ∃ k, i = 1 + k := ⟨i - 1, by omega⟩
      have E : (tri l r).ends (1 + k) + (if 1 + k = l.size then 1 else 0) = l.ends (1 + k) := by
        unfold ends
        rw [cnt_add _ 1 k, cnt_add _ 1 k,
          cnt_congr k (fun s _ => endsAt_l l r (1 + s) (1 + k) (by omega) h1)]
        have n0 : ¬ EndsAt (tri l r).blue 0 (1 + k) := fun x => by have := hz.mp x; omega
        by_cases e : 1 + k = l.size
        · have y0 : EndsAt l.blue 0 (1 + k) := hz'.mpr e
          simp only [cnt]; rw [ite_eq_right n0, ite_eq_left y0, ite_eq_left e]; omega
        · have : ¬ EndsAt l.blue 0 (1 + k) := fun x => e (hz'.mp x)
          simp [cnt, n0, this, e]
      rw [key, r0, down_eq l a (1 + k) h0 h1]
      have ne : ¬ (1 + k = l.size + r.size) := by omega
      simp only [ne, ite_false]
      by_cases e : 1 + k = l.size
      · simp only [e, ite_true] at E ⊢; omega
      · simp only [e, ite_false] at E ⊢; omega
    · -- the part on the right of `c`
      have l0 : l.down a (a + i) = 0 := by
        simp only [down, List.countP_eq_zero]
        intro e he; have := edges_range _ _ _ he
        simp; omega
      obtain ⟨j, rfl⟩ : ∃ j, i = l.size + j := ⟨i - l.size, by omega⟩
      obtain ⟨c, hc⟩ : ∃ c, l.size = 1 + c := ⟨l.size - 1, by omega⟩
      have E : (tri l r).ends (l.size + j)
          = r.ends j + if l.size + j = l.size + r.size then 1 else 0 := by
        unfold ends
        rw [cnt_add _ l.size j, cnt_congr j (fun s _ => endsAt_r l r s j)]
        have hleft : cnt (fun s => EndsAt (tri l r).blue s (l.size + j)) l.size
            = if l.size + j = l.size + r.size then 1 else 0 := by
          generalize hN : l.size + j = N at hz ⊢
          rw [hc, cnt_add _ 1 c,
            cnt_eq_zero c (fun s hs => by
              rw [← hN]; exact endsAt_cross l r (1 + s) j (by omega) (by omega) (by omega))]
          by_cases e : N = l.size + r.size
          · have y0 : EndsAt (tri l r).blue 0 N := hz.mpr e
            simp only [cnt]; rw [ite_eq_left y0, ← hc, ite_eq_left e]
          · have : ¬ EndsAt (tri l r).blue 0 N := fun x => e (hz.mp x)
            simp [cnt, this, ← hc, e]
        rw [hleft]; omega
      have e1 : a + (l.size + j) = a + l.size + j := by omega
      rw [key, l0, e1, down_eq r (a + l.size) j (by omega) (by omega), E]
      by_cases e : j = r.size
      · subst e; simp
      · simp [e]

/-- Number of diagonals at `i`: all the edges at `i`, minus the two sides. -/
def deg (t : Tri) (i : Nat) : Nat := t.up 0 i + t.down 0 i - 2

/-- **Proposition 2.1 (iii).** For a vertex `i` other than the two ends of the base,
`deg i = c_B(i) + #{s : e(s) = i - 1}`. (The second term is `0` when `i - 1` is not a leaf,
see `ends_eq_zero`, that is when `i` has no left sibling.) -/
theorem deg_eq (t : Tri) (i : Nat) (h0 : 0 < i) (h : i < t.size) :
    t.deg i = t.blue i + t.ends i := by
  have a := up_eq t 0 i h
  have b := down_eq t 0 i h0 (by omega)
  have ne : ¬ i = t.size := by omega
  simp only [Nat.zero_add, ne, ite_false] at a b
  unfold deg; omega

/-- The first end of the base: `deg = c_B - 1` (for a polygon with at least 3 vertices). -/
theorem deg_first (l r : Tri) : (tri l r).deg 0 = (tri l r).blue 0 - 1 := by
  have a := up_eq (tri l r) 0 0 (size_pos _)
  have b : (tri l r).down 0 0 = 0 := by
    simp only [down, List.countP_eq_zero]
    intro e he; have := edges_range _ _ _ he
    simp; omega
  simp only [Nat.zero_add] at a
  unfold deg; omega

/-- The last end of the base: `deg = #{s : e(s) = n - 1} - 2`. -/
theorem deg_last (t : Tri) : t.deg t.size = t.ends t.size - 2 := by
  have a : t.up 0 t.size = 0 := by
    simp only [up, List.countP_eq_zero]
    intro e he; have := edges_range _ _ _ he
    simp; omega
  have b := down_eq t 0 t.size (size_pos t) (Nat.le_refl _)
  simp only [Nat.zero_add, ite_true] at b
  unfold deg; omega

theorem ends_eq_zero (t : Tri) (p : Nat) (h : t.blue p ≠ 0) : t.ends (p + 1) = 0 := by
  unfold ends
  refine cnt_eq_zero _ (fun s hs => ?_)
  rintro ⟨_, h2, h3⟩
  simp only [S] at h2
  by_cases e : s = p
  · subst e; omega
  · have := h3 p (by omega) (by omega); omega

/-- Number of visits to `0` of the backward walk from `p` before it becomes negative
(among the times `r ≤ p`; in the tree the walk dies before leaving this range when `p` is not the
last vertex). This is `G_p` in the paper. -/
def visits (ξ : Nat → Nat) (p : Nat) : Nat :=
  cnt (fun r => B ξ p r = 0 ∧ ∀ r', r' < r → 0 ≤ B ξ p r') (p + 1)

theorem cnt_reflect (P : Nat → Prop) [DecidablePred P] :
    ∀ n, cnt P (n + 1) = cnt (fun r => P (n - r)) (n + 1)
  | 0 => by simp [cnt]
  | n + 1 => by
    have ih := cnt_reflect P n
    have e : n + 1 + 1 = 1 + (n + 1) := by omega
    rw [cnt, ih, e, cnt_add _ 1 (n + 1)]
    have : cnt (fun s => P (n + 1 - (1 + s))) (n + 1) = cnt (fun r => P (n - r)) (n + 1) :=
      cnt_congr _ (fun s _ => by
        have e : n + 1 - (1 + s) = n - s := by omega
        rw [e])
    rw [this]; simp [cnt]; omega

/-- **Degrees read by the backward walk** (Propositions 2.1 and 3.2 together). If `i = p + 1` is
not an end of the base and `p` is a leaf of the blue tree, then
`deg i = c_B(i) + (number of visits to 0 of the backward walk from p)`. -/
theorem deg_reading (t : Tri) (p : Nat) (h : p + 1 < t.size) (leaf : t.blue p = 0) :
    t.deg (p + 1) = t.blue (p + 1) + visits t.blue p := by
  rw [deg_eq t (p + 1) (by omega) h]
  congr 1
  unfold ends visits
  rw [cnt_reflect]
  exact cnt_congr _ (fun r hr => reading t.blue p r (by omega) leaf)

/-- If `p` is not a leaf, then `deg i = c_B(i)`. -/
theorem deg_reading' (t : Tri) (p : Nat) (h : p + 1 < t.size) (hp : t.blue p ≠ 0) :
    t.deg (p + 1) = t.blue (p + 1) := by
  rw [deg_eq t (p + 1) (by omega) h, ends_eq_zero t p hp]; rfl

end Tri
end RandTri
