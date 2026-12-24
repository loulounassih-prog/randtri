import RandTri.BlueTree
/-!
# Triangulations and plane trees are in bijection (Proposition 2.1 (ii))

A plane tree with `m` vertices is represented by its Łukasiewicz word.
* `luk`        : the blue sequence of a triangulation is a Łukasiewicz word;
* `injective`  : it determines the triangulation;
* `surjective` : every Łukasiewicz word is obtained.
-/
namespace RandTri

/-- `ξ 0, …, ξ (m - 1)` is the Łukasiewicz word of a plane tree with `m` vertices. -/
def IsLuk (ξ : Nat → Nat) (m : Nat) : Prop :=
  0 < m ∧ S ξ m = -1 ∧ ∀ i, i < m → 0 ≤ S ξ i

theorem S_congr {ξ η : Nat → Nat} : ∀ m, (∀ i, i < m → ξ i = η i) → S ξ m = S η m
  | 0, _ => rfl
  | m + 1, h => by
    rw [S_succ, S_succ, S_congr m (fun i hi => h i (by omega)), h m (by omega)]

theorem S_shift (ξ : Nat → Nat) (c : Nat) : ∀ j, S (fun i => ξ (c + i)) j = S ξ (c + j) - S ξ c
  | 0 => by simp [S]
  | j + 1 => by rw [← Nat.add_assoc, S_succ, S_succ, S_shift ξ c j]; omega

/-- First element with a property. -/
theorem first_such (P : Nat → Prop) [DecidablePred P] : ∀ n, P n →
    ∃ c, c ≤ n ∧ P c ∧ ∀ i, i < c → ¬ P i := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h : ∃ i, i < n ∧ P i
    · obtain ⟨i, hi, hp⟩ := h
      obtain ⟨c, h1, h2, h3⟩ := ih i hi hp
      exact ⟨c, by omega, h2, h3⟩
    · exact ⟨n, Nat.le_refl _, hn, fun i hi hp => h ⟨i, hi, hp⟩⟩

namespace Tri

theorem luk (t : Tri) : IsLuk t.blue t.size := ⟨size_pos t, S_end t, S_nonneg t⟩

/-- The blue tree determines the triangulation. -/
theorem injective : ∀ (t u : Tri), t.size = u.size →
    (∀ i, i < t.size → t.blue i = u.blue i) → t = u
  | edge, edge, _, _ => rfl
  | edge, tri l r, h, _ => by
    have := size_pos l; have := size_pos r; simp only [size] at h; omega
  | tri l r, edge, h, _ => by
    have := size_pos l; have := size_pos r; simp only [size] at h; omega
  | tri l r, tri l' r', h, hb => by
    have hl := size_pos l; have hr := size_pos r
    have hl' := size_pos l'; have hr' := size_pos r'
    simp only [size] at h hb
    have hS : ∀ i, i ≤ l.size + r.size → S (tri l r).blue i = S (tri l' r').blue i :=
      fun i hi => S_congr i (fun j hj => hb j (by omega))
    -- the position of the apex is the first return of the partial sums to `0`
    have hc : l.size = l'.size := by
      rcases Nat.lt_trichotomy l.size l'.size with g | g | g
      · have a := hS l.size (by omega)
        have b := S_nonneg l' l.size g
        rw [S_l l r _ hl (Nat.le_refl _), S_end, S_l l' r' _ hl (by omega)] at a; omega
      · exact g
      · have a := hS l'.size (by omega)
        have b := S_nonneg l l'.size g
        rw [S_l l' r' _ hl' (Nat.le_refl _), S_end, S_l l r _ hl' (by omega)] at a; omega
    have e1 : l = l' := injective l l' hc (fun i hi => by
      have a := hb i (by omega)
      by_cases h0 : i = 0
      · subst h0; simpa [blue] using a
      · have hi' : i < l'.size := by omega
        simpa [blue, h0, hi, hi'] using a)
    have e2 : r = r' := injective r r' (by omega) (fun i hi => by
      have a := hb (l.size + i) (by omega)
      have n0 : ¬ (l.size + i = 0) := by omega
      have n1 : ¬ (l'.size + i = 0) := by omega
      have n2 : ¬ (l'.size + i < l'.size) := by omega
      rw [hc] at a
      simp only [blue, hc, ite_eq_right n1, ite_eq_right n2] at a
      simpa using a)
    rw [e1, e2]

/-- Every plane tree is the blue tree of a triangulation. -/
theorem surjective : ∀ (m : Nat) (ξ : Nat → Nat), IsLuk ξ m →
    ∃ t : Tri, t.size = m ∧ ∀ i, i < m → t.blue i = ξ i := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro ξ ⟨hm, hend, hpos⟩
    by_cases h1 : m = 1
    · subst h1
      refine ⟨edge, rfl, fun i hi => ?_⟩
      have : i = 0 := by omega
      subst this
      have : S ξ 1 = S ξ 0 + (ξ 0 : Int) - 1 := rfl
      simp only [S] at this hend
      simp only [blue]; omega
    · -- the apex: first `c ≥ 1` with `S ξ c = 0`
      have hlast : S ξ (m - 1) = 0 := by
        have a := hpos (m - 1) (by omega)
        have b := S_succ ξ (m - 1)
        have e : m - 1 + 1 = m := by omega
        rw [e] at b; omega
      obtain ⟨c, hcm, ⟨hc0, hcS⟩, hmin⟩ :=
        first_such (fun i => 0 < i ∧ S ξ i = 0) (m - 1) ⟨by omega, hlast⟩
      have hξ0 : 0 < ξ 0 := by
        have a := hpos 1 (by omega)
        have b := S_succ ξ 0
        simp only [S] at b a
        omega
      -- left word
      let η : Nat → Nat := fun i => if i = 0 then ξ 0 - 1 else ξ i
      have hη : ∀ i, 0 < i → S η i = S ξ i - 1 := by
        intro i
        induction i with
        | zero => intro h; omega
        | succ i ihi =>
          intro _
          by_cases h0 : i = 0
          · subst h0; simp [S, η]; omega
          · have := ihi (by omega)
            have e : η i = ξ i := by simp [η, h0]
            rw [S_succ, S_succ, this, e]; omega
      have lukη : IsLuk η c := by
        refine ⟨hc0, by rw [hη c hc0, hcS]; rfl, fun i hi => ?_⟩
        by_cases h0 : i = 0
        · subst h0; simp [S]
        · have a := hpos i (by omega)
          have b : ¬ (0 < i ∧ S ξ i = 0) := hmin i hi
          have c' : S ξ i ≠ 0 := fun x => b ⟨by omega, x⟩
          rw [hη i (by omega)]; omega
      -- right word
      have lukr : IsLuk (fun i => ξ (c + i)) (m - c) := by
        refine ⟨by omega, ?_, fun i hi => ?_⟩
        · have e : c + (m - c) = m := by omega
          rw [S_shift, e, hend, hcS]; rfl
        · rw [S_shift, hcS]; have := hpos (c + i) (by omega); omega
      obtain ⟨l, hl, hlb⟩ := ih c (by omega) η lukη
      obtain ⟨r, hr, hrb⟩ := ih (m - c) (by omega) _ lukr
      refine ⟨tri l r, by simp only [size]; omega, fun i hi => ?_⟩
      by_cases h0 : i = 0
      · subst h0
        have := hlb 0 hc0
        simp only [blue, ite_true, this, η]; omega
      · by_cases h2 : i < c
        · have := hlb i h2
          simp [blue, h0, hl, h2, this, η]
        · have := hrb (i - c) (by omega)
          have e : c + (i - c) = i := by omega
          simp [blue, h0, hl, h2, this, e]

end Tri
end RandTri
