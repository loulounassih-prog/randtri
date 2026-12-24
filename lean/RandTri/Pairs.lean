/-!
# Index computations of Section 6 (pairs of triangulations)

`n = m + 1`; the letter of the vertex `i` is `ρ + i - 1` in the first word (`ρ' + i - 1` in the
second one); `σ = ρ' - ρ + δ`. All positions are integers read modulo `m`.
-/
namespace RandTri

/-- Before the root of the second tree: the shift is `σ` (exactly). -/
theorem shift_before (ρ ρ' δ i : Int) :
    ρ' + (i + δ) - 1 = (ρ + i - 1) + (ρ' - ρ + δ) := by omega

/-- After it, the vertex `i + δ - n` has the shift `σ - 1`, up to one turn of `m` letters. -/
theorem shift_after (ρ ρ' δ i m n : Int) (hn : n = m + 1) :
    ρ' + (i + δ - n) - 1 = (ρ + i - 1) + (ρ' - ρ + δ) - 1 - m := by omega

/-- The vertices `2 ≤ i ≤ n - 1 - δ` are the letters of the arc `A₀ = {ρ + 1, …, ρ' - σ - 1}`
(where `ρ' - σ = ρ - δ`, read one turn later). -/
theorem arc_zero (ρ δ i j m n : Int) (hn : n = m + 1) (hj : j = ρ + i - 1) :
    (2 ≤ i ∧ i ≤ n - 1 - δ) ↔ (ρ + 1 ≤ j ∧ j ≤ (ρ - δ + m) - 1) := by omega

/-- The vertices `n - δ + 2 ≤ i ≤ n - 1` are the letters of `A₁ = {ρ' - σ + 2, …, ρ - 1}`. -/
theorem arc_one (ρ δ i j m n : Int) (hn : n = m + 1) (hj : j = ρ + i - 1) :
    (n - δ + 2 ≤ i ∧ i ≤ n - 1) ↔ ((ρ - δ + m) + 2 ≤ j ∧ j ≤ (ρ + m) - 1) := by omega

/-- The only vertices left out are those with `i` or `i + δ` equal to `1` or `n` modulo `n`. -/
theorem left_out (δ i n : Int) (hi : 1 ≤ i ∧ i ≤ n) :
    (2 ≤ i ∧ i ≤ n - 1 - δ) ∨ (n - δ + 2 ≤ i ∧ i ≤ n - 1) ∨
      i = 1 ∨ i = n ∨ i + δ = n ∨ i + δ = n + 1 := by omega

/-- Proposition 6.2, order of the letters: two points `(j, ε)`, `(j', ε')` with `j < j'` have
letters `j + σ - ε ≤ j' + σ - ε'` in the second word. -/
theorem order_kept (j j' σ ε ε' : Int) (h : j < j') (h1 : 0 ≤ ε ∧ ε ≤ 1) (h2 : 0 ≤ ε' ∧ ε' ≤ 1) :
    j + σ - ε ≤ j' + σ - ε' := by omega

/-- Proposition 6.2, case (b): if two distinct points share a letter in one word, their letters in
the other word are distinct and adjacent. -/
theorem shared_letter (j j' ε ε' : Int) (h1 : 0 ≤ ε ∧ ε ≤ 1) (h2 : 0 ≤ ε' ∧ ε' ≤ 1)
    (hne : ¬ (j = j' ∧ ε = ε')) :
    (j = j' → (j - ε) - (j' - ε') = 1 ∨ (j - ε) - (j' - ε') = -1) ∧
    (j - ε = j' - ε' → j - j' = 1 ∨ j - j' = -1) := by omega

/-- Proposition 6.2, clusters: among three distinct points, two have distinct letters in both
words. -/
theorem three_points (j₁ j₂ j₃ ε₁ ε₂ ε₃ : Int)
    (h1 : 0 ≤ ε₁ ∧ ε₁ ≤ 1) (h2 : 0 ≤ ε₂ ∧ ε₂ ≤ 1) (h3 : 0 ≤ ε₃ ∧ ε₃ ≤ 1)
    (d12 : ¬ (j₁ = j₂ ∧ ε₁ = ε₂)) (d13 : ¬ (j₁ = j₃ ∧ ε₁ = ε₃)) (d23 : ¬ (j₂ = j₃ ∧ ε₂ = ε₃)) :
    (j₁ ≠ j₂ ∧ j₁ - ε₁ ≠ j₂ - ε₂) ∨ (j₁ ≠ j₃ ∧ j₁ - ε₁ ≠ j₃ - ε₃) ∨
      (j₂ ≠ j₃ ∧ j₂ - ε₂ ≠ j₃ - ε₃) := by omega

end RandTri
