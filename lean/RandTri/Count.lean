/-! Counting the integers `s < n` that satisfy a decidable property. -/
namespace RandTri

/-- `cnt P n` is the number of `s < n` with `P s`. -/
def cnt (P : Nat → Prop) [DecidablePred P] : Nat → Nat
  | 0 => 0
  | n + 1 => cnt P n + if P n then 1 else 0

theorem cnt_congr {P Q : Nat → Prop} [DecidablePred P] [DecidablePred Q] :
    ∀ n, (∀ s, s < n → (P s ↔ Q s)) → cnt P n = cnt Q n
  | 0, _ => rfl
  | n + 1, h => by
    have h1 := cnt_congr n (fun s hs => h s (by omega))
    have h2 := h n (by omega)
    simp only [cnt, h1]
    by_cases hp : P n
    · simp [hp, h2.mp hp]
    · have hq : ¬ Q n := fun hq => hp (h2.mpr hq)
      simp [hp, hq]

theorem cnt_eq_zero {P : Nat → Prop} [DecidablePred P] :
    ∀ n, (∀ s, s < n → ¬ P s) → cnt P n = 0
  | 0, _ => rfl
  | n + 1, h => by
    simp [cnt, cnt_eq_zero n (fun s hs => h s (by omega)), h n (by omega)]

theorem cnt_add (P : Nat → Prop) [DecidablePred P] (a : Nat) :
    ∀ b, cnt P (a + b) = cnt P a + cnt (fun s => P (a + s)) b
  | 0 => rfl
  | b + 1 => by
    have := cnt_add P a b
    show cnt P (a + b) + (if P (a + b) then 1 else 0) = _
    rw [this]; simp only [cnt]; omega

end RandTri
