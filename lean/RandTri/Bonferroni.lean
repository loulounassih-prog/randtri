/-!
# The Bonferroni inequality (Lemma 5.2)

The error of the truncated inclusion-exclusion sum is at most the first omitted term.
-/
namespace RandTri

/-- Binomial coefficients. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- `altSum n q = ∑_{r ≤ q} (-1)^r C(n, r)`. -/
def altSum (n : Nat) : Nat → Int
  | 0 => 1
  | q + 1 => altSum n q + (-1) ^ (q + 1) * (binom n (q + 1) : Int)

/-- `∑_{r ≤ q} (-1)^r C(n + 1, r) = (-1)^q C(n, q)`. -/
theorem altSum_succ (n : Nat) : ∀ q, altSum (n + 1) q = (-1) ^ q * (binom n q : Int)
  | 0 => by cases n <;> simp [altSum, binom]
  | q + 1 => by
    rw [altSum, altSum_succ n q, binom, Int.pow_succ]
    simp only [Int.natCast_add, Int.mul_add, Int.mul_neg, Int.mul_one, Int.neg_mul]
    omega

theorem altSum_zero : ∀ q, altSum 0 q = 1
  | 0 => rfl
  | q + 1 => by simp [altSum, altSum_zero q, binom]

theorem natAbs_sign (q b : Nat) : ((-1 : Int) ^ q * (b : Int)).natAbs = b := by
  rw [Int.natAbs_mul, Int.natAbs_pow]; simp

/-- **Bonferroni.** `|∑_{r ≤ q} (-1)^r C(N, r) - 1_{N = 0}| ≤ C(N, q + 1)`. -/
theorem bonferroni (N q : Nat) :
    (altSum N q - if N = 0 then 1 else 0).natAbs ≤ binom N (q + 1) := by
  cases N with
  | zero => simp [altSum_zero]
  | succ n =>
    have e : ¬ (n + 1 = 0) := by omega
    rw [altSum_succ, ite_eq_right e, Int.sub_zero, natAbs_sign, binom]
    omega

end RandTri
