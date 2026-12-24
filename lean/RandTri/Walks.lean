/-!
# Deterministic facts on the walks of the paper

* `reading`          : Proposition 3.2, first assertion (the backward walk reads the degrees);
* `shifted_walk`     : step (iii) of Lemma 4.9 (two points);
* `strictAnti_zero`  : step (ii) of Lemma 4.9;
* `reversal`         : the time reversal of Lemma 4.1 (i);
* `cyclic_lemma`     : the cyclic lemma (Lemma 3.1): exactly one rotation is a tree.
-/
namespace RandTri

/-- Partial sums of `ξ - 1`: `S ξ i` is the value after reading the letters `0, …, i - 1`. -/
def S (ξ : Nat → Nat) : Nat → Int
  | 0 => 0
  | i + 1 => S ξ i + (ξ i : Int) - 1

theorem S_succ (ξ : Nat → Nat) (i : Nat) : S ξ (i + 1) = S ξ i + (ξ i : Int) - 1 := rfl

/-- `EndsAt ξ s i`: the subtree that starts at the letter `s` consists of the letters
`s, …, i - 1`. In the notation of the paper, `e(s) = i - 1`. -/
def EndsAt (ξ : Nat → Nat) (s i : Nat) : Prop :=
  s < i ∧ S ξ i = S ξ s - 1 ∧ ∀ q, q < i → s < q → S ξ s ≤ S ξ q

instance (ξ : Nat → Nat) (s i : Nat) : Decidable (EndsAt ξ s i) := by
  unfold EndsAt; infer_instance

/-- The backward walk from the letter `p`: it reads `p - 1, p - 2, …` with steps `1 - ξ`. -/
def B (ξ : Nat → Nat) (p : Nat) : Nat → Int
  | 0 => 0
  | r + 1 => B ξ p r + 1 - (ξ (p - (r + 1)) : Int)

theorem B_eq (ξ : Nat → Nat) (p : Nat) : ∀ r, r ≤ p → B ξ p r = S ξ (p - r) - S ξ p
  | 0, _ => by simp [B]
  | r + 1, h => by
    have ih := B_eq ξ p r (by omega)
    have e : p - r = (p - (r + 1)) + 1 := by omega
    rw [e] at ih
    simp only [B, ih, S]
    omega

/-- **Proposition 3.2 (reading).** Let `p` be a leaf. The subtree of `p - r` ends at `p` if and
only if the backward walk from `p` is at `0` at time `r` and was never negative before. -/
theorem reading (ξ : Nat → Nat) (p r : Nat) (hr : r ≤ p) (leaf : ξ p = 0) :
    EndsAt ξ (p - r) (p + 1) ↔ B ξ p r = 0 ∧ ∀ r', r' < r → 0 ≤ B ξ p r' := by
  have hp : S ξ (p + 1) = S ξ p - 1 := by simp [S, leaf]
  have hB := B_eq ξ p r hr
  constructor
  · rintro ⟨_, h2, h3⟩
    refine ⟨by omega, fun r' hr' => ?_⟩
    have := h3 (p - r') (by omega) (by omega)
    have := B_eq ξ p r' (by omega)
    omega
  · rintro ⟨h0, h1⟩
    refine ⟨by omega, by omega, fun q hq hs => ?_⟩
    have a := h1 (p - q) (by omega)
    have b := B_eq ξ p (p - q) (by omega)
    have e : p - (p - q) = q := by omega
    rw [e] at b
    omega

/-- **Lemma 4.9, step (iii).** In the zone read by the first walk `b` (non-negative before its
death at time `T`), a second walk equals `v + b` with `v ≥ 1`. It can be at `0` only at time `T`. -/
theorem shifted_walk (b V : Nat → Int) (v : Int) (T : Nat) (hv : 1 ≤ v)
    (hb : ∀ r, r < T → 0 ≤ b r) (hV : ∀ r, r ≤ T → V r = v + b r) :
    ∀ r, r ≤ T → V r = 0 → r = T := by
  intro r hr h0
  by_cases h : r = T
  · exact h
  · have := hb r (by omega)
    have := hV r hr
    omega

/-- **Lemma 4.9, step (ii).** A strictly decreasing walk is at `0` at most once. -/
theorem strictAnti_zero (V : Nat → Int) (n : Nat) (h : ∀ r, r < n → V (r + 1) < V r) :
    ∀ a b, a ≤ n → b ≤ n → V a = 0 → V b = 0 → a = b := by
  have mono : ∀ d a, a + d ≤ n → V (a + d) + d ≤ V a := by
    intro d
    induction d with
    | zero => intro a _; simp
    | succ d ih =>
      intro a had
      have h1 := ih a (by omega)
      have h2 := h (a + d) (by omega)
      have e : a + (d + 1) = a + d + 1 := by omega
      rw [e]; omega
  intro a b ha hb h0 h1
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · have := mono (b - a) a (by omega)
    have e : a + (b - a) = b := by omega
    rw [e] at this; omega
  · exact hab
  · have := mono (a - b) b (by omega)
    have e : b + (a - b) = a := by omega
    rw [e] at this; omega

/-- **Lemma 4.1 (i), time reversal.** Let `b` be a path of length `m` from `0` to `0`, and
`b' j = b m - b (m - j)` the reversed path (its steps are those of `b` in reverse order).
Then `b` stays `≥ 1` strictly between its ends if and only if `b'` stays `≤ -1`. -/
theorem reversal (b b' : Nat → Int) (m : Nat) (hm : b m = 0)
    (hrev : ∀ j, j ≤ m → b' j = b m - b (m - j)) :
    (∀ j, 0 < j → j < m → 1 ≤ b j) ↔ (∀ j, 0 < j → j < m → b' j ≤ -1) := by
  constructor
  · intro h j h0 h1
    have := h (m - j) (by omega) (by omega)
    have := hrev j (by omega)
    omega
  · intro h j h0 h1
    have a := h (m - j) (by omega) (by omega)
    have c := hrev (m - j) (by omega)
    have e : m - (m - j) = j := by omega
    rw [e] at c
    omega

/-- The rotation that starts at `k` is a Łukasiewicz word of length `m`: partial sums are
non-negative before the end (they equal `-1` at the end by periodicity). -/
def GoodStart (ξ : Nat → Nat) (m k : Nat) : Prop := ∀ j, j < m → S ξ k ≤ S ξ (k + j)

theorem S_period (ξ : Nat → Nat) (m : Nat) (per : ∀ i, ξ (i + m) = ξ i) (hs : S ξ m = -1) :
    ∀ i, S ξ (i + m) = S ξ i - 1
  | 0 => by simp [S, hs]
  | i + 1 => by
    have ih := S_period ξ m per hs i
    have e : i + 1 + m = (i + m) + 1 := by omega
    rw [e]; simp only [S, ih, per]; omega

/-- A first minimum exists. -/
theorem first_min (f : Nat → Int) : ∀ m, 0 < m →
    ∃ k, k < m ∧ (∀ j, j < m → f k ≤ f j) ∧ ∀ j, j < k → f k < f j
  | 1, _ => by
    refine ⟨0, by omega, fun j hj => ?_, fun j hj => by omega⟩
    have : j = 0 := by omega
    subst this; omega
  | m + 2, _ => by
    obtain ⟨k, hk, h1, h2⟩ := first_min f (m + 1) (by omega)
    by_cases h : f (m + 1) < f k
    · refine ⟨m + 1, by omega, fun j hj => ?_, fun j hj => ?_⟩
      · by_cases e : j = m + 1
        · subst e; omega
        · have := h1 j (by omega); omega
      · have := h1 j (by omega); omega
    · refine ⟨k, by omega, fun j hj => ?_, h2⟩
      by_cases e : j = m + 1
      · subst e; omega
      · exact h1 j (by omega)

/-- **Lemma 3.1 (cyclic lemma).** Among the `m` rotations of a word of `m` letters with
`∑ (ξ - 1) = -1`, exactly one is the Łukasiewicz word of a plane tree. -/
theorem cyclic_lemma (ξ : Nat → Nat) (m : Nat) (hm : 0 < m)
    (per : ∀ i, ξ (i + m) = ξ i) (hs : S ξ m = -1) :
    ∃ k, (k < m ∧ GoodStart ξ m k) ∧ ∀ k', k' < m ∧ GoodStart ξ m k' → k' = k := by
  have P := S_period ξ m per hs
  obtain ⟨k, hk, h1, h2⟩ := first_min (S ξ) m hm
  have good : GoodStart ξ m k := by
    intro j hj
    by_cases h : k + j < m
    · exact h1 _ h
    · have a := h2 (k + j - m) (by omega)
      have b := P (k + j - m)
      have e : k + j - m + m = k + j := by omega
      rw [e] at b; omega
  have key : ∀ a b, a < b → b < m → GoodStart ξ m a → GoodStart ξ m b → False := by
    intro a b hab hb ha hb'
    have h3 := ha (b - a) (by omega)
    have h4 := hb' (a + m - b) (by omega)
    have e1 : a + (b - a) = b := by omega
    have e2 : b + (a + m - b) = a + m := by omega
    rw [e1] at h3; rw [e2, P a] at h4; omega
  refine ⟨k, ⟨hk, good⟩, fun k' ⟨hk', g'⟩ => ?_⟩
  rcases Nat.lt_trichotomy k' k with h | h | h
  · exact (key k' k h hk g' good).elim
  · exact h
  · exact (key k k' h hk' good g').elim

end RandTri
