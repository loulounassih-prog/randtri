import GaoWormald.Marked

/-!
# Two marked vertices in one pocket (Lemma 3.4 of the paper)

The pockets `θ = node A B` of a marked vertex that contain a second marked vertex, at distance `δ`
on the left (inside `A`) or on the right (inside `B`), weigh at most
`Bk k = 75 (k + 1)^4 2^(-k) (2 q k + Mk k)`.

The proof is an induction on the length of the spine of `A` (or `B`): along the spine, either the
second vertex is deeper on the spine, or it is the apex of a spine node (two spines meet there), or
it sits in a piece hanging off the spine, where the one-vertex bound `Mk k` applies.
-/

open Finset

namespace GW

/-! ## Splitting double sums along two statistics -/

lemma sum4_comm {α β γ δ : Type*} (s : Finset α) (t : Finset β) (u : Finset γ) (v : Finset δ)
    (f : α → β → γ → δ → ℝ) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ x ∈ u, ∑ y ∈ v, f a b x y = ∑ x ∈ u, ∑ y ∈ v, ∑ a ∈ s, ∑ b ∈ t, f a b x y := by
  calc ∑ a ∈ s, ∑ b ∈ t, ∑ x ∈ u, ∑ y ∈ v, f a b x y
      = ∑ a ∈ s, ∑ x ∈ u, ∑ b ∈ t, ∑ y ∈ v, f a b x y := sum_congr rfl fun a _ => sum_comm
    _ = ∑ a ∈ s, ∑ x ∈ u, ∑ y ∈ v, ∑ b ∈ t, f a b x y :=
        sum_congr rfl fun a _ => sum_congr rfl fun x _ => sum_comm
    _ = ∑ x ∈ u, ∑ a ∈ s, ∑ y ∈ v, ∑ b ∈ t, f a b x y := sum_comm
    _ = ∑ x ∈ u, ∑ y ∈ v, ∑ a ∈ s, ∑ b ∈ t, f a b x y := sum_congr rfl fun x _ => sum_comm

lemma sum_sum_split {α β : Type*} (s : Finset α) (t : Finset β) (g : α → ℕ) (h : β → ℕ) (N : ℕ)
    (hg : ∀ a ∈ s, g a < N) (hh : ∀ b ∈ t, h b < N) (c : ℕ → ℕ → Prop) [DecidableRel c]
    (F : α → ℝ) (G : β → ℝ) :
    ∑ a ∈ s, ∑ b ∈ t, (if c (g a) (h b) then F a * G b else 0) =
      ∑ x ∈ range N, ∑ y ∈ range N, (if c x y then
        (∑ a ∈ s, if g a = x then F a else 0) * (∑ b ∈ t, if h b = y then G b else 0) else 0) := by
  have key : ∀ a ∈ s, ∀ b ∈ t, (if c (g a) (h b) then F a * G b else 0) =
      ∑ x ∈ range N, ∑ y ∈ range N,
        (if c x y then (if g a = x then F a else 0) * (if h b = y then G b else 0) else 0) := by
    intro a ha b hb
    have hx := mem_range.2 (hg a ha)
    have hy := mem_range.2 (hh b hb)
    symm
    calc ∑ x ∈ range N, ∑ y ∈ range N,
          (if c x y then (if g a = x then F a else 0) * (if h b = y then G b else 0) else 0)
        = ∑ y ∈ range N, (if c (g a) y then (if g a = g a then F a else 0) *
            (if h b = y then G b else 0) else 0) :=
          sum_eq_single_of_mem _ hx fun x _ hx' => sum_eq_zero fun y _ => by simp [Ne.symm hx']
      _ = (if c (g a) (h b) then (if g a = g a then F a else 0) *
            (if h b = h b then G b else 0) else 0) :=
          sum_eq_single_of_mem _ hy fun y _ hy' => by simp [Ne.symm hy']
      _ = _ := by simp
  rw [sum_congr rfl fun a ha => sum_congr rfl fun b hb => key a ha b hb, sum4_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  split_ifs with hc
  · rw [sum_mul_sum]
  · exact sum_eq_zero fun a _ => sum_eq_zero fun b _ => by simp

/-! ## A marked fringe subtree at a position depending only on the size -/

lemma sum_trees_mk_le (k a pos : ℕ) (hk : 1 ≤ k) :
    ∑ l ∈ trees a, (if mk k (fringeAt l pos) then wt l else 0) ≤ ζ a * Mk k := by
  have h1 := prob_mk_le a pos k hk
  rw [prob_eq_sum_wt] at h1
  have hz := ζ_pos a
  rw [div_le_iff₀ hz] at h1
  linarith

lemma sum_treesLt_mk_le (k N : ℕ) (hk : 1 ≤ k) (g : ℕ → ℕ) :
    ∑ l ∈ treesLt N, (if mk k (fringeAt l (g l.numNodes)) then wt l else 0) ≤ 2 * Mk k := by
  rw [sum_treesLt]
  have hM : 0 ≤ Mk k := by unfold Mk; have := q_pos k; have := Ck_nonneg k; positivity
  calc ∑ a ∈ range N, ∑ l ∈ trees a, (if mk k (fringeAt l (g l.numNodes)) then wt l else 0)
      = ∑ a ∈ range N, ∑ l ∈ trees a, (if mk k (fringeAt l (g a)) then wt l else 0) :=
        sum_congr rfl fun a _ => sum_congr rfl fun l hl => by rw [mem_trees.1 hl]
    _ ≤ ∑ a ∈ range N, ζ a * Mk k := sum_le_sum fun a _ => sum_trees_mk_le k a (g a) hk
    _ = (∑ a ∈ range N, ζ a) * Mk k := by rw [sum_mul]
    _ ≤ 2 * Mk k := mul_le_mul_of_nonneg_right (sum_ζ_le_two N) hM

lemma ite_wt_nonneg (P : Prop) [Decidable P] (t : BT) : 0 ≤ (if P then wt t else 0) := by
  split_ifs <;> simp [(wt_pos t).le]

/-! ## The left side: the second vertex lies in `A` -/

/-- Trees with fewer than `N` nodes, right spine `x`, and a marked fringe subtree at the position
`numNodes - δ`. -/
noncomputable def Gs (k N x δ : ℕ) : ℝ :=
  ∑ A ∈ treesLt N,
    if rightSpine A = x ∧ δ ≤ A.numNodes ∧ mk k (fringeAt A (A.numNodes - δ)) then wt A else 0

lemma Gs_le (k : ℕ) (hk : 1 ≤ k) (δ : ℕ) (hδ : 1 ≤ δ) (x N : ℕ) :
    Gs k N x δ ≤ x * (1 / 2 : ℝ) ^ x * (2 * q k + Mk k) := by
  have hc : 0 ≤ 2 * q k + Mk k := by
    unfold Mk; have := q_pos k; have := Ck_nonneg k; positivity
  induction x generalizing N with
  | zero =>
    refine le_of_eq (Eq.trans (sum_eq_zero fun A _ => ?_) (by ring))
    rw [if_neg]
    rintro ⟨h1, h2, -⟩
    rw [rightSpine_eq_zero.1 h1] at h2
    simp at h2; omega
  | succ x ih =>
    cases N with
    | zero => simp only [Gs, treesLt, range_zero, biUnion_empty, sum_empty]; positivity
    | succ N =>
      unfold Gs
      refine (sum_treesLt_succ_le N _ fun t => ite_wt_nonneg _ t).trans ?_
      rw [if_neg (by simp), zero_add]
      have hterm : ∀ l ∈ treesLt N, ∀ r ∈ treesLt N,
          (if rightSpine (.node () l r) = x + 1 ∧ δ ≤ (BinaryTree.node () l r).numNodes ∧
            mk k (fringeAt (.node () l r) ((BinaryTree.node () l r).numNodes - δ))
            then wt (.node () l r) else 0) ≤
          1 / 4 * (wt l * (if rightSpine r = x ∧ δ ≤ r.numNodes ∧
              mk k (fringeAt r (r.numNodes - δ)) then wt r else 0)) +
          1 / 4 * (if k ≤ rightSpine l + leftSpine r then
              wt l * (if rightSpine r = x then wt r else 0) else 0) +
          1 / 4 * ((if rightSpine r = x then wt r else 0) *
              (if mk k (fringeAt l (l.numNodes - (δ - r.numNodes - 1))) then wt l else 0)) := by
        intro l _ r _
        have h1 := ite_wt_nonneg (rightSpine r = x ∧ δ ≤ r.numNodes ∧
          mk k (fringeAt r (r.numNodes - δ))) r
        have h2 := ite_wt_nonneg (rightSpine r = x) r
        have h3 := ite_wt_nonneg (mk k (fringeAt l (l.numNodes - (δ - r.numNodes - 1)))) l
        have hl := (wt_pos l).le
        have hr := (wt_pos r).le
        have T1 : 0 ≤ 1 / 4 * (wt l * (if rightSpine r = x ∧ δ ≤ r.numNodes ∧
            mk k (fringeAt r (r.numNodes - δ)) then wt r else 0)) := by positivity
        have T2 : 0 ≤ 1 / 4 * (if k ≤ rightSpine l + leftSpine r then
            wt l * (if rightSpine r = x then wt r else 0) else 0) := by
          split_ifs <;> positivity
        have T3 : 0 ≤ 1 / 4 * ((if rightSpine r = x then wt r else 0) *
            (if mk k (fringeAt l (l.numNodes - (δ - r.numNodes - 1))) then wt l else 0)) := by
          positivity
        by_cases hcond : rightSpine (.node () l r) = x + 1 ∧
            δ ≤ (BinaryTree.node () l r).numNodes ∧
            mk k (fringeAt (.node () l r) ((BinaryTree.node () l r).numNodes - δ))
        · rw [if_pos hcond]
          obtain ⟨hx, hδ', hmk⟩ := hcond
          simp only [rightSpine_node, add_left_inj] at hx
          simp only [BinaryTree.numNodes] at hδ' hmk
          rw [wt_node]
          rcases lt_trichotomy (l.numNodes + r.numNodes + 1 - δ) l.numNodes with hp | hp | hp
          · rw [fringeAt_node_lt hp] at hmk
            rw [show l.numNodes + r.numNodes + 1 - δ = l.numNodes - (δ - r.numNodes - 1) by omega]
              at hmk
            have e3 : 1 / 4 * ((if rightSpine r = x then wt r else 0) *
                (if mk k (fringeAt l (l.numNodes - (δ - r.numNodes - 1))) then wt l else 0)) =
                1 / 4 * (wt l * wt r) := by rw [if_pos hx, if_pos hmk]; ring
            linarith
          · rw [hp, fringeAt_node_eq] at hmk
            simp only [mk, rootPair] at hmk
            have e2 : 1 / 4 * (if k ≤ rightSpine l + leftSpine r then
                wt l * (if rightSpine r = x then wt r else 0) else 0) = 1 / 4 * (wt l * wt r) := by
              rw [if_pos hmk, if_pos hx]
            linarith
          · rw [fringeAt_node_gt hp] at hmk
            rw [show l.numNodes + r.numNodes + 1 - δ - l.numNodes - 1 = r.numNodes - δ by omega]
              at hmk
            have e1 : 1 / 4 * (wt l * (if rightSpine r = x ∧ δ ≤ r.numNodes ∧
                mk k (fringeAt r (r.numNodes - δ)) then wt r else 0)) = 1 / 4 * (wt l * wt r) := by
              rw [if_pos ⟨hx, by omega, hmk⟩]
            linarith
        · rw [if_neg hcond]; linarith
      refine (sum_le_sum fun l hl => sum_le_sum fun r hr => hterm l hl r hr).trans ?_
      simp only [sum_add_distrib]
      -- first term
      have e1 : ∑ l ∈ treesLt N, ∑ r ∈ treesLt N, 1 / 4 * (wt l * (if rightSpine r = x ∧
          δ ≤ r.numNodes ∧ mk k (fringeAt r (r.numNodes - δ)) then wt r else 0)) =
          1 / 4 * ((∑ l ∈ treesLt N, wt l) * Gs k N x δ) := by
        rw [Gs, sum_mul_sum, mul_sum]
        exact sum_congr rfl fun l _ => by rw [mul_sum]
      have b1 : 1 / 4 * ((∑ l ∈ treesLt N, wt l) * Gs k N x δ) ≤
          1 / 4 * (2 * (x * (1 / 2 : ℝ) ^ x * (2 * q k + Mk k))) := by
        have hG : 0 ≤ Gs k N x δ := sum_nonneg fun A _ => ite_wt_nonneg _ A
        refine mul_le_mul_of_nonneg_left (mul_le_mul (sum_treesLt_wt_le N) (ih N) hG
          (by norm_num)) (by norm_num)
      -- second term: the apex of the spine node
      have hmapsl : ∀ l ∈ treesLt N, rightSpine l < N := fun l hl =>
        lt_of_le_of_lt (rightSpine_le l) (mem_treesLt.1 hl)
      have hmapsr : ∀ r ∈ treesLt N, leftSpine r < N := fun r hr =>
        lt_of_le_of_lt (leftSpine_le r) (mem_treesLt.1 hr)
      have e2 := sum_sum_split (treesLt N) (treesLt N) rightSpine leftSpine N hmapsl hmapsr
        (fun a b => k ≤ a + b) wt (fun r => if rightSpine r = x then wt r else 0)
      have b2 : ∑ l ∈ treesLt N, ∑ r ∈ treesLt N, 1 / 4 * (if k ≤ rightSpine l + leftSpine r then
          wt l * (if rightSpine r = x then wt r else 0) else 0) ≤ (1 / 2 : ℝ) ^ x * q k := by
        simp only [← mul_sum]
        rw [e2]
        calc 1 / 4 * ∑ a ∈ range N, ∑ b ∈ range N, (if k ≤ a + b then
              (∑ l ∈ treesLt N, if rightSpine l = a then wt l else 0) *
              (∑ r ∈ treesLt N, if leftSpine r = b then
                (if rightSpine r = x then wt r else 0) else 0) else 0)
            ≤ 1 / 4 * ∑ a ∈ range N, ∑ b ∈ range N, (1 / 2 : ℝ) ^ x *
                (if k ≤ a + b then (1 / 2 : ℝ) ^ (a + b) else 0) := by
              refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => sum_le_sum fun b _ => ?_)
                (by norm_num)
              split_ifs
              · have hA := sum_treesLt_rightSpine_le N a
                have hB : ∑ r ∈ treesLt N, (if leftSpine r = b then
                    (if rightSpine r = x then wt r else 0) else 0) ≤ (1 / 2 : ℝ) ^ (x + b) := by
                  refine le_trans (le_of_eq (sum_congr rfl fun r _ => ?_))
                    (sum_treesLt_two_spines_le N x b)
                  by_cases h1 : leftSpine r = b <;> by_cases h2 : rightSpine r = x <;> simp [h1, h2]
                calc (∑ l ∈ treesLt N, if rightSpine l = a then wt l else 0) *
                      (∑ r ∈ treesLt N, if leftSpine r = b then
                        (if rightSpine r = x then wt r else 0) else 0)
                    ≤ (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (x + b) :=
                      mul_le_mul hA hB (sum_nonneg fun r _ => by
                        split_ifs <;> simp [(wt_pos r).le]) (by positivity)
                  _ = (1 / 2 : ℝ) ^ x * (1 / 2 : ℝ) ^ (a + b) := by ring
              · simp
          _ = 1 / 4 * ((1 / 2 : ℝ) ^ x * ∑ a ∈ range N, ∑ b ∈ range N,
                (if k ≤ a + b then (1 / 2 : ℝ) ^ (a + b) else 0)) := by
              simp only [mul_sum]
          _ ≤ 1 / 4 * ((1 / 2 : ℝ) ^ x * (4 * q k)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_square_geom_le N k)
                (by positivity)) (by norm_num)
          _ = (1 / 2 : ℝ) ^ x * q k := by ring
      -- third term: a piece hanging off the spine
      have b3 : ∑ l ∈ treesLt N, ∑ r ∈ treesLt N, 1 / 4 * ((if rightSpine r = x then wt r else 0) *
          (if mk k (fringeAt l (l.numNodes - (δ - r.numNodes - 1))) then wt l else 0)) ≤
          (1 / 2 : ℝ) ^ (x + 1) * Mk k := by
        rw [sum_comm]
        calc ∑ r ∈ treesLt N, ∑ l ∈ treesLt N, 1 / 4 * ((if rightSpine r = x then wt r else 0) *
              (if mk k (fringeAt l (l.numNodes - (δ - r.numNodes - 1))) then wt l else 0))
            = ∑ r ∈ treesLt N, 1 / 4 * ((if rightSpine r = x then wt r else 0) *
                ∑ l ∈ treesLt N, (if mk k (fringeAt l (l.numNodes - (δ - r.numNodes - 1)))
                  then wt l else 0)) := by
              simp only [mul_sum]
          _ ≤ ∑ r ∈ treesLt N, 1 / 4 * ((if rightSpine r = x then wt r else 0) * (2 * Mk k)) :=
              sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (sum_treesLt_mk_le k N hk (fun a => a - (δ - r.numNodes - 1)))
                (ite_wt_nonneg _ r)) (by norm_num)
          _ = 1 / 4 * (2 * Mk k) * ∑ r ∈ treesLt N, (if rightSpine r = x then wt r else 0) := by
              rw [mul_sum]; exact sum_congr rfl fun r _ => by ring
          _ ≤ 1 / 4 * (2 * Mk k) * (1 / 2 : ℝ) ^ x :=
              mul_le_mul_of_nonneg_left (sum_treesLt_rightSpine_le N x)
                (by unfold Mk; have := q_pos k; have := Ck_nonneg k; positivity)
          _ = (1 / 2 : ℝ) ^ (x + 1) * Mk k := by ring
      rw [e1]
      calc 1 / 4 * ((∑ l ∈ treesLt N, wt l) * Gs k N x δ) + _ + _
          ≤ 1 / 4 * (2 * (x * (1 / 2 : ℝ) ^ x * (2 * q k + Mk k))) + (1 / 2 : ℝ) ^ x * q k +
              (1 / 2 : ℝ) ^ (x + 1) * Mk k := add_le_add (add_le_add b1 b2) b3
        _ = ((x + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (x + 1) * (2 * q k + Mk k) := by push_cast; ring

/-! ## The right side: the second vertex lies in `B` -/

/-- Trees with fewer than `N` nodes, left spine `y`, and a marked fringe subtree at position
`δ - 1`. -/
noncomputable def Hs (k N y δ : ℕ) : ℝ :=
  ∑ B ∈ treesLt N,
    if leftSpine B = y ∧ δ ≤ B.numNodes ∧ mk k (fringeAt B (δ - 1)) then wt B else 0

lemma Hs_le (k : ℕ) (hk : 1 ≤ k) (δ : ℕ) (hδ : 1 ≤ δ) (y N : ℕ) :
    Hs k N y δ ≤ y * (1 / 2 : ℝ) ^ y * (2 * q k + Mk k) := by
  have hc : 0 ≤ 2 * q k + Mk k := by
    unfold Mk; have := q_pos k; have := Ck_nonneg k; positivity
  induction y generalizing N with
  | zero =>
    refine le_of_eq (Eq.trans (sum_eq_zero fun B _ => ?_) (by ring))
    rw [if_neg]
    rintro ⟨h1, h2, -⟩
    rw [leftSpine_eq_zero.1 h1] at h2
    simp at h2; omega
  | succ y ih =>
    cases N with
    | zero => simp only [Hs, treesLt, range_zero, biUnion_empty, sum_empty]; positivity
    | succ N =>
      unfold Hs
      refine (sum_treesLt_succ_le N _ fun t => ite_wt_nonneg _ t).trans ?_
      rw [if_neg (by simp), zero_add]
      have hterm : ∀ l ∈ treesLt N, ∀ r ∈ treesLt N,
          (if leftSpine (.node () l r) = y + 1 ∧ δ ≤ (BinaryTree.node () l r).numNodes ∧
            mk k (fringeAt (.node () l r) (δ - 1)) then wt (.node () l r) else 0) ≤
          1 / 4 * ((if leftSpine l = y ∧ δ ≤ l.numNodes ∧ mk k (fringeAt l (δ - 1))
              then wt l else 0) * wt r) +
          1 / 4 * (if k ≤ rightSpine l + leftSpine r then
              (if leftSpine l = y then wt l else 0) * wt r else 0) +
          1 / 4 * ((if leftSpine l = y then wt l else 0) *
              (if mk k (fringeAt r (δ - l.numNodes - 2)) then wt r else 0)) := by
        intro l _ r _
        have h1 := ite_wt_nonneg (leftSpine l = y ∧ δ ≤ l.numNodes ∧ mk k (fringeAt l (δ - 1))) l
        have h2 := ite_wt_nonneg (leftSpine l = y) l
        have h3 := ite_wt_nonneg (mk k (fringeAt r (δ - l.numNodes - 2))) r
        have hl := (wt_pos l).le
        have hr := (wt_pos r).le
        have T1 : 0 ≤ 1 / 4 * ((if leftSpine l = y ∧ δ ≤ l.numNodes ∧ mk k (fringeAt l (δ - 1))
              then wt l else 0) * wt r) := by positivity
        have T2 : 0 ≤ 1 / 4 * (if k ≤ rightSpine l + leftSpine r then
              (if leftSpine l = y then wt l else 0) * wt r else 0) := by
          split_ifs <;> positivity
        have T3 : 0 ≤ 1 / 4 * ((if leftSpine l = y then wt l else 0) *
              (if mk k (fringeAt r (δ - l.numNodes - 2)) then wt r else 0)) := by positivity
        by_cases hcond : leftSpine (.node () l r) = y + 1 ∧
            δ ≤ (BinaryTree.node () l r).numNodes ∧ mk k (fringeAt (.node () l r) (δ - 1))
        · rw [if_pos hcond]
          obtain ⟨hy, hδ', hmk⟩ := hcond
          simp only [leftSpine_node, add_left_inj] at hy
          simp only [BinaryTree.numNodes] at hδ'
          rw [wt_node]
          rcases lt_trichotomy (δ - 1) l.numNodes with hp | hp | hp
          · rw [fringeAt_node_lt hp] at hmk
            have e1 : 1 / 4 * ((if leftSpine l = y ∧ δ ≤ l.numNodes ∧ mk k (fringeAt l (δ - 1))
                then wt l else 0) * wt r) = 1 / 4 * (wt l * wt r) := by
              rw [if_pos ⟨hy, by omega, hmk⟩]
            linarith
          · rw [hp, fringeAt_node_eq] at hmk
            simp only [mk, rootPair] at hmk
            have e2 : 1 / 4 * (if k ≤ rightSpine l + leftSpine r then
                (if leftSpine l = y then wt l else 0) * wt r else 0) = 1 / 4 * (wt l * wt r) := by
              rw [if_pos hmk, if_pos hy]
            linarith
          · rw [fringeAt_node_gt hp] at hmk
            rw [show δ - 1 - l.numNodes - 1 = δ - l.numNodes - 2 by omega] at hmk
            have e3 : 1 / 4 * ((if leftSpine l = y then wt l else 0) *
                (if mk k (fringeAt r (δ - l.numNodes - 2)) then wt r else 0)) =
                1 / 4 * (wt l * wt r) := by rw [if_pos hy, if_pos hmk]
            linarith
        · rw [if_neg hcond]; linarith
      refine (sum_le_sum fun l hl => sum_le_sum fun r hr => hterm l hl r hr).trans ?_
      simp only [sum_add_distrib]
      have e1 : ∑ l ∈ treesLt N, ∑ r ∈ treesLt N, 1 / 4 * ((if leftSpine l = y ∧ δ ≤ l.numNodes ∧
          mk k (fringeAt l (δ - 1)) then wt l else 0) * wt r) =
          1 / 4 * (Hs k N y δ * (∑ r ∈ treesLt N, wt r)) := by
        rw [Hs, sum_mul_sum, mul_sum]
        exact sum_congr rfl fun l _ => by rw [mul_sum]
      have b1 : 1 / 4 * (Hs k N y δ * (∑ r ∈ treesLt N, wt r)) ≤
          1 / 4 * ((y * (1 / 2 : ℝ) ^ y * (2 * q k + Mk k)) * 2) := by
        have hH : 0 ≤ Hs k N y δ := sum_nonneg fun B _ => ite_wt_nonneg _ B
        refine mul_le_mul_of_nonneg_left (mul_le_mul (ih N) (sum_treesLt_wt_le N)
          (sum_nonneg fun r _ => (wt_pos r).le) (by positivity)) (by norm_num)
      have hmapsl : ∀ l ∈ treesLt N, rightSpine l < N := fun l hl =>
        lt_of_le_of_lt (rightSpine_le l) (mem_treesLt.1 hl)
      have hmapsr : ∀ r ∈ treesLt N, leftSpine r < N := fun r hr =>
        lt_of_le_of_lt (leftSpine_le r) (mem_treesLt.1 hr)
      have e2 := sum_sum_split (treesLt N) (treesLt N) rightSpine leftSpine N hmapsl hmapsr
        (fun a b => k ≤ a + b) (fun l => if leftSpine l = y then wt l else 0) wt
      have b2 : ∑ l ∈ treesLt N, ∑ r ∈ treesLt N, 1 / 4 * (if k ≤ rightSpine l + leftSpine r then
          (if leftSpine l = y then wt l else 0) * wt r else 0) ≤ (1 / 2 : ℝ) ^ y * q k := by
        simp only [← mul_sum]
        rw [e2]
        calc 1 / 4 * ∑ a ∈ range N, ∑ b ∈ range N, (if k ≤ a + b then
              (∑ l ∈ treesLt N, if rightSpine l = a then
                (if leftSpine l = y then wt l else 0) else 0) *
              (∑ r ∈ treesLt N, if leftSpine r = b then wt r else 0) else 0)
            ≤ 1 / 4 * ∑ a ∈ range N, ∑ b ∈ range N, (1 / 2 : ℝ) ^ y *
                (if k ≤ a + b then (1 / 2 : ℝ) ^ (a + b) else 0) := by
              refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => sum_le_sum fun b _ => ?_)
                (by norm_num)
              split_ifs
              · have hB := sum_treesLt_leftSpine_le N b
                have hA : ∑ l ∈ treesLt N, (if rightSpine l = a then
                    (if leftSpine l = y then wt l else 0) else 0) ≤ (1 / 2 : ℝ) ^ (a + y) := by
                  refine le_trans (le_of_eq (sum_congr rfl fun l _ => ?_))
                    (sum_treesLt_two_spines_le N a y)
                  by_cases h1 : rightSpine l = a <;> by_cases h2 : leftSpine l = y <;> simp [h1, h2]
                calc (∑ l ∈ treesLt N, if rightSpine l = a then
                      (if leftSpine l = y then wt l else 0) else 0) *
                      (∑ r ∈ treesLt N, if leftSpine r = b then wt r else 0)
                    ≤ (1 / 2 : ℝ) ^ (a + y) * (1 / 2 : ℝ) ^ b :=
                      mul_le_mul hA hB (sum_nonneg fun r _ => ite_wt_nonneg _ r) (by positivity)
                  _ = (1 / 2 : ℝ) ^ y * (1 / 2 : ℝ) ^ (a + b) := by ring
              · simp
          _ = 1 / 4 * ((1 / 2 : ℝ) ^ y * ∑ a ∈ range N, ∑ b ∈ range N,
                (if k ≤ a + b then (1 / 2 : ℝ) ^ (a + b) else 0)) := by
              simp only [mul_sum]
          _ ≤ 1 / 4 * ((1 / 2 : ℝ) ^ y * (4 * q k)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_square_geom_le N k)
                (by positivity)) (by norm_num)
          _ = (1 / 2 : ℝ) ^ y * q k := by ring
      have b3 : ∑ l ∈ treesLt N, ∑ r ∈ treesLt N, 1 / 4 * ((if leftSpine l = y then wt l else 0) *
          (if mk k (fringeAt r (δ - l.numNodes - 2)) then wt r else 0)) ≤
          (1 / 2 : ℝ) ^ (y + 1) * Mk k := by
        calc ∑ l ∈ treesLt N, ∑ r ∈ treesLt N, 1 / 4 * ((if leftSpine l = y then wt l else 0) *
              (if mk k (fringeAt r (δ - l.numNodes - 2)) then wt r else 0))
            = ∑ l ∈ treesLt N, 1 / 4 * ((if leftSpine l = y then wt l else 0) *
                ∑ r ∈ treesLt N, (if mk k (fringeAt r (δ - l.numNodes - 2)) then wt r else 0)) := by
              simp only [mul_sum]
          _ ≤ ∑ l ∈ treesLt N, 1 / 4 * ((if leftSpine l = y then wt l else 0) * (2 * Mk k)) :=
              sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (sum_treesLt_mk_le k N hk (fun _ => δ - l.numNodes - 2))
                (ite_wt_nonneg _ l)) (by norm_num)
          _ = 1 / 4 * (2 * Mk k) * ∑ l ∈ treesLt N, (if leftSpine l = y then wt l else 0) := by
              rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
          _ ≤ 1 / 4 * (2 * Mk k) * (1 / 2 : ℝ) ^ y :=
              mul_le_mul_of_nonneg_left (sum_treesLt_leftSpine_le N y)
                (by unfold Mk; have := q_pos k; have := Ck_nonneg k; positivity)
          _ = (1 / 2 : ℝ) ^ (y + 1) * Mk k := by ring
      rw [e1]
      calc 1 / 4 * (Hs k N y δ * (∑ r ∈ treesLt N, wt r)) + _ + _
          ≤ 1 / 4 * ((y * (1 / 2 : ℝ) ^ y * (2 * q k + Mk k)) * 2) + (1 / 2 : ℝ) ^ y * q k +
              (1 / 2 : ℝ) ^ (y + 1) * Mk k := add_le_add (add_le_add b1 b2) b3
        _ = ((y + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (y + 1) * (2 * q k + Mk k) := by push_cast; ring

/-! ## Pockets containing two marked vertices -/

/-- The bound of Lemma 3.4. -/
noncomputable def Bk (k : ℕ) : ℝ := 75 * ((k : ℝ) + 1) ^ 4 / 2 ^ k * (2 * q k + Mk k)

/-- Left children and right children. -/
def lc : BT → BT
  | .nil => .nil
  | .node _ l _ => l

def rc : BT → BT
  | .nil => .nil
  | .node _ _ r => r

@[simp] lemma lc_node (l r : BT) : lc (.node () l r) = l := rfl
@[simp] lemma rc_node (l r : BT) : rc (.node () l r) = r := rfl

lemma mk_node (k : ℕ) (A B : BT) : mk k (.node () A B) ↔ k ≤ rightSpine A + leftSpine B := Iff.rfl

lemma Mk_nonneg (k : ℕ) : 0 ≤ Mk k := by
  unfold Mk; have := q_pos k; have := Ck_nonneg k; positivity

lemma Bk_nonneg (k : ℕ) : 0 ≤ Bk k := by
  unfold Bk; have := q_pos k; have := Mk_nonneg k; positivity

/-- The final square sum of Lemma 3.4. -/
lemma sum_square_Bk (L k : ℕ) (P Q : ℕ → ℝ)
    (hPQ : ∀ x y, k ≤ x + y → P x * Q y ≤ (2 * q k + Mk k) *
      (((x + y : ℕ) : ℝ) ^ 3 * (1 / 2 : ℝ) ^ (x + y))) :
    1 / 4 * ∑ x ∈ range L, ∑ y ∈ range L, (if k ≤ x + y then P x * Q y else 0) ≤ Bk k := by
  have hc : 0 ≤ 2 * q k + Mk k := by have := q_pos k; have := Mk_nonneg k; positivity
  calc 1 / 4 * ∑ x ∈ range L, ∑ y ∈ range L, (if k ≤ x + y then P x * Q y else 0)
      ≤ 1 / 4 * ∑ x ∈ range L, ∑ y ∈ range L, (2 * q k + Mk k) *
          (if k ≤ x + y then ((x + y : ℕ) : ℝ) ^ 3 * (1 / 2 : ℝ) ^ (x + y) else 0) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => sum_le_sum fun y _ => by
          split_ifs with h
          · exact hPQ x y h
          · simp) (by norm_num)
    _ = 1 / 4 * ((2 * q k + Mk k) * ∑ x ∈ range L, ∑ y ∈ range L,
          (if k ≤ x + y then ((x + y : ℕ) : ℝ) ^ 3 * (1 / 2 : ℝ) ^ (x + y) else 0)) := by
        simp only [mul_sum]
    _ ≤ 1 / 4 * ((2 * q k + Mk k) * (300 * ((k : ℝ) + 1) ^ 4 / 2 ^ k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_square_cube_le L k) hc)
          (by norm_num)
    _ = Bk k := by unfold Bk; ring

lemma le_cube_of_one_le {a b : ℕ} (h : 1 ≤ a + b) : (a : ℝ) ≤ ((a + b : ℕ) : ℝ) ^ 3 := by
  have h1 : (1 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast h
  have h2 : (a : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right a b
  have h3 : ((a + b : ℕ) : ℝ) ≤ ((a + b : ℕ) : ℝ) ^ 3 := by
    calc ((a + b : ℕ) : ℝ) = ((a + b : ℕ) : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ ((a + b : ℕ) : ℝ) ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
  linarith

/-- Pockets containing a second marked vertex at distance `δ` on the left. -/
lemma sum_DPA_le (k L δ : ℕ) (hk : 1 ≤ k) (hδ : 1 ≤ δ) :
    ∑ θ ∈ treesLt (L + 1), (if mk k θ ∧ δ ≤ (lc θ).numNodes ∧
      mk k (fringeAt (lc θ) ((lc θ).numNodes - δ)) then wt θ else 0) ≤ Bk k := by
  refine (sum_treesLt_succ_le L _ fun t => ite_wt_nonneg _ t).trans ?_
  rw [if_neg (fun h => not_mk_nil hk h.1), zero_add]
  set F : BT → ℝ := fun A =>
    if δ ≤ A.numNodes ∧ mk k (fringeAt A (A.numNodes - δ)) then wt A else 0 with hF
  have e : ∀ A ∈ treesLt L, ∀ B ∈ treesLt L, (if mk k (.node () A B) ∧
      δ ≤ (lc (.node () A B)).numNodes ∧
      mk k (fringeAt (lc (.node () A B)) ((lc (.node () A B)).numNodes - δ))
      then wt (.node () A B) else 0) =
      1 / 4 * (if k ≤ rightSpine A + leftSpine B then F A * wt B else 0) := by
    intro A _ B _
    simp only [lc_node, mk_node, wt_node, hF]
    by_cases h1 : k ≤ rightSpine A + leftSpine B <;>
      by_cases h2 : δ ≤ A.numNodes ∧ mk k (fringeAt A (A.numNodes - δ)) <;>
      simp [h1, h2]
  rw [sum_congr rfl fun A hA => sum_congr rfl fun B hB => e A hA B hB]
  simp only [← mul_sum]
  have hmapsl : ∀ l ∈ treesLt L, rightSpine l < L := fun l hl =>
    lt_of_le_of_lt (rightSpine_le l) (mem_treesLt.1 hl)
  have hmapsr : ∀ r ∈ treesLt L, leftSpine r < L := fun r hr =>
    lt_of_le_of_lt (leftSpine_le r) (mem_treesLt.1 hr)
  rw [sum_sum_split (treesLt L) (treesLt L) rightSpine leftSpine L hmapsl hmapsr
    (fun a b => k ≤ a + b) F wt]
  have hG : ∀ x, (∑ A ∈ treesLt L, if rightSpine A = x then F A else 0) = Gs k L x δ := by
    intro x
    refine sum_congr rfl fun A _ => ?_
    simp only [hF]
    by_cases h1 : rightSpine A = x <;>
      by_cases h2 : δ ≤ A.numNodes ∧ mk k (fringeAt A (A.numNodes - δ)) <;> simp [h1, h2]
  simp only [hG]
  exact sum_square_Bk L k (fun x => Gs k L x δ)
    (fun y => ∑ B ∈ treesLt L, if leftSpine B = y then wt B else 0) (by
      intro x y hxy
      have h1 := Gs_le k hk δ hδ x L
      have h2 := sum_treesLt_leftSpine_le L y
      have h3 := le_cube_of_one_le (show 1 ≤ x + y by omega)
      have hGn : 0 ≤ Gs k L x δ := sum_nonneg fun A _ => ite_wt_nonneg _ A
      have hc : 0 ≤ 2 * q k + Mk k := by have := q_pos k; have := Mk_nonneg k; positivity
      calc Gs k L x δ * (∑ B ∈ treesLt L, if leftSpine B = y then wt B else 0)
          ≤ (x * (1 / 2 : ℝ) ^ x * (2 * q k + Mk k)) * (1 / 2 : ℝ) ^ y :=
            mul_le_mul h1 h2 (sum_nonneg fun B _ => ite_wt_nonneg _ B) (by positivity)
        _ = (2 * q k + Mk k) * ((x : ℝ) * (1 / 2 : ℝ) ^ (x + y)) := by ring
        _ ≤ (2 * q k + Mk k) * ((((x + y : ℕ) : ℝ)) ^ 3 * (1 / 2 : ℝ) ^ (x + y)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (by positivity)) hc)

/-- Pockets containing a second marked vertex at distance `δ` on the right. -/
lemma sum_DPB_le (k L δ : ℕ) (hk : 1 ≤ k) (hδ : 1 ≤ δ) :
    ∑ θ ∈ treesLt (L + 1), (if mk k θ ∧ δ ≤ (rc θ).numNodes ∧
      mk k (fringeAt (rc θ) (δ - 1)) then wt θ else 0) ≤ Bk k := by
  refine (sum_treesLt_succ_le L _ fun t => ite_wt_nonneg _ t).trans ?_
  rw [if_neg (fun h => not_mk_nil hk h.1), zero_add]
  set G : BT → ℝ := fun B =>
    if δ ≤ B.numNodes ∧ mk k (fringeAt B (δ - 1)) then wt B else 0 with hG
  have e : ∀ A ∈ treesLt L, ∀ B ∈ treesLt L, (if mk k (.node () A B) ∧
      δ ≤ (rc (.node () A B)).numNodes ∧ mk k (fringeAt (rc (.node () A B)) (δ - 1))
      then wt (.node () A B) else 0) =
      1 / 4 * (if k ≤ rightSpine A + leftSpine B then wt A * G B else 0) := by
    intro A _ B _
    simp only [rc_node, mk_node, wt_node, hG]
    by_cases h1 : k ≤ rightSpine A + leftSpine B <;>
      by_cases h2 : δ ≤ B.numNodes ∧ mk k (fringeAt B (δ - 1)) <;>
      simp [h1, h2]
  rw [sum_congr rfl fun A hA => sum_congr rfl fun B hB => e A hA B hB]
  simp only [← mul_sum]
  have hmapsl : ∀ l ∈ treesLt L, rightSpine l < L := fun l hl =>
    lt_of_le_of_lt (rightSpine_le l) (mem_treesLt.1 hl)
  have hmapsr : ∀ r ∈ treesLt L, leftSpine r < L := fun r hr =>
    lt_of_le_of_lt (leftSpine_le r) (mem_treesLt.1 hr)
  rw [sum_sum_split (treesLt L) (treesLt L) rightSpine leftSpine L hmapsl hmapsr
    (fun a b => k ≤ a + b) wt G]
  have hH : ∀ y, (∑ B ∈ treesLt L, if leftSpine B = y then G B else 0) = Hs k L y δ := by
    intro y
    refine sum_congr rfl fun B _ => ?_
    simp only [hG]
    by_cases h1 : leftSpine B = y <;>
      by_cases h2 : δ ≤ B.numNodes ∧ mk k (fringeAt B (δ - 1)) <;> simp [h1, h2]
  simp only [hH]
  exact sum_square_Bk L k (fun x => ∑ A ∈ treesLt L, if rightSpine A = x then wt A else 0)
    (fun y => Hs k L y δ) (by
      intro x y hxy
      have h1 := Hs_le k hk δ hδ y L
      have h2 := sum_treesLt_rightSpine_le L x
      have h3 := le_cube_of_one_le (show 1 ≤ y + x by omega)
      rw [add_comm y x] at h3
      have hHn : 0 ≤ Hs k L y δ := sum_nonneg fun B _ => ite_wt_nonneg _ B
      have hc : 0 ≤ 2 * q k + Mk k := by have := q_pos k; have := Mk_nonneg k; positivity
      calc (∑ A ∈ treesLt L, if rightSpine A = x then wt A else 0) * Hs k L y δ
          ≤ (1 / 2 : ℝ) ^ x * (y * (1 / 2 : ℝ) ^ y * (2 * q k + Mk k)) :=
            mul_le_mul h2 h1 hHn (by positivity)
        _ = (2 * q k + Mk k) * ((y : ℝ) * (1 / 2 : ℝ) ^ (x + y)) := by ring
        _ ≤ (2 * q k + Mk k) * ((((x + y : ℕ) : ℝ)) ^ 3 * (1 / 2 : ℝ) ^ (x + y)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (by positivity)) hc)

end GW
