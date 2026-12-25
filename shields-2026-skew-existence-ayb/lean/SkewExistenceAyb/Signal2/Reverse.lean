/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Signal2.Cuts

/-!
# The exchanged and the reversed orders

`subsec:alternating` of `shields-2026-skew-existence-ayb.tex`: the data before the first odd offset
are carried to the exchanged order `(G, F)`, with `ε` replaced by `-ε`, and to the reversed direct
order `(G*, F^*)`, with the same `ε`.
-/

namespace SkewExistenceAyb.Signal2

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Induction SkewExistenceAyb.Layers SkewExistenceAyb.Coefficient
  SkewExistenceAyb.Signal Function
open PowerSeries (coeff X)

variable {F B F' B' : Diagram} {N m n Q t q₀ s : ℕ} {h : Coequal F B N} {X' Y' : ℕ → ℕ → HField}
  {ε : HField} {φ : PowerSeries HField}

/-- Negation, with a transposition if `b`. -/
noncomputable def flip (b : Bool) (M : ℕ → ℕ → HField) (i j : ℕ) : HField :=
  if b then -M j i else -M i j

theorem substXY_flip (ψ : PowerSeries HField) (b : Bool) (M : ℕ → ℕ → HField) :
    substXY ψ (flip b M) = flip b (substXY ψ M) := by
  funext i j
  cases b
  · simp only [substXY, flip, Bool.false_eq_true, ite_false, mul_neg, sum_neg_distrib]
  · simp only [substXY, flip, ite_true, mul_neg, sum_neg_distrib]
    rw [sum_comm]
    exact congrArg Neg.neg (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)

theorem changed_flip {X Y X₁ Y₁ : ℕ → ℕ → HField} (c : Changed X Y X₁ Y₁) (b b' : Bool) :
    Changed (flip b X) (flip b' Y) (flip b X₁) (flip b' Y₁) := by
  induction c with
  | refl => exact .refl
  | step θ r hr _ ih =>
    have := Changed.step θ r hr ih
    rwa [substXY_flip, substXY_flip] at this

/-- Both first diagonals are skew. -/
theorem diag_skew (d : Offsets h m n Q t q₀ X' Y' ε φ s) :
    (∀ i ≤ m, ent h.xM (m - i) i = -ent h.xM i (m - i)) ∧
      ∀ i ≤ n, ent h.turn.xM (n - i) i = -ent h.turn.xM i (n - i) := by
  obtain ⟨skA, skB, -⟩ := h.lowest_data d.data.mN d.data.nN d.data.vX d.data.vY
  have key : ∀ (M : ℕ → ℕ → HField) (k : ℕ),
      SkewExistenceAyb.SkewList (intList (diagList M k)) k →
      ∀ i ≤ k, M (k - i) i = -M i (k - i) := by
    intro M k sk i ik
    have := sk.odd i
    rw [← Nat.cast_sub ik] at this
    simp only [intList, Int.natCast_nonneg, ite_true, Int.toNat_natCast, diagList,
      ite_eq_left ik, ite_eq_left (Nat.sub_le k i), Nat.sub_sub_self ik] at this
    exact this
  exact ⟨key _ _ skA, key _ _ skB⟩

/-- The data carried along `flip`. -/
private theorem transport (d : Offsets h m n Q t q₀ X' Y' ε φ s) (h' : Coequal F' B' N)
    (b : Bool) (eX : ent h'.xM = flip b (ent h.xM))
    (eY : ent h'.turn.xM = flip (!b) (ent h.turn.xM))
    (lag : uA h'.left 1 ≠ uA h'.right 1) :
    Offsets h' m n Q t q₀ (flip b X') (flip (!b) Y') (if b then ε else -ε) φ s := by
  have Q2 := d.two_le_Q
  have Qm : 2 * Q + 1 ≤ m := d.data.double
  have mN := d.mN
  have tn : t < Q := d.data.order
  have nm := d.nm
  have Nodd : Odd N := by
    have : N = N - m + m := by omega
    rw [this]
    exact d.odd_deficit.add_even d.even_m
  have tn' : t ≤ n := by
    by_contra c
    refine d.data.activeY ?_
    rw [Nat.sub_eq_zero_of_le (by omega : n ≤ t)]
    unfold ent
    split_ifs
    exacts [h.turn.xM_zero_col _, rfl]
  obtain ⟨skX, skY⟩ := diag_skew d
  -- the diagonals change at most by a sign
  have dX : ∃ σ : HField, σ ≠ 0 ∧ ∀ i ≤ m, ent h'.xM i (m - i) = σ * ent h.xM i (m - i) := by
    rw [eX]
    cases b
    · exact ⟨-1, neg_ne_zero.mpr one_ne_zero, fun i _ => by
        simp only [flip, Bool.false_eq_true, ite_false, neg_one_mul]⟩
    · exact ⟨1, one_ne_zero, fun i im => by
        simp only [flip, ite_true, one_mul, skX i im, neg_neg]⟩
  have dY : ∃ σ : HField, σ ≠ 0 ∧
      ∀ i ≤ n, ent h'.turn.xM i (n - i) = σ * ent h.turn.xM i (n - i) := by
    rw [eY]
    cases b
    · exact ⟨1, one_ne_zero, fun i im => by
        simp only [flip, Bool.not_false, ite_true, one_mul, skY i im, neg_neg]⟩
    · exact ⟨-1, neg_ne_zero.mpr one_ne_zero, fun i _ => by
        simp only [flip, Bool.not_true, Bool.false_eq_true, ite_false, neg_one_mul]⟩
  obtain ⟨σ, σ0, eσ⟩ := dX
  obtain ⟨τ, τ0, eτ⟩ := dY
  have low : ∀ (b : Bool) (M : ℕ → ℕ → HField) (k : ℕ), VanishesBelow M N k →
      VanishesBelow (flip b M) N k := by
    intro b M k v i j hi hj c
    cases b
    · simp only [flip, Bool.false_eq_true, ite_false, v i j hi hj c, neg_zero]
    · simp only [flip, ite_true, v j i hj hi (by omega), neg_zero]
  have data : Entry h' m n Q t 1 q₀ := by
    refine
      { vX := eX ▸ low b _ _ d.data.vX
        vY := eY ▸ low (!b) _ _ d.data.vY
        activeX := ?_
        minX := fun i iQ => ?_
        activeY := ?_
        minY := fun i it => ?_
        gcdY := ?_
        order := d.data.order
        lag_pos := one_pos
        lag_eq := fun i i1 => by
          rw [show i = 0 by omega, uA_zero, uA_zero]
        lag_ne := lag
        lag_le := by omega
        double := d.data.double
        mN := d.data.mN
        nN := d.data.nN }
    · rw [eσ Q (by omega)]
      exact mul_ne_zero σ0 d.data.activeX
    · rw [eσ i (by omega), d.data.minX i iQ, mul_zero]
    · rw [eτ t tn']
      exact mul_ne_zero τ0 d.data.activeY
    · rw [eτ i (by omega), d.data.minY i it, mul_zero]
    · rw [← d.data.gcdY]
      refine congrArg AddSubgroup.closure ?_
      ext x
      have e : intList (diagList (ent h'.turn.xM) n) x
          = τ * intList (diagList (ent h.turn.xM) n) x := by
        unfold intList
        split_ifs
        · unfold diagList
          split_ifs with c
          exacts [eτ _ c, (mul_zero _).symm]
        · rw [mul_zero]
      rw [Function.mem_support, Function.mem_support, e]
      exact (mul_ne_zero_iff.trans (and_iff_right τ0))
  refine
    { mN := d.mN
      nm := d.nm
      data := data
      changed := by rw [eX, eY]; exact changed_flip d.changed b (!b)
      even_m := d.even_m
      odd_deficit := d.odd_deficit
      even_Q := d.even_Q
      two_dvd := d.two_dvd
      low := fun i hi j hj c c' => ?_
      slice := fun u v u0 uN uv => ?_
      tangent := d.tangent
      rep := fun i hi j hj => ?_
      odd := d.odd
      le := d.le
      below := d.below }
  · cases b
    · simp only [flip, Bool.false_eq_true, ite_false, d.low i hi j hj c c', neg_zero]
    · simp only [flip, ite_true, d.low j hj i hi (by omega) (by omega), neg_zero]
  · cases b
    · simp only [flip, Bool.false_eq_true, ite_false, d.slice u v u0 uN uv, mul_neg]
    · simp only [flip, ite_true, d.slice v u (by omega) (by omega) (by omega)]
      have : (-1 : HField) ^ (v + 1) = -(-1) ^ (u + 1) := by
        rcases Nat.even_or_odd u with e | o
        · have ov : Odd v := by
            rw [← uv] at Nodd
            exact (Nat.odd_add'.mp Nodd).mpr e
          rw [(ov.add_odd odd_one).neg_one_pow, e.add_one.neg_one_pow, neg_neg]
        · have ev : Even v := by
            rw [← uv] at Nodd
            exact (Nat.odd_add.mp Nodd).mp o
          rw [ev.add_one.neg_one_pow, (o.add_odd odd_one).neg_one_pow]
      rw [this, neg_mul, neg_neg]
  · rw [eX, substXY_flip]
    cases b
    · simp only [flip, Bool.false_eq_true, ite_false, d.rep i hi j hj]
    · simp only [flip, ite_true, d.rep j hj i hi]

private theorem ent_neg (M : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) (i j : ℕ) :
    ent (-M) i j = -ent M i j := by
  unfold ent
  split_ifs
  · rfl
  · rw [neg_zero]

private theorem ent_transpose (M : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) (i j : ℕ) :
    ent M.transpose i j = ent M j i := by
  unfold ent
  by_cases c : i < N + 1 ∧ j < N + 1
  · rw [dite_eq_left c, dite_eq_left c.symm]
    rfl
  · rw [dite_eq_right c, dite_eq_right fun c' => c c'.symm]

private theorem ent_sub (M M' : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) (i j : ℕ) :
    ent (M - M') i j = ent M i j - ent M' i j := by
  unfold ent
  split_ifs
  · rfl
  · rw [sub_zero]

/-- The data on the exchanged order. -/
theorem Offsets.swap (d : Offsets h m n Q t q₀ X' Y' ε φ s) :
    Offsets h.swap m n Q t q₀ (flip false X') (flip true Y') (-ε) φ s := by
  refine transport d h.swap false ?_ ?_ d.data.lag_ne.symm
  · funext i j
    exact h.ent_swap i j
  · funext i j
    change ent (cM (isConnectedSkew_rotate h.left) (span_rotate.trans h.span_left)
        - cM h.right h.span_right) i j
      = -ent (cM (isConnectedSkew_rotate h.right) (span_rotate.trans h.span_right)
        - cM h.left h.span_left) j i
    rw [cM_rotate h.left h.span_left, cM_rotate h.right h.span_right, ent_sub, ent_sub,
      ent_transpose, ent_transpose]
    ring

/-- The reversed direct order `(G*, F^*)`. -/
theorem reversed (h : Coequal F B N) : Coequal (rotate B) (rotate F) N :=
  h.swap.rot

theorem ent_reversed (h : Coequal F B N) : ent (reversed h).xM = flip true (ent h.xM) := by
  funext i j
  change ent (cM (isConnectedSkew_rotate h.left) (span_rotate.trans h.span_left)
      - cM (isConnectedSkew_rotate h.right) (span_rotate.trans h.span_right)) i j
    = -ent (cM h.right h.span_right - cM h.left h.span_left) j i
  rw [cM_rotate h.left h.span_left, cM_rotate h.right h.span_right, ent_sub, ent_sub,
    ent_transpose, ent_transpose]
  ring

/-- The data on the reversed direct order, with the same `ε`. -/
theorem Offsets.reverse (d : Offsets h m n Q t q₀ X' Y' ε φ s) :
    Offsets (reversed h) m n Q t q₀ (flip true X') (flip false Y') ε φ s := by
  refine transport d (reversed h) true (ent_reversed h) ?_ ?_
  · funext i j
    change ent (cM (isConnectedSkew_rotate (isConnectedSkew_rotate h.left))
          (span_rotate.trans (span_rotate.trans h.span_left))
        - cM (isConnectedSkew_rotate h.right) (span_rotate.trans h.span_right)) i j
      = -ent (cM (isConnectedSkew_rotate h.right) (span_rotate.trans h.span_right)
        - cM h.left h.span_left) i j
    rw [cM_rotate (isConnectedSkew_rotate h.left) (span_rotate.trans h.span_left),
      cM_rotate h.left h.span_left, Matrix.transpose_transpose, ent_sub, ent_sub]
    ring
  · have N1 : 1 ≤ N := by have := d.mN; omega
    have co : ∀ {A : Diagram} (hA : IsConnectedSkew A),
        coeff 1 (wS hA) = uA hA 1 + uA (isConnectedSkew_rotate hA) 1 := by
      intro A hA
      rw [wS, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        sum_range_succ, sum_range_one]
      simp only [uS, PowerSeries.coeff_mk, uA_zero, one_mul, mul_one, Nat.sub_zero, Nat.sub_self]
      rw [add_comm]
    have w := PowerSeries.X_pow_dvd_iff.mp (wS_dvd h) 1 (by omega)
    rw [map_sub, sub_eq_zero, co, co] at w
    intro e
    change uA (isConnectedSkew_rotate h.right) 1 = uA (isConnectedSkew_rotate h.left) 1 at e
    rw [e] at w
    exact d.data.lag_ne (add_right_cancel w)

end SkewExistenceAyb.Signal2
