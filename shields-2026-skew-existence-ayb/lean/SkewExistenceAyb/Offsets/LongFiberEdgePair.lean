/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.LongFiberTerminalBorder

/-!
# Parent and child at a true closing

The fixed tested column at an actual child's closing cannot be strict in that child.
The two boundary readings are nonetheless different and are kept on their own boards.
-/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb.Columns SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Placements
  SkewGluing SkewRestorationClock.Words Finset
open PowerSeries (coeff)

variable {F G D E : Diagram} {N b c d a l : ℕ} [NeZero b] [NeZero d]
  {Fu : ℕ → ZMod b → HField}

/-- A fixed tested column at a child's true closing is never strictly inside that
child. Changing only the direction cannot produce a strict parent-to-this-child
transition. -/
theorem edge_closing_not_strict_child (a p w J : ℕ) (closing : J = a + p + w) :
    ¬ (a + p < J ∧ J < a + p + w) := by omega

/-- The parent reads a nonzero gauge extreme at the true child closing. The child
board reads its own boundary axis as zero; these are different physical readings. -/
theorem edge_parent_child_extreme {h : Coequal F G N}
    (H : LongTestDomain h b c d Fu a l D E) (growth : OffsetGrowth Fu 0 d b)
    {p w : ℕ} (pos : IsPositiveItem (wordX D) (wordY D) p (p + w))
    (proper : p + w < span D) (wide : b + c < w) {E' : Diagram}
    (C : LongTestDomain h b c d Fu (a + p) w (itemWord H.pair.left pos proper) E') :
    let K := itemWord_spec H.pair.left pos proper
    let P := H.pair.turn.board (0 + c) H.lists.reach
    let Q := C.pair.turn.board (0 + c) C.lists.reach
    P.ent p (p + w : ℕ) = -(chi K.connected)⁻¹ ∧
      P.ent p (p + w : ℕ) ≠ 0 ∧ Q.ent 0 (w : ℕ) = 0 := by
  have w0 : 0 < w := by have := pos.lt; omega
  have border := (zero_target_terminal_border H growth pos proper wide (x := p) le_rfl
    (by omega)).1
  dsimp only at border ⊢
  rw [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    (constantCoeff_nu (itemWord_spec H.pair.left pos proper) H.pair.left).1,
    one_mul] at border
  refine ⟨border, ?_, ?_⟩
  · rw [border, neg_ne_zero]
    exact inv_ne_zero (chi_ne_zero _)
  · have lists := (natural_domains C.pair C.lists).1
    have eq := lists.ent w 0
    have e0 : entryAt C.pair.left C.pair.span_left w 0 = 0 := by
      rw [entryAt_eq C.pair.left C.pair.span_left (by omega),
        Nat.zero_add, Nat.sub_self, ent_cM_col_zero]
    simpa only [Nat.zero_add, Nat.cast_zero, e0] using eq

/-- For the same true closing, equality of arbitrary weighted parent and child
boundary reads is equivalent to the actual parent weight vanishing. In particular,
the intrinsic child zero does not erase a nonzero parent gauge extreme. -/
theorem edge_parent_child_weighted_iff {h : Coequal F G N}
    (H : LongTestDomain h b c d Fu a l D E) (growth : OffsetGrowth Fu 0 d b)
    {p w : ℕ} (pos : IsPositiveItem (wordX D) (wordY D) p (p + w))
    (proper : p + w < span D) (wide : b + c < w) {E' : Diagram}
    (C : LongTestDomain h b c d Fu (a + p) w (itemWord H.pair.left pos proper) E')
    (parentWeight childWeight : HField) :
    let P := H.pair.turn.board (0 + c) H.lists.reach
    let Q := C.pair.turn.board (0 + c) C.lists.reach
    parentWeight * P.ent p (p + w : ℕ) = childWeight * Q.ent 0 (w : ℕ) ↔
      parentWeight = 0 := by
  have reads := edge_parent_child_extreme H growth pos proper wide C
  dsimp only at reads ⊢
  constructor
  · intro eq
    have zero : parentWeight * (H.pair.turn.board (0 + c) H.lists.reach).ent p
        (p + w : ℕ) = 0 := by simpa only [reads.2.2, mul_zero] using eq
    exact (mul_eq_zero.mp zero).resolve_right reads.2.1
  · intro zero
    simp only [zero, zero_mul, reads.2.2, mul_zero]

/-- Both real reflected arms agree at a fitted `b`-aligned landing at a positive
measured grade. No high-grade profile is used. -/
theorem edge_measured_aligned_weight_zero {h : Coequal F G N}
    (H : LongTestDomain h b c d Fu a l D E) {x u t : ℕ} (bx : b ∣ x)
    (u0 : 0 < u) (ub : u < b) (t0 : 0 < t) (fit : t + x < l)
    (input : u ≤ l - (t + x) + c) (output : c < t + u) :
    let B := H.pair.turn.board (0 + c) H.lists.reach
    B.arm u (x + u + t - c) + B.arm u (l - t) = 0 := by
  have phase : (x : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 bx
  have a := H.arm_close_fitted (j := t) u0 ub t0 (by omega) (by omega) output
  have z := H.arm_close_fitted (j := t + x) u0 ub (by omega) fit input (by omega)
  have reflected := terminal_fitted_reflection H (x := x) (u := u) (t := t)
    (by omega) (by omega)
  dsimp only at a z reflected ⊢
  rw [a, z] at reflected
  have eq : ((t + x : ℕ) : ZMod b) = t := by push_cast; rw [phase, add_zero]
  rw [eq, sub_self] at reflected
  rw [a]
  exact reflected

/-- The first weight at an actual wide-child opening vanishes in the same fitted
measured range, by the child's derived opening alignment. -/
theorem edge_measured_extreme_weight_zero {h : Coequal F G N}
    (H : LongTestDomain h b c d Fu a l D E) (growth : OffsetGrowth Fu 0 d b)
    {p w u t : ℕ} (pos : IsPositiveItem (wordX D) (wordY D) p (p + w))
    (proper : p + w < span D) (wide : b + c < w)
    (u0 : 0 < u) (ub : u < b) (t0 : 0 < t) (fit : t + p < l)
    (input : u ≤ l - (t + p) + c) (output : c < t + u) :
    let B := H.pair.turn.board (0 + c) H.lists.reach
    B.arm u (p + u + t - c) + B.arm u (l - t) = 0 := by
  let K := itemWord_spec H.pair.left pos proper
  have bp : b ∣ p := (long_item_alignment H.pair H.lists growth K pos wide).1
  exact edge_measured_aligned_weight_zero H bp u0 ub t0 fit input output

/-- The independently selected opposite board retains its own actual endpoint.
Congruent landings make both measured first weights zero; neither parent nor mate
kernel entry is replaced by a canonical terminal value. -/
theorem edge_measured_distinct_domain_pair {h : Coequal F G N}
    (H : LongTestDomain h b c d Fu a l D E) (growth : OffsetGrowth Fu 0 d b)
    {p w u t : ℕ} (pos : IsPositiveItem (wordX D) (wordY D) p (p + w))
    (proper : p + w < span D) (wide : b + c < w)
    {a₂ l₂ x₂ J₂ : ℕ} {D₂ E₂ : Diagram}
    (H₂ : LongTestDomain h b c d Fu a₂ l₂ D₂ E₂)
    (same : ((a₂ + x₂ : ℕ) : ZMod b) = (a + p : ℕ))
    (u0 : 0 < u) (ub : u < b) (t0 : 0 < t)
    (fit₁ : t + p < l) (input₁ : u ≤ l - (t + p) + c)
    (fit₂ : t + x₂ < l₂) (input₂ : u ≤ l₂ - (t + x₂) + c)
    (output : c < t + u) :
    let P := H.pair.turn.board (0 + c) H.lists.reach
    let Q := H₂.pair.turn.board (0 + c) H₂.lists.reach
    (P.arm u (p + u + t - c) + P.arm u (l - t)) * P.ent p (p + w : ℕ) =
      (Q.arm u (x₂ + u + t - c) + Q.arm u (l₂ - t)) * Q.ent x₂ J₂ := by
  let K := itemWord_spec H.pair.left pos proper
  have bp : b ∣ p := (long_item_alignment H.pair H.lists growth K pos wide).1
  have az : (a : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 H.offset
  have a₂z : (a₂ : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 H₂.offset
  have localSame : (x₂ : ZMod b) = p := by
    simpa only [Nat.cast_add, az, a₂z, zero_add] using same
  have bx : b ∣ x₂ := (ZMod.natCast_eq_zero_iff _ _).1
    (localSame.trans ((ZMod.natCast_eq_zero_iff _ _).2 bp))
  have one := edge_measured_aligned_weight_zero H bp u0 ub t0 fit₁ input₁ output
  have two := edge_measured_aligned_weight_zero H₂ bx u0 ub t0 fit₂ input₂ output
  dsimp only at one two ⊢
  rw [one, two, zero_mul, zero_mul]

/-- On the shortest-wide branch, a nonzero high ordered residual necessarily carries
a nonzero difference of two actual high-grade closing arms, multiplied by the
nonzero parent opening extreme. This difference is not a measured profile. -/
theorem edge_shortest_high_unmeasured {h : Coequal F G N}
    (H : LongTestDomain h b c d Fu a l D E) (growth : OffsetGrowth Fu 0 d b)
    {z : ℤ} {I J T t u : ℕ} (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b) (ub : b ≤ u)
    (I0 : 0 < I) (Il : I < l) (J0 : 0 < J) (Jl : J < l)
    (ei : (I : ℤ) = z + t - c) (ej : (J : ℤ) = z + T)
    (rowpriv : (I : ZMod b) ≠ 0) (small : Smallest D (b + c) l I J)
    (shortest : ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
      p + w < span D → b + c < w → J = p + w → w ≤ 2 * b + c)
    (nonzero : (H.pair.turn.board (0 + c) H.lists.reach).arms z T t I J u ≠ 0) :
    ∃ p w, ∃ pos : IsPositiveItem (wordX D) (wordY D) p (p + w),
      ∃ proper : p + w < span D, b + c < w ∧ J = p + w ∧
        (p : ℤ) = z - u ∧ w = T + u ∧
        let K := itemWord_spec H.pair.left pos proper
        let B := H.pair.turn.board (0 + c) H.lists.reach
        B.arm u (l - t) - B.arm u (l - (t + p)) ≠ 0 ∧
        B.arms z T t I J u =
          (B.arm u (l - t) - B.arm u (l - (t + p))) * (-(chi K.connected)⁻¹) := by
  obtain ⟨p, w, pos, proper, wide, terminal, px, width, value⟩ :=
    terminal_shortest_high_support H growth Tc t0 tb ub I0 Il J0 Jl ei ej rowpriv
      small shortest nonzero
  dsimp only at value ⊢
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
    (constantCoeff_nu (itemWord_spec H.pair.left pos proper) H.pair.left).1,
    one_mul] at value
  refine ⟨p, w, pos, proper, wide, terminal, px, width, ?_, value⟩
  intro zero
  rw [zero, zero_mul] at value
  exact nonzero value

end SkewExistenceAyb.Offsets
