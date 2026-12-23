/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsWire.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Strip.WordsCap
import SkewRestorationClock.Strip.Turned
import SkewRestorationClock.Compensation.Comp2StripConcrete
import SkewRestorationClock.Operators.HeadsHalfTurn

/-!
# The half-turned strip and the adjoint of its neutral head

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`eq:two-frames`): "let `A, B = A^*` be a neutral projection and its turned choice through `K`, and
`A', B' = (A')^*` such a pair through `E`."

* `blk_projOp_rotate`: the head block at a window of the proper board of the half-turn `D*` of a
  connected diagram is the head block of the turned board `antiT (bdL D)` (`halfturn_plus`).
* `neutralHead_rotate_castMat`: the neutral head through the half-turned data
  `(ω*, R*)` at the window `k p` is the neutral head of the turned strip, `neutralHeadTurn`.
* `neutralHead_rotate_adj`: for `N = a + k` and `1 ≤ a, k`, the neutral head through
  `(ω*, R*)` (at any internal window, `neutralHead_translate`) is the adjoint of the neutral head
  through `(ω, R)` at `a p` for the Gram matrix of `H Γ`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  PowerSeries Matrix

theorem blk_projOp_cast {m m' : ℕ} (h : m = m')
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (b w : ℕ) :
    Operators.blk (projOp m' (h ▸ L) jtSeries) b b (w + 1) =
      Operators.blk (projOp m L jtSeries) b b (w + 1) := by
  subst h; rfl

/-- **The head of the half-turn is the head of the turned board.** -/
theorem blk_projOp_rotate {D : Diagram} (hD : IsConnectedSkew D) (w b : ℕ) :
    Operators.blk (projOp (Prof.span (cellProfile (rotate D)).2) (bdL (rotate D)) jtSeries)
        b b (w + 1) =
      Operators.blk (projOp (Prof.span (cellProfile D).2) (antiT (bdL D)) jtSeries) b b
        (w + 1) := by
  unfold bdL
  rw [cellProfile_rotate hD]
  exact (blk_projOp_cast (span_rotate_eq (cellProfile D).2)
    (Prof.properPaddedInverse (cellProfile D).2.rotate) b w).symm.trans
    (halfturn_plus (cellProfile D).2 b w)

theorem castMat_blk {n n' : ℕ} (h : n = n') {m : ℕ}
    (X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (b : ℕ) :
    castMat h (Operators.blk X b b (n + 1)) = Operators.blk X b b (n' + 1) := by
  subst h
  ext i j
  simp [castMat]

variable {ω : MarkedInner} {s t p : ℕ}

/-- **The neutral head through the half-turned data is the neutral head of the turned strip.** -/
theorem neutralHead_rotate_castMat (hω : ω.IsLegal) {R : Diagram} (hR : IsConnectedSkew R)
    (k : ℕ) :
    castMat (MarkedInner.width_rotate ω) (neutralHead ω.rotate (rotate R) p k) =
      neutralHeadTurn ω R p k := by
  have hC := hω.isConnectedSkew_compose hR
  have key : ∀ w' : ℕ,
      Operators.blk (projOp (Prof.span (cellProfile (ω.rotate.compose (rotate R))).2)
        (bdL (ω.rotate.compose (rotate R))) jtSeries) (k * p) (k * p) (w' + 1) =
      Operators.blk (projOp (Prof.span (cellProfile (ω.compose R)).2)
        (antiT (bdL (ω.compose R))) jtSeries) (k * p) (k * p) (w' + 1) := by
    intro w'
    rw [MarkedInner.rotate_compose hR.2.1 ω]
    exact blk_projOp_rotate hC w' (k * p)
  unfold neutralHead neutralHeadTurn
  rw [key]
  exact castMat_blk _ _ _

/-- **The neutral head through the half-turned data is the adjoint of the neutral head.**  For
`N = a + k` with `1 ≤ a, k`, the neutral head through `(ω*, R*)` (the same at every internal
window) is the adjoint, for the Gram matrix of `H Γ`, of the neutral head through `(ω, R)`. -/
theorem neutralHead_rotate_adj (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) {s' t' : ℕ}
    (hph' : ω.rotate.HasPhases s' t') {R : Diagram} (hR : IsConnectedSkew R) {N : ℕ}
    (hspR : span R = N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {a k : ℕ} (hk : N = a + k)
    (ha1 : 1 ≤ a) (hk1 : 1 ≤ k) :
    castMat (MarkedInner.width_rotate ω) (neutralHead ω.rotate (rotate R) p a) =
      adj (gram ω.width (jtSeries * gammaPair (ω.compose R))) (neutralHead ω R p a) := by
  have hR' := SkewGluing.isConnectedSkew_rotate hR
  have hspR' : span (rotate R) = N := by rw [SkewGluing.span_rotate, hspR]
  have hRrow' := wordY_rotate_row hR hspR hRrow
  have htr := neutralHead_translate (MarkedInner.isLegal_rotate hω)
    ((MarkedInner.period_rotate ω).trans hp) hf hph' hR' hspR' hRrow' (a := a) (a' := k)
    ha1 (by omega) hk1 (by omega)
  rw [htr, neutralHead_rotate_castMat hω hR k]
  exact neutralHeadTurn_eq_adj hω hp hf hR hspR hRrow hk ha1 hk1

end SkewRestorationClock.Strip
