/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Probes.CompositeDataChart

/-!
# The row-restricted cut of the projection of a source composite

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:strip`: a nongrid row has no entry in a later band).

`NongridCut P p M`: every nongrid row `k < M p` of `P` has no entry in a column `≥ (⌊k / p⌋ + 1) p`.
It is the part of the cut of the projection at the grid points that does not involve the grid
rows; it holds for every composite source with no hypothesis on the height of the outer, whereas the
full `CutAt` at a grid point is a cut of the source board and needs height `1`.

`nongridCut_of_stripRows` converts the row bound `StripRows`; `nongridCut_composite` gives it for the
projection of the proper board of `ω ∘ A` and of its turn, for every legal mark and connected outer.
The turned read is the proper board of the turned composite in its own coordinates, so the grid is
not reflected: the rows are the rows `k < M p` of `projOp m (antiT LF) jtSeries` itself.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip

variable {K : Type*} [Field K] {m : ℕ}

/-- Every nongrid row `k < M p` has no entry in a column `≥ (⌊k / p⌋ + 1) p`. -/
def NongridCut (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (p M : ℕ) : Prop :=
  ∀ a b : Fin (m + 1), (a : ℕ) < M * p → ¬ p ∣ (a : ℕ) → ((a : ℕ) / p + 1) * p ≤ (b : ℕ) →
    P a b = 0

theorem nongridCut_of_stripRows {P : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {p M : ℕ}
    (h : StripRows P p M) : NongridCut P p M := by
  intro a b ha hna hb
  have := h a b ha hna hb
  rwa [Operators.ext_fin] at this

theorem NongridCut.stripRows {P : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {p M : ℕ}
    (h : NongridCut P p M) : StripRows P p M := by
  intro k l hk hnk hl
  unfold Operators.ext
  split_ifs with hkl
  · exact h ⟨k, hkl.1⟩ ⟨l, hkl.2⟩ hk hnk hl
  · rfl

/-- **The row-restricted cut of both reads of every composite source.** -/
theorem nongridCut_composite {ω : MarkedInner} {p M w : ℕ} {A : Diagram}
    (hω : ω.IsLegal) (hper : ω.period = p) (hf : 2 ≤ p) (hww : ω.width = w) (hw : w + 2 ≤ p)
    (hA : IsConnectedSkew A) (hspA : span A = M) (hM : 1 ≤ M) :
    NongridCut (projOp (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries) p M ∧
    NongridCut (projOp (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A)))
      jtSeries) p M := by
  obtain ⟨SFp, SFm, -, -, -⟩ := composite_data_of_chart hω hper hf hww hw hA hspA hM
  exact ⟨nongridCut_of_stripRows SFp.rows, nongridCut_of_stripRows SFm.rows⟩

end SkewRestorationClock.Probes
