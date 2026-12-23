/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Probes.CoframeRow
import SkewRestorationClock.Strip.WordsCoarseZero

/-!
# The coframe input at width zero over a row strip

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`), at the empty mark.

`coframeOf_rowStrip_zero`: for a legal marked inner with `W = ∅` (phases `s = t = 0`), port label `X` in
both reads, and a row strip over which the signal is `jtSeries`, `CoframeOf ω R A p` holds for every outer `A`.
It is `coframeOf_rowStrip` at `W = ∅`: the coarse letters are `h_{i p}` and the padded inverse is
`exists_paddedInverse_ratio_zero`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Domino PowerSeries

theorem coframeOf_rowStrip_zero {ω : MarkedInner} {R A : Diagram} {p : ℕ} (hω : ω.IsLegal) (hp : 0 < p)
    (hR : IsConnectedSkew R) (hXa : xPortLabel ω.case = Label.X)
    (hXb : xPortLabel ω.rotate.case = Label.X)
    (hRw : ∀ k, 1 ≤ k → k ≤ span (ω.compose R) → wordY (ω.compose R) k = 0)
    (hRw' : ∀ k, 1 ≤ k → k ≤ span (ω.rotate.compose (rotate R)) →
      wordY (ω.rotate.compose (rotate R)) k = 0)
    (hW : ω.W = ∅) : CoframeOf ω R A p := by
  have hWr : ω.rotate.W = ∅ := by
    show (SkewGluing.rotate ω.upper) = ∅
    have : ω.upper = ∅ := by
      unfold MarkedInner.upper SkewGluing.translate; rw [hW]; simp
    rw [this]; unfold SkewGluing.rotate; simp
  have hB := hω.isConnectedSkew_compose hR
  have hωr := MarkedInner.isLegal_rotate hω
  have hB' := hωr.isConnectedSkew_compose (isConnectedSkew_rotate hR)
  have e1 : diagSignal (ω.compose R) (xPortLabel ω.case) = jtSeries := by
    rw [hXa]
    show jtSeries * diagU (ω.compose R) = jtSeries
    rw [diagU_eq_one_of_words hB hRw, mul_one]
  have e2 : diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case) = jtSeries := by
    rw [hXb]
    show jtSeries * diagU (ω.rotate.compose (rotate R)) = jtSeries
    rw [diagU_eq_one_of_words hB' hRw', mul_one]
  have hph : ω.HasPhases ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) := Or.inl ⟨hW, by simp, by simp⟩
  have hph' : ω.rotate.HasPhases ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) := Or.inl ⟨hWr, by simp, by simp⟩
  have c0 : coeff 0 (jtSeries : LambdaField⟦X⟧) ≠ 0 := coeff_jtSeries_ne_zero 0
  have hH1 : ∀ i, coeff i (PowerSeries.mk fun i => coeff (i * p + 0) jtSeries / coeff 0 jtSeries :
      LambdaField⟦X⟧) = coeff (i * p + 0) jtSeries / coeff 0 jtSeries := fun i => coeff_mk _ _
  refine ⟨0, 0, 0, 0, PowerSeries.mk fun i => coeff (i * p + 0) jtSeries / coeff 0 jtSeries,
    PowerSeries.mk fun i => coeff (i * p + 0) jtSeries / coeff 0 jtSeries, hph, hph', ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [e1]; exact c0
  · rw [e2]; exact c0
  · intro i; rw [hH1, e1]
  · intro i; rw [hH1, e2]
  · exact exists_paddedInverse_ratio_zero p hp _ _ (fun i => by rw [hH1]; simp)
  · exact exists_paddedInverse_ratio_zero p hp _ _ (fun i => by rw [hH1]; simp)

end SkewRestorationClock.Probes
