/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairCutsFree.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2PairCoveredTurned
import SkewRestorationClock.Compensation.Comp2DiffGen

/-!
# The two plain cuts of a head keep every large component away from it

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(a free head: no large positive component of the mate covers it).

* `hfree_of_cuts`: if the proper board of a profile `PH` of the mate is cut at `j p` and
  `j p + w + 1` (`1 ≤ j`, `w < p`, window inside the span), then no `LargeMateComp` of the diagram
  `translate v PH.cells` has `a ≤ j ≤ a + l`.  A cut at `d` is the vanishing of the weak height of
  the flags at `d` (`hAt_eq_heightB`), and a positive component has positive weak height strictly
  inside `(A, B]`.
* `coveredOppositeDevZero_of_freeZero`: `CoveredOppositeDevZero` from `FreeZeroCornerDev`, with no
  `hfree` hypothesis.

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction
  SkewRestorationClock.Ribbon SkewGluing SkewRestorationClock.Words SkewRestorationClock.Probes
  SkewRestorationClock.Windows SkewRestorationClock.Grid SkewRestorationClock.Strip

/-- **The plain cuts at `j p` and `j p + w + 1` imply `hfree`**: no large mate component covers the
head `j`. -/
theorem hfree_of_cuts {r p w M' j : ℕ} (PH : Profile (r + 1)) (H : Diagram) (v : ℤ × ℤ)
    (hHv : H = translate v PH.cells) (hsp : Prof.span PH = (M' + 1) * p + w) (hwp : w < p)
    (hj1 : 1 ≤ j) (hjM : j < M' + 1)
    (c1 : IsCut (Prof.properPaddedInverse PH) (j * p))
    (c2 : IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1))) :
    ∀ a l, Domino.LargeMateComp H p w a l → ¬ (a ≤ j ∧ j ≤ a + l) := by
  rintro a l ⟨r', P, v', hP, A, B, hAB, hp, hA, hB⟩ ⟨h1, h2⟩
  have hid : (⟨r' + 1, P⟩ : AnyProfile) = ⟨r + 1, PH⟩ :=
    sigma_eq_of_translate_cells (hP.symm.trans hHv)
  obtain ⟨hn, hPH⟩ := Sigma.mk.inj_iff.mp hid
  obtain rfl : r' = r := by omega
  have hP' : P = PH := eq_of_heq hPH
  subst hP'
  have hp1 : 1 ≤ p := by omega
  have hjp : j * p ≤ M' * p + p := by
    have : j * p ≤ (M' + 1) * p := Nat.mul_le_mul_right p (by omega)
    nlinarith
  have hd1 : 1 ≤ j * p := Nat.mul_pos (by omega) (by omega)
  have hd1' : j * p ≤ Prof.span P := by nlinarith
  have hd2' : j * p + (w + 1) ≤ Prof.span P := by
    have : j * p + p ≤ (M' + 1) * p := by
      have := Nat.mul_le_mul_right p (show j + 1 ≤ M' + 1 by omega)
      nlinarith
    omega
  have e1 := (Domino.isCut_iff_heightB P hd1 hd1').mp c1
  have e2 := (Domino.isCut_iff_heightB P (by omega) hd2').mp c2
  have z1 : hAt (profRows P, profCols P) (j * p) = 0 := by
    have := hAt_eq_heightB P (Cell.zero_notMem_cols P) (profRows_zero_notMem P)
      (k := j * p - 1) (by omega)
    rw [show j * p - 1 + 1 = j * p by omega, e1] at this
    simpa using this
  have z2 : hAt (profRows P, profCols P) (j * p + (w + 1)) = 0 := by
    have := hAt_eq_heightB P (Cell.zero_notMem_cols P) (profRows_zero_notMem P)
      (k := j * p + (w + 1) - 1) (by omega)
    rw [show j * p + (w + 1) - 1 + 1 = j * p + (w + 1) by omega, e2] at this
    simpa using this
  obtain ⟨hAB1, -, hpos, -⟩ := hAB
  have hl : 1 ≤ l := by
    by_contra hl
    have : l = 0 := by omega
    subst this
    simp [hA, hB] at hp
    omega
  have hBA : B = A + l * p + w := by rw [hA, hB]; ring
  rcases Nat.eq_or_lt_of_le h1 with hja | hja
  · -- j = a: the window starts at A
    have hAj : A = j * p := by rw [hA, hja]
    have hlp : 1 ≤ l * p := Nat.mul_pos (by omega) (by omega)
    have := hpos (j * p + w) (by omega) (by omega)
    rw [show j * p + w + 1 = j * p + (w + 1) by ring, z2] at this
    exact lt_irrefl _ this
  · -- a < j: the head start lies in (A, B]
    have hlt : A < j * p := by
      rw [hA]; exact Nat.mul_lt_mul_of_pos_right hja (by omega)
    have hle : j * p ≤ B := by
      rw [hB]
      have : j * p ≤ (a + l) * p := Nat.mul_le_mul_right p h2
      omega
    have := hpos (j * p - 1) (by omega) (by omega)
    rw [show j * p - 1 + 1 = j * p by omega, z1] at this
    exact lt_irrefl _ this

/-- **The zero-corner clause from `FreeZeroCornerDev`**: the hypothesis that no large mate component
covers `j` is a consequence of the two plain cuts. -/
theorem coveredOppositeDevZero_of_freeZero (hZ : FreeZeroCornerDev) : CoveredOppositeDevZero := by
  intro F χ p hχ hF hD H hH hS hwin r PH v hHv w hwid M' hM' j hj1 hjM c1 c2 hmir hz
  subst hwid
  have hsp : Prof.span PH = (M' + 1) * p + χ.ω.width := by
    rw [span_mate_of_chart hχ hF hD hS PH v hHv, hM']
  obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  exact coveredOppositeDevZeroFree_of_freeZero hZ F χ p hχ hF hD H hH hS hwin PH v hHv rfl hM' j hj1
    hjM (hfree_of_cuts PH H v hHv hsp hwp hj1 hjM c1 c2) c1 c2 hmir hz

end SkewRestorationClock.Compensation
