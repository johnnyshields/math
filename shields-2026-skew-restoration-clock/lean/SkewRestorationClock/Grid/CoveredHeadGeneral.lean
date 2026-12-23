/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.SourceChildChart
import CornerGluing.ChildDescent

/-!
# The covered heads of a large component, with the area bound of the source child

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "the source has a proper chart on that component, of occupied area at most
`n - N < n`".

The children of the source corner have fewer cells than the source composition
(`CornerGluing.IsLegal.child_card_descent`: the function of a child divides the corner, both are
weighted homogeneous of degree the number of cells, and the corner is the interior of the
composition).

* `card_compose_child_lt`: `(ω.compose C).card < (ω.compose D).card` for every component `C` of the
  interior of the source outer `D` (`card_compose_lt` for the relation delivered by corner
  transport);
* `coveredHeadAt_of_large_component`: `CoveredHeadAt'` at the heads of a large component with
  `l ≥ 2` of the mate, from the induction hypothesis below the area of the source, the proper
  minors of the mate and of the corner of `ω ∘ D` (`hcorner`) and the window words of the mate.  The
  area hypothesis of `coveredHeadAt_of_matched_child` is discharged.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **A child of the source corner has fewer cells than the source composition.** -/
theorem card_compose_child_lt {ω : SkewGluing.MarkedInner} (hω : ω.IsLegal)
    {D : SkewGluing.Diagram} (hD : SkewGluing.IsConnectedSkew D) (hcard : 2 ≤ D.card)
    {C : SkewGluing.Diagram}
    (hC : C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior D)) :
    (ω.compose C).card < (ω.compose D).card := by
  have h := CornerGluing.MarkedInner.IsLegal.child_card_descent
    ((isLegal_toCorner ω).mpr hω) (isConnectedSkew_iff.mpr hD) hcard hC
  rwa [toCornerMarked_compose', toCornerMarked_compose'] at h

/-- **`CoveredHeadAt'` at the heads of a large component with `l ≥ 2`, with no area hypothesis.** -/
theorem coveredHeadAt_of_large_component {n : ℕ} (P : Profile n) {ω : SkewGluing.MarkedInner}
    (hω : ω.IsLegal) {D : SkewGluing.Diagram} (hD : SkewGluing.IsConnectedSkew D)
    (hcard : 2 ≤ D.card)
    (hcorner : (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det =
      CornerGluing.cellSchur (CornerGluing.diagramInterior ((toCornerMarked ω).compose D))
        ((isLegal_toCorner ω).mpr hω |>.connected_compose (isConnectedSkew_iff.mpr hD)).1.interior)
    {a l p w b : ℕ} (h : IsPosComp (profRows P, profCols P) (a * p) b)
    (hb : b - a * p = l * p + w) (hl : 2 ≤ l) (hp : 2 ≤ p) (hw : w < p) (hper : ω.period = p)
    (hwid : ω.width = w) (hE : 2 ≤ ω.E.card) (hpP : p ≤ Prof.span P)
    (hIH : ∀ m, m < (ω.compose D).card → ThmPitchAt m)
    (hF : ∀ k, 1 ≤ k → k < p →
      wordX P.cells (a * p + k) = wordX P.cells k ∧ wordY P.cells (a * p + k) = wordY P.cells k)
    (hL : ∀ k, 1 ≤ k → k < p →
      wordX P.cells (b - k) = wordX P.cells (Prof.span P - k) ∧
        wordY P.cells (b - k) = wordY P.cells (Prof.span P - k))
    {j : ℕ} (haj : a ≤ j) (hjl : j ≤ a + l) :
    CoveredHeadAt' P.cells p w j := by
  have hper' : (toCornerMarked ω).period = (p : ℤ) := hper
  have hwid' : (toCornerMarked ω).width = w := hwid
  have hbz : ((b - a * p : ℕ) : ℤ) = (l : ℤ) * p + w := by rw [hb]; push_cast; ring
  have hspan : (toCornerMarked ω).period ≤ ((b - a * p : ℕ) : ℤ) := by
    rw [hper', hbz]
    have : (p : ℤ) ≤ l * p := by nlinarith
    omega
  obtain ⟨C, hass, hsp⟩ := largeComponent_is_child P hω hD hcard hcorner h hspan
  rw [hper', hwid', hbz] at hsp
  have hCs : CornerGluing.span C.1 = l := by
    have hp0 : (0 : ℤ) < p := by omega
    have : (l : ℤ) = CornerGluing.span C.1 := by
      exact mul_right_cancel₀ hp0.ne'
        (by linarith : (l : ℤ) * p = (CornerGluing.span C.1 : ℤ) * p)
    exact_mod_cast this.symm
  have hD' : CornerGluing.IsConnectedSkew D := hD
  have hCc : SkewGluing.IsConnectedSkew C.1 :=
    CornerGluing.isConnectedSkew_component hD'.1.interior C.2
  have hlt := card_compose_child_lt hω hD hcard C.2
  exact coveredHeadAt_of_matched_child P h hb hl hp hw hpP
    (hIH _ hlt) hω hper hE hCc (by rw [← hCs] at hl; exact hl) rfl hass hF hL haj hjl

end SkewRestorationClock.Grid
