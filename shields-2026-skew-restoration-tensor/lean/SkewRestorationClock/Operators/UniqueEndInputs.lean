/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/UniqueEndInputs.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.UniqueEndWindow
import SkewRestorationClock.Ribbon.WindowLink
import SkewRestorationClock.Ribbon.ColorSpan

/-!
# The cut and fit inputs of the loss path from the cuts of the board

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): all heads and private intervals are cut, so a component of the color
that opens in a head closes in it.

* `hcut_of_cuts`: the cuts of a padded inverse at the multiples `j p`, `j ≤ M`, are the cut input
  `∀ c, c < (M - i) p → e c < (M - i) p` of the loss path.
* `start_span_lt_of_cut`: if a board is cut at `q` and the color of span `σ` opens at `x < q`, then
  `x + σ < q` (a block does not cross a cut).
* `fit_of_cuts`: the window form of the fit input: no start of the color at a local position `l` with
  `w - σ < l ≤ w` of a head cut at its two ends.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries

section Inputs

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}

/-- **The cut input of the loss path.** -/
theorem hcut_of_cuts
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {M p : ℕ}
    (hcuts : ∀ j, j ≤ M → IsCut L (j * p)) :
    ∀ i, i ≤ M → ∀ c' : C, ((c' : Fin (m + 1)) : ℕ) < (M - i) * p →
      ((e c' : Fin (m + 1)) : ℕ) < (M - i) * p :=
  fun i hi c' hc' => balanced_of_isCut he hweak hL (hcuts (M - i) (Nat.sub_le M i)) c' hc'

/-- **A block of the color does not cross a cut.** -/
theorem start_span_lt_of_cut
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {q : ℕ} (hc : IsCut L q)
    {s : Lambda} (hs : Irreducible s) {σ : ℕ} (hCS : ColorSpan s σ) {x : ℕ}
    (hx : x ∈ startsColor e s) (hxq : x < q) : x + σ < q := by
  classical
  obtain ⟨k, P, hass, hopen⟩ := (colorStart_iff_mem he hweak hs x).mpr hx
  have hspan := hCS m C I e he hweak k P hass
  have hb := balanced_of_isCut he hweak hL hc
  have hopenC : ((P.openC : C) : Fin (m + 1)).val ≤ ((P.closeC : C) : Fin (m + 1)).val :=
    Fin.le_def.mp (P.openC_le (c := P.closeC) P.compIdx_closeC)
  have hclose : ((P.closeC : C) : Fin (m + 1)).val < q := by
    by_contra hge
    push Not at hge
    have := compIdx_lt_of_cut (e := e) (d := q) (fun c' hc' => hb c' hc')
      (c := P.openC) (c₀ := P.closeC) (by omega) hge
    rw [P.compIdx_openC, P.compIdx_closeC] at this
    exact lt_irrefl _ this
  have := hb P.closeC hclose
  have hw := hweak P.closeC
  omega

/-- **The fit input of the loss path, in the window.**  A head `[i p, i p + w]` cut at `i p + w + 1`:
no start of the color of span `σ` at a local position `l` with `w - σ < l ≤ w`. -/
theorem fit_of_cuts
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    {s : Lambda} (hs : Irreducible s) {σ : ℕ} (hCS : ColorSpan s σ) {M p w : ℕ}
    (hcuts : ∀ i, i ≤ M → IsCut L (i * p + w + 1)) :
    ∀ i, i ≤ M → ∀ l, w - σ < l → l ≤ w → i * p + l ∉ startsColor e s := by
  intro i hi l hl hlw hmem
  have := start_span_lt_of_cut he hweak hL (hcuts i hi) hs hCS hmem (by omega)
  omega

end Inputs

end SkewRestorationClock.Operators
