/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.WindowWords
import SkewRestorationClock.Ribbon.ChartWords

/-!
# The private bits of the mate for a ribbon outer

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`: "every private interval has its prescribed bits from `K`") in the case of a
ribbon outer, where every head and private interval is free.

`privateBits_of_words` is the word-level chain: if consecutive private windows of the mate carry
equal words, and the first private interval carries the words of `K` (`FirstPrivateIsK`, from
`lem:windows` by `firstPrivateIsK_of_windowsAgree`), then every private interval does
(`PrivateBitsFromK`).  `privateBits_ribbon` feeds it with `Ribbon.chart_private_words`, which already
carries the transport from the returned board to the profile of the mate; its only undischarged
input is the rank hypothesis `hrank` of that theorem.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words

/-- **`PrivateBitsFromK` from equal words on consecutive private windows.**  The windows are
`[i p + w + 1, i p + w + 1 + L]`, `p = w + 1 + L + 1`, `i < M`. -/
theorem privateBits_of_words {n : ℕ} (P : Profile n) {p w L M : ℕ} (hL : p = w + 1 + L + 1)
    (hstat : ∀ i, i + 1 < M → ∀ x ≤ L,
      wordX P.cells (w + 1 + (i + 1) * p + x) = wordX P.cells (w + 1 + i * p + x) ∧
        wordY P.cells (w + 1 + (i + 1) * p + x) = wordY P.cells (w + 1 + i * p + x))
    (K : Diagram) (hfirst : FirstPrivateIsK P p w K) : PrivateBitsFromK p w M P.cells K := by
  intro i hi r hr1 hr2
  have key : ∀ j, j < M → ∀ x ≤ L,
      wordX P.cells (w + 1 + j * p + x) = wordX P.cells (w + 1 + x) ∧
        wordY P.cells (w + 1 + j * p + x) = wordY P.cells (w + 1 + x) := by
    intro j
    induction j with
    | zero => intro _ x _; simp
    | succ j ih =>
      intro hj x hx
      have h1 := hstat j hj x hx
      have h2 := ih (by omega) x hx
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  have e := key i hi (r - (w + 1)) (by omega)
  have e1 : w + 1 + i * p + (r - (w + 1)) = i * p + r := by omega
  have e0 : w + 1 + (r - (w + 1)) = r := by omega
  rw [e1, e0] at e
  have h0 := hfirst r hr1 hr2
  exact ⟨e.1.trans h0.1, e.2.trans h0.2⟩

/-- **The private bits for a ribbon outer.**  For a proper legal chart with ribbon outer, a
Schur-equal connected mate given by the profile `PH`, and an inner `K` whose first window agrees
with the mate's, the mate carries the words of `K` on every private interval, given the rank
hypothesis of `Ribbon.chart_private_words`. -/
theorem privateBits_ribbon {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hw2 : χ.ω.width + 2 ≤ p) {L M' : ℕ}
    (hL : p = χ.ω.width + 1 + L + 1) (hM' : span χ.D = M' + 1)
    (e : (Finset.univ.image (Prof.properCol PF)) ≃ (Finset.univ.image (Prof.properRow PF)))
    (he : ∀ c d : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
          ((e c : Fin (Prof.span PF + 1)) : ℕ) < ((e d : Fin (Prof.span PF + 1)) : ℕ))
    (hweak : ∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((e c : Fin (Prof.span PF + 1)) : ℕ))
    (hrank : ((Finset.range (L + 1)).filter fun x =>
        wordY PH.cells (χ.ω.width + 1 + M' * p + x) = 1).card =
      ((Finset.range (L + 1)).filter fun x => wordY PH.cells (χ.ω.width + 1 + x) = 1).card)
    (K : Diagram) (hfirst : FirstPrivateIsK PH p χ.ω.width K) :
    PrivateBitsFromK p χ.ω.width (M' + 1) PH.cells K :=
  privateBits_of_words PH hL
    (fun i hi x hx =>
      chart_private_words hχ hF hD PF PH v hFeq hS hw2 hL hM' e he hweak hrank i (by omega) x hx)
    K hfirst

end SkewRestorationClock.Grid
