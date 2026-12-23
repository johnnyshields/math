/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/UniqUnitSrc.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.UniqSrcCaps
import SkewRestorationClock.Cell.UniqUnitCaps

/-!
# The caps of the source at the first head and its reflection, for the unit color

Formalizes `shields-2026-skew-restoration-clock.tex`, «Heads» (`lem:unique-end`, `d = 0`).

`source_caps_unit_of_cuts` is `source_caps_of_cuts` for the color `1` (span `0`): no positive signature opens
at the head `1` in either reading (`hmaxP`, `hmaxT`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words Matrix PowerSeries

theorem source_caps_unit_of_cuts {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF' : χ.IsChartOf F) {r : ℕ} (PF : Profile (r + 1)) (v : ℤ × ℤ)
    (hFeq : F = translate v PF.cells) (hw0 : 0 < χ.ω.width) (ht : 2 < span χ.D)
    {CF IF : Finset (Fin (Prof.span PF + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF)
    (eF : CF ≃ IF)
    (heF : ∀ c d : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ))
    (hjh : heightB χ.D 0 = heightB χ.D 1)
    (hjhR : heightB χ.D (span χ.D - 1 - 1) = heightB χ.D (span χ.D - 1))
    (cutsF : ∀ i, i ≤ span χ.D → (i = 0 ∨ i = 1 ∨ i = span χ.D - 1 ∨ i = span χ.D) →
      IsCut (Prof.properPaddedInverse PF) (i * p) ∧
        IsCut (Prof.properPaddedInverse PF) (i * p + (χ.ω.width + 1)))
    (cutsG : ∀ i, i ≤ span χ.D → (i = 0 ∨ i = 1 ∨ i = span χ.D - 1 ∨ i = span χ.D) →
      IsCut (antiT (Prof.properPaddedInverse PF)) (i * p) ∧
        IsCut (antiT (Prof.properPaddedInverse PF)) (i * p + (χ.ω.width + 1)))
    (hcorner : ∀ t, 1 ≤ t → t < span χ.D → (t = 1 ∨ t = span χ.D - 1) →
      blk (Prof.properPaddedInverse PF) (t * p) (t * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0)
    (hmaxP : ∀ d', 0 < d' → d' ≤ χ.ω.width →
      ¬ ReadSig (Prof.properPaddedInverse PF) (1 * p) d')
    (hmaxT : ∀ d', 0 < d' → d' ≤ χ.ω.width →
      ¬ ReadSig (antiT (Prof.properPaddedInverse PF)) (1 * p) d') :
    CapStarts eF 1 p χ.ω.width 1 ∧
      (∀ y, y ≤ χ.ω.width →
        ((span χ.D - 1) * p + y ∈ startsColor eF 1 ↔ 1 * p + y ∈ startsColor eF 1)) ∧
      (∀ c' : CF, ((c' : Fin (Prof.span PF + 1)) : ℕ) < (span χ.D - 1) * p →
        ((eF c' : Fin (Prof.span PF + 1)) : ℕ) < (span χ.D - 1) * p) := by
  classical
  obtain ⟨c1, c2⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
  subst c1 c2
  have hcaps : CapStarts eF 1 p χ.ω.width 1 :=
    capStarts_unit_of_chart_loc hχ hF' PF v hFeq hF eF heF hwF (t := 1) le_rfl (by omega)
      (by simpa using hjh) hjhR
      (fun t' ⟨j, hj, ht', hjs⟩ => by rw [ht']; exact cutsF j hj hjs)
      (fun t' ⟨j, hj, ht', hjs⟩ => by rw [ht']; exact cutsG j hj hjs)
      hmaxP hmaxT
  refine ⟨hcaps, ?_, ?_⟩
  · refine hN_of_free hχ hF' PF v hFeq hw0 ht ?_ hcorner eF heF hwF
    · intro i hi hi'
      obtain ⟨a1, a2⟩ := cutsF i hi.le (by omega)
      obtain ⟨b1, b2⟩ := cutsG i hi.le (by omega)
      exact ⟨a1, a2, b1, b2⟩
  · exact balanced_of_isCut heF hwF hF (cutsF (span χ.D - 1) (by omega) (by omega)).1

end SkewRestorationClock.Operators
