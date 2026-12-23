/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/UniqSrcCaps.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.FreeStopNeutral
import SkewRestorationClock.Cell.FreeStopCapsLoc
import SkewRestorationClock.Cell.UniqStartsOff

/-!
# The caps of the source at the first head and its reflection

Formalizes `shields-2026-skew-restoration-clock.tex`, «Heads» (`lem:unique-end`) and «Admitting a mark on
a single copy» (`prop:admission`): "That proof through the count uses just the cap product threshold at
`c` and the retained suffix of the nonspanning source choice, not an intervening path of heads."

`source_caps_of_cuts`: for a chart source `PF` whose outer has equal heights at `0, 1` and at
`M - 2, M - 1`, with the cuts of the board and of its turn at the windows `0`, `p`, `(M - 1) p`, `M p`
(and the windows `w + 1` after them), the vanishing of the plain corners at the heads `1` and `M - 1`,
and a prime color `s` of span `d` with no larger initial signature at the head `1` in either reading:

* the initial head starts `s` exactly where the head `1` does, except at the local position `0`, in the
  plain and in the turned reading (`CapStarts`);
* the starts of `s` at the windows `(M - 1) p` and `p` of the plain reading agree (`hN_of_free`);
* the pairing of the plain reading is balanced at `(M - 1) p`.

These are the source inputs of `startsOff_of_caps`.  No orientation (owner of the terminal occurrence)
enters.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words Matrix PowerSeries

theorem source_caps_of_cuts {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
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
    {s : Lambda} {d : ℕ} (hs : Prime s) (hCS : ColorSpan s d)
    (hmaxP : ∀ d', d < d' → d' ≤ χ.ω.width →
      ¬ ReadSig (Prof.properPaddedInverse PF) (1 * p) d')
    (hmaxT : ∀ d', d < d' → d' ≤ χ.ω.width →
      ¬ ReadSig (antiT (Prof.properPaddedInverse PF)) (1 * p) d') :
    CapStarts eF s p χ.ω.width 1 ∧
      (∀ y, y ≤ χ.ω.width →
        ((span χ.D - 1) * p + y ∈ startsColor eF s ↔ 1 * p + y ∈ startsColor eF s)) ∧
      (∀ c' : CF, ((c' : Fin (Prof.span PF + 1)) : ℕ) < (span χ.D - 1) * p →
        ((eF c' : Fin (Prof.span PF + 1)) : ℕ) < (span χ.D - 1) * p) := by
  classical
  obtain ⟨c1, c2⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
  subst c1 c2
  have hcaps : CapStarts eF s p χ.ω.width 1 :=
    capStarts_of_chart_loc hχ hF' PF v hFeq hF eF heF hwF (t := 1) le_rfl (by omega)
      (by simpa using hjh) hjhR
      (fun t' ⟨j, hj, ht', hjs⟩ => by rw [ht']; exact cutsF j hj hjs)
      (fun t' ⟨j, hj, ht', hjs⟩ => by rw [ht']; exact cutsG j hj hjs)
      hs hCS hmaxP hmaxT
  refine ⟨hcaps, ?_, ?_⟩
  · refine hN_of_free hχ hF' PF v hFeq hw0 ht ?_ hcorner eF heF hwF
    · intro i hi hi'
      obtain ⟨a1, a2⟩ := cutsF i hi.le (by omega)
      obtain ⟨b1, b2⟩ := cutsG i hi.le (by omega)
      exact ⟨a1, a2, b1, b2⟩
  · exact balanced_of_isCut heF hwF hF (cutsF (span χ.D - 1) (by omega) (by omega)).1

end SkewRestorationClock.Operators
