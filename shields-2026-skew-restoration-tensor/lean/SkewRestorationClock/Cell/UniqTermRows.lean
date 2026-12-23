/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/UniqTermRows.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.FreeStopUniqueCaps
import SkewRestorationClock.Cell.FreeStopNeutral
import SkewRestorationClock.Operators.Tied2CapDerive

/-!
# The first rows of the terminal source heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «Heads» (`lem:unique-end`): "The paired source heads have
one terminal occurrence on `[c, w]`, unchanged in the initial caps".

`source_terminal_rows_vanish`: on a chart source whose outer has equal heights at `0, 1` and `M - 2, M - 1`, if no
signature of span above `d` opens at the head `1` in either reading and the first rows of the head `M - 1`
vanish above `d`, then the first rows of the terminal head `M p`, plain and turned, vanish above `d`.  The proof
of `uniqueCaps_of_free` (the third conjunct) without the unique color: a signature above `d` at the terminal head
would be a start of a color of larger span at `M p`, reflected through the caps to a start at the local position
`0` of the head `M - 1`.  No orientation is assumed.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

theorem source_terminal_rows_vanish {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) {r : ℕ}
    (PF : Profile (r + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    {CF IF : Finset (Fin (Prof.span PF + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF)
    (eF : CF ≃ IF)
    (heF : ∀ c d : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ))
    (ht : 1 < span χ.D)
    (hjh : heightB χ.D (1 - 1) = heightB χ.D 1)
    (hjhR : heightB χ.D (span χ.D - 1 - 1) = heightB χ.D (span χ.D - 1))
    (cutsF : ∀ t', (∃ j, j ≤ span χ.D ∧ t' = j * p ∧
        (j = 0 ∨ j = 1 ∨ j = span χ.D - 1 ∨ j = span χ.D)) →
      IsCut (Prof.properPaddedInverse PF) t' ∧
        IsCut (Prof.properPaddedInverse PF) (t' + (χ.ω.width + 1)))
    (cutsG : ∀ t', (∃ j, j ≤ span χ.D ∧ t' = j * p ∧
        (j = 0 ∨ j = 1 ∨ j = span χ.D - 1 ∨ j = span χ.D)) →
      IsCut (antiT (Prof.properPaddedInverse PF)) t' ∧
        IsCut (antiT (Prof.properPaddedInverse PF)) (t' + (χ.ω.width + 1)))
    {d : ℕ}
    (hrowT : ∀ y : Fin (χ.ω.width + 1), d < (y : ℕ) →
      blk (Prof.properPaddedInverse PF) ((span χ.D - 1) * p) ((span χ.D - 1) * p) (χ.ω.width + 1) 0 y = 0 ∧
        blk (antiT (Prof.properPaddedInverse PF)) ((span χ.D - 1) * p) ((span χ.D - 1) * p)
          (χ.ω.width + 1) 0 y = 0)
    (hmax : ∀ d', d < d' → d' ≤ χ.ω.width →
      ¬ ReadSig (Prof.properPaddedInverse PF) (1 * p) d' ∧
        ¬ ReadSig (antiT (Prof.properPaddedInverse PF)) (1 * p) d') :
    ∀ y : Fin (χ.ω.width + 1), d < (y : ℕ) →
      blk (Prof.properPaddedInverse PF) (span χ.D * p) (span χ.D * p) (χ.ω.width + 1) 0 y = 0 ∧
        blk (antiT (Prof.properPaddedInverse PF)) (span χ.D * p) (span χ.D * p) (χ.ω.width + 1) 0 y
          = 0 := by
  classical
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hχ.span_data hF'
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hF0 := Prof.isPaddedInverse_properPaddedInverse PF
  obtain ⟨c1, c2⟩ := padded_sel_unique hF hF0
  subst c1 c2
  obtain ⟨hF2, -, -⟩ := board_antiT hF (Prof.properPadded_zero_notMem PF) (Prof.properPadded_last_notMem PF)
  have heT := turnPair_mono eF heF
  have hwT := turnPair_weak eF hwF
  have hcutE : ∀ j, j ≤ span χ.D → (j = 0 ∨ j = 1 ∨ j = span χ.D - 1 ∨ j = span χ.D) →
      ∀ c' : (Finset.univ.image (Prof.properCol PF)), ((c' : Fin (Prof.span PF + 1)) : ℕ) < j * p →
      ((eF c' : Fin (Prof.span PF + 1)) : ℕ) < j * p := fun j hj hS =>
    balanced_of_isCut heF hwF hF (cutsF _ ⟨j, hj, rfl, hS⟩).1
  have hcapOf : ∀ (s' : Lambda) (d' : ℕ), Prime s' → ColorSpan s' d' → d < d' →
      CapStarts eF s' p χ.ω.width 1 := fun s' d' hs' hCS' hdd' =>
    capStarts_of_chart_loc hχ hF' PF v hFeq hF eF heF hwF le_rfl ht hjh hjhR cutsF cutsG hs' hCS'
      (fun d'' h1 h2 => (hmax d'' (by omega) h2).1) (fun d'' h1 h2 => (hmax d'' (by omega) h2).2)
  intro y hy
  refine ⟨?_, ?_⟩
  · have hno : ∀ d', d < d' → d' ≤ χ.ω.width →
        ¬ ReadSig (Prof.properPaddedInverse PF) (span χ.D * p) d' := by
      intro d' h1 h2 hRS
      obtain ⟨s', hs', hst, hCS'⟩ := readSig_startsColor heF hwF hF (by omega)
        (cutsF _ ⟨span χ.D, le_rfl, rfl, by omega⟩).1 hRS
      have hcap' := hcapOf s' d' hs' hCS' h1
      have hno1 : (span χ.D - 1) * p ∉ startsColor eF s' := by
        intro h
        have hrs := (startsColor_readSig heF hwF hF hs' h hCS').2
        have := (hrowT ⟨d', by omega⟩ h1).1
        apply hrs.2
        simpa [blk, Fin.last] using this
      exact terminal_plain_start_false_r heF hwF hs' hCS' (c := χ.ω.width - d') (j₀ := 1)
        (by omega) hspanP hcutE (by omega) hcap'.2 hno1 hst
    exact row0_vanish_above_of_maximal heF hwF hF (cutsF _ ⟨span χ.D, le_rfl, rfl, by omega⟩).1
      (cutsF _ ⟨span χ.D, le_rfl, rfl, by omega⟩).2 hno y hy
  · have hno : ∀ d', d < d' → d' ≤ χ.ω.width →
        ¬ ReadSig (antiT (Prof.properPaddedInverse PF)) (span χ.D * p) d' := by
      intro d' h1 h2 hRS
      obtain ⟨s', hs', hst, hCS'⟩ := readSig_startsColor heT hwT hF2 (by omega)
        (cutsG _ ⟨span χ.D, le_rfl, rfl, by omega⟩).1 hRS
      have hcap' := hcapOf s' d' hs' hCS' h1
      have hno1 : (span χ.D - 1) * p ∉ startsColor (turnPair eF) s' := by
        intro h
        have hrs := (startsColor_readSig heT hwT hF2 hs' h hCS').2
        have := (hrowT ⟨d', by omega⟩ h1).2
        apply hrs.2
        simpa [blk, Fin.last] using this
      exact terminal_turned_start_false_r heF hwF hs' hCS' (c := χ.ω.width - d') (j₀ := 1)
        (by omega) hspanP hcutE (by omega) hcap'.1 hno1 hst
    exact row0_vanish_above_of_maximal heT hwT hF2 (cutsG _ ⟨span χ.D, le_rfl, rfl, by omega⟩).1
      (cutsG _ ⟨span χ.D, le_rfl, rfl, by omega⟩).2 hno y hy

end SkewRestorationClock.Operators
