/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2CapUnitChart.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2CapUnit
import SkewRestorationClock.Operators.Tied2ZeroRow

/-!
# The caps of the source when no source read has a positive signature

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end` at `d = 0`).

* `terminal_rows_vanish`: the bare first rows of the terminal source head, in both readings, vanish above
  `d` when no signature of span above `d` opens at an internal head and the first rows of the internal
  source heads vanish above `d` (this is (R3) of `UniqueCaps`, without the color).
* `capStarts_unit_of_chart`: `CapStarts` for the unit color when no positive signature opens at the
  internal head `t`.
* `uniqueCapsUnit_of_noPosSig`: `UniqueCaps` for the unit color (`d = 0`, `c = w`) from one unit start in
  the pair at the local position `0` of an internal head and the orientation (the plain neutral head has no
  unit at `0`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **The first rows of the terminal source head vanish above `d`.** -/
theorem terminal_rows_vanish {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur)
    {CF IF : Finset (Fin (Prof.span PF + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF)
    (eF : CF ≃ IF)
    (heF : ∀ c d : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ))
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t < span χ.D) {d : ℕ}
    (hrowS : ∀ t', (∃ j, 1 ≤ j ∧ j < span χ.D ∧ t' = j * p) → ∀ y : Fin (χ.ω.width + 1),
      d < (y : ℕ) →
      blk (Prof.properPaddedInverse PF) t' t' (χ.ω.width + 1) 0 y = 0 ∧
        blk (antiT (Prof.properPaddedInverse PF)) t' t' (χ.ω.width + 1) 0 y = 0)
    (hmax : ∀ d', d < d' → d' ≤ χ.ω.width →
      ¬ ReadSig (Prof.properPaddedInverse PF) (t * p) d' ∧
        ¬ ReadSig (antiT (Prof.properPaddedInverse PF)) (t * p) d') :
    ∀ y : Fin (χ.ω.width + 1), d < (y : ℕ) →
      blk (Prof.properPaddedInverse PF) (span χ.D * p) (span χ.D * p) (χ.ω.width + 1) 0 y = 0 ∧
        blk (antiT (Prof.properPaddedInverse PF)) (span χ.D * p) (span χ.D * p) (χ.ω.width + 1)
          0 y = 0 := by
  classical
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hχ.span_data hF'
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  obtain ⟨hm', cutsF, cutsG, -, -⟩ := chart_cut_families hχ hF' hD PF PH v hFeq hS
  obtain ⟨c1, c2⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
  have h0F : (0 : Fin (Prof.span PF + 1)) ∉ CF := by rw [c1]; exact Prof.properPadded_zero_notMem PF
  have hlF : Fin.last (Prof.span PF) ∉ IF := by rw [c2]; exact Prof.properPadded_last_notMem PF
  have hF2 := (board_antiT hF h0F hlF).1
  have heT := turnPair_mono eF heF
  have hwT := turnPair_weak eF hwF
  have hjp : ∀ j, j ≤ span χ.D → ∃ j', j' ≤ span χ.D ∧ j * p = j' * p := fun j hj => ⟨j, hj, rfl⟩
  have hcutE : ∀ j, j ≤ span χ.D → ∀ c' : CF, ((c' : Fin (Prof.span PF + 1)) : ℕ) < j * p →
      ((eF c' : Fin (Prof.span PF + 1)) : ℕ) < j * p := fun j hj =>
    balanced_of_isCut heF hwF hF (cutsF _ (hjp j hj)).1
  have hcapOf : ∀ (s' : Lambda) (d' : ℕ), Prime s' → ColorSpan s' d' → d ≤ d' →
      CapStarts eF s' p χ.ω.width t := fun s' d' hs' hCS' hdd' =>
    capStarts_of_chart hχ hF' hD PF PH v hFeq hS hF eF heF hwF ht1 ht hs' hCS'
      (fun d'' h1 h2 => (hmax d'' (by omega) h2).1) (fun d'' h1 h2 => (hmax d'' (by omega) h2).2)
  intro y hy
  refine ⟨?_, ?_⟩
  · -- the plain terminal first row
    have hno : ∀ d', d < d' → d' ≤ χ.ω.width →
        ¬ ReadSig (Prof.properPaddedInverse PF) (span χ.D * p) d' := by
      intro d' h1 h2 hRS
      obtain ⟨s', hs', hst, hCS'⟩ := readSig_startsColor heF hwF hF (by omega)
        (cutsF _ (hjp _ le_rfl)).1 hRS
      have hcap' := hcapOf s' d' hs' hCS' (by omega)
      have hno1 : (span χ.D - t) * p ∉ startsColor eF s' := by
        intro h
        have hrs := (startsColor_readSig heF hwF hF hs' h hCS').2
        have := (hrowS ((span χ.D - t) * p) ⟨span χ.D - t, by omega, by omega, rfl⟩
          ⟨d', by omega⟩ h1).1
        apply hrs.2
        simpa [blk, Fin.last] using this
      exact terminal_plain_start_false heF hwF hs' hCS' (c := χ.ω.width - d') (j₀ := t)
        (by omega) hspanP hcutE ht hcap'.2 hno1 hst
    exact row0_vanish_above_of_maximal heF hwF hF (cutsF _ (hjp _ le_rfl)).1
      (cutsF _ (hjp _ le_rfl)).2 hno y hy
  · -- the turned terminal first row
    have hno : ∀ d', d < d' → d' ≤ χ.ω.width →
        ¬ ReadSig (antiT (Prof.properPaddedInverse PF)) (span χ.D * p) d' := by
      intro d' h1 h2 hRS
      obtain ⟨s', hs', hst, hCS'⟩ := readSig_startsColor heT hwT hF2 (by omega)
        (cutsG _ (hjp _ le_rfl)).1 hRS
      have hcap' := hcapOf s' d' hs' hCS' (by omega)
      have hno1 : (span χ.D - t) * p ∉ startsColor (turnPair eF) s' := by
        intro h
        have hrs := (startsColor_readSig heT hwT hF2 hs' h hCS').2
        have := (hrowS ((span χ.D - t) * p) ⟨span χ.D - t, by omega, by omega, rfl⟩
          ⟨d', by omega⟩ h1).2
        apply hrs.2
        simpa [blk, Fin.last] using this
      exact terminal_turned_start_false heF hwF hs' hCS' (c := χ.ω.width - d') (j₀ := t)
        (by omega) hspanP hcutE ht hcap'.1 hno1 hst
    exact row0_vanish_above_of_maximal heT hwT hF2 (cutsG _ (hjp _ le_rfl)).1
      (cutsG _ (hjp _ le_rfl)).2 hno y hy

/-- The first rows of the internal source heads vanish above `0` when no source read has a positive
signature at one internal head. -/
theorem hrowS_of_noPosSig {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < χ.ω.width)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    {CF IF : Finset (Fin (Prof.span PF + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF)
    (eF : CF ≃ IF)
    (heF : ∀ c d : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ))
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t < span χ.D)
    (hno : ¬ HasPosSig (Prof.properPaddedInverse PF) (t * p) χ.ω.width ∧
      ¬ HasPosSig (antiT (Prof.properPaddedInverse PF)) (t * p) χ.ω.width) :
    ∀ t', (∃ j, 1 ≤ j ∧ j < span χ.D ∧ t' = j * p) → ∀ y : Fin (χ.ω.width + 1), 0 < (y : ℕ) →
      blk (Prof.properPaddedInverse PF) t' t' (χ.ω.width + 1) 0 y = 0 ∧
        blk (antiT (Prof.properPaddedInverse PF)) t' t' (χ.ω.width + 1) 0 y = 0 := by
  classical
  obtain ⟨hm', cutsF, cutsG, -, -⟩ := chart_cut_families hχ hF' hD PF PH v hFeq hS
  obtain ⟨c1, c2⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
  have h0F : (0 : Fin (Prof.span PF + 1)) ∉ CF := by rw [c1]; exact Prof.properPadded_zero_notMem PF
  have hlF : Fin.last (Prof.span PF) ∉ IF := by rw [c2]; exact Prof.properPadded_last_notMem PF
  have hF2 := (board_antiT hF h0F hlF).1
  have heT := turnPair_mono eF heF
  have hwT := turnPair_weak eF hwF
  have hjp : ∀ j, j ≤ span χ.D → ∃ j', j' ≤ span χ.D ∧ j * p = j' * p := fun j hj => ⟨j, hj, rfl⟩
  rintro t'' ⟨j, hj1, hjM, rfl⟩ y hy
  obtain ⟨q1, q2⟩ := blk_head_eq hχ hF' hD PF PH v hFeq hS hm hw0 hnosp ht1 ht hj1 hjM
  have r1 := row0_vanish_of_noPosSig heF hwF hF (cutsF _ (hjp t ht.le)).1
    (cutsF _ (hjp t ht.le)).2 hno.1 y hy
  have r2 := row0_vanish_of_noPosSig heT hwT hF2 (cutsG _ (hjp t ht.le)).1
    (cutsG _ (hjp t ht.le)).2 hno.2 y hy
  refine ⟨?_, ?_⟩
  · have := congrFun (congrFun q1 0) y
    rw [this]; exact r1
  · have := congrFun (congrFun q2 0) y
    rw [this]; exact r2

/-- **`CapStarts` for units on a chart**, when no positive signature opens at the internal head `t`. -/
theorem capStarts_unit_of_chart {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur)
    {CF IF : Finset (Fin (Prof.span PF + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF)
    (eF : CF ≃ IF)
    (heF : ∀ c d : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ))
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t < span χ.D)
    (hmaxP : ∀ d', 0 < d' → d' ≤ χ.ω.width →
      ¬ ReadSig (Prof.properPaddedInverse PF) (t * p) d')
    (hmaxT : ∀ d', 0 < d' → d' ≤ χ.ω.width →
      ¬ ReadSig (antiT (Prof.properPaddedInverse PF)) (t * p) d') :
    CapStarts eF 1 p χ.ω.width t := by
  classical
  obtain ⟨c1, c2⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
  subst c1 c2
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF'
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  obtain ⟨hm', cutsF, cutsG, -, -⟩ := chart_cut_families hχ hF' hD PF PH v hFeq hS
  have h0F := Prof.properPadded_zero_notMem PF
  have hlF := Prof.properPadded_last_notMem PF
  obtain ⟨hF2, h0T, hlT⟩ := board_antiT hF h0F hlF
  have heT := turnPair_mono eF heF
  have hwT := turnPair_weak eF hwF
  have bal : ∀ j, j ≤ span χ.D →
      (∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < j * p → ((eF c : Fin (Prof.span PF + 1)) : ℕ) < j * p) ∧
      (∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < j * p + (χ.ω.width + 1) →
          ((eF c : Fin (Prof.span PF + 1)) : ℕ) < j * p + (χ.ω.width + 1)) := fun j hj =>
    ⟨balanced_of_isCut heF hwF hF (cutsF _ ⟨j, hj, rfl⟩).1,
      balanced_of_isCut heF hwF hF (cutsF _ ⟨j, hj, rfl⟩).2⟩
  have hsplit : ∀ j, j ≤ span χ.D → (span χ.D - j) * p + j * p = span χ.D * p := fun j hj => by
    rw [← Nat.add_mul]; congr 1; omega
  have balT : ∀ j, j ≤ span χ.D →
      (∀ c : (Finset.univ.image (Prof.properRow PF)).map Fin.revPerm.toEmbedding,
        ((c : Fin (Prof.span PF + 1)) : ℕ) < j * p →
          ((turnPair eF c : (Finset.univ.image (Prof.properCol PF)).map Fin.revPerm.toEmbedding) :
            Fin (Prof.span PF + 1)).val < j * p) ∧
      (∀ c : (Finset.univ.image (Prof.properRow PF)).map Fin.revPerm.toEmbedding,
        ((c : Fin (Prof.span PF + 1)) : ℕ) < j * p + (χ.ω.width + 1) →
          ((turnPair eF c : (Finset.univ.image (Prof.properCol PF)).map Fin.revPerm.toEmbedding) :
            Fin (Prof.span PF + 1)).val < j * p + (χ.ω.width + 1)) := fun j hj => by
    have h1 := hsplit j hj
    refine ⟨fun c hc => turn_cut eF (D := (span χ.D - j) * p + (χ.ω.width + 1)) (k := j * p)
        (by omega) (bal (span χ.D - j) (by omega)).2 c hc,
      fun c hc => turn_cut eF (D := (span χ.D - j) * p) (k := j * p + (χ.ω.width + 1))
        (by omega) (bal (span χ.D - j) (by omega)).1 c hc⟩
  have hb01 : ∀ c : (Finset.univ.image (Prof.properCol PF)),
      ((c : Fin (Prof.span PF + 1)) : ℕ) < 0 → ((eF c : Fin (Prof.span PF + 1)) : ℕ) < 0 :=
    fun c hc => absurd hc (Nat.not_lt_zero _)
  have hb02 : ∀ c : (Finset.univ.image (Prof.properCol PF)),
      ((c : Fin (Prof.span PF + 1)) : ℕ) < 0 + (χ.ω.width + 1) →
        ((eF c : Fin (Prof.span PF + 1)) : ℕ) < 0 + (χ.ω.width + 1) := fun c hc => by
    have := (bal 0 (Nat.zero_le _)).2 c (by simpa using hc)
    simpa using this
  have hT01 : ∀ c : (Finset.univ.image (Prof.properRow PF)).map Fin.revPerm.toEmbedding,
      ((c : Fin (Prof.span PF + 1)) : ℕ) < 0 →
        ((turnPair eF c : (Finset.univ.image (Prof.properCol PF)).map Fin.revPerm.toEmbedding) :
          Fin (Prof.span PF + 1)).val < 0 := fun c hc => absurd hc (Nat.not_lt_zero _)
  have hT02 : ∀ c : (Finset.univ.image (Prof.properRow PF)).map Fin.revPerm.toEmbedding,
      ((c : Fin (Prof.span PF + 1)) : ℕ) < 0 + (χ.ω.width + 1) →
        ((turnPair eF c : (Finset.univ.image (Prof.properCol PF)).map Fin.revPerm.toEmbedding) :
          Fin (Prof.span PF + 1)).val < 0 + (χ.ω.width + 1) := fun c hc => by
    have := (balT 0 (Nat.zero_le _)).2 c (by simpa using hc)
    simpa using this
  have htp : t * p ≤ span χ.D * p := Nat.mul_le_mul_right p ht.le
  have plain := capStarts_global_unit (a₀ := t * p) (w := χ.ω.width) heF hwF hF
    (by omega) (by omega) hb01 hb02 (bal t ht.le).1 (bal t ht.le).2 h0F
    (chart_alt_plain hχ hF' hD PF v hFeq eF hwF ht1 ht hb01 hb02 (bal t ht.le).1 (bal t ht.le).2)
    hmaxP
  have turned := capStarts_global_unit (e := turnPair eF) (L := antiT (Prof.properPaddedInverse PF))
    (a₀ := t * p) (w := χ.ω.width) heT hwT hF2 (by omega) (by omega) hT01 hT02
    (balT t ht.le).1 (balT t ht.le).2 h0T
    (chart_alt_turn hχ hF' hD PF v hFeq eF hwF ht1 ht (bal (span χ.D) le_rfl).1
      (bal (span χ.D) le_rfl).2 (bal (span χ.D - t) (by omega)).1 (bal (span χ.D - t) (by omega)).2
      hT01 hT02 (balT t ht.le).1 (balT t ht.le).2)
    hmaxT
  exact ⟨fun y hy => plain y hy, fun y hy => turned y hy⟩

/-- **`UniqueCaps` for the unit color** (`d = 0`, `c = w`) when no source read has a positive signature at
the internal head `t`, one of the two readings has a unit at its local position `0`, and it is the turned
one. -/
theorem uniqueCapsUnit_of_noPosSig {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < χ.ω.width)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    {CF IF : Finset (Fin (Prof.span PF + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF)
    (eF : CF ≃ IF)
    (heF : ∀ c d : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ))
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t < span χ.D)
    (hno : ¬ HasPosSig (Prof.properPaddedInverse PF) (t * p) χ.ω.width ∧
      ¬ HasPosSig (antiT (Prof.properPaddedInverse PF)) (t * p) χ.ω.width)
    (hone : startInd (startsColor eF 1) p t 0 + startInd (startsColor (turnPair eF) 1) p t 0 = 1)
    (hor : t * p ∉ startsColor eF 1) :
    UniqueCaps eF (Prof.properPaddedInverse PF) 1 p (span χ.D) χ.ω.width 0 := by
  classical
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hχ.span_data hF'
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  obtain ⟨hm', cutsF, cutsG, -, -⟩ := chart_cut_families hχ hF' hD PF PH v hFeq hS
  have hneutral := source_heads_eq_of_nospan hχ hF' hD PF PH v hFeq hS hm hw0 hnosp
  obtain ⟨CF0, IF0, CH0, IH0, hF0, hH0, h0F0, h0H0, hlF0, hlH0, -⟩ := span_head_boards PF PH hS hm
  obtain ⟨e1, e2⟩ := padded_sel_unique hF hF0
  subst e1 e2
  obtain ⟨c1, c2⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
  have hjp : ∀ j, j ≤ span χ.D → ∃ j', j' ≤ span χ.D ∧ j * p = j' * p := fun j hj => ⟨j, hj, rfl⟩
  have hbd : ∀ i, i ≤ span χ.D → i * p ≤ span χ.D * p := fun i hi => Nat.mul_le_mul_right p hi
  have hcutE : ∀ j, j ≤ span χ.D → ∀ c' : CF, ((c' : Fin (Prof.span PF + 1)) : ℕ) < j * p →
      ((eF c' : Fin (Prof.span PF + 1)) : ℕ) < j * p := fun j hj =>
    balanced_of_isCut heF hwF hF (cutsF _ (hjp j hj)).1
  have hcut1 : ∀ c' : CF, ((c' : Fin (Prof.span PF + 1)) : ℕ) < χ.ω.width + 1 →
      ((eF c' : Fin (Prof.span PF + 1)) : ℕ) < χ.ω.width + 1 := by
    have := balanced_of_isCut heF hwF hF (cutsF _ (hjp 0 (Nat.zero_le _))).2
    simpa using this
  have hN : ∀ j, 1 ≤ j → j < span χ.D → ∀ y, y ≤ χ.ω.width →
      (j * p + y ∈ startsColor eF 1 ↔ t * p + y ∈ startsColor eF 1) := by
    intro j hj1 hjM y hy
    have hwj : j * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by have := hbd j hjM.le; omega
    have hwt : t * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by have := hbd t ht.le; omega
    obtain ⟨s1, s2, -, -⟩ := head_sel_eq PF hspanP (by omega) hj1 hjM ht1 ht hneutral hwj hwt
    exact startsColor_shift_y heF hwF hF hwj hwt (cutsF _ (hjp j hjM.le)).1
      (cutsF _ (hjp j hjM.le)).2 (cutsF _ (hjp t ht.le)).1 (cutsF _ (hjp t ht.le)).2
      (by rw [c1]; exact s1) (by rw [c2]; exact s2) 1 hy
  have hmax0 : ∀ d', 0 < d' → d' ≤ χ.ω.width →
      ¬ ReadSig (Prof.properPaddedInverse PF) (t * p) d' ∧
        ¬ ReadSig (antiT (Prof.properPaddedInverse PF)) (t * p) d' :=
    fun d' h1 h2 => ⟨fun h => hno.1 ⟨d', h1, h2, h⟩, fun h => hno.2 ⟨d', h1, h2, h⟩⟩
  have hcap := capStarts_unit_of_chart hχ hF' hD PF PH v hFeq hS hF eF heF hwF ht1 ht
    (fun d' h1 h2 => (hmax0 d' h1 h2).1) (fun d' h1 h2 => (hmax0 d' h1 h2).2)
  obtain ⟨hR1, hR2⟩ := caps_starts_of_capStarts_unit (j₀ := t) heF hwF hw0 hspanP hcutE hcut1 ht1 ht
    hN hone hor hcap
  have hrowS := hrowS_of_noPosSig hχ hF' hD PF PH v hFeq hS hm hw0 hnosp hF eF heF hwF ht1 ht hno
  have hR3 := terminal_rows_vanish hχ hF' hD PF PH v hFeq hS hF eF heF hwF ht1 ht (d := 0) hrowS
    hmax0
  exact ⟨by simpa using hR1, fun y hy => by simpa using hR2 y hy, fun y hy => hR3 y hy⟩

end SkewRestorationClock.Operators
