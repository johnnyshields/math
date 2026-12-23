/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2Cases.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2Cases1

/-!
# The nonspanning case split of `RibbonSelIncl`: one theorem

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`): no internal head of the mate spans, so the internal heads of the source are one neutral
choice, and the pair of largest initial signatures is absent or units (case `S`), tied (case `T`), or
a largest signature occurs once (case `U`).

`ribbonSelIncl_of_cases` concludes the statement of `RibbonSelIncl` at an internal head `t` from the named
inputs of the branches only:

* `hU`: for a color `s` of span `d` with a start of the signature pair at the local position `0` of every
  internal head, the owner of the terminal copy and the other colors of span `d`
  (`UniqueEndInputs`), on the boards of the mate when the signature is in the turned source read, on
  the boards of the half-turn (`RotBoards`) when it is in the plain read;
* `hUnit`: the same for a single unit (`UnitInputs`).

The tied case, the case with no positive signature and a unit count other than `1`, and `UniqueLastColumn`
need no input.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **Admissible boards of the half-turn of a source and its mate.** -/
structure RotBoards {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hm : Prof.span PH = Prof.span PF) where
  CF : Finset (Fin (Prof.span PF.rotate + 1))
  IF : Finset (Fin (Prof.span PF.rotate + 1))
  CH : Finset (Fin (Prof.span PF.rotate + 1))
  IH : Finset (Fin (Prof.span PF.rotate + 1))
  hF : IsPaddedInverse (mulMat (Prof.span PF.rotate) jtSeries) (Prof.properPaddedInverse PF.rotate)
    CF IF
  hH : IsPaddedInverse (mulMat (Prof.span PF.rotate) jtSeries)
    ((rotHm PF PH hm) ▸ Prof.properPaddedInverse PH.rotate) CH IH
  eF : CF ≃ IF
  eH : CH ≃ IH
  heF : ∀ c d : CF, ((c : Fin (Prof.span PF.rotate + 1)) : ℕ) < (d : Fin (Prof.span PF.rotate + 1)) →
    ((eF c : Fin (Prof.span PF.rotate + 1)) : ℕ) < ((eF d : Fin (Prof.span PF.rotate + 1)) : ℕ)
  hwF : ∀ c : CF, ((c : Fin (Prof.span PF.rotate + 1)) : ℕ) ≤
    ((eF c : Fin (Prof.span PF.rotate + 1)) : ℕ)
  heH : ∀ c d : CH, ((c : Fin (Prof.span PF.rotate + 1)) : ℕ) < (d : Fin (Prof.span PF.rotate + 1)) →
    ((eH c : Fin (Prof.span PF.rotate + 1)) : ℕ) < ((eH d : Fin (Prof.span PF.rotate + 1)) : ℕ)
  hwH : ∀ c : CH, ((c : Fin (Prof.span PF.rotate + 1)) : ℕ) ≤
    ((eH c : Fin (Prof.span PF.rotate + 1)) : ℕ)

/-- Rotated boards exist. -/
theorem rotBoards_nonempty {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) :
    Nonempty (RotBoards PF PH hm) := by
  obtain ⟨CF, IF, CH, IH, hF, hH, -⟩ := span_head_boards PF.rotate PH.rotate (by
    rw [Profile.schur_rotate, Profile.schur_rotate]; exact hS) (rotHm PF PH hm)
  obtain ⟨eF, heF⟩ := exists_sorted_pairing (padded_card_eq hF)
  obtain ⟨eH, heH⟩ := exists_sorted_pairing (padded_card_eq hH)
  exact ⟨⟨CF, IF, CH, IH, hF, hH, eF, eH, heF, padded_col_le_row hF eF heF, heH,
    padded_col_le_row hH eH heH⟩⟩

/-- **The owner of the terminal copy and the other colors of span `d`** (the inputs `hown`, `hoth` of the
unique-end branch). -/
def UniqueEndInputs {m : ℕ} {CH IH : Finset (Fin (m + 1))} (eH : CH ≃ IH) (s : Lambda)
    (p w M d : ℕ) : Prop :=
  w - d ∈ startsColor eH s ∧
    ∀ t', 1 ≤ t' → t' < M → ∀ E : PoleExp, (E.b : ℕ) = d → ¬ Associated E.s s → ∀ l, l ≤ w →
      startInd (startsColor eH E.s) p t' l = startInd (startsColor eH E.s) p 0 l

/-- **The owner of the terminal unit** (the input `hown` of the unit branch). -/
def UnitInputs {m : ℕ} {CH IH : Finset (Fin (m + 1))} (eH : CH ≃ IH) (w : ℕ) : Prop :=
  w ∈ startsColor eH 1

/-- **The nonspanning case split of `RibbonSelIncl`** at an internal head `t` (no internal head of the
mate spans), from the named inputs of the branches. -/
theorem ribbonSelIncl_of_cases {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r : ℕ}
    (PF PH : Profile (r + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < χ.ω.width)
    {M' : ℕ} (hM' : span χ.D = M' + 1) (hwz : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    {CF IF CH IH : Finset (Fin (Prof.span PF + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF)
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH)
    (eF : CF ≃ IF) (eH : CH ≃ IH)
    (heF : ∀ c d : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ))
    (heH : ∀ c d : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eH c : Fin (Prof.span PF + 1)) : ℕ) < ((eH d : Fin (Prof.span PF + 1)) : ℕ))
    (hwH : ∀ c : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eH c : Fin (Prof.span PF + 1)) : ℕ))
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t < span χ.D)
    (hU : ∀ (s : Lambda) (d : ℕ), Prime s → 0 < d → d ≤ χ.ω.width → ColorSpan s d →
      (∀ d', d < d' → d' ≤ χ.ω.width →
        ¬ ReadSig (Prof.properPaddedInverse PF) (t * p) d' ∧
          ¬ ReadSig (antiT (Prof.properPaddedInverse PF)) (t * p) d') →
      (∀ j, 1 ≤ j → j < span χ.D →
        startInd (startsColor eF s) p j 0 + startInd (startsColor (turnPair eF) s) p j 0 = 1) →
      (t * p ∉ startsColor eF s → UniqueEndInputs eH s p χ.ω.width (span χ.D) d) ∧
      (t * p ∈ startsColor eF s → ∀ R : RotBoards PF PH hm,
        UniqueEndInputs R.eH s p χ.ω.width (span χ.D) d))
    (hUnit : (t * p ∉ startsColor eF 1 → UnitInputs eH χ.ω.width) ∧
      (t * p ∈ startsColor eF 1 → ∀ R : RotBoards PF PH hm, UnitInputs R.eH χ.ω.width)) :
    (∀ j, 1 ≤ j → j < M' + 1 → ∀ hws : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1,
        Incl χ.ω.width (j * p) hwz hws (Finset.univ.image (Prof.properCol PH))
          (Finset.univ.image (Prof.properRow PH))) ∧
      (∀ j, 1 ≤ j → j < M' + 1 →
        ∀ hws : (M' + 1 - j) * p + (χ.ω.width + 1) ≤ Prof.span PH + 1,
        Incl χ.ω.width ((M' + 1 - j) * p) hwz hws
          ((Finset.univ.image (Prof.properRow PH)).map Fin.revPerm.toEmbedding)
          ((Finset.univ.image (Prof.properCol PH)).map Fin.revPerm.toEmbedding)) := by
  classical
  obtain ⟨R0⟩ := rotBoards_nonempty PF PH hS hm
  rcases nonspanning_cases (Prof.properPaddedInverse PF) (antiT (Prof.properPaddedInverse PF)) (t * p)
    χ.ω.width with hno | hT | hLO
  · -- no positive signature
    by_cases h1 : startInd (startsColor eF 1) p t 0 + startInd (startsColor (turnPair eF) 1) p t 0 = 1
    · by_cases hp : t * p ∈ startsColor eF 1
      · exact ribbonSelIncl_unit_flip hχ hF' hD PF PH v hFeq hS hm hw0 hM' hwz hnosp hF eF heF hwF ht1
          ht hno h1 hp R0.hF R0.hH R0.eF R0.eH R0.heF R0.hwF R0.heH R0.hwH ((hUnit.2 hp R0))
      · exact ribbonSelIncl_unit_branch hχ hF' hD PF PH v hFeq hS hm hw0 hM' hwz hnosp hF hH eF eH heF
          hwF heH hwH ht1 ht hno h1 hp (hUnit.1 hp)
    · exact ribbonSelIncl_noPosSig_even_branch hχ hF' hD PF PH v hFeq hS hm hw0 hM' hwz hnosp hF hH eF eH
        heF hwF heH hwH ht1 ht hno h1
  · exact ribbonSelIncl_tied_branch hχ hF' hD PF PH v hFeq hS hm hM' hwz ht1 ht hnosp hT
  · -- a largest signature occurs once
    obtain ⟨d, hd0, hdw, hcar, hmax, hnot⟩ := hLO
    obtain ⟨s, hprime, hCS, hsrc0⟩ := hsrc0_at hχ hF' hD PF PH v hFeq hS hm hw0 hnosp hF eF heF hwF ht1
      ht hd0 hcar hnot
    obtain ⟨hm', cutsF, cutsG, -, -⟩ := chart_cut_families hχ hF' hD PF PH v hFeq hS
    obtain ⟨c1, c2⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
    have h0F : (0 : Fin (Prof.span PF + 1)) ∉ CF := by rw [c1]; exact Prof.properPadded_zero_notMem PF
    have hlF : Fin.last (Prof.span PF) ∉ IF := by rw [c2]; exact Prof.properPadded_last_notMem PF
    have hF2 := (board_antiT hF h0F hlF).1
    have hj : ∃ j', j' ≤ span χ.D ∧ t * p = j' * p := ⟨t, ht.le, rfl⟩
    have hjw : ∃ j', j' ≤ span χ.D ∧ t * p = j' * p := hj
    have hca := (cutsF _ hj).1
    have hcaw := (cutsF _ hj).2
    have hca' := (cutsG _ hj).1
    have hcaw' := (cutsG _ hj).2
    have hFne := hFne_of_cases heF hwF (turnPair_mono eF heF) (turnPair_weak eF hwF) hF hF2 hca hcaw
      hca' hcaw' hd0 hdw hcar hmax hnot
    obtain ⟨hinp1, hinp2⟩ := hU s d hprime hd0 hdw hCS hmax hsrc0
    by_cases hor : t * p ∈ startsColor eF s
    · exact ribbonSelIncl_largestOnce_flip_nolast hχ hF' hD PF PH v hFeq hS hm hw0 hM' hwz hnosp hF eF
        heF hwF ht1 ht hprime hd0 hdw hCS hmax hsrc0 hor hFne R0.hF R0.hH R0.eF R0.eH R0.heF R0.hwF
        R0.heH R0.hwH (hinp2 hor R0).1 (hinp2 hor R0).2
    · exact ribbonSelIncl_of_data_nolast hχ hF' hD PF PH v hFeq hS hm hw0 hM' hwz hnosp hF hH eF eH heF
        hwF heH hwH ht1 ht hprime hd0 hdw hCS hmax hsrc0 hFne hor (hinp1 hor).1 (hinp1 hor).2

end SkewRestorationClock.Operators
