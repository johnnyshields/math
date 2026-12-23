/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleRecordPhase
import SkewRestorationBash.Exit.MultipleLinkRecords
import SkewRestorationBash.Exit.MultipleGapPhase

/-!
# Link, cap and bottom cap data of actual records

For the gap next to a high component `Y` of the mate, the flag data of `gapPositions_of_link`,
`_of_cap` and `_of_bot` is supplied by the records of the selected chain: the profile hypotheses
of the board (`LinkHyps`, `CapHyps`, `BotCapHyps`) and the avoidance of the deleted row and column
by every position of the gap.  What remains for those three theorems is the window itself (its
cuts at the two ends of the gap) and the native reference.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod

section Data

variable {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
  {D H : Diagram} (hD : IsConnectedSkew D) (hD2 : 2 ≤ D.card) (hH : IsConnectedSkew H)
  (hwhole : cellSchur H = cellSchur (η.compose D))

include hη hq hD hD2 hH hwhole in
/-- **The link data of two consecutive records.** -/
theorem link_data_of_records {Ya Yb : Diagram} {xa xb : ℕ × ℕ}
    (hha : η.period.toNat ≤ span Ya) (hhb : η.period.toNat ≤ span Yb)
    (hra : ActualCellRecord H xa Ya) (hrb : ActualCellRecord H xb Yb)
    (hord : xa.1 + xa.2 ≤ xb.1) :
    ∃ sa ea sb eb : Fin (cellProfile H).1, xa = (sa.val + 1, ea.val - sa.val + 1) ∧
      xb = (sb.val + 1, eb.val - sb.val + 1) ∧
      (∀ hgen : (cellProfile H).2.zeta ⟨sa.val, by omega⟩ <
          (cellProfile H).2.xi ⟨sa.val + 1, by omega⟩,
        ∃ h : LinkHyps (cellProfile H).2 sa.val ea.val sb.val (eb.val - sa.val - 1),
          (∀ (j d : ℕ), η.width + 1 + (d + 1) = η.period.toNat → ∀ i : Fin (d + 1),
            ((j * η.period.toNat + (η.width + 1) + i.val : ℕ) : ℤ) ≠
              (cellProfile H).2.xi ⟨sb.val + 1, by omega⟩) ∧
          (∀ (j d : ℕ), η.width + 1 + (d + 1) = η.period.toNat → ∀ i : Fin (d + 1),
            ((j * η.period.toNat + (η.width + 1) + i.val : ℕ) : ℤ) ≠
              (cellProfile H).2.zeta ⟨ea.val, by omega⟩)) := by
  obtain ⟨sa, ea, hba, hxa, hca, hra'⟩ := actual_record_phases hη hq hD hD2 hH hwhole hha hra
  obtain ⟨sb, eb, hbb, hxb, hcb, hrb'⟩ := actual_record_phases hη hq hD hD2 hH hwhole hhb hrb
  refine ⟨sa, ea, sb, eb, hxa, hxb, fun hgen => ?_⟩
  have hlt : ea.val < sb.val := by
    rw [hxa, hxb] at hord
    simp only at hord
    have := hba.le
    have := hbb.le
    omega
  refine ⟨linkHyps_of_records _ hba hbb hlt hgen, ?_, ?_⟩
  · intro j d hdp i
    apply gap_position_ne_row hdp _ i
    have := hrb'
    rwa [xN_eq_xi _ (by omega)] at this
  · intro j d hdp i
    apply gap_position_ne_col hdp _ i
    have := hca
    rwa [zN_eq_zeta _ (by omega)] at this

include hη hq hD hD2 hH hwhole in
/-- **The top cap data of the first record.** -/
theorem cap_data_of_record {Y : Diagram} {x : ℕ × ℕ} (hh : η.period.toNat ≤ span Y)
    (hr : ActualCellRecord H x Y) :
    ∃ s e : Fin (cellProfile H).1, x = (s.val + 1, e.val - s.val + 1) ∧
      ∃ h : CapHyps (cellProfile H).2 s.val e.val,
        ∀ (j d : ℕ), η.width + 1 + (d + 1) = η.period.toNat → ∀ i : Fin (d + 1),
          ((j * η.period.toNat + (η.width + 1) + i.val : ℕ) : ℤ) ≠
            (cellProfile H).2.xi ⟨s.val + 1, by omega⟩ := by
  obtain ⟨s, e, hb, hx, hc, hr'⟩ := actual_record_phases hη hq hD hD2 hH hwhole hh hr
  refine ⟨s, e, hx, capHyps_of_record _ hb, fun j d hdp i => ?_⟩
  apply gap_position_ne_row hdp _ i
  have := hr'
  rwa [xN_eq_xi _ (by omega)] at this

include hη hq hD hD2 hH hwhole in
/-- **The bottom cap data of the last record.** -/
theorem bot_data_of_record {Y : Diagram} {x : ℕ × ℕ} (hh : η.period.toNat ≤ span Y)
    (hr : ActualCellRecord H x Y) :
    ∃ s e : Fin (cellProfile H).1, x = (s.val + 1, e.val - s.val + 1) ∧
      ∀ {n' : ℕ} (hm : s.val + n' + 1 = (cellProfile H).1)
        (hgen : (cellProfile H).2.zeta ⟨s.val, by omega⟩ <
          (cellProfile H).2.xi ⟨s.val + 1, by omega⟩),
      ∃ h : BotCapHyps (cellProfile H).2 s.val e.val n',
        ∀ (j d : ℕ), η.width + 1 + (d + 1) = η.period.toNat → ∀ i : Fin (d + 1),
          ((j * η.period.toNat + (η.width + 1) + i.val : ℕ) : ℤ) ≠
            (cellProfile H).2.zeta ⟨e.val, by omega⟩ := by
  obtain ⟨s, e, hb, hx, hc, hr'⟩ := actual_record_phases hη hq hD hD2 hH hwhole hh hr
  refine ⟨s, e, hx, fun hm hgen => ⟨botCapHyps_of_record _ hm hb hgen, fun j d hdp i => ?_⟩⟩
  apply gap_position_ne_col hdp _ i
  have := hc
  rwa [zN_eq_zeta _ (by omega)] at this

end Data

end SkewRestorationBash
