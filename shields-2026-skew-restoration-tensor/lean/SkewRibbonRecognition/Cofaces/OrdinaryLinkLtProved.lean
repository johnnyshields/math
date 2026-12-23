-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryLinkLtProved.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryLinkLtProved.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryLinkLtProved.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryLinkLt
import SkewRibbonRecognition.Cofaces.OrdinaryLowRow
import SkewRibbonRecognition.Cofaces.OrdinaryPrivateCol

/-!
# The ordinary link below `r`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-zero`: the row reader and the
column reader of `OrdinaryLinkLt` at an ordinary landing.  A row below `r` is read by
`ordinary_low_row_absent_proved`; a column is `0` (always present), below `v + 1` (the low-column
reader) or in `(v, r)` (the private-column reader).  When the finer has no native rows the
response entries carry no index `σ`, and the column reader is vacuous: then `t = 0` is the only
column below `r`, and the periodicity of the column word excludes every column in `(v, N_J)`.

* `ordinaryLinkLt_proved`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **The ordinary link below `r`.** -/
theorem ordinaryLinkLt_proved : OrdinaryLinkLt := by
  classical
  intro n F H χ ψ L hctx hW hca s t hph hOC
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨hs1, hsv, ht0, hts, hv1, hvr, -⟩ := ordWords hl hW hca hph
  obtain ⟨hBi, hCi, hBB, hCC⟩ := landing_listings hca hW hph
  refine ⟨fun i hvi hiN hd1 hd2 hiX hbX => ?_, fun j hjY hvj hjN hjne hd0 hdr => ?_⟩
  · obtain ⟨β, -, -⟩ := Finset.mem_image.mp ((hBB _).2 ⟨hbX, hd1, hd2⟩)
    have hmem : i ∈ availableRows L.μ.E L.μ.width :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hvi, hiN⟩, hiX⟩
    exact ordinary_low_row_absent_proved hca hW hph β ⟨i, hmem⟩ hd1 hd2 (hOC β (.inl ⟨i, hmem⟩))
      hbX
  · by_cases hz : j - L.δ = 0
    · rw [hz]; exact zero_mem_betaY _
    have hd : 0 < j - L.δ := by omega
    by_cases hcard : (landingRows L).card = 0
    · exfalso
      have hcol : ∀ y ∈ betaY L.μ.E, 0 ≤ y → y < L.μ.period → y = t := by
        intro y hy h0 hyr
        by_contra hne
        have := (hCC y).2 ⟨hy, h0, hyr, hne⟩
        obtain ⟨k, -, -⟩ := Finset.mem_image.mp this
        exact absurd k.isLt (by omega)
      have ht0' : t = 0 := (hcol 0 (zero_mem_betaY _) le_rfl (by omega)).symm
      have hjy := (mem_betaY_iff_Yw hJ j).mp hjY
      by_cases hjr : j < L.μ.period
      · have := hcol j hjY (by omega) hjr
        omega
      · obtain ⟨-, -, -, hyr⟩ := ordinary_slots hl hca hph hW
        by_cases hx0 : j - L.μ.period = 0
        · have : j = L.μ.period + t := by omega
          rw [this] at hjy
          have := hjy.2.2
          omega
        · have hper := (ordinary_period hl hca hph hW (x := j - L.μ.period) (by omega)
            (by omega)).2 (by omega)
          rw [show L.μ.period + (j - L.μ.period) = j by ring, hjy.2.2] at hper
          have hxY := (mem_betaY_iff_Yw hJ (j - L.μ.period)).mpr ⟨by omega, by omega, hper⟩
          have := hcol _ hxY (by omega) (by omega)
          omega
    · have σ : Fin (landingRows L).card := ⟨0, Nat.pos_of_ne_zero hcard⟩
      have hmem : j ∈ availableCols L.μ.E L.μ.width :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hvj, hjN⟩, hjY⟩
      by_cases hle : j - L.δ ≤ L.μ.width
      · exact ordinary_low_col_present_proved hca hW hph σ ⟨j, hmem⟩ hd hle (hOC σ (.inr ⟨j, hmem⟩))
      · exact ordinary_private_col_present_proved hca hW hph σ ⟨j, hmem⟩ (not_le.mp hle) hdr
          (hOC σ (.inr ⟨j, hmem⟩))

end SkewRibbonRecognition
