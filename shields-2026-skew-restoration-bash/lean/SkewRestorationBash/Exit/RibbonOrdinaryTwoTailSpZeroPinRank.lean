/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSpBothLiveMate
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpSourceZeroCenters

/-!
# The rank of the mate caps against the spanning zero board

The two actual caps of the mate have as many columns as the rank of the live mark, which is one
more than the rank of the spanning zero board that deletes one row slot of the live mark.
-/

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewRibbonPeriod (betaX betaY)

/-- The spanning zero board has one proper row fewer than the live mark. -/
theorem tts_zero_rank_succ {χ : Chart} {s t : ℤ} (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t) :
    (cellProfile (spZ χ.ω s t hTT.2.2)).1 + 1 = (cellProfile χ.ω.W).1 := by
  have hωL : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hωL.nonemptyMark.2.1
  have hp2 : 2 ≤ χ.ω.period := by
    have h := hχ.1.two_le_period
    have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := hχ.1.2.2.2.period_toNat_cast
    rw [← hpZ]; exact_mod_cast h
  obtain ⟨hZc, hZs, hZr, hZcol⟩ := spZ_spec χ.ω s t hTT.2.2
  have hXs : Xw χ.ω.W s = 1 := (ordinary_source_hh_live_contacts hωL hχ.1.1 hHH hp2 hph).1
  have hsmem : s ∈ ordinaryFullRows χ.ω.W := by
    rw [← asym_betaX_eq_fullRows hWc, SkewRibbonPeriod.mem_betaX_iff_Xw hWc]
    exact ⟨by have := hph.1; omega, hph.2.1, hXs⟩
  have hcZ : (betaX (spZ χ.ω s t hTT.2.2)).card = (cellProfile (spZ χ.ω s t hTT.2.2)).1 + 1 := by
    rw [SkewRibbonPeriod.betaX,
      Finset.card_image_of_injective _ (cellProfile _).2.xi_strictAnti.injective]
    simp
  have hcW : (betaX χ.ω.W).card = (cellProfile χ.ω.W).1 + 1 := by
    rw [SkewRibbonPeriod.betaX,
      Finset.card_image_of_injective _ (cellProfile _).2.xi_strictAnti.injective]
    simp
  rw [asym_betaX_eq_fullRows hZc, hZr, Finset.card_erase_of_mem hsmem,
    ← asym_betaX_eq_fullRows hWc] at hcZ
  omega

/-- **The cap ranks of the mate.**  Both actual caps of the mate have one more column than the
rank of the spanning zero board. -/
theorem tts_zero_pin_ranks {H : Diagram} {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    {j₀ : ℕ} (hj₀ : 0 < j₀) (hj₀M : j₀ < span χ.D)
    (hlf : ordinarySourceLiveBit χ.D j₀ = true)
    (hlt : ordinarySourceLiveBit (rotate χ.D) j₀ = true)
    (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1)) :
    (OneTailActualCap.ofCut H χ.ω.width hd₀).cols.card =
        (cellProfile (spZ χ.ω s t hTT.2.2)).1 + 1 ∧
      (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).cols.card =
        (cellProfile (spZ χ.ω s t hTT.2.2)).1 + 1 := by
  have hωL : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hωL.nonemptyMark.2.1
  obtain ⟨-, hw0, -⟩ := ordinary_one_tail_original_grid hχ hW hI hH hs
  have hα : noTailTopEval χ.ω.width (X - C (ttAlpha χ.ω.W χ.ω.width)) =
      noTailPanelMonic (cellProfile χ.ω.W).2 := ttAlpha_spec hWc hw0 rfl
  obtain ⟨m₀, m₁, U₀, U₁, hm, ⟨⟨hcols0, -⟩, ⟨hcols1, -⟩⟩,
      ⟨hU₀, hU₁, hcW₀, hcW₁, hsp₀, hsp₁, hsch₀, hsch₁, -, -⟩, -⟩ :=
    tts_mate_both_live_flags hχ hW hHH hI hH hs hph hTT hTT.1 hNF hNH
      (ttAlpha χ.ω.W χ.ω.width) hα hj₀ hj₀M hlf hlt hd₀ hd₁
  have hrk := tts_zero_rank_succ hχ hW hHH hph hTT
  have hr₀ : m₀ = (cellProfile χ.ω.W).1 := by
    have h := cellProfile_fst_eq_of_cellSchur_eq hcW₀ hWc hsch₀
    rw [← h]
    simp [betaRealize, cellProfile_cells]
  have hr₁ : m₁ = (cellProfile χ.ω.W).1 := hm.trans hr₀
  have c₀ := congrArg Finset.card hcols0
  have c₁ := congrArg Finset.card hcols1
  rw [Finset.card_map, SkewCoframeRigidity.Coframe.card_colSet] at c₀ c₁
  omega

end SkewRestorationBash
