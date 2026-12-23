/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonLiveWindowRight
import SkewRestorationBash.Exit.RibbonLiveWindowWordsProfile
import SkewRestorationBash.OrdinaryOneTailCapReturn

/-!
# The source cap multiplier at a live pin

At a live pin of the source, the first series `right` of the cleared residue of the window head
agrees through degree `w` with the coframe of the realized head of the window flags.  The realized
head has the closed words of the mark, hence the coframe of the mark, and the cap multiplier of the
source cap is that coframe by the center lemma.  So the cap multiplier agrees with `right` through
degree `w`.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction MarkedInner

local notation "Kphys" => PhysicalCoframeField

/-- **The cap multiplier of the source at a live pin** is the first factor of the window residue,
through degree `w`. -/
theorem source_hg_of_window {ω : MarkedInner} {D H W : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNH : span H = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (α : markedCapLowerField ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    (hcap : HasPhysicalSquareCutBefore H (ω.width + 1))
    (hlive : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0)
    (Q : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hQ : Q.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j)
    (right left : PowerSeries (markedCapLowerField ω.width))
    (hright : PowerSeries.constantCoeff right = 1)
    (hleft : PowerSeries.constantCoeff (left *
      (liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
        (OneTailActualCap.ofCut H ω.width hcap).no_zero : PowerSeries (markedCapLowerField ω.width)))
      = 1)
    (hcl : HasClearedLiveMatrix (markedCapRawEval ω.width) α Q
      (-coframeTensor ω.width ((↑(liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
        (OneTailActualCap.ofCut H ω.width hcap).no_zero)⁻¹ : PowerSeries (markedCapLowerField ω.width))
          * right)
        (left * (liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
          (OneTailActualCap.ofCut H ω.width hcap).no_zero : PowerSeries (markedCapLowerField ω.width)))))
    (hWc : IsConnectedSkew W) (hWw : span W = ω.width)
    (hwords : ∀ k : ℕ, k ≤ ω.width →
      Xw H ((j * ω.period.toNat + k : ℕ) : ℤ) = Xw W (k : ℤ) ∧
      Yw H ((j * ω.period.toNat + k : ℕ) : ℤ) = Yw W (k : ℤ))
    (hα : noTailTopEval ω.width (X - C α) = noTailPanelMonic (cellProfile W).2)
    (hr : (OneTailActualCap.ofCut H ω.width hcap).rows.map Fin.valEmbedding ⊆
      insert ω.width (SkewCoframeRigidity.Coframe.rowSet (profileBetaDiagram (cellProfile W).2)))
    (hc : SkewCoframeRigidity.Coframe.colSet (profileBetaDiagram (cellProfile W).2) ⊆
      (OneTailActualCap.ofCut H ω.width hcap).cols.map Fin.valEmbedding) :
    PowerSeries.trunc (ω.width + 1)
      (liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
        (OneTailActualCap.ofCut H ω.width hcap).no_zero : PowerSeries (markedCapLowerField ω.width)) =
      PowerSeries.trunc (ω.width + 1) right := by
  obtain ⟨V, Rs, q, hVc, hVw, hRs, hq0, htr, hVwords⟩ :=
    window_right_realized hω hp hD hI hH hWhole hNH hN α hj hjM hcap hlive Q hQ right left hright
      hleft hcl
  have hVW : cellPhysicalCoframe V = cellPhysicalCoframe W :=
    cellPhysicalCoframe_eq_of_words V W hVc hWc hVw hWw (fun k hk => by
      obtain ⟨h1, h2⟩ := hVwords k hk
      obtain ⟨h3, h4⟩ := hwords k hk
      exact ⟨h1.symm.trans h3, h2.symm.trans h4⟩)
  have hp0 := ordinary_one_tail_source_center_at_live_root (OneTailActualCap.ofCut H ω.width hcap)
    hWc hWw α (ordinary_one_tail_physical_root (cellProfile W).2 α hα) hr hc
  rw [htr]
  apply Polynomial.ext
  intro n
  rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
  by_cases hn : n < ω.width + 1
  · rw [if_pos hn, if_pos hn]
    apply (algebraMap (markedCapLowerField ω.width) PhysicalCoframeField).injective
    have h1 := hp0 ⟨n, hn⟩
    have h2 := hRs ⟨n, hn⟩
    rw [hVW] at h2
    exact h1.trans h2.symm
  · rw [if_neg hn, if_neg hn]

end SkewRestorationBash
