/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedSourceCapInclusions
import SkewRestorationBash.Exit.MixedLiveCapAssembly
import SkewRestorationBash.Exit.MixedFirstPoleProduct
import SkewRestorationBash.Exit.MixedLiveCapTwo
import SkewRestorationBash.OrdinaryOneTailCalibration

/-!
# The caps of the mate of a mixed (c) source from the live pole of its mark

`mixed_live_caps_of_residue` is the mixed analog of `two_tail_live_flags_of_single_tensor` with both
heads carrying the pole: the two first caps of the source give the reference product
(`ordinary_one_tail_source_product_of_live_root`, from the inclusions of
`mixed_c_source_cap_inclusions`), the mate has the same paired product at the pole
(`mixed_first_pole_product`) and the same paired trace, and `mixed_live_cap_assembly` then gives the
flags of the two caps of the mate: one has exactly the proper columns of the mark and all its rows but
one, the other all its rows and the proper columns with one inserted.  The residue branch of the two
heads is the input.

Sorry-free.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (rowSet colSet span)
open SkewCofactorIndependence (BetaDiagram)


/-- **The caps of the mate of a mixed (c) source from the live pole of its mark.**  `U` is a connected
diagram coequal with the mark (for an all-live source, the mark itself or a coequal head), `E false`
and `E true` the beta diagrams of the heads, `R σ` their coframes at the pole, and
`hres` the residue branch of the two heads of the mate. -/
theorem mixed_live_caps_of_residue {F H U : Diagram} {χ : Chart} {N : ℕ}
    (hF₀ : F = χ.ω.compose χ.D) (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty)
    (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hU : IsConnectedSkew U) (hUw : span U = χ.ω.width) (hEq : cellSchur χ.ω.W = cellSchur U)
    (hNF : span F = N + 1) (hNH : span H = N + 1)
    (hFTop : (cellProfile F).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hcut : HasPhysicalSquareCutBefore F (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate F) (χ.ω.width + 1))
    (α : markedCapLowerField χ.ω.width)
    (hα : SkewCoframeRigidity.Coframe.topQuotientOf physicalCoframeLetters
      (profileBetaDiagram (cellProfile χ.ω.W).2) =
        physicalCoframeLetters χ.ω.width - algebraMap (markedCapLowerField χ.ω.width)
          PhysicalCoframeField α)
    (hα' : SkewCoframeRigidity.Coframe.topQuotientOf physicalCoframeLetters
      (profileBetaDiagram (cellProfile (rotate χ.ω.W)).2) =
        physicalCoframeLetters χ.ω.width - algebraMap (markedCapLowerField χ.ω.width)
          PhysicalCoframeField α)
    (mate : ∀ σ : Bool, OneTailActualCap (if σ then rotate H else H) χ.ω.width)
    (E : Bool → BetaDiagram ((cellProfile χ.ω.W).1 + 1)) (hE : ∀ σ, (E σ).Connected)
    (hEw : ∀ σ, span (E σ) = χ.ω.width)
    (R : Bool → PowerSeries (markedCapLowerField χ.ω.width))
    (S : PowerSeries (markedCapLowerField χ.ω.width)) (hS : PowerSeries.constantCoeff S = 1)
    (hCoe : ∀ σ (i : Fin (χ.ω.width + 1)), algebraMap (markedCapLowerField χ.ω.width)
      PhysicalCoframeField (PowerSeries.coeff i.val (R σ)) = (physicalCoframe (E σ)).coeff i.val)
    (hRf : ∀ i : Fin (χ.ω.width + 1), algebraMap (markedCapLowerField χ.ω.width)
      PhysicalCoframeField (PowerSeries.coeff i.val (R false)) =
        (cellPhysicalCoframe U).coeff i.val)
    (hRr : ∀ i : Fin (χ.ω.width + 1), algebraMap (markedCapLowerField χ.ω.width)
      PhysicalCoframeField (PowerSeries.coeff i.val (R true)) =
        (cellPhysicalCoframe (rotate U)).coeff i.val)
    (Fpair : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) PhysicalCoframeField)
    (Hhead : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) PhysicalCoframeField)
    (hPair : Fpair = Hhead false + Hhead true)
    (hres : LiveCapResidueBranch (markedCapRawEval χ.ω.width) α Fpair Hhead
      (fun σ => liveCapGaugeResidue α (mate σ).lowerInverse (mate σ).no_zero) R S) :
    ∃ τ : Bool,
      (((mate τ).cols.map Fin.valEmbedding = colSet (E τ) ∧
        ∃ a ∈ insert χ.ω.width (rowSet (E τ)), a ∉ (mate τ).rows.map Fin.valEmbedding ∧
          (mate τ).rows.map Fin.valEmbedding = (insert χ.ω.width (rowSet (E τ))).erase a)) ∧
      (∃ u, u ∉ colSet (E (!τ)) ∧
        (mate (!τ)).cols.map Fin.valEmbedding = insert u (colSet (E (!τ))) ∧
        (mate (!τ)).rows.map Fin.valEmbedding = insert χ.ω.width (rowSet (E (!τ)))) := by
  subst hF₀
  classical
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hw : 0 < χ.ω.width := hχ.1.2.2.2.width_pos_of_nonempty hW
  obtain ⟨hM, hw0, hp, hFspan, hHspan, sf, sfr, sh, shr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hF := isConnectedSkew_of_isSourceMinimal hχ
  have hwN : χ.ω.width < N + 1 := by
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show 1 ≤ span χ.D by omega)
    omega
  let w := χ.ω.width
  let A : OneTailActualCap (χ.ω.compose χ.D) w := OneTailActualCap.ofCut _ w hcut
  let B : OneTailActualCap (rotate (χ.ω.compose χ.D)) w := OneTailActualCap.ofCut _ w hcutr
  have hm := ordinary_one_tail_original_true_cap_pair hF hH hs hNF hNH hN hp hM
    sf sfr sh shr A B (mate false) (mate true)
  obtain ⟨hr₀, hc₀, hr₁, hc₁⟩ := mixed_c_source_cap_inclusions hχ hW hc hph hF hNF hFTop hwN hcut
    hcutr
  obtain ⟨hcA, hcB⟩ := mixed_c_source_cap_cols_card hχ hW hc hph hF hNF hFTop hwN hcut hcutr
  have hRef := ordinary_one_tail_source_product_of_live_root hWc hU hEq hw rfl hUw α A B hα hα'
    hr₀ hr₁ hc₀ hc₁ R hRf hRr
  have hpole := mixed_first_pole_product hχ hW hI hH hs α A B (mate false) (mate true)
  dsimp only at hpole
  let source : ∀ σ : Bool, OneTailActualCap (if σ then rotate (χ.ω.compose χ.D)
      else χ.ω.compose χ.D) w :=
    fun σ => Bool.rec (motive := fun σ => OneTailActualCap (if σ then rotate (χ.ω.compose χ.D)
      else χ.ω.compose χ.D) w) A B σ
  have hTrace := trace_paired_live_caps (fun τ => (source τ).physicalBoard.inverse)
    (fun τ => (source τ).no_zero) (fun τ => (source τ).physicalBoard.inverse_mul_raw)
  change -Matrix.trace ((liveCapNormalized (source false).physicalBoard.inverse
      (source false).no_zero + liveCapNormalized (source true).physicalBoard.inverse
      (source true).no_zero) * rawBeforePole w) =
    (((source false).cols.card + (source true).cols.card : ℕ) : PhysicalCoframeField) at hTrace
  have hRank : (source false).cols.card + (source true).cols.card =
      (cellProfile χ.ω.W).1 + ((cellProfile χ.ω.W).1 + 1) := by
    have e1 : A.cols.card = (cellProfile χ.ω.W).1 := hcA
    have e2 : B.cols.card = (cellProfile χ.ω.W).1 + 1 := hcB
    change A.cols.card + B.cols.card = _
    omega
  rw [← hm, hRank] at hTrace
  exact mixed_live_cap_assembly hw E hE hEw α (fun τ => (mate τ).rows) (fun τ => (mate τ).cols)
    (fun τ => (mate τ).lowerInverse) (fun τ => (mate τ).no_zero)
    (fun τ => (mate τ).lower_inverse_laws.1) (fun τ => (mate τ).lower_inverse_laws.2)
    R S hS hCoe (hpole.symm.trans hRef) Fpair Hhead hPair hres hTrace


/-- **The caps of the mate of a mixed (c) source from the live pole of its mark.**  `U` is a connected
diagram coequal with the mark (for an all-live source, the mark itself or a coequal head), `E false`
and `E true` the beta diagrams of the heads, `R σ` their coframes at the pole, and
`hres` the residue branch of the two heads of the mate. -/
theorem mixed_live_caps_of_two {F H : Diagram} {χ : Chart} {N : ℕ}
    (hF₀ : F = χ.ω.compose χ.D) (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty)
    (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hNF : span F = N + 1) (hNH : span H = N + 1)
    (hFTop : (cellProfile F).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hcut : HasPhysicalSquareCutBefore F (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate F) (χ.ω.width + 1))
    (α : markedCapLowerField χ.ω.width)
    (mate : ∀ σ : Bool, OneTailActualCap (if σ then rotate H else H) χ.ω.width)
    (E : Bool → BetaDiagram ((cellProfile χ.ω.W).1 + 1)) (hE : ∀ σ, (E σ).Connected)
    (hEw : ∀ σ, span (E σ) = χ.ω.width)
    (R : Bool → PowerSeries (markedCapLowerField χ.ω.width))
    (S : PowerSeries (markedCapLowerField χ.ω.width)) (hS : PowerSeries.constantCoeff S = 1)
    (hCoe : ∀ σ (i : Fin (χ.ω.width + 1)), algebraMap (markedCapLowerField χ.ω.width)
      PhysicalCoframeField (PowerSeries.coeff i.val (R σ)) = (physicalCoframe (E σ)).coeff i.val)
    (Fpair : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) PhysicalCoframeField)
    (Hhead : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) PhysicalCoframeField)
    (hPair : Fpair = Hhead false + Hhead true)
    (v₀ v₁ : PowerSeries (markedCapLowerField χ.ω.width))
    (hF2 : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α Fpair
      (-(coframeTensor χ.ω.width 1 S + coframeTensor χ.ω.width 1 S)))
    (h₀ : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α (Hhead false)
      (-coframeTensor χ.ω.width
        ((↑(liveCapGaugeResidue α (mate false).lowerInverse (mate false).no_zero)⁻¹ :
          PowerSeries (markedCapLowerField χ.ω.width)) * R false) v₀))
    (h₁ : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α (Hhead true)
      (-coframeTensor χ.ω.width
        ((↑(liveCapGaugeResidue α (mate true).lowerInverse (mate true).no_zero)⁻¹ :
          PowerSeries (markedCapLowerField χ.ω.width)) * R true) v₁))
    (hv₀ : PowerSeries.constantCoeff v₀ = 1) (hv₁ : PowerSeries.constantCoeff v₁ = 1)
    (hprod₀ : PowerSeries.trunc (χ.ω.width + 1)
      (((↑(liveCapGaugeResidue α (mate false).lowerInverse (mate false).no_zero)⁻¹ :
        PowerSeries (markedCapLowerField χ.ω.width)) * R false) * v₀) =
        PowerSeries.trunc (χ.ω.width + 1) S)
    (hprod₁ : PowerSeries.trunc (χ.ω.width + 1)
      (((↑(liveCapGaugeResidue α (mate true).lowerInverse (mate true).no_zero)⁻¹ :
        PowerSeries (markedCapLowerField χ.ω.width)) * R true) * v₁) =
        PowerSeries.trunc (χ.ω.width + 1) S) :
    ∃ τ : Bool,
      (((mate τ).cols.map Fin.valEmbedding = colSet (E τ) ∧
        ∃ a ∈ insert χ.ω.width (rowSet (E τ)), a ∉ (mate τ).rows.map Fin.valEmbedding ∧
          (mate τ).rows.map Fin.valEmbedding = (insert χ.ω.width (rowSet (E τ))).erase a)) ∧
      (∃ u, u ∉ colSet (E (!τ)) ∧
        (mate (!τ)).cols.map Fin.valEmbedding = insert u (colSet (E (!τ))) ∧
        (mate (!τ)).rows.map Fin.valEmbedding = insert χ.ω.width (rowSet (E (!τ)))) := by
  subst hF₀
  classical
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hw : 0 < χ.ω.width := hχ.1.2.2.2.width_pos_of_nonempty hW
  obtain ⟨hM, hw0, hp, hFspan, hHspan, sf, sfr, sh, shr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hF := isConnectedSkew_of_isSourceMinimal hχ
  have hwN : χ.ω.width < N + 1 := by
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show 1 ≤ span χ.D by omega)
    omega
  let w := χ.ω.width
  let A : OneTailActualCap (χ.ω.compose χ.D) w := OneTailActualCap.ofCut _ w hcut
  let B : OneTailActualCap (rotate (χ.ω.compose χ.D)) w := OneTailActualCap.ofCut _ w hcutr
  have hm := ordinary_one_tail_original_true_cap_pair hF hH hs hNF hNH hN hp hM
    sf sfr sh shr A B (mate false) (mate true)
  obtain ⟨hr₀, hc₀, hr₁, hc₁⟩ := mixed_c_source_cap_inclusions hχ hW hc hph hF hNF hFTop hwN hcut
    hcutr
  obtain ⟨hcA, hcB⟩ := mixed_c_source_cap_cols_card hχ hW hc hph hF hNF hFTop hwN hcut hcutr
  let source : ∀ σ : Bool, OneTailActualCap (if σ then rotate (χ.ω.compose χ.D)
      else χ.ω.compose χ.D) w :=
    fun σ => Bool.rec (motive := fun σ => OneTailActualCap (if σ then rotate (χ.ω.compose χ.D)
      else χ.ω.compose χ.D) w) A B σ
  have hTrace := trace_paired_live_caps (fun τ => (source τ).physicalBoard.inverse)
    (fun τ => (source τ).no_zero) (fun τ => (source τ).physicalBoard.inverse_mul_raw)
  change -Matrix.trace ((liveCapNormalized (source false).physicalBoard.inverse
      (source false).no_zero + liveCapNormalized (source true).physicalBoard.inverse
      (source true).no_zero) * rawBeforePole w) =
    (((source false).cols.card + (source true).cols.card : ℕ) : PhysicalCoframeField) at hTrace
  have hRank : (source false).cols.card + (source true).cols.card =
      (cellProfile χ.ω.W).1 + ((cellProfile χ.ω.W).1 + 1) := by
    have e1 : A.cols.card = (cellProfile χ.ω.W).1 := hcA
    have e2 : B.cols.card = (cellProfile χ.ω.W).1 + 1 := hcB
    change A.cols.card + B.cols.card = _
    omega
  rw [← hm, hRank] at hTrace
  exact mixed_live_cap_assembly_two hw E hE hEw α (fun τ => (mate τ).rows) (fun τ => (mate τ).cols)
    (fun τ => (mate τ).lowerInverse) (fun τ => (mate τ).no_zero)
    (fun τ => (mate τ).lower_inverse_laws.1) (fun τ => (mate τ).lower_inverse_laws.2)
    R S hS hCoe Fpair Hhead hPair v₀ v₁ hF2 h₀ h₁ hv₀ hv₁ hprod₀ hprod₁ hTrace

end SkewRestorationBash
