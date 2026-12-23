/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewGluing.MinimalFibers.LeastPeriod
import SkewAreaInduction.SingleAnchorRestoration

/-!
# Restoration with one noncell anchor

For `rs:single-result` in `shields-2026-skew-restoration-bash.tex`, a one-period
exterior at each end gives the whole chart of the specified mate, with both strict
occupied areas. At arbitrary margins the actual lower anchor chart and its physical
placement give the two exterior coframes in the selected local ring. The latter
statement does not assert that the exterior words have already returned.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

private theorem two_le_mark_period {χ : Chart} (hχ : χ.IsProperLegal) : 2 ≤ χ.ω.period := by
  have hnat : (2 : ℤ) ≤ (χ.period.toNat : ℤ) := by exact_mod_cast hχ.two_le_period
  rw [hχ.period_toNat] at hnat
  exact hnat

/-- The single-anchor consumer when both true exteriors are one period, at every legal mark.
The span condition leaves exactly one coarse diagonal at either end of the connected
proper coarse interior. The returned witness charts `H` itself. -/
theorem exists_strict_single_anchor_chart_two_periods {n : ℕ} (hJ : JointPackage n)
    {F H : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F) (hnl : ¬ LineInner χ.ω)
    (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H) (hn : F.card = n + 1)
    (hT : IsConnectedSkew (SkewRibbonPeriod.interior χ.D))
    (hT₂ : 2 ≤ (SkewRibbonPeriod.interior χ.D).card)
    (hM : span χ.D = span (SkewRibbonPeriod.interior χ.D) + 2) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧
      ψ.D.card < H.card ∧ ψ.ω.E.card < H.card ∧
      H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  obtain ⟨⟨ψ, hproper, hchart⟩, hfiber⟩ :=
    restore_single_anchor_two_periods hJ hχ hnl (two_le_mark_period hχ.1) hH hs hn hT hT₂ hM
  exact ⟨ψ, hproper, hchart, hproper.outer_card_lt_of_chartOf hchart,
    hproper.inner_card_lt_of_chartOf hchart, hfiber⟩

/-- The exterior solves of an actual selected anchor. The two residue equalities refer to
its actual cap responses; the two embeddings identify coefficients with the unchanged
parent and its whole rotation. A lower-field assertion is made only for a short exterior. -/
structure SingleAnchorExteriors (H Y : Diagram) (hY : IsConnectedSkew Y)
    (c : SelectedCoordinate Y hY) where
  /-- Size of the parent proper matrix. -/
  rank : ℕ
  /-- The normalized profile of the actual parent. -/
  profile : CornerGluing.Profile rank
  /-- The unique selected block in the proper matrix. -/
  block : OriginalSelectedBlocks (hD := hY) profile
  /-- The true parent is the profile's diagram up to translation. -/
  parent_chart : ∃ v, H = CornerGluing.translate v profile.cells
  /-- The selected block has the actual anchor as its diagram, up to translation. -/
  anchor_eq : ∃ v, Y = CornerGluing.translate v
    (interiorBlockProfile profile block.val.val
      (originalBlockSelected_nonempty profile block.val block.property)).cells
  /-- Only the actual anchor has the selected whole. -/
  selected_count : originalSelectedCount (hD := hY) profile = 1
  /-- The lower physical cut. -/
  lower_cut : profile.zeta (interiorBlockLast profile block.val.val).castSucc =
    minContent Y - minContent H
  /-- The upper physical cut, read from the reflected end. -/
  upper_cut : profile.xi 0 - profile.xi block.val.val.succ =
    (span H : ℤ) - (minContent Y - minContent H) - (c.top : ℤ)
  /-- The localized lower exterior coframe. -/
  outgoing : Polynomial c.RegularRing
  /-- The localized upper exterior coframe. -/
  incoming : Polynomial c.RegularRing
  /-- The complete lower-cap coefficient before its actual cut. -/
  outgoing_residue : ∀ k : ℕ, (k : ℤ) < minContent Y - minContent H →
    (outgoing.map c.regularResidue).coeff k =
      (c.originalResidueRightEndpointPolynomial profile (some block) none).coeff k
  /-- The complete upper-cap coefficient before its actual cut. -/
  incoming_residue : ∀ k : ℕ,
    (k : ℤ) < (span H : ℤ) - (minContent Y - minContent H) - (c.top : ℤ) →
    (incoming.map c.regularResidue).coeff k =
      (c.originalResidueLeftEndpointPolynomial profile none (some block)).coeff k
  /-- Embedding gives the coframe of the unchanged original at its lower end. -/
  outgoing_original : ∀ k : ℕ, (k : ℤ) < minContent Y - minContent H →
    (outgoing.map c.regularEmbedding).coeff k = (cellPhysicalCoframe H).coeff k
  /-- Embedding gives the coframe of the whole rotation at its lower end. -/
  incoming_original : ∀ k : ℕ,
    (k : ℤ) < (span H : ℤ) - (minContent Y - minContent H) - (c.top : ℤ) →
    (incoming.map c.regularEmbedding).coeff k = (cellPhysicalCoframe (rotate H)).coeff k
  /-- Only a lower exterior no longer than the anchor is shown to be in the lower field. -/
  outgoing_lower_field : minContent Y - minContent H ≤ (c.top : ℤ) →
    ∀ k, c.regularEmbedding (outgoing.coeff k) ∈ lowerGeneratorField c.top
  /-- The same lower-field bound in the reflected reading. -/
  incoming_lower_field : (span H : ℤ) - (minContent Y - minContent H) - (c.top : ℤ) ≤
    (c.top : ℤ) → ∀ k, c.regularEmbedding (incoming.coeff k) ∈ lowerGeneratorField c.top

/-- At arbitrary margins, a genuine one-noncell source provides a positioned anchor of the
specified mate, its actual lower chart in a carried mark, and both complete regular exterior
solves at their true physical cuts. No chart on the full mate is an input or a conclusion. -/
theorem exists_single_anchor_exteriors {n : ℕ} (hJ : JointPackage n)
    {F H : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F) (hnl : ¬ LineInner χ.ω)
    (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H) (hn : F.card = n + 1)
    (hT : IsConnectedSkew (SkewRibbonPeriod.interior χ.D))
    (hT₂ : 2 ≤ (SkewRibbonPeriod.interior χ.D).card) :
    let T := SkewRibbonPeriod.interior χ.D
    let p := χ.ω.period
    let a := (minContent T - minContent χ.D) * p
    let b := ((span χ.D : ℤ) - (minContent T - minContent χ.D) - span T) * p
    ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H),
      cellSchur Y = cellSchur (χ.ω.compose T) ∧
      (span Y : ℤ) = (span T : ℤ) * p + χ.ω.widthZ ∧
      (let a' := minContent Y - minContent H
       let b' := (span H : ℤ) - a' - span Y
       ((a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a)) ∧ p ≤ a' ∧ p ≤ b') ∧
      ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf Y ∧
        (ψ.ω = χ.ω ∨ ψ.ω = χ.ω.rotate) ∧ span ψ.D = span T ∧
        (∀ k < p.toNat,
          (cellPhysicalCoframe Y).coeff k = (cellPhysicalCoframe (ψ.ω.compose χ.D)).coeff k ∧
          (cellPhysicalCoframe (rotate Y)).coeff k =
            (cellPhysicalCoframe (rotate (ψ.ω.compose χ.D))).coeff k) ∧
        ∃ hY : IsConnectedSkew Y, ∃ c : SelectedCoordinate Y hY,
          Nonempty (SingleAnchorExteriors H Y hY c) := by
  dsimp only
  have hp := two_le_mark_period hχ.1
  obtain ⟨Y, hY, hwhole, hspan, hpos⟩ := single_anchor_placement hχ.1 hχ.2.1 hp hT hT₂ hH hs
  obtain ⟨ψ, hproper, hψ, hmark, houter⟩ :=
    single_anchor_lower_chart hJ hχ hnl hn hT hT₂ hH hY hwhole
  let T := SkewRibbonPeriod.interior χ.D
  let p := χ.ω.period
  let j := minContent T - minContent χ.D
  let k := (span χ.D : ℤ) - j - span T
  let a := j * p
  let b := k * p
  let a' := minContent Y - minContent H
  let b' := (span H : ℤ) - a' - span Y
  have hω := hχ.1.2.2.2
  have hD := hχ.1.1
  have hj : 1 ≤ j := by
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (minContent_mem hT.2.1)
    have hmin := (CornerGluing.interior_content_strict hD hx).1
    change minContent χ.D < content x at hmin
    change content x = minContent T at he
    dsimp only [j]
    omega
  have hk : 1 ≤ k := by
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp (maxContent_mem hT.2.1)
    have hmax := (CornerGluing.interior_content_strict hD hy).2
    change content y < maxContent χ.D at hmax
    change content y = maxContent T at he
    have hDspan := span_eq_of_isConnectedSkew hD
    have hTspan := span_eq_of_isConnectedSkew hT
    change (span T : ℤ) = maxContent T - minContent T + 1 at hTspan
    dsimp only [k, j]
    rw [hDspan, hTspan]
    omega
  have ha : p ≤ a := by
    simpa only [a, one_mul] using mul_le_mul_of_nonneg_right hj hω.period_pos.le
  have hb : p ≤ b := by
    simpa only [b, one_mul] using mul_le_mul_of_nonneg_right hk hω.period_pos.le
  have hFspan : span F = span χ.parent := by
    obtain ⟨u, rfl⟩ := hχ.2.1
    exact span_translate u
  have hHspan : (span H : ℤ) = (span χ.D : ℤ) * p + χ.ω.widthZ := by
    rw [← span_eq_of_cellSchur_eq (isConnectedSkew_of_isSourceMinimal hχ) hH hs, hFspan]
    exact MarkedInner.span_compose_Z hω hD
  have hsum : a' + b' = a + b := by
    dsimp only [a', b', a, b, k]
    rw [hHspan, hspan]
    ring
  have hmargins : ((a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a)) ∧ p ≤ a' ∧ p ≤ b' := by
    change a' = a ∨ a' = b at hpos
    rcases hpos with h | h
    · exact ⟨Or.inl ⟨h, by omega⟩, by omega, by omega⟩
    · exact ⟨Or.inr ⟨h, by omega⟩, by omega, by omega⟩
  have hmarkPeriod : ψ.ω.period = p := by
    rcases hmark with h | h
    · rw [h]
    · rw [h, MarkedInner.period_rotate]
  have hnative (i : ℕ) (hi : i < p.toNat) :
      (cellPhysicalCoframe Y).coeff i = (cellPhysicalCoframe (ψ.ω.compose χ.D)).coeff i ∧
        (cellPhysicalCoframe (rotate Y)).coeff i =
          (cellPhysicalCoframe (rotate (ψ.ω.compose χ.D))).coeff i :=
    chart_end_coframes_eq hproper.2.2.2 (by rwa [hmarkPeriod]) hproper.1 hD
      (show (⟨ψ.D, ψ.ω⟩ : Chart).IsChartOf Y from hψ)
      (show (⟨χ.D, ψ.ω⟩ : Chart).IsChartOf (ψ.ω.compose χ.D) from
        ⟨0, SkewGluing.translate_zero.symm⟩)
      (show i < ψ.ω.period.toNat by rwa [hmarkPeriod])
  have hYc := isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hY
  obtain ⟨c⟩ := exists_selectedCoordinate hYc
  have htop : (c.top : ℤ) = (span Y : ℤ) := by exact_mod_cast c.span_eq
  have hperiod : χ.ω.period ≤ (c.top : ℤ) := by
    have ht := mul_le_mul_of_nonneg_right (span_pos hT) hχ.1.2.2.2.period_pos.le
    rw [one_mul] at ht
    have hw : 0 ≤ χ.ω.widthZ := hχ.1.2.2.2.2.2.1.1
    rw [htop, hspan]
    omega
  have hlow (C : Diagram) (hC : C ∈ edgeComponents (CornerGluing.diagramInterior H))
      (hne : C ≠ Y) : CornerGluing.span C < (c.top : ℕ) := by
    have h := other_anchor_components_span_lt_period hχ.1 hχ.2.1 hT hT₂ hH hs hY hwhole hC hne
    change (CornerGluing.span C : ℤ) < χ.ω.period at h
    omega
  obtain ⟨r, P, β, u, v, hP, hβ, hcount, _, hleft, hright⟩ :=
    normalized_single_anchor_frame hH c hY rfl hlow
  obtain ⟨R, hRr, hRp, hRlo⟩ := lower_cap_exterior_regular_lift c P β hcount
  obtain ⟨L, hLr, hLp, hLlo⟩ := upper_cap_exterior_regular_lift c P β hcount
  have hforward : cellPhysicalCoframe H = cellPhysicalCoframe P.cells := by
    rw [hP]
    exact cellPhysicalCoframe_translate P.isConnectedSkew_cells u
  have hreverse : cellPhysicalCoframe (rotate H) = cellPhysicalCoframe (rotate P.cells) := by
    rw [hP]
    change cellPhysicalCoframe (rotate (SkewGluing.translate u P.cells)) = _
    rw [rotate_translate_eq]
    exact cellPhysicalCoframe_translate (isConnectedSkew_rotate P.isConnectedSkew_cells) (-u)
  refine ⟨Y, hY, hwhole, hspan, hmargins, ψ, hproper, hψ, hmark, houter, hnative, hYc, c, ⟨?_⟩⟩
  refine ⟨r, P, β, ⟨u, hP⟩, ⟨v, hβ⟩, hcount, hleft, hright, R, L,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact hRr k (by rwa [hleft])
  · intro k hk
    exact hLr k (by rwa [hright])
  · intro k hk
    rw [hforward, cellPhysicalCoframe_profile]
    exact hRp k (by rwa [hleft])
  · intro k hk
    rw [hreverse, cellPhysicalCoframe_profile_rotate]
    exact hLp k (by rwa [hright])
  · intro ha k
    exact hRlo (by rwa [hleft]) k
  · intro hb k
    exact hLlo (by rwa [hright]) k

end SkewRestorationBash
