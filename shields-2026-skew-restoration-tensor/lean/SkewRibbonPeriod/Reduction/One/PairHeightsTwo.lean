-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/One/PairHeightsTwo.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/One/PairHeightsTwo.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/One/PairHeightsTwo.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.One.PairHeights
import SkewRibbonPeriod.Reduction.One.BandTwo

/-!
# Height at least two on the internal bands of both parents of a descent chain

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:one-coincident-entry`): "On the wide side strengthen the zero-offset height
induction in `lem:coincident-width` by requiring height at least two on internal marked bands.  It
holds at the terminal width-zero base vacuously ... Rotation, grouping and unit restoration
preserve the assertion."

`descentChain_heights_pair_two` is `descentChain_heights_pair` with `BandTwo` carried on both
parents; `heights_of_frame_two` is `heights_of_frame` with `BandTwo` on the second parent, and
`bandSingleOne_of` reads one span-`u` component per internal band off it.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner SkewMarkedFactor

/-- `BandTwo` reads only the heights. -/
theorem BandTwo.of_heights {S S' : Diagram} {D v : ℕ} (h : BandTwo S D v) (hvD : v ≤ D)
    (hsp : span S' = span S)
    (hH : ∀ n : ℕ, n < span S →
      SkewGluing.height S' (minContent S' + n) = SkewGluing.height S (minContent S + n)) :
    BandTwo S' D v := by
  intro i a hi1 hiL ha
  rw [hsp] at hiL
  have hlt : i * D + a < span S := by
    have h1 : (i + 1) * D ≤ (span S / D) * D := Nat.mul_le_mul_right _ hiL
    have h2 : (span S / D) * D ≤ span S := Nat.div_mul_le_self _ _
    nlinarith
  have := hH (i * D + a) hlt
  rw [this]
  exact h i a hi1 (by rw [hsp] at *; exact hiL) ha

theorem BandTwo.translate_of {S : Diagram} {D v : ℕ} (h : BandTwo S D v) (hS : IsConnectedSkew S)
    (hvD : v ≤ D) (t : ℤ × ℤ) : BandTwo (SkewGluing.translate t S) D v :=
  h.of_heights hvD (span_translate t) (fun _ hn => height_translate_at hS t hn)

theorem BandTwo.antitranspose_of {S : Diagram} {D v : ℕ} (h : BandTwo S D v)
    (hS : IsConnectedSkew S) (hvD : v ≤ D) : BandTwo (antitranspose S) D v :=
  h.of_heights hvD span_antitranspose (fun _ hn => height_antitranspose_at hS hn)

theorem BandTwo.of_transport {T Q : Diagram} {D v : ℕ} (h : BandTwo Q D v)
    (hQ : IsConnectedSkew Q) (hvD : v ≤ D) (hT : IsTransportOf T Q) : BandTwo T D v := by
  obtain ⟨t, rfl | rfl⟩ := hT
  · exact h.translate_of hQ hvD t
  · exact (h.antitranspose_of hQ hvD).translate_of (isConnectedSkew_antitranspose hQ) hvD t

/-- **Grouping preserves `BandTwo`.** -/
theorem BandTwo.group {S : Diagram} {D v h : ℕ} (hP : HasPHeights S D v) (hB : BandTwo S D v)
    (hh : 0 < h) (hspan : span S % (h * D) = v) : BandTwo S (h * D) v := by
  have hvD := hP.2.1
  have hD : 0 < D := by omega
  have hhD : 0 < h * D := Nat.mul_pos hh hD
  obtain ⟨L', hL'⟩ : ∃ L', L' = span S / (h * D) := ⟨_, rfl⟩
  have hN : span S = L' * (h * D) + v := by
    have := Nat.div_add_mod (span S) (h * D); rw [hspan, ← hL'] at this; linarith
  have hLL : span S / D = L' * h := by
    have e : span S = (L' * h) * D + v := by rw [hN]; ring
    rw [e, Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hvD, zero_add]
  intro i a hi1 hiL ha
  have hih : i * h < span S / D := by
    rw [hLL]; rw [← hL'] at hiL; exact Nat.mul_lt_mul_of_pos_right hiL hh
  have := hB (i * h) a (Nat.mul_pos hi1 hh) hih ha
  rwa [show i * h * D = i * (h * D) by ring] at this

/-- **A line transport of the second chart carries `BandTwo`**, given `LinePrimeHeights`. -/
theorem LinePrimeHeights.bandTwo (hL : LinePrimeHeights) {F H : Diagram} {χ' χ₂ : Chart}
    {D v : ℕ} (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (h1 : χ'.IsProperLegal) (h2 : χ'.IsChartOf H) (h3 : χ₂.IsProperLegal) (h4 : χ₂.IsChartOf F)
    (h5 : IsLine χ'.ω.E) (h6 : χ₂.ω = χ'.ω) (h7 : cellSchur χ₂.D = cellSchur χ'.D)
    (h8 : interior χ'.D = ∅) (hd : (D : ℤ) ∣ χ'.ω.period) (hP : HasPHeights F D v)
    (hB : BandTwo F D v) : BandTwo H D v := by
  have hsp : span H = span F := (span_eq_of_cellSchur_eq hF hH hs).symm
  have hvD := hP.2.1.le
  rcases hL hF hH hs h1 h2 h3 h4 h5 h6 h7 h8 hd hP with hI | hl
  · have hIH : interior H = ∅ := interior_eq_empty_of_cellSchur hF hH hs.symm hI
    refine hB.of_heights hvD hsp (fun n hn => ?_)
    have e1 : ∀ {X : Diagram}, IsConnectedSkew X → interior X = ∅ → n < span X →
        SkewGluing.height X (minContent X + (n : ℤ)) = 1 := by
      intro X hX hXI hnX
      have hspX := span_eq_of_isConnectedSkew hX
      have := diag_singleton_of_ribbon' hX hXI (k := minContent X + n) (by omega) (by omega)
      unfold SkewGluing.height; omega
    rw [e1 hH hIH (by omega), e1 hF hI hn]
  · obtain ⟨t, ht⟩ := h4
    obtain ⟨t', ht'⟩ := h2
    obtain ⟨w, hw⟩ := eq_translate_of_cellSchur_eq_of_isLine h3.1 hl h1.1.1 h7.symm
    have e : χ'.ω.compose χ'.D = translate (χ'.ω.outerShift w) (χ'.ω.compose χ₂.D) := by
      rw [hw, ← h6]
      exact MarkedInner.compose_translate_outer w h3.1.2.1 χ₂.ω
    have hHF : H = translate (t' + χ'.ω.outerShift w - t) F := by
      rw [ht', ht]
      change translate t' (χ'.ω.compose χ'.D) = _
      change _ = translate _ (translate t (χ₂.ω.compose χ₂.D))
      rw [e, ← h6, SkewGluing.translate_translate, SkewGluing.translate_translate]
      exact congrArg (fun z => translate z (χ₂.ω.compose χ₂.D)) (by abel)
    rw [hHF]
    exact hB.translate_of hF hvD _

/-- **`𝒫` on both parents of a descent chain** with a zero-offset first chart over a ribbon outer:
the chain's index `D₀` divides both periods and both parents have `𝒫(D₀, u)`, `u` the width of the
first native. -/
theorem descentChain_heights_pair_two (hL : LinePrimeHeights) {F H : Diagram} {χ χ' : Chart} {g : ℕ}
    (h : DescentChain F H χ χ' g) (hs : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hF : χ.IsChartOf F) (hχ' : χ'.IsProperLegal) (hH : χ'.IsChartOf H)
    (ho : χ.ω.IsOrdinary) (h0 : readoutOffset χ.ω = 0) (hD : interior χ.D = ∅)
    (hD' : interior χ'.D = ∅) :
    ∃ D₀ : ℕ, (D₀ : ℤ) ∣ χ.period ∧ (D₀ : ℤ) ∣ χ'.period ∧
      HasPHeights F D₀ χ.ω.width ∧ HasPHeights H D₀ χ.ω.width ∧
        BandTwo F D₀ χ.ω.width ∧ BandTwo H D₀ χ.ω.width := by
  have hHc : IsConnectedSkew H := connected_of_isChartOf hχ' hH
  revert hs hχ hF hχ' hH ho h0 hD hD' hHc
  induction h with
  | @terminal F H χ χ' _ _ _ _ _ hax =>
    intro hs hχ hF hχ' hH ho h0 hD hD' hHc
    have hl : IsLine χ.ω.E := by
      rcases hax with ⟨a, -⟩ | ⟨a, -⟩
      · exact Or.inl a
      · exact Or.inr a
    have hw := width_eq_zero_of_line hχ.2.2.2 ho hl h0
    obtain ⟨p1, p2⟩ := pair_base hs hχ hF hHc hl hw hD
    exact ⟨1, by simp, by simp, by rw [hw]; exact p1, by rw [hw]; exact p2,
      fun i a _ _ ha => by rw [hw] at ha; omega, fun i a _ _ ha => by rw [hw] at ha; omega⟩
  | @step F H χ χ' χ₁ χ₁' κ κ' d g hst _ ih =>
    intro hs hχ hF hχ' hH ho h0 hD hD' hHc
    obtain ⟨t, hpar⟩ := hst.parent
    obtain ⟨t', hpar'⟩ := hst.parent'
    obtain ⟨tn, hnat⟩ := hst.native
    have hp : χ.ω.period = χ₁.ω.period * κ.period := hst.per.symm
    obtain ⟨hκo, h1o, hκ0, h10⟩ := composite_offset_zero hst.legal hst.proper.2.2.2 hχ.2.2.2 ho
      hp hnat h0
    have hD1 : interior χ₁.D = ∅ := interior_empty_of_sameUpToAT hχ.1 hst.outer hD
    have hD1' : interior χ₁'.D = ∅ := interior_empty_of_sameUpToAT hχ'.1 hst.outer' hD'
    obtain ⟨D₁, d1, d1', pF, pH, bF, bH⟩ := ih hst.schur hst.proper ⟨0, SkewGluing.translate_zero.symm⟩
      hst.proper' ⟨0, SkewGluing.translate_zero.symm⟩ h1o h10 hD1 hD1'
      (connected_of_chart_parent hst.proper')
    have hκp : 0 < κ.period := hst.legal.period_pos
    have hκ2 : 2 ≤ κ.period := by rw [hst.period_eq]; exact_mod_cast hst.two_le
    have hz := zeroOffsetOrd_of_readoutOffset hst.legal hκo hκ0
    have hcast : ((κ.period.toNat : ℕ) : ℤ) = κ.period := Int.toNat_of_nonneg hκp.le
    have hwd : κ.period.toNat * χ₁.ω.width + κ.width = χ.ω.width := by
      have e := hst.width
      have e2 : ((κ.period.toNat * χ₁.ω.width + κ.width : ℕ) : ℤ) = χ.ω.width := by
        push_cast; rw [hcast, e]; ring
      exact_mod_cast e2
    have hF1 := (hasP_propagation hst.legal hκ2 hz pF).translate_of t
    rw [← hpar, hwd] at hF1
    have pFs := hasP_propagation hst.legal hκ2 hz pF
    have bF1 := (bandTwo_compose hst.legal hκ2 hz pF bF).translate_of pFs.1 pFs.2.1.le t
    rw [← hpar, hwd] at bF1
    have hκ'z : ZeroOffsetOrd κ' ∧ κ'.period = κ.period ∧ κ'.width = κ.width := by
      rcases hst.rot with e | e
      · rw [e]; exact ⟨hz, rfl, rfl⟩
      · rw [e]
        have hr0 : SkewMarkedFactor.readoutOffset κ.rotate = 0 := by
          rw [readoutOffset_rotate hst.legal hκo]; exact hκ0
        exact ⟨zeroOffsetOrd_of_readoutOffset (e ▸ hst.legal') (isOrdinary_rotate hκo) hr0, rfl,
          width_rotate κ⟩
    obtain ⟨hz', hper', hwid'⟩ := hκ'z
    have hκ2' : 2 ≤ κ'.period := by rw [hper']; exact hκ2
    have hH1 := (hasP_propagation hst.legal' hκ2' hz' pH).translate_of t'
    rw [← hpar', hper', hwid', hwd] at hH1
    have pHs := hasP_propagation hst.legal' hκ2' hz' pH
    have bH1 := (bandTwo_compose hst.legal' hκ2' hz' pH bH).translate_of pHs.1 pHs.2.1.le t'
    rw [← hpar', hper', hwid', hwd] at bH1
    refine ⟨κ.period.toNat * D₁, ?_, ?_, hF1, hH1, bF1, bH1⟩
    · rw [← hst.per]; push_cast
      rw [hcast, mul_comm]
      exact mul_dvd_mul_right d1 _
    · rw [← hst.per']; push_cast
      rw [hcast, mul_comm]
      exact mul_dvd_mul_right d1' _
  | @transport F H χ χ' χ₂ g ht _ _ =>
    intro hs hχ hF hχ' hH ho h0 hD hD' hHc
    have hw := width_eq_zero_of_line hχ.2.2.2 ho ht.1 h0
    obtain ⟨p1, -⟩ := pair_base hs hχ hF hHc ht.1 hw hD
    have hχ₂ := ht.2.1
    have hω : χ₂.ω = χ.ω := ht.2.2.1
    have hI2 : interior χ₂.D = ∅ :=
      interior_eq_empty_of_cellSchur hχ.1 hχ₂.1 ht.2.2.2.1 hD
    obtain ⟨-, p2⟩ := pair_base (F := H) (H := H) rfl hχ₂ ht.2.2.2.2 hHc (by rw [hω]; exact ht.1)
      (by rw [hω]; exact hw) hI2
    exact ⟨1, by simp, by simp, by rw [hw]; exact p1, by rw [hw]; exact p2,
      fun i a _ _ ha => by rw [hw] at ha; omega, fun i a _ _ ha => by rw [hw] at ha; omega⟩
  | @transport' F H χ χ' χ₂ g ht _ ih =>
    intro hs hχ hF hχ' hH ho h0 hD hD' hHc
    have hχ₂ := ht.2.1
    have hω : χ₂.ω = χ'.ω := ht.2.2.1
    have hFc : IsConnectedSkew F := connected_of_isChartOf hχ hF
    have hI2 : interior χ₂.D = ∅ :=
      interior_eq_empty_of_cellSchur hχ'.1 hχ₂.1 ht.2.2.2.1 hD'
    obtain ⟨D₀, d1, d2, pF, -, bF, -⟩ := ih rfl hχ hF hχ₂ ht.2.2.2.2 ho h0 hD hI2 hFc
    have hper : χ₂.period = χ'.period := by change χ₂.ω.period = χ'.ω.period; rw [hω]
    have d2' : (D₀ : ℤ) ∣ χ'.ω.period := by
      have := d2; rwa [hper] at this
    exact ⟨D₀, d1, d2', pF,
      hL.hasP hFc hHc hs hχ' hH hχ₂ ht.2.2.2.2 ht.1 hω ht.2.2.2.1 hD' d2' pF, bF,
      hL.bandTwo hFc hHc hs hχ' hH hχ₂ ht.2.2.2.2 ht.1 hω ht.2.2.2.1 hD' d2' pF bF⟩


/-- **`𝒫(g, u)` on the second parent of the frame of the coincident source**, from the pair
induction.  `S` is a transport of `P`, Schur-equal to `Q`, and `Q` carries a proper legal chart `ρ`
of period `B g` with a ribbon outer. -/
theorem heights_of_frame_two (hL : LinePrimeHeights) {n : ℕ} (hJ : JointBelow n) {S P Q : Diagram}
    {χS ρ : Chart} {A B g u m j k L r : ℕ} (hfr : ReaderFrame S χS A B g u m j k L r)
    (hSP : IsTransportOf S P) (hPc : IsConnectedSkew P) (hPn : P.card = n) (hρ : ρ.IsProperLegal)
    (hρQ : ρ.IsChartOf Q) (hs : cellSchur P = cellSchur Q) (hper : ρ.period = ((B * g : ℕ) : ℤ))
    (hρI : interior ρ.D = ∅) : HasPHeights Q g u ∧ BandTwo Q g u := by
  obtain ⟨hχS, ⟨t, hSt⟩, -⟩ := hfr.minimal
  have hg : 0 < g := by have := hfr.width_two; have := hfr.width_lt; omega
  have hwpos : 0 < χS.ω.width := by rw [hfr.width]; have := hfr.width_two; omega
  have hW : χS.ω.W.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have : χS.ω.width = 0 := by simp [width, span, contents, h]
    omega
  have hl : χS.ω.IsLegalNonempty := ⟨hχS.2.2.2, hW⟩
  obtain ⟨s, t', hph⟩ := hl.exists_phases
  have hst : s = t' := by
    obtain ⟨e1, e2⟩ := phase_eq hl hph
    rw [← e1, ← e2]
    exact hfr.coincident.1
  have hD2 : 2 ≤ span χS.D := by rw [hfr.outer_span]; exact hfr.outer_two
  obtain ⟨ψ, hψ, hψF, hψper, hψa, hψW, hψw, -, ⟨v, hψD⟩, hψph⟩ :=
    core_chart_coin_phases hl hχS.1 hD2 hfr.case_a hph hst
  have hSc : IsConnectedSkew S := by
    rw [hSt]; exact isConnectedSkew_translate t (hχS.2.2.2.isConnectedSkew_compose hχS.1)
  have eS : coreDiagram S = coreDiagram (χS.ω.compose χS.D) := by
    rw [hSt]; exact coreDiagram_translate (hχS.2.2.2.isConnectedSkew_compose hχS.1) t
  have eP := coreDiagram_of_transport hPc hSP
  rw [← eS] at hψF
  have hψl : ψ.ω.IsLegalNonempty := ⟨hψ.2.2.2, hψW⟩
  have hψo : ψ.ω.IsOrdinary := by
    unfold MarkedInner.IsOrdinary AttachCase.IsMixed; simp [hψa]
  have hψ0 : readoutOffset ψ.ω = 0 := by
    unfold readoutOffset
    simp only [hψa, reduceCtorEq, ite_false]
    rw [ordTheta_eq_phases hψl hψph, hst, sub_self]
  have hψI : interior ψ.D = ∅ := by
    rw [hψD]
    refine (interior_translate_eq_empty v).2 (interior_coreDiagram_eq_empty hχS.1 ?_)
    exact (interior_eq_empty_iff_card_eq_span hχS.1.1).2
      (card_eq_span_of_line (Or.inl hfr.outer_row))
  have hQc : IsConnectedSkew Q := connected_of_isChartOf hρ hρQ
  obtain ⟨-, -, -, -, ψ', -, hψ', -, hψ'F, -, hψ'per, -, -, -, hRo, -, -⟩ :=
    coreChartPair_all mixedCoreChart hρ hρ hρQ hρQ rfl
  have hsc : cellSchur (coreDiagram S) = cellSchur (coreDiagram Q) := by
    rw [eP]; exact cellSchur_coreDiagram_eq hPc hQc hs
  have hcard : (coreDiagram S).card = n := by rw [eP, card_coreDiagram hPc]; exact hPn
  have hFF : FullFiberClass (coreDiagram S) := by
    have hz : ZeroFreeDiagram (coreDiagram S) := by
      rw [eP]; exact zeroFreeDiagram_coreDiagram hPc
    rcases core_full (by rw [hcard]; exact hJ) hz with ⟨hno, -⟩ | ⟨-, h⟩
    · exact absurd ⟨ψ, hψ, hψF⟩ hno
    · exact h
  have hpA : ψ.period = ((A * g : ℕ) : ℤ) := by change ψ.ω.period = _; rw [hψper]; exact hfr.period
  have hpB : ψ'.period = ((B * g : ℕ) : ℤ) := by rw [hψ'per]; exact hper
  have hnd1 : ¬ ψ.period ∣ ψ'.period := by
    rw [hpA, hpB]; exact not_dvd_of_coprime hfr.A_two hfr.coprime hg
  have hnd2 : ¬ ψ'.period ∣ ψ.period := by
    rw [hpA, hpB]; exact not_dvd_of_coprime hfr.B_two hfr.coprime.symm hg
  obtain ⟨g', hch, -⟩ := fresh_descent_chain n hJ _ _ ψ ψ' hψ hψF hψ' hψ'F hsc hcard hFF hnd1 hnd2
  have hψ'I : interior ψ'.D = ∅ := interior_eq_empty_of_coreOuter hρ.1 hψ'.1 hRo hρI
  obtain ⟨D₀, d1, d2, -, pQ, -, bQ⟩ := descentChain_heights_pair_two hL hch hsc hψ hψF hψ' hψ'F hψo hψ0 hψI hψ'I
  rw [hψw, hfr.width] at pQ bQ
  rw [hpA] at d1
  rw [hpB] at d2
  have e1 : D₀ ∣ A * g := Int.natCast_dvd_natCast.mp d1
  have e2 : D₀ ∣ B * g := Int.natCast_dvd_natCast.mp d2
  have e3 := Nat.dvd_gcd e1 e2
  rw [Nat.gcd_mul_right, hfr.coprime, one_mul] at e3
  have hspan : span Q = L * g + u := by
    rw [← span_eq_of_cellSchur_eq hPc hQc hs, ← span_of_transport hSP, hfr.span_eq]
  obtain ⟨e, he⟩ := e3
  have hcq := hasPHeights_of_core hQc pQ
  have hbq : BandTwo Q D₀ u := by
    refine bQ.of_heights pQ.2.1.le (span_coreDiagram hQc).symm (fun n hn => ?_)
    rw [span_coreDiagram hQc] at hn
    exact (height_coreDiagram hQc hn).symm
  have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at he; omega)
  rw [show D₀ * e = e * D₀ from Nat.mul_comm _ _] at he
  subst he
  have hmod : span Q % (e * D₀) = u := by
    rw [hspan, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hfr.width_lt]
  exact ⟨hcq.group he0 hmod, BandTwo.group hcq hbq he0 hmod⟩


/-- **One component of span `u` per internal band, on a transport `T` of the second parent.** -/
theorem bandSingle_of_frame (hL : LinePrimeHeights) {n : ℕ} (hJ : JointBelow n)
    {S P Q T : Diagram} {χS ρ : Chart} {A B g u m j k L r : ℕ}
    (hfr : ReaderFrame S χS A B g u m j k L r) (hSP : IsTransportOf S P)
    (hPc : IsConnectedSkew P) (hPn : P.card = n) (hρ : ρ.IsProperLegal) (hρQ : ρ.IsChartOf Q)
    (hs : cellSchur P = cellSchur Q) (hper : ρ.period = ((B * g : ℕ) : ℤ))
    (hρI : interior ρ.D = ∅) (hTQ : IsTransportOf T Q) :
    ∀ i, 0 < i → i < L → ∃ C, bandComponents T g u i = {C} ∧ span C = u := by
  obtain ⟨hP, hB⟩ := heights_of_frame_two hL hJ hfr hSP hPc hPn hρ hρQ hs hper hρI
  have hQc : IsConnectedSkew Q := connected_of_isChartOf hρ hρQ
  have hug := hfr.width_lt
  have hspQ : span Q = L * g + u := by
    rw [← span_eq_of_cellSchur_eq hPc hQc hs, ← span_of_transport hSP, hfr.span_eq]
  have hspT : span T = L * g + u := by rw [← hspQ]; exact span_of_transport hTQ
  have hTP := hP.of_transport hTQ
  have hTB := hB.of_transport hQc hug.le hTQ
  have hg : 0 < g := by have := hfr.width_two; omega
  have hdiv : span T / g = L := by rw [hspT, span_div hug]
  intro i hi0 hiL
  refine band_single_of_heights hTP hdiv hfr.width_two (fun i' a h1 h2 hau => ?_) hi0 hiL
  exact hTB i' a h1 (by rw [hdiv]; exact h2) hau

/-- **`CounterpartBandSingleOne`** from the line-transport input. -/
theorem counterpartBandSingleOne_of (hL : LinePrimeHeights) : CounterpartBandSingleOne := by
  intro n F H χ χ' c S χS A B g u m j k L r hnd hone hsrc T hT
  have hcase : CoincidentCase c := Or.inl hone
  have hfr := hsrc.frame
  have hFc : IsConnectedSkew F := connected_of_isChartOf c.minF.1 c.minF.2.1
  have hHc : IsConnectedSkew H := connected_of_isChartOf c.minH.1 c.minH.2.1
  have hHn : H.card = n := by
    rw [← c.area]; exact card_eq_of_cellSchur_eq hFc hHc.1 c.schur.symm
  have hg : 0 < g := by have := hfr.width_two; have := hfr.width_lt; omega
  obtain ⟨t, t', ⟨hq, h⟩ | ⟨hp, h⟩⟩ := hT
  · have hTH : IsTransportOf T H := by
      rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact ⟨t', Or.inl rfl⟩
      · exact ⟨t', Or.inr rfl⟩
    rcases hsrc.side with ⟨-, hSF, hpA, -, -⟩ | ⟨-, -, hqA, -, -⟩
    · have hI := counterpart_outer_ribbon c hnd hcase hsrc hSF hFc c.minH.1 c.minH.2.1 c.schur hq
      exact bandSingle_of_frame hL c.joint hfr hSF hFc c.area c.minH.1 c.minH.2.1 c.schur hq
        hI hTH
    · exact (mul_ne_of_coprime hfr.A_two hfr.coprime hg (hqA.symm.trans hq)).elim
  · have hTF : IsTransportOf T F := by
      rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact ⟨t', Or.inl rfl⟩
      · exact ⟨t', Or.inr rfl⟩
    rcases hsrc.side with ⟨-, -, hpA, -, -⟩ | ⟨-, hSH, hqA, -, -⟩
    · exact (mul_ne_of_coprime hfr.A_two hfr.coprime hg (hpA.symm.trans hp)).elim
    · have hI := counterpart_outer_ribbon c hnd hcase hsrc hSH hHc c.minF.1 c.minF.2.1
        c.schur.symm hp
      exact bandSingle_of_frame hL c.joint hfr hSH hHc hHn c.minF.1 c.minF.2.1 c.schur.symm hp
        hI hTF

end SkewRibbonPeriod
