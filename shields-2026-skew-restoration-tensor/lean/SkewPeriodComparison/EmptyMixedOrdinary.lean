-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/EmptyMixedOrdinary.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/EmptyMixedOrdinary.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/EmptyMixedOrdinary.lean (dependency closure of the cell admission)
import SkewPeriodComparison.HallTailCorollaries
import SkewPeriodComparison.EmptySourceMixedAssembly

/-!
# An empty ordinary candidate of smaller period

For `prop:empty-mo`, the strict discrete-source comparison supplies an
inherited candidate child and a span grid. The foreign Hall harmonic is
larger than the candidate period, so no smaller-area landing is needed.
The geometric extraction uses the literal horizontal representative;
the leakage and the top active mode refer to the supplied reading.
-/

namespace SkewPeriodComparison.EmptyMixedOrdinary

open SkewGluing SkewGluing.MarkedInner SkewGluing.Plan SkewMarkedFactor SkewRibbonPeriod
open EmptySourceMixed EmptySourceMixedAssembly EmptyReadoutHallTail OrdinaryPrimeTransfer

noncomputable section

private theorem gluing_compose (ω : MarkedInner) (D : Diagram) :
    (toCornerMark ω).toGluing.compose D = ω.compose D :=
  ((toCornerMark ω).toGluing_compose D).trans (toCornerMark_compose ω D)

private theorem gluing_schur {E : Diagram} (hE : IsConnectedSkew E) :
    cellSchur E = GluingCore.cellSchur E :=
  (cellSchur_eq_corner hE).trans (CornerGluing.cellSchur_eq_gluing E hE.1)

private def hmark (η : MarkedInner) : MarkedInner := emptyMarkH η.E

private def houter (η : MarkedInner) (C : Diagram) : Diagram :=
  ProbeGaugeTransport.gaugeOuter (decide (η.case = .b)) C

private theorem inner_connected {η : MarkedInner} (hη : η.IsReadoutLegal) : IsConnectedSkew η.E := by
  rcases hη with h | ⟨h, _⟩
  · exact h.1.1
  · exact h

private theorem hmark_legal {η : MarkedInner} (hη : η.IsReadoutLegal) : (hmark η).IsLegal :=
  emptyMarkH_isLegal (inner_connected hη)

private theorem eq_hmark {η : MarkedInner} (hη : η.IsLegal) (hW : η.W = ∅) : η = hmark η := by
  rcases hη.1.2 with he | hn
  · exact MarkedInner.eq_emptyMarkH he
  · exact (hn.1.ne_empty hW).elim

private theorem hmark_period {η : MarkedInner} (hη : η.IsReadoutLegal) (hW : η.W = ∅) :
    (hmark η).period = η.period := by
  rcases hη with h | ⟨_, hv⟩
  · exact (congrArg MarkedInner.period (eq_hmark h hW)).symm
  · rw [hv, SkewMarkedFactor.empty_period_eq]
    rfl

private theorem hmark_compose {η : MarkedInner} (hη : η.IsReadoutLegal) (hW : η.W = ∅)
    {C : Diagram} (hC : C.Nonempty) : (hmark η).compose (houter η C) = η.compose C := by
  rcases hη with hl | ⟨_, hv⟩
  · have hh := eq_hmark hl hW
    have hc : η.case = .a := congrArg MarkedInner.case hh
    have hC' : houter η C = C := by simp [houter, ProbeGaugeTransport.gaugeOuter, hc]
    rw [hC', ← hh]
  · have hC' : houter η C = antitranspose C := by
      have hc : η.case = .b := congrArg MarkedInner.case hv
      simp [houter, ProbeGaugeTransport.gaugeOuter, hc]
    rw [hC', hv]
    change (emptyMarkH η.E).compose (antitranspose C) = (emptyMarkV η.E).compose C
    have hAT : (antitranspose C).Nonempty := antitranspose_nonempty_iff.mpr hC
    simpa only [antitranspose_antitranspose] using compose_emptyMarks_antitranspose hAT η.E

private theorem candidate_parent {η : MarkedInner} (hη : η.IsReadoutLegal) (hW : η.W = ∅)
    {C : Diagram} (hC : IsConnectedSkew C) : IsConnectedSkew (η.compose C) := by
  rw [← hmark_compose hη hW hC.2.1]
  exact (hmark_legal hη).isConnectedSkew_compose (ProbeGaugeTransport.gaugeOuter_connected _ hC)

private theorem core_candidate_parent {η : MarkedInner} (hη : η.IsReadoutLegal) (hW : η.W = ∅)
    {C : Diagram} (hC : C.Nonempty) : (horizontalSourceChart η C).parent = η.compose C := by
  change (toCornerMark (hmark η)).toGluing.compose (houter η C) = _
  rw [gluing_compose, hmark_compose hη hW hC]

private theorem comparative_span {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsReadoutLegal)
    (hW : η.W = ∅) {D C V : Diagram} (hD : IsConnectedSkew D) (hC : IsConnectedSkew C)
    (hV : IsConnectedSkew V) (hD₂ : 2 ≤ D.card)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur ((hmark η).compose V) = cellSchur ω.E)
    {a b d : ℕ} (hp : ω.period.toNat = a * d) (hq : η.period.toNat = b * d)
    (hb : 0 < b) (hd : 0 < d) (hcop : Nat.Coprime a b) : a ≤ span C := by
  have hqcast : (η.period.toNat : ℤ) = η.period := by
    rw [← hmark_period hη hW]
    exact (hmark_legal hη).period_toNat_cast
  have hp' : ω.period = (a : ℤ) * d := hω.period_toNat_cast.symm.trans (by exact_mod_cast hp)
  have hq' : η.period = (b : ℤ) * d := hqcast.symm.trans (by exact_mod_cast hq)
  have hF := span_eq_of_cellSchur_eq (hω.isConnectedSkew_compose hD)
    (candidate_parent hη hW hC) hPar
  have hE := span_eq_of_cellSchur_eq ((hmark_legal hη).isConnectedSkew_compose hV) hω.1.1 hinner
  have hωD := MarkedInner.span_compose hD hω
  have hηC := readout_span_compose hη hC
  have hηV := MarkedInner.span_compose hV (hmark_legal hη)
  have hωE := hω.1.span_eq
  have hw₀ : η.width = 0 := by simp [MarkedInner.width, hW, span, contents]
  have hhw : (hmark η).width = 0 := by simp [hmark, emptyMarkH, MarkedInner.width, span, contents]
  rw [hF, hηC, hw₀, Nat.cast_zero, add_zero] at hωD
  rw [hE, hωE, hmark_period hη hW, hhw, Nat.cast_zero, add_zero] at hηV
  have hgrid : ((a : ℤ) * d) * ((span D : ℤ) - 1) =
      ((b : ℤ) * d) * ((span C : ℤ) - span V) := by
    rw [← hp', ← hq']
    linear_combination -hωD - hηV
  obtain ⟨k, hKD, hKC⟩ := section_grid hcop.isCoprime (by exact_mod_cast hb.ne')
    (by exact_mod_cast hd) hgrid
  have hD₂' : (2 : ℤ) ≤ span D := by
    exact_mod_cast (GluingCore.two_le_span_of_two_le_card hD hD₂)
  have hk : 1 ≤ k := section_increment_pos (by exact_mod_cast hb) (hKD ▸ hD₂')
  have hmul := mul_le_mul_of_nonneg_left hk (show (0 : ℤ) ≤ a by positivity)
  have hh : (a : ℤ) ≤ span C := by linarith [hKC, Int.natCast_nonneg (span V)]
  exact_mod_cast hh

/-- The empty-candidate parent exclusion at the function-level inherited
entry. The inherited outer need only be nonempty; no landing is assumed. -/
theorem empty_candidate_of_inherited {ω η : MarkedInner}
    (hω : ω.IsLegal) (hm : ω.case.IsMixed) (hη : η.IsReadoutLegal)
    (ho : η.IsOrdinary) (hW : η.W = ∅)
    {D C V : Diagram} (hD : IsConnectedSkew D) (hC : IsConnectedSkew C) (hV : IsConnectedSkew V)
    (hD₂ : 2 ≤ D.card) (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur ((emptyMarkH η.E).compose V) = cellSchur ω.E)
    {a b d : ℕ} (hp : ω.period.toNat = a * d) (hq : η.period.toNat = b * d)
    (hb : 1 < b) (hba : b < a) (hd : 0 < d) (hcop : Nat.Coprime a b) : False := by
  have hCspan := comparative_span hω hη hW hD hC hV hD₂ hPar hinner hp hq (by omega) hd hcop
  let ℓ := b.minFac
  have hℓ : ℓ.Prime := Nat.minFac_prime (by omega)
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓb : ℓ ∣ b := Nat.minFac_dvd b
  have hℓle := Nat.le_of_dvd (show 0 < b by omega) hℓb
  let k := b / ℓ
  let s := k * ω.period.toNat
  have hk : 0 < k := Nat.div_pos hℓle hℓ.pos
  have hqs : η.period.toNat < s := by
    rw [show s = k * ω.period.toNat from rfl, hp, hq]
    exact harmonic_gt hd hℓb hℓ.pos hba hℓle
  have hs : 0 < s := by omega
  have hclock : ℓ ^ 1 * s = a * η.period.toNat := by
    have hcb : ℓ * k = b := Nat.mul_div_cancel' hℓb
    change ℓ ^ 1 * (k * ω.period.toNat) = a * η.period.toNat
    rw [pow_one, hp, hq, ← mul_assoc, hcb]
    ring
  have hfloor : s / η.period.toNat = a / ℓ := by
    have hcb : ℓ * k = b := Nat.mul_div_cancel' hℓb
    change (k * ω.period.toNat) / η.period.toNat = a / ℓ
    rw [hp, hq, ← hcb]
    calc
      _ = (a * (k * d)) / (ℓ * (k * d)) := by congr 1 <;> ring
      _ = _ := Nat.mul_div_mul_right _ _ (Nat.mul_pos hk hd)
  have hprime : ¬ ℓ ∣ a := prime_not_dvd hℓ le_rfl (by simpa only [pow_one] using hℓb) hcop
  have hzero := mixed_period_derivative_zero hω.readoutLegal hm hD hk
  change pDeriv s (cellSchur (ω.compose D)) = 0 at hzero
  rw [hPar] at hzero
  let j : ℕ+ := ⟨span C, Finset.card_pos.mpr (hC.2.1.image content)⟩
  have hj : a - s / η.period.toNat + 1 ≤ (j : ℕ) := by
    rw [hfloor]
    exact (cutoff_le hℓ.pos (hℓle.trans hba.le)).trans hCspan
  obtain ⟨T⟩ := empty_readout_prime_transfer_of_period_le ℓ hη hW hqs.le
  have hleak := empty_readout_hall_tail_of_transfer hη ho hW (by decide : 0 < 1) hs hclock hprime j hj T
  exact hleak (parent_mode_killed_of_large_harmonic hη ho hW hC hqs hzero j rfl)

private theorem inherited_candidate {ω η : MarkedInner} {D C : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk C η).IsProperReadoutLegal)
    (hW : η.W = ∅) (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hdis : CornerGluing.HasDiscreteInterior D) (ht : (CornerGluing.diagramInterior D).Nonempty)
    (hlt : η.period < ω.period) :
    ∃ V : Diagram, V ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior (houter η C)) ∧
      IsConnectedSkew V ∧ cellSchur ((emptyMarkH η.E).compose V) = cellSchur ω.E := by
  classical
  let χ := GluingCore.Chart.mk D (toCornerMark ω).toGluing
  let ψ := horizontalSourceChart η C
  have hχ : χ.IsProperLegal :=
    ⟨hω.1, hω.2.1, hω.2.2.1, (toCornerMark_isLegal hω.2.2.2).toGluing⟩
  have hψ : ψ.IsProperLegal := by
    refine ⟨ProbeGaugeTransport.gaugeOuter_connected _ hη.1, ?_, hη.2.2.1,
      (toCornerMark_isLegal (hmark_legal hη.2.2.2)).toGluing⟩
    change 2 ≤ (houter η C).card
    rw [houter, ProbeGaugeTransport.gaugeOuter_card]
    exact hη.2.1
  obtain ⟨x, hx⟩ := ht
  let S := (CornerGluing.diagramInterior D).filter
    fun y => GluingCore.DiagReach (CornerGluing.diagramInterior D) x y
  have hS : S ∈ GluingCore.edgeComponents (CornerGluing.diagramInterior D) :=
    GluingCore.mem_edgeComponents.mpr ⟨x, hx, rfl⟩
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (hdis S hS)
  have hSC : GluingCore.IsConnectedSkew S :=
    CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hω.1.1) hS
  have he : GluingCore.cellSchur (χ.ω.compose S) = GluingCore.cellSchur ω.E := by
    rw [hy]
    exact hχ.2.2.2.cellSchur_singleton y (hy ▸ hSC)
  have hDiv := (hχ.child_factor (C := S) hS).2
  rw [he] at hDiv
  have hParCore : GluingCore.cellSchur χ.parent = GluingCore.cellSchur ψ.parent := by
    have hχPar : χ.parent = ω.compose D := gluing_compose ω D
    have hψPar : ψ.parent = η.compose C := core_candidate_parent hη.2.2.2 hW hη.1.2.1
    rw [hχPar, hψPar]
    exact (gluing_schur (hω.2.2.2.isConnectedSkew_compose hω.1)).symm.trans
      (hPar.trans (gluing_schur (candidate_parent hη.2.2.2 hW hη.1)))
  have hCorner : GluingCore.cellSchur (CornerGluing.diagramInterior χ.parent) =
      GluingCore.cellSchur (CornerGluing.diagramInterior ψ.parent) :=
    GluingCore.interior_cellSchur_eq_of_eq (hχ.2.2.2.isConnectedSkew_compose hχ.1)
      (hψ.2.2.2.isConnectedSkew_compose hψ.1) hParCore
  rw [hCorner] at hDiv
  have hspan : ψ.period ≤ (GluingCore.span ω.E : ℤ) := by
    change (hmark η).period ≤ (span ω.E : ℤ)
    have he : (span ω.E : ℤ) = ω.period + ω.width := hω.2.2.2.1.span_eq
    rw [hmark_period hη.2.2.2 hW, he]
    exact hlt.le.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨V, hVmem, hEq⟩ := hψ.highSpan_child hω.2.2.2.1.1 hspan hDiv
  have hV : IsConnectedSkew V :=
    CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hψ.1.1) hVmem
  change GluingCore.cellSchur ω.E =
    GluingCore.cellSchur ((toCornerMark (emptyMarkH η.E)).toGluing.compose V) at hEq
  rw [gluing_compose] at hEq
  exact ⟨V, hVmem, hV, (gluing_schur ((hmark_legal hη.2.2.2).isConnectedSkew_compose hV)).trans
    (hEq.symm.trans (gluing_schur hω.2.2.2.1.1).symm)⟩

/-- `prop:empty-mo` for the two supplied readings. The proof extracts the
inherited child from the actual candidate corner, and uses neither landing
nor lower restoration or keys. The extraction needs only proper legality,
not source minimality, because the child's minimality is not used. -/
theorem empty_mixed_ordinary {ω η : MarkedInner} {D C : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hm : ω.case.IsMixed)
    (hη : (Chart.mk C η).IsProperReadoutLegal) (ho : η.IsOrdinary) (hW : η.W = ∅)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hdis : CornerGluing.HasDiscreteInterior D) (ht : (CornerGluing.diagramInterior D).Nonempty)
    (hlt : η.period < ω.period) (hnd : ¬ η.period ∣ ω.period) : False := by
  obtain ⟨V, -, hV, hinner⟩ := inherited_candidate hω hη hW hPar hdis ht hlt
  have hp₀ : (ω.period.toNat : ℤ) = ω.period := hω.2.2.2.period_toNat_cast
  have hq₀ : (η.period.toNat : ℤ) = η.period := by
    rw [← hmark_period hη.2.2.2 hW]
    exact (hmark_legal hη.2.2.2).period_toNat_cast
  have hqpos : 0 < η.period.toNat := by
    have hh : 0 < (hmark η).period := (hmark_legal hη.2.2.2).period_pos
    rw [hmark_period hη.2.2.2 hW, ← hq₀] at hh
    exact_mod_cast hh
  have hlt' : η.period.toNat < ω.period.toNat := by omega
  have hnd' : ¬ η.period.toNat ∣ ω.period.toNat := fun h =>
    hnd (by simpa only [hp₀, hq₀] using Int.natCast_dvd_natCast.mpr h)
  obtain ⟨a, b, d, hp, hq, hcop, hb, hba, hd⟩ := gcd_data hqpos hlt' hnd'
  exact empty_candidate_of_inherited hω.2.2.2 hm hη.2.2.2 ho hW hω.1 hη.1 hV hω.2.1
    hPar hinner hp hq (by omega) hba hd hcop

end
end SkewPeriodComparison.EmptyMixedOrdinary
