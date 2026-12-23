-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplSConv.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplSConv.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplSConv.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplSkewPush
import SkewRibbonRecognition.Comparison.SplCoeffConv2
import SkewRibbonRecognition.Comparison.SplIndexSets
import SkewRibbonRecognition.Comparison.SplEndpointParts

/-!
# The fine-point skew sum as the coefficient identity `S`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`: the identity of
`skew_push`, over the fine point, reads as the coefficient identity `EndpointS` for the coframes of
`J` over the letters of `Λ` (`endpointS_of_push`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap SkewRibbonRecognition.Comparison Endpoints Polynomial

variable {L : LandingData}

theorem betaY_eq_image (D : Diagram) :
    betaY D = Finset.univ.image (cellProfile D).2.zeta := by
  ext y; simp [Endpoints.mem_betaY_iff]

theorem betaX_eq_image (D : Diagram) :
    betaX D = Finset.univ.image (cellProfile D).2.xi := by
  ext y; simp [Endpoints.mem_betaX_iff]


section Conv

variable (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) (hph : L.μ.IsPhases (L.μ.width : ℤ) 0)
include hc hW hph

set_option maxHeartbeats 1600000 in
/-- **The fine-point skew sum is the coefficient identity `S`.** -/
theorem endpointS_of_push (hwv : L.w < L.μ.width) (Gp : ℤ → FractionRing Lambda)
    (hGp : ∀ y, Gp y = gfullK hΛ (cellProfile L.μ.E).2 y / gfullK hΛ (cellProfile L.μ.E).2 0)
    (hid : -(∑ p : OutsideP L.μ.E L.μ.width, finePoint L hΛ Gp (landingPC L p) *
          cfK hΛK (cellProfile L.μ.E).2 (((p.val.toNat : ℕ) : ℤ) - L.δ))
        + ∑ g : OutsideG L.μ.E L.μ.width, finePoint L hΛ Gp (landingGC L g) *
          ∑ x ∈ betaX L.μ.E, cfK hΛK (cellProfile L.μ.E).2 x *
            hΛK (x - (((g.val.toNat : ℕ) : ℤ) - L.δ))
      = ∑ g : OutsideG L.μ.E L.μ.width,
          if (L.μ.period.toNat : ℤ) + ((0 : ℕ) : ℤ) - (g.val.toNat : ℤ) + L.δ = 0 then
            finePoint L hΛ Gp (landingGC L g) *
              finePoint L hΛ Gp (.inr (.inr (.inl (.inl L.μ.width)))) else 0) :
    EndpointS L := by
  classical
  unfold EndpointS
  set P := (cellProfile L.μ.E).2 with hP
  set N : ℕ := SkewGluing.span L.μ.E with hNdef
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hN : (N : ℤ) = L.μ.period + L.μ.width := hspan
  have hNx : P.xi 0 = (N : ℤ) := (span_eq_xi_zero hl.1.1).symm
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hδnn : (L.δ.toNat : ℤ) = L.δ := Int.toNat_of_nonneg (by omega)
  have hwr : (L.w : ℤ) < L.μ.period := L.w_lt
  set δ : ℕ := L.δ.toNat with hδdef
  have hG0 : ∀ y, Gp y = gfullK hΛK P y := fun y => by
    rw [hGp, gfullK_zero, div_one]; rfl
  -- the series and coframes
  set Hs := seriesOf fracLetters with hHs
  set Gs := coframeOf fracLetters (betaDiagramOf P) with hGs
  set Cs := leftCoframeOf fracLetters (betaDiagramOf P) with hCs
  have hGc : ∀ a : ℕ, Gs.coeff a = gfullK hΛK P (a : ℤ) := fun a => coeff_coframeOf_eq_gfullK P a
  have hCc : ∀ a : ℕ, Cs.coeff a = gfullK hΛK P.rotate (a : ℤ) :=
    fun a => coeff_leftCoframeOf_eq_gfullK P a
  -- the outside positions
  have hpos : ∀ p : OutsideP L.μ.E L.μ.width, (L.μ.width : ℤ) < p.val ∧ p.val < N := fun p => by
    have := p.2
    simp only [availableRows, Finset.mem_filter, Finset.mem_Ioo] at this
    exact ⟨this.1.1, this.1.2⟩
  have hposG : ∀ g : OutsideG L.μ.E L.μ.width, (L.μ.width : ℤ) < g.val ∧ g.val < N := fun g => by
    have := g.2
    simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo] at this
    exact ⟨this.1.1, this.1.2⟩
  have hpt : ∀ p : OutsideP L.μ.E L.μ.width, ((p.val.toNat : ℕ) : ℤ) = p.val := fun p =>
    Int.toNat_of_nonneg (by have := (hpos p).1; omega)
  have hgt : ∀ g : OutsideG L.μ.E L.μ.width, ((g.val.toNat : ℕ) : ℤ) = g.val := fun g =>
    Int.toNat_of_nonneg (by have := (hposG g).1; omega)
  -- (f1) the numerator coordinates
  have hf1 : ∀ x : ℕ, finePco L hΛ Gp (x : ℤ) = PowerSeries.coeff x (Hs * (Gs : PowerSeries (FractionRing Lambda))) := by
    intro x
    rw [coeff_HG_eq_sum P x, finePco, betaY_eq_image]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hG0]; rfl
  have hfp : ∀ p : OutsideP L.μ.E L.μ.width, finePoint L hΛ Gp (landingPC L p)
      = PowerSeries.coeff p.val.toNat (Hs * (Gs : PowerSeries (FractionRing Lambda))) := fun p => by
    show finePco L hΛ Gp p.val = _
    rw [← hf1, hpt p]
  have hf2 : ∀ p : OutsideP L.μ.E L.μ.width, cfK hΛK P (((p.val.toNat : ℕ) : ℤ) - L.δ)
      = Cs.coeff (N + δ - p.val.toNat) := fun p => by
    rw [cfK_eq_gfullK_rotate, hCc]
    congr 1
    have := (hpos p).2; have := hpt p
    rw [hNx]; omega
  have hf3 : ∀ g : OutsideG L.μ.E L.μ.width, finePoint L hΛ Gp (landingGC L g)
      = Gs.coeff g.val.toNat := fun g => by
    show Gp g.val = _
    rw [hG0, hGc, hgt g]
  have hf4 : ∀ g : OutsideG L.μ.E L.μ.width,
      ∑ x ∈ betaX L.μ.E, cfK hΛK P x * hΛK (x - (((g.val.toNat : ℕ) : ℤ) - L.δ))
      = PowerSeries.coeff (N + δ - g.val.toNat) (Hs * (Cs : PowerSeries (FractionRing Lambda))) := fun g => by
    rw [coeff_HC_eq_sum P, betaX_eq_image]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 2
    have := (hposG g).2; have := hgt g
    rw [hNx]; push_cast [Nat.cast_sub (show g.val.toNat ≤ N + δ by omega)]; omega
  have hf5 : finePoint L hΛ Gp (.inr (.inr (.inl (.inl L.μ.width))) : LandingCoords L)
      = PowerSeries.coeff L.μ.width (Hs * (Gs : PowerSeries (FractionRing Lambda))) := hf1 L.μ.width
  simp only [hfp, hf2, hf3, hf4, hf5] at hid
  -- the numerator sum
  have hA : ∑ p : OutsideP L.μ.E L.μ.width, PowerSeries.coeff p.val.toNat (Hs * (Gs : PowerSeries (FractionRing Lambda))) *
        Cs.coeff (N + δ - p.val.toNat)
      = ∑ i ∈ Finset.Ico (L.μ.width + 1) N, PowerSeries.coeff i (Hs * (Gs : PowerSeries (FractionRing Lambda))) *
        Cs.coeff (N + δ - i) := by
    have h1 := sum_outsideP_eq L.μ.E (L.μ.width : ℤ)
      (fun i => PowerSeries.coeff i.toNat (Hs * (Gs : PowerSeries (FractionRing Lambda))) * Cs.coeff (N + δ - i.toNat))
      (fun i hi hiN => by
        obtain ⟨j, rfl⟩ := Endpoints.mem_betaX_iff.mp hi
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact absurd hiN (by rw [hNx]; omega)
        · show PowerSeries.coeff _ _ * _ = 0
          rw [coeff_HG_vanishes_at_rows P j', zero_mul])
    rw [h1]
    exact sum_Ioo_toNat_eq_Ico (fun i => PowerSeries.coeff i (Hs * (Gs : PowerSeries (FractionRing Lambda))) *
      Cs.coeff (N + δ - i)) L.μ.width N
  -- the denominator sum
  have hB : ∑ g : OutsideG L.μ.E L.μ.width, Gs.coeff g.val.toNat *
        PowerSeries.coeff (N + δ - g.val.toNat) (Hs * (Cs : PowerSeries (FractionRing Lambda)))
      = ∑ m ∈ Finset.Ico (δ + 1) (N + δ - L.μ.width),
        PowerSeries.coeff m (Hs * (Cs : PowerSeries (FractionRing Lambda))) * Gs.coeff (N + δ - m) := by
    have h1 := sum_outsideG_eq L.μ.E (L.μ.width : ℤ)
      (fun j => Gs.coeff j.toNat * PowerSeries.coeff (N + δ - j.toNat) (Hs * (Cs : PowerSeries (FractionRing Lambda))))
      (fun j hj hjN hjY => by
        show Gs.coeff _ * _ = 0
        rw [hGc, Int.toNat_of_nonneg (by omega),
          gfullK_eq_zero_of_not_col hΛK P j (fun i hi => hjY
            (Endpoints.mem_betaY_iff.mpr ⟨i, hi⟩)), zero_mul])
    rw [h1, ← hNdef, sum_Ioo_toNat_eq_Ico (fun j => Gs.coeff j *
      PowerSeries.coeff (N + δ - j) (Hs * (Cs : PowerSeries (FractionRing Lambda)))) L.μ.width N]
    rw [← sum_Ico_reflect_K (fun m => PowerSeries.coeff m (Hs * (Cs : PowerSeries (FractionRing Lambda))) *
      Gs.coeff (N + δ - m)) L.μ.width N δ (by omega)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    rw [Nat.sub_sub_self (by omega), mul_comm]
  -- the pinned term
  have hR : ∑ g : OutsideG L.μ.E L.μ.width,
      (if (L.μ.period.toNat : ℤ) + ((0 : ℕ) : ℤ) - (g.val.toNat : ℤ) + L.δ = 0 then
        Gs.coeff g.val.toNat * PowerSeries.coeff L.μ.width (Hs * (Gs : PowerSeries (FractionRing Lambda))) else 0)
      = Gs.coeff (N + δ - L.μ.width) *
          PowerSeries.coeff L.μ.width (Hs * (Gs : PowerSeries (FractionRing Lambda))) := by
    have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
    have hcond : ∀ g : OutsideG L.μ.E L.μ.width,
        ((L.μ.period.toNat : ℤ) + ((0 : ℕ) : ℤ) - (g.val.toNat : ℤ) + L.δ = 0
          ↔ g.val.toNat = N + δ - L.μ.width) := fun g => by
      have := hgt g
      push_cast
      omega
    by_cases hex : ∃ g0 : OutsideG L.μ.E L.μ.width, g0.val.toNat = N + δ - L.μ.width
    · obtain ⟨g0, hg0⟩ := hex
      rw [Finset.sum_eq_single g0]
      · rw [if_pos ((hcond g0).mpr hg0), hg0]
      · intro g _ hne
        rw [if_neg]
        intro hc
        apply hne
        have h1 := (hcond g).mp hc
        have h2 := hgt g
        have h3 := hgt g0
        exact Subtype.ext (by omega)
      · intro h; exact absurd (Finset.mem_univ g0) h
    · rw [Finset.sum_eq_zero]
      · have hG : Gs.coeff (N + δ - L.μ.width) = 0 := by
          by_contra hne
          rw [hGc] at hne
          have hX0 : (((N + δ - L.μ.width : ℕ)) : ℤ) ≠ 0 := by omega
          have hcol : ∃ i, P.zeta i = (((N + δ - L.μ.width : ℕ)) : ℤ) := by
            by_contra hno
            push_neg at hno
            exact hne (gfullK_eq_zero_of_not_col hΛK P _ hno)
          have hXN : N + δ - L.μ.width < N := by
            by_contra hge
            exact hne (by rw [← hGc]; exact coframeOf_coeff_eq_zero P _ (by omega))
          refine hex ⟨⟨(((N + δ - L.μ.width : ℕ)) : ℤ), ?_⟩, by simp⟩
          simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo]
          exact ⟨⟨by omega, by omega⟩, Endpoints.mem_betaY_iff.mpr hcol⟩
        rw [hG, zero_mul]
      · intro g _
        rw [if_neg]
        intro hc
        exact hex ⟨g, (hcond g).mp hc⟩
  rw [hA, hB, hR] at hid
  have e : N + δ - L.μ.width = SkewGluing.span L.μ.E + L.δ.toNat - L.μ.width := rfl
  linear_combination hid

end Conv

end SkewRibbonRecognition
