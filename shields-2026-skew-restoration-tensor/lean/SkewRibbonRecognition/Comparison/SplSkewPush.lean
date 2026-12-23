-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplSkewPush.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplSkewPush.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplSkewPush.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplLocalPackage
import SkewRibbonRecognition.Comparison.SplCfLocal
import SkewRibbonRecognition.Comparison.SplDenominatorResp
import SkewRibbonRecognition.Comparison.SplChartSkewSum

/-!
# The skew sum at the fine point

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`: the chart skew sum
(each first whole response replaced by its coframe value) clears its common denominator in the
localization `R`, pulls back along the injective `f`, and pushes forward through `φ` to an identity
over `Frac Λ` at the fine point (`skew_push`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Endpoints

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty)
  (hph : L.μ.IsPhases (L.μ.width : ℤ) 0)
include hc hW hph

set_option maxHeartbeats 1600000 in
/-- **The chart skew sum at the fine point.** -/
theorem skew_push {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hCi : Function.Injective C₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX L.μ.E ∧ 0 < x ∧ x < L.μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔
      y ∈ betaY L.μ.E ∧ 0 ≤ y ∧ y < L.μ.period ∧ y ≠ 0)
    (hwv : L.w < L.μ.width)
    (hchart : ∑ o : OutIn L, coordElt (inCoord L o) * wholeResp L L.μ.width 0 L.δ B₀ C₀ 1 o
      = ∑ g : OutsideG L.μ.E L.μ.width,
          if (L.μ.period.toNat : ℤ) + ((0 : ℕ) : ℤ) - (g.val.toNat : ℤ) + L.δ = 0 then
            coordElt (landingGC L g) * clockElt L L.μ.width else 0) :
    ∃ Gp : ℤ → FractionRing Lambda,
      (∀ y, Gp y = gfullK hΛ (cellProfile L.μ.E).2 y / gfullK hΛ (cellProfile L.μ.E).2 0) ∧
      -(∑ p : OutsideP L.μ.E L.μ.width, finePoint L hΛ Gp (landingPC L p) *
          cfK hΛK (cellProfile L.μ.E).2 (((p.val.toNat : ℕ) : ℤ) - L.δ))
        + ∑ g : OutsideG L.μ.E L.μ.width, finePoint L hΛ Gp (landingGC L g) *
          ∑ x ∈ betaX L.μ.E, cfK hΛK (cellProfile L.μ.E).2 x *
            hΛK (x - (((g.val.toNat : ℕ) : ℤ) - L.δ))
      = ∑ g : OutsideG L.μ.E L.μ.width,
          if (L.μ.period.toNat : ℤ) + ((0 : ℕ) : ℤ) - (g.val.toNat : ℤ) + L.δ = 0 then
            finePoint L hΛ Gp (landingGC L g) *
              finePoint L hΛ Gp (.inr (.inr (.inl (.inl L.μ.width)))) else 0 := by
  classical
  obtain ⟨Gp, R, _, f, φ, ι, hR, hGp, hf, hfι, hφι, hfl, hφl, hDf, hDφ⟩ :=
    exists_local_package (L := L) hc hW hph
  refine ⟨Gp, hGp, ?_⟩
  set P := (cellProfile L.μ.E).2 with hP
  set D := (jtR hR (properRows P.rotate) (properCols P.rotate)).det with hD
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hxi0 : P.xi 0 = (L.μ.period : ℤ) + L.μ.width := by
    have := span_eq_xi_zero hl.1.1
    rw [← this]; exact hspan
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  choose ν hνf hνφ using fun x => cfK_local f φ hR P hDf hDφ x
  -- the coordinates
  have hcoordf : ∀ c : LandingCoords L, coordElt c = f (ι (MvPolynomial.X c)) := fun c => by
    rw [← RingHom.comp_apply f ι, hfι]; rfl
  have hcoordφ : ∀ c : LandingCoords L, φ (ι (MvPolynomial.X c)) = finePoint L hΛ Gp c := fun c => by
    rw [← RingHom.comp_apply φ ι, hφι]; exact MvPolynomial.aeval_X _ _
  have hclk : clockElt L L.μ.width = f (ι (MvPolynomial.X (.inr (.inr (.inl (.inl L.μ.width)))
      : LandingCoords L))) := by
    rw [← hcoordf]; unfold clockElt; rw [fineMap_coordElt]; rfl
  -- the base alphabet below the span
  have hbase : ∀ x : ℤ, cfK (landingBaseAlphabet L (L.μ.width : ℤ).toNat (0 : ℤ).toNat) P x
      = cfK (fun m => f (hR m)) P x := fun x =>
    cfK_congr_lt _ _ P (fun m hm => (hfl m hm).symm) x
  have hΛ' : ∀ x : ℤ, cfK (fun m => φ (hR m)) P x = cfK hΛK P x := fun x =>
    cfK_congr_lt _ _ P (fun m hm => hφl m hm) x
  -- the columns lie above the width
  have hgv : ∀ g : OutsideG L.μ.E L.μ.width, (L.μ.width : ℤ) < g.val ∧ g.val < P.xi 0 := fun g => by
    have := g.2
    simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo] at this
    rw [hxi0]
    have hsp' : (SkewGluing.span L.μ.E : ℤ) = L.μ.period + L.μ.width := hspan
    exact ⟨this.1.1, by omega⟩
  have hd1 : ∀ g : OutsideG L.μ.E L.μ.width, 1 ≤ ((g.val.toNat : ℕ) : ℤ) - L.δ := fun g => by
    have h1 := (hgv g).1
    have : ((g.val.toNat : ℕ) : ℤ) = g.val := Int.toNat_of_nonneg (by omega)
    have : (0 : ℤ) ≤ L.w := Int.natCast_nonneg _
    omega
  have hxle : ∀ x ∈ betaX L.μ.E, x ≤ P.xi 0 := fun x hx => by
    obtain ⟨i, hi⟩ := Endpoints.mem_betaX_iff.mp hx
    rw [← hi]
    exact P.xi_strictAnti.antitone (Fin.zero_le i)
  -- the denominators of the second kind
  have hxd : ∀ g : OutsideG L.μ.E L.μ.width, ∀ x ∈ betaX L.μ.E,
      x - (((g.val.toNat : ℕ) : ℤ) - L.δ) < P.xi 0 := fun g x hx => by
    have := hxle x hx; have := hd1 g; omega
  have hnum : ∀ p : OutsideP L.μ.E L.μ.width,
      wholeResp L L.μ.width 0 L.δ B₀ C₀ 1 (.inl p)
        = (f D)⁻¹ * f (ν (((p.val.toNat : ℕ) : ℤ) - L.δ)) := fun p => by
    rw [wholeResp_one_numerator hc hW hph B₀ C₀ hBi hCi hB hC p, hbase, hνf]
    ring
  have hden : ∀ g : OutsideG L.μ.E L.μ.width,
      wholeResp L L.μ.width 0 L.δ B₀ C₀ 1 (.inr g)
        = (f D)⁻¹ * f (-(∑ x ∈ betaX L.μ.E,
            ν x * hR (x - (((g.val.toNat : ℕ) : ℤ) - L.δ)))) := fun g => by
    rw [wholeResp_one_denominator hc hW hph B₀ C₀ hBi hCi hB hC g, map_neg, map_sum, mul_neg,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hbase, hνf, ← hfl _ (hxd g x hx), map_mul]
    ring
  set T : R := ∑ p : OutsideP L.μ.E L.μ.width, ι (MvPolynomial.X (landingPC L p)) *
        ν (((p.val.toNat : ℕ) : ℤ) - L.δ)
      + ∑ g : OutsideG L.μ.E L.μ.width, ι (MvPolynomial.X (landingGC L g)) *
        (-(∑ x ∈ betaX L.μ.E, ν x * hR (x - (((g.val.toNat : ℕ) : ℤ) - L.δ)))) with hT
  set RR : R := ∑ g : OutsideG L.μ.E L.μ.width,
      if (L.μ.period.toNat : ℤ) + ((0 : ℕ) : ℤ) - (g.val.toNat : ℤ) + L.δ = 0 then
        ι (MvPolynomial.X (landingGC L g)) *
          ι (MvPolynomial.X (.inr (.inr (.inl (.inl L.μ.width))) : LandingCoords L)) else 0
    with hRR
  have hL : ∑ o : OutIn L, coordElt (inCoord L o) * wholeResp L L.μ.width 0 L.δ B₀ C₀ 1 o
      = (f D)⁻¹ * f T := by
    rw [Fintype.sum_sum_type, hT, map_add, map_sum, map_sum, mul_add, Finset.mul_sum,
      Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun p _ => ?_
      show coordElt (landingPC L p) * wholeResp L L.μ.width 0 L.δ B₀ C₀ 1 (.inl p) = _
      rw [hnum p, hcoordf, map_mul]; ring
    · refine Finset.sum_congr rfl fun g _ => ?_
      show coordElt (landingGC L g) * wholeResp L L.μ.width 0 L.δ B₀ C₀ 1 (.inr g) = _
      rw [hden g, hcoordf, map_mul]; ring
  have hRc : (∑ g : OutsideG L.μ.E L.μ.width,
      if (L.μ.period.toNat : ℤ) + ((0 : ℕ) : ℤ) - (g.val.toNat : ℤ) + L.δ = 0 then
        coordElt (landingGC L g) * clockElt L L.μ.width else 0) = f RR := by
    rw [hRR, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : (L.μ.period.toNat : ℤ) + ((0 : ℕ) : ℤ) - (g.val.toNat : ℤ) + L.δ = 0
    · rw [if_pos hg, if_pos hg, map_mul, hcoordf, hclk]
    · rw [if_neg hg, if_neg hg, map_zero]
  have hfT : f T = f D * f RR := by
    have h1 := hchart
    rw [hL, hRc] at h1
    calc f T = f D * ((f D)⁻¹ * f T) := (mul_inv_cancel_left₀ hDf _).symm
      _ = f D * f RR := by rw [h1]
  have hTR : T = D * RR := hf (by rw [map_mul]; exact hfT)
  have hφν : ∀ x, φ (ν x) = -(φ D * cfK hΛK P x) := fun x => by
    have h1 := hνφ x
    rw [hΛ' x, ← hD] at h1
    have h2 : (φ D)⁻¹ * φ (ν x) = -cfK hΛK P x := by linear_combination h1
    calc φ (ν x) = φ D * ((φ D)⁻¹ * φ (ν x)) := (mul_inv_cancel_left₀ hDφ _).symm
      _ = -(φ D * cfK hΛK P x) := by rw [h2]; ring
  have hφT := congrArg φ hTR
  rw [hT, hRR, map_mul, map_add, map_sum, map_sum, map_sum] at hφT
  have hmain : φ D * (-(∑ p : OutsideP L.μ.E L.μ.width, finePoint L hΛ Gp (landingPC L p) *
          cfK hΛK (cellProfile L.μ.E).2 (((p.val.toNat : ℕ) : ℤ) - L.δ))
        + ∑ g : OutsideG L.μ.E L.μ.width, finePoint L hΛ Gp (landingGC L g) *
          ∑ x ∈ betaX L.μ.E, cfK hΛK (cellProfile L.μ.E).2 x *
            hΛK (x - (((g.val.toNat : ℕ) : ℤ) - L.δ)))
      = φ D * ∑ g : OutsideG L.μ.E L.μ.width,
          if (L.μ.period.toNat : ℤ) + ((0 : ℕ) : ℤ) - (g.val.toNat : ℤ) + L.δ = 0 then
            finePoint L hΛ Gp (landingGC L g) *
              finePoint L hΛ Gp (.inr (.inr (.inl (.inl L.μ.width)))) else 0 := by
    have hp : ∀ p : OutsideP L.μ.E L.μ.width,
        φ (ι (MvPolynomial.X (landingPC L p)) * ν (((p.val.toNat : ℕ) : ℤ) - L.δ))
          = φ D * (-(finePoint L hΛ Gp (landingPC L p) *
              cfK hΛK (cellProfile L.μ.E).2 (((p.val.toNat : ℕ) : ℤ) - L.δ))) := fun p => by
      rw [map_mul, hcoordφ, hφν]; ring
    have hg : ∀ g : OutsideG L.μ.E L.μ.width,
        φ (ι (MvPolynomial.X (landingGC L g)) *
            (-(∑ x ∈ betaX L.μ.E, ν x * hR (x - (((g.val.toNat : ℕ) : ℤ) - L.δ)))))
          = φ D * (finePoint L hΛ Gp (landingGC L g) *
              ∑ x ∈ betaX L.μ.E, cfK hΛK (cellProfile L.μ.E).2 x *
                hΛK (x - (((g.val.toNat : ℕ) : ℤ) - L.δ))) := fun g => by
      have h1 : ∑ x ∈ betaX L.μ.E, φ (ν x * hR (x - (((g.val.toNat : ℕ) : ℤ) - L.δ)))
          = ∑ x ∈ betaX L.μ.E, (-(φ D * cfK hΛK P x)) *
              hΛK (x - (((g.val.toNat : ℕ) : ℤ) - L.δ)) :=
        Finset.sum_congr rfl fun x hx => by
          rw [map_mul, hφν, hφl _ (hxd g x hx)]
      rw [map_mul, map_neg, map_sum, hcoordφ, h1]
      simp only [neg_mul, Finset.sum_neg_distrib, mul_neg, neg_neg]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    have hr : ∀ g : OutsideG L.μ.E L.μ.width,
        φ (if (L.μ.period.toNat : ℤ) + ((0 : ℕ) : ℤ) - (g.val.toNat : ℤ) + L.δ = 0 then
            ι (MvPolynomial.X (landingGC L g)) *
              ι (MvPolynomial.X (.inr (.inr (.inl (.inl L.μ.width))) : LandingCoords L)) else 0)
          = if (L.μ.period.toNat : ℤ) + ((0 : ℕ) : ℤ) - (g.val.toNat : ℤ) + L.δ = 0 then
            finePoint L hΛ Gp (landingGC L g) *
              finePoint L hΛ Gp (.inr (.inr (.inl (.inl L.μ.width)))) else 0 := fun g => by
      by_cases hg : (L.μ.period.toNat : ℤ) + ((0 : ℕ) : ℤ) - (g.val.toNat : ℤ) + L.δ = 0
      · rw [if_pos hg, if_pos hg, map_mul, hcoordφ, hcoordφ]
      · rw [if_neg hg, if_neg hg, map_zero]
    simp only [hp, hg, hr] at hφT
    simp only [mul_add, mul_neg, Finset.mul_sum, Finset.sum_neg_distrib] at hφT ⊢
    exact hφT
  exact mul_left_cancel₀ hDφ hmain

end SkewRibbonRecognition
