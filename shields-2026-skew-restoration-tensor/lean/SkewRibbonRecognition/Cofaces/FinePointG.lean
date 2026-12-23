-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/FinePointG.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/FinePointG.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/FinePointG.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.LandingBasePoint
import SkewRibbonRecognition.Cofaces.TwoCopyOrdinary

/-!
# The fine point of the ordinary chart built from the coframe of `J`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-pair`: for letters `hk` and a
vector `Gp` supported on the columns `Y_J` with `Gp t = 1`, the point `finePoint L hk Gp` of the
wave-free ordinary chart has the denominator `G' = ∑_{y ∈ Y_J} Gp y z^y`, the numerator
coordinates `P'_x = ∑_{y ∈ Y_J} Gp y h_{x - y}` at the missing rows, and no returned coefficients
and no waves.

* `finePoint`.
* `coeff_chartBaseG_finePoint`: the coefficients of `G'`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison

variable {K : Type*} [Field K] (L : LandingData)

/-- The numerator coordinate at the row `x`: the coefficient of `h * G'`. -/
noncomputable def finePco (hk Gp : ℤ → K) (x : ℤ) : K :=
  ∑ y ∈ betaY L.μ.E, Gp y * hk (x - y)

/-- **The fine point**: coframe-supported denominator, no returns, no waves. -/
noncomputable def finePoint (hk Gp : ℤ → K) : LandingCoords L → K
  | .inl (.inl p) => finePco L hk Gp p.val
  | .inl (.inr g) => Gp g.val
  | .inr (.inl _) => 0
  | .inr (.inr (.inl (.inl k))) => finePco L hk Gp k
  | .inr (.inr (.inl (.inr k))) => Gp k
  | .inr (.inr (.inr _)) => 0

section G

variable {L} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℤ} (hph : L.μ.IsPhases s t)
  (hk Gp : ℤ → K)
include hc hW hph

theorem coeff_chartBaseG_finePoint (hGt : Gp t = 1) (hGs : ∀ y, y ∉ betaY L.μ.E → Gp y = 0)
    (y : ℕ) :
    (chartBaseG L (finePoint L hk Gp) s.toNat t.toNat).coeff y = Gp y := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -, -, -, -, -, -, hYt, -⟩ := ordWords hl hW hc hph
  have hmix : ¬ L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  have htz : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht0
  have hY := mem_betaY_iff_Yw hJ
  unfold chartBaseG
  rw [if_neg hmix, sub_zero, coeff_add, coeff_add, coeff_X_pow, finset_sum_coeff,
    finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hyt : y = t.toNat
  · subst hyt
    have h1 : ∑ k ∈ lowGPositions L t.toNat, (if t.toNat = k then
        finePoint L hk Gp (.inr (.inr (.inl (.inr k)))) else 0) = 0 :=
      Finset.sum_eq_zero fun k hk' => by
        have := (Finset.mem_filter.mp hk').2.1
        rw [if_neg (fun h => this h.symm)]
    have h2 : ∑ g : OutsideG L.μ.E L.μ.width, (if t.toNat = g.val.toNat then
        finePoint L hk Gp (landingGC L g) else 0) = 0 :=
      Finset.sum_eq_zero fun g _ => by
        have hg := g.2
        simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo] at hg
        rw [if_neg]; omega
    rw [h1, h2, if_pos rfl, add_zero, add_zero, htz, hGt]
  · rw [if_neg hyt, zero_add]
    by_cases hyY : (y : ℤ) ∈ betaY L.μ.E
    · have hy' := (hY y).mp hyY
      by_cases hyv : (y : ℤ) ≤ L.μ.width
      · have h2 : ∑ g : OutsideG L.μ.E L.μ.width, (if y = g.val.toNat then
            finePoint L hk Gp (landingGC L g) else 0) = 0 :=
          Finset.sum_eq_zero fun g _ => by
            have hg := g.2
            simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo] at hg
            rw [if_neg]; omega
        have hmem : y ∈ lowGPositions L t.toNat :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hyt, hyY⟩
        rw [h2, add_zero, Finset.sum_eq_single y]
        · rw [if_pos rfl]; rfl
        · intro k _ hk'; rw [if_neg (Ne.symm hk')]
        · intro h; exact absurd hmem h
      · have h1 : ∑ k ∈ lowGPositions L t.toNat, (if y = k then
            finePoint L hk Gp (.inr (.inr (.inl (.inr k)))) else 0) = 0 :=
          Finset.sum_eq_zero fun k hk' => by
            have := (Finset.mem_filter.mp hk').1
            rw [Finset.mem_range] at this
            rw [if_neg]; omega
        have hgmem : ((y : ℤ)) ∈ availableCols L.μ.E L.μ.width := by
          simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo]
          exact ⟨⟨by omega, hy'.2.1⟩, hyY⟩
        rw [h1, zero_add, Finset.sum_eq_single (⟨(y : ℤ), hgmem⟩ : OutsideG L.μ.E L.μ.width)]
        · simp [finePoint, landingGC]
        · intro g _ hg
          rw [if_neg]
          intro h
          apply hg
          apply Subtype.ext
          show g.val = (y : ℤ)
          have := g.2
          simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo] at this
          omega
        · intro h; exact absurd (Finset.mem_univ _) h
    · rw [hGs y hyY]
      have h1 : ∑ k ∈ lowGPositions L t.toNat, (if y = k then
          finePoint L hk Gp (.inr (.inr (.inl (.inr k)))) else 0) = 0 :=
        Finset.sum_eq_zero fun k hk' => by
          have := (Finset.mem_filter.mp hk').2.2
          rw [if_neg]; intro h; exact hyY (h ▸ this)
      have h2 : ∑ g : OutsideG L.μ.E L.μ.width, (if y = g.val.toNat then
          finePoint L hk Gp (landingGC L g) else 0) = 0 :=
        Finset.sum_eq_zero fun g _ => by
          have hg := g.2
          simp only [availableCols, Finset.mem_filter] at hg
          rw [if_neg]; intro h
          apply hyY
          have : (y : ℤ) = g.val := by
            have := Int.toNat_of_nonneg (show 0 ≤ g.val by
              have := (Finset.mem_Ioo.mp hg.1).1; omega)
            omega
          rw [this]; exact hg.2
      rw [h1, h2]; simp


theorem coeff_chartBaseP_finePoint (y : ℕ) :
    (chartBaseP L (finePoint L hk Gp) s.toNat).coeff y =
      if (y : ℤ) < span L.μ.E ∧ (y : ℤ) ∉ betaX L.μ.E then finePco L hk Gp y else 0 := by
  classical
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hl hW hc hph
  have hmix : ¬ L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  have hret : returnedShift L.M L.μ.period.toNat s.toNat
      (fun m => finePoint L hk Gp (.inr (.inr (.inr m)))) = 0 := by
    unfold returnedShift
    exact Finset.sum_eq_zero fun m _ => by simp [finePoint]
  unfold chartBaseP
  rw [if_neg hmix, hret, add_zero, coeff_add, finset_sum_coeff, finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hy : (y : ℤ) < span L.μ.E ∧ (y : ℤ) ∉ betaX L.μ.E
  · rw [if_pos hy]
    by_cases hyv : (y : ℤ) ≤ L.μ.width
    · have h2 : ∑ p : OutsideP L.μ.E L.μ.width, (if y = p.val.toNat then
          finePoint L hk Gp (landingPC L p) else 0) = 0 :=
        Finset.sum_eq_zero fun p _ => by
          have hp := p.2
          simp only [availableRows, Finset.mem_filter, Finset.mem_Ioo] at hp
          rw [if_neg]; omega
      have hmem : y ∈ lowPPositions L :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hy.2⟩
      rw [h2, add_zero, Finset.sum_eq_single y]
      · rw [if_pos rfl]; rfl
      · intro k _ hk'; rw [if_neg (Ne.symm hk')]
      · intro h; exact absurd hmem h
    · have h1 : ∑ k ∈ lowPPositions L, (if y = k then
          finePoint L hk Gp (.inr (.inr (.inl (.inl k)))) else 0) = 0 :=
        Finset.sum_eq_zero fun k hk' => by
          have := (Finset.mem_filter.mp hk').1
          rw [Finset.mem_range] at this
          rw [if_neg]; omega
      have hpmem : ((y : ℤ)) ∈ availableRows L.μ.E L.μ.width := by
        simp only [availableRows, Finset.mem_filter, Finset.mem_Ioo]
        exact ⟨⟨by omega, hy.1⟩, hy.2⟩
      rw [h1, zero_add, Finset.sum_eq_single (⟨(y : ℤ), hpmem⟩ : OutsideP L.μ.E L.μ.width)]
      · simp [finePoint, landingPC]
      · intro p _ hp
        rw [if_neg]
        intro h
        apply hp
        apply Subtype.ext
        show p.val = (y : ℤ)
        have := p.2
        simp only [availableRows, Finset.mem_filter, Finset.mem_Ioo] at this
        omega
      · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hy]
    have h1 : ∑ k ∈ lowPPositions L, (if y = k then
        finePoint L hk Gp (.inr (.inr (.inl (.inl k)))) else 0) = 0 :=
      Finset.sum_eq_zero fun k hk' => by
        have hk'' := Finset.mem_filter.mp hk'
        rw [Finset.mem_range] at hk''
        rw [if_neg]; intro h
        apply hy
        subst h
        refine ⟨?_, hk''.2⟩
        have := hsp; omega
    have h2 : ∑ p : OutsideP L.μ.E L.μ.width, (if y = p.val.toNat then
        finePoint L hk Gp (landingPC L p) else 0) = 0 :=
      Finset.sum_eq_zero fun p _ => by
        have hp := p.2
        simp only [availableRows, Finset.mem_filter, Finset.mem_Ioo] at hp
        rw [if_neg]; intro h
        apply hy
        have : (y : ℤ) = p.val := by
          have := Int.toNat_of_nonneg (show 0 ≤ p.val by omega)
          omega
        rw [this]; exact ⟨hp.1.2, hp.2⟩
    rw [h1, h2]; simp

end G

end SkewRibbonRecognition
