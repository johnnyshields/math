-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryPrivateRow.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryPrivateRow.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryPrivateRow.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryF1Rational
import SkewRibbonRecognition.Cofaces.OrdinarySplitAt
import SkewRibbonRecognition.Cofaces.ClockPoly
import SkewRibbonRecognition.Cofaces.LetterAffine
import SkewRibbonRecognition.Cofaces.MixedValueRow

/-!
# The ordinary row reader at a private row

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-zero`: at an ordinary landing
whose coherent point is mark-only away from the outside coordinates and the clock `R_1`, with
`R_1 = c₀ h_N + ρ`, an outside-constant response at an available numerator input `p` whose target
`p - δ` lies in `(v, r)` forces `p - δ` out of `X_J`.

At the point, `-cf_{p-δ} Q = P cf_{r+s}` with `P`, `Q` in the clock algebra over `ℚ(h_0, …, h_v)`.
The coframe coordinate `cf_{r+s}` lies in `ℚ(h_0, …, h_v)` (a row at least `r`), `cf_{p-δ}` lies in
`ℚ(h_0, …, h_{r-1})` and in no `ℚ(h_0, …, h_v)` (a private row), and the affine clock lemma puts
the quotient `-cf_{p-δ}/cf_{r+s}` into `ℚ(h_0, …, h_v)`: a contradiction.

* `OrdClockPoint`: the mark-only coherent point with its clock.
* `ordinary_private_row_absent`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison Matrix SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap

/-- **The coherent mark-only ordinary point with its clock.**  A point of the wave-free chart
whose alphabet is the coherent letters on `[0, N_J]`, every coordinate other than the outside
coordinates and `R_1` in `ℚ(h_0, …, h_v)`, and `R_1 = c₀ h_N + ρ`. -/
def OrdClockPoint (L : LandingData) (s t : ℤ) : Prop :=
  ∃ c : LandingCoords L → CohField,
    (chartBaseG L c s.toNat t.toNat).coeff 0 ≠ 0 ∧
    (∀ n : ℕ, (n : ℤ) ≤ span L.μ.E →
      PowerSeries.coeff n ((chartBaseP L c s.toNat : PowerSeries CohField) *
        (chartBaseG L c s.toNat t.toNat : PowerSeries CohField)⁻¹) = cohH n) ∧
    (∀ j : LandingCoords L, j ∉ outsideCoordSet L → j ≠ .inr (.inr (.inr 1)) →
      c j ∈ letterField (L.μ.width + 1)) ∧
    ∃ c0 ρ : CohField, c0 ∈ letterField (span L.μ.E) ∧ ρ ∈ letterField (span L.μ.E) ∧
      c0 ≠ 0 ∧ c (.inr (.inr (.inr 1))) = c0 * cohLetters (span L.μ.E) + ρ

/-- The coherent coframe at a row of `J` is a coherent coordinate of the rotated profile. -/
theorem cfK_cohH_eq {n : ℕ} (P : Profile n) (j : Fin n) :
    cfK cohH P (P.xi j.succ) = cofaceCcoh P j.rev := by
  rw [cfK_xi_succ]; rfl

section Landing

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℤ}
  (hph : L.μ.IsPhases s t)
include hc hW hph

/-- **The row reader at a private row.** -/
theorem ordinary_private_row_absent (hP : OrdClockPoint L s t) (σ : Fin (landingRows L).card)
    (p : OutsideP L.μ.E L.μ.width)
    (hb1 : (L.μ.width : ℤ) < p.val - L.δ) (hb2 : p.val - L.δ < L.μ.period)
    (h : OutsideConstant L s.toNat t.toNat σ (.inl p)) : p.val - L.δ ∉ betaX L.μ.E := by
  classical
  intro hxX
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, hts, hv1, hvr, hsp, -, -, -, -, -, -, -, -, hhv, hr, hhpos⟩ :=
    ordWords hl hW hc hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  set P := (cellProfile L.μ.E).2 with hPdef
  have hN : (span L.μ.E : ℤ) = P.xi 0 := span_eq_xi_zero hJ
  obtain ⟨c, hG0, hal, hmark, c0, ρ, hc0, hρ, hc0ne, hR⟩ := hP
  have hpa : ∀ n : ℤ, n ≤ (span L.μ.E : ℤ) →
      pointAlphabet c s.toNat t.toNat n = cohH n := pointAlphabet_eq_cohH c hal
  -- the rotated proper matrix at the point
  have hdetK : (jtK (pointAlphabet c s.toNat t.toNat) (properRows P.rotate)
      (properCols P.rotate)).det ≠ 0 := by
    have : jtK (pointAlphabet c s.toNat t.toNat) (properRows P.rotate) (properCols P.rotate) =
        jtG cohH (properRows P.rotate) (properCols P.rotate) := by
      ext i j
      simp only [jtK, jtG, Matrix.of_apply]
      refine hpa _ ?_
      rw [properRows_rotate, hN]
      have := properCols_pos P i.rev
      have := properCols_pos P.rotate j
      omega
    rw [this]
    exact det_jtG_cohH_ne_zero (properRows_strictAnti _) (properCols_strictAnti _)
      (properCols_le_rows _)
  have hcfpt : ∀ x, cfK (pointAlphabet c s.toNat t.toNat) P x = cfK cohH P x := fun x =>
    cfK_congr _ _ P (fun m hm => hpa m (by rw [hN]; exact hm)) x
  -- the row `r + s` and the row `x = p - δ`
  have hrs : L.μ.period + s ∈ betaX L.μ.E := rowSucc_mem_betaX hc hph hW
  obtain ⟨j1, hj1⟩ : ∃ j : Fin (cellProfile L.μ.E).1, P.xi j.succ = p.val - L.δ := by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hxX
    have : i ≠ 0 := by
      rintro rfl
      have : (p.val : ℤ) - L.δ = P.xi 0 := hi.symm
      omega
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 this
    exact ⟨j, hi⟩
  have hBne : cfK (pointAlphabet c s.toNat t.toNat) P (L.μ.period + s) ≠ 0 := by
    rw [hcfpt]
    by_cases htop : L.μ.period + s = P.xi 0
    · rw [htop, cfK_xi_zero]; exact one_ne_zero
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hrs
      have : i ≠ 0 := by rintro rfl; exact htop hi.symm
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 this
      rw [← hi, cfK_cohH_eq]
      exact cofaceGcoh_ne_zero _ _
  obtain ⟨pp, qq, hv, hqev, hrel⟩ := ordinaryValue_rational hc hW hph σ p hb1 hb2 hxX h c hG0
    hdetK hBne
  rw [hcfpt, hcfpt] at hrel
  -- the coframe coordinates
  set a := cfK cohH P (p.val - L.δ) with ha
  set b := cfK cohH P (L.μ.period + s) with hb
  have hbne : b ≠ 0 := by
    have := hBne; rw [hcfpt] at this; exact this
  -- the coordinate `a` lies in `ℚ(h_0, …, h_{r-1})` and in no `ℚ(h_0, …, h_v)`
  have hr1' : (L.μ.period : ℤ) = ((L.μ.period.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  have hj1' : properRows P j1 = p.val - L.δ := hj1
  have haHead := ordinary_cf_head hl hW hc hph j1 (by rw [hj1']; exact hb1) (by rw [hj1']; exact hb2)
  have haeq : a = cofaceCcoh P j1.rev := by rw [ha, ← hj1, cfK_cohH_eq]
  have haMem : a ∈ letterField L.μ.period.toNat := by rw [haeq]; exact haHead.1
  have haNot : a ∉ letterField (L.μ.width + 1) := by
    rw [haeq]
    refine haHead.2 _ ?_
    rw [hj1']; push_cast; omega
  -- the coordinate `b` lies in `ℚ(h_0, …, h_v)`
  have hbMem : b ∈ letterField (L.μ.width + 1) := by
    by_cases htop : L.μ.period + s = P.xi 0
    · rw [hb, htop, cfK_xi_zero]; exact (letterField _).one_mem
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hrs
      have : i ≠ 0 := by rintro rfl; exact htop hi.symm
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 this
      obtain ⟨q, hq, hqc⟩ := ordinary_split_at hl hW hc hph (L.μ.period - 1) (by omega)
        (by omega) hr
      rw [hb, ← hi, cfK_cohH_eq]
      refine cofaceCcoh_mem_of_count P (L.μ.period - 1) q hq hqc j ?_ ?_
      · have : L.μ.period ≤ P.xi j.succ := by rw [hi]; omega
        have h2 : properRows P j = P.xi j.succ := rfl
        omega
      · rw [← hN]; omega
  -- the clock algebra
  set F := letterField (L.μ.width + 1) with hF
  set R1 := c (.inr (.inr (.inr 1))) with hR1
  have hF0 : ∀ r : MvPolynomial (LandingCoords L) ℚ,
      (∀ j ∈ outsideCoordSet L, j ∉ r.vars) → MvPolynomial.aeval c r ∈ clockSubalgebra F R1 :=
    fun r hr => aeval_mem_clock _ R1 c (.inr (.inr (.inr 1))) rfl r (fun j hj =>
      by_cases (p := j = .inr (.inr (.inr 1))) (fun e => Or.inl e) (fun e =>
        Or.inr (hmark j (fun hjo => hr j hjo hj) e)))
  obtain ⟨Pp, hPp, hPe⟩ := hF0 pp (fun j hj => (hv j hj).1)
  obtain ⟨Qp, hQp, hQe⟩ := hF0 qq (fun j hj => (hv j hj).2)
  have hQR : Qp.eval (c0 * cohLetters (span L.μ.E) + ρ) ≠ 0 := by
    rw [← hR, hQe]; exact hqev
  have hxx : -a / b ∈ letterField (span L.μ.E) := by
    refine Subfield.div_mem _ (Subfield.neg_mem _ ?_) ?_
    · refine letterField_mono ?_ haMem
      omega
    · exact letterField_mono (by omega) hbMem
  have hrel' : (-a / b + 0 * (c0 * cohLetters (span L.μ.E) + ρ)) *
      Qp.eval (c0 * cohLetters (span L.μ.E) + ρ) = Pp.eval (c0 * cohLetters (span L.μ.E) + ρ) := by
    rw [← hR, hQe, hPe, zero_mul, add_zero]
    field_simp
    linear_combination hrel
  obtain ⟨hx0, -⟩ := mem_of_clock_affine (m := L.μ.width + 1) (N := span L.μ.E) (by omega) hc0 hc0ne
    hρ hxx ((letterField _).zero_mem) hPp hQp hQR hrel'
  apply haNot
  have : a = -(-a / b) * b := by field_simp
  rw [this]
  exact Subfield.mul_mem _ (Subfield.neg_mem _ hx0) hbMem

end Landing

end SkewRibbonRecognition
