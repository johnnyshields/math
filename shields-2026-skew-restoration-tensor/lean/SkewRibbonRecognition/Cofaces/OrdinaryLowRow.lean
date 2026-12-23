-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryLowRow.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryLowRow.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryLowRow.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryLowCol
import SkewRibbonRecognition.Cofaces.OrdinaryLowRowEval

/-!
# The ordinary row reader at a native row below `r`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-zero`, `ph:zero-matrix`: at an
ordinary landing with the mark-only clock point, an outside-constant response at an available
numerator input `p` with `0 < p - δ < r` forces `p - δ` out of `X_J`.

The response at a row `b ∈ X_J` is the entry `λ_b` of the extended left row, and
`cofaceDecompRow` gives `λ_b = λ_N cf_b - R_1 · corr_b`.  The affine clock lemma puts `λ_N cf_b`
in `ℚ(h_0, …, h_v)`, and `λ_N` is a unit of that field, contradicting
`cofaceCcoh_not_mem_letterField` since `N - b ≥ v + 1`.

* `ordinary_low_row_absent`, `ordinary_low_row_absent_proved`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison Matrix SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap

section Landing

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℤ}
  (hph : L.μ.IsPhases s t)
include hc hW hph

set_option maxHeartbeats 3200000 in
-- the proof assembles a long chain of clock and coframe identities
/-- **The row reader at a native row below `r`.** -/
theorem ordinary_low_row_absent (hP : OrdClockPointG L s t) (σ : Fin (landingRows L).card)
    (p : OutsideP L.μ.E L.μ.width)
    (hb1 : 0 < p.val - L.δ) (hb2 : p.val - L.δ < L.μ.period)
    (h : OutsideConstant L s.toNat t.toNat σ (.inl p)) : p.val - L.δ ∉ betaX L.μ.E := by
  classical
  intro hxX
  have hl : L.μ.IsLegal := L.legal
  have ht : t ∈ betaY L.μ.E := ordinary_t_mem hl hW hc hph
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, hts, hv1, hvr, hsp, -, -, -, -, -, -, -, -, hhv, hr, hhpos⟩ :=
    ordWords hl hW hc hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  set P := (cellProfile L.μ.E).2 with hPdef
  have hN : (span L.μ.E : ℤ) = P.xi 0 := span_eq_xi_zero hJ
  obtain ⟨c, ⟨hG0, hal, hmark, c0, ρ, hc0, hρ, hc0ne, hR⟩, g0, hg0, hrow, hR1g⟩ := hP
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
  have hBne : cfK (pointAlphabet c s.toNat t.toNat) P (L.μ.period + s) ≠ 0 := by
    rw [hcfpt]
    by_cases htop : L.μ.period + s = P.xi 0
    · rw [htop, cfK_xi_zero]; exact one_ne_zero
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hrs
      have : i ≠ 0 := by rintro rfl; exact htop hi.symm
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 this
      rw [← hi, cfK_cohH_eq]
      exact cofaceGcoh_ne_zero _ _
  -- the constant block at the point
  have hBi := landing_listings hc hW hph
  obtain ⟨hBi, hCi, hBB, hCC⟩ := hBi
  have h0pt : (blockZero (pointAlphabet c s.toNat t.toNat)
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t.toNat) (landingRows L).card)).det ≠ 0 := by
    have : blockZero (pointAlphabet c s.toNat t.toNat) (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t.toNat) (landingRows L).card) =
        blockZero cohH (listOf (landingRows L) (landingRows L).card)
          (listOf (landingColsOrd L t.toNat) (landingRows L).card) := by
      ext i j
      simp only [blockZero, Matrix.of_apply]
      refine hpa _ ?_
      obtain ⟨-, -, hbr⟩ := (hBB _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have := ((hCC _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ j))).2.1
      omega
    rw [this]
    exact ordinary_blockZero_det_ne_zero_gen cohH (fun {_ _ _} hξ hζ hle => coh_jtK_det_ne_zero hξ hζ hle)
      hl hW hc hph _ _ hBi hCi hBB hCC
  obtain ⟨pp, qq, hv, hqev, hrel⟩ := ordinaryValueLowP_rational hc hW hph σ p hxX hb1 hb2 h c hG0
    h0pt
  have hneg : ∀ m < 0, pointAlphabet c s.toNat t.toNat m = 0 := fun m hm => by
    unfold pointAlphabet; rw [if_pos hm]
  have hcf0 : cfK (pointAlphabet c s.toNat t.toNat) P ((L.μ.period : ℤ) + s) ≠ 0 := hBne
  set lam := lamE (pointAlphabet c s.toNat t.toNat) L.μ.period.toNat s
    (listOf (landingRows L) (landingRows L).card)
    (listOf (landingColsOrd L t.toNat) (landingRows L).card) with hlam
  have hX := mem_betaX_iff_Xw hJ
  have hXle : ∀ x ∈ betaX L.μ.E, x ≤ (span L.μ.E : ℤ) := fun x hx => ((hX x).mp hx).2.1
  -- conversions to the coherent letters
  have hsupp : ∀ x, lam x ≠ 0 → x ∈ betaX L.μ.E := fun x hx => by
    by_contra hn
    exact hx (ordinary_lam_support hc hW hph _ hneg h0pt hdetK hcf0 x hn)
  have hkerC : ∀ y ∈ betaY L.μ.E, y ≠ t →
      ∑ x ∈ betaX L.μ.E, lam x * cohH (x - y) = 0 := by
    intro y hy hyt
    have := ordinary_lam_kernel hc hW hph _ hneg h0pt hdetK hcf0 hy hyt
    rw [← this]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hy0 := ((mem_betaY_iff_Yw hJ y).mp hy).1
    rw [hpa _ (by have := hXle x hx; omega)]
  have hresid := ordinary_lam_residual hc hW hph _ hneg h0pt hdetK hcf0 g0 (fun x hx hne => by
    have hxA : x ∈ fixedRowsA L.μ s := Finset.mem_erase.mpr ⟨hne, Finset.mem_union_left _ hx⟩
    have := hrow x hxA
    have hxN := hXle x hx
    have e1 : pointAlphabet c s.toNat t.toNat (x - t) = cohH (x - t) := hpa _ (by omega)
    rw [e1]
    rw [← this]
    congr 1
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [hpa _ (by have := fixedColsA_nonneg hl hW hc hph y hy; omega)])
  have hresidC : ∑ x ∈ betaX L.μ.E, lam x * cohH (x - t) =
      -(c (.inr (.inr (.inr 1)))) := by
    have e : ∑ x ∈ betaX L.μ.E, lam x * cohH (x - t) =
        ∑ x ∈ betaX L.μ.E, lam x * pointAlphabet c s.toNat t.toNat (x - t) :=
      Finset.sum_congr rfl fun x hx => by
        rw [hpa _ (by have := hXle x hx; omega)]
    rw [e, hresid, hR1g]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun y hy => ?_
      rw [hpa _ (by have := fixedColsA_nonneg hl hW hc hph y hy; omega)]
    · rw [hpa _ (by omega)]
  have hsumX : ∀ f : ℤ → CohField, ∑ x ∈ betaX L.μ.E, f x = ∑ i, f (P.xi i) := fun f =>
    Finset.sum_image fun i _ j _ h => P.xi_strictAnti.injective h
  have hker : ∀ j' : Fin (cellProfile L.μ.E).1, properCols P j' ≠ t →
      ∑ i : Fin ((cellProfile L.μ.E).1 + 1), lam (P.xi i) * cohH (P.xi i - properCols P j') = 0 := by
    intro j' hj'
    have := hkerC _ (Finset.mem_image.mpr ⟨j'.castSucc, Finset.mem_univ _, rfl⟩) hj'
    exact (hsumX (fun x => lam x * cohH (x - properCols P j'))).symm.trans this
  have hres' : ∑ i : Fin ((cellProfile L.μ.E).1 + 1), lam (P.xi i) * cohH (P.xi i - t) =
      -(c (.inr (.inr (.inr 1)))) :=
    (hsumX (fun x => lam x * cohH (x - t))).symm.trans hresidC
  obtain ⟨j, hj⟩ : ∃ j : Fin (cellProfile L.μ.E).1, properRows P j = p.val - L.δ := by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hxX
    have : i ≠ 0 := by
      rintro rfl
      have : (p.val : ℤ) - L.δ = P.xi 0 := hi.symm
      omega
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 this
    exact ⟨j, hi⟩
  have hdec := cofaceDecompRow P lam t hker j
  rw [hres', hj] at hdec
  have hcfb : cfK cohH P (p.val - L.δ) = cofaceCcoh P j.rev := by
    rw [← hj]; exact cfK_cohH_eq P j
  rw [hcfb] at hdec
  have hbN : (span L.μ.E : ℤ) = L.μ.period + L.μ.width := by omega
  have hbne : cfK cohH P ((L.μ.period : ℤ) + s) ≠ 0 := by
    have := hBne; rw [hcfpt] at this; exact this
  have hlamN : lam ((span L.μ.E : ℤ)) = -1 / cfK cohH P ((L.μ.period : ℤ) + s) := by
    have := ordinary_lam_top hc hW hph _ hneg h0pt hdetK hcf0
    rw [hcfpt] at this
    rw [hbN]; exact this
  have hlamN0 : lam ((span L.μ.E : ℤ)) ≠ 0 := by
    rw [hlamN]; exact div_ne_zero (by norm_num) hbne
  rw [← hN] at hdec
  -- memberships
  have hrs' : L.μ.period + s ∈ betaX L.μ.E := hrs
  have hbMem : cfK cohH P ((L.μ.period : ℤ) + s) ∈ letterField (L.μ.width + 1) := by
    by_cases htop' : L.μ.period + s = P.xi 0
    · rw [htop', cfK_xi_zero]; exact (letterField _).one_mem
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hrs'
      have : i ≠ 0 := by rintro rfl; exact htop' hi.symm
      obtain ⟨j2, rfl⟩ := Fin.exists_succ_eq.2 this
      obtain ⟨q, hq, hqc⟩ := ordinary_split_at hl hW hc hph (L.μ.period - 1) (by omega)
        (by omega) hr
      rw [← hi, cfK_cohH_eq]
      refine cofaceCcoh_mem_of_count P (L.μ.period - 1) q hq hqc j2 ?_ ?_
      · have : L.μ.period ≤ P.xi j2.succ := by rw [hi]; omega
        have h2 : properRows P j2 = P.xi j2.succ := rfl
        omega
      · rw [← hN]; omega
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
  have hNP : P.xi 0 = ((span L.μ.E : ℕ) : ℤ) := hN.symm
  have hcbN : cofaceCcoh P j.rev ∈ letterField (span L.μ.E) := cofaceCcoh_mem_top P hNP j.rev
  have hZN : cofaceCorr P t j ∈ letterField (span L.μ.E) := cofaceCorr_mem P hNP t j
  have hlamNmem : lam (span L.μ.E : ℤ) ∈ letterField (span L.μ.E) := by
    rw [hlamN]
    exact Subfield.div_mem _ (Subfield.neg_mem _ (Subfield.one_mem _))
      (letterField_mono (by omega) hbMem)
  have hlamF : lam (span L.μ.E : ℤ) ∈ letterField (L.μ.width + 1) := by
    rw [hlamN]
    exact Subfield.div_mem _ (Subfield.neg_mem _ (Subfield.one_mem _)) hbMem
  have hxN : lam (span L.μ.E : ℤ) * cofaceCcoh P j.rev ∈ letterField (span L.μ.E) :=
    Subfield.mul_mem _ hlamNmem hcbN
  have hzN : -cofaceCorr P t j ∈ letterField (span L.μ.E) := Subfield.neg_mem _ hZN
  have hrel' : (lam (span L.μ.E : ℤ) * cofaceCcoh P j.rev +
      (-cofaceCorr P t j) * (c0 * cohLetters (span L.μ.E) + ρ)) *
      Qp.eval (c0 * cohLetters (span L.μ.E) + ρ) = Pp.eval (c0 * cohLetters (span L.μ.E) + ρ) := by
    rw [← hR, hQe, hPe, ← hrel, hdec]
    ring
  obtain ⟨hx0, -⟩ := mem_of_clock_affine (m := L.μ.width + 1) (N := span L.μ.E) (by omega) hc0 hc0ne
    hρ hxN hzN hPp hQp hQR hrel'
  have hcbF : cofaceCcoh P j.rev ∈ letterField (L.μ.width + 1) := by
    have : cofaceCcoh P j.rev = (lam (span L.μ.E : ℤ) * cofaceCcoh P j.rev) /
        lam (span L.μ.E : ℤ) := by field_simp
    rw [this]; exact Subfield.div_mem _ hx0 hlamF
  refine cofaceCcoh_not_mem_letterField P j.rev (L := L.μ.width + 1) ?_ hcbF
  rw [properCols_rotate, Fin.rev_rev, hj, ← hN]
  omega

end Landing

/-- **The row reader at a native row below `r`.** -/
theorem ordinary_low_row_absent_proved {L : LandingData} (hc : L.μ.case = .a)
    (hW : L.μ.W.Nonempty) {s t : ℤ} (hph : L.μ.IsPhases s t) (σ : Fin (landingRows L).card)
    (p : OutsideP L.μ.E L.μ.width)
    (hb1 : 0 < p.val - L.δ) (hb2 : p.val - L.δ < L.μ.period)
    (h : OutsideConstant L s.toNat t.toNat σ (.inl p)) : p.val - L.δ ∉ betaX L.μ.E :=
  ordinary_low_row_absent hc hW hph (ordClockPointG hc hW hph) σ p hb1 hb2 h

end SkewRibbonRecognition
