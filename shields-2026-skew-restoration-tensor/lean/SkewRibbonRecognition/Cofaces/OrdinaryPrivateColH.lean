-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryPrivateColH.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryPrivateColH.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryPrivateColH.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryClockPointH
import SkewRibbonRecognition.Cofaces.OrdFlagsH
import SkewRibbonRecognition.Cofaces.OrdRowsH
import SkewRibbonRecognition.Cofaces.OrdinaryPrivateRowH
import SkewRibbonRecognition.Cofaces.OrdinaryF1RationalGH
import SkewRibbonRecognition.Cofaces.CofaceDecompProof
import SkewRibbonRecognition.Cofaces.ProfileMem

/-!
# The ordinary column reader at a private column

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-zero`: at an ordinary landing
with a mark-only clock point, an outside-constant response at an available denominator input `g`
with `v < g - δ < r` forces `g - δ` into `Y_J`.  At the point
`θ(c) · Q = P · cf_{r+s}` with `θ = ∑_x cf_x h_{x-d} = Q_{N-d}` (`cofaceDecomp`), `cf_{r+s}` in
`ℚ(h_0, …, h_v)` and `Q_{N-d}` in no such field when `d` is not a column, so the affine clock lemma
gives a contradiction.

* `ordinary_private_col_presentH`, `ordinary_private_col_present_provedH`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison Matrix SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap

section Landing

variable {L : LandingData} (hc : L.μ.case = .a) {s t : ℤ}
  (hph : L.μ.HasPhases s t)
include hc hph

/-- **The column reader at a private column.** -/
theorem ordinary_private_col_presentH (hP : OrdClockPoint L s t) (σ : Fin (landingRows L).card)
    (g : OutsideG L.μ.E L.μ.width)
    (hb1 : (L.μ.width : ℤ) < g.val - L.δ) (hb2 : g.val - L.δ < L.μ.period)
    (h : OutsideConstant L s.toNat t.toNat σ (.inr g)) : g.val - L.δ ∈ betaY L.μ.E := by
  classical
  by_contra hdY
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, hts, hv1, hvr, hsp, -, -, -, -, -, -, -, -, hhv, hr, hhpos⟩ :=
    ordWordsH hl hc hph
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
    cfK_congrH _ _ P (fun m hm => hpa m (by rw [hN]; exact hm)) x
  -- the row `r + s` and the row `x = p - δ`
  have hrs : L.μ.period + s ∈ betaX L.μ.E := rowSucc_mem_betaXH L.legal hc hph
  have hBne : cfK (pointAlphabet c s.toNat t.toNat) P (L.μ.period + s) ≠ 0 := by
    rw [hcfpt]
    by_cases htop : L.μ.period + s = P.xi 0
    · rw [htop, cfK_xi_zero]; exact one_ne_zero
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hrs
      have : i ≠ 0 := by rintro rfl; exact htop hi.symm
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 this
      rw [← hi, cfK_cohH_eqH]
      exact cofaceGcoh_ne_zero _ _
  set d := g.val - L.δ with hd
  have hg1 := hb1
  have hd0 : 0 < d := by omega
  obtain ⟨pp, qq, hv, hqev, hrel⟩ := ordinaryValueG_rationalH hc hph σ g hb1 h c hG0 hdetK hBne
  have hX := mem_betaX_iff_Xw hJ
  have hθ : ordThetaPoint (pointAlphabet c s.toNat t.toNat) P d =
      ∑ x ∈ betaX L.μ.E, cfK cohH P x * cohH (x - d) := by
    unfold ordThetaPoint
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxX : x ∈ betaX L.μ.E := hx
    have := ((hX x).mp hxX).2.1
    rw [hcfpt, hpa _ (by omega)]
  -- the decomposition of the coherent value
  have hsupp : ∀ x, cfK cohH P x ≠ 0 → x ∈ betaX L.μ.E := by
    intro x hx
    by_cases h0 : x = P.xi 0
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, h0.symm⟩
    · by_cases hex : ∃ j : Fin (cellProfile L.μ.E).1, P.xi j.succ = x
      · obtain ⟨j, hj⟩ := hex
        exact Finset.mem_image.mpr ⟨j.succ, Finset.mem_univ _, hj⟩
      · exfalso; apply hx
        unfold cfK; rw [if_neg h0, dif_neg hex]
  have htop : cfK cohH P (span L.μ.E : ℤ) = 1 := by rw [hN]; exact cfK_xi_zero _ _
  have hker : ∀ y ∈ betaY L.μ.E, y ≠ 0 →
      ∑ x ∈ betaX L.μ.E, cfK cohH P x * cohH (x - y) = 0 := by
    intro y hy hy0
    obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hy
    have hk' : k' ≠ Fin.last _ := fun h => hy0 (by rw [h, Profile.zeta_last])
    obtain ⟨k'', rfl⟩ := Fin.exists_castSucc_eq.2 hk'
    exact cfK_relation_detH cohH P (det_jtG_cohH_ne_zero (properRows_strictAnti _)
      (properCols_strictAnti _) (properCols_le_rows _)) k''
  have hdN : d < (span L.μ.E : ℤ) := by omega
  have hdec := cofaceDecomp L.μ.E hJ (fun x => cfK cohH P x) 0 hsupp (by rw [htop]; exact one_ne_zero)
    (zero_mem_betaY _) hker d hd0 hdN
  have hZ : cofaceZ (cellProfile L.μ.E).2 0 d = 0 := by
    unfold cofaceZ
    rw [dif_neg]
    rintro ⟨j, hj⟩
    have := properCols_pos (cellProfile L.μ.E).2 j
    omega
  rw [hZ, mul_zero, add_zero, htop, one_mul] at hdec
  set Q := cofaceQcoh P ((span L.μ.E : ℤ) - d) with hQ
  rw [hθ, hdec] at hrel
  -- the coframe coordinate `b = cf_{r+s}` lies in `ℚ(h_0, …, h_v)`
  rw [hcfpt] at hrel
  set b := cfK cohH P (L.μ.period + s) with hb
  have hbne : b ≠ 0 := by
    have := hBne; rw [hcfpt] at this; exact this
  have hrs' : L.μ.period + s ∈ betaX L.μ.E := hrs
  have hbMem : b ∈ letterField (L.μ.width + 1) := by
    by_cases htop' : L.μ.period + s = P.xi 0
    · rw [hb, htop', cfK_xi_zero]; exact (letterField _).one_mem
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hrs'
      have : i ≠ 0 := by rintro rfl; exact htop' hi.symm
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 this
      obtain ⟨q, hq, hqc⟩ := ordinary_split_atH hl hc hph (L.μ.period - 1) (by omega)
        (by omega) hr
      rw [hb, ← hi, cfK_cohH_eqH]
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
  have hQmem : Q ∈ letterField (span L.μ.E) :=
    cofaceQcoh_mem P (N := span L.μ.E) hN.symm _ (by omega)
  have hxx : Q / b ∈ letterField (span L.μ.E) :=
    Subfield.div_mem _ hQmem (letterField_mono (by omega) hbMem)
  have hrel' : (Q / b + 0 * (c0 * cohLetters (span L.μ.E) + ρ)) *
      Qp.eval (c0 * cohLetters (span L.μ.E) + ρ) = Pp.eval (c0 * cohLetters (span L.μ.E) + ρ) := by
    rw [← hR, hQe, hPe, zero_mul, add_zero]
    field_simp
    linear_combination hrel
  obtain ⟨hx0, -⟩ := mem_of_clock_affine (m := L.μ.width + 1) (N := span L.μ.E) (by omega) hc0 hc0ne
    hρ hxx ((letterField _).zero_mem) hPp hQp hQR hrel'
  have hQF : Q ∈ letterField (L.μ.width + 1) := by
    have : Q = (Q / b) * b := by field_simp
    rw [this]; exact Subfield.mul_mem _ hx0 hbMem
  -- `Q_{N-d}` is not mark-only
  have hnot := cofacePcoh_not_mem_letterField P.rotate ((span L.μ.E : ℤ) - d) (by omega)
    (fun i hi => by
      apply hdY
      rw [Profile.xi_rotate] at hi
      have : P.zeta i.rev = d := by omega
      exact Finset.mem_image.mpr ⟨i.rev, Finset.mem_univ _, this⟩)
    (by rw [Profile.xi_rotate, Fin.rev_zero, Profile.zeta_last]; omega)
    (L := L.μ.width + 1) (by omega)
  exact hnot hQF

end Landing

/-- **The column reader at a private column.** -/
theorem ordinary_private_col_present_provedH {L : LandingData} (hc : L.μ.case = .a)
    {s t : ℤ} (hph : L.μ.HasPhases s t) (σ : Fin (landingRows L).card)
    (g : OutsideG L.μ.E L.μ.width)
    (hb1 : (L.μ.width : ℤ) < g.val - L.δ) (hb2 : g.val - L.δ < L.μ.period)
    (h : OutsideConstant L s.toNat t.toNat σ (.inr g)) : g.val - L.δ ∈ betaY L.μ.E :=
  ordinary_private_col_presentH hc hph (ordClockPointH hc hph) σ g hb1 hb2 h

end SkewRibbonRecognition
