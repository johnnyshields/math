-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/TwoCopyPairProof.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/TwoCopyPairProof.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/TwoCopyPairProof.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.AmplifiedExitCur
import SkewRibbonRecognition.Cofaces.OrdinaryPairSignMulBranch
import SkewRibbonRecognition.Cofaces.OrdinarySecondPoint
import SkewRibbonRecognition.Cofaces.AmpLambdaPoint2Spec
import SkewRibbonRecognition.Cofaces.ZRightData
import SkewRibbonRecognition.Cofaces.TwoCopyActualNorm
import SkewRibbonRecognition.Cofaces.ToepLandingH
import SkewRibbonRecognition.Cofaces.TwoCopyPairHelpers
import SkewRibbonRecognition.Cofaces.FinePointExists
import SkewRibbonRecognition.Cofaces.EmptyToepCoframe
import SkewRibbonRecognition.Cofaces.PhaseSumHomogeneity

/-!
# `ph:ordinary-two-copy`, the `G`-equation

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`:
`OrdinaryTwoCopyPairCur` from the pair-normalizer hypothesis `Φ`
(`OrdinaryPairNormalizerEq`) and the mark-cofactor hypothesis `Ψ` (`OrdinaryMarkCofactorEq`).

The active entry of the first matrix is `-σ` (`ph:ordinary-pair`), the `u²` coefficient of the
numerator response at the amplified point is the active entry times the denominator wave, the
Toeplitz left coframe reads that coefficient as the coframe of the half-turn of `Z` at the column
`2r + v - (i - δ)`, and the right coframe of `Z` at the private column carries the same wave.

* `ordinaryTwoCopyPairCur_of`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewCofactorIndependence
  SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap Matrix

theorem ordinaryTwoCopyPairCur_of
    (hΨ : OrdinaryMarkCofactorEq) : OrdinaryTwoCopyPairCur := by
  classical
  intro n F H χ ψ L s t jk jk' i hb hcur hsh hW hca hph hpair hpriv
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  have hZ : IsConnectedSkew (twoCopy L.μ) := isConnectedSkew_twoCopy hl
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hl hW hca hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  lift s to ℕ using (by omega)
  lift t to ℕ using ht0
  simp only [Int.toNat_natCast] at hsh
  obtain ⟨hcol, hi0, hxi, hiN, hxi', hi'N, ⟨σ', hσ', hGpair, hPpair⟩, hw1, hw2, hw3, hw4,
    hweight⟩ := hpair
  obtain ⟨⟨hir, hgr, -, -⟩, ⟨hδ1, hδ2⟩, -⟩ := hpriv
  set P := (cellProfile L.μ.E).2 with hP
  have hN : (span L.μ.E : ℤ) = P.xi 0 := span_eq_xi_zero hJ
  have hiX : i ∉ betaX L.μ.E := fun h => by
    obtain ⟨x, hx⟩ := Endpoints.mem_betaX_iff.mp h
    exact hxi x hx
  have hgY : properCols P jk ∈ betaY L.μ.E := Endpoints.mem_betaY_iff.mpr ⟨jk.castSucc, rfl⟩
  let p : OutsideP L.μ.E L.μ.width :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hw3, by omega⟩, hiX⟩⟩
  let g : OutsideG L.μ.E L.μ.width :=
    ⟨properCols P jk, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hw4, by omega⟩, hgY⟩⟩
  have hpv : p.val = i := rfl
  have hgv : g.val = properCols P jk := rfl
  have hb1 : (L.μ.width : ℤ) < p.val - L.δ := hδ1
  have hb2 : p.val - L.δ < L.μ.period := hδ2
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hpz : ((p.val.toNat : ℕ) : ℤ) = p.val := Int.toNat_of_nonneg (by omega)
  have hgz : ((g.val.toNat : ℕ) : ℤ) = g.val := Int.toNat_of_nonneg (by omega)
  have hline : (p.val.toNat : ℤ) + g.val.toNat = (s : ℤ) + L.μ.period.toNat + L.δ + t := by
    rw [hrz, hpz, hgz]; omega
  obtain ⟨jc, hjc1, hjc2⟩ := rot_col_fwd hJ jk'
  have hjk' : properCols P.rotate jc = P.xi 0 - (p.val - L.δ) := by
    have e1 : properCols P.rotate jc = properCols P jk + ((L.μ.width : ℤ) - s - t) :=
      hjc1.symm.trans hcol
    omega
  have hxX : p.val - L.δ ∈ betaX L.μ.E := by
    obtain ⟨i0, hi0'⟩ := (cols_rot_prof P (P.xi 0 - (p.val - L.δ))).mp ⟨jc, hjk'⟩
    refine Endpoints.mem_betaX_iff.mpr ⟨i0.succ, ?_⟩
    show P.xi i0.succ = _
    simp only [properRows] at hi0'
    omega
  have hpairE : cofaceG P.rotate jc = (σ' : FractionRing Lambda) * cofaceG P jk :=
    hjc2.symm.trans hGpair
  have hcard : 0 < (landingRows L).card := by
    refine Finset.card_pos.mpr ⟨p.val - L.δ, ?_⟩
    rw [landingRows_eq L]
    unfold nativeRows
    exact Finset.mem_filter.mpr ⟨hxX, hb2⟩
  let σ0 : Fin (landingRows L).card := ⟨0, hcard⟩
  have hsh0 := hsh σ0
  obtain ⟨q, hq, hqcf⟩ := firstMatrix_active_mul_cf_branch hb hcur hW hca hph σ0 hsh0 p g hb1 hb2
    hxX hline jk jc σ' hgv.symm hjk' hpairE
  obtain ⟨-, -, hgt0, -⟩ := fine_point_ordinary (L := L) (s := (s : ℤ)) (t := (t : ℤ)) hca hW hph
  have hσne : (σ' : ℚ) ≠ 0 := by rcases hσ' with rfl | rfl <;> norm_num
  have hq0 : q ≠ 0 := by
    intro h
    have h0 : -(σ' : FractionRing Lambda) * gfullK hΛ (cellProfile L.μ.E).2 t = 0 := by
      rw [← hqcf, h, Rat.cast_zero, zero_mul]
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact hσne (by exact_mod_cast neg_eq_zero.mp h1)
    · exact hgt0 h1
  have hdetP : (jtK hΛ (properRows P) (properCols P)).det ≠ 0 := by
    rw [jtK_hΛ_eq_jtF]
    exact det_jtF_ne_zero (properRows_strictAnti _) (properCols_strictAnti _)
      (fun i => P.zeta_le_xi_succ i)
  have hdetR : (jtK hΛ (properRows P.rotate) (properCols P.rotate)).det ≠ 0 := by
    rw [jtK_hΛ_eq_jtF]
    exact det_jtF_ne_zero (properRows_strictAnti _) (properCols_strictAnti _)
      (fun i => P.rotate.zeta_le_xi_succ i)
  have hsum : (s : ℤ) + t = L.μ.width := by
    have hrel : (q : FractionRing Lambda) * cfK hΛ P (L.μ.period + s) =
        ((-σ' : ℚ) : FractionRing Lambda) * gfullK hΛ P t := by
      push_cast; exact hqcf
    have := weights_eq_of_proportional P hdetP hdetR _ _ q (-σ') (by simpa using hσne) hrel hgt0
    omega
  have hΨ' : markCofactor L.μ.W s 0 = markCofactor L.μ.W L.μ.width t := hΨ L.μ s t hl hca hph hW hsum
  have hnorm := hnorm_of_cofactorEq (L := L) hca hW hph hΨ'
  have hqσ : q = -σ' := by
    rw [hnorm] at hqcf
    have := mul_right_cancel₀ hgt0 hqcf
    exact_mod_cast (by push_cast at this ⊢; exact this : ((q : ℚ) : FractionRing Lambda) = ((-σ' : ℚ) : FractionRing Lambda))
  have hmix : ¬ L.μ.case.IsMixed := by rw [hca]; simp [AttachCase.IsMixed]
  have hM2 : 2 ≤ L.M := by have := L.span_ge; unfold LandingData.M; omega
  have hdetK : ∀ {k : ℕ} {ξ ζ : Fin k → ℤ}, StrictAnti ξ → StrictAnti ζ → (∀ i, ζ i ≤ ξ i) →
      (jtK hΛ ξ ζ).det ≠ 0 := fun {k} {ξ ζ} hξ hζ hle => by
    rw [jtK_hΛ_eq_jtF]; exact det_jtF_ne_zero hξ hζ hle
  obtain ⟨gg, c0, hgsupp, hgeq, -, hG0, hlet, hwave⟩ :=
    lambda_point_amp2_spec hΛ (fun m hm => hΛ_of_neg hm) hdetK hl hca hW hph
  simp only [Int.toNat_natCast] at hG0 hlet
  have h2 := second_response_point hb hcur hW hca hph σ0 hsh0 p g hb2 hline q hq c0 hG0 hlet
  obtain ⟨hh, hhdef⟩ : ∃ hh : ℤ → FractionRing Lambda,
      hh = pointAlphabetW L (ampEmbed L hM2 c0) s t := ⟨_, rfl⟩
  rw [← hhdef] at h2
  have hag : ∀ m, m ≤ 2 * L.μ.period + L.μ.width → hh m = letterOf Endpoints.fracLetters m := by
    intro m hm
    rw [hhdef, pointAlphabetW_ampEmbed_eq hmix hM2 c0 m, ← hΛ_eq_letterOf]
    split_ifs with hm0
    · exact (hΛ_of_neg hm0).symm
    · rw [hlet m.toNat (by omega)]
      congr 1
      omega
  obtain ⟨hN0, hN1, hbm⟩ := toep_left_coframe_landing_h hca hW hph hh hag
  simp only [Int.toNat_natCast] at hN0 hN1 hbm
  have hbO : p.val - L.δ ∈ ordBm L.μ := by
    rw [mem_ordBm]; exact ⟨⟨hb1, hb2⟩, ((mem_betaX_iff_Xw hJ _).mp hxX).2.2⟩
  have e2 := hbm _ hbO
  have hell : ∀ {k : ℕ} (B₀ C₀ : Fin k → ℤ), toepEllH hh L.μ s B₀ C₀ (p.val - L.δ) 2 =
      coeffZ 2 (kindF true hh L.μ.period.toNat s L.δ B₀ C₀ p.val) := fun B₀ C₀ =>
    (coeffZ_kindF_ordinary hh L.μ.period.toNat s L.δ B₀ C₀ p.val (by omega) (by omega)
      (by omega) 2).symm
  rw [hpz] at h2
  rw [hell, h2, hwave g] at e2
  have hgO : properCols P jk ∈ ordCm L.μ := by
    rw [mem_ordCm]; exact ⟨⟨hw4, hgr⟩, ((mem_betaY_iff_Yw hJ _).mp hgY).2.2⟩
  obtain ⟨hz1, hz2⟩ := zRight hl hW hca hph gg hgsupp
    (fun x hx => by simpa only [hΛ_eq_letterOf] using hgeq x hx)
  obtain ⟨jZ, hjZc, hjZg⟩ := hz2 _ hgO
  have hab := twoCopy_normalizers_eq hl hW hca hph hΨ' hz1 hN1
  have hspZ : (span (twoCopy L.μ) : ℤ) = 2 * L.μ.period + L.μ.width := span_twoCopy hl
  have hbZ : p.val - L.δ ∈ betaX (twoCopy L.μ) :=
    (mem_betaX_twoCopy hl hW hca hph _).mpr (Or.inr (Or.inl hbO))
  have hyZ : ∃ j', properCols (cellProfile (SkewGluing.rotate (twoCopy L.μ))).2 j' =
      2 * L.μ.period + L.μ.width - (p.val - L.δ) := by
    have hNZ := span_eq_xi_zero hZ
    obtain ⟨i1, hi1⟩ := (properRows_ex_iff (cellProfile (twoCopy L.μ)).2 (p.val - L.δ)).mpr
      ⟨Endpoints.mem_betaX_iff.mp hbZ, by omega⟩
    exact (cols_rot_cell hZ _).mpr ((cols_rot_prof _ _).mpr ⟨i1, by omega⟩)
  obtain ⟨jZ', hjZ'⟩ := hyZ
  have hmg : mixedGt (SkewGluing.rotate (twoCopy L.μ))
      (2 * L.μ.period + L.μ.width - (p.val - L.δ)) =
        cofaceG (cellProfile (SkewGluing.rotate (twoCopy L.μ))).2 jZ' := by
    rw [mixedGt_eq_P, ← hjZ']; exact mixedGtP_castSucc _ _
  refine ⟨jZ, jZ', σ', hσ', ?_, hjZc, ?_⟩
  · have hgg : gg (((L.μ.period.toNat : ℕ) : ℤ) + (g : ℤ)) =
        gg (L.μ.period + properCols P jk) := by rw [hrz]
    rw [← hmg, e2, hjZg, ← hab, hqσ, hgg]
    push_cast
    ring
  · rw [hjZ']; omega

end SkewRibbonRecognition
