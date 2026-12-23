/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.TwoCopyPairProof
import SkewRibbonRecognition.Cofaces.OrdinaryPairSignMulBranchH
import SkewRibbonRecognition.Cofaces.OrdinarySecondPointH
import SkewRibbonRecognition.Cofaces.AmpLambdaPoint2SpecH
import SkewRibbonRecognition.Cofaces.ZRightEmpty
import SkewRibbonRecognition.Cofaces.EmptyToepLeft
import SkewRibbonRecognition.Cofaces.LandingListFlagsH

/-!
# `ph:ordinary-two-copy`, the `G`-equation at an empty finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`, empty finer:
`EmptyTwoCopyPairCur` at `v = s = t = ε = 0`, where both normalizers are one, so that neither the
pair-normalizer hypothesis nor the mark-cofactor hypothesis is used.

* `empty_image_flags`, `emptyTwoCopyPairCur_of`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewCofactorIndependence
  SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap Matrix

theorem empty_image_flags {μ : MarkedInner} (hl : μ.IsLegal) (hW : μ.W = ∅) {k : ℕ}
    (B₀ C₀ : Fin k → ℤ)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX μ.E ∧ 0 < x ∧ x < μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔ y ∈ betaY μ.E ∧ 0 ≤ y ∧ y < μ.period ∧ y ≠ 0) :
    Finset.univ.image B₀ = ordBm μ ∧ Finset.univ.image C₀ = ordCm μ := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hca, hv0, hph0, hsp, hr1⟩ := empty_words hl hW
  constructor
  · refine Finset.ext fun x => ?_
    rw [hB x, mem_ordBm, mem_betaX_iff_Xw hJ, hsp, hv0]
    simp only [Nat.cast_zero]
    omega
  · refine Finset.ext fun y => ?_
    rw [hC y, mem_ordCm, mem_betaY_iff_Yw hJ, hsp, hv0]
    simp only [Nat.cast_zero]
    omega

theorem emptyTwoCopyPairCur_of : EmptyTwoCopyPairCur := by
  classical
  intro n F H χ ψ L jk jk' i hb hcur hsh hW hjk'0 hine hine' hσ hi0 hj0 hir hjr hrel
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  have hZ : IsConnectedSkew (twoCopy L.μ) := hl.isConnectedSkew_compose row2_connected
  obtain ⟨hca, hv0, hph0, hsp, hr1⟩ := empty_words hl hW
  have hvz : (L.μ.width : ℤ) = 0 := by rw [hv0]; rfl
  have hph : L.μ.HasPhases ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) := Or.inl ⟨hW, rfl, rfl⟩
  have hδ : L.δ = -(L.w : ℤ) := by unfold LandingData.δ; rw [hvz]; ring
  obtain ⟨σ', hσ', hGp, hPp⟩ := hσ
  set P := (cellProfile L.μ.E).2 with hP
  have hN : (span L.μ.E : ℤ) = P.xi 0 := span_eq_xi_zero hJ
  have hiX : i ∉ betaX L.μ.E := fun h => by
    obtain ⟨x, hx⟩ := Endpoints.mem_betaX_iff.mp h
    exact hine x hx
  have hgY : properCols P jk ∈ betaY L.μ.E := Endpoints.mem_betaY_iff.mpr ⟨jk.castSucc, rfl⟩
  let p : OutsideP L.μ.E L.μ.width :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, hiX⟩⟩
  let g : OutsideG L.μ.E L.μ.width :=
    ⟨properCols P jk, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, hgY⟩⟩
  have hpv : p.val = i := rfl
  have hgv : g.val = properCols P jk := rfl
  have hb1 : (L.μ.width : ℤ) < p.val - L.δ := by omega
  have hb2 : p.val - L.δ < L.μ.period := by omega
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hpz : ((p.val.toNat : ℕ) : ℤ) = p.val := Int.toNat_of_nonneg (by omega)
  have hgz : ((g.val.toNat : ℕ) : ℤ) = g.val := Int.toNat_of_nonneg (by omega)
  have hline : (p.val.toNat : ℤ) + g.val.toNat =
      ((0 : ℕ) : ℤ) + L.μ.period.toNat + L.δ + ((0 : ℕ) : ℤ) := by
    rw [hrz, hpz, hgz]; simp only [Nat.cast_zero]; omega
  obtain ⟨jc, hjc1, hjc2⟩ := rot_col_fwd hJ jk'
  have hjk' : properCols P.rotate jc = P.xi 0 - (p.val - L.δ) := by
    have e1 : properCols P.rotate jc = properCols P jk := hjc1.symm.trans hjk'0
    omega
  have hxX : p.val - L.δ ∈ betaX L.μ.E := by
    obtain ⟨i0, hi0'⟩ := (cols_rot_prof P (P.xi 0 - (p.val - L.δ))).mp ⟨jc, hjk'⟩
    refine Endpoints.mem_betaX_iff.mpr ⟨i0.succ, ?_⟩
    show P.xi i0.succ = _
    simp only [properRows] at hi0'
    omega
  have hpairE : cofaceG P.rotate jc = (σ' : FractionRing Lambda) * cofaceG P jk :=
    hjc2.symm.trans hGp
  have hcard : 0 < (landingRows L).card := by
    refine Finset.card_pos.mpr ⟨p.val - L.δ, ?_⟩
    rw [landingRows_eq L]
    unfold nativeRows
    exact Finset.mem_filter.mpr ⟨hxX, hb2⟩
  let σ0 : Fin (landingRows L).card := ⟨0, hcard⟩
  have hsh0 := hsh σ0
  obtain ⟨q, hq, hqcf⟩ := firstMatrix_active_mul_cf_branchH hb hcur hca hph σ0 hsh0 p g hb1 hb2
    hxX hline jk jc σ' hgv.symm hjk' hpairE
  have hcf1 : cfK hΛ P (L.μ.period + ((0 : ℕ) : ℤ)) = 1 := by
    rw [show L.μ.period + ((0 : ℕ) : ℤ) = P.xi 0 by omega, cfK_xi_zero]
  have hgf1 : gfullK hΛ P ((0 : ℕ) : ℤ) = 1 := by
    rw [show ((0 : ℕ) : ℤ) = 0 from rfl, gfullK_zero]
  rw [hcf1, hgf1, mul_one, mul_one] at hqcf
  have hqσ : q = -σ' := by exact_mod_cast hqcf
  have hmix : ¬ L.μ.case.IsMixed := by rw [hca]; simp [AttachCase.IsMixed]
  have hM2 : 2 ≤ L.M := by have := L.span_ge; unfold LandingData.M; omega
  have hdetK : ∀ {k : ℕ} {ξ ζ : Fin k → ℤ}, StrictAnti ξ → StrictAnti ζ → (∀ i, ζ i ≤ ξ i) →
      (jtK hΛ ξ ζ).det ≠ 0 := fun {k} {ξ ζ} hξ hζ hle => by
    rw [jtK_hΛ_eq_jtF]; exact det_jtF_ne_zero hξ hζ hle
  obtain ⟨gg, c0, hgsupp, hgeq, -, hG0, hlet, hwave⟩ :=
    lambda_point_amp2_specH hΛ (fun m hm => hΛ_of_neg hm) hdetK hl hca hph
  simp only [Int.toNat_natCast] at hG0 hlet
  have h2 := second_response_pointH hb hcur hca hph σ0 hsh0 p g hb2 hline q hq c0 hG0 hlet
  obtain ⟨hh, hhdef⟩ : ∃ hh : ℤ → FractionRing Lambda,
      hh = pointAlphabetW L (ampEmbed L hM2 c0) 0 0 := ⟨_, rfl⟩
  rw [← hhdef] at h2
  have hag : ∀ m, m < 2 * L.μ.period → hh m = hΛ m := by
    intro m hm
    rw [hhdef, pointAlphabetW_ampEmbed_eq hmix hM2 c0 m]
    split_ifs with hm0
    · exact (hΛ_of_neg hm0).symm
    · rw [hlet m.toNat (by omega)]
      congr 1
      omega
  obtain ⟨hBi, hCi, hB, hC⟩ := landing_list_flagsH hca hph
  simp only [Int.toNat_natCast] at hBi hCi hB hC
  obtain ⟨hBr, hCr⟩ := empty_image_flags hl hW _ _ hB (by simpa using hC)
  have hbO : p.val - L.δ ∈ ordBm L.μ := by
    rw [mem_ordBm]
    refine ⟨⟨by omega, hb2⟩, ?_⟩
    have := (mem_betaX_iff_Xw hJ _).mp hxX
    exact this.2.2
  have e2 := empty_toep_left_coframe hl hW hh hag _ _ hBi hBr hCr hbO
  have hell : ∀ {k : ℕ} (B₀ C₀ : Fin k → ℤ), toepEllH hh L.μ 0 B₀ C₀ (p.val - L.δ) 2 =
      coeffZ 2 (kindF true hh L.μ.period.toNat ((0 : ℕ) : ℤ) L.δ B₀ C₀ p.val) :=
    fun B₀ C₀ =>
      (coeffZ_kindF_ordinary hh L.μ.period.toNat ((0 : ℕ) : ℤ) L.δ B₀ C₀ p.val (by omega)
        (by omega) (by simp only [Nat.cast_zero]; omega) 2).symm
  rw [hpz] at h2
  rw [hell, h2, hwave g] at e2
  have hgO : properCols P jk ∈ ordCm L.μ := by
    rw [mem_ordCm]
    exact ⟨⟨by omega, hjr⟩, ((mem_betaY_iff_Yw hJ _).mp hgY).2.2⟩
  obtain ⟨hz1, hz2⟩ := zRightE hl hW gg hgsupp hgeq
  obtain ⟨jZ, hjZc, hjZg⟩ := hz2 _ hgO
  have hg0 : gg 0 = 0 := hgsupp 0 (fun hm => by
    have := (ampCols_eq_betaY_twoCopyH hl hca hph 0).mp hm
    exact this.2 rfl)
  have hbZ : p.val - L.δ ∈ betaX (twoCopy L.μ) :=
    (empty_betaX_twoCopy hl hW _).mpr (Or.inl hbO)
  have hspZ : (span (twoCopy L.μ) : ℤ) = 2 * L.μ.period + L.μ.width := by
    unfold twoCopy; rw [MarkedInner.span_compose row2_connected hl, span_row2]
  have hyZ : ∃ j', properCols (cellProfile (SkewGluing.rotate (twoCopy L.μ))).2 j' =
      2 * L.μ.period - (p.val - L.δ) := by
    have hNZ := span_eq_xi_zero hZ
    obtain ⟨i1, hi1⟩ := (properRows_ex_iff (cellProfile (twoCopy L.μ)).2 (p.val - L.δ)).mpr
      ⟨Endpoints.mem_betaX_iff.mp hbZ, by omega⟩
    exact (cols_rot_cell hZ _).mpr ((cols_rot_prof _ _).mpr ⟨i1, by omega⟩)
  obtain ⟨jZ', hjZ'⟩ := hyZ
  have hmg : mixedGt (SkewGluing.rotate (twoCopy L.μ)) (2 * L.μ.period - (p.val - L.δ)) =
      cofaceG (cellProfile (SkewGluing.rotate (twoCopy L.μ))).2 jZ' := by
    rw [mixedGt_eq_P, ← hjZ']; exact mixedGtP_castSucc _ _
  refine ⟨jZ, jZ', σ', hσ', ?_, hjZc, ?_⟩
  · have hgg : gg (((L.μ.period.toNat : ℕ) : ℤ) + (g : ℤ)) =
        gg (L.μ.period + properCols P jk) := by rw [hrz]
    rw [← hmg, e2, hjZg, hg0, hqσ, hgg]
    push_cast
    ring
  · rw [hjZ']; omega

end SkewRibbonRecognition
