/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/TwoMarkPairTwoFrames.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairExact
import SkewRestorationClock.Compensation.Comp2Caps
import SkewRestorationClock.Operators.StarDuality

/-!
# Two-mark `eq:two-frames` comparison of paired sums

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`eq:two-frames`) and «The nonspanning reference on a free pair» (`lem:native-pair`, proof):
"The paired sum of the two-sided matrices on the free pair agrees with the corresponding native sum
off \((0, w)\)."

In the two-mark setting the source and mate have distinct inner marks, so their first window blocks
need not coincide.  Instead, Schur equality gives common initial sums (`hsum_of_profiles'`) and
common \(G = U^- U^+\) through degree \(w\) (`common_G_of_schur_eq`), hence a common Gram matrix
and functional \(\rho\) on degree \(\le w\).  Applying `two_frames` to a neutral projection
\(A, B = A^*\) of the mate's cap table and the source head projections \(A', B'\) yields
\(A + B - A' - B' = \alpha E_0\); right-multiplying by \(M_{1/W}\) converts \(E_0\) into the
corner unit \(E_{0w}\) (`cornerUnit_mul_mulMat`) and yields `paired_sum_cross_twoMark` without
assuming `WindowsAgree p PF.cells PH.cells`.

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction
  SkewRestorationClock.Ribbon SkewGluing

section TwoFramesAlgebra

/-- **The corner unit times \(M_W\) is \(E_0(W)\).** -/
theorem cornerUnit_mul_mulMat (w : ℕ) (W : PhysicalCoframeField⟦X⟧) :
    cornerUnit w * mulMat w W = E0 w W := by
  ext i j
  rw [cornerUnit, Matrix.mul_apply, E0, Matrix.vecMulVec_apply, e0, rhoRow]
  by_cases hi : i = 0
  · subst hi
    rw [Finset.sum_eq_single (Fin.last w)]
    · have hj : (j : ℕ) ≤ w := Nat.lt_succ_iff.mp j.2
      simp [Matrix.single_apply, mulMat_apply, hj]
    · intro k _ hk
      simp [Matrix.single_apply, Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero]
    · simp [Pi.single_apply, hi]
    · intro k _
      simp [Matrix.single_apply, Ne.symm hi]

/-- **The adjoint of `projOpOf L H U` with respect to \(W = H U U'\) is `projOpOf (antiT L) H U'`.** -/
theorem adj_projOpOf {K : Type*} [Field K] {w : ℕ} {H U U' : K⟦X⟧}
    (hH : constantCoeff H ≠ 0) (hU : constantCoeff U ≠ 0) (hU' : constantCoeff U' ≠ 0)
    (L : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    adj (gram w (H * U * U')) (projOpOf L H U) = projOpOf (antiT L) H U' := by
  set W : K⟦X⟧ := H * U * U' with hWdef
  have hW : constantCoeff W ≠ 0 := by
    rw [hWdef, map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero hH hU) hU'
  have hGu := isUnit_det_gram (w := w) hW
  unfold projOpOf
  rw [adj_mul hGu, adj_mul hGu, adj_mulMat hGu, adj_mulMat hGu, adj_eq_antiT hW]
  have hHU : constantCoeff (H * U) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hH hU
  have s1 : H * U * W⁻¹ = U'⁻¹ := by
    rw [hWdef, PowerSeries.mul_inv_rev, mul_left_comm, PowerSeries.mul_inv_cancel _ hHU, mul_one]
  have s2 : W * U⁻¹ = H * U' := by
    rw [hWdef, mul_assoc H U U', mul_comm U U', ← mul_assoc, mul_assoc,
      PowerSeries.mul_inv_cancel _ hU, mul_one]
  have e3 : mulMat w (H * U) * (mulMat w W⁻¹ * antiT L * mulMat w W * mulMat w U⁻¹) =
      (mulMat w (H * U) * mulMat w W⁻¹) * antiT L * (mulMat w W * mulMat w U⁻¹) := by
    simp only [Matrix.mul_assoc]
  rw [e3, ← mulMat_mul, ← mulMat_mul, s1, s2]

/-- **A gauge-column rank-one difference leaves `projOpOf` unchanged off the first row.** -/
theorem projOpOf_off_first_row_eq {K : Type*} [Field K] {w : ℕ} {H U : K⟦X⟧}
    (hU : constantCoeff U ≠ 0) {LA LB : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    {g : Fin (w + 1) → K} (h : LB = LA + Matrix.vecMulVec (coeffVec w U) g) :
    ∀ i j, i ≠ 0 → projOpOf LB H U i j = projOpOf LA H U i j := by
  have hdiff : projOpOf LB H U - projOpOf LA H U =
      Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) (g ᵥ* mulMat w (H * U)) := by
    unfold projOpOf
    rw [← Matrix.sub_mul, ← Matrix.mul_sub,
      show LB - LA = Matrix.vecMulVec (coeffVec w U) g from sub_eq_iff_eq_add'.mpr h,
      Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, mulMat_mulVec,
      PowerSeries.inv_mul_cancel _ hU]
  intro i j hi
  have hij := congrFun (congrFun hdiff i) j
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply] at hij
  have hc0 : coeffVec w (1 : K⟦X⟧) i = 0 := by
    simp only [coeffVec_apply, PowerSeries.coeff_one, Fin.val_eq_zero_iff, ite_eq_right_iff]
    intro h0
    exact absurd h0 hi
  rw [hc0, zero_mul] at hij
  exact sub_eq_zero.mp hij

/-- **A gauge-column difference in the turned reading gives terminal agreement on \(R_0\).** -/
theorem projOpOf_ker_eq_adj {K : Type*} [Field K] {w : ℕ} {H U U' : K⟦X⟧}
    (hH : constantCoeff H ≠ 0) (hU : constantCoeff U ≠ 0) (hU' : constantCoeff U' ≠ 0)
    {LA' LB : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {g' : Fin (w + 1) → K}
    (h : antiT LB = LA' + Matrix.vecMulVec (coeffVec w U') g')
    (x : Fin (w + 1) → K) (hx : rhoRow w (H * U * U') ⬝ᵥ x = 0) :
    projOpOf LB H U *ᵥ x = adj (gram w (H * U * U')) (projOpOf LA' H U') *ᵥ x := by
  set W : K⟦X⟧ := H * U * U' with hWdef
  have hW : constantCoeff W ≠ 0 := by
    rw [hWdef, map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero hH hU) hU'
  have hGu := isUnit_det_gram (w := w) hW
  have hs := gram_symm (w := w) W
  have hoff : ∀ i j, i ≠ 0 → (projOpOf (antiT LB) H U' - projOpOf LA' H U') i j = 0 := by
    intro i j hi
    simp only [Matrix.sub_apply, projOpOf_off_first_row_eq hU' h i j hi, sub_self]
  have hkill := adj_first_row_kills W _ hoff x hx
  rw [adj_sub, Matrix.sub_mulVec, sub_eq_zero] at hkill
  rw [← adj_projOpOf hH hU hU' LB, adj_adj hGu hs] at hkill
  exact hkill

/-- **Common \(G = U_2 U_1\) through degree \(w\) gives common \(W = H U_1 U_2\) through
degree \(w\).** -/
theorem coeff_W_eq_of_common_G {K : Type*} [CommRing K] {w : ℕ} (H : K⟦X⟧)
    {U1 U2 V1 V2 : K⟦X⟧} (hG : ∀ j ≤ w, coeff j (U2 * U1) = coeff j (V2 * V1)) :
    ∀ j ≤ w, coeff j (H * U1 * U2) = coeff j (H * V1 * V2) := by
  intro j hj
  rw [show H * U1 * U2 = H * (U2 * U1) by ring, show H * V1 * V2 = H * (V2 * V1) by ring,
    PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxj := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [hG x.2 (by omega)]

/-- **Equal \(W\) through degree \(w\) gives equal Gram matrices.** -/
theorem gram_eq_of_common_G {K : Type*} [Field K] {w : ℕ} {W W' : K⟦X⟧}
    (h : ∀ j ≤ w, coeff j W = coeff j W') : gram w W = gram w W' := by
  ext i j
  simp only [gram, Matrix.of_apply]
  split_ifs with hij
  · exact h _ (by omega)
  · rfl

/-- **Equal \(W\) through degree \(w\) gives equal functionals \(\rho\).** -/
theorem rhoRow_eq_of_common_G {K : Type*} [Field K] {w : ℕ} {W W' : K⟦X⟧}
    (h : ∀ j ≤ w, coeff j W = coeff j W') : rhoRow w W = rhoRow w W' := by
  funext j
  exact h _ (by omega)

/-- **Right-multiplying `projOpOf` by \(M_{1/(H U U')}\) recovers `kBlock`.** -/
theorem projOpOf_mul_mulMat_inv_eq_kBlock {w : ℕ} {U U' : PhysicalCoframeField⟦X⟧}
    (hU : constantCoeff U ≠ 0)
    (L : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField) :
    projOpOf L jtSeries U * mulMat w (jtSeries * U * U')⁻¹ = kBlock w U U' L := by
  have hH : constantCoeff (jtSeries : PhysicalCoframeField⟦X⟧) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hHU : constantCoeff (jtSeries * U) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hH hU
  have e : jtSeries * U * (jtSeries * U * U')⁻¹ = U'⁻¹ := by
    rw [PowerSeries.mul_inv_rev, mul_left_comm, PowerSeries.mul_inv_cancel _ hHU, mul_one]
  unfold projOpOf kBlock
  rw [Matrix.mul_assoc _ _ (mulMat w _), ← mulMat_mul, e]

end TwoFramesAlgebra

section PairedSumCross

/-- **Two-mark `paired_sum_cross`**: the paired sum of the two readings of the mate at the window
\([a, a + w]\) equals that of any neutral choice \(Z\) of the mate's cap table and its turn
`antiT Z`, up to a multiple of the corner unit `cornerUnit w`.

Unlike `paired_sum_cross`, this proof uses `two_frames` (`eq:two-frames`) together with
`hsum_of_profiles'` and `common_G_of_schur_eq`, and requires no agreement between the first window
blocks of `PF` and `PH`. -/
theorem paired_sum_cross_twoMark {n n' : ℕ} (PF : Profile n) (PH : Profile n')
    (hm : Prof.span PH = Prof.span PF) (hS : PF.schur = PH.schur) (hw0 : 0 < Prof.span PF)
    {a a' w : ℕ} (ha : a + (w + 1) + a' = Prof.span PF + 1)
    (cF : IsCut (Prof.properPaddedInverse PF) a)
    (cF' : IsCut (Prof.properPaddedInverse PF) (a + (w + 1)))
    (c0 : IsCut (Prof.properPaddedInverse PF) (w + 1))
    (cFa : IsCut (antiT (Prof.properPaddedInverse PF)) a)
    (cFa' : IsCut (antiT (Prof.properPaddedInverse PF)) (a + (w + 1)))
    (c0a : IsCut (antiT (Prof.properPaddedInverse PF)) (w + 1))
    (cH : IsCut (Prof.properPaddedInverse PH) a)
    (cH' : IsCut (Prof.properPaddedInverse PH) (a + (w + 1)))
    (c0H : IsCut (Prof.properPaddedInverse PH) (w + 1))
    (cHa : IsCut (antiT (Prof.properPaddedInverse PH)) a)
    (cHa' : IsCut (antiT (Prof.properPaddedInverse PH)) (a + (w + 1)))
    (c0Ha : IsCut (antiT (Prof.properPaddedInverse PH)) (w + 1))
    (hIp : Incl w a (by omega) (by omega) (properBoardPair PF).C (properBoardPair PF).I)
    (hIp' : Incl w a' (by omega) (by omega) (properBoardPair PF).C (properBoardPair PF).I)
    (hIm : Incl w a (by omega) (by omega) (properBoardPair PF).turn.C (properBoardPair PF).turn.I)
    (hIm' : Incl w a' (by omega) (by omega) (properBoardPair PF).turn.C
      (properBoardPair PF).turn.I)
    {CA IA CJ IJ : Finset (Fin (w + 1))}
    (hCA : ∀ k : Fin (w + 1), k ∈ CA ↔
      (⟨k, by omega⟩ : Fin (Prof.span PH + 1)) ∈ (properBoardPair PH).C)
    (hIA : ∀ k : Fin (w + 1), k ∈ IA ↔
      (⟨k, by omega⟩ : Fin (Prof.span PH + 1)) ∈ (properBoardPair PH).I)
    (hCJ : ∀ k : Fin (w + 1), k ∈ CJ ↔
      (⟨k, by omega⟩ : Fin (Prof.span PH + 1)) ∈ (properBoardPair PH).turn.C)
    (hIJ : ∀ k : Fin (w + 1), k ∈ IJ ↔
      (⟨k, by omega⟩ : Fin (Prof.span PH + 1)) ∈ (properBoardPair PH).turn.I)
    {cs : SkewGluing.AttachCase} {s t : ℕ} {R Cb : Finset ℕ} (hbase : IsBase cs s t R Cb)
    (hI : slotHead cs s t R Cb 0 1 = (IA.image Fin.val, insert 0 (CA.image Fin.val)))
    (hT : slotHead cs s t R Cb 1 0 =
      turnFlags w (IJ.image Fin.val, insert 0 (CJ.image Fin.val)))
    {x : ℤ} (hx : x = 0 ∨ x = 1)
    {Z : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField} {CZ IZ : Finset (Fin (w + 1))}
    (hZ : IsPaddedInverse (mulMat w jtSeries) Z CZ IZ)
    (hflZ : (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t R Cb x x) :
    ∃ c : PhysicalCoframeField,
      kBlock w (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          (blk (Prof.properPaddedInverse PH) a a (w + 1)) +
        kBlock w (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          (blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1)) =
      kBlock w (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries) Z +
        kBlock w (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) (antiT Z) +
        c • cornerUnit w := by
  classical
  have hwF : a + (w + 1) ≤ Prof.span PF + 1 := by omega
  have hwF' : a' + (w + 1) ≤ Prof.span PF + 1 := by omega
  have hwH : a + (w + 1) ≤ Prof.span PH + 1 := by omega
  have hw1F : 0 + (w + 1) ≤ Prof.span PF + 1 := by omega
  have hw1H : 0 + (w + 1) ≤ Prof.span PH + 1 := by omega
  have hH_const : constantCoeff (jtSeries : PhysicalCoframeField⟦X⟧) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  set LF := Prof.properPaddedInverse PF
  set LH := Prof.properPaddedInverse PH
  set UF1 := unitU (Prof.span PF) LF jtSeries
  set UF2 := unitU (Prof.span PF) (antiT LF) jtSeries
  set UH1 := unitU (Prof.span PH) LH jtSeries
  set UH2 := unitU (Prof.span PH) (antiT LH) jtSeries
  have hUF1 : constantCoeff UF1 ≠ 0 := by
    rw [unitU_const (properBoardPair PF).hL (properBoardPair PF).h0]; exact one_ne_zero
  have hUF2 : constantCoeff UF2 ≠ 0 := by
    rw [unitU_const (properBoardPair PF).turn.hL (properBoardPair PF).turn.h0]; exact one_ne_zero
  have hUH1 : constantCoeff UH1 ≠ 0 := by
    rw [unitU_const (properBoardPair PH).hL (properBoardPair PH).h0]; exact one_ne_zero
  have hUH2 : constantCoeff UH2 ≠ 0 := by
    rw [unitU_const (properBoardPair PH).turn.hL (properBoardPair PH).turn.h0]; exact one_ne_zero
  set WH : PhysicalCoframeField⟦X⟧ := jtSeries * UH1 * UH2
  set WF : PhysicalCoframeField⟦X⟧ := jtSeries * UF1 * UF2
  have hWH : constantCoeff WH ≠ 0 := by
    simp only [WH, map_mul]; exact mul_ne_zero (mul_ne_zero hH_const hUH1) hUH2
  have hG : ∀ j ≤ w, coeff j (UH2 * UH1) = coeff j (UF2 * UF1) := fun j hj =>
    common_G_of_schur_eq PF PH hm hS hw0 j (by omega)
  have hW_eq : ∀ j ≤ w, coeff j WH = coeff j WF := coeff_W_eq_of_common_G jtSeries hG
  have hgram : gram w WH = gram w WF := gram_eq_of_common_G hW_eq
  have hrho : rhoRow w WH = rhoRow w WF := rhoRow_eq_of_common_G hW_eq
  -- the eight projection blocks for `two_frames`
  set I := blk (projOp (Prof.span PH) LH jtSeries) 0 0 (w + 1)
  set J := blk (projOp (Prof.span PH) (antiT LH) jtSeries) 0 0 (w + 1)
  set I' := blk (projOp (Prof.span PF) LF jtSeries) 0 0 (w + 1)
  set J' := blk (projOp (Prof.span PF) (antiT LF) jtSeries) 0 0 (w + 1)
  set A := projOpOf Z jtSeries UH1
  set B := projOpOf (antiT Z) jtSeries UH2
  set A' := blk (projOp (Prof.span PF) LF jtSeries) a a (w + 1)
  set B' := blk (projOp (Prof.span PF) (antiT LF) jtSeries) a a (w + 1)
  have hI_eq : I = projOpOf (blk LH 0 0 (w + 1)) jtSeries UH1 :=
    blk_projOpOf LH jtSeries UH1 hw1H (isCut_zero LH) (by rwa [zero_add])
  have hJ_eq : J = projOpOf (blk (antiT LH) 0 0 (w + 1)) jtSeries UH2 :=
    blk_projOpOf (antiT LH) jtSeries UH2 hw1H (isCut_zero (antiT LH)) (by rwa [zero_add])
  have hI'_eq : I' = projOpOf (blk LF 0 0 (w + 1)) jtSeries UF1 :=
    blk_projOpOf LF jtSeries UF1 hw1F (isCut_zero LF) (by rwa [zero_add])
  have hJ'_eq : J' = projOpOf (blk (antiT LF) 0 0 (w + 1)) jtSeries UF2 :=
    blk_projOpOf (antiT LF) jtSeries UF2 hw1F (isCut_zero (antiT LF)) (by rwa [zero_add])
  have hA'_eq : A' = projOpOf (blk LF a a (w + 1)) jtSeries UF1 :=
    blk_projOpOf LF jtSeries UF1 hwF cF cF'
  have hB'_eq : B' = projOpOf (blk (antiT LF) a a (w + 1)) jtSeries UF2 :=
    blk_projOpOf (antiT LF) jtSeries UF2 hwF cFa cFa'
  have hsum0 : I + J = I' + J' := by
    have h := hsum_of_profiles' PF PH hm hS hw0 0 (w + 1)
    rw [blk_projOp_properCast PH _ hm, blk_projOp_antiT_properCast PH _ hm] at h
    exact h.symm
  -- neutral decomposition on the mate
  obtain ⟨n1, n2, n3, n4⟩ := neutral_nesting hbase hI hT hx hflZ
  have eIA := winSel_zero_eq_of_iff hw1H hIA
  have eCA := winSel_zero_eq_of_iff hw1H hCA
  have eIJ := winSel_zero_eq_of_iff hw1H hIJ
  have eCJ := winSel_zero_eq_of_iff hw1H hCJ
  obtain ⟨⟨h, hZd⟩, ⟨h', hZtd⟩⟩ := neutral_decomp (properBoardPair PH) (properBoardPair PH).turn
    hw1H hw1H c0H c0Ha hZ (by rw [eIA]; exact n1) (by rw [eCA]; exact n2)
    (by rw [eIJ]; exact n3) (by rw [eCJ]; exact n4)
  -- source inclusions at the window and its reflection
  have cLa' : IsCut LF a' := isCut_of_antiT _ (by omega) (by omega) cFa'
  have cLa'' : IsCut LF (a' + (w + 1)) := isCut_of_antiT _ (by omega) (by omega) cFa
  have cTa' : IsCut (antiT LF) a' := isCut_antiT_of' _ (by omega) (by omega) cF'
  have cTa'' : IsCut (antiT LF) (a' + (w + 1)) := isCut_antiT_of' _ (by omega) (by omega) cF
  obtain ⟨g1, hg1⟩ := window_diff_of_incl (properBoardPair PF).hL (properBoardPair PF).h0 hw1F hwF
    c0 cF cF' hIp
  obtain ⟨g4, hg4⟩ := window_diff_of_incl (properBoardPair PF).hL (properBoardPair PF).h0 hw1F hwF'
    c0 cLa' cLa'' hIp'
  obtain ⟨g3, hg3⟩ := window_diff_of_incl (properBoardPair PF).turn.hL
    (properBoardPair PF).turn.h0 hw1F hwF c0a cFa cFa' hIm
  obtain ⟨g2, hg2⟩ := window_diff_of_incl (properBoardPair PF).turn.hL
    (properBoardPair PF).turn.h0 hw1F hwF' c0a cTa' cTa'' hIm'
  have hb1 := blk_antiT LF (ℓ := w + 1) ha
  have hb2 := blk_antiT (antiT LF) (ℓ := w + 1) ha
  rw [antiT_antiT] at hb2
  have hF1t : antiT (blk LF a a (w + 1)) =
      blk (antiT LF) 0 0 (w + 1) + Matrix.vecMulVec (coeffVec w UF2) g2 := by
    rw [← hb1]; exact hg2
  have hF2t : antiT (blk (antiT LF) a a (w + 1)) =
      blk LF 0 0 (w + 1) + Matrix.vecMulVec (coeffVec w UF1) g4 := by
    rw [← hb2]; exact hg4
  -- off-first-row agreements
  have hA : ∀ i j, i ≠ 0 → A i j = I i j := by
    rw [hI_eq]; exact projOpOf_off_first_row_eq hUH1 hZd
  have hB : ∀ i j, i ≠ 0 → B i j = J i j := by
    rw [hJ_eq]; exact projOpOf_off_first_row_eq hUH2 hZtd
  have hA' : ∀ i j, i ≠ 0 → A' i j = I' i j := by
    rw [hA'_eq, hI'_eq]; exact projOpOf_off_first_row_eq hUF1 hg1
  have hB' : ∀ i j, i ≠ 0 → B' i j = J' i j := by
    rw [hB'_eq, hJ'_eq]; exact projOpOf_off_first_row_eq hUF2 hg3
  -- terminal agreements on R_0
  have hWHc : jtSeries * UH2 * UH1 = WH := by simp only [WH]; ring
  have hWFc : jtSeries * UF2 * UF1 = WF := by simp only [WF]; ring
  have tA : ∀ x, rhoRow w WH ⬝ᵥ x = 0 → A *ᵥ x = adj (gram w WH) J *ᵥ x := by
    intro x hx; rw [hJ_eq]; exact projOpOf_ker_eq_adj hH_const hUH1 hUH2 hZtd x hx
  have tB : ∀ x, rhoRow w WH ⬝ᵥ x = 0 → B *ᵥ x = adj (gram w WH) I *ᵥ x := by
    intro x hx; rw [hI_eq, ← hWHc]
    exact projOpOf_ker_eq_adj hH_const hUH2 hUH1 (by rw [antiT_antiT]; exact hZd) x
      (by rwa [hWHc])
  have tA' : ∀ x, rhoRow w WH ⬝ᵥ x = 0 → A' *ᵥ x = adj (gram w WH) J' *ᵥ x := by
    intro x hx; rw [hA'_eq, hJ'_eq, hgram]
    exact projOpOf_ker_eq_adj hH_const hUF1 hUF2 hF1t x (by rwa [← hrho])
  have tB' : ∀ x, rhoRow w WH ⬝ᵥ x = 0 → B' *ᵥ x = adj (gram w WH) I' *ᵥ x := by
    intro x hx; rw [hB'_eq, hI'_eq, hgram, ← hWFc]
    exact projOpOf_ker_eq_adj hH_const hUF2 hUF1 hF2t x (by rwa [hWFc, ← hrho])
  -- apply `eq:two-frames` and combine with the paired sum at `a`
  obtain ⟨α, hα⟩ := two_frames hWH A B A' B' I J I' J' hsum0 hA hB hA' hB' tA tB tA' tB'
  have hsuma : A' + B' =
      projOpOf (blk LH a a (w + 1)) jtSeries UH1 +
        projOpOf (blk (antiT LH) a a (w + 1)) jtSeries UH2 := by
    have h := hsum_of_profiles' PF PH hm hS hw0 a (w + 1)
    rw [blk_projOp_properCast PH _ hm, blk_projOp_antiT_properCast PH _ hm] at h
    rw [h]
    dsimp only [projOp]
    rw [blk_projOpOf LH jtSeries UH1 hwH cH cH',
      blk_projOpOf (antiT LH) jtSeries UH2 hwH cHa cHa']
    rfl
  have hP : projOpOf (blk LH a a (w + 1)) jtSeries UH1 +
      projOpOf (blk (antiT LH) a a (w + 1)) jtSeries UH2 = A + B + (-α) • E0 w WH := by
    rw [← hsuma, neg_smul, ← hα]; abel
  have hEinv : E0 w WH * mulMat w WH⁻¹ = cornerUnit w := by
    rw [← cornerUnit_mul_mulMat, Matrix.mul_assoc, mulMat_mul_inv hWH, Matrix.mul_one]
  have hmul := congrArg (fun M => M * mulMat w WH⁻¹) hP
  simp only [Matrix.add_mul, Matrix.smul_mul, hEinv] at hmul
  rw [projOpOf_mul_mulMat_inv_eq_kBlock hUH1, projOpOf_mul_mulMat_inv_eq_kBlock hUH1,
    ← hWHc, projOpOf_mul_mulMat_inv_eq_kBlock hUH2, projOpOf_mul_mulMat_inv_eq_kBlock hUH2] at hmul
  exact ⟨-α, hmul⟩

end PairedSumCross

end SkewRestorationClock.Compensation
