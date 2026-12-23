/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairExact.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairBoth

/-!
# `lem:native-pair`: the exact projections of an unreturned doubly free pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, last sentence): "With this choice for `A, B`, each unreturned doubly free pair
has exact projections `A + X_i, B - X_i`, with `X_i[0, w] = 0`."

* `paired_sum_cross`: the paired sum of the two readings of the mate equals that of a neutral
  choice and its turn, up to a multiple of the corner unit (the four source inclusions, the first
  window identifications and the cap table).
* `native_pair_exact_projections`: with the two corners of the mate heads zero (no spanning
  member: otherwise the pair is native, `native_pair_both`) and the neutral choice `Z` of zero
  corner, the projection blocks of the two readings are `A + X` and `B - X` with `A`, `B` the
  projections of `Z` and its turn in the actual gauges and `X[0, w] = 0`.

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction
  SkewRestorationClock.Ribbon SkewGluing

section Algebra

variable {w : ℕ}

/-- The corner entry of a product with `M_g` is the corner entry times the constant coefficient. -/
theorem corner_mul_mulMat (Q : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
    (g : PhysicalCoframeField⟦X⟧) :
    (Q * mulMat w g) 0 (Fin.last w) = Q 0 (Fin.last w) * PowerSeries.constantCoeff g := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last w)]
  · simp [mulMat_apply]
  · intro k _ hk
    have : ¬ ((Fin.last w : Fin (w + 1)) : ℕ) ≤ (k : ℕ) := by
      intro h
      exact hk (Fin.ext (le_antisymm (Nat.lt_succ_iff.mp k.isLt) h))
    rw [mulMat_apply, ite_eq_right this, mul_zero]
  · simp

/-- **`K` times the common series is the two-sided matrix times `M_{jt}`.** -/
theorem kBlock_mul_proj {U U' : PhysicalCoframeField⟦X⟧} (hU : PowerSeries.constantCoeff U ≠ 0)
    (hU' : PowerSeries.constantCoeff U' ≠ 0)
    (L : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField) :
    kBlock w U U' L * mulMat w (U' * U * jtSeries) = twoSided w U L * mulMat w jtSeries := by
  have h : mulMat w U'⁻¹ * (mulMat w U' * mulMat w U * mulMat w jtSeries) =
      mulMat w U * mulMat w jtSeries := by
    rw [← Matrix.mul_assoc (mulMat w U'⁻¹), ← Matrix.mul_assoc (mulMat w U'⁻¹), mulMat_inv_mul hU',
      Matrix.one_mul]
  unfold kBlock twoSided
  rw [mulMat_mul, mulMat_mul, Matrix.mul_assoc (mulMat w U⁻¹ * L) (mulMat w U'⁻¹), h,
    ← Matrix.mul_assoc]

/-- The corner entry of the projection block of a window with unit gauge. -/
theorem proj_corner {U : PhysicalCoframeField⟦X⟧} (hU : PowerSeries.constantCoeff U = 1)
    (L : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField) :
    (twoSided w U L * mulMat w jtSeries) 0 (Fin.last w) = L 0 (Fin.last w) := by
  unfold twoSided
  rw [corner_mul_mulMat, mulMat_corner, PowerSeries.constantCoeff_inv, hU, constantCoeff_jtSeries]
  simp

end Algebra

/-- **The paired sum of the two readings of the mate at the window `[a, a + w]` is that of a neutral
choice and its turn, up to a multiple of the corner unit.** -/
theorem paired_sum_cross {n n' : ℕ} (PF : Profile n) (PH : Profile n')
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
    (hF0 : blk (Prof.properPaddedInverse PF) 0 0 (w + 1) =
      blk (Prof.properPaddedInverse PH) 0 0 (w + 1))
    (hF0t : blk (antiT (Prof.properPaddedInverse PF)) 0 0 (w + 1) =
      blk (antiT (Prof.properPaddedInverse PH)) 0 0 (w + 1))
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
  have hw1F : 0 + (w + 1) ≤ Prof.span PF + 1 := by omega
  have hw1H : 0 + (w + 1) ≤ Prof.span PH + 1 := by omega
  have cLa' : IsCut (Prof.properPaddedInverse PF) a' :=
    isCut_of_antiT _ (by omega) (by omega) cFa'
  have cLa'' : IsCut (Prof.properPaddedInverse PF) (a' + (w + 1)) :=
    isCut_of_antiT _ (by omega) (by omega) cFa
  have cTa' : IsCut (antiT (Prof.properPaddedInverse PF)) a' :=
    isCut_antiT_of' _ (by omega) (by omega) cF'
  have cTa'' : IsCut (antiT (Prof.properPaddedInverse PF)) (a' + (w + 1)) :=
    isCut_antiT_of' _ (by omega) (by omega) cF
  obtain ⟨g1, hg1⟩ := window_diff_of_incl (properBoardPair PF).hL (properBoardPair PF).h0 hw1F hwF
    c0 cF cF' hIp
  obtain ⟨g4, hg4⟩ := window_diff_of_incl (properBoardPair PF).hL (properBoardPair PF).h0 hw1F hwF'
    c0 cLa' cLa'' hIp'
  obtain ⟨g3, hg3⟩ := window_diff_of_incl (properBoardPair PF).turn.hL
    (properBoardPair PF).turn.h0 hw1F hwF c0a cFa cFa' hIm
  obtain ⟨g2, hg2⟩ := window_diff_of_incl (properBoardPair PF).turn.hL
    (properBoardPair PF).turn.h0 hw1F hwF' c0a cTa' cTa'' hIm'
  have hb1 := blk_antiT (Prof.properPaddedInverse PF) (ℓ := w + 1) ha
  have hb2 := blk_antiT (antiT (Prof.properPaddedInverse PF)) (ℓ := w + 1) ha
  rw [antiT_antiT] at hb2
  have hF1t : antiT (blk (Prof.properPaddedInverse PF) a a (w + 1)) =
      blk (antiT (Prof.properPaddedInverse PF)) 0 0 (w + 1) +
        Matrix.vecMulVec (coeffVec w (unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF))
          jtSeries)) g2 := by rw [← hb1]; exact hg2
  have hF2t : antiT (blk (antiT (Prof.properPaddedInverse PF)) a a (w + 1)) =
      blk (Prof.properPaddedInverse PF) 0 0 (w + 1) +
        Matrix.vecMulVec (coeffVec w (unitU (Prof.span PF) (Prof.properPaddedInverse PF)
          jtSeries)) g4 := by rw [← hb2]; exact hg4
  have hUF1 : PowerSeries.constantCoeff (unitU (Prof.span PF) (Prof.properPaddedInverse PF)
      jtSeries) ≠ 0 := by
    rw [unitU_const (properBoardPair PF).hL (properBoardPair PF).h0]; exact one_ne_zero
  have hUF2 : PowerSeries.constantCoeff (unitU (Prof.span PF)
      (antiT (Prof.properPaddedInverse PF)) jtSeries) ≠ 0 := by
    rw [unitU_const (properBoardPair PF).turn.hL (properBoardPair PF).turn.h0]; exact one_ne_zero
  have hUH1 : PowerSeries.constantCoeff (unitU (Prof.span PH) (Prof.properPaddedInverse PH)
      jtSeries) ≠ 0 := by
    rw [unitU_const (properBoardPair PH).hL (properBoardPair PH).h0]; exact one_ne_zero
  have hUH2 : PowerSeries.constantCoeff (unitU (Prof.span PH)
      (antiT (Prof.properPaddedInverse PH)) jtSeries) ≠ 0 := by
    rw [unitU_const (properBoardPair PH).turn.hL (properBoardPair PH).turn.h0]; exact one_ne_zero
  have hV1 : ∀ n ≤ w, PowerSeries.coeff n (unitU (Prof.span PF) (Prof.properPaddedInverse PF)
      jtSeries) = PowerSeries.coeff n (unitU (Prof.span PH) (Prof.properPaddedInverse PH)
      jtSeries) := by
    have e1 := coeffVec_unitU_first_window hw1F c0
    have e2 := coeffVec_unitU_first_window hw1H c0H
    rw [hF0] at e1
    intro n hn
    have := congrFun (e1.trans e2.symm) ⟨n, by omega⟩
    simpa [coeffVec] using this
  have hV2 : ∀ n ≤ w, PowerSeries.coeff n (unitU (Prof.span PF)
      (antiT (Prof.properPaddedInverse PF)) jtSeries) = PowerSeries.coeff n (unitU (Prof.span PH)
      (antiT (Prof.properPaddedInverse PH)) jtSeries) := by
    have e1 := coeffVec_unitU_first_window hw1F c0a
    have e2 := coeffVec_unitU_first_window hw1H c0Ha
    rw [hF0t] at e1
    intro n hn
    have := congrFun (e1.trans e2.symm) ⟨n, by omega⟩
    simpa [coeffVec] using this
  have hsum := K_sum_of_profiles PF PH hm hS hw0 hwF cF cF' cFa cFa' cH cH' cHa cHa'
  dsimp only at hsum
  rw [twoSided_K_eq hUH1, twoSided_K_eq hUH2, twoSided_K_eq hUF1, twoSided_K_eq hUF2,
    ← neg_add, ← neg_add, neg_inj] at hsum
  have hsumK : kBlock w (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
        (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
        (blk (Prof.properPaddedInverse PH) a a (w + 1)) +
      kBlock w (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
        (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
        (blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1)) =
    kBlock w (unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries)
        (unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries)
        (blk (Prof.properPaddedInverse PF) a a (w + 1)) +
      kBlock w (unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries)
        (unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries)
        (blk (antiT (Prof.properPaddedInverse PF)) a a (w + 1)) := hsum
  -- the neutral choice between the caps
  obtain ⟨n1, n2, n3, n4⟩ := neutral_nesting hbase hI hT hx hflZ
  have eIA := winSel_zero_eq_of_iff hw1H hIA
  have eCA := winSel_zero_eq_of_iff hw1H hCA
  have eIJ := winSel_zero_eq_of_iff hw1H hIJ
  have eCJ := winSel_zero_eq_of_iff hw1H hCJ
  obtain ⟨⟨h, hZd⟩, ⟨h', hZtd⟩⟩ := neutral_decomp (properBoardPair PH) (properBoardPair PH).turn
    hw1H hw1H c0H c0Ha hZ (by rw [eIA]; exact n1) (by rw [eCA]; exact n2)
    (by rw [eIJ]; exact n3) (by rw [eCJ]; exact n4)
  rw [← hF0] at hZd
  rw [← hF0t] at hZtd
  obtain ⟨c1, hc1⟩ := kBlock_diff_corner hUF1 hUF2 hUH1 hUH2 hV1 hV2 g1 g2 h h' hg1 hF1t hZd hZtd
  obtain ⟨c2, hc2⟩ := kBlock_diff_corner hUF2 hUF1 hUH2 hUH1 hV2 hV1 g3 g4 h' h hg3 hF2t hZtd
    (by rw [antiT_antiT]; exact hZd)
  refine ⟨c1 + c2, ?_⟩
  rw [add_smul, ← hc1, ← hc2, hsumK]
  abel

/-- **`lem:native-pair`, last sentence: the exact projections of an unreturned doubly free pair.**
The two heads of the mate at the window `[a, a + w]` have zero corner (no spanning member), and `Z`
is a neutral choice of zero corner.  With `A` the projection of `Z` and `B` that of its turn in the
actual gauges, the projection blocks of the two readings are `A + X` and `B - X`, with
`X[0, w] = 0`. -/
theorem native_pair_exact_projections {n n' : ℕ} (PF : Profile n) (PH : Profile n')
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
    (hF0 : blk (Prof.properPaddedInverse PF) 0 0 (w + 1) =
      blk (Prof.properPaddedInverse PH) 0 0 (w + 1))
    (hF0t : blk (antiT (Prof.properPaddedInverse PF)) 0 0 (w + 1) =
      blk (antiT (Prof.properPaddedInverse PH)) 0 0 (w + 1))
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
    (hflZ : (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t R Cb x x)
    (hZc : Z 0 (Fin.last w) = 0)
    (hH1c : blk (Prof.properPaddedInverse PH) a a (w + 1) 0 (Fin.last w) = 0)
    (hH2c : blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1) 0 (Fin.last w) = 0) :
    ∃ Xm : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField,
      blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) a a (w + 1) =
          twoSided w (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) Z *
            mulMat w jtSeries + Xm ∧
        blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries) a a (w + 1) =
          twoSided w (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
              (antiT Z) * mulMat w jtSeries - Xm ∧
        Xm 0 (Fin.last w) = 0 := by
  have hwH : a + (w + 1) ≤ Prof.span PH + 1 := by omega
  obtain ⟨c, hc⟩ := paired_sum_cross PF PH hm hS hw0 ha cF cF' c0 cFa cFa' c0a cH cH' c0H cHa cHa'
    c0Ha hIp hIp' hIm hIm' hF0 hF0t hCA hIA hCJ hIJ hbase hI hT hx hZ hflZ
  obtain ⟨hP1, hP2⟩ := proj_block_two_sided (properBoardPair PH) hwH cH cH' cHa cHa'
  have hU1 : PowerSeries.constantCoeff (unitU (Prof.span PH) (Prof.properPaddedInverse PH)
      jtSeries) = 1 := unitU_const (properBoardPair PH).hL (properBoardPair PH).h0
  have hU2 : PowerSeries.constantCoeff (unitU (Prof.span PH)
      (antiT (Prof.properPaddedInverse PH)) jtSeries) = 1 :=
    unitU_const (properBoardPair PH).turn.hL (properBoardPair PH).turn.h0
  have hU1' : PowerSeries.constantCoeff (unitU (Prof.span PH) (Prof.properPaddedInverse PH)
      jtSeries) ≠ 0 := by rw [hU1]; exact one_ne_zero
  have hU2' : PowerSeries.constantCoeff (unitU (Prof.span PH)
      (antiT (Prof.properPaddedInverse PH)) jtSeries) ≠ 0 := by rw [hU2]; exact one_ne_zero
  set U1 := unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries with hU1d
  set U2 := unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries with hU2d
  set H1 := blk (Prof.properPaddedInverse PH) a a (w + 1) with hH1d
  set H2 := blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1) with hH2d
  have e1 := kBlock_mul_proj hU1' hU2' H1
  have e2 := kBlock_mul_proj hU2' hU1' H2
  have e3 := kBlock_mul_proj hU1' hU2' Z
  have e4 := kBlock_mul_proj hU2' hU1' (antiT Z)
  rw [mul_comm U1 U2] at e2 e4
  have hW := congrArg (fun Q => Q * mulMat w (U2 * U1 * jtSeries)) hc
  simp only [Matrix.add_mul, Matrix.smul_mul, e1, e2, e3, e4] at hW
  have hcorner := congrFun (congrFun hW 0) (Fin.last w)
  have hE : (cornerUnit w * mulMat w (U2 * U1 * jtSeries)) 0 (Fin.last w) = 1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last w)]
    · simp [cornerUnit, mulMat_apply, map_mul, hU1, hU2,
        constantCoeff_jtSeries]
    · intro k _ hk
      simp [cornerUnit, Ne.symm hk]
    · simp
  have hP1c : (twoSided w U1 H1 * mulMat w jtSeries) 0 (Fin.last w) = 0 := by
    rw [proj_corner hU1]; exact hH1c
  have hP2c : (twoSided w U2 H2 * mulMat w jtSeries) 0 (Fin.last w) = 0 := by
    rw [proj_corner hU2]; exact hH2c
  have hAc : (twoSided w U1 Z * mulMat w jtSeries) 0 (Fin.last w) = 0 := by
    rw [proj_corner hU1]; exact hZc
  have hBc : (twoSided w U2 (antiT Z) * mulMat w jtSeries) 0 (Fin.last w) = 0 := by
    rw [proj_corner hU2, antiT_apply]
    simpa using hZc
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hE, hP1c, hP2c, hAc, hBc,
    mul_one, zero_add, add_zero] at hcorner
  have hc0 : c = 0 := hcorner.symm
  subst hc0
  rw [zero_smul, add_zero] at hW
  refine ⟨twoSided w U1 H1 * mulMat w jtSeries - twoSided w U1 Z * mulMat w jtSeries, ?_, ?_, ?_⟩
  · rw [hP1]; abel
  · rw [hP2, eq_sub_of_add_eq' hW]; abel
  · rw [Matrix.sub_apply, hP1c, hAc, sub_zero]

end SkewRestorationClock.Compensation
