/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadCapWindows
import SkewRestorationBash.Exit.StraightHeadCapPair
import SkewRestorationBash.Exit.StraightHeadSlotNonzero
import SkewRestorationBash.Exit.StraightHeadKappa

/-!
# The two end heads of the mate and of its source have the same product

The exterior true-cap pair of a mate and its source has one joint determinant.  Each cap is a window
of the proper square: the lower cap is the first head times the first central window, the upper cap
the last central window times the last head.  With one central constant the end-head products agree.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)
open SkewCoframeRigidity.CapRecognition (WeakCap)

theorem completeIntoCohField_injective' : Function.Injective completeIntoCohField :=
  (IsFractionRing.injective SkewCoframeRigidity.Coframe.CohRing CohField).comp
    SkewCoframeRigidity.Coframe.physInclude_injective

/-- The lower and upper true caps of a diagram with grid cuts at the head boundaries factor as the
end heads times the first and last central windows. -/
theorem cap_windows_factor {D : Diagram} (hD : IsConnectedSkew D) {n' M w₀ n : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hN : n + 1 = M * (n' + 1) + w₀)
    (hM : 1 ≤ M) (hw : w₀ < n' + 1)
    (c1 : ∀ i, (wholeProperRows (cellProfile D).2 hT i).val < w₀ + 1 ↔
      (wholeProperCols (cellProfile D).2 hT i).val < w₀ + 1)
    (c2 : ∀ i, (wholeProperRows (cellProfile D).2 hT i).val < n' + 1 ↔
      (wholeProperCols (cellProfile D).2 hT i).val < n' + 1)
    (c3 : ∀ i, (wholeProperRows (cellProfile D).2 hT i).val < (M - 1) * (n' + 1) + w₀ + 1 ↔
      (wholeProperCols (cellProfile D).2 hT i).val < (M - 1) * (n' + 1) + w₀ + 1)
    (c4 : ∀ i, (wholeProperRows (cellProfile D).2 hT i).val < M * (n' + 1) ↔
      (wholeProperCols (cellProfile D).2 hT i).val < M * (n' + 1))
    (hS : ∀ i, (profileProperCap (cellProfile D).2).X i < ((n' + 1 + ((M - 1) * (n' + 1) + w₀) : ℕ) : ℤ)) :
    completeIntoCohField (lowerWeakCap (profileProperCap (cellProfile D).2) (n' + 1)).detA =
      properWindowDet (cellProfile D).2 hT 0 (w₀ + 1) *
        properWindowDet (cellProfile D).2 hT (w₀ + 1) (n' + 1) ∧
    completeIntoCohField (upperWeakCap (profileProperCap (cellProfile D).2) (n' + 1)
        ((M - 1) * (n' + 1) + w₀) hS).detA =
      properWindowDet (cellProfile D).2 hT ((M - 1) * (n' + 1) + w₀ + 1) (M * (n' + 1)) *
        properWindowDet (cellProfile D).2 hT (M * (n' + 1)) (n + 1) := by
  have hMM : (M - 1) * (n' + 1) + (n' + 1) = M * (n' + 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have hp : n' + 1 ≤ n + 1 := by
    have : n' + 1 ≤ M * (n' + 1) := Nat.le_mul_of_pos_left _ hM
    omega
  have hpw : n' + 1 + ((M - 1) * (n' + 1) + w₀) = n + 1 := by omega
  constructor
  · rw [← properWindowDet_lower_cap _ hT _ hp]
    exact properWindowDet_split _ hT 0 (w₀ + 1) (n' + 1) (by omega) (by omega)
      (fun i => by simp) c1 c2
  · have hu := properWindowDet_upper_cap (cellProfile D).2 hT (n' + 1) ((M - 1) * (n' + 1) + w₀)
      hS (by omega)
    rw [← hu, hpw]
    have e : (M - 1) * (n' + 1) + w₀ + 1 = (M - 1) * (n' + 1) + w₀ + 1 := rfl
    rw [properWindowDet_split _ hT ((M - 1) * (n' + 1) + w₀ + 1) (M * (n' + 1)) (n + 1)
      (by omega) (by omega) c3 c4 (by
        intro i
        have := (wholeProperRows (cellProfile D).2 hT i).isLt
        have := (wholeProperCols (cellProfile D).2 hT i).isLt
        constructor <;> intro _ <;> omega)]

/-- The product of the two end-head windows of the mate equals that of its source. -/
theorem end_heads_prod_eq {F H : Diagram} (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hwhole : cellSchur F = cellSchur H) {n' M w₀ n : ℕ}
    (hTF : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTH : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFS : span F = n + 1) (hHS : span H = n + 1)
    (hN : n + 1 = M * (n' + 1) + w₀) (hM : 1 ≤ M) (hw : w₀ < n' + 1)
    (cF : ∀ L ∈ [w₀ + 1, n' + 1, (M - 1) * (n' + 1) + w₀ + 1, M * (n' + 1)], ∀ i,
      (wholeProperRows (cellProfile F).2 hTF i).val < L ↔
        (wholeProperCols (cellProfile F).2 hTF i).val < L)
    (cH : ∀ L ∈ [w₀ + 1, n' + 1, (M - 1) * (n' + 1) + w₀ + 1, M * (n' + 1)], ∀ i,
      (wholeProperRows (cellProfile H).2 hTH i).val < L ↔
        (wholeProperCols (cellProfile H).2 hTH i).val < L)
    (cFr : HasPhysicalSquareCutBefore (rotate F) (n' + 1))
    (cHr : HasPhysicalSquareCutBefore (rotate H) (n' + 1))
    (cF1 : HasPhysicalSquareCutBefore F (n' + 1)) (cH1 : HasPhysicalSquareCutBefore H (n' + 1))
    (c : CohField) (hc : c ≠ 0)
    (c0F : properWindowDet (cellProfile F).2 hTF (w₀ + 1) (n' + 1) = c)
    (c1F : properWindowDet (cellProfile F).2 hTF ((M - 1) * (n' + 1) + w₀ + 1) (M * (n' + 1)) = c)
    (kH0 kH1 : CohField)
    (c0H : properWindowDet (cellProfile H).2 hTH (w₀ + 1) (n' + 1) = kH0)
    (c1H : properWindowDet (cellProfile H).2 hTH ((M - 1) * (n' + 1) + w₀ + 1) (M * (n' + 1)) = kH1)
    (hccH : kH0 * kH1 = c * c) :
    properWindowDet (cellProfile H).2 hTH 0 (w₀ + 1) *
        properWindowDet (cellProfile H).2 hTH (M * (n' + 1)) (n + 1) =
      properWindowDet (cellProfile F).2 hTF 0 (w₀ + 1) *
        properWindowDet (cellProfile F).2 hTF (M * (n' + 1)) (n + 1) ∧
    properWindowDet (cellProfile F).2 hTF 0 (w₀ + 1) *
        properWindowDet (cellProfile F).2 hTF (M * (n' + 1)) (n + 1) ≠ 0 := by
  have hMM : (M - 1) * (n' + 1) + (n' + 1) = M * (n' + 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have hwF : span F = n' + 1 + ((M - 1) * (n' + 1) + w₀) := by omega
  have hwH : span H = n' + 1 + ((M - 1) * (n' + 1) + w₀) := by omega
  have hpw : n' + 1 + ((M - 1) * (n' + 1) + w₀) = n + 1 := by omega
  have hpair := (true_cap_pair_of_cuts hH hF hwhole.symm hwH hwF cH1 cF1 cHr cFr).1
  have hSH : ∀ i, (profileProperCap (cellProfile H).2).X i <
      ((n' + 1 + ((M - 1) * (n' + 1) + w₀) : ℕ) : ℤ) := fun i => by
    rw [hpw]; exact proper_cap_bound _ hTH i
  have hSF : ∀ i, (profileProperCap (cellProfile F).2).X i <
      ((n' + 1 + ((M - 1) * (n' + 1) + w₀) : ℕ) : ℤ) := fun i => by
    rw [hpw]; exact proper_cap_bound _ hTF i
  have fH := cap_windows_factor hH hTH hN hM hw (cH _ (by simp)) (cH _ (by simp)) (cH _ (by simp))
    (cH _ (by simp)) hSH
  have fF := cap_windows_factor hF hTF hN hM hw (cF _ (by simp)) (cF _ (by simp)) (cF _ (by simp))
    (cF _ (by simp)) hSF
  have hp := congrArg completeIntoCohField hpair
  rw [map_mul, map_mul, fH.1, fH.2, fF.1, fF.2, c0F, c1F, c0H, c1H] at hp
  have hcc : c * c ≠ 0 := mul_ne_zero hc hc
  have : c * c * (properWindowDet (cellProfile H).2 hTH 0 (w₀ + 1) *
      properWindowDet (cellProfile H).2 hTH (M * (n' + 1)) (n + 1)) =
    c * c * (properWindowDet (cellProfile F).2 hTF 0 (w₀ + 1) *
      properWindowDet (cellProfile F).2 hTF (M * (n' + 1)) (n + 1)) := by
    linear_combination hp - (properWindowDet (cellProfile H).2 hTH 0 (w₀ + 1) *
      properWindowDet (cellProfile H).2 hTH (M * (n' + 1)) (n + 1)) * hccH
  refine ⟨mul_left_cancel₀ hcc this, ?_⟩
  have nz1 : completeIntoCohField (lowerWeakCap (profileProperCap (cellProfile F).2) (n' + 1)).detA
      ≠ 0 := fun h => WeakCap.detA_ne_zero _ (completeIntoCohField_injective' (h.trans (map_zero _).symm))
  have nz2 : completeIntoCohField (upperWeakCap (profileProperCap (cellProfile F).2) (n' + 1)
      ((M - 1) * (n' + 1) + w₀) hSF).detA ≠ 0 :=
    fun h => WeakCap.detA_ne_zero _ (completeIntoCohField_injective' (h.trans (map_zero _).symm))
  rw [fF.1, c0F] at nz1
  rw [fF.2, c1F] at nz2
  exact mul_ne_zero (left_ne_zero_of_mul nz1) (right_ne_zero_of_mul nz2)

end SkewRestorationBash
