/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsThreeBandProof

/-!
# The paired Riccati equation at one grid

At a grid `g` with square cuts before and after its board, the derivative of the normalized pair
sum in the raw `h_a` (`1 ≤ a ≤ w`), read on the window of `g`, is
`Q_g T_a Q_g + Q_g M_{Q_0 e_a} − M_{Q_0 e_a} Q_g` for each read.  With the initial windows of the
mate and the source equal, this is the equation
`\bar D_g T_a X + X T_a \bar D_g + 2 X T_a X + [X, M_{\bar D_0 e_a}] = 0`
for `X = L_g − \bar L_g`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

theorem cutLower_insert_zero {N : ℕ} {Cs : Finset ℕ} {M : Matrix (Fin N) (Fin N) CohField}
    {c : ℕ} (hc : c = 0) (h : CutLower Cs M) : CutLower (insert c Cs) M := by
  intro x z ⟨d, hd, hxd, hdz⟩
  rcases Finset.mem_insert.mp hd with rfl | hd
  · omega
  · exact h x z ⟨d, hd, hxd, hdz⟩

/-- The derivative of a read's normalized inverse in `h_a`, on the window of the grid `g`. -/
theorem read_entry_same_index {D : Diagram} {n p w g : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hs : 0 * p + 0 + (w + 1) ≤ n + 1) (hg : g * p + 0 + (w + 1) ≤ n + 1)
    (hcut : ∀ c ∈ ({g * p, g * p + 0 + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore D c)
    (a k l : Fin (w + 1)) (ha : 0 < a.val) :
    matrixDerivative (rawLetterDerivation (strideWindow hs a).val)
        (wholePhysicalCoframeCap (cellProfile D).2 hT).normalized
        (strideWindow hg k) (strideWindow hg l) =
      (headWin hT p w g * ordinaryStrideShift CohField (w + 1) a.val * headWin hT p w g +
        (headWin hT p w g * connMat (fun j => headWin hT p w 0 j a) -
          connMat (fun j => headWin hT p w 0 j a) * headWin hT p w g)) k l := by
  have hx : 0 < (strideWindow hs a).val := by
    show 0 < 0 * p + 0 + a.val
    omega
  rw [cap_normalized_derivative _ _ hx]
  have hmo : g * p + 0 = 0 * p + 0 + (g * p + 0) := by simp
  have hQ : CutLower ({0 * p + 0, g * p + 0, g * p + 0 + w + 1} : Finset ℕ)
      (wholePhysicalCoframeCap (cellProfile D).2 hT).normalized := by
    have h1 := whole_cap_cutLower hT (Cs := {g * p, g * p + 0 + w + 1}) hcut
    have h2 := cutLower_insert_zero (c := 0 * p + 0) (by simp) h1
    simpa using h2
  have := entry_derivative_window (Q := (wholePhysicalCoframeCap (cellProfile D).2 hT).normalized)
    hmo hs hg hg hQ a k l
  rw [this]
  unfold headWin
  rw [cellsWin_pos hT hs, cellsWin_pos hT hg]

theorem paired_riccati_algebra {A : Type*} [Ring A] (T Lb Rb X ML MR : A) :
    (Lb + X) * T * (Lb + X) + ((Lb + X) * ML - ML * (Lb + X)) +
        ((Rb - X) * T * (Rb - X) + ((Rb - X) * MR - MR * (Rb - X))) =
      (Lb * T * Lb + (Lb * ML - ML * Lb)) + (Rb * T * Rb + (Rb * MR - MR * Rb)) →
    (Lb - Rb) * T * X + X * T * (Lb - Rb) + (2 : ℕ) • (X * T * X) + (X * (ML - MR) - (ML - MR) * X)
      = 0 := by
  intro h
  have h' := sub_eq_zero.mpr h
  rw [← h']
  simp only [two_nsmul]
  noncomm_ring


/-- The paired Riccati equation at the grid `g`: with the initial windows of the mate and the
source equal, `X = L_g − \bar L_g` satisfies
`\bar D_g T_a X + X T_a \bar D_g + 2 X T_a X + [X, M_{\bar D_0 e_a}] = 0`. -/
theorem cells_same_index {F H : Diagram} {n p w g : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (a : Fin (w + 1)) (ha : 0 < a.val)
    (hs : 0 * p + 0 + (w + 1) ≤ n + 1) (hg : g * p + 0 + (w + 1) ≤ n + 1)
    (cH : ∀ c ∈ ({g * p, g * p + 0 + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore H c)
    (cHr : ∀ c ∈ ({g * p, g * p + 0 + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore (rotate H) c)
    (cF : ∀ c ∈ ({g * p, g * p + 0 + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore F c)
    (cFr : ∀ c ∈ ({g * p, g * p + 0 + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore (rotate F) c)
    (hL0 : headWin hHT p w 0 = headWin hFT p w 0)
    (hR0 : headWin hHrT p w 0 = headWin hFrT p w 0) :
    let T := ordinaryStrideShift CohField (w + 1) a.val
    let X := headWin hHT p w g - headWin hFT p w g
    let Db := headWin hFT p w g - headWin hFrT p w g
    Db * T * X + X * T * Db + (2 : ℕ) • (X * T * X) +
      (X * connMat (fun j => (headWin hFT p w 0 - headWin hFrT p w 0) j a) -
        connMat (fun j => (headWin hFT p w 0 - headWin hFrT p w 0) j a) * X) = 0 := by
  intro T X Db
  have hsum := original_four_read_normalized_sum hF hH hwhole hFT hFrT hHT hHrT
  have hd := congrArg (matrixDerivativeAdd (strideWindow hs a).val) hsum
  simp only [map_add, matrix_derivative_add_apply] at hd
  have hpair : headWin hHT p w g + headWin hHrT p w g = headWin hFT p w g + headWin hFrT p w g :=
    cells_head_pair_sum hF hH hwhole hFT hFrT hHT hHrT hg
  have hmat : (headWin hHT p w g * T * headWin hHT p w g +
      (headWin hHT p w g * connMat (fun j => headWin hHT p w 0 j a) -
        connMat (fun j => headWin hHT p w 0 j a) * headWin hHT p w g)) +
      (headWin hHrT p w g * T * headWin hHrT p w g +
      (headWin hHrT p w g * connMat (fun j => headWin hHrT p w 0 j a) -
        connMat (fun j => headWin hHrT p w 0 j a) * headWin hHrT p w g)) =
    (headWin hFT p w g * T * headWin hFT p w g +
      (headWin hFT p w g * connMat (fun j => headWin hFT p w 0 j a) -
        connMat (fun j => headWin hFT p w 0 j a) * headWin hFT p w g)) +
      (headWin hFrT p w g * T * headWin hFrT p w g +
      (headWin hFrT p w g * connMat (fun j => headWin hFrT p w 0 j a) -
        connMat (fun j => headWin hFrT p w 0 j a) * headWin hFrT p w g)) := by
    ext k l
    have h2 := congrArg (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField =>
      A (strideWindow hg k) (strideWindow hg l)) hd
    simp only [Matrix.add_apply] at h2
    rw [read_entry_same_index hHT hs hg cH a k l ha, read_entry_same_index hHrT hs hg cHr a k l ha,
      read_entry_same_index hFT hs hg cF a k l ha, read_entry_same_index hFrT hs hg cFr a k l ha]
      at h2
    simpa only [Matrix.add_apply] using h2
  rw [hL0, hR0] at hmat
  have hR : headWin hHrT p w g = headWin hFrT p w g - X := by
    have : headWin hHrT p w g = headWin hFT p w g + headWin hFrT p w g - headWin hHT p w g :=
      eq_sub_of_add_eq' hpair
    rw [this]
    simp only [X]
    abel
  have hLH : headWin hHT p w g = headWin hFT p w g + X := by simp only [X]; abel
  rw [hR, hLH] at hmat
  have hc : ∀ M N : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField,
      connMat (fun j => (M - N) j a) = connMat (fun j => M j a) - connMat (fun j => N j a) :=
    fun M N => connMat_sub (fun j => M j a) (fun j => N j a)
  rw [hc]
  exact paired_riccati_algebra T _ _ X _ _ hmat

end SkewRestorationBash
