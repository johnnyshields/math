/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastRankSum
import SkewRestorationBash.OrdinaryBoardFlags
import SkewRestorationBash.Exit.GapBoardRowsSubset

/-!
# Column flags of the interior board against the cap board

If the interior window differs from the cap window only in the first row, every output column of
the interior board is column zero or a column of the cap board.

The paper (`rs:interior-cap-separation`): "For outputs, the complete coframe \(g_\sigma\) is
supported at the actual cap columns and the constant; hence each positive output row of \(P_Z\)
outside those cap columns vanishes."

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Board

variable {w : ℕ}

/-- **Output columns against a first-row difference.** -/
theorem gap_board_cols_subset
    (G : (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ)
    (T₁ T₂ : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hg : ∀ a : Fin (w + 1), a ≠ 0 → a ∉ T₁.cols →
      (↑G : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) a 0 = 0)
    (hX : dropFirstRow (normalizedInverse G T₂.physicalInverse -
      normalizedInverse G T₁.physicalInverse) = 0) : T₂.cols ⊆ insert 0 T₁.cols := by
  classical
  intro a ha
  by_contra hna
  rw [Finset.mem_insert, not_or] at hna
  obtain ⟨ha0, ha1⟩ := hna
  set Gm : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
    (↑G : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) with hGm
  set Gi : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
    (↑G⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) with hGi
  have hGG : Gm * Gi = 1 := Units.mul_inv G
  set D := T₂.physicalInverse - T₁.physicalInverse with hD
  set X := normalizedInverse G T₂.physicalInverse - normalizedInverse G T₁.physicalInverse
    with hXdef
  have hXD : X = Gi * D * Gm := by
    have e : Gi * D * Gm = Gi * T₂.physicalInverse * Gm - Gi * T₁.physicalInverse * Gm := by
      simp only [hD, Matrix.mul_sub, Matrix.sub_mul]
    exact e.symm
  have hDX : D = Gm * X * Gi := by
    rw [hXD]
    calc D = (Gm * Gi) * D * (Gm * Gi) := by rw [hGG, Matrix.one_mul, Matrix.mul_one]
      _ = Gm * (Gi * D * Gm) * Gi := by simp only [Matrix.mul_assoc]
  have hXrow : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j, X i j = 0 := by
    intro i hi j
    have := congrFun (congrFun hX i) j
    simpa [dropFirstRow, hi] using this
  have hGX : ∀ i j, (Gm * X) i j = Gm i 0 * X 0 j := by
    intro i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (w + 1))]
    · intro k _ hk
      rw [hXrow k hk j, mul_zero]
    · simp
  have hform : ∀ i b, D i b = Gm i 0 * ∑ j, X 0 j * Gi j b := by
    intro i b
    rw [hDX, Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hGX, mul_assoc]
  obtain ⟨j, hj⟩ := gapBoard_cols_nonzero T₂ ha
  have h1 : D a j = 0 := by
    rw [hform, hg a ha0 ha1, zero_mul]
  have h2 : T₂.physicalInverse a j = 0 := by
    have := h1
    rw [hD, Matrix.sub_apply, T₁.output_absent ha1, sub_zero] at this
    exact this
  exact hj h2

end Board

/-- **The columns of the first interior window are columns of the cap, or zero.**  If the interior
window at the first pin differs from the cap window only in its first row, every positive column
flag of the window at the first pin is a column flag of the first window. -/
theorem cap_cols_in_first_pin {H : Diagram} (hH : IsConnectedSkew H) {N M p w : ℕ}
    (hT : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ)) (hN : N + 1 = M * p + w) (hw : w < p)
    (hM : 1 < M) (cH : OrdinaryRibbonGridCuts H M p w)
    (hE : dropFirstRow (oneTailBand (⟨H, hT⟩ : NoTailRead N) p w 1 -
      oneTailBand (⟨H, hT⟩ : NoTailRead N) p w 0) = 0) :
    ∀ x : ℕ, x ≤ w → Yw H ((1 * p + x : ℕ) : ℤ) = 1 → x = 0 ∨ (1 ≤ x ∧ Yw H (x : ℤ) = 1) := by
  classical
  obtain ⟨hg₁, B, hB, hband⟩ := tts_read_band_board hH hT hN hw cH (j := 1) one_pos hM
  obtain ⟨hg₀, C, hC, ⟨h0, hQ0⟩, hcr⟩ := tts_cap_board_words hH hT hN hw (by omega) cH
  have hp0 : 0 < p := by omega
  have hband0 : oneTailBand (⟨H, hT⟩ : NoTailRead N) p w 0 =
      normalizedInverse (toeplitzGaugeUnit (w + 1) hg₀) C.physicalInverse := by
    rw [oneTailBand, noTailWindow, Nat.zero_mul, dite_eq_left (by omega)]
    exact hQ0
  have hgcol : ∀ a : Fin (w + 1), a ≠ 0 → a ∉ C.cols →
      (↑(toeplitzGaugeUnit (w + 1) hg₁ : (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ) :
        Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) a 0 = 0 := by
    intro a ha0 ha
    have h := congrFun hcr a
    have hmv : ((toeplitzGaugeUnit (w + 1) hg₀ : (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ) :
        Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ Pi.single 0 1 = fun i =>
        (↑(toeplitzGaugeUnit (w + 1) hg₀ : (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ) :
          Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) i 0 := by
      funext i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hmv] at h
    have h' : (↑(toeplitzGaugeUnit (w + 1) hg₀ : (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ) :
        Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) a 0 =
        creationColumn C.physicalInverse (physicalRawMatrix (w + 1)) (Pi.single 0 1) a := h
    rw [show (toeplitzGaugeUnit (w + 1) hg₁ : (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ) =
      toeplitzGaugeUnit (w + 1) hg₀ from rfl]
    rw [h']
    simp only [creationColumn, Pi.add_apply, Pi.single_eq_of_ne ha0, zero_add]
    simp [Matrix.mulVec, dotProduct, C.output_absent ha]
  have hsub := gap_board_cols_subset (toeplitzGaugeUnit (w + 1) hg₁) C B hgcol (by
    rw [hband, hband0] at hE
    exact hE)
  intro x hxw hx
  have hxF : x < w + 1 := by omega
  have := hsub (((hB ⟨x, hxF⟩).2.mpr hx))
  rcases Finset.mem_insert.mp this with h | h
  · left; exact congrArg Fin.val h
  · right
    exact ((hC ⟨x, hxF⟩).2.mp h)

end SkewRestorationBash
