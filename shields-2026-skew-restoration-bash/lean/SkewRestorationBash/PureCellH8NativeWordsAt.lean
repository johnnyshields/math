/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PureCellH8FreeAt
import SkewRestorationBash.PureCellFirstFreeAdaptor
import SkewRestorationBash.Exit.CellsRotateWords
import SkewRestorationBash.Exit.CellsZeroWords

/-!
# The native words and the free calibration of the source at a general grid

The closed compiler `native_grid_all_closed_words` is stated at every coarse position `j`, so the
words of the composite source at `g p + i` are the native table of the mark at the bits
`(X_D(g), Y_D(g))` for every grid `g`, not only the first.  With a free source read at `g`, the
free calibration `original_free_h8_calibration_at` then applies against the native zero model.
-/

open scoped Matrix
namespace SkewRestorationBash
open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

noncomputable section

local notation "Seat" w => Fin (w + 1)

/-- **The words of the composite source at the grid `g` are those of a native table.**
`h8_first_native_words_of_compiler` at an arbitrary grid: the closed compiler gives the words at
`g p + i` from the coarse bits `(X_D(g), Y_D(g))`, and the native read's tables are the compiler's
tables at the two equal bits. -/
theorem h8_native_words_at_of_compiler
    {ω : MarkedInner} (hω : ω.IsLegalNonempty) {s t : ℤ} (hPhase : ω.IsPhases s t)
    (hp : 2 ≤ ω.period) {D : Diagram} (hD : IsConnectedSkew D) {g : ℕ} (hg : g ≤ span D)
    (hBit : Xw D (g : ℤ) = Yw D (g : ℤ)) (N : H8NativeRead ω.width)
    (hTable : ∀ bit : Bool, let W := if bit then N.one else N.zero
      ∀ i : Seat ω.width,
        (i ∈ W.rows ↔ nativeGridRowWord ω s t i.val bit.toNat bit.toNat = 1) ∧
        (i ∈ W.cols ↔ nativeGridColWord ω s t i.val bit.toNat bit.toNat = 1)) :
    H8FreeNativeWordsAt (ω.compose D) g ω.period.toNat N := by
  have hExact (i : Seat ω.width) :
      Xw (ω.compose D) ((g * ω.period.toNat + 0 + i.val : ℕ) : ℤ) =
        nativeGridRowWord ω s t i.val (Xw D g) (Yw D g) ∧
      Yw (ω.compose D) ((g * ω.period.toNat + 0 + i.val : ℕ) : ℤ) =
        nativeGridColWord ω s t i.val (Xw D g) (Yw D g) := by
    have hwi : (i.val : ℤ) ≤ ω.widthZ := by
      change (i.val : ℤ) ≤ (ω.width : ℤ)
      exact_mod_cast (Nat.le_of_lt_succ i.isLt)
    have h := native_grid_all_closed_words hω hPhase hp hD
      (j := (g : ℤ)) (x := i.val) (by positivity) (by exact_mod_cast hg) (by omega) hwi
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.add_zero, Nat.cast_zero, add_zero,
      Int.toNat_of_nonneg hω.1.period_pos.le] using h
  have hNative (bit : Bool) (hX : Xw D (g : ℤ) = (bit.toNat : ℤ)) :
      let W := if bit then N.one else N.zero
      ∀ i : Seat ω.width,
        (i ∈ W.rows ↔ Xw (ω.compose D) ((g * ω.period.toNat + 0 + i.val : ℕ) : ℤ) = 1) ∧
        (i ∈ W.cols ↔ Yw (ω.compose D) ((g * ω.period.toNat + 0 + i.val : ℕ) : ℤ) = 1) := by
    dsimp only
    intro i
    have hY := hBit.symm.trans hX
    have h := hExact i
    rw [hX, hY] at h
    rw [h.1, h.2]
    exact hTable bit i
  have hspan : (g : ℤ) ≤ span D := by exact_mod_cast hg
  rcases Xw_bit hD (by positivity : (0 : ℤ) ≤ g) hspan with hz | ho
  · exact ⟨false, hNative false hz⟩
  · exact ⟨true, hNative true ho⟩


/-- **The calibration of the composite source at a free grid.**  The source `F = ω.compose D` read
at the grid `g` is free; its words are those of the native tables (`h8_native_words_at_of_compiler`),
so `original_free_h8_calibration_at` calibrates it against the native zero model `L.zeroModel`, with
the common native stencil and gap of the pair laws. -/
theorem source_free_calibration_at
    {ω : MarkedInner} (hω : ω.IsLegalNonempty) {s t : ℤ} (hPhase : ω.IsPhases s t)
    (hp2 : 2 ≤ ω.period) {D : Diagram} (hD : IsConnectedSkew D) {g n : ℕ} (hg : g ≤ span D)
    (hBit : Xw D (g : ℤ) = Yw D (g : ℤ))
    (L R : H8NativeRead ω.width) (T : PowerSeries CohField) (cL cR : CohField)
    (hN : H8NativePairLaws (ω.period.toNat + ω.width) L R T cL cR)
    (hZ : NativeZeroTable ω s t L) (hO : NativeOneTable ω s t L)
    (hF : IsConnectedSkew (ω.compose D))
    (ht : (cellProfile (ω.compose D)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hg1 : 1 ≤ g) (hp : 0 < ω.period.toNat)
    (hfit : g * ω.period.toNat + 0 + (ω.width + 1) ≤ n + 1)
    (hGauge : ∀ k ≤ ω.width,
      (wholePhysicalCoframeCap (cellProfile (ω.compose D)).2 ht).coefficients k =
        PowerSeries.coeff k (L.gauge : PowerSeries CohField))
    (hf : FreeAt (ω.compose D) ω.period.toNat ω.width g) :
    FirstGridHeadCalibration (ω.period.toNat + ω.width)
      (cellStart (chartBeta (ω.compose D)) (ω.period.toNat + ω.width) (g * ω.period.toNat))
      ((wholePhysicalCoframeCap (cellProfile (ω.compose D)).2 ht).normalized.submatrix
        (strideWindow (by omega : g * ω.period.toNat + (ω.width + 1) ≤ n + 1))
        (strideWindow (by omega : g * ω.period.toNat + (ω.width + 1) ≤ n + 1)))
      L.zeroModel (h8CommonStart L R T) (h8CommonGap ω.width T) := by
  have hWords := h8_native_words_at_of_compiler hω hPhase hp2 hD hg hBit L (fun bit => by
    cases bit
    · exact hZ
    · exact hO)
  exact original_free_h8_calibration_at hF ht hg1 hp hfit L R T cL
    hN.left_scalar_omits hN.left_gap hGauge hf hWords
end
end SkewRestorationBash
