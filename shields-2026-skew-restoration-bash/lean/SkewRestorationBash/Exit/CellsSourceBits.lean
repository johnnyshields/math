/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PureCellH8NativeWordsAt
import SkewRestorationBash.Exit.CellsTableBoards
import SkewRestorationBash.Exit.CellsRotateWords
import SkewRestorationBash.Exit.CellsFreeCuts
import SkewRestorationBash.OrdinaryPinchConsumer

/-!
# The coarse bits of a source at a free grid are equal

`source_free_calibration_at` takes `Xw D g = Yw D g`, the equality of the coarse row and column bits
of the outer at the grid `g`, as a premise.  It is a consequence of the two square cuts of the
composite at `g p` and `g p + w + 1` that a free grid carries (`freeAt_cuts`).

The prefix sum of the native table of `ω` at the ports `(a, b)` over the whole width is
`b - a` (`tableSum_width`): the lower copy `W` has height zero at its span, and each of the four
port conventions contributes `b - a`.  The cut at `g p` gives height one of the composite before the
head, the cut at `g p + w + 1` gives height one after it, and the heights differ by exactly that
prefix sum, so `b = a`.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewCoframeRigidity.Coframe (CohField)

noncomputable section

/-- **The prefix sum of a native table over the whole width.**  The column-minus-row sum of the
native words at ports `(a, b)` over `0 … w` is `b - a`, in each of the four cases. -/
theorem tableSum_width {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (a b : ℤ) : tableSum η s t a b η.widthZ = b - a := by
  have hWc : IsConnectedSkew η.W := hη.nonemptyMark.2.1
  have hsp : (span η.W : ℤ) = η.widthZ := rfl
  have h0 : hwd η.W η.widthZ = 0 := by rw [← hsp]; exact hwd_span hWc
  have hw0 : (0 : ℤ) ≤ η.widthZ := Int.natCast_nonneg _
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  rcases hcase : η.case with _ | _ | _ | _
  · rw [tableSum_a hη hph hcase a b _ hw0, h0]
    split_ifs <;> omega
  · rw [tableSum_b hη hph hcase a b _ hw0, h0]
    split_ifs <;> omega
  · rw [tableSum_c hη hph (phases_ne_of_mixed hη hph (Or.inl hcase)) hcase a b _ hw0, h0]
    split_ifs <;> omega
  · rw [tableSum_d hη hph (phases_ne_of_mixed hη hph (Or.inr hcase)) hcase a b _ hw0, h0]
    split_ifs <;> omega

/-- **The coarse bits of the outer at a grid with both square cuts of the composite are equal.** -/
theorem source_bits_eq_of_cuts {ω : MarkedInner} (hω : ω.IsLegalNonempty) {s t : ℤ}
    (hPhase : ω.IsPhases s t) (hp : 2 ≤ ω.period) {D : Diagram} (hD : IsConnectedSkew D)
    {g : ℕ} (hg1 : 1 ≤ g) (hg : g < span D) (hF : IsConnectedSkew (ω.compose D))
    (c1 : HasPhysicalSquareCutBefore (ω.compose D) (g * ω.period.toNat))
    (c2 : HasPhysicalSquareCutBefore (ω.compose D) (g * ω.period.toNat + ω.width + 1)) :
    Xw D (g : ℤ) = Yw D (g : ℤ) := by
  have hpc : (ω.period.toNat : ℤ) = ω.period := Int.toNat_of_nonneg hω.1.period_pos.le
  have hpn : 0 < ω.period.toNat := by have := hω.1.period_pos; omega
  have hFSpan : span (ω.compose D) = span D * ω.period.toNat + ω.width := by
    have h := MarkedInner.span_compose hD hω.1
    rw [← hpc] at h
    exact_mod_cast h
  set N0 := g * ω.period.toNat with hN0
  have hN0pos : 1 ≤ N0 := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hN0le : N0 + ω.width < span (ω.compose D) := by
    have : g * ω.period.toNat < span D * ω.period.toNat := Nat.mul_lt_mul_of_pos_right hg hpn
    rw [hFSpan]; omega
  -- heights before and after the head
  have hb : hwd (ω.compose D) ((N0 - 1 : ℕ) : ℤ) = 1 := by
    have := (physical_square_cut_after_iff_word_height hF (w := N0 - 1) (by omega)).mp
      (by rwa [show N0 - 1 + 1 = N0 by omega])
    exact this
  have ha : hwd (ω.compose D) ((N0 + ω.width : ℕ) : ℤ) = 1 := by
    exact (physical_square_cut_after_iff_word_height hF (w := N0 + ω.width) hN0le).mp
      (by rwa [show N0 + ω.width + 1 = g * ω.period.toNat + ω.width + 1 by rfl] at c2 ⊢)
  -- the words of the composite in the head are the native words
  have hwords (c : ℕ) (hc : c ≤ ω.width) :
      Xw (ω.compose D) ((N0 + c : ℕ) : ℤ) =
          nativeGridRowWord ω s t (c : ℤ) (Xw D g) (Yw D g) ∧
        Yw (ω.compose D) ((N0 + c : ℕ) : ℤ) =
          nativeGridColWord ω s t (c : ℤ) (Xw D g) (Yw D g) := by
    have hwi : (c : ℤ) ≤ ω.widthZ := by
      change (c : ℤ) ≤ (ω.width : ℤ)
      exact_mod_cast hc
    have h := native_grid_all_closed_words hω hPhase hp hD (j := (g : ℤ)) (x := c)
      (by positivity) (by exact_mod_cast hg.le) (by positivity) hwi
    have e : ((N0 + c : ℕ) : ℤ) = (g : ℤ) * ω.period + c := by
      rw [hN0]; push_cast; rw [hpc]
    rw [e]
    exact h
  -- the height of the composite along the head is the table sum
  have hstep (c : ℕ) (hc : c ≤ ω.width) :
      hwd (ω.compose D) ((N0 + c : ℕ) : ℤ) =
        hwd (ω.compose D) ((N0 - 1 : ℕ) : ℤ) + tableSum ω s t (Xw D g) (Yw D g) (c : ℤ) := by
    induction c with
    | zero =>
      have e : ((N0 + 0 : ℕ) : ℤ) = ((N0 - 1 : ℕ) : ℤ) + 1 := by
        push_cast; omega
      have h' := hwords 0 (Nat.zero_le _)
      rw [e] at h'
      rw [e, hwd_succ _ (by omega), h'.1, h'.2, Nat.cast_zero, tableSum_zero]
    | succ k ih =>
      have ih' := ih (by omega)
      have e : ((N0 + (k + 1) : ℕ) : ℤ) = ((N0 + k : ℕ) : ℤ) + 1 := by push_cast; ring
      rw [e, hwd_succ _ (by positivity), ih']
      have h := hwords (k + 1) hc
      rw [show ((N0 + (k + 1) : ℕ) : ℤ) = ((N0 + k : ℕ) : ℤ) + 1 from e] at h
      rw [h.1, h.2, Nat.cast_succ, tableSum_succ _ _ _ _ _ (by positivity)]
      ring
  have hsum := hstep ω.width le_rfl
  rw [ha, hb, show ((ω.width : ℕ) : ℤ) = ω.widthZ from rfl, tableSum_width hω hPhase] at hsum
  omega

/-- **A source free at a grid has equal coarse bits there.** -/
theorem source_bit_of_free {ω : MarkedInner} (hω : ω.IsLegalNonempty) {s t : ℤ}
    (hPhase : ω.IsPhases s t) (hp : 2 ≤ ω.period) {D : Diagram} (hD : IsConnectedSkew D)
    {g : ℕ} (hg1 : 1 ≤ g) (hg : g < span D) (hF : IsConnectedSkew (ω.compose D))
    (hf : FreeAt (ω.compose D) ω.period.toNat ω.width g) :
    Xw D (g : ℤ) = Yw D (g : ℤ) := by
  obtain ⟨c1, c2⟩ := freeAt_cuts hg1 hf
  exact source_bits_eq_of_cuts hω hPhase hp hD hg1 hg hF c1 c2

/-- **The calibration of the composite source at a free grid, with the equality of the coarse
bits derived.**  `source_free_calibration_at` without its premise `Xw D g = Yw D g`: the free
grid's two square cuts give it (`source_bit_of_free`), and the fit of the head gives
`g < span D`. -/
theorem source_free_calibration_at_of_free
    {ω : MarkedInner} (hω : ω.IsLegalNonempty) {s t : ℤ} (hPhase : ω.IsPhases s t)
    (hp2 : 2 ≤ ω.period) {D : Diagram} (hD : IsConnectedSkew D) {g n : ℕ}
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
  have hpc : (ω.period.toNat : ℤ) = ω.period := Int.toNat_of_nonneg hω.1.period_pos.le
  have hFSpan : span (ω.compose D) = span D * ω.period.toNat + ω.width := by
    have h := MarkedInner.span_compose hD hω.1
    rw [← hpc] at h
    exact_mod_cast h
  have htop : span (ω.compose D) = n + 1 := by
    have h := SkewRibbonPeriod.span_eq_xi_zero hF
    rw [ht] at h
    exact_mod_cast h
  have hg : g < span D := by
    have h1 : g * ω.period.toNat < span D * ω.period.toNat := by omega
    exact lt_of_mul_lt_mul_right h1 (Nat.zero_le _)
  exact source_free_calibration_at hω hPhase hp2 hD hg.le
    (source_bit_of_free hω hPhase hp2 hD hg1 hg hF hf) L R T cL cR hN hZ hO hF ht hg1 hp hfit
    hGauge hf

end
end SkewRestorationBash
