/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedMarkedStationary

/-!
# The marked source windows of a mixed (c) source, class by class

`mixed_c_source_marked_const` shows the interior marked windows of the source constant when every
interior step is east.  Without that hypothesis the windows are still determined by the bit of the
step they sit at: the forward window at site `j` is read at the step `j + 1`, the turned window at
the step `span D - (j + 1)`.  Two sites whose steps carry the same bit have the same window.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction SkewRibbonPeriod

/-- **Forward marked source windows of equal live bit agree.** -/
theorem mixed_c_source_marked_class_eq_forward {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    {j j' : ℕ} (hj : j < span χ.D - 1) (hj' : j' < span χ.D - 1)
    (hbit : ordinarySourceLiveBit χ.D ((j + 1 : ℕ) : ℤ) =
      ordinarySourceLiveBit χ.D ((j' + 1 : ℕ) : ℤ)) :
    noTailWindow (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
        (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1) =
      noTailWindow (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
        (χ.ω.period.toNat + j' * χ.ω.period.toNat) (χ.ω.width + 1) := by
  classical
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hF (H := χ.ω.compose χ.D) rfl
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have e1 : ∀ k : ℕ, χ.ω.period.toNat + k * χ.ω.period.toNat = (k + 1) * χ.ω.period.toNat := by
    intro k; rw [Nat.add_mul, one_mul, add_comm]
  rw [e1 j, e1 j']
  exact mixed_c_source_band_eq_of_bits hχ hW hc hI hph hF hNF hN cF (j := j + 1) (j' := j' + 1)
    (by omega) (by omega) (by omega) (by omega) hbit

/-- **Turned marked source windows of equal live bit agree.**  The turned window at site `j` is
read at the step `span D - (j + 1)`. -/
theorem mixed_c_source_marked_class_eq_turned {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    {j j' : ℕ} (hj : j < span χ.D - 1) (hj' : j' < span χ.D - 1)
    (hbit : ordinarySourceLiveBit χ.D ((span χ.D - (j + 1) : ℕ) : ℤ) =
      ordinarySourceLiveBit χ.D ((span χ.D - (j' + 1) : ℕ) : ℤ)) :
    noTailWindow (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
        (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1) =
      noTailWindow (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
        (χ.ω.period.toNat + j' * χ.ω.period.toNat) (χ.ω.width + 1) := by
  classical
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hF (H := χ.ω.compose χ.D) rfl
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hp0 : 0 < χ.ω.period.toNat := by omega
  have e1 : ∀ k : ℕ, χ.ω.period.toNat + k * χ.ω.period.toNat = (k + 1) * χ.ω.period.toNat := by
    intro k; rw [Nat.add_mul, one_mul, add_comm]
  have hband : ∀ k, noTailWindow (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
      (k * χ.ω.period.toNat) (χ.ω.width + 1) =
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
        χ.ω.width k := fun k => rfl
  rw [e1 j, e1 j', hband, hband]
  have hFc := isConnectedSkew_rotate hF
  have hspF : span (χ.ω.compose χ.D) = span χ.D * χ.ω.period.toNat + χ.ω.width := hFspan
  refine oneTailBand_eq_of_words (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) hFc cFr
    (by omega) (by omega) (by omega) (by omega) ?_ (fun i hi => by
      show i * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1
      have := Nat.mul_le_mul_right χ.ω.period.toNat (show i + 1 ≤ span χ.D by omega)
      rw [Nat.add_mul, one_mul] at this
      omega) hp0
  intro k hk
  have t2 := mixed_c_source_turned_words (χ := χ) (F := χ.ω.compose χ.D) hF hspF
    (j := j + 1) (k := k) (by omega) hk
  have t1 := mixed_c_source_turned_words (χ := χ) (F := χ.ω.compose χ.D) hF hspF
    (j := j' + 1) (k := k) (by omega) hk
  have e := mixed_c_source_pin_words_eq hχ hW hc hI hph (j := span χ.D - (j + 1))
    (j' := span χ.D - (j' + 1)) (by omega) (by omega) (by omega) (by omega) hbit
    (χ.ω.width - k) (by omega)
  show Xw (rotate (χ.ω.compose χ.D)) (((j + 1) * χ.ω.period.toNat + k : ℕ) : ℤ) =
      Xw (rotate (χ.ω.compose χ.D)) (((j' + 1) * χ.ω.period.toNat + k : ℕ) : ℤ) ∧
    Yw (rotate (χ.ω.compose χ.D)) (((j + 1) * χ.ω.period.toNat + k : ℕ) : ℤ) =
      Yw (rotate (χ.ω.compose χ.D)) (((j' + 1) * χ.ω.period.toNat + k : ℕ) : ℤ)
  rw [t2.1, t2.2, t1.1, t1.2]
  exact ⟨e.2, e.1⟩

end SkewRestorationBash
