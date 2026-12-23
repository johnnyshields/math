/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedSourceBands

/-!
# The interior windows of a mixed (c) source are the cap window plus a first-row tensor

`mixed_c_source_interior_surgery_any` is `mixed_c_source_interior_surgery` with the all-east
hypothesis on the pin removed.  The board at an interior pin contains the cap rows whether the
step is live or not, since the cap rows exclude both marked rows \(s\) and \(t\); the live pin
is the cap with row \(s\) and column zero added, the non-live pin the cap with row \(t\) and
column zero added.  Either way the two normalized windows differ by a tensor supported in the first
output row.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- **The interior window of a mixed (c) source pin is the cap window plus a first-row tensor.**
The pin board has the flags of the pin words, whatever the coarse bit. -/
theorem mixed_c_source_interior_surgery_any {F : Diagram} {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew F) (hFTop : (cellProfile F).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width) (hwp : χ.ω.width < χ.ω.period.toNat)
    (hM : 0 < span χ.D)
    (cF : OrdinaryRibbonGridCuts F (span χ.D) χ.ω.period.toNat χ.ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D) :
    ∃ (B : OrdinaryGapBoard (physicalRawMatrix (χ.ω.width + 1)))
      (g : (PowerSeries CohField)ˣ),
      (∀ x : Fin (χ.ω.width + 1),
        (x ∈ B.rows ↔ Xw F ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1) ∧
        (x ∈ B.cols ↔ Yw F ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)) ∧
      oneTailBand ⟨F, hFTop⟩ χ.ω.period.toNat χ.ω.width j -
          oneTailBand ⟨F, hFTop⟩ χ.ω.period.toNat χ.ω.width 0 =
        Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField))
          (B.physicalInverse.row 0 ᵥ*
            (capSeriesGauge χ.ω.width g : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1))
              CohField)) := by
  have hD := hχ.1.1
  obtain ⟨hg, B, hB, hQ⟩ := tts_read_band_board hF hFTop hN hwp cF hj hjM
  obtain ⟨hg', C, hC, ⟨h0, hQ0⟩, hcr⟩ := tts_cap_board_words hF hFTop hN hwp hM cF
  have e0 : oneTailBand ⟨F, hFTop⟩ χ.ω.period.toNat χ.ω.width 0 =
      normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hg') C.physicalInverse := by
    have key : ∀ a : ℕ, a = 0 → noTailWindow (⟨F, hFTop⟩ : NoTailRead N) a (χ.ω.width + 1) =
        normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hg') C.physicalInverse := by
      intro a ha
      subst ha
      rw [noTailWindow, dite_eq_left h0]
      exact hQ0
    exact key _ (Nat.zero_mul _)
  obtain ⟨g, hgG, -⟩ := tts_gauge_series χ.ω.width
    (wholeCreationCoefficients (cellProfile F).2 hFTop) hg'
  have hX0 : Xw χ.D ((0 : ℕ) : ℤ) = 0 := Xw_zero _
  have hY0 : Yw χ.D ((0 : ℕ) : ℤ) = 1 := Yw_zero _
  have hrows : C.rows ⊆ B.rows := by
    intro x hx
    obtain ⟨h1, h2⟩ := (hC x).1.1 hx
    have wi := mixed_c_source_pin_words hχ hW hc hph hjM.le (k := x.val) (by omega)
    have w0 := mixed_c_source_pin_words hχ hW hc hph hM.le (j := 0) (k := x.val) (by omega)
    simp only [Nat.zero_mul, Nat.zero_add, hX0, hY0] at w0
    rw [(hB x).1] 
    rw [wi.1]
    rw [w0.1] at h2
    by_cases hs : (x.val : ℤ) = s
    · rw [ite_eq_left hs] at h2; omega
    · by_cases ht : (x.val : ℤ) = t
      · rw [ite_eq_right hs, ite_eq_left ht] at h2; omega
      · rw [ite_eq_right hs, ite_eq_right ht] at h2
        rw [ite_eq_right hs, ite_eq_right ht]; exact h2
  have hcols : B.cols ⊆ insert 0 C.cols := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      have h1 := (hB x).2.1 hx
      have wi := mixed_c_source_pin_words hχ hW hc hph hjM.le (k := x.val) (by omega)
      have w0 := mixed_c_source_pin_words hχ hW hc hph hM.le (j := 0) (k := x.val) (by omega)
      simp only [Nat.zero_mul, Nat.zero_add] at w0
      refine (hC x).2.2 ⟨?_, ?_⟩
      · exact Nat.pos_of_ne_zero (fun h => hx0 (Fin.ext h))
      · rw [w0.2, ← wi.2]; exact h1
  have h0cols : (0 : Fin (χ.ω.width + 1)) ∉ C.cols := by
    intro h
    have := ((hC 0).2.1 h).1
    simp at this
  have hr := mixed_first_cap_surgery_explicit C B g (by rw [hgG]; exact hcr) h0cols hrows hcols
  refine ⟨B, g, hB, ?_⟩
  rw [hQ, e0, ← hgG]
  exact hr

end SkewRestorationBash
