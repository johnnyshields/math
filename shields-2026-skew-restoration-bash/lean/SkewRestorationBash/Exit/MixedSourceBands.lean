/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSourceBand
import SkewRestorationBash.Exit.StraightHeadBandWordsBC
import SkewRestorationBash.Exit.StraightHeadCarried
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpCandidateGap
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpCapWords
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpPair
import SkewRestorationBash.Exit.MixedFirstCapSurgery

/-!
# Mixed source pins with the same coarse bit have the same band

In the all-east mixed (c) source the closed words of an interior window depend on the pin only
through the coarse words \(X_D(j)\), \(Y_D(j)\) at the two contact phases
(`a27geometry:head-table`).
On a ribbon outer these two words agree at an interior pin, so two interior pins with the same
coarse step bit carry the same window words and hence the same band.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- On a ribbon outer the row and column coarse words agree at an interior pin. -/
theorem ribbon_Yw_eq_Xw {D : Diagram} (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅) {j : ℕ} (hj : 0 < j) (hjM : j < span D) :
    Yw D (j : ℤ) = Xw D (j : ℤ) := by
  have h1 : (1 : ℤ) ≤ j := by exact_mod_cast hj
  have h2 : (j : ℤ) < span D := by exact_mod_cast hjM
  rw [Yw_of_mem h1 h2, Xw_of_mem h1 h2]
  exact SkewRibbonPeriod.words_eq_of_ribbon hD hI h1 h2

/-- **Forward mixed (c) source pins.**  At an interior pin of the source of a mixed (c) chart,
every closed word of the window is read from the head table: the row word at the lower contact
is the coarse row word, the row word at the upper contact is the complement of the coarse column
word, and every other word is the mark's own. -/
theorem mixed_c_source_pin_words {F : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F)
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) {j : ℕ} (hjM : j ≤ span χ.D) {k : ℕ}
    (hk : k ≤ χ.ω.width) :
    Xw F ((j * χ.ω.period.toNat + k : ℕ) : ℤ) =
      (if (k : ℤ) = s then Xw χ.D j else if (k : ℤ) = t then 1 - Yw χ.D j
        else Xw χ.ω.W k) ∧
    Yw F ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw χ.ω.W k := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hD := hχ.1.1
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]; exact_mod_cast hχ.1.two_le_period
  have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := hω.1.period_toNat_cast
  have hA : IsConnectedSkew (χ.ω.compose χ.D) := hω.1.isConnectedSkew_compose hD
  have hkZ : (k : ℤ) ≤ χ.ω.widthZ := by
    change (k : ℤ) ≤ (χ.ω.width : ℤ); exact_mod_cast hk
  have h := terminal_mixed_c_native_band_words hω hc hph hp2 hD (j := (j : ℤ)) (x := (k : ℤ))
    (by positivity) (by exact_mod_cast hjM) (by positivity) hkZ
  have hspan : (span (χ.ω.compose χ.D) : ℤ) = (span χ.D : ℤ) * χ.ω.period + χ.ω.widthZ :=
    MarkedInner.span_compose_Z hω.1 hD
  have hpos : 0 < χ.ω.period := by omega
  have hjle : ((j * χ.ω.period.toNat + k : ℕ) : ℤ) ≤ (span (χ.ω.compose χ.D) : ℤ) := by
    rw [hspan]
    push_cast
    rw [hpZ]
    have : (j : ℤ) ≤ span χ.D := by exact_mod_cast hjM
    have hk' : (k : ℤ) ≤ χ.ω.width := by exact_mod_cast hk
    have hwz : (χ.ω.widthZ : ℤ) = χ.ω.width := rfl
    nlinarith
  obtain ⟨v, hv⟩ := hχ.2.1
  have htr := translate_words_closed hA v (x := ((j * χ.ω.period.toNat + k : ℕ) : ℤ))
    (by positivity) hjle
  have hvt : F = translate v (χ.ω.compose χ.D) := hv
  rw [hvt, htr.1, htr.2]
  have hcast : ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = (j : ℤ) * χ.ω.period + (k : ℤ) := by
    push_cast; rw [hpZ]
  rw [hcast]
  exact h

/-- Forward mixed (c) source pins with equal coarse bits have equal window words. -/
theorem mixed_c_source_pin_words_eq {F : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F)
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) {j j' : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hj' : 0 < j') (hj'M : j' < span χ.D)
    (hbit : ordinarySourceLiveBit χ.D j = ordinarySourceLiveBit χ.D j') :
    ∀ k : ℕ, k ≤ χ.ω.width →
      Xw F ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw F ((j' * χ.ω.period.toNat + k : ℕ) : ℤ) ∧
      Yw F ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw F ((j' * χ.ω.period.toNat + k : ℕ) : ℤ) := by
  intro k hk
  have hD := hχ.1.1
  have h := mixed_c_source_pin_words hχ hW hc hph hjM.le hk
  have h' := mixed_c_source_pin_words hχ hW hc hph hj'M.le hk
  have hx : Xw χ.D (j : ℤ) = Xw χ.D (j' : ℤ) := by
    have a := Xw_bit hD (by positivity : (0 : ℤ) ≤ j) (by exact_mod_cast hjM.le)
    have b := Xw_bit hD (by positivity : (0 : ℤ) ≤ j') (by exact_mod_cast hj'M.le)
    unfold ordinarySourceLiveBit at hbit
    rcases a with a | a <;> rcases b with b | b <;> simp [a, b] at hbit ⊢
  have hy : Yw χ.D (j : ℤ) = Yw χ.D (j' : ℤ) := by
    rw [ribbon_Yw_eq_Xw hD hI hj hjM, ribbon_Yw_eq_Xw hD hI hj' hj'M, hx]
  rw [h.1, h.2, h'.1, h'.2, hx, hy]
  exact ⟨rfl, rfl⟩

/-- **Forward mixed (c) source pins with equal coarse bits have equal bands.** -/
theorem mixed_c_source_band_eq_of_bits {F : Diagram} {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew F) (hNF : span F = N + 1)
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width)
    (cF : OrdinaryRibbonGridCuts F (span χ.D) χ.ω.period.toNat χ.ω.width)
    {j j' : ℕ} (hj : 0 < j) (hjM : j < span χ.D) (hj' : 0 < j') (hj'M : j' < span χ.D)
    (hbit : ordinarySourceLiveBit χ.D j = ordinarySourceLiveBit χ.D j') :
    oneTailBand (oneTailOriginalRead F hF hNF false) χ.ω.period.toNat χ.ω.width j =
      oneTailBand (oneTailOriginalRead F hF hNF false) χ.ω.period.toNat χ.ω.width j' := by
  have hd : (oneTailOriginalRead F hF hNF false).diagram = F := by simp [oneTailOriginalRead]
  have hp0 : 0 < χ.ω.period.toNat := by
    have h2 : 2 ≤ χ.ω.period.toNat := hχ.1.two_le_period
    omega
  apply oneTailBand_eq_of_words (oneTailOriginalRead F hF hNF false) (by rw [hd]; exact hF)
    (by rw [hd]; exact cF) hj hj' hjM hj'M
  · intro k hk
    rw [hd]
    exact mixed_c_source_pin_words_eq hχ hW hc hI hph hj hjM hj' hj'M hbit k hk
  · intro i hi
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show i + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  · exact hp0

/-- **The interior window of the all-east mixed (c) source is the cap window plus a first-row
tensor.**  At an interior pin with zero coarse bit the window board is the native zero board
(rows \((R\setminus\{s\})\cup\{t\}\), the columns of the mark); the first window deletes column
zero and row \(t\), so in the cap gauge of the whole the two normalized windows differ by a
tensor supported in the first output row. -/
theorem mixed_c_source_interior_surgery {F : Diagram} {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew F) (hFTop : (cellProfile F).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width) (hwp : χ.ω.width < χ.ω.period.toNat)
    (hM : 0 < span χ.D)
    (cF : OrdinaryRibbonGridCuts F (span χ.D) χ.ω.period.toNat χ.ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hbit : ordinarySourceLiveBit χ.D j = false) :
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
  have hX : Xw χ.D (j : ℤ) = 0 := by
    have a := Xw_bit hD (by positivity : (0 : ℤ) ≤ j) (by exact_mod_cast hjM.le)
    unfold ordinarySourceLiveBit at hbit
    rcases a with a | a
    · exact a
    · simp [a] at hbit
  have hY : Yw χ.D (j : ℤ) = 0 := by
    rw [ribbon_Yw_eq_Xw hD hI hj hjM, hX]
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
