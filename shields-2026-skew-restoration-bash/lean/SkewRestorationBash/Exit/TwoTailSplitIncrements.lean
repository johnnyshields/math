/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitFlagMoves
import SkewRestorationBash.Exit.MixedSourceBands
import SkewRestorationBash.Exit.MixedSourceFirstRow
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpCandidateGap
import SkewRestorationBash.Exit.MixedSourceTurned

/-!
# The source windows of a two-tail source with every interior pin zero

At a zero-bit interior pin the forward source board is the first window with the column `t`
replaced by the column `0`: the rows of the first window are the pin rows, and the pin columns are
the cap columns and the column `0`.  So in the cap gauge of the whole the pin band minus the first
band is a tensor supported in the first output row (`mixed_first_cap_surgery_explicit`), whose row
ends at the first square cut of the pin board.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The words of a zero-bit forward pin and of the first window of a two-tail source.** -/
theorem tts_split_source_words {χ : Chart} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hph : χ.ω.IsPhases s t) {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hz : ordinarySourceLiveBit χ.D j = false) :
    (∀ k : ℕ, k ≤ χ.ω.width →
      Xw (χ.ω.compose χ.D) ((j * χ.ω.period.toNat + k : ℕ) : ℤ) =
          Xw χ.ω.W (k : ℤ) - (if (k : ℤ) = s then 1 else 0) ∧
        Yw (χ.ω.compose χ.D) ((j * χ.ω.period.toNat + k : ℕ) : ℤ) =
          Yw χ.ω.W (k : ℤ) - (if (k : ℤ) = t then 1 else 0)) ∧
    (∀ k : ℕ, k ≤ χ.ω.width →
      Xw (χ.ω.compose χ.D) (k : ℤ) = Xw χ.ω.W (k : ℤ) - (if (k : ℤ) = s then 1 else 0) ∧
        Yw (χ.ω.compose χ.D) (k : ℤ) = Yw χ.ω.W (k : ℤ)) := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hpZ : (χ.ω.period.toNat : ℤ) = χ.period := hω.1.period_toNat_cast
  have hbit : Xw χ.D (j : ℤ) = 0 := by
    have hne : Xw χ.D (j : ℤ) ≠ 1 := fun h => by
      have : ordinarySourceLiveBit χ.D j = true := decide_eq_true h
      rw [hz] at this; exact Bool.false_ne_true this
    rcases Xw_bit hD (k := (j : ℤ)) (by positivity) (by exact_mod_cast hjM.le) with h | h
    · exact h
    · exact absurd h hne
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have h := two_tail_source_pin_flags hχ hW hHH hI hph (j := j) hj hjM (c := (k : ℤ))
      (by positivity) (by change (k : ℤ) ≤ (χ.ω.width : ℤ); exact_mod_cast hk)
    simp only [Nat.cast_add, Nat.cast_mul, hpZ]
    rw [h.1, h.2, hbit]
    simp
  · exact ordinary_first_mark_closed_words hω hHH hp2 hph hD (k := (k : ℤ)) (by positivity)
      (by change (k : ℤ) ≤ (χ.ω.width : ℤ); exact_mod_cast hk) |> fun h => ⟨h.1, h.2⟩

/-- **The forward pin band of a zero-bit pin minus the first band is a first-row tensor.** -/
theorem tts_split_source_interior_surgery {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hph : χ.ω.IsPhases s t) (_ht : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D))
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width) (hwp : χ.ω.width < χ.ω.period.toNat)
    (hM : 0 < span χ.D)
    (cF : OrdinaryRibbonGridCuts (χ.ω.compose χ.D) (span χ.D) χ.ω.period.toNat χ.ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hbit : ordinarySourceLiveBit χ.D j = false) :
    ∃ (B : OrdinaryGapBoard (physicalRawMatrix (χ.ω.width + 1)))
      (g : (PowerSeries CohField)ˣ),
      (∀ x : Fin (χ.ω.width + 1),
        (x ∈ B.rows ↔ Xw (χ.ω.compose χ.D) ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1) ∧
        (x ∈ B.cols ↔ Yw (χ.ω.compose χ.D) ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)) ∧
      oneTailBand ⟨χ.ω.compose χ.D, hFTop⟩ χ.ω.period.toNat χ.ω.width j -
          oneTailBand ⟨χ.ω.compose χ.D, hFTop⟩ χ.ω.period.toNat χ.ω.width 0 =
        Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField))
          (B.physicalInverse.row 0 ᵥ*
            (capSeriesGauge χ.ω.width g : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1))
              CohField)) := by
  classical
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  obtain ⟨hg, B, hB, hQ⟩ := tts_read_band_board hF hFTop hN hwp cF hj hjM
  obtain ⟨hg', C, hC, ⟨h0, hQ0⟩, hcr⟩ := tts_cap_board_words hF hFTop hN hwp hM cF
  have e0 : oneTailBand ⟨χ.ω.compose χ.D, hFTop⟩ χ.ω.period.toNat χ.ω.width 0 =
      normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hg') C.physicalInverse := by
    have key : ∀ a : ℕ, a = 0 → noTailWindow (⟨χ.ω.compose χ.D, hFTop⟩ : NoTailRead N) a
        (χ.ω.width + 1) =
        normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hg') C.physicalInverse := by
      intro a ha
      subst ha
      rw [noTailWindow, dite_eq_left h0]
      exact hQ0
    exact key _ (Nat.zero_mul _)
  obtain ⟨g, hgG, -⟩ := tts_gauge_series χ.ω.width
    (wholeCreationCoefficients (cellProfile (χ.ω.compose χ.D)).2 hFTop) hg'
  obtain ⟨wpin, wcap⟩ := tts_split_source_words hχ hW hHH hI hph hj hjM hbit
  have hrows : C.rows ⊆ B.rows := by
    intro x hx
    obtain ⟨h1, h2⟩ := (hC x).1.1 hx
    have wi := wpin x.val (by have := x.isLt; omega)
    have w0 := wcap x.val (by have := x.isLt; omega)
    rw [(hB x).1, wi.1]
    rw [w0.1] at h2
    exact h2
  have hcols : B.cols ⊆ insert 0 C.cols := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      have h1 := (hB x).2.1 hx
      have wi := wpin x.val (by have := x.isLt; omega)
      have w0 := wcap x.val (by have := x.isLt; omega)
      rw [wi.2] at h1
      have hb := Yw_bit hWc (k := (x.val : ℤ)) (by positivity) (by
        have := x.isLt
        have : (span χ.ω.W : ℤ) = χ.ω.width := rfl
        omega)
      have hxt : Yw χ.ω.W (x.val : ℤ) = 1 := by
        by_cases hxe : (x.val : ℤ) = t
        · rw [ite_eq_left hxe] at h1; omega
        · rw [ite_eq_right hxe] at h1; omega
      refine (hC x).2.2 ⟨?_, ?_⟩
      · exact Nat.pos_of_ne_zero (fun h => hx0 (Fin.ext h))
      · rw [w0.2]; exact hxt
  have h0cols : (0 : Fin (χ.ω.width + 1)) ∉ C.cols := by
    intro h
    have := ((hC 0).2.1 h).1
    simp at this
  have hr := mixed_first_cap_surgery_explicit C B g (by rw [hgG]; exact hcr) h0cols hrows hcols
  refine ⟨B, g, hB, ?_⟩
  rw [hQ, e0, ← hgG]
  exact hr

/-- **The turned pin band of a zero-bit pin minus the turned first band is a first-row tensor.**
The turned pin `k` is the reflection of the forward pin `M - k`, which has coarse bit zero. -/
theorem tts_split_source_turned_surgery {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hph : χ.ω.IsPhases s t) (_ht : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D))
    (hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width) (hwp : χ.ω.width < χ.ω.period.toNat)
    (hM : 0 < span χ.D)
    (cFr : OrdinaryRibbonGridCuts (rotate (χ.ω.compose χ.D)) (span χ.D) χ.ω.period.toNat
      χ.ω.width)
    {k : ℕ} (hk : 0 < k) (hkM : k < span χ.D)
    (hbit : ordinarySourceLiveBit χ.D ((span χ.D - k : ℕ) : ℤ) = false)
    (hNF : span (χ.ω.compose χ.D) = N + 1) :
    ∃ (B : OrdinaryGapBoard (physicalRawMatrix (χ.ω.width + 1)))
      (g : (PowerSeries CohField)ˣ),
      (∀ x : Fin (χ.ω.width + 1),
        (x ∈ B.rows ↔ Xw (rotate (χ.ω.compose χ.D))
          ((k * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1) ∧
        (x ∈ B.cols ↔ Yw (rotate (χ.ω.compose χ.D))
          ((k * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)) ∧
      oneTailBand ⟨rotate (χ.ω.compose χ.D), hGr⟩ χ.ω.period.toNat χ.ω.width k -
          oneTailBand ⟨rotate (χ.ω.compose χ.D), hGr⟩ χ.ω.period.toNat χ.ω.width 0 =
        Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField))
          (B.physicalInverse.row 0 ᵥ*
            (capSeriesGauge χ.ω.width g : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1))
              CohField)) := by
  classical
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hD := hχ.1.1
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hFs : span (χ.ω.compose χ.D) = span χ.D * χ.ω.period.toNat + χ.ω.width := by
    rw [hNF]; exact hN
  have hrF : IsConnectedSkew (rotate (χ.ω.compose χ.D)) := isConnectedSkew_rotate hF
  obtain ⟨hg, B, hB, hQ⟩ := tts_read_band_board hrF hGr hN hwp cFr hk hkM
  obtain ⟨hg', C, hC, ⟨h0, hQ0⟩, hcr⟩ := tts_cap_board_words hrF hGr hN hwp hM cFr
  have e0 : oneTailBand ⟨rotate (χ.ω.compose χ.D), hGr⟩ χ.ω.period.toNat χ.ω.width 0 =
      normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hg') C.physicalInverse := by
    have key : ∀ a : ℕ, a = 0 →
        noTailWindow (⟨rotate (χ.ω.compose χ.D), hGr⟩ : NoTailRead N) a (χ.ω.width + 1) =
        normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hg') C.physicalInverse := by
      intro a ha
      subst ha
      rw [noTailWindow, dite_eq_left h0]
      exact hQ0
    exact key _ (Nat.zero_mul _)
  obtain ⟨g, hgG, -⟩ := tts_gauge_series χ.ω.width
    (wholeCreationCoefficients (cellProfile (rotate (χ.ω.compose χ.D))).2 hGr) hg'
  have hj'0 : 0 < span χ.D - k := by omega
  have hj'M : span χ.D - k < span χ.D := by omega
  obtain ⟨wpin, -⟩ := tts_split_source_words hχ hW hHH hI hph hj'0 hj'M hbit
  have hwd : (χ.ω.widthZ : ℤ) = χ.ω.width := rfl
  have hY := fun x : ℕ => Yw_bit hWc (k := (x : ℤ)) (by positivity)
  -- the words of the turned pin
  have Wi : ∀ x : Fin (χ.ω.width + 1),
      Xw (rotate (χ.ω.compose χ.D)) ((k * χ.ω.period.toNat + x.val : ℕ) : ℤ) =
        Yw χ.ω.W (((χ.ω.width - x.val : ℕ)) : ℤ) -
          (if ((χ.ω.width - x.val : ℕ) : ℤ) = t then 1 else 0) ∧
      Yw (rotate (χ.ω.compose χ.D)) ((k * χ.ω.period.toNat + x.val : ℕ) : ℤ) =
        Xw χ.ω.W (((χ.ω.width - x.val : ℕ)) : ℤ) -
          (if ((χ.ω.width - x.val : ℕ) : ℤ) = s then 1 else 0) := by
    intro x
    have T := mixed_c_source_turned_words hF hFs hkM.le (k := x.val) (by omega)
    have P := wpin (χ.ω.width - x.val) (by omega)
    rw [T.1, T.2, P.1, P.2]
    exact ⟨rfl, rfl⟩
  -- the words of the turned first window
  have W0 : ∀ x : Fin (χ.ω.width + 1),
      Xw (rotate (χ.ω.compose χ.D)) (x.val : ℤ) =
        Yw χ.ω.W (((χ.ω.width - x.val : ℕ)) : ℤ) -
          (if ((χ.ω.width - x.val : ℕ) : ℤ) = t then 1 else 0) ∧
      Yw (rotate (χ.ω.compose χ.D)) (x.val : ℤ) =
        Xw χ.ω.W (((χ.ω.width - x.val : ℕ)) : ℤ) := by
    intro x
    have hx := x.isLt
    have he := ordinary_turned_first_mark_closed_words hω hHH hp2 hph hD
      (k := ((χ.ω.width - x.val : ℕ) : ℤ)) (by positivity)
      (by change ((χ.ω.width - x.val : ℕ) : ℤ) ≤ (χ.ω.width : ℤ); omega)
    have hn : (χ.ω.widthZ : ℤ) - ((χ.ω.width - x.val : ℕ) : ℤ) = (x.val : ℤ) := by
      rw [hwd, Nat.cast_sub (by omega)]; ring
    rw [hn] at he
    exact he
  have hrows : C.rows ⊆ B.rows := by
    intro x hx
    obtain ⟨-, h2⟩ := (hC x).1.1 hx
    apply (hB x).1.2
    rw [(Wi x).1]
    rw [(W0 x).1] at h2
    exact h2
  have hcols : B.cols ⊆ insert 0 C.cols := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      have h1 := (hB x).2.1 hx
      rw [(Wi x).2] at h1
      apply (hC x).2.2
      refine ⟨Nat.pos_of_ne_zero (fun h => hx0 (Fin.ext h)), ?_⟩
      rw [(W0 x).2]
      have hb := Xw_bit hWc (k := (((χ.ω.width - x.val : ℕ)) : ℤ)) (by positivity) (by
        have := x.isLt
        have : (span χ.ω.W : ℤ) = χ.ω.width := rfl
        omega)
      by_cases ha : ((χ.ω.width - x.val : ℕ) : ℤ) = s
      · rw [ite_eq_left ha] at h1; omega
      · rw [ite_eq_right ha] at h1; omega
  have h0cols : (0 : Fin (χ.ω.width + 1)) ∉ C.cols := by
    intro h
    have := ((hC 0).2.1 h).1
    simp at this
  have hr := mixed_first_cap_surgery_explicit C B g (by rw [hgG]; exact hcr) h0cols hrows hcols
  refine ⟨B, g, hB, ?_⟩
  rw [hQ, e0, ← hgG]
  exact hr

/-- **Zero-bit pins of the forward source have equal bands.** -/
theorem tts_split_source_band_eq {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D))
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width) (hwp : χ.ω.width < χ.ω.period.toNat)
    (cF : OrdinaryRibbonGridCuts (χ.ω.compose χ.D) (span χ.D) χ.ω.period.toNat χ.ω.width)
    {j j' : ℕ} (hj : 0 < j) (hjM : j < span χ.D) (hj' : 0 < j') (hj'M : j' < span χ.D)
    (hbj : ordinarySourceLiveBit χ.D j = false) (hbj' : ordinarySourceLiveBit χ.D j' = false) :
    oneTailBand ⟨χ.ω.compose χ.D, hFTop⟩ χ.ω.period.toNat χ.ω.width j =
      oneTailBand ⟨χ.ω.compose χ.D, hFTop⟩ χ.ω.period.toNat χ.ω.width j' := by
  classical
  obtain ⟨hg, B, hB, hQ⟩ := tts_read_band_board hF hFTop hN hwp cF hj hjM
  obtain ⟨hg', B', hB', hQ'⟩ := tts_read_band_board hF hFTop hN hwp cF hj' hj'M
  obtain ⟨wp, -⟩ := tts_split_source_words hχ hW hHH hI hph hj hjM hbj
  obtain ⟨wp', -⟩ := tts_split_source_words hχ hW hHH hI hph hj' hj'M hbj'
  have hr : B.rows = B'.rows := by
    ext x
    rw [(hB x).1, (hB' x).1, (wp x.val (by have := x.isLt; omega)).1,
      (wp' x.val (by have := x.isLt; omega)).1]
  have hc : B.cols = B'.cols := by
    ext x
    rw [(hB x).2, (hB' x).2, (wp x.val (by have := x.isLt; omega)).2,
      (wp' x.val (by have := x.isLt; omega)).2]
  rw [hQ, hQ']
  exact normalized_inverse_eq_of_board_flags B B' _ hr hc

/-- **The first row of the forward increment ends at the first square cut of the pin board.** -/
theorem tts_split_source_first_row_support {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hph : χ.ω.IsPhases s t) (ht : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D))
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width) (hwp : χ.ω.width < χ.ω.period.toNat)
    (hM : 0 < span χ.D)
    (cF : OrdinaryRibbonGridCuts (χ.ω.compose χ.D) (span χ.D) χ.ω.period.toNat χ.ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hbit : ordinarySourceLiveBit χ.D j = false) {L : ℕ} (hL : 0 < L)
    (hsplit : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Xw (χ.ω.compose χ.D) ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Yw (χ.ω.compose χ.D) ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card) :
    ∃ r : Fin (χ.ω.width + 1) → CohField,
      oneTailBand ⟨χ.ω.compose χ.D, hFTop⟩ χ.ω.period.toNat χ.ω.width j -
          oneTailBand ⟨χ.ω.compose χ.D, hFTop⟩ χ.ω.period.toNat χ.ω.width 0 =
        Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) r ∧
      ∀ b : Fin (χ.ω.width + 1), L ≤ b.val → r b = 0 := by
  classical
  obtain ⟨B, g, hB, heq⟩ := tts_split_source_interior_surgery hχ hW hHH hI hph ht hF hFTop hN hwp
    hM cF hj hjM hbit
  refine ⟨_, heq, fun b hb => ?_⟩
  have hp := board_prefix_counts_of_flags B
    (fun x => Xw (χ.ω.compose χ.D) ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)
    (fun x => Yw (χ.ω.compose χ.D) ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1) hB hsplit
  exact board_first_row_gauge_vanish B g hL hp ⟨b.val, b.isLt⟩ hb

/-- **The first row of the turned increment ends at the first square cut of the turned board.** -/
theorem tts_split_source_turned_first_row_support {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hph : χ.ω.IsPhases s t) (ht : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D))
    (hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width) (hwp : χ.ω.width < χ.ω.period.toNat)
    (hM : 0 < span χ.D)
    (cFr : OrdinaryRibbonGridCuts (rotate (χ.ω.compose χ.D)) (span χ.D) χ.ω.period.toNat
      χ.ω.width)
    {k : ℕ} (hk : 0 < k) (hkM : k < span χ.D)
    (hbit : ordinarySourceLiveBit χ.D ((span χ.D - k : ℕ) : ℤ) = false) {L : ℕ} (hL : 0 < L)
    (hsplit : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧
          Xw (rotate (χ.ω.compose χ.D)) ((k * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧
          Yw (rotate (χ.ω.compose χ.D)) ((k * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card)
    (hNF : span (χ.ω.compose χ.D) = N + 1) :
    ∃ y : Fin (χ.ω.width + 1) → CohField,
      oneTailBand ⟨rotate (χ.ω.compose χ.D), hGr⟩ χ.ω.period.toNat χ.ω.width k -
          oneTailBand ⟨rotate (χ.ω.compose χ.D), hGr⟩ χ.ω.period.toNat χ.ω.width 0 =
        Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) y ∧
      ∀ b : Fin (χ.ω.width + 1), L ≤ b.val → y b = 0 := by
  classical
  obtain ⟨B, g, hB, heq⟩ := tts_split_source_turned_surgery hχ hW hHH hI hph ht hF hGr hN hwp hM
    cFr hk hkM hbit hNF
  refine ⟨_, heq, fun b hb => ?_⟩
  have hp := board_prefix_counts_of_flags B
    (fun x => Xw (rotate (χ.ω.compose χ.D)) ((k * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)
    (fun x => Yw (rotate (χ.ω.compose χ.D)) ((k * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1) hB hsplit
  exact board_first_row_gauge_vanish B g hL hp ⟨b.val, b.isLt⟩ hb

/-- **The source windows along the grid, all-east two-tail source.**  For a source with every
interior coarse bit zero whose forward and turned interior boards have equal flag counts before
`L` and `L'`, the forward windows at the interior pins agree, and between any two sites
`j ≤ j + t ≤ M` the forward and the turned padded windows differ by a matrix with no entry
`(a, b)` with `a + Ω < b`, for `Ω = max (L - 1) (L' - 1)`. -/
theorem tts_split_source_window_increments {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    {L L' : ℕ} (hL : 0 < L) (hL' : 0 < L')
    (hsplit : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card)
    (hsplit' : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L' ∧ Xw (rotate (χ.ω.compose χ.D))
          ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L' ∧ Yw (rotate (χ.ω.compose χ.D))
          ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card) :
    (∀ j, 0 < j → j < span χ.D →
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
            (j * χ.ω.period.toNat) χ.ω.width =
          padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
            (1 * χ.ω.period.toNat) χ.ω.width) ∧
      (∀ j, 0 < j → j < span χ.D →
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
            (j * χ.ω.period.toNat) χ.ω.width =
          padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
            (1 * χ.ω.period.toNat) χ.ω.width) ∧
      ∀ (σ : Bool) (j t' : ℕ), j + t' ≤ span χ.D →
        ∀ a b : Fin (χ.ω.width + 1), a.val + max (L - 1) (L' - 1) < b.val →
          (padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop σ)
              ((j + t') * χ.ω.period.toNat) χ.ω.width -
            padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop σ)
              (j * χ.ω.period.toNat) χ.ω.width) a b = 0 := by
  classical
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  set F₀ := χ.ω.compose χ.D with hF₀
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, -, -⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hF rfl
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  have hfit : ∀ i, i ≤ M → i * p + (w + 1) ≤ N + 1 + 1 := by
    intro i hi
    have := Nat.mul_le_mul_right p hi
    omega
  have hfitN : ∀ i, i < M → i * p + (w + 1) ≤ N + 1 := by
    intro i hi
    have := Nat.mul_le_mul_right p (show i + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hGr : (cellProfile (rotate F₀)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead F₀ hF hNF true).top
  let G := (cellProfile F₀).2
  have hGr' : G.rotate.xi 0 = ((N + 1 : ℕ) : ℤ) := (profile_rotate_top G).trans hFTop
  let Qf := padSource G hFTop false
  let Qt := padSource G hFTop true
  let g := gridCoframeUnit (paddedWholeCoframeCap G hFTop)
  let g' := gridCoframeUnit (paddedWholeCoframeCap G.rotate hGr')
  let X (j : ℕ) := padWin Qf (j * p) w
  let Y (j : ℕ) := padWin Qt (j * p) w
  have hdual : ∀ j, j ≤ M → ordinaryCapFrameTurn g' g (X j) = Y (M - j) := by
    intro j hj
    have h := grid_window_duality hF hN hj hFTop cF cFr (hfit j hj) (hfit (M - j) (Nat.sub_le _ _))
    change ordinaryCapFrameTurn g' g (padWin Qf (j * p) w) = padWin Qt ((M - j) * p) w
    rw [padWin_eq _ (hfit j hj), padWin_eq _ (hfit (M - j) (Nat.sub_le _ _))]
    exact h
  have hread : ∀ b : Bool, (oneTailOriginalRead F₀ hF hNF b) =
      (if b then (⟨rotate F₀, hGr⟩ : NoTailRead N) else ⟨F₀, hFTop⟩) := by
    intro b; cases b <;> rfl
  have hbitC : ∀ j, 0 < j → j < M →
      ordinarySourceLiveBit χ.D j = ordinarySourceLiveBit χ.D ((1 : ℕ) : ℤ) := by
    intro j hj hjM
    rw [hAE j hj hjM, hAE 1 (by omega) (by omega)]
  -- forward windows
  have hXband : ∀ j, j < M → X j = oneTailBand (⟨F₀, hFTop⟩ : NoTailRead N) p w j := by
    intro j hj
    have := padWin_eq_band_false hF hNF hFTop (hfitN j hj)
    rw [hread false] at this
    exact this
  have hXint : ∀ j, 0 < j → j < M → X j = X 1 := by
    intro j hj hjM
    rw [hXband j hjM, hXband 1 (by omega)]
    exact tts_split_source_band_eq hχ hW hHH hI hph hF hFTop hN hwp cF hj hjM
      (j' := 1) (by omega) (by omega) (hAE j hj hjM) (hAE 1 (by omega) (by omega))
  obtain ⟨r, hr, hr0⟩ := tts_split_source_first_row_support hχ hW hHH hI hph ht hF hFTop hN hwp
    (by omega) cF (j := 1) (by omega) (by omega) (hAE 1 (by omega) (by omega)) hL hsplit
  have hX10 : X 1 - X 0 = Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField)) r := by
    rw [hXband 1 (by omega), hXband 0 (by omega)]; exact hr
  -- turned windows
  have hYband : ∀ j, j < M → Y j = oneTailBand (⟨rotate F₀, hGr⟩ : NoTailRead N) p w j := by
    intro j hj
    have := padWin_eq_band_true hF hNF hFTop (hfitN j hj)
    rw [hread true] at this
    exact this
  obtain ⟨y, hy, hy0⟩ := tts_split_source_turned_first_row_support hχ hW hHH hI hph ht hF hGr hN
    hwp (by omega) cFr (k := 1) (by omega) (by omega)
    (by simpa using hAE (M - 1) (by omega) (by omega)) hL' hsplit' hNF
  have hY10 : Y 1 - Y 0 = Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField)) y := by
    rw [hYband 1 (by omega), hYband 0 (by omega)]; exact hy
  have hYk : ∀ k, 0 < k → k < M → Y k = Y 1 := by
    intro k hk hkM
    have h1 := hdual (M - k) (Nat.sub_le _ _)
    have h2 := hdual (M - 1) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hkM.le] at h1
    rw [Nat.sub_sub_self (by omega : 1 ≤ M)] at h2
    rw [← h1, ← h2, hXint (M - k) (by omega) (by omega), hXint (M - 1) (by omega) (by omega)]
  have hYM : Y M = ordinaryCapFrameTurn g' g (X 0) := by
    have h := hdual 0 (Nat.zero_le _)
    rw [Nat.sub_zero] at h
    exact h.symm
  have hY1 : Y 1 = ordinaryCapFrameTurn g' g (X 1) := by
    have h := hdual (M - 1) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self (by omega : 1 ≤ M), hXint (M - 1) (by omega) (by omega)] at h
    exact h.symm
  have hY0 : Y 0 = ordinaryCapFrameTurn g' g (X M) := by
    have h := hdual M le_rfl
    rw [Nat.sub_self] at h
    exact h.symm
  -- the entry bounds
  have hr' : ∀ b : Fin (w + 1), L - 1 < b.val → r b = 0 := fun b hb => hr0 b (by omega)
  have hy' : ∀ b : Fin (w + 1), L' - 1 < b.val → y b = 0 := fun b hb => hy0 b (by omega)
  have hX1b : ∀ a b : Fin (w + 1), a.val + max (L - 1) (L' - 1) < b.val → (X 1 - X 0) a b = 0 := by
    intro a b hab
    rw [hX10]
    simp only [Matrix.vecMulVec_apply, Pi.single_apply]
    by_cases ha : a = 0
    · subst ha
      rw [hr' b (by simp at hab ⊢; omega)]
      simp
    · simp [ha]
  have hXMb : ∀ a b : Fin (w + 1), a.val + max (L - 1) (L' - 1) < b.val → (X M - X 1) a b = 0 := by
    intro a b hab
    have hsol1 := frame_turn_solve g' g (X M) (Y 0) (by rw [hY0])
    have hsol2 := frame_turn_solve g' g (X 1) (Y 1) (by rw [hY1])
    have hneg : Y 0 - Y 1 =
        Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField)) (fun b => - y b) := by
      rw [← neg_sub, hY10]
      ext i j
      simp [Matrix.vecMulVec_apply]
    have hdiff : X M - X 1 = powerSeriesToeplitz w (↑((g * g')⁻¹) : PowerSeries CohField) *
        ordinaryCapTurn (Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
          (fun b => - y b)) * powerSeriesToeplitz w (↑(g * g') : PowerSeries CohField) := by
      rw [hsol1, hsol2, ← hneg]
      simp only [← Matrix.mul_sub, ← Matrix.sub_mul]
      congr 2
    rw [hdiff]
    exact toeplitz_turn_rank_one_bound _ _ (max (L - 1) (L' - 1)) (fun b => - y b)
      (fun b hb => by
        have := hy' b (by omega)
        simp [this]) a b hab
  have hXb : ∀ k, k ≤ M → ∀ a b : Fin (w + 1), a.val + max (L - 1) (L' - 1) < b.val →
      (X k - X 0) a b = 0 := by
    intro k hk a b hab
    by_cases hk0 : k = 0
    · subst hk0; simp
    by_cases hkM : k = M
    · subst hkM
      have h1 := hXMb a b hab
      have h2 := hX1b a b hab
      simp only [Matrix.sub_apply] at h1 h2 ⊢
      linear_combination h1 + h2
    · rw [hXint k (by omega) (by omega)]; exact hX1b a b hab
  have hYb : ∀ k, k ≤ M → ∀ a b : Fin (w + 1), a.val + max (L - 1) (L' - 1) < b.val →
      (Y k - Y 0) a b = 0 := by
    intro k hk a b hab
    have hy1 : ∀ a b : Fin (w + 1), a.val + max (L - 1) (L' - 1) < b.val →
        (Y 1 - Y 0) a b = 0 := by
      intro a b hab
      rw [hY10]
      simp only [Matrix.vecMulVec_apply, Pi.single_apply]
      by_cases ha : a = 0
      · subst ha
        rw [hy' b (by simp at hab ⊢; omega)]
        simp
      · simp [ha]
    by_cases hk0 : k = 0
    · subst hk0; simp
    by_cases hkM : k = M
    · subst hkM
      have hrneg : X 0 - X 1 =
          Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField)) (fun b => - r b) := by
        rw [← neg_sub, hX10]
        ext i j
        simp [Matrix.vecMulVec_apply]
      have h1 : (Y M - Y 1) a b = 0 := by
        rw [hYM, hY1, ← frame_turn_sub, hrneg]
        exact frame_turn_rank_one_bound g' g (max (L - 1) (L' - 1)) (fun b => - r b)
          (fun b hb => by
            have := hr' b (by omega)
            simp [this]) a b hab
      have h2 := hy1 a b hab
      simp only [Matrix.sub_apply] at h1 h2 ⊢
      linear_combination h1 + h2
    · rw [hYk k (by omega) (by omega)]; exact hy1 a b hab
  refine ⟨fun j hj hjM => hXint j hj hjM, fun j hj hjM => hYk j hj hjM, ?_⟩
  intro σ j t' hjt a b hab
  cases σ
  · have h1 := hXb (j + t') hjt a b hab
    have h2 := hXb j (by omega) a b hab
    change (X (j + t') - X j) a b = 0
    simp only [Matrix.sub_apply] at h1 h2 ⊢
    linear_combination h1 - h2
  · have h1 := hYb (j + t') hjt a b hab
    have h2 := hYb j (by omega) a b hab
    change (Y (j + t') - Y j) a b = 0
    simp only [Matrix.sub_apply] at h1 h2 ⊢
    linear_combination h1 - h2

end SkewRestorationBash
