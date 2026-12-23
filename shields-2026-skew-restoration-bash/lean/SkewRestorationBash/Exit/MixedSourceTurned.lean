/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedSourceFirstRow

/-!
# The turned half of the all-east mixed (c) source

The half-turn of the source has closed words that are the reflected closed words of the source.
At a turned interior pin the reflected pin of the source has coarse bit zero, and at the turned
first window it is the terminal pin with coarse words \((1,0)\).  So the turned interior board has
the columns of the reflected zero board, and the turned first window replaces column zero by the
reflected row \(s\) and keeps every row (the case-(d) cap of the paper).  The two boards fit the
first-cap surgery, so the turned interior window minus the turned first window is a first-row
tensor, with a first row that ends at the first square cut of the turned board.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The turned words of the mixed (c) source are the reflected forward words.** -/
theorem mixed_c_source_turned_words {F : Diagram} {χ : Chart}
    (hF : IsConnectedSkew F)
    (hSpan : span F = span χ.D * χ.ω.period.toNat + χ.ω.width)
    {j k : ℕ} (hjM : j ≤ span χ.D) (hk : k ≤ χ.ω.width) :
    Xw (rotate F) ((j * χ.ω.period.toNat + k : ℕ) : ℤ) =
        Yw F ((((span χ.D - j) * χ.ω.period.toNat + (χ.ω.width - k) : ℕ)) : ℤ) ∧
      Yw (rotate F) ((j * χ.ω.period.toNat + k : ℕ) : ℤ) =
        Xw F ((((span χ.D - j) * χ.ω.period.toNat + (χ.ω.width - k) : ℕ)) : ℤ) := by
  have hle : (((span χ.D - j) * χ.ω.period.toNat + (χ.ω.width - k) : ℕ) : ℤ) ≤ (span F : ℤ) := by
    have := Nat.mul_le_mul_right χ.ω.period.toNat (Nat.sub_le (span χ.D) j)
    have : (span χ.D - j) * χ.ω.period.toNat + (χ.ω.width - k) ≤ span F := by omega
    exact_mod_cast this
  have h := terminal_closed_words_rotate hF
    (x := (((span χ.D - j) * χ.ω.period.toNat + (χ.ω.width - k) : ℕ) : ℤ)) (by positivity) hle
  have key : (span F : ℤ) - (((span χ.D - j) * χ.ω.period.toNat + (χ.ω.width - k) : ℕ) : ℤ) =
      ((j * χ.ω.period.toNat + k : ℕ) : ℤ) := by
    have e1 : ((span χ.D - j : ℕ) : ℤ) = (span χ.D : ℤ) - j := Nat.cast_sub hjM
    have e2 : ((χ.ω.width - k : ℕ) : ℤ) = (χ.ω.width : ℤ) - k := Nat.cast_sub hk
    rw [hSpan]
    push_cast
    rw [e1, e2]
    ring
  rw [key] at h
  exact h

/-- **The turned interior window of the all-east mixed (c) source is the turned first window
plus a first-row tensor.**  The reflected pin of a turned interior pin has coarse bit zero; the
turned first window is read at the terminal pin, where the coarse row word is one and the coarse
column word is zero. -/
theorem mixed_c_source_turned_surgery {F : Diagram} {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew F)
    (hGr : (cellProfile (rotate F)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width) (hwp : χ.ω.width < χ.ω.period.toNat)
    (hM : 0 < span χ.D)
    (cFr : OrdinaryRibbonGridCuts (rotate F) (span χ.D) χ.ω.period.toNat χ.ω.width)
    {k : ℕ} (hk : 0 < k) (hkM : k < span χ.D)
    (hbit : ordinarySourceLiveBit χ.D ((span χ.D - k : ℕ) : ℤ) = false) :
    ∃ (B : OrdinaryGapBoard (physicalRawMatrix (χ.ω.width + 1)))
      (g : (PowerSeries CohField)ˣ),
      (∀ x : Fin (χ.ω.width + 1),
        (x ∈ B.rows ↔ Xw (rotate F) ((k * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1) ∧
        (x ∈ B.cols ↔ Yw (rotate F) ((k * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)) ∧
      oneTailBand ⟨rotate F, hGr⟩ χ.ω.period.toNat χ.ω.width k -
          oneTailBand ⟨rotate F, hGr⟩ χ.ω.period.toNat χ.ω.width 0 =
        Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField))
          (B.physicalInverse.row 0 ᵥ*
            (capSeriesGauge χ.ω.width g : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1))
              CohField)) := by
  have hD := hχ.1.1
  have hFs : span F = span χ.D * χ.ω.period.toNat + χ.ω.width := by
    obtain ⟨v, hv⟩ := hχ.2.1
    have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
    have h1 := MarkedInner.span_compose_Z hω.1 hD
    have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := hω.1.period_toNat_cast
    have hvt : F = translate v (χ.ω.compose χ.D) := hv
    have h2 : (span F : ℤ) = (span χ.D : ℤ) * χ.ω.period.toNat + χ.ω.width := by
      rw [hvt, span_translate, h1, hpZ]; rfl
    exact_mod_cast h2
  have hrF : IsConnectedSkew (rotate F) := isConnectedSkew_rotate hF
  obtain ⟨hg, B, hB, hQ⟩ := tts_read_band_board hrF hGr hN hwp cFr hk hkM
  obtain ⟨hg', C, hC, ⟨h0, hQ0⟩, hcr⟩ := tts_cap_board_words hrF hGr hN hwp hM cFr
  have e0 : oneTailBand ⟨rotate F, hGr⟩ χ.ω.period.toNat χ.ω.width 0 =
      normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hg') C.physicalInverse := by
    have key : ∀ a : ℕ, a = 0 →
        noTailWindow (⟨rotate F, hGr⟩ : NoTailRead N) a (χ.ω.width + 1) =
        normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hg') C.physicalInverse := by
      intro a ha
      subst ha
      rw [noTailWindow, dite_eq_left h0]
      exact hQ0
    exact key _ (Nat.zero_mul _)
  obtain ⟨g, hgG, -⟩ := tts_gauge_series χ.ω.width
    (wholeCreationCoefficients (cellProfile (rotate F)).2 hGr) hg'
  -- coarse words
  have hj'0 : 0 < span χ.D - k := by omega
  have hj'M : span χ.D - k < span χ.D := by omega
  have hX : Xw χ.D ((span χ.D - k : ℕ) : ℤ) = 0 := by
    have a := Xw_bit hD (by positivity : (0 : ℤ) ≤ ((span χ.D - k : ℕ) : ℤ))
      (by exact_mod_cast hj'M.le)
    unfold ordinarySourceLiveBit at hbit
    rcases a with a | a
    · exact a
    · simp [a] at hbit
  have hY : Yw χ.D ((span χ.D - k : ℕ) : ℤ) = 0 := by
    rw [ribbon_Yw_eq_Xw hD hI hj'0 hj'M, hX]
  have hXM : Xw χ.D ((span χ.D : ℕ) : ℤ) = 1 := Xw_span (by exact_mod_cast hM)
  have hYM : Yw χ.D ((span χ.D : ℕ) : ℤ) = 0 := Yw_span (by exact_mod_cast hM)
  have hs1 := hph.1
  have hst := hph.2.2.2.1
  have hsw := hph.2.1
  have hwd : (χ.ω.widthZ : ℤ) = χ.ω.width := rfl
  -- the words of the turned pin, the turned first window, and their reflected forward words
  have Wi (x : Fin (χ.ω.width + 1)) :
      Xw (rotate F) ((k * χ.ω.period.toNat + x.val : ℕ) : ℤ) =
        Yw χ.ω.W (((χ.ω.width - x.val : ℕ)) : ℤ) ∧
      Yw (rotate F) ((k * χ.ω.period.toNat + x.val : ℕ) : ℤ) =
        (if ((χ.ω.width - x.val : ℕ) : ℤ) = s then 0
          else if ((χ.ω.width - x.val : ℕ) : ℤ) = t then 1
            else Xw χ.ω.W ((χ.ω.width - x.val : ℕ) : ℤ)) := by
    have T := mixed_c_source_turned_words hF hFs hkM.le (k := x.val) (by omega)
    have P := mixed_c_source_pin_words hχ hW hc hph hj'M.le (k := χ.ω.width - x.val) (by omega)
    rw [T.1, T.2, P.2, P.1, hX, hY]
    refine ⟨rfl, ?_⟩
    simp
  have W0 (x : Fin (χ.ω.width + 1)) :
      Xw (rotate F) (x.val : ℤ) = Yw χ.ω.W (((χ.ω.width - x.val : ℕ)) : ℤ) ∧
      Yw (rotate F) (x.val : ℤ) =
        (if ((χ.ω.width - x.val : ℕ) : ℤ) = s then 1
          else if ((χ.ω.width - x.val : ℕ) : ℤ) = t then 1
            else Xw χ.ω.W ((χ.ω.width - x.val : ℕ) : ℤ)) := by
    have T := mixed_c_source_turned_words hF hFs (j := 0) (Nat.zero_le _) (k := x.val) (by omega)
    have P := mixed_c_source_pin_words hχ hW hc hph le_rfl (k := χ.ω.width - x.val) (by omega)
    simp only [Nat.zero_mul, Nat.zero_add, Nat.sub_zero] at T
    rw [T.1, T.2, P.2, P.1, hXM, hYM]
    refine ⟨rfl, ?_⟩
    simp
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
      by_cases ha : ((χ.ω.width - x.val : ℕ) : ℤ) = s
      · rw [ite_eq_left ha] at h1; omega
      · by_cases hb : ((χ.ω.width - x.val : ℕ) : ℤ) = t
        · rw [ite_eq_right ha, ite_eq_left hb]
        · rw [ite_eq_right ha, ite_eq_right hb] at h1
          rw [ite_eq_right ha, ite_eq_right hb]
          exact h1
  have h0cols : (0 : Fin (χ.ω.width + 1)) ∉ C.cols := by
    intro h
    have := ((hC 0).2.1 h).1
    simp at this
  have hr := mixed_first_cap_surgery_explicit C B g (by rw [hgG]; exact hcr) h0cols hrows hcols
  refine ⟨B, g, hB, ?_⟩
  rw [hQ, e0, ← hgG]
  exact hr

/-- **The first row of the turned increment ends at the first square cut of the turned board.** -/
theorem mixed_c_source_turned_first_row_support {F : Diagram} {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew F)
    (hGr : (cellProfile (rotate F)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width) (hwp : χ.ω.width < χ.ω.period.toNat)
    (hM : 0 < span χ.D)
    (cFr : OrdinaryRibbonGridCuts (rotate F) (span χ.D) χ.ω.period.toNat χ.ω.width)
    {k : ℕ} (hk : 0 < k) (hkM : k < span χ.D)
    (hbit : ordinarySourceLiveBit χ.D ((span χ.D - k : ℕ) : ℤ) = false) {L : ℕ} (hL : 0 < L)
    (hsplit : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Xw (rotate F) ((k * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Yw (rotate F) ((k * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card) :
    ∃ y : Fin (χ.ω.width + 1) → CohField,
      oneTailBand ⟨rotate F, hGr⟩ χ.ω.period.toNat χ.ω.width k -
          oneTailBand ⟨rotate F, hGr⟩ χ.ω.period.toNat χ.ω.width 0 =
        Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) y ∧
      ∀ b : Fin (χ.ω.width + 1), L ≤ b.val → y b = 0 := by
  obtain ⟨B, g, hB, heq⟩ := mixed_c_source_turned_surgery hχ hW hc hI hph hF hGr hN hwp hM cFr
    hk hkM hbit
  refine ⟨_, heq, fun b hb => ?_⟩
  have hp := board_prefix_counts_of_flags B
    (fun x => Xw (rotate F) ((k * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)
    (fun x => Yw (rotate F) ((k * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1) hB hsplit
  exact board_first_row_gauge_vanish B g hL hp ⟨b.val, b.isLt⟩ hb

end SkewRestorationBash
