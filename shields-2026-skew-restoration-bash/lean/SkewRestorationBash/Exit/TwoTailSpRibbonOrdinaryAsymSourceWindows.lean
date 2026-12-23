/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSourceWindows
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSectorSp
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailLiveCornerBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpanningCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailReferenceProducts
import SkewRestorationBash.Exit.RibbonOrdinaryAsymMinorBoard
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWindowCreation
import SkewRestorationBash.OrdinaryCapLabels
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymSourceBits
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymChain

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/RibbonOrdinaryAsymSourceWindows.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSectorSp`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# The zero window of the forward source is the minor of the live window

At a live pin of the forward source the window words are those of the mark, and at a zero pin they
are those of the mark with the row slot `s` and the column slot `0` deleted.  So the zero band is
the normalized inverse of the minor of the live board, in one Toeplitz gauge.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- Forward source: the zero window is the minor of the live window. -/
theorem tts_source_zero_live_window {χ : Chart} {N : ℕ} {s tp : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s tp) (hTT : TwoTailSectorSp χ.ω s tp)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    {k₁ k₀ : ℕ} (hk₁ : 0 < k₁) (hk₁M : k₁ < span χ.D) (hk₀ : 0 < k₀) (hk₀M : k₀ < span χ.D)
    (hlive : ordinarySourceLiveBit χ.D k₁ = true) (hzero : ordinarySourceLiveBit χ.D k₀ = false) :
    Xw χ.ω.W s = 1 ∧
    ∃ (h₀ : wholeCreationCoefficients (cellProfile (χ.ω.compose χ.D)).2
        (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top 0 = 1)
      (S : Finset (Fin (cellProfile (χ.ω.compose χ.D)).1))
      (r c : ↥S ↪ Fin (χ.ω.width + 1)) (V : Matrix ↥S ↥S CohField) (t bot c0 : ↥S),
      (r t).val = s.toNat ∧ (c bot).val = tp.toNat ∧ (c c0).val = 0 ∧ V bot t ≠ 0 ∧ V c0 t ≠ 0 ∧
      (fun x : Fin (χ.ω.width + 1) => wholeCreationCoefficients
          (cellProfile (χ.ω.compose χ.D)).2
          (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top x.val) =
        (fun b => ∑ j, if c j = b then V j t / V c0 t else 0) ∧
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
          χ.ω.width k₁ = normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) h₀) (embeddedNegativeInverse r c V) ∧
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
          χ.ω.width k₀ = normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) h₀) (embeddedNegativeInverse (rowsWithout r t)
            (colsWithout c bot) (minorInverse V t bot)) := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc := hω.nonemptyMark.2.1
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hgrid := ordinary_one_tail_original_grid hχ hW hI (H := χ.ω.compose χ.D) hF rfl
  dsimp only at hgrid
  obtain ⟨hM, hw0, hpw, hSF, -, cF, -, -⟩ := hgrid
  set p := χ.ω.period.toNat with hpdef
  set w := χ.ω.width with hwdef
  have hp0 : 0 < p := by omega
  have htp0 : 0 ≤ tp := hph.2.2.1
  have htpw : tp < (w : ℤ) := hph.2.2.2.1
  have htpp : 0 < tp := hTT.2.1
  have hfit : ∀ k, k < span χ.D → k * p + (w + 1) ≤ N + 1 := by
    intro k hk
    have hMul := Nat.mul_le_mul_right p (show k + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at hMul
    omega
  have hTop := (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top
  have hdiag : (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).diagram =
      χ.ω.compose χ.D := by simp [oneTailOriginalRead]
  have cut0 : ∀ k, 0 < k → k < span χ.D → HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (k * p) :=
    fun k hk hkM => cF.1 k hk hkM.le
  have cut1 : ∀ k, k < span χ.D →
      HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (k * p + (w + 1)) := by
    intro k hkM
    have := cF.2 k hkM
    rwa [← Nat.add_assoc]
  have hpZ : (p : ℤ) = χ.period := hχ.1.2.2.2.period_toNat_cast
  have hs1 : 1 ≤ s := hph.1
  have hsw : s ≤ (w : ℤ) := hph.2.1
  -- the words at the live and zero pins
  have hwl := source_live_pin_words hχ hW hHH hI hph hk₁ hk₁M hlive
  have hbit0 : Xw χ.D (k₀ : ℤ) = 0 := by
    have h1 : (1 : ℤ) ≤ k₀ := by exact_mod_cast hk₀
    have h2 : (k₀ : ℤ) < span χ.D := by exact_mod_cast hk₀M
    have hb := (words_bits hD h1 h2).2
    rw [Xw_of_mem h1 h2]
    have hne : ¬ Xw χ.D (k₀ : ℤ) = 1 := of_decide_eq_false hzero
    rw [Xw_of_mem h1 h2] at hne
    omega
  have hwz : ∀ c : ℕ, c ≤ w →
      Xw (χ.ω.compose χ.D) ((k₀ * p + c : ℕ) : ℤ) =
        Xw χ.ω.W c - (if (c : ℤ) = s then 1 else 0) ∧
      Yw (χ.ω.compose χ.D) ((k₀ * p + c : ℕ) : ℤ) =
        Yw χ.ω.W c - (if (c : ℤ) = tp then 1 else 0) := by
    intro c hc
    have h := ordinary_source_interior_driver_words hχ hW hHH hI hph (j := (k₀ : ℤ)) (c := (c : ℤ))
      (by exact_mod_cast hk₀) (by exact_mod_cast hk₀M) (by positivity)
      (by change (c : ℤ) ≤ (w : ℤ); exact_mod_cast hc)
    rw [hbit0, sub_zero] at h
    simpa only [Nat.cast_add, Nat.cast_mul, hpZ] using h
  -- the slot `s` is a live row of the mark
  have hXs : Xw χ.ω.W s = 1 := by
    by_cases hsw' : s = (w : ℤ)
    · have : (span χ.ω.W : ℤ) = w := rfl
      rw [hsw', ← this]
      exact Xw_span (by rw [this]; omega)
    · have h1 : 1 ≤ s := hs1
      have h2 : s < (span χ.ω.W : ℤ) := by
        have : (span χ.ω.W : ℤ) = w := rfl
        omega
      have hb := (words_bits hWc h1 h2).2
      have hzc := (hwz s.toNat (by omega)).1
      have hz := (words_bits hF (k := ((k₀ * p + s.toNat : ℕ) : ℤ)) (by
          have : 0 < k₀ * p := Nat.mul_pos hk₀ hp0
          omega) (by
          have := hfit k₀ hk₀M
          have h3 : (span (χ.ω.compose χ.D) : ℤ) = N + 1 := by exact_mod_cast hNF
          have : ((k₀ * p + s.toNat : ℕ) : ℤ) < N + 1 := by
            have := hfit k₀ hk₀M
            have : s.toNat ≤ w := by omega
            zify at *
            omega
          omega)).2
      rw [← Xw_of_mem h1 h2] at hb
      rw [Xw_of_mem (by
          have : 0 < k₀ * p := Nat.mul_pos hk₀ hp0
          omega) (by
          have h3 : (span (χ.ω.compose χ.D) : ℤ) = N + 1 := by exact_mod_cast hNF
          have : ((k₀ * p + s.toNat : ℕ) : ℤ) < N + 1 := by
            have := hfit k₀ hk₀M
            have : s.toNat ≤ w := by omega
            zify at *
            omega
          omega)] at hzc
      have hsn : ((s.toNat : ℕ) : ℤ) = s := by omega
      rw [hsn] at hzc
      simp only [if_true] at hzc
      omega
  have hXa : Xw (χ.ω.compose χ.D) ((k₁ * p + s.toNat : ℕ) : ℤ) = 1 := by
    have := (hwl s.toNat (by omega)).1
    have hsn : ((s.toNat : ℕ) : ℤ) = s := by omega
    rw [this, hsn]
    exact hXs
  have hYb : Yw (χ.ω.compose χ.D) ((k₁ * p + tp.toNat : ℕ) : ℤ) = 1 := by
    have hp2' : 2 ≤ χ.ω.period := by
      rw [← hω.1.period_toNat_cast]
      exact_mod_cast hχ.1.two_le_period
    have hYt : Yw χ.ω.W (tp.toNat : ℤ) = 1 := by
      have h := (ordinary_source_hh_live_contacts hω hD hHH hp2' hph).2
      have e : ((tp.toNat : ℕ) : ℤ) = tp := by omega
      rw [e]; exact h
    have := (hwl tp.toNat (by omega)).2
    rw [this, hYt]
  have hwin : ∀ x : ℕ, x < w + 1 →
      Xw (χ.ω.compose χ.D) ((k₀ * p + x : ℕ) : ℤ) =
        Xw (χ.ω.compose χ.D) ((k₁ * p + x : ℕ) : ℤ) - (if x = s.toNat then 1 else 0) ∧
      Yw (χ.ω.compose χ.D) ((k₀ * p + x : ℕ) : ℤ) =
        Yw (χ.ω.compose χ.D) ((k₁ * p + x : ℕ) : ℤ) - (if x = tp.toNat then 1 else 0) := by
    intro x hx
    obtain ⟨a1, a2⟩ := hwz x (by omega)
    obtain ⟨b1, b2⟩ := hwl x (by omega)
    have e : ((x : ℤ) = s) ↔ x = s.toNat := by omega
    have e0 : ((x : ℤ) = tp) ↔ x = tp.toNat := by omega
    rw [b1, b2]
    exact ⟨by rw [a1]; simp only [e], by rw [a2]; simp only [e0]⟩
  have hl₁ := cut0 k₁ hk₁ hk₁M
  have hr₁ := cut1 k₁ hk₁M
  have hl₀ := cut0 k₀ hk₀ hk₀M
  have hr₀ := cut1 k₀ hk₀M
  have hTop' : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ) := by
    exact hTop
  obtain ⟨hg, S, r, c, V, t, bot, ht, hb, hne, iAB, hR, hC, h1, h0⟩ := window_minor_board (χ.ω.compose χ.D) hF
    hTop' (t₁ := k₁ * p) (t₀ := k₀ * p) (d := w + 1) (Nat.mul_pos hk₁ hp0) (Nat.mul_pos hk₀ hp0)
    (hfit k₁ hk₁M) (hfit k₀ hk₀M) hl₁ hr₁ hl₀ hr₀ (a := s.toNat) (b := tp.toNat) (by omega) (by omega)
    hXa hYb hwin
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hX0 : ∀ x : ℕ, x < w + 1 → Xw (χ.ω.compose χ.D) (x : ℤ) =
      Xw (χ.ω.compose χ.D) ((k₁ * p + x : ℕ) : ℤ) - (if x = s.toNat then 1 else 0) := by
    intro x hx
    have h0 := (ordinary_first_mark_closed_words hω hHH hp2 hph hD (k := (x : ℤ))
      (by positivity) (by change (x : ℤ) ≤ (w : ℤ); omega)).1
    rw [(hwl x (by omega)).1, h0]
    have e : ((x : ℤ) = s) ↔ x = s.toNat := by omega
    simp only [e]
  have hY0 : ∀ x : ℕ, x < w + 1 → Yw (χ.ω.compose χ.D) (x : ℤ) =
      Yw (χ.ω.compose χ.D) ((k₁ * p + x : ℕ) : ℤ) := by
    intro x hx
    have h0 := (ordinary_first_mark_closed_words hω hHH hp2 hph hD (k := (x : ℤ))
      (by positivity) (by change (x : ℤ) ≤ (w : ℤ); omega)).2
    rw [(hwl x (by omega)).2, h0]
  have hc0 : ∃ c0 : ↥S, (c c0).val = 0 := by
    have hY00 : Yw (χ.ω.compose χ.D) ((k₁ * p + 0 : ℕ) : ℤ) = 1 := by
      have := (hwl 0 (by omega)).2
      rw [this]
      simp [Yw_zero]
    have hmem : (strideWindow (hfit k₁ hk₁M) ⟨0, by omega⟩) ∈ Set.range
        (wholeProperCols (cellProfile (χ.ω.compose χ.D)).2 hTop') := by
      exact (proper_col_mem_iff_Yw (χ.ω.compose χ.D) hF hTop' (p := k₁ * p + 0) (by
        have := Nat.mul_pos hk₁ hp0; omega) (by have := hfit k₁ hk₁M; omega) (by
        have := hfit k₁ hk₁M; omega)).mpr hY00
    obtain ⟨c0, hc0⟩ := (hC ⟨0, by omega⟩).mpr hmem
    exact ⟨c0, by rw [hc0]⟩
  obtain ⟨c0, hc0⟩ := hc0
  obtain ⟨lam, hlam, hcreate⟩ := window_creation_column' (χ.ω.compose χ.D) hF hTop' (t₁ := k₁ * p)
    (w := w) (Nat.mul_pos hk₁ hp0) (hfit k₁ hk₁M) r c V iAB hR hC t c0 ht hc0 hX0 hY0
  have hne0 : V c0 t ≠ 0 := left_ne_zero_of_mul_eq_one hlam
  have hlam' : lam = (V c0 t)⁻¹ := by
    exact eq_inv_of_mul_eq_one_right hlam
  have hcreate' : (fun x : Fin (w + 1) => wholeCreationCoefficients (cellProfile (χ.ω.compose χ.D)).2
      hTop' x.val) = fun b => ∑ j, if c j = b then V j t / V c0 t else 0 := by
    rw [hcreate]; funext b; apply Finset.sum_congr rfl; intro j _; rw [hlam', div_eq_inv_mul]
  refine ⟨hXs, hg, S, r, c, V, t, bot, c0, ht, hb, hc0, hne, hne0, hcreate', ?_, ?_⟩
  · rw [show oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) p w k₁ =
        (emptyRibbonPhysicalQ (χ.ω.compose χ.D) hTop').submatrix (strideWindow (hfit k₁ hk₁M))
          (strideWindow (hfit k₁ hk₁M)) from dite_eq_left (hfit k₁ hk₁M)]
    exact h1
  · rw [show oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) p w k₀ =
        (emptyRibbonPhysicalQ (χ.ω.compose χ.D) hTop').submatrix (strideWindow (hfit k₀ hk₀M))
          (strideWindow (hfit k₀ hk₀M)) from dite_eq_left (hfit k₀ hk₀M)]
    exact h0

end SkewRestorationBash
