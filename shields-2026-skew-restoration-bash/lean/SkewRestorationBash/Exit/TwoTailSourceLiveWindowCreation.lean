/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SourceLiveWindowCreation
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSector
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSourceBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailReferenceProducts
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymSourceWindows
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymSourceDiff
import SkewRestorationBash.Exit.LiveFlagsBeta

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/SourceLiveWindowCreation.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSector`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# The live window of the forward source and its candidate zero board

At a live pin of the forward source, with no hypothesis on any other pin, the window is the
normalized inverse of a live board with slots `(s, 0)`, the entry `V bot t` is nonzero, and the
minor of the live board (the candidate zero board) differs from the live window by the rank-one
matrix `e₀ ⊗ row` of `zero_minus_live_e0`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- **The live window of the forward source.** -/
theorem tt_source_live_window_creation {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s t) (hTT : TwoTailSector χ.ω s t)
    (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    {k₁ : ℕ} (hk₁ : 0 < k₁) (hk₁M : k₁ < span χ.D)
    (hlive : ordinarySourceLiveBit χ.D k₁ = true) :
    Xw χ.ω.W s = 1 ∧
    ∃ (h₀ : wholeCreationCoefficients (cellProfile (χ.ω.compose χ.D)).2
        (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top 0 = 1)
      (S : Finset (Fin (cellProfile (χ.ω.compose χ.D)).1))
      (r c : ↥S ↪ Fin (χ.ω.width + 1)) (V : Matrix ↥S ↥S CohField) (t bot : ↥S),
      (r t).val = s.toNat ∧ (c bot).val = 0 ∧ V bot t ≠ 0 ∧
      (physicalRawMatrix (χ.ω.width + 1)).submatrix r c * V = 1 ∧
      V * (physicalRawMatrix (χ.ω.width + 1)).submatrix r c = 1 ∧
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
          χ.ω.width k₁ = normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) h₀)
            (embeddedNegativeInverse r c V) ∧
      normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) h₀)
          (embeddedNegativeInverse (rowsWithout r t) (colsWithout c bot) (minorInverse V t bot)) -
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
          χ.ω.width k₁ =
      Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField))
        ((1 : CohField) • Matrix.vecMul (fun b => ∑ i, if r i = b then V bot i else 0)
          (Shields.toeplitzLower (fun n => wholeCreationCoefficients
            (cellProfile (χ.ω.compose χ.D)).2
            (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top n) (χ.ω.width + 1))) := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc := hω.nonemptyMark.2.1
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hgrid := ordinary_one_tail_original_grid hχ hW hI (H := χ.ω.compose χ.D) hF rfl
  dsimp only at hgrid
  obtain ⟨hM, hw0, hpw, hSF, -, cF, -, -⟩ := hgrid
  set p := χ.ω.period.toNat with hpdef
  set w := χ.ω.width with hwdef
  have hp0 : 0 < p := by omega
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
  have hwl := source_live_pin_words hχ hW hHH hI hph hk₁ hk₁M hlive
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hsW : s < (span χ.ω.W : ℤ) := by
    have : (span χ.ω.W : ℤ) = w := rfl
    have : (χ.ω.widthZ : ℤ) = w := rfl
    omega
  have hsF : s < (span (χ.ω.compose χ.D) : ℤ) := by
    have h3 : (span (χ.ω.compose χ.D) : ℤ) = N + 1 := by exact_mod_cast hNF
    have : (χ.ω.widthZ : ℤ) = w := rfl
    have := hfit k₁ hk₁M
    have := Nat.mul_pos hk₁ hp0
    zify at *
    omega
  have hXs : Xw χ.ω.W s = 1 := by
    have h0 := (ordinary_first_mark_closed_words hω hHH hp2 hph hD (k := s) (by omega)
      (by change s ≤ (w : ℤ); omega)).1
    simp only [if_true] at h0
    have hbW := (words_bits hWc hs1 hsW).2
    have hbF := (words_bits hF hs1 hsF).2
    rw [← Xw_of_mem hs1 hsW] at hbW
    rw [← Xw_of_mem hs1 hsF] at hbF
    omega
  have hXa : Xw (χ.ω.compose χ.D) ((k₁ * p + s.toNat : ℕ) : ℤ) = 1 := by
    have := (hwl s.toNat (by omega)).1
    have hsn : ((s.toNat : ℕ) : ℤ) = s := by omega
    rw [this, hsn]
    exact hXs
  have hYb : Yw (χ.ω.compose χ.D) ((k₁ * p + 0 : ℕ) : ℤ) = 1 := by
    have := (hwl 0 (by omega)).2
    rw [this]
    simp [Yw_zero]
  have hl₁ := cut0 k₁ hk₁ hk₁M
  have hr₁ := cut1 k₁ hk₁M
  have hTop' : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ) := by
    exact hTop
  obtain ⟨hg, S, r, c, V, iAB, iBA, hR, hC, hQ, -, -⟩ :=
    link_window_data' (χ.ω.compose χ.D) hTop' (t := k₁ * p) (d := w + 1) (hfit k₁ hk₁M) hl₁ hr₁
  have rowIff : ∀ x : Fin (w + 1), strideWindow (hfit k₁ hk₁M) x ∈
      Set.range (wholeProperRows (cellProfile (χ.ω.compose χ.D)).2 hTop') ↔
        Xw (χ.ω.compose χ.D) ((k₁ * p + x.val : ℕ) : ℤ) = 1 :=
    fun x => proper_row_mem_iff_Xw (χ.ω.compose χ.D) hF hTop' (p := k₁ * p + x.val)
      (by have := Nat.mul_pos hk₁ hp0; omega)
      (by have := hfit k₁ hk₁M; have := x.isLt; omega)
      (by have := hfit k₁ hk₁M; have := x.isLt; omega)
  have colIff : ∀ x : Fin (w + 1), strideWindow (hfit k₁ hk₁M) x ∈
      Set.range (wholeProperCols (cellProfile (χ.ω.compose χ.D)).2 hTop') ↔
        Yw (χ.ω.compose χ.D) ((k₁ * p + x.val : ℕ) : ℤ) = 1 :=
    fun x => proper_col_mem_iff_Yw (χ.ω.compose χ.D) hF hTop' (p := k₁ * p + x.val)
      (by have := Nat.mul_pos hk₁ hp0; omega)
      (by have := hfit k₁ hk₁M; have := x.isLt; omega)
      (by have := hfit k₁ hk₁M; have := x.isLt; omega)
  have hsn : ((s.toNat : ℕ) : ℤ) = s := by omega
  have hsltw : s.toNat < w + 1 := by omega
  obtain ⟨t, ht⟩ := (hR ⟨s.toNat, hsltw⟩).mpr ((rowIff ⟨s.toNat, hsltw⟩).mpr hXa)
  obtain ⟨bot, hbot⟩ := (hC ⟨0, by omega⟩).mpr ((colIff ⟨0, by omega⟩).mpr hYb)
  have htv : (r t).val = s.toNat := by rw [ht]
  have hbv : (c bot).val = 0 := by rw [hbot]
  have hwords : ∀ k : ℕ, k ≤ w → Xw (χ.ω.compose χ.D) ((k₁ * p + k : ℕ) : ℤ) = Xw χ.ω.W (k : ℤ) ∧
      Yw (χ.ω.compose χ.D) ((k₁ * p + k : ℕ) : ℤ) = Yw χ.ω.W (k : ℤ) := hwl
  have hne : V bot t ≠ 0 :=
    live_corner_ne_zero_of_mark hF hWc hTop' (Nat.mul_pos hk₁ hp0) (hfit k₁ hk₁M) r c V iAB hR hC
      hwords rfl t bot htv hbv (by rw [hsn]; exact hXs)
      (by have : (χ.ω.widthZ : ℤ) = w := rfl; omega)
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
  have hcreate := window_creation_column (χ.ω.compose χ.D) hF hTop' (t₁ := k₁ * p) (w := w)
    (Nat.mul_pos hk₁ hp0) (hfit k₁ hk₁M) r c V iAB hR hC t bot htv hbv hne hX0 hY0
  have hband : oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) p w k₁ =
      normalizedInverse (toeplitzGaugeUnit (w + 1) hg) (embeddedNegativeInverse r c V) := by
    rw [show oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) p w k₁ =
        (emptyRibbonPhysicalQ (χ.ω.compose χ.D) hTop').submatrix (strideWindow (hfit k₁ hk₁M))
          (strideWindow (hfit k₁ hk₁M)) from dite_eq_left (hfit k₁ hk₁M)]
    exact hQ
  have huh : (fun b => ∑ j, if c j = b then V j t / V bot t else 0) =
      fun x : Fin (w + 1) => (1 : CohField) * wholeCreationCoefficients
        (cellProfile (χ.ω.compose χ.D)).2 hTop' x.val :=
    hcreate.symm.trans (funext fun x => (one_mul _).symm)
  refine ⟨hXs, hg, S, r, c, V, t, bot, htv, hbv, hne, iAB, iBA, hband, ?_⟩
  rw [hband]
  exact zero_minus_live_e0 (fun n => wholeCreationCoefficients (cellProfile (χ.ω.compose χ.D)).2
    hTop' n) hg r c V bot t hne 1 huh

end SkewRestorationBash
