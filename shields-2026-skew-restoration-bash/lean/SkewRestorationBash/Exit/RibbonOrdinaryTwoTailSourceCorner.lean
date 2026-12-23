/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryOneTailOriginal
import SkewRestorationBash.NonspanningZero
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCapFlags

/-!
# The source corner of an ordinary two-tail mark when the native zero board does not span

Sector: the native zero board \(Z=(X_W\setminus\{s\},Y_W\setminus\{t\})\) of the source mark does
not span \([0,w]\).  Then the zero-pin window of the source has an internal square cut, so its top
corner is vacant, exactly as at an end vacancy for one tail.  When \(Z\) spans there is no such
cut and the corner carries \(Z\)'s own pole; that sector is not covered here.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- The prefix height of a window of a word-lowered diagram. -/
private theorem window_hwd (D W : Diagram) (a w : ℕ) (s t : ℤ) (ha : 1 ≤ a)
    (hx : ∀ i : ℕ, i ≤ w → Xw D ((a + i : ℕ) : ℤ) = Xw W i - (if (i : ℤ) = s then 1 else 0))
    (hy : ∀ i : ℕ, i ≤ w → Yw D ((a + i : ℕ) : ℤ) = Yw W i - (if (i : ℤ) = t then 1 else 0))
    (h0 : hwd D ((a : ℤ) - 1) = 1) (hs : 1 ≤ s) (ht : 0 ≤ t) :
    ∀ k : ℕ, k ≤ w → hwd D ((a + k : ℕ) : ℤ) =
      1 + hwd W k - (if t ≤ (k : ℤ) then 1 else 0) + (if s ≤ (k : ℤ) then 1 else 0) := by
  intro k
  induction k with
  | zero =>
    intro _
    have h := hwd_succ D (k := (a : ℤ) - 1) (by omega)
    rw [sub_add_cancel, h0] at h
    have hx0 := hx 0 (Nat.zero_le _)
    have hy0 := hy 0 (Nat.zero_le _)
    simp only [Nat.add_zero, Nat.cast_zero] at hx0 hy0
    simp only [Nat.add_zero, Nat.cast_zero]
    rw [h, hx0, hy0, hwd_zero]
    simp only [Xw_zero, Yw_zero]
    by_cases h1 : (0 : ℤ) = s
    · omega
    by_cases h2 : (0 : ℤ) = t
    · subst h2; simp [h1]; omega
    · simp [h1, h2]
      omega
  | succ n ih =>
    intro hn
    have h := hwd_succ D (k := ((a + n : ℕ) : ℤ)) (by positivity)
    have h' := hwd_succ W (k := (n : ℤ)) (by positivity)
    have e : ((a + n : ℕ) : ℤ) + 1 = ((a + (n + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [e] at h
    have hx1 := hx (n + 1) hn
    have hy1 := hy (n + 1) hn
    rw [h, ih (by omega), hx1, hy1]
    have e2 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    rw [e2] at *
    rw [h']
    by_cases h1 : ((n : ℤ) + 1) = s <;> by_cases h2 : ((n : ℤ) + 1) = t <;>
      simp only [h1, h2, ite_true, ite_false] <;> split_ifs <;> omega

-- TODO-COPIED: `ordinary_one_tail_source_marked_corner`; the vacancy hypothesis `s = w ∨ t = 0`
-- is replaced by the nonspanning zero board, and the end vacancy by its internal cut.
/-- The source top corner at a pin of a two-tail mark with a nonspanning native zero board. -/
theorem two_tail_source_marked_corner {ω : MarkedInner} {A : Diagram} {N j : ℕ}
    (hω : ω.IsLegalNonempty) (hHH : ω.case = .a) (hp : 2 ≤ ω.period)
    (hA : IsConnectedSkew A) (hI : SkewRibbonPeriod.interior A = ∅)
    {s t : ℤ} (hph : ω.IsPhases s t) (hs : s < ω.widthZ) (ht : 0 < t)
    (hnon : ¬ OrdinaryZeroSpans ω.W s t)
    (D : NoTailRead N) (hF : D.diagram = ω.compose A)
    (hj : 0 < j) (hjM : j < span A)
    (hN : N + 1 = span A * ω.period.toNat + ω.width)
    (grid : OrdinaryRibbonGridCuts D.diagram (span A) ω.period.toNat ω.width) :
    oneTailBand D ω.period.toNat ω.width j 0 (Fin.last ω.width) =
      if ordinarySourceLiveBit A j then -(noTailPanelMonic (cellProfile ω.W).2)⁻¹ else 0 := by
  let w := ω.width
  let p := ω.period.toNat
  let a := j * p
  have hw : 0 < w := by
    have h : (1 : ℤ) ≤ (w : ℤ) := hω.width_pos
    omega
  have hWp : w < p := by
    have he := hω.width_lt_period
    change (w : ℤ) < ω.period at he
    rw [← hω.1.period_toNat_cast] at he
    exact_mod_cast he
  have ha : 0 < a := Nat.mul_pos hj (by omega)
  have hB : a + (w + 1) ≤ N + 1 := by
    have h := Nat.mul_le_mul_right p (show j + 1 ≤ span A by omega)
    rw [Nat.add_mul, Nat.one_mul] at h
    change a + (w + 1) ≤ N + 1
    dsimp only [a]
    change N + 1 = span A * p + w at hN
    omega
  have hD : IsConnectedSkew D.diagram := hF.symm ▸ hω.1.isConnectedSkew_compose hA
  have hL : HasPhysicalSquareCutBefore D.diagram a := grid.1 j hj hjM.le
  have hR : HasPhysicalSquareCutBefore D.diagram (a + (w + 1)) := by
    simpa only [a, Nat.add_assoc] using grid.2 j hjM
  have hW := hω.nonemptyMark.2.1
  have wSpan : span ω.W = w := rfl
  have haZ : (a : ℤ) = (j : ℤ) * ω.period := by
    change ((j * ω.period.toNat : ℕ) : ℤ) = _
    rw [Nat.cast_mul, hω.1.period_toNat_cast]
  have hword (k : ℕ) (hk : k ≤ w) :
      Xw D.diagram ((a + k : ℕ) : ℤ) = (if (k : ℤ) = s then Xw A j else Xw ω.W k) ∧
      Yw D.diagram ((a + k : ℕ) : ℤ) = (if (k : ℤ) = t then Yw A j else Yw ω.W k) := by
    rw [hF, Nat.cast_add, haZ]
    exact terminal_ordinary_native_band_words hω hHH hph hp hA
      (by positivity) (by exact_mod_cast hjM.le) (by positivity)
      (by change (k : ℤ) ≤ (w : ℤ); exact_mod_cast hk)
  have hBit : Yw A j = Xw A j := by
    have hj₁ : (1 : ℤ) ≤ j := by exact_mod_cast hj
    have hj₂ : (j : ℤ) < span A := by exact_mod_cast hjM
    rw [Xw_of_mem hj₁ hj₂, Yw_of_mem hj₁ hj₂]
    exact SkewRibbonPeriod.words_eq_of_ribbon hA hI hj₁ hj₂
  have hCorner : oneTailBand D p w j 0 (Fin.last w) =
      D.Q (strideWindow hB 0) (strideWindow hB (Fin.last w)) := by
    have h := (dite_eq_left hB : oneTailBand D p w j =
      D.Q.submatrix (strideWindow hB) (strideWindow hB))
    exact congrArg (fun P : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField =>
      P 0 (Fin.last w)) h
  change oneTailBand D p w j 0 (Fin.last w) = _
  rw [hCorner]
  by_cases hh : Xw A (j : ℤ) = 1
  · simp only [ordinarySourceLiveBit, hh, decide_true, ite_true]
    have hContacts := ordinary_source_hh_live_contacts hω hA hHH hp hph
    apply ordinary_no_tail_actual_panel_monic D hD ha hB hL hR hW wSpan
    intro k hk
    obtain ⟨hx, hy⟩ := hword k hk
    rw [hx, hy, hBit, hh]
    constructor
    · by_cases hs : (k : ℤ) = s
      · rw [ite_eq_left hs, hs, hContacts.1]
      · rw [ite_eq_right hs]
    · by_cases ht : (k : ℤ) = t
      · rw [ite_eq_left ht, ht, hContacts.2]
      · rw [ite_eq_right ht]
  · simp only [ordinarySourceLiveBit, hh, decide_false, Bool.false_eq_true, ite_false]
    have hb : Xw A (j : ℤ) = 0 :=
      (Xw_bit hA (by positivity) (by exact_mod_cast hjM.le)).resolve_right hh
    have hWc := hω.nonemptyMark.2.1
    have hContacts := ordinary_source_hh_live_contacts hω hA hHH hp hph
    have hsmem : s ∈ SkewRibbonPeriod.Response.flagI ω.W := by
      rw [SkewRibbonPeriod.Response.mem_flagI]
      refine ⟨hph.1, ?_, ?_⟩
      · exact_mod_cast hs
      · have := hContacts.1
        rwa [Xw_of_mem hph.1 (by exact_mod_cast hs)] at this
    have htmem : t ∈ SkewRibbonPeriod.Response.flagC ω.W := by
      rw [SkewRibbonPeriod.Response.mem_flagC]
      refine ⟨by omega, ?_, ?_⟩
      · exact_mod_cast hph.2.2.2.1
      · have := hContacts.2
        rwa [Yw_of_mem (by omega) (by exact_mod_cast hph.2.2.2.1)] at this
    obtain ⟨k, hk0, hkw, htk, hks, hhW, -⟩ := ordinary_nonspanning_zero_cut hWc hsmem htmem hnon
    have hSize : span D.diagram = N + 1 := by
      exact_mod_cast (SkewRibbonPeriod.span_eq_xi_zero hD).trans D.top
    have hFa : hwd D.diagram ((a : ℤ) - 1) = 1 := by
      have hcut : HasPhysicalSquareCutBefore D.diagram (a - 1 + 1) := by
        rwa [Nat.sub_add_cancel ha]
      have h1 := (physical_square_cut_after_iff_word_height hD
        (show a - 1 < span D.diagram by omega)).mp hcut
      rw [Nat.cast_sub ha, Nat.cast_one] at h1
      exact h1
    have hx' : ∀ i : ℕ, i ≤ w → Xw D.diagram ((a + i : ℕ) : ℤ) =
        Xw ω.W i - (if (i : ℤ) = s then 1 else 0) := by
      intro i hi
      rw [(hword i hi).1]
      by_cases e : (i : ℤ) = s
      · have hc := hContacts.1
        rw [← e] at hc
        rw [ite_eq_left e, ite_eq_left e, hb, hc]
        simp
      · rw [ite_eq_right e, ite_eq_right e, sub_zero]
    have hy' : ∀ i : ℕ, i ≤ w → Yw D.diagram ((a + i : ℕ) : ℤ) =
        Yw ω.W i - (if (i : ℤ) = t then 1 else 0) := by
      intro i hi
      rw [(hword i hi).2]
      by_cases e : (i : ℤ) = t
      · have hc := hContacts.2
        rw [← e] at hc
        rw [ite_eq_left e, ite_eq_left e, hBit, hb, hc]
        simp
      · rw [ite_eq_right e, ite_eq_right e, sub_zero]
    have hkn : k = ((k.toNat : ℕ) : ℤ) := by omega
    have hH := window_hwd D.diagram ω.W a w s t (by omega) hx' hy' hFa hph.1 hph.2.2.1 k.toNat
      (by have := hph.2.1; change (w : ℤ) ≥ _ at this; omega)
    rw [← hkn] at hH
    have hWk : hwd ω.W k = 1 := by
      rw [hwd_eq_height hWc hk0 hkw]; exact hhW
    rw [hWk, ite_eq_left (by omega), ite_eq_right (by omega)] at hH
    have hNew : HasPhysicalSquareCutBefore D.diagram (a + k.toNat + 1) := by
      apply (physical_square_cut_after_iff_word_height hD
        (show a + k.toNat < span D.diagram by omega)).mpr
      rw [hH]; ring
    exact no_tail_normalized_cut D.diagram D.top hNew _ _
      (by change a + 0 < a + k.toNat + 1; omega) (by change a + k.toNat + 1 ≤ a + w; omega)

end SkewRestorationBash
