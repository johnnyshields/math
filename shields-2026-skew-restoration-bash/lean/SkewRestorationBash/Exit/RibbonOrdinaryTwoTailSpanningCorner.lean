/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSourceCorner
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpanningWords

/-!
# The source corner at a zero pin when the native zero board spans

Sector: the native zero board \(Z\) of the source mark is connected spanning.  Then the corner of
the source band at a zero-bit pin is not zero: it is the pole of \(Z\), which differs from the
pole of the mark (`spanning_zero_monic_ne`).  Paper: `rs:asymmetric-two-tail`, "a native zero
\(Z\) either contributes zero or its own different simple monic pole".
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)
open SkewRibbonPeriod (betaX betaY)

/-- Copy of the setup of `two_tail_source_marked_corner`, zero-bit pin with a spanning zero board. -/
theorem two_tail_source_corner_spanning {ω : MarkedInner} {A : Diagram} {N j : ℕ}
    (hω : ω.IsLegalNonempty) (hHH : ω.case = .a) (hp : 2 ≤ ω.period)
    (hA : IsConnectedSkew A) (hI : SkewRibbonPeriod.interior A = ∅)
    {s t : ℤ} (hph : ω.IsPhases s t) (hs : s < ω.widthZ) (ht : 0 < t)
    {Z : Diagram} (hZ : IsConnectedSkew Z) (hZs : span Z = span ω.W)
    (hZr : ordinaryFullRows Z = (ordinaryFullRows ω.W).erase s)
    (hZc : ordinaryFullCols Z = (ordinaryFullCols ω.W).erase t)
    (D : NoTailRead N) (hF : D.diagram = ω.compose A)
    (hj : 0 < j) (hjM : j < span A)
    (hN : N + 1 = span A * ω.period.toNat + ω.width)
    (grid : OrdinaryRibbonGridCuts D.diagram (span A) ω.period.toNat ω.width) :
    oneTailBand D ω.period.toNat ω.width j 0 (Fin.last ω.width) =
      if ordinarySourceLiveBit A j then -(noTailPanelMonic (cellProfile ω.W).2)⁻¹
        else -(noTailPanelMonic (cellProfile Z).2)⁻¹ := by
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
    · by_cases hs' : (k : ℤ) = s
      · rw [ite_eq_left hs', hs', hContacts.1]
      · rw [ite_eq_right hs']
    · by_cases ht' : (k : ℤ) = t
      · rw [ite_eq_left ht', ht', hContacts.2]
      · rw [ite_eq_right ht']
  simp only [ordinarySourceLiveBit, hh, decide_false, Bool.false_eq_true, ite_false]
  have hb : Xw A (j : ℤ) = 0 :=
    (Xw_bit hA (by positivity) (by exact_mod_cast hjM.le)).resolve_right hh
  have hContacts := ordinary_source_hh_live_contacts hω hA hHH hp hph
  have hsW : s ∈ betaX ω.W := by
    rw [SkewRibbonPeriod.mem_betaX_iff_Xw hW]
    exact ⟨hph.1, by change s ≤ (ω.width : ℤ); exact hph.2.1, hContacts.1⟩
  have htW : t ∈ betaY ω.W := by
    rw [SkewRibbonPeriod.mem_betaY_iff_Yw hW]
    exact ⟨hph.2.2.1, hph.2.2.2.1, hContacts.2⟩
  apply ordinary_no_tail_actual_panel_monic D hD ha hB hL hR hZ (hZs.trans wSpan)
  intro k hk
  obtain ⟨hx, hy⟩ := hword k hk
  have hz := spanning_zero_board_words hW hZ hZs hZr hZc hsW htW hph.1 (by have := hph.2.2.1; omega)
    (show (0:ℤ) ≤ k by positivity) (by change (k : ℤ) ≤ (ω.width : ℤ); exact_mod_cast hk)
  rw [hx, hy, hBit, hb, hz.1, hz.2]
  constructor
  · by_cases hs' : (k : ℤ) = s
    · rw [ite_eq_left hs', hs', hContacts.1]; simp
    · simp only [hs', if_false, sub_zero]
  · by_cases ht' : (k : ℤ) = t
    · rw [ite_eq_left ht', ht', hContacts.2]; simp
    · simp only [ht', if_false, sub_zero]

end SkewRestorationBash
