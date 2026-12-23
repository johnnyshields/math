/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymOpposite
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSector

/-!
# The words of a spanning zero board

Sector: the native zero board of the mark spans.  Its connected realization \(Z\) has the words of
the mark with the row flag \(s\) and the column flag \(t\) deleted.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod (betaX betaY mem_betaX_iff_Xw mem_betaY_iff_Yw)

/-- A connected realization of the zero board has the words of the mark with row `s` and
column `t` deleted. -/
theorem spanning_zero_board_words {W Z : Diagram} (hW : IsConnectedSkew W) (hZ : IsConnectedSkew Z)
    (hspan : span Z = span W) {s t : ℤ}
    (hr : ordinaryFullRows Z = (ordinaryFullRows W).erase s)
    (hc : ordinaryFullCols Z = (ordinaryFullCols W).erase t)
    (hs : s ∈ betaX W) (ht : t ∈ betaY W) (hs1 : 1 ≤ s) (ht1 : 1 ≤ t) {k : ℤ}
    (hk0 : 0 ≤ k) (hkw : k ≤ (span W : ℤ)) :
    Xw Z k = Xw W k - (if k = s then 1 else 0) ∧ Yw Z k = Yw W k - (if k = t then 1 else 0) := by
  have hsp := span_pos hW
  have eX : ∀ x, x ∈ betaX Z ↔ x ≠ s ∧ x ∈ betaX W := fun x => by
    rw [asym_betaX_eq_fullRows hZ, hr, Finset.mem_erase, asym_betaX_eq_fullRows hW]
  have eY : ∀ y, y ∈ betaY Z ↔ y ≠ t ∧ y ∈ betaY W := fun y => by
    rw [asym_betaY_eq_fullCols hZ, hc, Finset.mem_erase, asym_betaY_eq_fullCols hW]
  have hsW := (mem_betaX_iff_Xw hW s).mp hs
  have htW := (mem_betaY_iff_Yw hW t).mp ht
  constructor
  · by_cases h0 : k = 0
    · subst h0
      have : (0 : ℤ) ≠ s := by omega
      simp [Xw_zero, this]
    by_cases hks : k = s
    · subst hks
      have : ¬ (k ∈ betaX Z) := fun h => ((eX k).mp h).1 rfl
      rw [mem_betaX_iff_Xw hZ] at this
      have hb := Xw_bit hZ hk0 (hspan ▸ hkw)
      rw [if_pos rfl, hsW.2.2]
      rcases hb with h | h
      · omega
      · exact absurd ⟨by omega, hspan ▸ hkw, h⟩ this
    · rw [if_neg hks, sub_zero]
      have hbZ := Xw_bit hZ hk0 (hspan ▸ hkw)
      have hbW := Xw_bit hW hk0 hkw
      have e := eX k
      rw [mem_betaX_iff_Xw hZ, mem_betaX_iff_Xw hW] at e
      rcases hbZ with h | h <;> rcases hbW with h' | h'
      · rw [h, h']
      · exfalso
        have := e.mpr ⟨hks, by omega, hkw, h'⟩
        omega
      · exfalso
        have := (e.mp ⟨by omega, hspan ▸ hkw, h⟩).2
        omega
      · rw [h, h']
  · by_cases hkw' : k = (span W : ℤ)
    · subst hkw'
      have h1 := Yw_span hsp
      have h2 := Yw_span (span_pos hZ)
      rw [hspan] at h2
      have : (span W : ℤ) ≠ t := by have := htW.2.1; omega
      rw [h1, h2, if_neg this]; simp
    have hklt : k < (span W : ℤ) := by omega
    by_cases h0 : k = 0
    · subst h0
      have : (0 : ℤ) ≠ t := by omega
      simp [Yw_zero, this]
    by_cases hkt : k = t
    · subst hkt
      have : ¬ (k ∈ betaY Z) := fun h => ((eY k).mp h).1 rfl
      rw [mem_betaY_iff_Yw hZ] at this
      have hb := Yw_bit hZ hk0 (hspan ▸ hkw)
      rw [if_pos rfl, htW.2.2]
      rcases hb with h | h
      · omega
      · exact absurd ⟨hk0, hspan ▸ hklt, h⟩ this
    · rw [if_neg hkt, sub_zero]
      have hbZ := Yw_bit hZ hk0 (hspan ▸ hkw)
      have hbW := Yw_bit hW hk0 hkw
      have e := eY k
      rw [mem_betaY_iff_Yw hZ, mem_betaY_iff_Yw hW] at e
      rcases hbZ with h | h <;> rcases hbW with h' | h'
      · rw [h, h']
      · exfalso
        have := e.mpr ⟨hkt, hk0, hklt, h'⟩
        omega
      · exfalso
        have := (e.mp ⟨hk0, hspan ▸ hklt, h⟩).2
        omega
      · rw [h, h']

/-- A spanning zero board has a different monic quotient than the mark: it has one row fewer, and
the row count is an invariant of the Schur function of a connected diagram. -/
theorem spanning_zero_monic_ne {W Z : Diagram} (hW : IsConnectedSkew W) (hZ : IsConnectedSkew Z)
    {s : ℤ} (hr : ordinaryFullRows Z = (ordinaryFullRows W).erase s) (hs : s ∈ betaX W) :
    noTailPanelMonic (cellProfile Z).2 ≠ noTailPanelMonic (cellProfile W).2 := by
  intro h
  have hsch := ordinary_no_tail_same_monic_schur hZ hW h
  have hrk := cellProfile_fst_eq_of_cellSchur_eq hZ hW hsch
  have cardX (D : Diagram) : (betaX D).card = (cellProfile D).1 + 1 := by
    unfold betaX
    rw [Finset.card_image_of_injective _ ((cellProfile D).2.xi_strictAnti.injective)]
    simp
  have hsW : s ∈ ordinaryFullRows W := by rw [← asym_betaX_eq_fullRows hW]; exact hs
  have h1 : (ordinaryFullRows Z).card = (ordinaryFullRows W).card - 1 := by
    rw [hr, Finset.card_erase_of_mem hsW]
  rw [← asym_betaX_eq_fullRows hZ, ← asym_betaX_eq_fullRows hW, cardX, cardX] at h1
  have : 0 < (cellProfile W).1 + 1 := by omega
  omega

end SkewRestorationBash
