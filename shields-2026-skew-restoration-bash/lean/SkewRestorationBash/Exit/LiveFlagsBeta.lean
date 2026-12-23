/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveMinorHeight
import SkewRestorationBash.Exit.RibbonOrdinaryAsymFlagWords
import SkewRestorationBash.Exit.SingleFaithfulBridge

/-!
# The flag positions of a live window are those of the mark's beta board

A window of a diagram `D` that carries the words of a connected mark `W` has, as integer flag
positions of its proper rows and columns, exactly the row and column positions of the beta board of
the profile of `W`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (CohField)

theorem Xpos_profile_eq (W : Diagram) :
    Xpos (profileBetaDiagram (cellProfile W).2) = betaX W := by
  unfold Xpos betaX
  have h := (cellProfile W).2.zeta_last
  refine Finset.image_congr (fun i _ => ?_)
  change (cellProfile W).2.xi i - (cellProfile W).2.zeta (Fin.last _) = (cellProfile W).2.xi i
  rw [h, sub_zero]

theorem Ypos_profile_eq (W : Diagram) :
    Ypos (profileBetaDiagram (cellProfile W).2) = betaY W := by
  unfold Ypos betaY
  have h := (cellProfile W).2.zeta_last
  refine Finset.image_congr (fun i _ => ?_)
  change (cellProfile W).2.zeta i - (cellProfile W).2.zeta (Fin.last _) = (cellProfile W).2.zeta i
  rw [h, sub_zero]

theorem mem_betaX_le (W : Diagram) (hW : IsConnectedSkew W) {k : ℤ} (hk : k ∈ betaX W) :
    0 ≤ k ∧ k ≤ (span W : ℤ) := by
  have h := mem_Xpos_le (profileBetaDiagram (cellProfile W).2) (by rwa [Xpos_profile_eq])
  have e : (profileBetaDiagram (cellProfile W).2).row 0 -
      (profileBetaDiagram (cellProfile W).2).col (Fin.last _) = (span W : ℤ) := by
    change (cellProfile W).2.xi 0 - (cellProfile W).2.zeta (Fin.last _) = _
    rw [(cellProfile W).2.zeta_last, sub_zero]
    exact (span_eq_xi_zero hW).symm
  rw [e] at h
  exact h

theorem mem_betaY_le (W : Diagram) (hW : IsConnectedSkew W) {k : ℤ} (hk : k ∈ betaY W) :
    0 ≤ k ∧ k < (span W : ℤ) := by
  have h := mem_Ypos_le (profileBetaDiagram (cellProfile W).2) (by rwa [Ypos_profile_eq])
  have e : (profileBetaDiagram (cellProfile W).2).row 0 -
      (profileBetaDiagram (cellProfile W).2).col (Fin.last _) = (span W : ℤ) := by
    change (cellProfile W).2.xi 0 - (cellProfile W).2.zeta (Fin.last _) = _
    rw [(cellProfile W).2.zeta_last, sub_zero]
    exact (span_eq_xi_zero hW).symm
  rw [e] at h
  exact h

theorem live_flag_positions_eq {D W : Diagram} (hD : IsConnectedSkew D) (hW : IsConnectedSkew W)
    {n w t₁ : ℕ} (hN : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (h1 : 1 ≤ t₁)
    (ht₁ : t₁ + (w + 1) ≤ n + 1) {s : Type} [Fintype s] [DecidableEq s] (r c : s ↪ Fin (w + 1))
    (hR : ∀ x, x ∈ Set.range r ↔ strideWindow ht₁ x ∈
      Set.range (wholeProperRows (cellProfile D).2 hN))
    (hC : ∀ x, x ∈ Set.range c ↔ strideWindow ht₁ x ∈
      Set.range (wholeProperCols (cellProfile D).2 hN))
    (hwords : ∀ k : ℕ, k ≤ w → Xw D ((t₁ + k : ℕ) : ℤ) = Xw W (k : ℤ) ∧
      Yw D ((t₁ + k : ℕ) : ℤ) = Yw W (k : ℤ))
    (hspan : span W = w) :
    (Finset.univ.image fun i => ((r i).val : ℤ)) =
        Xpos (profileBetaDiagram (cellProfile W).2) ∧
      (Finset.univ.image fun i => ((c i).val : ℤ)) =
        Ypos (profileBetaDiagram (cellProfile W).2) := by
  have rowIff : ∀ x : Fin (w + 1), strideWindow ht₁ x ∈
      Set.range (wholeProperRows (cellProfile D).2 hN) ↔ Xw D ((t₁ + x.val : ℕ) : ℤ) = 1 :=
    fun x => proper_row_mem_iff_Xw D hD hN (p := t₁ + x.val) (by omega) (by omega) (by omega)
  have colIff : ∀ x : Fin (w + 1), strideWindow ht₁ x ∈
      Set.range (wholeProperCols (cellProfile D).2 hN) ↔ Yw D ((t₁ + x.val : ℕ) : ℤ) = 1 :=
    fun x => proper_col_mem_iff_Yw D hD hN (p := t₁ + x.val) (by omega) (by omega) (by omega)
  refine ⟨?_, ?_⟩
  · rw [Xpos_profile_eq]
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      have hx : r i ∈ Set.range r := ⟨i, rfl⟩
      rw [hR, rowIff, (hwords (r i).val (by have := (r i).isLt; omega)).1] at hx
      exact (native_beta_words hW (by positivity) (by rw [hspan]; have := (r i).isLt; omega)).1.mpr hx
    · intro hk
      obtain ⟨hk0, hkw⟩ := mem_betaX_le W hW hk
      have hkx : k.toNat < w + 1 := by rw [hspan] at hkw; omega
      have hk' : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk0
      have hxW : Xw W k = 1 := (native_beta_words hW hk0 hkw).1.mp hk
      have hxr : (⟨k.toNat, hkx⟩ : Fin (w + 1)) ∈ Set.range r := by
        rw [hR, rowIff, (hwords k.toNat (by omega)).1, hk']
        exact hxW
      obtain ⟨i, hi⟩ := hxr
      exact ⟨i, by rw [hi]; simpa using hk'⟩
  · rw [Ypos_profile_eq]
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      have hx : c i ∈ Set.range c := ⟨i, rfl⟩
      rw [hC, colIff, (hwords (c i).val (by have := (c i).isLt; omega)).2] at hx
      exact (native_beta_words hW (by positivity) (by rw [hspan]; have := (c i).isLt; omega)).2.mpr hx
    · intro hk
      obtain ⟨hk0, hkw⟩ := mem_betaY_le W hW hk
      have hkx : k.toNat < w + 1 := by rw [hspan] at hkw; omega
      have hk' : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk0
      have hxW : Yw W k = 1 := (native_beta_words hW hk0 hkw.le).2.mp hk
      have hxr : (⟨k.toNat, hkx⟩ : Fin (w + 1)) ∈ Set.range c := by
        rw [hC, colIff, (hwords k.toNat (by omega)).2, hk']
        exact hxW
      obtain ⟨i, hi⟩ := hxr
      exact ⟨i, by rw [hi]; simpa using hk'⟩

/-- **`BAL-E11`.**  At a live window of a diagram `D` carrying the words of a connected mark `W` of
span `w`, with the row slot at position `s' < w` of `W` (a live row of `W`) and the column slot at
position `0`, the deleted entry `V bot t` of the live inverse is nonzero.  No second window and no
zero pin is used. -/
theorem live_corner_ne_zero_of_mark {D W : Diagram} (hD : IsConnectedSkew D)
    (hW : IsConnectedSkew W) {n w t₁ s' : ℕ} (hN : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (h1 : 1 ≤ t₁) (ht₁ : t₁ + (w + 1) ≤ n + 1) {s : Type} [Fintype s] [DecidableEq s]
    (r c : s ↪ Fin (w + 1)) (V : Matrix s s CohField)
    (iAB : (physicalRawMatrix (w + 1)).submatrix r c * V = 1)
    (hR : ∀ x, x ∈ Set.range r ↔ strideWindow ht₁ x ∈
      Set.range (wholeProperRows (cellProfile D).2 hN))
    (hC : ∀ x, x ∈ Set.range c ↔ strideWindow ht₁ x ∈
      Set.range (wholeProperCols (cellProfile D).2 hN))
    (hwords : ∀ k : ℕ, k ≤ w → Xw D ((t₁ + k : ℕ) : ℤ) = Xw W (k : ℤ) ∧
      Yw D ((t₁ + k : ℕ) : ℤ) = Yw W (k : ℤ))
    (hspan : span W = w) (t bot : s) (ht : (r t).val = s') (hb : (c bot).val = 0)
    (hs'X : Xw W (s' : ℤ) = 1) (hsw : s' ≤ w) :
    V bot t ≠ 0 := by
  obtain ⟨hXe, hYe⟩ := live_flag_positions_eq hD hW hN h1 ht₁ r c hR hC hwords hspan
  have hw : (w : ℤ) = (profileBetaDiagram (cellProfile W).2).row 0 -
      (profileBetaDiagram (cellProfile W).2).col (Fin.last _) := by
    change (w : ℤ) = (cellProfile W).2.xi 0 - (cellProfile W).2.zeta (Fin.last _)
    rw [(cellProfile W).2.zeta_last, sub_zero, ← span_eq_xi_zero hW, hspan]
  have hs'U : (s' : ℤ) ∈ Xpos (profileBetaDiagram (cellProfile W).2) := by
    rw [Xpos_profile_eq]
    exact (native_beta_words hW (by positivity) (by rw [hspan]; exact_mod_cast hsw)).1.mpr hs'X
  refine live_minor_corner_ne_zero_of_prefix r c V iAB t bot (fun l => ?_)
  rw [hXe, hYe]
  simp only [ht, hb, Nat.cast_zero]
  exact e11_minor_height_nonneg _ (profileBetaDiagram_connected _) hw hs'U hsw l

end SkewRestorationBash
