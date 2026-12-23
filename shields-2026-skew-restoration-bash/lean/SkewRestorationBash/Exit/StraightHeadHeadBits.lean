/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadBandBits
import SkewRestorationBash.Exit.StraightHeadHeadWindow
import SkewRestorationBash.Exit.StraightHeadFreeBits

/-!
# Head windows of the source depend only on the coarse bits

Two balanced head windows `[jp, jp + w + 1)`, `[j'p, j'p + w + 1)` of `η.compose C` at grids with
the same coarse bits have the same determinant and the same number of rows.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner

theorem band_words_eq_of_bits_legal {ω : MarkedInner} (h : ω.IsLegal) (hf : 2 ≤ ω.period)
    {A : Diagram} (hA : IsConnectedSkew A) {j j' x : ℤ} (hj : 0 ≤ j) (hjm : j ≤ (span A : ℤ))
    (hj' : 0 ≤ j') (hjm' : j' ≤ (span A : ℤ)) (hx : 0 ≤ x) (hw : x ≤ ω.widthZ)
    (hX : Xw A j = Xw A j') (hY : Yw A j = Yw A j') :
    Xw (ω.compose A) (j * ω.period + x) = Xw (ω.compose A) (j' * ω.period + x) ∧
      Yw (ω.compose A) (j * ω.period + x) = Yw (ω.compose A) (j' * ω.period + x) := by
  by_cases hW : ω.W.Nonempty
  · obtain ⟨s, t, hph⟩ := (show ω.IsLegalNonempty from ⟨h, hW⟩).exists_phases
    exact band_words_eq_of_bits ⟨h, hW⟩ hph hf hA hj hjm hj' hjm' hx hw hX hY
  · have hE : ω.IsLegalEmpty := ⟨h, Finset.not_nonempty_iff_eq_empty.mp hW⟩
    have hz := hE.width_zero
    have hx0 : x = 0 := by omega
    subst hx0
    have a1 := terminal_empty_native_band_words hE hA hj hjm
    have a2 := terminal_empty_native_band_words hE hA hj' hjm'
    simp only [add_zero]
    rw [a1.1, a1.2, a2.1, a2.2, hX, hY]
    exact ⟨rfl, rfl⟩

open scoped Classical in
theorem head_window_eq_of_bits {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C : Diagram} (hC : IsConnectedSkew C) {n M : ℕ} (hMC : M = span C)
    (hN : n + 1 = M * η.period.toNat + η.width)
    (hw : η.width < η.period.toNat)
    (hTF : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    {j j' : ℕ} (hj : 1 ≤ j) (hjM : j < M) (hj' : 1 ≤ j') (hjM' : j' < M)
    (hX : Xw C j = Xw C j') (hY : Yw C j = Yw C j')
    (hcw : ∀ i, (j * η.period.toNat ≤ (wholeProperRows (cellProfile (η.compose C)).2 hTF i).val ∧
        (wholeProperRows (cellProfile (η.compose C)).2 hTF i).val <
          j * η.period.toNat + (η.width + 1)) ↔
      (j * η.period.toNat ≤ (wholeProperCols (cellProfile (η.compose C)).2 hTF i).val ∧
        (wholeProperCols (cellProfile (η.compose C)).2 hTF i).val <
          j * η.period.toNat + (η.width + 1)))
    (hcw' : ∀ i, (j' * η.period.toNat ≤ (wholeProperRows (cellProfile (η.compose C)).2 hTF i).val ∧
        (wholeProperRows (cellProfile (η.compose C)).2 hTF i).val <
          j' * η.period.toNat + (η.width + 1)) ↔
      (j' * η.period.toNat ≤ (wholeProperCols (cellProfile (η.compose C)).2 hTF i).val ∧
        (wholeProperCols (cellProfile (η.compose C)).2 hTF i).val <
          j' * η.period.toNat + (η.width + 1))) :
    properWindowDet (cellProfile (η.compose C)).2 hTF (j * η.period.toNat)
        (j * η.period.toNat + (η.width + 1)) =
      properWindowDet (cellProfile (η.compose C)).2 hTF (j' * η.period.toNat)
        (j' * η.period.toNat + (η.width + 1)) ∧
    (properWindowRows (cellProfile (η.compose C)).2 hTF (j * η.period.toNat)
        (j * η.period.toNat + (η.width + 1))).card =
      (properWindowRows (cellProfile (η.compose C)).2 hTF (j' * η.period.toNat)
        (j' * η.period.toNat + (η.width + 1))).card := by
  have hF := hη.isConnectedSkew_compose hC
  have hpZ : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  have hpp : 0 < η.period.toNat := by have := hη.period_pos; omega
  have hb1 : j * η.period.toNat + (η.width + 1) ≤ n + 1 := by
    have : (j + 1) * η.period.toNat ≤ M * η.period.toNat := Nat.mul_le_mul_right _ hjM
    have h2 : (j + 1) * η.period.toNat = j * η.period.toNat + η.period.toNat := by ring
    omega
  have hb2 : j' * η.period.toNat + (η.width + 1) ≤ n + 1 := by
    have : (j' + 1) * η.period.toNat ≤ M * η.period.toNat := Nat.mul_le_mul_right _ hjM'
    have h2 : (j' + 1) * η.period.toNat = j' * η.period.toNat + η.period.toNat := by ring
    omega
  have hpos1 : 0 < j * η.period.toNat := Nat.mul_pos (by omega) hpp
  have hpos2 : 0 < j' * η.period.toNat := Nat.mul_pos (by omega) hpp
  have hjs : (j : ℤ) ≤ (span C : ℤ) := by exact_mod_cast (by omega : j ≤ span C)
  have hjs' : (j' : ℤ) ≤ (span C : ℤ) := by exact_mod_cast (by omega : j' ≤ span C)
  have hwords : ∀ i : Fin (η.width + 1),
      Xw (η.compose C) (((j * η.period.toNat + i.val : ℕ)) : ℤ) =
        Xw (η.compose C) (((j' * η.period.toNat + i.val : ℕ)) : ℤ) ∧
      Yw (η.compose C) (((j * η.period.toNat + i.val : ℕ)) : ℤ) =
        Yw (η.compose C) (((j' * η.period.toNat + i.val : ℕ)) : ℤ) := by
    intro i
    have hiw : (i.val : ℤ) ≤ η.widthZ := by
      have := i.isLt
      change (i.val : ℤ) ≤ (η.width : ℤ)
      omega
    have := band_words_eq_of_bits_legal hη (by omega : 2 ≤ η.period) hC (j := (j : ℤ))
      (j' := (j' : ℤ)) (x := (i.val : ℤ)) (by positivity) hjs (by positivity) hjs' (by positivity)
      hiw (by simpa using hX) (by simpa using hY)
    push_cast
    rw [hpZ]
    exact this
  exact ⟨properWindowDet_eq_of_words (D₁ := η.compose C) (D₂ := η.compose C) (hT₁ := hTF)
      (hT₂ := hTF) hF hF hb1 hb2 hpos1 hpos2 hcw hcw' (fun i => (hwords i).1) (fun i => (hwords i).2),
    properWindowRows_card_eq_of_words (D₁ := η.compose C) (D₂ := η.compose C) (hT₁ := hTF)
      (hT₂ := hTF) hF hF hb1 hb2 hpos1 hpos2 hcw hcw' (fun i => (hwords i).1)
      (fun i => (hwords i).2)⟩

end SkewRestorationBash
