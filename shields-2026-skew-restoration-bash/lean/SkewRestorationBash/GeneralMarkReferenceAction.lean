/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.GeneralMarkQuotient
import SkewRestorationBash.RefActionPrefix
import SkewRestorationBash.SameChildWindowReceipt

/-!
# The normalized reference action of a composite against a composite of the same span

At every legal mark, two composites `ω ∘ D₁`, `ω ∘ D₂` of the same span have profiles whose creation
coefficients below `span D · p` differ by a grid-supported unit quotient (`general_prefix_quotient`),
the first-window block being invertible by a physical cut at the period
(`invertible'_of_cut_profile`).  With a physical cut of each composite at a position `K` not exceeding
`span D · p`, the normalized actions of the two inverses on the spectator `δ(raw)` agree in the rows
below `K` once the derivation fixes the quotient (`reference_action_prefix`).
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix

section Flags

private theorem profile_bounds {n : ℕ} (P : CornerGluing.Profile n) (i : Fin n) :
    (0 < P.xi i.succ ∧ P.xi i.succ < (span P.cells : ℤ)) ∧
    (0 < P.zeta i.castSucc ∧ P.zeta i.castSucc < (span P.cells : ℤ)) := by
  have htop : (span P.cells : ℤ) = P.xi 0 := by
    change (CornerGluing.span P.cells : ℤ) = _
    rw [P.span_cells_eq_topVar, CornerGluing.Profile.topVar_coe]
  have hx := P.xi_strictAnti (Fin.succ_pos i)
  rw [← htop] at hx
  have hy := P.zeta_strictAnti (Fin.castSucc_lt_last i)
  rw [P.zeta_last] at hy
  exact ⟨⟨P.xi_pos _, hx⟩, ⟨hy, (P.zeta_le_xi_succ i).trans_lt hx⟩⟩

/-- The proper columns of a profile avoid the position `0`. -/
theorem profile_cols_zero_absent {n d : ℕ} (P : CornerGluing.Profile n)
    (cols : Fin n ↪ Fin (d + 1)) (hc : ∀ i, ((cols i).val : ℤ) = P.zeta i.castSucc) :
    0 ∉ Set.range cols := by
  rintro ⟨j, hj⟩
  have h0 := hc j
  rw [hj, Fin.val_zero, Nat.cast_zero] at h0
  have hp := (profile_bounds P j).2.1
  omega

/-- **The first-window block of a composite is invertible.**  A physical cut at the period and an
inverse of the retained submatrix give `Invertible'` for the lists read off the words of the
composite. -/
theorem first_window_invertible {ω : MarkedInner} (hω : ω.IsLegal) {D : Diagram}
    {n d : ℕ} (P : CornerGluing.Profile n) (u : ℤ × ℤ)
    (hP : ω.compose D = CornerGluing.translate u P.cells) (hD : IsConnectedSkew D)
    (hspan : (span P.cells : ℤ) = (span (ω.compose D) : ℤ)) (hpS : ω.period ≤ (span P.cells : ℤ))
    {K : Type*} [Field K] (raw : ℕ → K)
    (rows cols : Fin n ↪ Fin (d + 1))
    (hr : ∀ i, ((rows i).val : ℤ) = P.xi i.succ) (hc : ∀ i, ((cols i).val : ℤ) = P.zeta i.castSucc)
    (B : Matrix (Fin n) (Fin n) K)
    (hAB : (Shields.toeplitzLower raw (d + 1)).submatrix rows cols * B = 1)
    (hcut : HasPhysicalSquareCutBefore (ω.compose D) ω.period.toNat) :
    PeriodicModule.Invertible' ((Finset.range ω.period.toNat).filter fun i =>
        1 ≤ i ∧ Xw (ω.compose D) (i : ℤ) = 1)
      ((Finset.range ω.period.toNat).filter fun i => 1 ≤ i ∧ Yw (ω.compose D) (i : ℤ) = 1)
      raw := by
  have hpcast : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg hω.period_pos.le
  have hP' : ω.compose D = SkewGluing.translate u P.cells := hP
  have hsq := original_profile_flags_at_physical_cut P u hP' ω.period.toNat hcut rows cols hr hc
  have hw : ∀ k : ℤ, 0 ≤ k → k ≤ (span P.cells : ℤ) →
      Xw P.cells k = Xw (ω.compose D) k ∧ Yw P.cells k = Yw (ω.compose D) k := by
    intro k h0 h2
    rw [hP]
    have := words_translate_closed P.isConnectedSkew_cells u h0 h2
    exact ⟨this.1.symm, this.2.symm⟩
  refine invertible'_of_cut_profile raw rows cols B hAB
    (p := ω.period.toNat) (fun i => hsq i) _ _ ?_ ?_
  · intro i
    rw [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, hi1, hX⟩
      have hi0 : (0 : ℤ) < i := by exact_mod_cast hi1
      have hiS : (i : ℤ) < span P.cells := by
        have : (i : ℤ) < ω.period := by rw [← hpcast]; exact_mod_cast hi
        omega
      obtain ⟨j, hj⟩ := (original_profile_proper_flag_words P hi0 hiS).1.mpr
        ((hw i hi0.le hiS.le).1.trans hX)
      refine ⟨j, ?_, hi⟩
      have := hr j
      rw [show P.xi j.succ = (i : ℤ) from hj] at this
      exact_mod_cast this
    · rintro ⟨j, hj, hi⟩
      have hb := (profile_bounds P j).1
      have hxi : P.xi j.succ = (i : ℤ) := by rw [← hr j, hj]
      have hi0 : (0 : ℤ) < i := by rw [← hxi]; exact hb.1
      have hiS : (i : ℤ) < span P.cells := by rw [← hxi]; exact hb.2
      refine ⟨hi, by exact_mod_cast hi0, ?_⟩
      have := (original_profile_proper_flag_words P hi0 hiS).1.mp ⟨j, hxi⟩
      exact ((hw i hi0.le hiS.le).1.symm.trans this)
  · intro c'
    rw [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, hi1, hY⟩
      have hi0 : (0 : ℤ) < c' := by exact_mod_cast hi1
      have hiS : (c' : ℤ) < span P.cells := by
        have : (c' : ℤ) < ω.period := by rw [← hpcast]; exact_mod_cast hi
        omega
      obtain ⟨j, hj⟩ := (original_profile_proper_flag_words P hi0 hiS).2.mpr
        ((hw c' hi0.le hiS.le).2.trans hY)
      refine ⟨j, ?_, hi⟩
      have := hc j
      rw [show P.zeta j.castSucc = (c' : ℤ) from hj] at this
      exact_mod_cast this
    · rintro ⟨j, hj, hi⟩
      have hb := (profile_bounds P j).2
      have hzt : P.zeta j.castSucc = (c' : ℤ) := by rw [← hc j, hj]
      have hi0 : (0 : ℤ) < c' := by rw [← hzt]; exact hb.1
      have hiS : (c' : ℤ) < span P.cells := by rw [← hzt]; exact hb.2
      refine ⟨hi, by exact_mod_cast hi0, ?_⟩
      have := (original_profile_proper_flag_words P hi0 hiS).2.mp ⟨j, hzt⟩
      exact ((hw c' hi0.le hiS.le).2.symm.trans this)

end Flags

section Action

variable {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}

/-- **The normalized reference action of a composite against a composite of the same span, at every
legal mark.**  `P₁`, `P₂` are the profiles of `ω ∘ D₁`, `ω ∘ D₂` in one ambient window of the closed span,
with the full retained inverses.  Both composites have a physical cut at the period and at `Kc ≤
span D · p`.  If the derivation `δ` fixes the quotient of the two creation series below `Kc`, the
normalized inverses act alike on the spectator `δ(raw)` in the rows below `Kc`. -/
theorem general_reference_action (c : SelectedCoordinate X hX) {ω : MarkedInner} (hω : ω.IsLegal)
    {s t : ℤ} (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period) {D₁ D₂ : Diagram}
    (hD₁ : IsConnectedSkew D₁) (hD₂ : IsConnectedSkew D₂) (hspan : span D₁ = span D₂)
    {n₁ n₂ d : ℕ} (P₁ : CornerGluing.Profile n₁) (P₂ : CornerGluing.Profile n₂) (u₁ u₂ : ℤ × ℤ)
    (hP₁ : ω.compose D₁ = CornerGluing.translate u₁ P₁.cells)
    (hP₂ : ω.compose D₂ = CornerGluing.translate u₂ P₂.cells)
    (hd₁ : (d : ℤ) = (span P₁.cells : ℤ)) (hd₂ : (d : ℤ) = (span P₂.cells : ℤ))
    (rows₁ cols₁ : Fin n₁ ↪ Fin (d + 1)) (rows₂ cols₂ : Fin n₂ ↪ Fin (d + 1))
    (hr₁ : ∀ i, ((rows₁ i).val : ℤ) = P₁.xi i.succ)
    (hc₁ : ∀ i, ((cols₁ i).val : ℤ) = P₁.zeta i.castSucc)
    (hr₂ : ∀ i, ((rows₂ i).val : ℤ) = P₂.xi i.succ)
    (hc₂ : ∀ i, ((cols₂ i).val : ℤ) = P₂.zeta i.castSucc)
    (B₁ : Matrix (Fin n₁) (Fin n₁) (OtherField c.top))
    (B₂ : Matrix (Fin n₂) (Fin n₂) (OtherField c.top))
    (hAB₁ : (residuePhysicalRawMatrix c (d + 1)).submatrix rows₁ cols₁ * B₁ = 1)
    (hBA₁ : B₁ * (residuePhysicalRawMatrix c (d + 1)).submatrix rows₁ cols₁ = 1)
    (hAB₂ : (residuePhysicalRawMatrix c (d + 1)).submatrix rows₂ cols₂ * B₂ = 1)
    (hBA₂ : B₂ * (residuePhysicalRawMatrix c (d + 1)).submatrix rows₂ cols₂ = 1)
    (hcutp : HasPhysicalSquareCutBefore (ω.compose D₁) ω.period.toNat)
    {k : ℕ} (hKle : k + 1 ≤ span D₁ * ω.period.toNat)
    (hcut₁ : HasPhysicalSquareCutBefore (ω.compose D₁) (k + 1))
    (hcut₂ : HasPhysicalSquareCutBefore (ω.compose D₂) (k + 1))
    (δ : Derivation ℚ (OtherField c.top) (OtherField c.top))
    (hfix : ∀ b : ℕ → OtherField c.top, b 0 = 1 →
      (∀ m < k + 1,
        columnCoefficients (creationColumn (embeddedNegativeInverse rows₁ cols₁ B₁)
          (residuePhysicalRawMatrix c (d + 1)) (Pi.single 0 1)) m =
        Shields.convCoeff (columnCoefficients (creationColumn
          (embeddedNegativeInverse rows₂ cols₂ B₂) (residuePhysicalRawMatrix c (d + 1))
          (Pi.single 0 1))) b m) →
      ∀ m < k + 1, δ (b m) = 0) :
    let H := residuePhysicalRawMatrix c (d + 1)
    let v : Fin (d + 1) → OtherField c.top := fun j => δ (residuePhysicalLetters c j.val)
    ∀ i : Fin (d + 1), i.val < k + 1 →
      (normalizedInverse (physicalCapGauge H rows₁ cols₁ B₁
          (profile_cols_zero_absent P₁ cols₁ hc₁)) (embeddedNegativeInverse rows₁ cols₁ B₁) *ᵥ v) i =
        (normalizedInverse (physicalCapGauge H rows₂ cols₂ B₂
          (profile_cols_zero_absent P₂ cols₂ hc₂)) (embeddedNegativeInverse rows₂ cols₂ B₂) *ᵥ v) i := by
  intro H v i hi
  have hF₁ : IsConnectedSkew (ω.compose D₁) := hω.isConnectedSkew_compose hD₁
  have hF₂ : IsConnectedSkew (ω.compose D₂) := hω.isConnectedSkew_compose hD₂
  have hsp₁ : span P₁.cells = span (ω.compose D₁) := by
    rw [hP₁]; exact (CornerGluing.span_translate u₁).symm
  have hsp₂ : span P₂.cells = span (ω.compose D₂) := by
    rw [hP₂]; exact (CornerGluing.span_translate u₂).symm
  have hpS : ω.period ≤ (span P₁.cells : ℤ) := by
    rw [hsp₁, MarkedInner.span_compose hD₁ hω]
    have hs := span_pos hD₁
    have hw : (0 : ℤ) ≤ ω.width := by positivity
    have := mul_le_mul_of_nonneg_right hs hω.period_pos.le
    push_cast
    nlinarith
  have hA := first_window_invertible hω P₁ u₁ hP₁ hD₁ (by rw [hsp₁]) hpS
    (residuePhysicalLetters c) rows₁ cols₁ hr₁ hc₁ B₁ hAB₁ hcutp
  obtain ⟨b, hb0, -, hb⟩ := general_prefix_quotient hω hph hp hD₁ hD₂ hspan P₁ P₂ u₁ u₂ hP₁ hP₂
    hd₁ hd₂ (residuePhysicalLetters c) rows₁ cols₁ rows₂ cols₂ hr₁ hc₁ hr₂ hc₂ B₁ B₂ hAB₁ hAB₂
    (profile_cols_zero_absent P₁ cols₁ hc₁) (profile_cols_zero_absent P₂ cols₂ hc₂) hA
  have hbK : ∀ m < k + 1, _ := fun m hm => hb m (lt_of_lt_of_le hm hKle)
  have hKd : k + 1 ≤ d + 1 := by
    have hpcast : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg hω.period_pos.le
    have hdZ : (d : ℤ) = (span D₁ : ℤ) * ω.period + ω.width := by
      rw [hd₁, hsp₁, MarkedInner.span_compose hD₁ hω]
    have hw : (0 : ℤ) ≤ ω.width := by positivity
    have h1 : ((k + 1 : ℕ) : ℤ) ≤ ((span D₁ * ω.period.toNat : ℕ) : ℤ) := by exact_mod_cast hKle
    push_cast at h1
    rw [hpcast] at h1
    have : ((k + 1 : ℕ) : ℤ) ≤ ((d + 1 : ℕ) : ℤ) := by push_cast; omega
    exact_mod_cast this
  have hs₁ := original_profile_flags_at_physical_cut P₁ u₁ hP₁ (k + 1) hcut₁ rows₁ cols₁ hr₁ hc₁
  have hs₂ := original_profile_flags_at_physical_cut P₂ u₂ hP₂ (k + 1) hcut₂ rows₂ cols₂ hr₂ hc₂
  have hN₁ := residue_embedded_inverse_has_cut c rows₁ cols₁ B₁ (k + 1) hs₁ hAB₁ hBA₁
  have hN₂ := residue_embedded_inverse_has_cut c rows₂ cols₂ B₂ (k + 1) hs₂ hAB₂ hBA₂
  exact reference_action_prefix c hKd rows₁ cols₁ B₁ rows₂ cols₂ B₂
    (profile_cols_zero_absent P₁ cols₁ hc₁) (profile_cols_zero_absent P₂ cols₂ hc₂)
    hAB₁ hBA₁ hAB₂ hBA₂ hN₁ hN₂ δ b hb0 (hfix b hb0 hbK) hbK i hi

end Action

end SkewRestorationBash
