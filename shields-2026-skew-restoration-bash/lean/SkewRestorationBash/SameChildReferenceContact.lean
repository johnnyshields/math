/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SameChildReferenceAll
import SkewRestorationBash.GeneralMarkReferenceContact

/-!
# The reference action of the same-child auxiliary, with the quotient cells derived

`auxiliary_reference_action_all` with its hypothesis on the grid quotient replaced by the constancy of
the probe functionals at the contact positions (`general_reference_action_contact`).  The auxiliary has a
physical cut before its last grid position (`native_auxiliary_cut_at_grid_end`), and the row probe has one
before every grid position, which is what puts the quotient on a window of complete periods.
-/

open scoped Matrix
open Finset

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix Rational PeriodicModule

variable {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}

/-- **The reference action of the same-child auxiliary against its row probe, from the probe
functionals.** -/
theorem auxiliary_reference_action_contact (c : SelectedCoordinate X hX) {ω : MarkedInner}
    (hω : ω.IsLegal) (hp : 2 ≤ ω.period) {D : Diagram} (hD : IsConnectedSkew D)
    {n₁ n₂ d : ℕ} (P₁ : CornerGluing.Profile n₁) (P₂ : CornerGluing.Profile n₂) (u₁ u₂ : ℤ × ℤ)
    (hP₁ : ω.compose (thickenedCoarse D) = CornerGluing.translate u₁ P₁.cells)
    (hP₂ : nativeRowProbe ω (span (thickenedCoarse D)) = CornerGluing.translate u₂ P₂.cells)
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
    (δ : Derivation ℚ (OtherField c.top) (OtherField c.top))
    (hcF : ∀ j r, (j, r) ∈ absentColumns (d := d) ω.period.toNat (span (thickenedCoarse D))
        ((Finset.range ω.period.toNat).filter fun i : ℕ =>
          1 ≤ i ∧ Yw (ω.compose (thickenedCoarse D)) (i : ℤ) = 1) cols₁ → ∀ m, m ≤ j →
      δ (columnCoefficients (creationColumn (embeddedNegativeInverse rows₂ cols₂ B₂)
        (residuePhysicalRawMatrix c (d + 1)) (Pi.single 0 1)) (m * ω.period.toNat + r)) = 0)
    (hdF : ∀ j r, (j, r) ∈ extraRows (d := d) ω.period.toNat (span (thickenedCoarse D))
        ((Finset.range ω.period.toNat).filter fun i : ℕ =>
          1 ≤ i ∧ Xw (ω.compose (thickenedCoarse D)) (i : ℤ) = 1) rows₁ → ∀ m, m ≤ j →
      δ (rawProdCoeff (residuePhysicalLetters c)
        (columnCoefficients (creationColumn (embeddedNegativeInverse rows₂ cols₂ B₂)
          (residuePhysicalRawMatrix c (d + 1)) (Pi.single 0 1)))
        (m * ω.period.toNat + r)) = 0) :
    let H := residuePhysicalRawMatrix c (d + 1)
    let v : Fin (d + 1) → OtherField c.top := fun j => δ (residuePhysicalLetters c j.val)
    ∀ i : Fin (d + 1), i.val < ω.period.toNat + span (ω.compose D) + 1 →
      (normalizedInverse (physicalCapGauge H rows₁ cols₁ B₁
          (profile_cols_zero_absent P₁ cols₁ hc₁)) (embeddedNegativeInverse rows₁ cols₁ B₁) *ᵥ v) i =
        (normalizedInverse (physicalCapGauge H rows₂ cols₂ B₂
          (profile_cols_zero_absent P₂ cols₂ hc₂)) (embeddedNegativeInverse rows₂ cols₂ B₂) *ᵥ v) i := by
  obtain ⟨s, t, hph⟩ := hω.exists_hasPhases
  have hA : IsConnectedSkew (thickenedCoarse D) := thickened_coarse_isConnectedSkew hD
  have hm : 0 < span (thickenedCoarse D) := by
    have := span_pos hA
    exact_mod_cast this
  have hR : IsConnectedSkew (rowCells 0 ((span (thickenedCoarse D) : ℕ) : ℤ)) :=
    isConnectedSkew_rowCells (by exact_mod_cast hm)
  have hspanR : span (rowCells 0 ((span (thickenedCoarse D) : ℕ) : ℤ)) =
      span (thickenedCoarse D) := SkewMarkedFactor.span_rowCells'
  have hP₂' : ω.compose (rowCells 0 ((span (thickenedCoarse D) : ℕ) : ℤ)) =
      CornerGluing.translate u₂ P₂.cells := hP₂
  obtain ⟨-, -, -, hcutp, hcutK⟩ := native_auxiliary_child_window_all hω hp hD
  obtain ⟨-, hgrid⟩ := native_row_probe_physical_cuts hω hp hm
  have hw : ω.width < ω.period.toNat := by
    have h := hω.2.2.1.2
    have := Int.toNat_of_nonneg hω.period_pos.le
    change (ω.width : ℤ) < ω.period at h
    omega
  have hspanY : (span (ω.compose D) : ℤ) = (span D : ℤ) * ω.period + ω.width := by
    rw [MarkedInner.span_compose hD hω]
  have hpcast : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg hω.period_pos.le
  have hspanYn : span (ω.compose D) = span D * ω.period.toNat + ω.width := by
    have : (span (ω.compose D) : ℤ) = ((span D * ω.period.toNat + ω.width : ℕ) : ℤ) := by
      push_cast; rw [hpcast]; exact hspanY
    exact_mod_cast this
  have hsA : span (thickenedCoarse D) = span D + 2 := by
    have h := span_eq_of_isConnectedSkew hA
    have hD' := span_eq_of_isConnectedSkew hD
    rw [(thickened_coarse_extrema hD).1, (thickened_coarse_extrema hD).2] at h
    omega
  have hKle : ω.period.toNat + span (ω.compose D) + 1 ≤
      span (thickenedCoarse D) * ω.period.toNat := by
    rw [hspanYn, hsA]; nlinarith
  have hcutK₂ : HasPhysicalSquareCutBefore (ω.compose (rowCells 0 ((span (thickenedCoarse D) : ℕ) : ℤ)))
      (ω.period.toNat + span (ω.compose D) + 1) := by
    have h := hgrid.2 (span D + 1) (by omega)
    have e : (span D + 1) * ω.period.toNat + ω.width + 1 =
        ω.period.toNat + span (ω.compose D) + 1 := by rw [hspanYn]; ring
    rw [e] at h
    exact h
  obtain ⟨k, hk⟩ : ∃ k, k + 1 = ω.period.toNat + span (ω.compose D) + 1 :=
    ⟨ω.period.toNat + span (ω.compose D), rfl⟩
  rw [← hk] at hKle hcutK hcutK₂ ⊢
  have hcutM₁ := native_auxiliary_cut_at_grid_end hω hp hD
  have hcutM₂ := hgrid.1 (span (thickenedCoarse D)) hm le_rfl
  exact general_reference_action_contact c hω hph hp hA hR hspanR.symm P₁ P₂ u₁ u₂ hP₁ hP₂' hd₁ hd₂
    rows₁ cols₁ rows₂ cols₂ hr₁ hc₁ hr₂ hc₂ B₁ B₂ hAB₁ hBA₁ hAB₂ hBA₂ hcutp hcutM₁ hcutM₂ hKle hcutK
    hcutK₂ δ hcF hdF



end SkewRestorationBash
