/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.CellMarkSmallBand
import SkewRestorationClock.SharedHeadWindows
import SkewRestorationClock.WideMarkAdmission

/-!
# The original full mark is an inner-class invariant

The literal and rotated exits carry the whole mark. For a nonrotation
mate the strict lower joint package gives the actual nondividing fork,
and its width falls in the short, two-period, or wide band.
-/

namespace SkewRestorationClock

open SkewGluing MarkedInner

private theorem full_mark_of_translate {ω : MarkedInner} (hω : ω.IsLegal) {Z : Diagram}
    {v : ℤ × ℤ} (hZ : Z = SkewGluing.translate v ω.E) :
    let α := ω.translate (-(sw ω.E))
    let β : MarkedInner := ⟨SkewGluing.normalize Z, α.W, ω.v, ω.case⟩
    let γ := β.translate (sw Z)
    γ.IsLegal ∧ γ.E = Z ∧ γ.period = ω.period ∧ γ.width = ω.width ∧
      γ.case = ω.case ∧ γ.v = ω.v ∧ β.hatMark β.W = α.hatMark α.W := by
  let α := ω.translate (-(sw ω.E))
  let β : MarkedInner := ⟨SkewGluing.normalize Z, α.W, ω.v, ω.case⟩
  let γ := β.translate (sw Z)
  change γ.IsLegal ∧ γ.E = Z ∧ γ.period = ω.period ∧ γ.width = ω.width ∧
    γ.case = ω.case ∧ γ.v = ω.v ∧ β.hatMark β.W = α.hatMark α.W
  have hN : SkewGluing.normalize Z = SkewGluing.normalize ω.E := by
    rw [hZ, normalize_translate hω.1.1.2.1]
  have hβα : β = α := by
    change (MarkedInner.mk (SkewGluing.normalize Z) α.W ω.v ω.case) =
      (MarkedInner.mk (SkewGluing.normalize ω.E) α.W ω.v ω.case)
    exact congrArg (fun E => MarkedInner.mk E α.W ω.v ω.case) hN
  have hα : α.IsLegal := isLegal_translate _ hω
  have hβ : β.IsLegal := hβα.symm ▸ hα
  refine ⟨isLegal_translate _ hβ, ?_, rfl, ?_, rfl, rfl, ?_⟩
  · change SkewGluing.translate (sw Z) (SkewGluing.normalize Z) = Z
    unfold SkewGluing.normalize
    rw [SkewGluing.translate_translate, add_neg_cancel, SkewGluing.translate_zero]
  · change (β.translate (sw Z)).width = ω.width
    rw [width_translate, hβα]
    exact width_translate _ _
  · rw [hβα]

/-- The uniform mark admission: an arbitrary actual connected coequal inner
carries the full original mark in one of the two permitted whole frames.
The normalized mark uses the original carried cells, displacement, case,
and ordinary gauge; the hatted marks agree in that frame. The only use of
the joint package is strictly below the occupied area of the original parent.
No occurrence of the child and no chart on a specified mate parent is assumed. -/
theorem uniform_original_mark_admission {n : ℕ}
    (hJ : SkewAreaInduction.JointPackage n) {F Y : Diagram}
    {χ : Chart} (hχ : χ.IsSourceMinimal F) (hF : F.card = n + 1)
    (hY : IsConnectedSkew Y) (hSchur : cellSchur χ.ω.E = cellSchur Y) :
    ∃ Z : Diagram, (Z = Y ∨ Z = SkewGluing.rotate Y) ∧
      let α := χ.ω.translate (-(sw χ.ω.E))
      let β : MarkedInner := ⟨SkewGluing.normalize Z, α.W, χ.ω.v, χ.ω.case⟩
      let γ := β.translate (sw Z)
      γ.IsLegal ∧ γ.E = Z ∧ γ.period = χ.ω.period ∧ γ.width = χ.ω.width ∧
        γ.case = χ.ω.case ∧ γ.v = χ.ω.v ∧ β.hatMark β.W = α.hatMark α.W := by
  rcases nondividing_fork hJ hχ hF hY hSchur with hrot | hC
  · have hω := hχ.1.2.2.2
    rcases hrot with ⟨u, hu⟩ | ⟨u, hu⟩
    · exact ⟨Y, Or.inl rfl, full_mark_of_translate hω hu⟩
    · have hrot : SkewGluing.rotate Y = SkewGluing.translate (-u) χ.ω.E := by
        rw [hu, rotate_translate_eq, SkewGluing.rotate_rotate]
      exact ⟨SkewGluing.rotate Y, Or.inr rfl, full_mark_of_translate hω hrot⟩
  · obtain ⟨C⟩ := hC
    let q := C.source.period.toNat
    have hq : 2 ≤ q := C.period_ge_two
    by_cases hsmall : χ.ω.width < q
    · exact C.narrow_band_mark_admission hχ hsmall
    by_cases hwide : 2 * q - 1 ≤ χ.ω.width
    · have hψ := C.source_minimal.1
      have hq₂ : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
      change (2 : ℤ) ≤ (C.source.period.toNat : ℤ) at hq₂
      rw [hψ.period_toNat] at hq₂
      have hwNat : 2 * q ≤ χ.ω.width + 1 := by omega
      have hwInt : (2 : ℤ) * (q : ℤ) ≤ (χ.ω.width : ℤ) + 1 := by exact_mod_cast hwNat
      change (2 : ℤ) * (C.source.period.toNat : ℤ) ≤ (χ.ω.width : ℤ) + 1 at hwInt
      rw [hψ.period_toNat] at hwInt
      have hw : 2 * C.source.period - 1 ≤ χ.ω.widthZ := by
        change 2 * C.source.period - 1 ≤ (χ.ω.width : ℤ)
        omega
      have h := actual_wide_mark_admission hχ hψ C.source_minimal.2.1 hq₂ hw
        C.period_not_dvd hY hSchur
      exact ⟨Y, Or.inl rfl, h.2.2.2⟩
    have hmid₀ : q ≤ χ.ω.width := Nat.le_of_not_gt hsmall
    have hmid₁ : χ.ω.width ≤ 2 * q - 2 := by omega
    exact C.two_period_mark_admission hχ hSchur hmid₀ hmid₁

end SkewRestorationClock
