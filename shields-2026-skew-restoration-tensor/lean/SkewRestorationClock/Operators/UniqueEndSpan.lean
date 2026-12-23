/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/UniqueEndSpan.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.UniqueEndPoly
import SkewRestorationClock.Operators.UniqueEndChange
import SkewRestorationClock.Operators.UpperWitnesses
import SkewRestorationClock.Ribbon.ExtremeValue

/-!
# The first row of a head: the last nonzero entry

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, nonspanning heads): "In the first row the last nonzero entry is the extreme reciprocal
monic, or 1 for a unit.  Thus the paired first row fixes `d` ... by partial fractions at the largest
span", and «The two readings of the Jacobi--Trudi determinant» (`lem:paired`): "The leading terms of
reciprocal monics in the same largest letter cannot cancel."

* `row0_extreme`: if the first row of a head has a nonzero entry at `y > 0` and none above `y`, then
  `∂_{h_y}(1 / L_{0,y}) = 1` (`extreme_value` for the component of the column `0`).
* `row0_no_cancel`: two heads whose first rows have no entry above `y > 0` and whose entries at `y`
  sum to zero have both entries zero.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries Matrix

theorem row0_extreme {w : ℕ} (H : HeadBoard w) (y : Fin (w + 1)) (hy : 0 < (y : ℕ))
    (hne : H.L 0 y ≠ 0) (hnone : ∀ y' : Fin (w + 1), (y : ℕ) < (y' : ℕ) → H.L 0 y' = 0)
    (ℓ : ℕ+) (hℓ : (ℓ : ℕ) = (y : ℕ)) :
    extendDer (letterDer ℓ) (H.L 0 y)⁻¹ = 1 := by
  classical
  have hxC : (0 : Fin (w + 1)) ∈ H.C := by
    by_contra h; exact hne (H.hL.row_eq_zero 0 h y)
  have hyI : y ∈ H.I := by
    by_contra h; exact hne (H.hL.col_eq_zero 0 y h)
  obtain ⟨c', hc'⟩ := H.e.surjective ⟨y, hyI⟩
  set cx : H.C := ⟨0, hxC⟩ with hcx
  have hcut : ∀ c c' : H.C, compIdx H.e c < compIdx H.e c' →
      ((H.e c : Fin (w + 1)) : ℕ) < (c' : Fin (w + 1)) := sorted_cut
  have hec : ((H.e c' : H.I) : Fin (w + 1)) = y := by rw [hc']
  have hlt : ((cx : Fin (w + 1)) : ℕ) < ((H.e c' : Fin (w + 1)) : ℕ) := by
    rw [hec]; simpa [hcx] using hy
  have hne' : H.L (cx : Fin (w + 1)) (H.e c' : Fin (w + 1)) ≠ 0 := by
    rw [hec]; exact hne
  have hcomp := L_upper_same_comp H.hL H.e (compIdx H.e) hcut cx c' hlt hne'
  obtain ⟨n, φ, hr, hc, hle, hint⟩ := component_data H.e H.he H.hweak cx
  obtain ⟨i0, hi0⟩ := φ.surjective ⟨cx, rfl⟩
  obtain ⟨t', ht'⟩ := φ.surjective ⟨c', hcomp.symm⟩
  have hφ0 : (φ 0).1 = cx := by
    have h1 : (φ 0).1 ≤ (φ i0).1 := φ.monotone (Fin.zero_le i0)
    have h2 : (φ i0).1 = cx := congrArg Subtype.val hi0
    rw [h2] at h1
    apply le_antisymm h1
    apply Subtype.coe_le_coe.mp
    rw [Fin.le_def]
    simp [hcx]
  have hrho : ((H.e (φ (Fin.last n)).1 : Fin (w + 1)) : ℕ) = (y : ℕ) := by
    have hle1 : ((H.e c' : Fin (w + 1)) : ℕ) ≤ ((H.e (φ (Fin.last n)).1 : Fin (w + 1)) : ℕ) := by
      have h1 : c' ≤ (φ (Fin.last n)).1 := by
        have this' : (φ t').1 ≤ (φ (Fin.last n)).1 := φ.monotone (Fin.le_last t')
        have h2 : (φ t').1 = c' := congrArg Subtype.val ht'
        rwa [h2] at this'
      rcases h1.lt_or_eq with h | h
      · exact (H.he _ _ h).le
      · rw [h]
    have hent := inv_entry_ne_zero H.hL H.e (compIdx H.e) (fun c c' h => sorted_cut c c' h)
      (compIdx H.e cx) n φ.toEquiv hr hc hle hint 0 (Fin.last n)
    have h3 : (φ.toEquiv 0).1 = cx := hφ0
    rw [h3] at hent
    by_contra hneq
    have hgt : (y : ℕ) < ((H.e (φ (Fin.last n)).1 : Fin (w + 1)) : ℕ) := by
      rw [hec] at hle1; omega
    exact hent (hnone _ hgt)
  have hrhoF : (H.e (φ (Fin.last n)).1 : Fin (w + 1)) = y := Fin.ext hrho
  have hℓ' : (ℓ : ℤ) = (((H.e (φ (Fin.last n)).1 : Fin (w + 1)) : ℕ) : ℤ) -
      ((((φ 0).1 : H.C) : Fin (w + 1)).val : ℤ) := by
    rw [hrho, hφ0]; simp [hcx, hℓ]
  have key := extreme_value H.hL H.e (compIdx H.e) hcut (compIdx H.e cx) n φ.toEquiv hr hc hint ℓ hℓ'
  have h3 : (φ.toEquiv 0).1 = cx := hφ0
  have h4 : (H.e (φ.toEquiv (Fin.last n)).1 : Fin (w + 1)) = y := hrhoF
  rw [h3, h4] at key
  simpa [hcx] using key

theorem row0_no_cancel {w : ℕ} (HP HM : HeadBoard w) (y : Fin (w + 1)) (hy : 0 < (y : ℕ))
    (hP : ∀ y' : Fin (w + 1), (y : ℕ) < (y' : ℕ) → HP.L 0 y' = 0)
    (hM : ∀ y' : Fin (w + 1), (y : ℕ) < (y' : ℕ) → HM.L 0 y' = 0)
    (hsum : HP.L 0 y + HM.L 0 y = 0) : HP.L 0 y = 0 ∧ HM.L 0 y = 0 := by
  by_contra hcon
  have hP0 : HP.L 0 y ≠ 0 := by
    intro h
    apply hcon
    refine ⟨h, ?_⟩
    rw [h, zero_add] at hsum; exact hsum
  have hM0 : HM.L 0 y ≠ 0 := by
    intro h; rw [h, add_zero] at hsum; exact hP0 hsum
  have hℓ : ((⟨y, hy⟩ : ℕ+) : ℕ) = (y : ℕ) := rfl
  have e1 := row0_extreme HP y hy hP0 hP ⟨y, hy⟩ hℓ
  have e2 := row0_extreme HM y hy hM0 hM ⟨y, hy⟩ hℓ
  have hneg : HP.L 0 y = -HM.L 0 y := eq_neg_of_add_eq_zero_left hsum
  rw [hneg, inv_neg, map_neg, e2] at e1
  have h2 : (2 : LambdaField) ≠ 0 := two_ne_zero
  apply h2
  linear_combination -e1

/-- **The first rows of the mate heads vanish where those of the source do** (partial fractions at the
largest span).  If the paired sum of the gauged first-row entries of the mate heads equals that of the
source heads at every displacement, and the bare first rows of the source heads vanish above `d`, then
those of the mate heads vanish above `d`. -/
theorem row0_vanish_above {w : ℕ} (HP HM HS HT : HeadBoard w)
    (uP vP uM vM uS vS uT vT : LambdaField⟦X⟧)
    (huP : constantCoeff uP = 1) (hvP : constantCoeff vP = 1)
    (huM : constantCoeff uM = 1) (hvM : constantCoeff vM = 1)
    (huS : constantCoeff uS = 1) (hvS : constantCoeff vS = 1)
    (huT : constantCoeff uT = 1) (hvT : constantCoeff vT = 1)
    (hsum : ∀ y : ℕ, dDiag (mulMat w uP * HP.L * mulMat w vP) y 0 +
        dDiag (mulMat w uM * HM.L * mulMat w vM) y 0 =
      dDiag (mulMat w uS * HS.L * mulMat w vS) y 0 + dDiag (mulMat w uT * HT.L * mulMat w vT) y 0)
    (d : ℕ) (hS : ∀ y : Fin (w + 1), d < (y : ℕ) → HS.L 0 y = 0)
    (hT : ∀ y : Fin (w + 1), d < (y : ℕ) → HT.L 0 y = 0) :
    ∀ y : Fin (w + 1), d < (y : ℕ) → HP.L 0 y = 0 ∧ HM.L 0 y = 0 := by
  classical
  have d0 : ∀ (A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) (y : Fin (w + 1)),
      dDiag A (y : ℕ) 0 = A 0 y := by
    intro A y
    unfold dDiag
    rw [dif_pos (by have := y.2; omega)]
    simp [Fin.ext_iff]
  suffices h : ∀ k : ℕ, ∀ y : Fin (w + 1), d < (y : ℕ) → w - (y : ℕ) = k →
      HP.L 0 y = 0 ∧ HM.L 0 y = 0 by
    intro y hy; exact h _ y hy rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro y hy hk
    have hP : ∀ y' : Fin (w + 1), (y : ℕ) < (y' : ℕ) → HP.L 0 y' = 0 :=
      fun y' h => (ih (w - y') (by have := y'.2; omega) y' (by omega) rfl).1
    have hM : ∀ y' : Fin (w + 1), (y : ℕ) < (y' : ℕ) → HM.L 0 y' = 0 :=
      fun y' h => (ih (w - y') (by have := y'.2; omega) y' (by omega) rfl).2
    have hS' : ∀ y' : Fin (w + 1), (y : ℕ) < (y' : ℕ) → HS.L 0 y' = 0 :=
      fun y' h => hS y' (by omega)
    have hT' : ∀ y' : Fin (w + 1), (y : ℕ) < (y' : ℕ) → HT.L 0 y' = 0 :=
      fun y' h => hT y' (by omega)
    have g := fun (H : HeadBoard w) (u v : LambdaField⟦X⟧) (hu : constantCoeff u = 1)
      (hv : constantCoeff v = 1) (hr : ∀ y' : Fin (w + 1), (y : ℕ) < (y' : ℕ) → H.L 0 y' = 0) =>
      gauge_row0 u v hu hv (y : ℕ) H.L hr
    have h1 := hsum y
    rw [g HP uP vP huP hvP hP, g HM uM vM huM hvM hM, g HS uS vS huS hvS hS',
      g HT uT vT huT hvT hT', d0, d0, d0, d0, hS y hy, hT y hy] at h1
    rw [add_zero] at h1
    exact row0_no_cancel HP HM y (by omega) hP hM h1

end SkewRestorationClock.Operators
