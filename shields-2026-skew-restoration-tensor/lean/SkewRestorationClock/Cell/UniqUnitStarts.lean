/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/UniqUnitStarts.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.UniqUnitCaps
import SkewRestorationClock.Cell.UniqCellCounts

/-!
# The unit starts of the first head and the initial head agree off the first row

Formalizes `shields-2026-skew-restoration-clock.tex`, «Heads» (`lem:unique-end`, `d = 0`): "For `d = 0`,
identical strict upper triangles already identify all positive components by their extreme intervals and rows,
so the diagonal changes count isolated units directly", and «Admitting a mark on a single copy»
(`prop:admission`): "Neither list contains zero".

* `unit_iff_of_gauged`: two heads whose gauged difference vanishes above the diagonal and at `(x, x)` start
  the color `1` (a unit) at `x` together (`gauge_peel`, `unit_diff_eq_diag`).
* `initial_shape_unit`: for `0 < x < w` the plain initial head starts a unit at `x` exactly when the turned
  initial head starts one at `w - x` (`CapStarts` for units, `hN`, `turn_indicator_unit`).
* `unitStartsOff_of_caps`: the first head and the initial head of the plus reading start a unit at every local
  position `l`, `1 ≤ l ≤ w`, together.  Inputs: `eq:free-first` in matrix form with the vanishing of the last
  column of the gauged difference of the first head and the terminal head at the rows `x < w` (`hlast`), the
  agreement at `w` (`hvanA`, `hdiagA`), the reflection of the terminal head, the initial heads of the
  mate against those of the source and the source caps.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Operators PowerSeries Matrix

/-- **Units from the gauged difference.** -/
theorem unit_iff_of_gauged {w : ℕ} (HP H : HeadBoard w) (u v : LambdaField⟦X⟧)
    (hu : constantCoeff u = 1) (hv : constantCoeff v = 1)
    (hvan : ∀ a b : Fin (w + 1), (a : ℕ) + 0 < (b : ℕ) →
      (mulMat w u * (HP.L - H.L) * mulMat w v) a b = 0)
    (x : Fin (w + 1)) (hd : (mulMat w u * (HP.L - H.L) * mulMat w v) x x = 0) :
    (x : ℕ) ∈ startsColor HP.e 1 ↔ (x : ℕ) ∈ startsColor H.e 1 := by
  classical
  obtain ⟨p1, p2⟩ := gauge_peel u v hu hv 0 (HP.L - H.L) _ rfl hvan
  have hup : ∀ a b : Fin (w + 1), a < b → HP.L a b = H.L a b := fun a b h => by
    have := p1 a b (by simpa using h)
    exact sub_eq_zero.mp (by simpa using this)
  have h1 := unit_diff_eq_diag HP H hup x
  have h2 := p2 x
  unfold dDiag at h2
  rw [dif_pos (by omega), dif_pos (by omega)] at h2
  have h3 : (HP.L - H.L) x x = 0 := by
    have e1 : (⟨(x : ℕ), by omega⟩ : Fin (w + 1)) = x := Fin.ext rfl
    have e2 : (⟨(x : ℕ) + 0, by omega⟩ : Fin (w + 1)) = x := Fin.ext (by simp)
    rw [e1, e2] at h2
    rw [h2]; exact hd
  have h4 : HP.L x x - H.L x x = 0 := by simpa using h3
  rw [h4] at h1
  by_cases hA : (x : ℕ) ∈ startsColor HP.e 1 <;> by_cases hB : (x : ℕ) ∈ startsColor H.e 1 <;>
    simp [hA, hB] at h1 ⊢

/-- **The initial heads of the two readings, units, off the ends.** -/
theorem initial_shape_unit {m w p M : ℕ} {CF IF : Finset (Fin (m + 1))} {eF : CF ≃ IF}
    (heF : ∀ c d : CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ))
    (hmM : m = M * p + w) (hM : 1 ≤ M)
    (hcutM : ∀ c' : CF, ((c' : Fin (m + 1)) : ℕ) < (M - 1) * p →
      ((eF c' : Fin (m + 1)) : ℕ) < (M - 1) * p)
    (hcapP : ∀ y, y ≤ w → (y ∈ startsColor eF 1 ↔ (y ≠ 0 ∧ 1 * p + y ∈ startsColor eF 1)))
    (hcapT : ∀ y, y ≤ w → (y ∈ startsColor (turnPair eF) 1 ↔
      (y ≠ 0 ∧ 1 * p + y ∈ startsColor (turnPair eF) 1)))
    (hN : ∀ y, y ≤ w → ((M - 1) * p + y ∈ startsColor eF 1 ↔ 1 * p + y ∈ startsColor eF 1))
    {x : ℕ} (hx0 : 0 < x) (hxw : x < w) :
    x ∈ startsColor eF 1 ↔ w - x ∈ startsColor (turnPair eF) 1 := by
  have hm : m = 1 * p + (M - 1) * p + w := by
    rw [hmM]
    have : M * p = 1 * p + (M - 1) * p := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  have hA : x ∈ startsColor eF 1 ↔ 1 * p + x ∈ startsColor eF 1 := by
    rw [hcapP x (by omega)]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  have hD := Ribbon.Homog.turn_indicator_unit heF hwF (i := 1) (j := M - 1) (p := p) (w := w) hm
    hcutM (l := w - x) (by omega)
  have hB : 1 * p + (w - x) ∈ startsColor (turnPair eF) 1 ↔ (M - 1) * p + x ∈ startsColor eF 1 := by
    rw [hD]
    have e1 : w - (w - x) = x := by omega
    rw [e1]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  have hE : w - x ∈ startsColor (turnPair eF) 1 ↔ 1 * p + (w - x) ∈ startsColor (turnPair eF) 1 := by
    rw [hcapT (w - x) (by omega)]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  rw [hA, ← hN x (by omega), ← hB, ← hE]

/-- **The first head and the initial head of the plus reading start a unit at each local position `≥ 1`
together.** -/
theorem unitStartsOff_of_caps {m w p M : ℕ} {C I CF IF : Finset (Fin (m + 1))} {e : C ≃ I}
    {eF : CF ≃ IF}
    (heF : ∀ c d : CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ))
    (HP HT H0P H0M : HeadBoard w) (u v : LambdaField⟦X⟧)
    (hu : constantCoeff u = 1) (hv : constantCoeff v = 1) (hmM : m = M * p + w) (hM : 1 ≤ M)
    {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0) (col : Fin (w + 1) → LambdaField)
    (hBT : mulMat w u * HP.L * mulMat w v - mulMat w u * HT.L * mulMat w v =
      Matrix.vecMulVec col (rhoRow w W))
    (hlast : ∀ x : Fin (w + 1), (x : ℕ) < w →
      (mulMat w u * HP.L * mulMat w v - mulMat w u * HT.L * mulMat w v) x (Fin.last w) = 0)
    (hturn : ∀ x, x ≤ w → (x ∈ startsColor HT.e 1 ↔ w - x ∈ startsColor H0M.e 1))
    (hvanA : ∀ a b : Fin (w + 1), (a : ℕ) + 0 < (b : ℕ) →
      (mulMat w u * (HP.L - H0P.L) * mulMat w v) a b = 0)
    (hdiagA : (mulMat w u * (HP.L - H0P.L) * mulMat w v) (Fin.last w) (Fin.last w) = 0)
    (hH0P : ∀ x, x ∈ startsColor H0P.e 1 ↔ (x ∈ startsColor e 1 ∧ x < w + 1))
    (hH0M : ∀ x, x ∈ startsColor H0M.e 1 ↔ (x ∈ startsColor (turnPair e) 1 ∧ x < w + 1))
    (hiniP : ∀ y, y ≤ w → (y ∈ startsColor e 1 ↔ y ∈ startsColor eF 1))
    (hiniT : ∀ y, y ≤ w → (y ∈ startsColor (turnPair e) 1 ↔ y ∈ startsColor (turnPair eF) 1))
    (hcutM : ∀ c' : CF, ((c' : Fin (m + 1)) : ℕ) < (M - 1) * p →
      ((eF c' : Fin (m + 1)) : ℕ) < (M - 1) * p)
    (hcapP : ∀ y, y ≤ w → (y ∈ startsColor eF 1 ↔ (y ≠ 0 ∧ 1 * p + y ∈ startsColor eF 1)))
    (hcapT : ∀ y, y ≤ w → (y ∈ startsColor (turnPair eF) 1 ↔
      (y ≠ 0 ∧ 1 * p + y ∈ startsColor (turnPair eF) 1)))
    (hN : ∀ y, y ≤ w → ((M - 1) * p + y ∈ startsColor eF 1 ↔ 1 * p + y ∈ startsColor eF 1)) :
    ∀ l, 1 ≤ l → l ≤ w → (l ∈ startsColor HP.e 1 ↔ l ∈ startsColor H0P.e 1) := by
  intro l hl1 hlw
  rcases Nat.lt_or_ge l w with hl | hl
  · -- before `w`: through the terminal head
    have hcol : ∀ a : Fin (w + 1), (a : ℕ) < w → col a = 0 := fun a ha =>
      col_order_of_upper hW _ 0 col (by simpa using hBT) (d := 0)
        (fun x hx => by simpa using hlast x (by simpa using hx)) (fun _ _ => rfl) a (by simpa using ha)
    have e : mulMat w u * (HP.L - HT.L) * mulMat w v =
        mulMat w u * HP.L * mulMat w v - mulMat w u * HT.L * mulMat w v := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    have hvan : ∀ a b : Fin (w + 1), (a : ℕ) + 0 < (b : ℕ) →
        (mulMat w u * (HP.L - HT.L) * mulMat w v) a b = 0 := by
      intro a b hab
      rw [e, hBT, Matrix.vecMulVec_apply, hcol a (by have := b.2; omega), zero_mul]
    have h1 := unit_iff_of_gauged HP HT u v hu hv hvan ⟨l, by omega⟩
      (by rw [e, hBT, Matrix.vecMulVec_apply, hcol ⟨l, by omega⟩ hl, zero_mul])
    simp only at h1
    have h2 := hturn l hlw
    have h3 : l ∈ startsColor H0P.e 1 ↔ w - l ∈ startsColor H0M.e 1 := by
      rw [hH0P, hH0M]
      constructor
      · rintro ⟨h, -⟩
        exact ⟨(hiniT _ (by omega)).mpr ((initial_shape_unit heF hwF hmM hM hcutM hcapP hcapT hN
          (x := l) (by omega) hl).mp ((hiniP l hlw).mp h)), by omega⟩
      · rintro ⟨h, -⟩
        exact ⟨(hiniP l hlw).mpr ((initial_shape_unit heF hwF hmM hM hcutM hcapP hcapT hN
          (x := l) (by omega) hl).mpr ((hiniT _ (by omega)).mp h)), by omega⟩
    rw [h1, h2, h3]
  · -- at `w`
    have hlw' : l = w := le_antisymm hlw hl
    subst hlw'
    exact unit_iff_of_gauged HP H0P u v hu hv hvanA (Fin.last l) hdiagA

end SkewRestorationClock.Cell
