/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/UniqUnitStartsTotals.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.UniqUnitStarts
import SkewRestorationClock.Cell.UniqUnitCell
import SkewRestorationClock.Cell.UniqStartsTotals

/-!
# The unit starts of the first head and the initial head, from totals

Formalizes `shields-2026-skew-restoration-clock.tex`, «Heads» (`lem:unique-end`, `d = 0`): "For `d = 0`,
identical strict upper triangles already identify all positive components by their extreme intervals and
rows, so the diagonal changes count isolated units directly", with «Admitting a mark on a single copy»
(`prop:admission`): "Only the total `m + 1` need agree with the owning initial cap at this point. Neither list
contains zero, so the changes off the first row sum to zero. [...] At `d = 0` use the isolated indicators
directly in the same square."

* `unitStartsOff_sum_of_totals`: the first head and the initial head of the plus reading start a unit the same
  number of times at the local positions `1, …, w`, once the plain and the turned initial heads of the mate
  start a unit equally often strictly between `0` and `w`.
* `unit_diag_zero_of_sum`: if the totals agree, every diagonal entry of the deviation `X` of `lem:enter` is
  zero.  The entries off the first row are the changes of the unit indicators, integers; their sum is zero by
  the totals and the sum of their squares is the sum times a constant (`top_square_zero`), so each is zero.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Operators PowerSeries Matrix
  Finset

open Classical in
/-- The indicator that a unit opens at the local position `x` of a head. -/
noncomputable def unitStart {w : ℕ} (H : HeadBoard w) (x : ℕ) : ℤ :=
  if x ∈ startsColor H.e 1 then 1 else 0

/-- **The unit starts off the first row, from the totals on `(0, w)`.** -/
theorem unitStartsOff_sum_of_totals {w : ℕ} (HP HT H0P H0M : HeadBoard w) (u v : LambdaField⟦X⟧)
    (hu : constantCoeff u = 1) (hv : constantCoeff v = 1)
    {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0) (col : Fin (w + 1) → LambdaField)
    (hBT : mulMat w u * HP.L * mulMat w v - mulMat w u * HT.L * mulMat w v =
      Matrix.vecMulVec col (rhoRow w W))
    (hlast : ∀ x : Fin (w + 1), (x : ℕ) < w →
      (mulMat w u * HP.L * mulMat w v - mulMat w u * HT.L * mulMat w v) x (Fin.last w) = 0)
    (hturn : ∀ x, x ≤ w → (x ∈ startsColor HT.e 1 ↔ w - x ∈ startsColor H0M.e 1))
    (hvanA : ∀ a b : Fin (w + 1), (a : ℕ) + 0 < (b : ℕ) →
      (mulMat w u * (HP.L - H0P.L) * mulMat w v) a b = 0)
    (hdiagA : (mulMat w u * (HP.L - H0P.L) * mulMat w v) (Fin.last w) (Fin.last w) = 0)
    (hTot : ∑ x ∈ Ioo 0 w, unitStart H0P x = ∑ x ∈ Ioo 0 w, unitStart H0M x) :
    ∑ k ∈ range w, unitStart HP (k + 1) = ∑ k ∈ range w, unitStart H0P (k + 1) := by
  classical
  have hcong : ∀ (H H' : HeadBoard w) (x y : ℕ), (x ∈ startsColor H.e 1 ↔ y ∈ startsColor H'.e 1) →
      unitStart H x = unitStart H' y := fun H H' x y h => by
    unfold unitStart
    exact if_congr h rfl rfl
  refine sum_off_of_pointwise le_rfl _ _ _ (fun l hl1 hlw => ?_) hTot
  by_cases hlt : l < w
  · rw [if_pos hlt]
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
      (by rw [e, hBT, Matrix.vecMulVec_apply, hcol ⟨l, by omega⟩ hlt, zero_mul])
    simp only at h1
    exact hcong _ _ _ _ (h1.trans (hturn l hlw))
  · rw [if_neg hlt]
    have hlw' : l = w := le_antisymm hlw (not_lt.mp hlt)
    subst hlw'
    exact hcong _ _ _ _ (unit_iff_of_gauged HP H0P u v hu hv hvanA (Fin.last l) hdiagA)

/-- **Every diagonal entry of the deviation is zero when the unit totals agree.** -/
theorem unit_diag_zero_of_sum {w : ℕ} (HP H0P : HeadBoard w) (u v : LambdaField⟦X⟧)
    (hu : constantCoeff u = 1) (hv : constantCoeff v = 1)
    (D Y : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hrz : ∀ k : Fin (w + 1), 0 < (k : ℕ) → D 0 k = 0) (hY0 : ∀ j, Y 0 j = 0)
    (hpolar : ∀ u x : LambdaField⟦X⟧,
      2 * Matrix.trace (mulMat w u * Y * mulMat w x * Y) =
        Matrix.trace ((mulMat w x * mulMat w (act D u) + mulMat w u * mulMat w (act D x)) * Y) -
          fapp (D 0) (x * act Y u))
    (hvanA : ∀ a b : Fin (w + 1), (a : ℕ) + 0 < (b : ℕ) →
      (mulMat w u * (HP.L - H0P.L) * mulMat w v) a b = 0)
    (hXa : ∀ a c : Fin (w + 1), a ≠ 0 →
      Y a c = (mulMat w u * (HP.L - H0P.L) * mulMat w v) a c)
    (hsum : ∑ k ∈ range w, unitStart HP (k + 1) = ∑ k ∈ range w, unitStart H0P (k + 1)) :
    ∀ i : Fin (w + 1), Y i i = 0 := by
  classical
  obtain ⟨p1, p2⟩ := gauge_peel u v hu hv 0 (HP.L - H0P.L) _ rfl hvanA
  have hup : ∀ a b : Fin (w + 1), a < b → HP.L a b = H0P.L a b := fun a b h => by
    have := p1 a b (by simpa using h)
    exact sub_eq_zero.mp (by simpa using this)
  -- the diagonal entries are integers
  set z : ℕ → ℤ := fun x => if x = 0 then 0 else unitStart HP x - unitStart H0P x with hz
  have hdiag : ∀ i : Fin (w + 1), Y i i = ((z i : ℤ) : LambdaField) := by
    intro i
    by_cases hi : i = 0
    · subst hi; simp [hz, hY0]
    · have hi' : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext (by simpa using h))
      rw [hXa i i hi]
      have h1 := unit_diff_eq_diag HP H0P hup i
      have h2 := p2 i
      unfold dDiag at h2
      rw [dif_pos (by omega), dif_pos (by omega)] at h2
      have e1 : (⟨(i : ℕ), by omega⟩ : Fin (w + 1)) = i := Fin.ext rfl
      have e2 : (⟨(i : ℕ) + 0, by omega⟩ : Fin (w + 1)) = i := Fin.ext (by simp)
      rw [e1, e2] at h2
      rw [← h2, Matrix.sub_apply, ← h1]
      simp only [hz, if_neg hi', unitStart, Int.cast_sub]
      split_ifs <;> simp
  have hlow : ∀ a b : Fin (w + 1), a < b → Y a b = 0 := by
    intro a b hab
    by_cases ha : a = 0
    · subst ha; exact hY0 b
    · rw [hXa a b ha]; exact hvanA a b (by simpa using hab)
  have hsq := top_square_zero D Y hrz hY0 hlow hpolar
  have hsumd : ∑ x ∈ range (w + 1), dDiag Y 0 x = ∑ i : Fin (w + 1), Y i i := by
    rw [← Fin.sum_univ_eq_sum_range (fun x => dDiag Y 0 x) (w + 1)]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold dDiag
    rw [dif_pos (by have := i.2; omega)]
    simp [Fin.ext_iff]
  have hsqd : ∑ x ∈ range (w + 1), dDiag Y 0 x ^ 2 = ∑ i : Fin (w + 1), Y i i ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun x => dDiag Y 0 x ^ 2) (w + 1)]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold dDiag
    rw [dif_pos (by have := i.2; omega)]
    simp [Fin.ext_iff]
  have hzsum : ∑ x ∈ range (w + 1), z x = 0 := by
    rw [Finset.sum_range_succ']
    have : ∀ k ∈ range w, z (k + 1) = unitStart HP (k + 1) - unitStart H0P (k + 1) := by
      intro k _
      simp [hz]
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, hsum]
    simp [hz]
  have hY1 : ∑ i : Fin (w + 1), Y i i = 0 := by
    have : ∑ i : Fin (w + 1), Y i i = ((∑ x ∈ range (w + 1), z x : ℤ) : LambdaField) := by
      rw [Int.cast_sum, ← Fin.sum_univ_eq_sum_range (fun x => ((z x : ℤ) : LambdaField)) (w + 1)]
      exact Finset.sum_congr rfl fun i _ => hdiag i
    rw [this, hzsum]; simp
  have hY2 : ∑ i : Fin (w + 1), Y i i ^ 2 = 0 := by
    rw [← hsqd, hsq, hsumd, hY1, mul_zero]
  have hz2 : ∑ x ∈ range (w + 1), z x ^ 2 = 0 := by
    have : ((∑ x ∈ range (w + 1), z x ^ 2 : ℤ) : LambdaField) = 0 := by
      rw [Int.cast_sum, ← Fin.sum_univ_eq_sum_range (fun x => (((z x ^ 2 : ℤ)) : LambdaField)) (w + 1)]
      rw [← hY2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hdiag i]; push_cast; ring
    exact_mod_cast this
  intro i
  have hzi : z i = 0 := by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg (z x))).mp hz2 i
      (Finset.mem_range.mpr (by have := i.2; omega))
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  rw [hdiag i, hzi]; simp

/-- **The total of the unit indicators of a head on `(0, c)` is a count of starts.** -/
theorem sum_unitStart_Ioo {w c : ℕ} (H : HeadBoard w) {S : Finset ℕ}
    (hH : ∀ x, x ∈ startsColor H.e 1 ↔ (x ∈ S ∧ x < w + 1)) (hc : c ≤ w + 1) :
    ∑ x ∈ Ioo 0 c, unitStart H x = (((Ioo 0 c).filter (· ∈ S)).card : ℤ) := by
  classical
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.mem_Ioo.mp hx
  unfold unitStart
  by_cases hS : x ∈ S
  · have := (hH x).mpr ⟨hS, by omega⟩
    simp [hS, this]
  · have : x ∉ startsColor H.e 1 := fun h => hS ((hH x).mp h).1
    simp [hS, this]

/-- **The plain and the turned initial heads of the mate start a unit equally often on `(0, w)`**, from
the unit caps of the source and the initial heads of the mate against those of the source. -/
theorem totals_unit_of_caps {m w p M : ℕ} {C I CF IF : Finset (Fin (m + 1))} {e : C ≃ I}
    {eF : CF ≃ IF}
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
    (hiniP : ∀ y, y ≤ w → (y ∈ startsColor e 1 ↔ y ∈ startsColor eF 1))
    (hiniT : ∀ y, y ≤ w → (y ∈ startsColor (turnPair e) 1 ↔ y ∈ startsColor (turnPair eF) 1)) :
    ((Finset.Ioo 0 w).filter (· ∈ startsColor e 1)).card =
      ((Finset.Ioo 0 w).filter (· ∈ startsColor (turnPair e) 1)).card := by
  have hsh := fun x (h0 : 0 < x) (h1 : x < w) =>
    initial_shape_unit heF hwF hmM hM hcutM hcapP hcapT hN h0 h1
  refine Finset.card_bij' (fun x _ => w - x) (fun x _ => w - x) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hx ⊢
    obtain ⟨⟨h0, h1⟩, h2⟩ := hx
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    exact (hiniT _ (by omega)).mpr ((hsh x h0 h1).mp ((hiniP x (by omega)).mp h2))
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hy ⊢
    obtain ⟨⟨h0, h1⟩, h2⟩ := hy
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have := hsh (w - y) (by omega) (by omega)
    rw [show w - (w - y) = y by omega] at this
    exact (hiniP _ (by omega)).mpr (this.mpr ((hiniT y (by omega)).mp h2))
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hx
    omega
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hy
    omega

end SkewRestorationClock.Cell
