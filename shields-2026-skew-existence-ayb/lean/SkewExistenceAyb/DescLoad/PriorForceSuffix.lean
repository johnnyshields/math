/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.PriorForceOverlap

/-! # The actual shifted suffix

The suffix begins `R` positions into each actual gap and ends at that gap's
existing cut. Its row and column indices are the original ones minus `R`.
-/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.ForceInputs SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Forces
open PowerSeries (coeff)

variable {A : Diagram} {N s m M : ℕ}

/-- A genuine short cut and a genuine longer cut at the same origin read the same
physical normalized row in every shared column. -/
theorem physical_postRow_prefix (hA : IsConnectedSkew A) (hN : span A = N)
    (short : CutGap A s m) (long : CutGap A s M) (fit : m ≤ M)
    (w y : Fin (m + 1)) :
    postRow (uS hA) (long.mask hA).inverse (Fin.castLE (by omega) w) 0
        (Fin.castLE (by omega) y) =
      postRow (uS hA) (short.mask hA).inverse w 0 y := by
  let e : Fin (m + 1) → Fin (M + 1) := Fin.castLE (by omega)
  have shortN : s + m < N := hN ▸ short.after.1
  have longN : s + M < N := hN ▸ long.after.1
  have same (x : Fin (m + 1)) :
      (long.mask hA).inverse (e x) (e y) = (short.mask hA).inverse x y := by
    rw [CutGap.mask, gapMask_inverse hA hN long.pos long.before long.after longN,
      CutGap.mask, gapMask_inverse hA hN short.pos short.before short.after shortN]
    rfl
  have toe (x : Fin (m + 1)) :
      toep M (uS hA)⁻¹ (e w) (e x) = toep m (uS hA)⁻¹ w x := by
    simp only [toep, of_apply, Fin.le_def, e, Fin.val_castLE]
  have restrict : ∑ x : Fin (M + 1),
      toep M (uS hA)⁻¹ (e w) x * (long.mask hA).inverse x (e y) =
      ∑ x : Fin (m + 1), toep M (uS hA)⁻¹ (e w) (e x) * (long.mask hA).inverse (e x) (e y) := by
    refine (sum_of_injOn e (Fin.castLE_injective (by omega)).injOn
      (fun _ _ => mem_coe.2 (mem_univ _)) (fun x _ hx => ?_) (fun _ _ => rfl)).symm
    have xm : m < x.val := by
      by_contra nx
      exact hx ⟨⟨x.val, by omega⟩, mem_coe.2 (mem_univ _), Fin.ext rfl⟩
    rw [toep, of_apply, ite_eq_right (show ¬x ≤ e w by
      intro h
      have he : x.val ≤ w.val := by simpa only [e, Fin.val_castLE] using Fin.le_def.1 h
      have hw := w.isLt
      omega), zero_mul]
  simp only [postRow, zero_mul, sub_zero, mul_apply]
  change (∑ x : Fin (M + 1), toep M (uS hA)⁻¹ (e w) x * (long.mask hA).inverse x (e y)) = _
  rw [restrict]
  exact sum_congr rfl fun x _ => by rw [toe x, same x]

/-- The suffix uses the original endpoint and actual unit, and its shifted row
has exactly the same absolute date as the original row. -/
theorem actual_suffix_date_and_unit (hA : IsConnectedSkew A) {n R M : ℕ}
    (W : CutGap A n M) (cut : IsCut A (n + R - 1)) (fit : R ≤ M)
    (w : Fin (M + 1)) (overlap : R ≤ w.val) :
    n + R + (w.val - R) = n + w.val ∧
    n + R + (M - R) = n + M ∧
    (∀ x : Fin (M - R + 1), x ∉ ((stripSuffix W cut fit).mask hA).S →
      coeff (n + R + x.val) (uS hA) = 0) ∧
    (∀ p ∈ ((stripSuffix W cut fit).mask hA).P,
      coeff (n + R + p.val) (hS * uS hA) = 0) := by
  exact ⟨by omega, by omega, ((stripSuffix W cut fit).unit_continues hA).1,
    ((stripSuffix W cut fit).unit_continues hA).2⟩

/-- Extending a suffix to the original width inherits its left cut; its right
endpoint requires the additional physical cut at `s + R + M`. -/
theorem extended_suffix_of_extra_cut {s R M : ℕ} (W : CutGap A s M)
    (cut : IsCut A (s + R - 1)) (after : IsCut A (s + R + M)) :
    CutGap A (s + R) M :=
  ⟨by have := W.pos; omega, cut, after⟩

/-- A separately produced whole row on longer physical gaps at the two suffix
origins restricts to exactly the suffix row needed by the overlap calculation.
All shorter and longer endpoints are genuine cuts. -/
theorem suffix_row_of_extended_zeroRows (hA : IsConnectedSkew A) (hN : span A = N)
    {n R M p q d : ℕ} (R0 : 0 < R) (fit : R ≤ M)
    (gap : CutGap A n M) (slab : CutGap A s M)
    (cut₀ : IsCut A (n + R - 1)) (cutS : IsCut A (s + R - 1))
    (long₀ : CutGap A (n + R) M) (longS : CutGap A (s + R) M)
    (w : Fin (M + 1)) (overlap : R ≤ w.val)
    {V₀ V₁ : WeakMask M}
    (Z : ZeroRows hA N p q d V₀ V₁ ⟨w.val - R, by have := w.isLt; omega⟩)
    (origin₀ : n + R = p + d) (originS : s + R = q + d) :
    postRow (uS hA) ((stripSuffix gap cut₀ fit).mask hA).inverse
        ⟨w.val - R, by have := w.isLt; omega⟩ 0 =
      postRow (uS hA) ((stripSuffix slab cutS fit).mask hA).inverse
        ⟨w.val - R, by have := w.isLt; omega⟩ 0 := by
  let u : Fin (M - R + 1) := ⟨w.val - R, by have := w.isLt; omega⟩
  have inv₀ : (long₀.mask hA).inverse = V₀.inverse := by
    apply inverse_congr
    · simpa only [CutGap.mask, gapMask, origin₀] using Z.S₁.symm
    · simpa only [CutGap.mask, gapMask, origin₀] using Z.P₁.symm
  have invS : (longS.mask hA).inverse = V₁.inverse := by
    apply inverse_congr
    · simpa only [CutGap.mask, gapMask, originS] using Z.S₂.symm
    · simpa only [CutGap.mask, gapMask, originS] using Z.P₂.symm
  have row : postRow (uS hA) (long₀.mask hA).inverse (Fin.castLE (by omega) u) 0 =
      postRow (uS hA) (longS.mask hA).inverse (Fin.castLE (by omega) u) 0 := by
    rw [inv₀, invS]
    exact Z.rows
  funext y
  have a := physical_postRow_prefix hA hN (stripSuffix gap cut₀ fit) long₀ (by omega) u y
  have b := physical_postRow_prefix hA hN (stripSuffix slab cutS fit) longS (by omega) u y
  exact a.symm.trans ((congrFun row (Fin.castLE (by omega) y)).trans b)

/-- For `v>R`, a separately established true-date row at `n+R` and offset
`v-R` restricts to the physical suffix. The new offset is positive and strictly
smaller; both original and extended endpoint cuts are explicit. -/
theorem positive_suffix_of_extended_zeroRows (hA : IsConnectedSkew A) (hN : span A = N)
    {n R M : ℕ} (R0 : 0 < R) (fit : R ≤ M) (ns : n ≤ s)
    (gap : CutGap A n M) (slab : CutGap A s M)
    (cut₀ : IsCut A (n + R - 1)) (cutS : IsCut A (s + R - 1))
    (long₀ : CutGap A (n + R) M) (longS : CutGap A (s + R) M)
    (w : Fin (M + 1)) (strict : R < w.val) {V₀ V₁ : WeakMask M}
    (Z : ZeroRows hA N 0 (s - n) (n + R) V₀ V₁
      ⟨w.val - R, by have := w.isLt; omega⟩) :
    0 < w.val - R ∧ w.val - R < w.val ∧
    postRow (uS hA) ((stripSuffix gap cut₀ fit).mask hA).inverse
        ⟨w.val - R, by have := w.isLt; omega⟩ 0 =
      postRow (uS hA) ((stripSuffix slab cutS fit).mask hA).inverse
        ⟨w.val - R, by have := w.isLt; omega⟩ 0 := by
  refine ⟨by omega, by omega, ?_⟩
  exact suffix_row_of_extended_zeroRows hA hN R0 fit gap slab cut₀ cutS long₀ longS w
    (by omega) Z (by omega) (by omega)

/-- Offset zero is the genuine first inverse row, not a positive-post assertion. -/
theorem actual_zero_postRow (hA : IsConnectedSkew A) (W : WeakMask M) :
    postRow (uS hA) W.inverse 0 0 = W.inverse 0 := by
  funext y
  have u0 : coeff 0 (uS hA) = 1 := by rw [uS, PowerSeries.coeff_mk, uA_zero]
  have inv0 : coeff 0 (uS hA)⁻¹ = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, u0, inv_one]
  simp only [postRow, zero_mul, sub_zero, mul_apply]
  rw [sum_eq_single 0]
  · rw [toep, of_apply, ite_eq_left le_rfl, Nat.sub_self, inv0, one_mul]
  · intro x _ hx
    rw [toep, of_apply, ite_eq_right (by simpa only [Fin.le_zero_iff] using hx), zero_mul]
  · exact fun c => absurd (mem_univ _) c

/-- The later zero measurement and the finite fit really do pass to the shorter
suffix on the *same* physical column. This does not assert a new leading post. -/
theorem shifted_measurement_and_fit (hA : IsConnectedSkew A) (hN : span A = N)
    {G C n R M : ℕ} (col : Fin (C + 1)) (fit : col.val + n + M ≤ C)
    (w : Fin (M + 1)) (overlap : R ≤ w.val)
    (measured : columnDifference hA hN G C col (col.val + n + w.val) = 0) :
    col.val + (n + R) + (M - R) ≤ C ∧
    columnDifference hA hN G C col (col.val + (n + R) + (w.val - R)) = 0 := by
  constructor
  · have := w.isLt; omega
  · rw [show col.val + (n + R) + (w.val - R) = col.val + n + w.val by omega]
    exact measured

/-- Reusing the original physical column as a two-row suffix head is impossible:
the original nonzero post lies strictly inside the longer pre-post interval. -/
theorem old_post_blocks_shifted_two_row_chain (hA : IsConnectedSkew A) (hN : span A = N)
    {G C n R : ℕ} (col : Fin (C + 1)) (n0 : 0 < n) (R0 : 0 < R)
    (post : columnDifference hA hN G C col (col.val + n) ≠ 0) :
    ¬ (∀ y < col.val + (n + R), y ≠ col.val → y ≠ col.val - R →
      columnDifference hA hN G C col y = 0) := by
  intro chain
  exact post (chain (col.val + n) (by omega) (by omega) (by omega))

/-- The genuine zero-offset `ψ₀` equation on the two physical suffix masks gives
the complete first inverse row when both first wholes close before the true date.
No positive-offset theorem or zero ratio is used. -/
theorem suffix_zero_of_physical_scalar (hA : IsConnectedSkew A)
    {n R M : ℕ} (fit : R ≤ M) (gap : CutGap A n M) (slab : CutGap A s M)
    (cut₀ : IsCut A (n + R - 1)) (cutS : IsCut A (s + R - 1))
    (short₀ : ((((stripSuffix gap cut₀ fit).mask hA).stopFrom 0).val) < n + R)
    (shortS : ((((stripSuffix slab cutS fit).mask hA).stopFrom 0).val) < n + R)
    (ψ : ∑ l, (((stripSuffix gap cut₀ fit).mask hA).inverse 0 l -
      ((stripSuffix slab cutS fit).mask hA).inverse 0 l) * postForce (uS hA) (n + R) l.val = 0) :
    postRow (uS hA) ((stripSuffix gap cut₀ fit).mask hA).inverse 0 0 =
      postRow (uS hA) ((stripSuffix slab cutS fit).mask hA).inverse 0 0 := by
  let W₀ := (stripSuffix gap cut₀ fit).mask hA
  let WS := (stripSuffix slab cutS fit).mask hA
  have d0 : 0 < n + R := (stripSuffix gap cut₀ fit).pos
  have u0 : coeff 0 (uS hA) = 1 := by rw [uS, PowerSeries.coeff_mk, uA_zero]
  have scalar : ∑ l, (W₀.stopPostRow (uS hA) 0 0 l -
      WS.stopPostRow (uS hA) 0 0 l) * postForce (uS hA) (n + R) l.val = 0 := by
    simpa only [stopPostRow_eq, actual_zero_postRow] using ψ
  have eq := short_window_rows_eq_of_stops W₀ WS d0 (uS hA) u0
    (unit_low_before hA d0 (stripSuffix gap cut₀ fit).before) 0 (by simpa using d0)
    short₀ shortS scalar
  simpa only [stopPostRow_eq] using eq

end SkewExistenceAyb.DescLoad
