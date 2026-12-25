/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CoreA.Motion
import SkewExistenceAyb.CoreA.RationalSignedBasis

/-!
# `eq:motion` on the rational space of `eq:first-insertion`

`exists_motion` solves `eq:motion` for an integer list.  Both sides of the two equations are linear
in the list and there is no constant term, so a rational list is solved by multiplying it by the
product of its denominators and dividing the solution by the same number.  The equations determine
the input up to the last age, so the solution is linear in the list.

* `IsRationalMotion`: `eq:motion` for a rational list, the last fall included.
* `exists_rationalMotion`: a solution exists on `firstInsertionSpace`.
* `IsRationalMotion.unique`: two solutions agree up to the last age.
* `exists_rationalMotion_linear`: the solutions form an injective rational linear map.
-/

namespace SkewExistenceAyb

open Finset SkewGluing
open PowerSeries (coeff)

variable {E : Diagram} {hE : IsConnectedSkew E} {N : ℕ} {S : Finset (Fin (N + 1))}

/-- The list on the neutral positions, extended by zero to all ages. -/
def extendList (Z : S → ℚ) (k : ℕ) : ℚ := ∑ s : S, if s.1.val = k then Z s else 0

theorem extendList_apply (Z : S → ℚ) (s : S) : extendList Z s.1.val = Z s := by
  rw [extendList, sum_eq_single s, ite_eq_left rfl]
  · exact fun t _ h => ite_eq_right fun e => h (Subtype.ext (Fin.ext e))
  · exact fun h => absurd (mem_univ _) h

theorem extendList_add (Z W : S → ℚ) (k : ℕ) :
    extendList (Z + W) k = extendList Z k + extendList W k := by
  simp only [extendList, ← sum_add_distrib, Pi.add_apply, ite_add_ite, add_zero]

theorem extendList_smul (a : ℚ) (Z : S → ℚ) (k : ℕ) :
    extendList (a • Z) k = a * extendList Z k := by
  simp only [extendList, mul_sum, Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero]

/-- **`eq:motion`** for a rational list: zero head, `(x P)_{A^c} = diag(Z) Q` and `(Q x)_B = 0`,
the last fall included. -/
structure IsRationalMotion (hE : IsConnectedSkew E) (N : ℕ) (Z : S → ℚ)
    (x : PowerSeries HField) : Prop where
  /-- Zero head. -/
  head : coeff 0 x = 0
  /-- `(P x)_{A^c} = diag(Z) Q`. -/
  first : ∀ k ≤ N, k ∉ boundaryY E → coeff k (x * uS hE)
    = algebraMap ℚ HField (extendList Z k) * coeff k (strictHead hE N)
  /-- `(Q x)_B = 0`. -/
  second : ∀ b ∈ boundaryX E, coeff b (strictHead hE N * x) = 0

theorem IsRationalMotion.add {Z W : S → ℚ} {x y : PowerSeries HField}
    (hx : IsRationalMotion hE N Z x) (hy : IsRationalMotion hE N W y) :
    IsRationalMotion hE N (Z + W) (x + y) where
  head := by rw [map_add, hx.head, hy.head, add_zero]
  first k hk hkY := by
    rw [add_mul, map_add, hx.first k hk hkY, hy.first k hk hkY, extendList_add, map_add, add_mul]
  second b hb := by rw [mul_add, map_add, hx.second b hb, hy.second b hb, add_zero]

/-- Scaling the list by `a` scales the motion by the constant series `a`. -/
theorem IsRationalMotion.smul {Z : S → ℚ} {x : PowerSeries HField} (a : ℚ)
    (hx : IsRationalMotion hE N Z x) :
    IsRationalMotion hE N (a • Z) (PowerSeries.C (algebraMap ℚ HField a) * x) where
  head := by
    rw [PowerSeries.coeff_C_mul, hx.head, mul_zero]
  first k hk hkY := by
    rw [mul_assoc, PowerSeries.coeff_C_mul, hx.first k hk hkY, extendList_smul, map_mul,
      mul_assoc]
  second b hb := by
    rw [mul_left_comm, PowerSeries.coeff_C_mul, hx.second b hb, mul_zero]

/-- The equations of `eq:motion` only see the coefficients up to the last age. -/
theorem IsRationalMotion.congr {Z : S → ℚ} {x y : PowerSeries HField} (hN : span E = N)
    (hx : IsRationalMotion hE N Z x) (h : ∀ k ≤ N, coeff k y = coeff k x) :
    IsRationalMotion hE N Z y where
  head := by rw [h 0 (Nat.zero_le _), hx.head]
  first k hk hkY := by
    rw [← hx.first k hk hkY]
    exact coeff_mul_congr (fun m hm => h m (hm.trans hk)) fun _ _ => rfl
  second b hb := by
    have hbN : b ≤ N := by
      obtain ⟨T⟩ := nonempty_seats hE
      obtain ⟨i, rfl⟩ := T.mem_boundaryX.1 hb
      exact hN ▸ T.x_le i
    rw [← hx.second b hb]
    exact coeff_mul_congr (fun _ _ => rfl) fun m hm => h m (hm.trans hbN)

/-- The equations of `eq:motion` determine the input up to the last age. -/
theorem IsRationalMotion.unique {Z : S → ℚ} {x y : PowerSeries HField} (hN : span E = N)
    (hN0 : 0 < N) (hAB : Disjoint (boundaryY E) (boundaryX E))
    (hx : IsRationalMotion hE N Z x) (hy : IsRationalMotion hE N Z y) :
    ∀ k ≤ N, coeff k x = coeff k y := by
  intro k hk
  have := eq_zero_of_two_products hE hN hN0 hAB (x - y) (by rw [map_sub, hx.head, hy.head, sub_self])
    (fun k hk hkY => by
      rw [sub_mul, map_sub, hx.first k hk.le hkY, hy.first k hk.le hkY, sub_self])
    (fun b hb => by rw [mul_sub, map_sub, hx.second b hb, hy.second b hb, sub_self]) k hk
  rwa [map_sub, sub_eq_zero] at this

variable (hN : span E = N) (hN0 : 0 < N) (hAB : Disjoint (boundaryY E) (boundaryX E))
  {A : Finset (Fin (N + 1))} (hA : ∀ j, j ∈ A ↔ j.val ∈ boundaryY E)
  (hSm : ∀ j, j ∈ S ↔ j.val ∉ boundaryY E ∧ j.val ∉ boundaryX E)

include hN hN0 hAB hA hSm

/-- **`eq:motion` on the rational space of `eq:first-insertion`.** -/
theorem exists_rationalMotion {Z : S → ℚ} (hZ : Z ∈ firstInsertionSpace hE N S) :
    ∃ x : PowerSeries HField, IsRationalMotion hE N Z x := by
  set d : ℕ := ∏ s : S, (Z s).den with hd
  have d0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (prod_ne_zero_iff.2 fun s _ => (Z s).den_nz)
  have clear : ∀ s : S, ∃ m : ℤ, (m : ℚ) = d * Z s := by
    intro s
    obtain ⟨c, hc⟩ : (Z s).den ∣ d := dvd_prod_of_mem _ (mem_univ s)
    refine ⟨c * (Z s).num, ?_⟩
    rw [hc]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  choose m hm using clear
  set zn : ℕ → ℤ := fun k => ∑ s : S, if s.1.val = k then m s else 0 with hzn
  have znq : ∀ k, (zn k : ℚ) = d * extendList Z k := by
    intro k
    simp only [hzn, extendList, Int.cast_sum, Int.cast_ite, Int.cast_zero, hm, mul_sum, mul_ite,
      mul_zero]
  have hz : ∀ k, (k ∈ boundaryY E ∨ k ∈ boundaryX E) → zn k = 0 := by
    intro k hk
    refine sum_eq_zero fun s _ => ite_eq_right fun e => ?_
    have h := (hSm s.1).1 s.2
    rw [e] at h
    exact hk.elim h.1 h.2
  have znS : (fun s : S => (zn s.1.val : ℚ)) = (d : ℚ) • Z := by
    funext s
    rw [znq, extendList_apply, Pi.smul_apply, smul_eq_mul]
  obtain ⟨x, x0, first, second⟩ := exists_motion hE hN hN0 hAB hA hSm zn hz
    (znS ▸ mem_firstInsertionSpace.1 ((firstInsertionSpace hE N S).smul_mem (d : ℚ) hZ))
  have hx : IsRationalMotion hE N ((d : ℚ) • Z) x := by
    refine ⟨x0, fun k hk hkY => ?_, second⟩
    rw [first k hk hkY, coeff_signDiag, extendList_smul, ← znq, map_intCast]
  exact ⟨_, by simpa only [inv_smul_smul₀ d0] using hx.smul (d : ℚ)⁻¹⟩

omit hA hAB in
/-- A nonzero list has a nonzero motion, below the last age. -/
theorem IsRationalMotion.list_eq_zero {Z : S → ℚ} {x : PowerSeries HField}
    (hx : IsRationalMotion hE N Z x) (h0 : ∀ k ≤ N, coeff k x = 0) : Z = 0 := by
  funext s
  obtain ⟨hsY, hsX⟩ := (hSm s.1).1 s.2
  have hsle := Nat.lt_succ_iff.1 s.1.isLt
  have hsN : s.1.val < N := by
    refine lt_of_le_of_ne hsle fun h => hsX ?_
    obtain ⟨T⟩ := nonempty_seats hE
    exact T.mem_boundaryX.2 ⟨Fin.last _, (T.x_last.trans hN).trans h.symm⟩
  have h := hx.first _ hsle hsY
  rw [coeff_mul_congr (f' := 0) (g' := uS hE) (fun m hm => by rw [h0 m (hm.trans hsle), map_zero])
    fun _ _ => rfl, zero_mul, map_zero, extendList_apply, coeff_strictHead, ite_eq_left hsN] at h
  have hv : vA hE s.1.val ≠ 0 := fun c => hsX ((vA_eq_zero_iff hE (hN ▸ hsN)).1 c)
  exact (map_eq_zero _).1 ((mul_eq_zero.1 h.symm).resolve_right hv)

/-- **The motion is an injective rational linear map** on the space of `eq:first-insertion`,
normalized to vanish after the last age. -/
theorem exists_rationalMotion_linear :
    ∃ v : firstInsertionSpace hE N S →ₗ[ℚ] PowerSeries HField,
      (∀ Z : firstInsertionSpace hE N S, IsRationalMotion hE N (Z : S → ℚ) (v Z)) ∧
        (∀ (Z : firstInsertionSpace hE N S) (k : ℕ), N < k → coeff k (v Z) = 0)
        ∧ Function.Injective v := by
  have ex : ∀ Z : firstInsertionSpace hE N S, ∃ x : PowerSeries HField,
      IsRationalMotion hE N (Z : S → ℚ) x ∧ ∀ k, N < k → coeff k x = 0 := by
    intro Z
    obtain ⟨x, hx⟩ := exists_rationalMotion hN hN0 hAB hA hSm Z.2
    refine ⟨PowerSeries.mk fun k => if k ≤ N then coeff k x else 0,
      hx.congr hN fun k hk => by rw [PowerSeries.coeff_mk, ite_eq_left hk], fun k hk => ?_⟩
    rw [PowerSeries.coeff_mk, ite_eq_right (not_le.2 hk)]
  choose v hv hv0 using ex
  have uniq : ∀ (Z : firstInsertionSpace hE N S) (y : PowerSeries HField),
      IsRationalMotion hE N (Z : S → ℚ) y → (∀ k, N < k → coeff k y = 0) → v Z = y := by
    intro Z y hy y0
    ext k
    rcases le_or_gt k N with hk | hk
    · exact (hv Z).unique hN hN0 hAB hy k hk
    · rw [hv0 Z k hk, y0 k hk]
  -- an additive map of rational vector spaces is linear
  let L : firstInsertionSpace hE N S →ₗ[ℚ] PowerSeries HField :=
    (AddMonoidHom.mk' v fun Z W => uniq _ _ ((hv Z).add (hv W)) fun k hk => by
      rw [map_add, hv0 Z k hk, hv0 W k hk, add_zero]).toRatLinearMap
  refine ⟨L, hv, hv0, (injective_iff_map_eq_zero L).2 fun Z h => Subtype.ext ?_⟩
  refine (hv Z).list_eq_zero hN hN0 hSm fun k _ => ?_
  change coeff k (L Z) = 0
  rw [h, map_zero]

end SkewExistenceAyb
