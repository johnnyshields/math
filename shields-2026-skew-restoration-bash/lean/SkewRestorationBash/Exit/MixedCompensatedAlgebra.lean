/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CompensatedTraceAlgebra

/-!
# The compensated entering trace with first-row source increments in both readings

`compensated_strict_lower` takes the forward source to have no change from its cap window to its
first band.  A mixed source has a first-row increment in both readings (a rank-one matrix `e_0 r`
with `r` supported through the terminal offset).  The compensated trace does not need the forward
source increment to vanish: it enters the paired trace and the paired entering entry through the
same first-row evaluation as the turned increment, so the conclusion is unchanged.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The change from the cap to the first band is strictly lower, with first-row source increments
in both readings.**  Matrix-level form of the
compensated entering trace: with the first rows supported through `d`, zero non-first rows through
`d`, the ceiling `d`, and the paired mixed traces and entering entries at `(v, d)` and `(v, v)`
for every `v < d`, the non-first rows of `Z_f - I_f` have no entry on or above the diagonal. -/
theorem compensated_strict_lower_fr {w d : ℕ} (hd : d ≤ w)
    (Zf If Zt It Zfs Ifs Zts Its : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hIf : ∀ j, If 0 j = 0) (hIt : ∀ j, It 0 j = 0) (hIfs : ∀ j, Ifs 0 j = 0)
    (hIts : ∀ j, Its 0 j = 0)
    (hsF : ∀ i j, i ≠ 0 → (Zfs - Ifs) i j = 0) (hsT : ∀ i j, i ≠ 0 → (Zts - Its) i j = 0)
    (hpair : (Zf - If) + (Zt - It) = (Zfs - Ifs) + (Zts - Its))
    (hceil : ∀ i j : Fin (w + 1), i.val + d ≤ j.val → dropFirstRow (Zf - If) i j = 0)
    (hrows : ∀ i j : Fin (w + 1), i.val ≤ d → dropFirstRow (Zf - If) i j = 0)
    (hsup : ∀ b : Fin (w + 1), d < b.val →
      Zf 0 b = 0 ∧ Zt 0 b = 0 ∧ Zts 0 b = 0 ∧ Zfs 0 b = 0)
    (hcd : Zf 0 ⟨d, by omega⟩ - Zt 0 ⟨d, by omega⟩ ≠ 0)
    (hM1 : ∀ v (hv : v < d), mixM Zf If ⟨v, by omega⟩ ⟨d, by omega⟩ +
        mixM Zt It ⟨v, by omega⟩ ⟨d, by omega⟩ =
      mixM Zfs Ifs ⟨v, by omega⟩ ⟨d, by omega⟩ + mixM Zts Its ⟨v, by omega⟩ ⟨d, by omega⟩)
    (hM2 : ∀ v (hv : v < d), mixM Zf If ⟨v, by omega⟩ ⟨v, by omega⟩ +
        mixM Zt It ⟨v, by omega⟩ ⟨v, by omega⟩ =
      mixM Zfs Ifs ⟨v, by omega⟩ ⟨v, by omega⟩ + mixM Zts Its ⟨v, by omega⟩ ⟨v, by omega⟩)
    (hE1 : ∀ v (hv : v < d), entE Zf If ⟨v, by omega⟩ ⟨d, by omega⟩ +
        entE Zt It ⟨v, by omega⟩ ⟨d, by omega⟩ =
      entE Zfs Ifs ⟨v, by omega⟩ ⟨d, by omega⟩ + entE Zts Its ⟨v, by omega⟩ ⟨d, by omega⟩)
    (hE2 : ∀ v (hv : v < d), entE Zf If ⟨v, by omega⟩ ⟨v, by omega⟩ +
        entE Zt It ⟨v, by omega⟩ ⟨v, by omega⟩ =
      entE Zfs Ifs ⟨v, by omega⟩ ⟨v, by omega⟩ + entE Zts Its ⟨v, by omega⟩ ⟨v, by omega⟩) :
    ∀ i j : Fin (w + 1), i.val ≤ j.val → dropFirstRow (Zf - If) i j = 0 := by
  classical
  haveI : IsFormallyReal CohField := coh_field_isFormallyReal
  set E := dropFirstRow (Zf - If) with hEdef
  have hE0 : ∀ j, E 0 j = 0 := fun j => by simp [hEdef, dropFirstRow]
  have hEr : ∀ i j, i ≠ 0 → E i j = (Zf - If) i j := fun i j hi => by
    simp [hEdef, dropFirstRow, hi]
  have hXt : ∀ i j, i ≠ 0 → (Zt - It) i j = - E i j := by
    intro i j hi
    have h := congrFun (congrFun hpair i) j
    simp only [Matrix.add_apply] at h
    rw [hsF i j hi, hsT i j hi, add_zero] at h
    rw [hEr i j hi]
    linear_combination h
  -- the step at one offset
  have step : ∀ v (hv : v < d), (∀ i j : Fin (w + 1), i.val + v < j.val → E i j = 0) →
      ∀ i j : Fin (w + 1), i.val + v = j.val → E i j = 0 := by
    intro v hv hup
    have hvw : v ≤ w := by omega
    have Rf : CompReading Zf If E 1 d v := by
      refine ⟨hIf, ?_, fun b hb => (hsup b hb).1, hrows, hup⟩
      ext i j
      by_cases hi : i = 0
      · subst hi
        simp [firstRowPart, hE0, hIf]
      · simp [firstRowPart, hi, hEr i j hi]
    have Rt : CompReading Zt It E (-1) d v := by
      refine ⟨hIt, ?_, fun b hb => (hsup b hb).2.1, hrows, hup⟩
      ext i j
      by_cases hi : i = 0
      · subst hi
        simp [firstRowPart, hE0, hIt]
      · simp [firstRowPart, hi, hXt i j hi]
    have Rfs : CompReading Zfs Ifs (0 : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) 0 d v := by
      refine ⟨hIfs, ?_, fun b hb => (hsup b hb).2.2.2, fun i j _ => rfl, fun i j _ => rfl⟩
      ext i j
      by_cases hi : i = 0
      · subst hi
        simp [firstRowPart, hIfs]
      · simp [firstRowPart, hi, hsF i j hi]
    have Rts : CompReading Zts Its (0 : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) 0 d v := by
      refine ⟨hIts, ?_, fun b hb => (hsup b hb).2.2.1, fun i j _ => rfl, fun i j _ => rfl⟩
      ext i j
      by_cases hi : i = 0
      · subst hi
        simp [firstRowPart, hIts]
      · simp [firstRowPart, hi, hsT i j hi]
    have hdw : d ≤ w := hd
    -- the trace of the diagonal vanishes
    have hT : trE E v = 0 := by
      have m1 := mixM_vd Rf hv hd
      have m2 := mixM_vd Rt hv hd
      have m3 := mixM_vd Rfs hv hd
      have m4 := mixM_vd Rts hv hd
      have n1 := entE_eq Rf ⟨v, by omega⟩ ⟨d, by omega⟩
      have n2 := entE_eq Rt ⟨v, by omega⟩ ⟨d, by omega⟩
      have n3 := entE_eq Rfs ⟨v, by omega⟩ ⟨d, by omega⟩
      have n4 := entE_eq Rts ⟨v, by omega⟩ ⟨d, by omega⟩
      have s1 := selfG_top Rf hd ⟨d, by omega⟩ ⟨v, by omega⟩ rfl
      have s2 := selfG_top Rt hd ⟨d, by omega⟩ ⟨v, by omega⟩ rfl
      have s3 := selfG_top Rfs hd ⟨d, by omega⟩ ⟨v, by omega⟩ rfl
      have s4 := selfG_top Rts hd ⟨d, by omega⟩ ⟨v, by omega⟩ rfl
      have a1 := hM1 v hv
      have a2 := hE1 v hv
      rw [m1, m2, m3, m4] at a1
      rw [n1, n2, n3, n4, s1, s2, s3, s4] at a2
      have : (Zf 0 ⟨d, by omega⟩ - Zt 0 ⟨d, by omega⟩) * trE E v = 0 := by
        linear_combination (-1 : CohField) * a1 - a2
      exact (mul_eq_zero.mp this).resolve_left hcd
    have hS : ∑ i, ((ordinaryStrideShift CohField (w + 1) v * E) i i) ^ 2 = 0 := by
      have m1 := mixM_vv Rf hvw
      have m2 := mixM_vv Rt hvw
      have m3 := mixM_vv Rfs hvw
      have m4 := mixM_vv Rts hvw
      rw [hT] at m1 m2
      have n1 := entE_eq Rf ⟨v, by omega⟩ ⟨v, by omega⟩
      have n2 := entE_eq Rt ⟨v, by omega⟩ ⟨v, by omega⟩
      have n3 := entE_eq Rfs ⟨v, by omega⟩ ⟨v, by omega⟩
      have n4 := entE_eq Rts ⟨v, by omega⟩ ⟨v, by omega⟩
      have a1 := hM2 v hv
      have a2 := hE2 v hv
      rw [m1, m2, m3, m4] at a1
      rw [n1, n2, n3, n4] at a2
      simp only [zero_mul, mul_zero, add_zero, sub_zero, neg_mul, mul_neg, neg_neg, one_mul,
        mul_one] at a1 a2
      have h2 : (2 : CohField) * ∑ i, ((ordinaryStrideShift CohField (w + 1) v * E) i i) ^ 2 = 0 := by
        linear_combination a1 + a2
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    intro i j hij
    have hz := sum_sq_eq_zero_diag (fun k => (ordinaryStrideShift CohField (w + 1) v * E) k k) hS j
    change (ordinaryStrideShift CohField (w + 1) v * E) j j = 0 at hz
    rw [capShift_mul_apply v E j i j (by omega)] at hz
    exact hz
  have key : ∀ k v, d - v = k → v ≤ d → ∀ i j : Fin (w + 1), i.val + v ≤ j.val → E i j = 0 := by
    intro k
    induction k with
    | zero =>
      intro v hk hvd
      have : v = d := by omega
      subst this
      exact hceil
    | succ k ih =>
      intro v hk hvd i j hij
      have hvlt : v < d := by omega
      have hup := ih (v + 1) (by omega) (by omega)
      by_cases hlt : i.val + v < j.val
      · exact hup i j (by omega)
      · exact step v hvlt (fun i j h => hup i j (by omega)) i j (by omega)
  intro i j hij
  exact key d 0 (by omega) (Nat.zero_le _) i j (by omega)

end SkewRestorationBash
