/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/RotateStrip.lean (neutral strip)
import SkewRestorationClock.Operators.WordLink
import SkewRestorationClock.Operators.Projection
import SkewRestorationClock.Domino.Common
import SkewRestorationClock.Operators.Selection

/-!
# The proper padded inverse of the rotated profile

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`): turning the diagram reverses the order of the positions and exchanges
rows and columns.

`unitU_rotate`: for a profile `P`, the signal `U = 1 - L 𝓗` of the proper padded inverse of the
rotated profile `P*` is the signal of `antiT (properPaddedInverse P)`.  The proof identifies the
selected columns of `P*` with the reflected selected rows of `P` (and the rows of `P*` with the
reflected columns of `P`) and applies the uniqueness of the padded inverse
(`unitU_eq_of_selection`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators PowerSeries Finset

/-- `unitU` is invariant under transport along an equality of spans. -/
theorem unitU_cast {K : Type*} [Field K] {m m' : ℕ} (h : m' = m) (g : K⟦X⟧)
    (L : Matrix (Fin (m' + 1)) (Fin (m' + 1)) K) : unitU m (h ▸ L) g = unitU m' L g := by
  subst h; rfl

/-- Two padded inverses with the same selections (compared by values, across an equality of
spans) have the same signal. -/
theorem unitU_eq_of_selection {K : Type*} [Field K] {m m' : ℕ} (h : m = m') (g : K⟦X⟧)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {L' : Matrix (Fin (m' + 1)) (Fin (m' + 1)) K}
    {C I : Finset (Fin (m + 1))} {C' I' : Finset (Fin (m' + 1))}
    (hL : IsPaddedInverse (mulMat m g) L C I) (hL' : IsPaddedInverse (mulMat m' g) L' C' I')
    (hC : ∀ k : Fin (m + 1), k ∈ C ↔ (⟨k, by omega⟩ : Fin (m' + 1)) ∈ C')
    (hI : ∀ k : Fin (m + 1), k ∈ I ↔ (⟨k, by omega⟩ : Fin (m' + 1)) ∈ I') :
    unitU m L g = unitU m' L' g := by
  subst h
  have hC' : C = C' := Finset.ext fun k => (hC k).trans (by rfl)
  have hI' : I = I' := Finset.ext fun k => (hI k).trans (by rfl)
  subst hC' hI'
  rw [hL.unique hL']

section Rot

variable {n : ℕ} (P : Profile n)

theorem span_rotate_eq : Prof.span P.rotate = Prof.span P := by
  unfold Prof.span
  rw [Profile.xi_rotate, Fin.rev_zero, Profile.zeta_last]
  simp

private theorem xi_le (i : Fin (n + 1)) : P.xi i ≤ P.xi 0 :=
  P.xi_strictAnti.antitone (Fin.zero_le i)

private theorem zeta_lt (i : Fin (n + 1)) : P.zeta i < P.xi 0 := by
  have := P.xi_sub_zeta i
  have := P.r_pos i
  have := xi_le P i
  omega

/-- The selected columns of the rotated profile are the reflected selected rows. -/
theorem col_rotate_iff (k : ℕ) :
    (∃ j : Fin n, (P.rotate.zeta j.castSucc).toNat = k) ↔
      ∃ i : Fin n, (P.xi i.succ).toNat + k = (P.xi 0).toNat := by
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j.rev, ?_⟩
    rw [Profile.zeta_rotate, Fin.rev_castSucc] at hj
    have h1 := xi_le P j.rev.succ
    have h2 := P.xi_pos j.rev.succ
    omega
  · rintro ⟨i, hi⟩
    refine ⟨i.rev, ?_⟩
    rw [Profile.zeta_rotate, Fin.rev_castSucc, Fin.rev_rev]
    have h1 := xi_le P i.succ
    have h2 := P.xi_pos i.succ
    omega

/-- The selected rows of the rotated profile are the reflected selected columns. -/
theorem row_rotate_iff (k : ℕ) :
    (∃ i : Fin n, (P.rotate.xi i.succ).toNat = k) ↔
      ∃ j : Fin n, (P.zeta j.castSucc).toNat + k = (P.xi 0).toNat := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i.rev, ?_⟩
    rw [Profile.xi_rotate, Fin.rev_succ] at hi
    have h1 := zeta_lt P i.rev.castSucc
    have h2 := P.zeta_nonneg i.rev.castSucc
    omega
  · rintro ⟨j, hj⟩
    refine ⟨j.rev, ?_⟩
    rw [Profile.xi_rotate, Fin.rev_succ, Fin.rev_rev]
    have h1 := zeta_lt P j.castSucc
    have h2 := P.zeta_nonneg j.castSucc
    omega

theorem val_revPerm_symm {m : ℕ} (k : Fin (m + 1)) :
    ((Fin.revPerm.symm k : Fin (m + 1)) : ℕ) = m - k := by
  have := k.2
  simp only [Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev]; omega

theorem unitU_rotate :
    unitU (Prof.span P.rotate) (Prof.properPaddedInverse P.rotate) jtSeries =
      unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries := by
  have hm : Prof.span P = Prof.span P.rotate := (span_rotate_eq P).symm
  have hA := (Prof.isPaddedInverse_properPaddedInverse P).antiT
  rw [antiT_mulMat] at hA
  have hR := Prof.isPaddedInverse_properPaddedInverse P.rotate
  have hspan : (Prof.span P : ℕ) = (P.xi 0).toNat := rfl
  refine (unitU_eq_of_selection hm jtSeries hA hR ?_ ?_).symm
  · intro k
    rw [Finset.mem_map_equiv]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have hk := k.2
    constructor
    · rintro ⟨i, hi⟩
      have hv : (P.xi i.succ).toNat = Prof.span P - k := by
        have := congrArg Fin.val hi; rw [val_revPerm_symm] at this; exact this
      obtain ⟨j, hj⟩ := (col_rotate_iff P k).mpr ⟨i, by omega⟩
      exact ⟨j, Fin.ext hj⟩
    · rintro ⟨j, hj⟩
      have hv : (P.rotate.zeta j.castSucc).toNat = k := congrArg Fin.val hj
      obtain ⟨i, hi⟩ := (col_rotate_iff P k).mp ⟨j, hv⟩
      exact ⟨i, Fin.ext (by rw [val_revPerm_symm]; show (P.xi i.succ).toNat = _; omega)⟩
  · intro k
    rw [Finset.mem_map_equiv]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have hk := k.2
    constructor
    · rintro ⟨j, hj⟩
      have hv : (P.zeta j.castSucc).toNat = Prof.span P - k := by
        have := congrArg Fin.val hj; rw [val_revPerm_symm] at this; exact this
      obtain ⟨i, hi⟩ := (row_rotate_iff P k).mpr ⟨j, by omega⟩
      exact ⟨i, Fin.ext hi⟩
    · rintro ⟨i, hi⟩
      have hv : (P.rotate.xi i.succ).toNat = k := congrArg Fin.val hi
      obtain ⟨j, hj⟩ := (row_rotate_iff P k).mp ⟨i, hv⟩
      exact ⟨j, Fin.ext (by rw [val_revPerm_symm]; show (P.zeta j.castSucc).toNat = _; omega)⟩

end Rot

end SkewRestorationClock.Domino
