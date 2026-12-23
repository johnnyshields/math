/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonThickening.Profile
import SkewRibbonCoarsenings.RibbonSchur
import Mathlib.Data.List.OfFn

/-!
# Ribbon words and native determinants

Formalizes the ribbon normalization and the native flags in `eq:jt` of
`shields-2026-skew-ribbon-thickening.tex`. The native profile reads from top
to bottom, so its reversal reads the paper's word. The bridge changes only
integral coefficients to rational coefficients, not the complete letters.
-/

namespace SkewRibbonThickening

open SkewGluing SkewRibbonCoarsenings

/-- The ordered word of a native profile, from its top row to its bottom row. -/
def rowWord {n : ℕ} (P : Profile n) : List ℕ := List.ofFn P.r

/-- Turn a nonempty positive row word into its actual ribbon profile. -/
def ribbonOfWord (β : List ℕ) (hβ : IsParts β) (hne : β ≠ []) : (n : ℕ) × Profile n := by
  cases β with
  | nil => exact False.elim (hne rfl)
  | cons a l =>
    exact ⟨l.length, ribbonProfile (fun i => (a :: l).get i)
      (fun i => hβ _ (List.get_mem (a :: l) i))⟩

@[simp] theorem rowWord_ribbonOfWord (β : List ℕ) (hβ : IsParts β) (hne : β ≠ []) :
    rowWord (ribbonOfWord β hβ hne).2 = β := by
  cases β with
  | nil => exact False.elim (hne rfl)
  | cons a l => exact List.ofFn_get (a :: l)

theorem rowWord_pos {n : ℕ} (P : Profile n) : IsParts (rowWord P) := by
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact P.r_pos i

private theorem pSum_rowWord_succ {n : ℕ} (P : Profile n) (i : Fin (n + 1)) :
    pSum (rowWord P) (i + 1) = pSum (rowWord P) i + P.r i := by
  unfold pSum
  rw [List.take_succ_eq_append_getElem (by simpa [rowWord] using i.isLt), List.sum_append]
  simp only [List.sum_singleton, rowWord, List.getElem_ofFn]

/-- For a ribbon, the unshifted upper flags use suffix sums and the lower flags omit
exactly the first part of each corresponding suffix. -/
theorem ribbon_beta {n : ℕ} (P : Profile n) (hg : ∀ j, P.g j = 0) :
    P.xi = (fun i : Fin (n + 1) => (((rowWord P).sum - pSum (rowWord P) i.val : ℕ) : ℤ)) ∧
    P.zeta = (fun i : Fin (n + 1) =>
      (((rowWord P).sum - pSum (rowWord P) (i.val + 1) : ℕ) : ℤ)) := by
  let x (i : Fin (n + 1)) : ℤ := ((rowWord P).sum - pSum (rowWord P) i.val : ℕ)
  let z (i : Fin (n + 1)) : ℤ := ((rowWord P).sum - pSum (rowWord P) (i.val + 1) : ℕ)
  have h0 : z (Fin.last n) = 0 := by
    have h : n + 1 = (rowWord P).length := by simp [rowWord]
    simp only [z, Fin.val_last, h, pSum_length, Nat.sub_self, Nat.cast_zero]
  have hr (i : Fin (n + 1)) : x i - z i = P.r i := by
    have h₁ := pSum_rowWord_succ P i
    have h₂ := pSum_le_sum (rowWord P) (i.val + 1)
    dsimp [x, z]
    omega
  have hgap (j : Fin n) : x j.succ - z j.castSucc = P.g j := by
    simp only [x, z, Fin.val_succ, Fin.val_castSucc, sub_self, hg, Nat.cast_zero]
  obtain ⟨hx, hz⟩ := P.eq_beta_of_equations h0 hr hgap
  exact ⟨hx.symm, hz.symm⟩

/-- Scalar extension on the complete-generator ring. -/
noncomputable def rationalRibbon : Lam →+* Lambda := MvPolynomial.map (Int.castRingHom ℚ)

theorem rationalRibbon_injective : Function.Injective rationalRibbon :=
  MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective

private theorem rationalRibbon_hgen (i : ℕ) : rationalRibbon (hgen i) = hPos i := by
  by_cases h : 0 < i
  · let k : ℕ+ := ⟨i, h⟩
    have hm := MvPolynomial.map_X (Int.castRingHom ℚ) k
    simpa only [rationalRibbon, hgen, hPos, dite_eq_left h] using hm
  · simp [rationalRibbon, hgen, hPos, h]

/-- Ribbon Schur functions in the two libraries are the same native determinant. -/
theorem ribbon_schur_eq {n : ℕ} (P : Profile n) (hg : ∀ j, P.g j = 0) :
    rationalRibbon (ribbonParts (rowWord P)) = P.schur := by
  rw [ribbonParts_eq_hessDet (rowWord_pos P)]
  have len : (rowWord P).length = n + 1 := List.length_ofFn
  generalize hb : rowWord P = β at len ⊢
  rw [len]
  unfold hessDet Profile.schur
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [(ribbon_beta P hg).1, (ribbon_beta P hg).2, hb]
  let x : ℕ := β.sum - pSum β i
  let y : ℕ := β.sum - pSum β (j + 1)
  change rationalRibbon (if y ≤ x then hgen (x - y) else 0) = hh ((x : ℤ) - y)
  by_cases h : y ≤ x
  · rw [ite_eq_left h, rationalRibbon_hgen, ← Nat.cast_sub h, hh_natCast]
  · rw [ite_eq_right h, map_zero, hh_of_neg (by omega)]

/-- Equality of ribbon profiles is equivalent to equality in the integral word library. -/
theorem ribbon_schur_eq_iff {n m : ℕ} (P : Profile n) (Q : Profile m)
    (hP : ∀ i, P.g i = 0) (hQ : ∀ i, Q.g i = 0) :
    P.schur = Q.schur ↔ ribbonParts (rowWord P) = ribbonParts (rowWord Q) := by
  rw [← ribbon_schur_eq P hP, ← ribbon_schur_eq Q hQ, rationalRibbon_injective.eq_iff]

end SkewRibbonThickening
