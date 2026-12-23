/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.ShapeMonotone

/-!
# Straight tests carry the skew tests at a single column

`HausdorffToeplitz.SkewNonnegOfStraight` is the one abstract implication this development still
carries as a hypothesis: that nonnegativity of every *straight* Schur test forces it for every
*skew* one, at an arbitrary coefficient sequence.  The paper's route to it is the
Littlewood--Richardson expansion `s_{λ/ν} = Σ_κ c^λ_{νκ} s_κ`, and `prop:app-finite-depth`'s
converse cites the equivalent linear-algebra form (`QuasiInitialCriterion`,
`EdreiRecon.FiniteDepth`).  Mathlib has neither: no Littlewood--Richardson coefficients, no
Robinson--Schensted--Knuth, no jeu de taquin, no Neville elimination and no bidiagonal
factorization of a totally nonnegative matrix, at revision `8e45b054` or in any open pull request.

This module proves the implication on the shapes where it does not need any of that.  When the
inner shape is a single **column** the Littlewood--Richardson coefficients are the vertical-strip
indicators, and `SkewHook`'s Pieri identity supplies them: the skew test is a sum of straight
tests, so nonnegativity of the straight tests is all it consumes.

* `jacobiTrudi_rowDrop_nonneg_of_straight` is `SkewHook.jacobiTrudi_rowDrop_nonneg` with total
  nonnegativity replaced by the straight tests alone -- the only use of `IsTN` there was to supply
  them.  Each term of the Pieri expansion is either the straight test of a partition, or zero
  because dropping a box broke the shape by exactly one and two rows of the determinant coincide.
* `skewJacobiTrudi_colShape_nonneg_of_straight` is the fragment itself, with no hypothesis on the
  rows: an empty row is trimmed rather than excluded.  `skewJacobiTrudi_colShape_castSucc` does
  the trimming -- an empty last row of the skew determinant reads `(0, …, 0, 1)`, so the
  determinant drops one size -- and `skewJacobiTrudi_colShape_eq_zero_of_last` covers the one case
  where trimming does not apply, a column as long as the shape has rows, where the last row is
  zero outright.

What stays open is every inner shape that is not a single column.  The bound is the identity, not
the argument: `SkewHook.skewJacobiTrudi_colShape_eq_sum` is a Pieri rule, and the general case is
Littlewood--Richardson.

Sorry-free.
-/

namespace EdreiRecon

open Finset

section Straight

variable {d : ℕ → ℝ}

/-- Nonnegativity of every straight Schur test -- the antecedent of
`HausdorffToeplitz.SkewNonnegOfStraight`. -/
def StraightNonneg (d : ℤ → ℝ) : Prop :=
  ∀ (r : ℕ) (lam : Fin r → ℕ), Antitone lam → 0 ≤ jacobiTrudi d fun i => (lam i : ℤ)

theorem straightNonneg_of_isTN (hTN : IsTN (toeplitzMat (extendZ d))) :
    StraightNonneg (extendZ d) :=
  fun _ lam hlam => jacobiTrudi_nonneg_of_isTN hTN lam hlam

/-- **Every term of a single-column Pieri expansion is nonnegative, from the straight tests
alone.**  Either the dropped shape is still a partition, and its straight test is one of them, or
it is not, and the test vanishes outright because two rows of the determinant coincide.

`hpos` keeps the drop inside `ℕ`; `skewJacobiTrudi_colShape_nonneg_of_straight` removes it by
trimming empty rows instead of assuming there are none. -/
theorem jacobiTrudi_rowDrop_nonneg_of_straight (hstraight : StraightNonneg (extendZ d)) {p : ℕ}
    (lam : Fin p → ℕ) (hanti : Antitone lam) (hpos : ∀ a, 1 ≤ lam a) (T : Finset (Fin p)) :
    0 ≤ jacobiTrudi (extendZ d) (rowDrop (fun a => (lam a : ℤ)) T) := by
  classical
  cases p with
  | zero => simp [jacobiTrudi]
  | succ q =>
    set g : Fin (q + 1) → ℕ := fun a => lam a - (if a ∈ T then 1 else 0) with hg
    have hcast : ∀ a, ((g a : ℕ) : ℤ) = rowDrop (fun a => (lam a : ℤ)) T a := by
      intro a
      have := hpos a
      simp only [hg, rowDrop]
      split_ifs <;> omega
    have hshape : rowDrop (fun a => (lam a : ℤ)) T = fun a => ((g a : ℕ) : ℤ) :=
      funext fun a => (hcast a).symm
    by_cases hant : Antitone g
    · rw [hshape]
      exact hstraight _ g hant
    · rw [Fin.antitone_iff_succ_le] at hant
      push Not at hant
      obtain ⟨i, hi⟩ := hant
      have hlam : lam i.succ ≤ lam i.castSucc :=
        hanti (by simp [Fin.le_def])
      have hbound : g i.succ ≤ g i.castSucc + 1 := by
        have h1 := hpos i.succ
        have h2 := hpos i.castSucc
        simp only [hg]
        split_ifs <;> omega
      have hzero : jacobiTrudi (extendZ d) (rowDrop (fun a => (lam a : ℤ)) T) = 0 := by
        refine jacobiTrudi_eq_zero_of_succ (a := i) (extendZ d) _ ?_
        rw [← hcast, ← hcast]
        have hEq : g i.succ = g i.castSucc + 1 := by omega
        rw [hEq]
        push_cast
        ring
      rw [hzero]

end Straight

/-! ## Trimming an empty row off a single-column skew test -/

section Trim

variable {d : ℕ → ℝ}

/-- An empty last row of a single-column skew determinant reads `(0, …, 0, 1)`, so the
determinant drops one size.  The column has to be shorter than the shape has rows, which is what
leaves the last entry on the diagonal. -/
theorem skewJacobiTrudi_colShape_castSucc (hd0 : d 0 = 1) {q c : ℕ} (hc : c ≤ q)
    (lam : Fin (q + 1) → ℕ) (hlast : lam (Fin.last q) = 0) :
    skewJacobiTrudi (extendZ d) (fun a => (lam a : ℤ)) (colShape (q + 1) c)
      = skewJacobiTrudi (extendZ d) (fun a : Fin q => (lam a.castSucc : ℤ)) (colShape q c) := by
  have hlq : ((Fin.last q : Fin (q + 1)) : ℕ) = q := Fin.val_last q
  have hM : skewJacobiTrudi (extendZ d) (fun a => (lam a : ℤ)) (colShape (q + 1) c)
      = (Matrix.of fun i j : Fin (q + 1) =>
          extendZ d ((lam i : ℤ) - colShape (q + 1) c j - (i : ℕ) + (j : ℕ))).det := rfl
  have hrow : ∀ b : Fin (q + 1),
      (Matrix.of fun i j : Fin (q + 1) =>
          extendZ d ((lam i : ℤ) - colShape (q + 1) c j - (i : ℕ) + (j : ℕ)))
        (Fin.last q) b = if b = Fin.last q then (1 : ℝ) else 0 := by
    intro b
    have hbq : (b : ℕ) ≤ q := Nat.lt_succ_iff.mp b.isLt
    rw [Matrix.of_apply, hlast, hlq]
    by_cases hb : b = Fin.last q
    · subst hb
      rw [ite_eq_left rfl, colShape, ite_eq_right (by rw [hlq]; omega), hlq,
        show ((0 : ℕ) : ℤ) - 0 - (q : ℕ) + (q : ℕ) = 0 by push_cast; ring,
        extendZ_of_nonneg _ (le_refl 0)]
      simpa using hd0
    · rw [ite_eq_right hb]
      have hblt : (b : ℕ) < q := by
        have hne : (b : ℕ) ≠ q := fun h => hb (Fin.ext (by rw [h, hlq]))
        omega
      refine extendZ_of_neg _ ?_
      rw [colShape]
      split
      · push_cast; omega
      · push_cast; omega
  rw [hM, det_of_last_row _ 1 hrow, one_mul, skewJacobiTrudi]
  congr 1

/-- The case trimming does not reach: a column with a box in every row, against a shape whose last
row is empty.  That last row of the determinant is zero. -/
theorem skewJacobiTrudi_colShape_eq_zero_of_last {q c : ℕ} (hc : q < c)
    (lam : Fin (q + 1) → ℕ) (hlast : lam (Fin.last q) = 0) :
    skewJacobiTrudi (extendZ d) (fun a => (lam a : ℤ)) (colShape (q + 1) c) = 0 := by
  have hlq : ((Fin.last q : Fin (q + 1)) : ℕ) = q := Fin.val_last q
  have hM : skewJacobiTrudi (extendZ d) (fun a => (lam a : ℤ)) (colShape (q + 1) c)
      = (Matrix.of fun i j : Fin (q + 1) =>
          extendZ d ((lam i : ℤ) - colShape (q + 1) c j - (i : ℕ) + (j : ℕ))).det := rfl
  rw [hM]
  refine Matrix.det_eq_zero_of_row_eq_zero (Fin.last q) fun j => ?_
  have hjq : (j : ℕ) ≤ q := Nat.lt_succ_iff.mp j.isLt
  rw [Matrix.of_apply, hlast, hlq]
  refine extendZ_of_neg _ ?_
  rw [colShape, ite_eq_left (by omega)]
  push_cast
  omega

end Trim

/-! ## The fragment -/

section Fragment

variable {d : ℕ → ℝ}

/-- **`lem:app-skew-Schur`'s missing direction, at a single column, from the straight tests
alone.**  `SchurBridge.toeplitzMinorOn_nonneg_of_skew` asks for nonnegativity of every skew test
and records that deducing it from the straight tests is the Littlewood--Richardson expansion.
When the removed shape is a single column, Pieri supplies it: the skew test is a sum of straight
tests, so no expansion of a general skew shape and no total-nonnegativity criterion enters.

No hypothesis on the rows of `lam`: an empty row is trimmed rather than excluded. -/
theorem skewJacobiTrudi_colShape_nonneg_of_straight (hd0 : d 0 = 1)
    (hstraight : StraightNonneg (extendZ d)) {p c : ℕ} (hc : c ≤ p) (lam : Fin p → ℕ)
    (hanti : Antitone lam) :
    0 ≤ skewJacobiTrudi (extendZ d) (fun a => (lam a : ℤ)) (colShape p c) := by
  classical
  induction p with
  | zero =>
      rw [skewJacobiTrudi, Matrix.det_fin_zero]
      exact zero_le_one
  | succ q ih =>
      by_cases hpos : ∀ a, 1 ≤ lam a
      · rw [skewJacobiTrudi_colShape_eq_sum hc]
        exact Finset.sum_nonneg fun T _ =>
          jacobiTrudi_rowDrop_nonneg_of_straight hstraight lam hanti hpos T
      · push Not at hpos
        obtain ⟨a₀, ha₀⟩ := hpos
        have hlast : lam (Fin.last q) = 0 := by
          have := hanti (show a₀ ≤ Fin.last q from Fin.le_last a₀)
          omega
        rcases Nat.lt_or_ge q c with hqc | hcq
        · rw [skewJacobiTrudi_colShape_eq_zero_of_last hqc lam hlast]
        · rw [skewJacobiTrudi_colShape_castSucc hd0 hcq lam hlast]
          exact ih hcq (fun i : Fin q => lam i.castSucc)
            (fun i j hij => hanti (show i.castSucc ≤ j.castSucc from hij))

/-- The same fragment on a totally nonnegative symbol, where the straight tests are minors.  This
is `SkewHook.skewJacobiTrudi_colShape_nonneg` with the row hypothesis removed. -/
theorem skewJacobiTrudi_colShape_nonneg_of_isTN (hd0 : d 0 = 1)
    (hTN : IsTN (toeplitzMat (extendZ d))) {p c : ℕ} (hc : c ≤ p) (lam : Fin p → ℕ)
    (hanti : Antitone lam) :
    0 ≤ skewJacobiTrudi (extendZ d) (fun a => (lam a : ℤ)) (colShape p c) :=
  skewJacobiTrudi_colShape_nonneg_of_straight hd0 (straightNonneg_of_isTN hTN) hc lam hanti

end Fragment

end EdreiRecon
