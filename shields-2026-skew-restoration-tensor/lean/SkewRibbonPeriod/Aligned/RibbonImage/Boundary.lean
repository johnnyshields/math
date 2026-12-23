-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/RibbonImage/Boundary.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/RibbonImage/Boundary.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/RibbonImage/Boundary.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Transport.RibbonBridge
import SkewRibbonPeriod.CellCut.Saturation.Contraction.RibbonCoarsening
import SkewRibbonPeriod.CellCut.BoardMatrix

/-!
# The ribbon determinant is the signed coarsening polynomial

Supports `lem:ribbon-image` in `shields-2026-skew-ribbon-period.tex`, "Aligned reconstruction
before minimality" (`app:aligned`).

For strictly increasing row boundaries `P` with `P 0 = 0`, the Jacobi-Trudi determinant of the
ribbon with `n` rows is `(-1)^(n-1)` times the ribbon coarsening polynomial of area `P n` whose
cuts are the interior boundaries.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset

theorem blockLens_prod_eq_boundaryProd (P : ℕ → ℤ) :
    ∀ l : List ℕ, ((blockLens P l).map complete).prod = boundaryProd P l := by
  intro l
  induction l with
  | nil => simp [blockLens, boundaryProd]
  | cons p t ih =>
    cases t with
    | nil => simp [blockLens, boundaryProd]
    | cons q t' =>
      rw [blockLens, List.map_cons, List.prod_cons, ih]
      simp [boundaryProd, List.zip_cons_cons]

/-- **The ribbon determinant in row-boundary coordinates.** -/
theorem ribbonDet_eq_ribQ {P : ℕ → ℤ} (hP : StrictMono P) (hP0 : P 0 = 0) {n : ℕ} (hn : 1 ≤ n) :
    ribbonDet P n = (-1 : CompleteRing) ^ (n - 1) *
      ribQ ((Ioo 0 n).image fun k => (P k).toNat) (P n).toNat := by
  rw [ribbonDet_eq_sum hP hn, ribQ_image_eq hP hP0 n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K hK => ?_
  rw [Finset.mem_powerset] at hK
  have hc : K.card ≤ n - 1 := by
    have := Finset.card_le_card hK
    simpa using this
  rw [blockLens_prod_eq_boundaryProd, ← mul_assoc, ← pow_add]
  rw [show n - 1 + K.card = (n - 1 - K.card) + 2 * K.card by omega, pow_add, pow_mul]
  simp

end SkewRibbonPeriod

namespace SkewRibbonPeriod

open SkewJacobiNegative SkewGluing Finset

/-- The row boundaries of a ribbon profile, counted from the bottom row: `B 0 = 0`,
`B k = ξ_{n+1-k}` for `1 ≤ k ≤ n+1`, continued linearly. -/
def ribbonBoundary {n : ℕ} (P : SkewGluing.Profile n) (k : ℕ) : ℤ :=
  if hk : k = 0 then 0
  else if h : k ≤ n + 1 then P.xi ⟨n + 1 - k, by omega⟩
  else P.xi 0 + ((k : ℤ) - (n + 1))

theorem ribbonBoundary_strictMono {n : ℕ} (P : SkewGluing.Profile n) :
    StrictMono (ribbonBoundary P) := by
  apply strictMono_nat_of_lt_succ
  intro k
  unfold ribbonBoundary
  by_cases h0 : k = 0
  · subst h0
    simp only [dite_true, Nat.zero_add, one_ne_zero, dite_false]
    have h1 : 1 ≤ n + 1 := by omega
    simp only [h1, dite_true]
    exact P.xi_pos _
  · by_cases h1 : k ≤ n
    · have h2 : k + 1 ≤ n + 1 := by omega
      have h3 : k ≤ n + 1 := by omega
      simp only [h0, dite_false, h3, h2, dite_true, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      apply P.xi_strictAnti
      simp only [Fin.mk_lt_mk]
      omega
    · have h4 : k = n + 1 ∨ n + 1 < k := by omega
      rcases h4 with rfl | h4
      · have h5 : ¬ (n + 1 + 1 ≤ n + 1) := by omega
        simp only [h0, dite_false, le_refl, dite_true, h5, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, dite_false]
        have : (⟨n + 1 - (n + 1), by omega⟩ : Fin (n + 1)) = 0 := by ext; simp
        rw [this]
        push_cast
        linarith
      · have h5 : ¬ (k ≤ n + 1) := by omega
        have h6 : ¬ (k + 1 ≤ n + 1) := by omega
        simp only [h0, dite_false, h5, h6, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        push_cast
        linarith

theorem ribbonBoundary_zero {n : ℕ} (P : SkewGluing.Profile n) : ribbonBoundary P 0 = 0 := by
  simp [ribbonBoundary]

theorem ribbonBoundary_succ {n : ℕ} (P : SkewGluing.Profile n) (b : Fin (n + 1)) :
    ribbonBoundary P (b + 1) = P.xi b.rev := by
  have h1 : (b : ℕ) + 1 ≤ n + 1 := by omega
  have h2 : (b : ℕ) + 1 ≠ 0 := by omega
  simp only [ribbonBoundary, h2, h1, dite_true, dite_false]
  congr 1

theorem ribbonBoundary_ribbon {n : ℕ} (P : SkewGluing.Profile n) (hg : ∀ j, P.g j = 0)
    (a : Fin (n + 1)) : ribbonBoundary P a = P.zeta a.rev := by
  by_cases ha : (a : ℕ) = 0
  · have : a = 0 := Fin.ext ha
    subst this
    rw [show ((0 : Fin (n + 1)) : ℕ) = 0 from rfl, ribbonBoundary_zero]
    have : (0 : Fin (n + 1)).rev = Fin.last n := by ext; simp
    rw [this, SkewGluing.Profile.zeta_last]
  · have h1 : (a : ℕ) ≤ n + 1 := by omega
    have hj : n - (a : ℕ) < n := by omega
    have e := P.xi_succ_sub_zeta_castSucc ⟨n - a, hj⟩
    rw [hg] at e
    simp only [ribbonBoundary, ha, h1, dite_true, dite_false]
    have e1 : (⟨n - a, hj⟩ : Fin n).succ = ⟨n + 1 - a, by omega⟩ := by ext; simp; omega
    have e2 : (⟨n - a, hj⟩ : Fin n).castSucc = a.rev := by ext; simp [Fin.val_rev]
    rw [e1, e2] at e
    simp only [Nat.cast_zero] at e
    linarith

/-- **A ribbon profile's Schur function is the signed ribbon coarsening polynomial.** -/
theorem profile_schur_ribbon {n : ℕ} (P : SkewGluing.Profile n) (hg : ∀ j, P.g j = 0) :
    P.schur = (-1 : CompleteRing) ^ n *
      ribQ ((Ioo 0 (n + 1)).image fun k => (ribbonBoundary P k).toNat) (P.xi 0).toNat := by
  have hdet : P.schur = ribbonDet (ribbonBoundary P) (n + 1) := by
    rw [← boardDet_profile]
    unfold boardDet ribbonDet leadDet
    have : (Matrix.of fun r c : Fin (n + 1) => ribbonArr (ribbonBoundary P) r c) =
        ((boardMat P.xi P.zeta).transpose).submatrix Fin.revPerm Fin.revPerm := by
      ext a b
      simp only [Matrix.of_apply, ribbonArr, boardMat, Matrix.submatrix_apply,
        Matrix.transpose_apply, Fin.revPerm_apply]
      have hb := ribbonBoundary_succ P b
      have ha := ribbonBoundary_ribbon P hg a
      rw [show (b : ℕ) + 1 = ((b : ℕ) + 1) from rfl, hb, ha]
    rw [this, Matrix.det_submatrix_equiv_self, Matrix.det_transpose]
  rw [hdet, ribbonDet_eq_ribQ (ribbonBoundary_strictMono P) (ribbonBoundary_zero P) (by omega)]
  have : ribbonBoundary P (n + 1) = P.xi 0 := by
    have h := ribbonBoundary_succ P (Fin.last n)
    rw [show ((Fin.last n : Fin (n + 1)) : ℕ) = n from rfl] at h
    rw [h]
    congr 1
    ext
    simp
  rw [this]
  simp

end SkewRibbonPeriod
