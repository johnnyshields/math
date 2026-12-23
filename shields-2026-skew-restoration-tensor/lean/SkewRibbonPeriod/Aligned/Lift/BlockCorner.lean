-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Lift/BlockCorner.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Lift/BlockCorner.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Lift/BlockCorner.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Conormal.NumeratorProfile
import SkewRibbonPeriod.CellCut.TopComponent
import SkewRibbonPeriod.Aligned.FullImageRatio

/-!
# The moved proper corner of a block is prime to the block's prime

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): "Its proper
corner is a nonzero coefficient-field unit" modulo the selected prime.

In the moved matrix of an ordered list of occurrences, the window of size `g - 1` at the start of a
block `(a, g)` is a sign times the window of the original matrix that omits the block's first row
and last column (`win_moved_corner`).  A block of the proper matrix of a profile is a profile
function (`block_profile`); its proper corner is the complementary minor, free of the top label of
the block.  A prime dividing the irreducible block function is associated to it, hence involves
that top label, and so cannot divide the corner (`not_dvd_block_corner`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing MvPolynomial

namespace Chain

/-- **The moved proper corner of an occurrence.** -/
theorem win_moved_corner {R : Type*} [CommRing R] (L : List (ℕ × ℕ)) (hL : Disjoint L)
    (f : ℕ → ℕ → R) {x : ℕ × ℕ} (hx : x ∈ L) :
    ∃ ε : ℤˣ, win (moved L f) x.1 x.1 (x.2 - 1) =
      ((ε : ℤ) : R) * win f (x.1 + 1) (x.1 - 1) (x.2 - 1) := by
  have hx1 := hL.1 x hx
  have hrow : ∀ i < x.2 - 1, x.1 ≤ rowPerm L (x.1 + i) ∧ rowPerm L (x.1 + i) ≤ x.1 + (x.2 - 1) ∧
      rowPerm L (x.1 + i) ≠ x.1 := fun i hi => by
    rw [rowPerm_of_mem L hL hx (by omega) (by omega)]
    unfold rowCyc
    split_ifs <;> omega
  have hcol : ∀ j < x.2 - 1, x.1 - 1 ≤ colPerm L (x.1 + j) ∧
      colPerm L (x.1 + j) ≤ x.1 - 1 + (x.2 - 1) ∧ colPerm L (x.1 + j) ≠ x.1 + x.2 - 2 :=
    fun j hj => by
    rw [colPerm_of_mem L hL hx (by omega) (by omega)]
    unfold colCyc
    split_ifs <;> omega
  obtain ⟨ε, hε⟩ := win_moved L hL f x.1 (x.2 - 1) x.1 (x.1 - 1) (x.1 + x.2 - 2)
    (by omega) (by omega) hrow hcol
  refine ⟨ε, ?_⟩
  rw [hε]
  unfold win
  congr 2
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.of_apply]
  congr 1 <;> unfold skip <;> split_ifs <;> omega

end Chain

/-- The complementary minor of a profile is free of its top label. -/
theorem minor_mem_supported {m : ℕ} (Pr : Profile m) :
    betaDet (fun i : Fin m => Pr.xi i.succ) (fun i : Fin m => Pr.zeta i.castSucc) ∈
      supported ℚ {k : ℕ+ | k ≠ Pr.topVar} := by
  refine det_mem_subalgebra _ _ fun i j => ?_
  refine hh_mem_supported _ _ ?_
  have h1 : Pr.xi i.succ < Pr.xi 0 := Pr.xi_strictAnti (Fin.succ_pos i)
  have h2 := Pr.zeta_nonneg j.castSucc
  have h3 := Pr.topVar_coe
  dsimp only
  omega

/-- **A block of the proper matrix is a profile function** when its last diagonal entry is not a
constant. -/
theorem block_profile {n : ℕ} (P : Profile n) {s e : Fin n}
    (hb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e)
    (hz : zN P e < xN P (e + 1)) :
    ∃ Pr : Profile (e - s),
      Pr.schur = Chain.win (jtFun P) (s + 1) s (e - s + 1) ∧
      betaDet (fun i : Fin (e - s) => Pr.xi i.succ) (fun i : Fin (e - s) => Pr.zeta i.castSucc) =
        Chain.win (jtFun P) (s + 2) s (e - s) := by
  have hle := hb.le
  have he := e.2
  obtain ⟨Pr, h1, h2, h3⟩ := jt_window_profile P (e + 2) (s + 1) (e + 1) s ((e : ℕ) - s)
    (by unfold Chain.skip; split_ifs <;> omega) (by unfold Chain.skip; split_ifs <;> omega)
    (fun j hj => by
      right
      refine ⟨by unfold Chain.skip; split_ifs <;> omega, ?_⟩
      have := hb.linkedN (c := (s : ℕ) + j) (by omega) (by omega)
      unfold Chain.skip; split_ifs <;> omega)
    (by
      have e1 : Chain.skip ((e : ℕ) + 1) s ((e : ℕ) - s) = e := by
        unfold Chain.skip; split_ifs <;> omega
      have e2 : Chain.skip ((e : ℕ) + 2) (s + 1) ((e : ℕ) - s) = e + 1 := by
        unfold Chain.skip; split_ifs <;> omega
      rw [e1, e2]; exact hz)
  refine ⟨Pr, ?_, ?_⟩
  · rw [h3]
    unfold Chain.win
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    simp only [Matrix.of_apply]
    congr 1 <;> unfold Chain.skip <;> split_ifs <;> omega
  · unfold betaDet Chain.win
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    simp only [Matrix.of_apply]
    have hi : Chain.skip ((e : ℕ) + 2) (s + 1) (i.succ : ℕ) = s + 2 + i := by
      unfold Chain.skip; simp only [Fin.val_succ]; split_ifs <;> omega
    have hj : Chain.skip ((e : ℕ) + 1) s (j.castSucc : ℕ) = s + j := by
      unfold Chain.skip; simp only [Fin.val_castSucc]; split_ifs <;> omega
    have e1 : Chain.skip ((e : ℕ) + 1) s ((e : ℕ) - s) = e := by
      unfold Chain.skip; split_ifs <;> omega
    rw [h1, h2, hi, hj, e1, jtFun_eq_xN P (by omega) (by omega)]
    congr 1
    ring

theorem degreeOf_le_of_dvd {i : ℕ+} {a b : Lambda} (h : a ∣ b) (hb : b ≠ 0) :
    degreeOf i a ≤ degreeOf i b := by
  obtain ⟨c, rfl⟩ := h
  have ha : a ≠ 0 := left_ne_zero_of_mul hb
  have hc : c ≠ 0 := right_ne_zero_of_mul hb
  rw [degreeOf_mul_eq ha hc]
  omega

/-- The last diagonal entry of a block whose determinant a prime divides is not a constant. -/
theorem block_last_lt {n : ℕ} (P : Profile n) {s e : Fin n}
    (hb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e) {Q : Lambda} (hQ : Prime Q)
    (hdiv : Q ∣ Chain.win (jtFun P) (s + 1) s (e - s + 1)) : zN P e < xN P (e + 1) := by
  have hle := hb.le
  have he := e.2
  by_contra hz
  have hse : (s : ℕ) = e := by
    by_contra hne
    exact hz (IsBlock.last_lt hb (Or.inr ⟨rfl, by omega⟩))
  have h1 := zN_le_xN_succ P (c := e) (by omega)
  have h2 : zN P e = xN P (e + 1) := by omega
  have e1 : (e : ℕ) - s + 1 = 1 := by omega
  rw [e1] at hdiv
  unfold Chain.win at hdiv
  rw [Matrix.det_unique] at hdiv
  simp only [Matrix.of_apply, Fin.default_eq_zero, Fin.val_zero, add_zero] at hdiv
  rw [jtFun_eq_xN P (by omega) (by omega), hse, h2, sub_self, hh_zero] at hdiv
  exact hQ.not_isUnit (isUnit_of_dvd_one hdiv)

/-- **A block divisible by a prime is a profile function associated to it.** -/
theorem block_assoc {n : ℕ} (P : Profile n) {s e : Fin n}
    (hb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e) {Q : Lambda} (hQ : Prime Q)
    (hdiv : Q ∣ Chain.win (jtFun P) (s + 1) s (e - s + 1)) :
    ∃ Pr : Profile (e - s), Associated Q Pr.schur ∧
      Pr.schur = Chain.win (jtFun P) (s + 1) s (e - s + 1) ∧
      betaDet (fun i : Fin (e - s) => Pr.xi i.succ) (fun i : Fin (e - s) => Pr.zeta i.castSucc) =
        Chain.win (jtFun P) (s + 2) s (e - s) := by
  obtain ⟨Pr, h1, h2⟩ := block_profile P hb (block_last_lt P hb hQ hdiv)
  rw [← h1] at hdiv
  exact ⟨Pr, hQ.irreducible.associated_of_dvd (irreducible_schur _ Pr) hdiv, h1, h2⟩

/-- A prime dividing the Schur function of a profile does not divide its complementary minor. -/
theorem not_dvd_minor_of_dvd_schur {m : ℕ} (Pr : Profile m) {Q : Lambda} (hQ : Prime Q)
    (hdiv : Q ∣ Pr.schur) :
    ¬ Q ∣ betaDet (fun i : Fin m => Pr.xi i.succ) (fun i : Fin m => Pr.zeta i.castSucc) := by
  intro hc
  have hass : Associated Q Pr.schur :=
    hQ.irreducible.associated_of_dvd (irreducible_schur _ Pr) hdiv
  have hL : (((Pr.topVar : ℕ+) : ℕ) : ℤ) = Pr.xi 0 - Pr.zeta (Fin.last _) := by
    have := Pr.topVar_coe
    rw [Pr.zeta_last]; omega
  have hdeg := degreeOf_span_schur_ne_zero Pr Pr.topVar hL
  have hQ0 := hQ.ne_zero
  have hne := Pr.minor_ne_zero
  have h3 : degreeOf Pr.topVar Pr.schur ≤ degreeOf Pr.topVar Q :=
    degreeOf_le_of_dvd hass.symm.dvd hQ0
  have h4 := degreeOf_le_of_dvd (i := Pr.topVar) hc hne
  have h5 := degreeOf_eq_zero_of_notMem_supported (minor_mem_supported Pr) (k := Pr.topVar)
    (by simp)
  omega

/-- **The moved proper corner of a block is prime to the block's prime.** -/
theorem not_dvd_block_corner {n : ℕ} (P : Profile n) {s e : Fin n}
    (hb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e) {Q : Lambda} (hQ : Prime Q)
    (hdiv : Q ∣ Chain.win (jtFun P) (s + 1) s (e - s + 1)) :
    ¬ Q ∣ Chain.win (jtFun P) (s + 2) s (e - s) := by
  obtain ⟨Pr, hass, h1, h2⟩ := block_assoc P hb hQ hdiv
  rw [← h2]
  exact not_dvd_minor_of_dvd_schur Pr hQ hass.dvd

end SkewRibbonPeriod
