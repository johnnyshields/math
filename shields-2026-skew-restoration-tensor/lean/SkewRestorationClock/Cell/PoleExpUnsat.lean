/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/PoleExpUnsat.lean (dependency closure of the cell admission)
import SkewRestorationClock.Operators.UniqueEndPoles
import SkewRestorationClock.Operators.UniqueEndChange
import SkewRestorationClock.Cell.FirstHeadAssembly
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-!
# The start counts over every `PoleExp` of `firstHeadBetween_single` are unsatisfiable

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`).

`firstHeadBetween_single` asks `hPc : ∀ E : PoleExp, E.b = d → HP.start E.s c = 1`, over every
`PoleExp` of pole coordinate `d`.  A `PoleExp` exists for each linear form `s = h_b - t`
(`poleExp`), and two of them with `t = 0, 1` are not associate, while at most one color starts at a
given column of a head (`colorStart_unique`).  So `hPc` is contradictory for every head
(`not_all_start`), and `firstHeadBetween_single` is vacuous as stated: the count hypotheses must be
restricted to the colors that occur.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Operators MvPolynomial

/-- A `PoleExp` of pole coordinate `b` and color `h_b - t`. -/
noncomputable def poleExp (b : ℕ+) (t : ℚ) : PoleExp :=
  let s : Lambda := X b - C t
  have hs : LinForm b s 1 (-C t) :=
    { eq := by simp [s]; ring
      ne := one_ne_zero
      fa := by simp
      fR := by simp
      lea := by simp
      le := by
        intro k hk
        have h1 := MvPolynomial.vars_sub_subset (X b : Lambda) (q := (C t : Lambda)) hk
        simp only [Finset.mem_union, MvPolynomial.vars_X, MvPolynomial.vars_C, Finset.mem_singleton,
          Finset.notMem_empty, or_false] at h1
        exact h1.le }
  have hirr : Irreducible s := by
    have hcoef : s.coeff (Finsupp.single b 1) = 1 := by
      have hne : (0 : ℕ+ →₀ ℕ) ≠ Finsupp.single b 1 :=
        (Finsupp.single_ne_zero.mpr one_ne_zero).symm
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_C, ite_eq_right_iff.mpr (fun h => absurd h hne)]
      simp
    have hdeg : s.totalDegree = 1 := by
      apply le_antisymm
      · calc s.totalDegree ≤ max (X b : Lambda).totalDegree (C t : Lambda).totalDegree :=
            MvPolynomial.totalDegree_sub _ _
          _ ≤ 1 := by simp
      · have hmem : Finsupp.single b 1 ∈ s.support := by
          rw [MvPolynomial.mem_support_iff, hcoef]; exact one_ne_zero
        have := MvPolynomial.le_totalDegree hmem
        simpa using this
    exact MvPolynomial.irreducible_of_totalDegree_eq_one hdeg (fun x hx => by
      have := hx (Finsupp.single b 1)
      rw [hcoef] at this
      exact isUnit_of_dvd_one this)
  { b := b, s := s, a₀ := 1, R₀ := -C t, hs := hs, hirr := hirr
    ι := (exists_expansion_hom (F := LambdaField) b (expPoint 1 (-C t))).choose
    hι := (exists_expansion_hom (F := LambdaField) b (expPoint 1 (-C t))).choose_spec }

theorem poleExp_b (b : ℕ+) (t : ℚ) : (poleExp b t).b = b := rfl

theorem poleExp_s (b : ℕ+) (t : ℚ) : (poleExp b t).s = X b - C t := rfl

/-- The colors `h_b` and `h_b - 1` are not associate. -/
theorem not_associated_poleExp (b : ℕ+) : ¬ Associated (poleExp b 0).s (poleExp b 1).s := by
  rintro ⟨u, hu⟩
  have := congrArg (MvPolynomial.eval (fun _ : ℕ+ => (0 : ℚ))) hu
  simp [poleExp_s] at this

/-- **At most one color starts at a given column of a head.** -/
theorem colorStart_unique {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I} {s s' : Lambda} {x : ℕ}
    (h : ColorStart e s x) (h' : ColorStart e s' x) : Associated s s' := by
  obtain ⟨k, P, hA, hx⟩ := h
  obtain ⟨k', P', hA', hx'⟩ := h'
  have hc : (P.openC : C) = (P'.openC : C) := Subtype.ext (Fin.ext (hx.trans hx'.symm))
  have h1 : compIdx e (P.openC : C) = k := (P.φ 0).2
  have h2 : compIdx e (P'.openC : C) = k' := (P'.φ 0).2
  have hk : k = k' := by rw [← h1, ← h2, hc]
  subst hk
  exact hA.trans hA'.symm

theorem start_eq_one_iff {w : ℕ} (h : HeadBoard w) (s : Lambda) (x : ℕ) :
    h.start s x = 1 ↔ ColorStart h.e s x := by
  classical
  unfold HeadBoard.start
  by_cases hc : ColorStart h.e s x <;> simp [hc]

/-- **No head has a start of every color of a given pole coordinate at a given column.** -/
theorem not_all_start {w : ℕ} (h : HeadBoard w) (b : ℕ+) (x : ℕ) :
    ¬ ∀ E : PoleExp, E.b = b → h.start E.s x = 1 := by
  intro H
  have h0 := (start_eq_one_iff h _ x).mp (H (poleExp b 0) rfl)
  have h1 := (start_eq_one_iff h _ x).mp (H (poleExp b 1) rfl)
  exact not_associated_poleExp b (colorStart_unique h0 h1)

/-- **The hypothesis `hPc` of `firstHeadBetween_single` is contradictory** for every head and every
`d > 0`. -/
theorem hPc_unsat {w : ℕ} (HP : HeadBoard w) (d c : ℕ) (hd : 0 < d) :
    ¬ ∀ E : PoleExp, (E.b : ℕ) = d → HP.start E.s c = 1 := by
  intro H
  exact not_all_start HP ⟨d, hd⟩ c (fun E hE => H E (by simpa using congrArg PNat.val hE))

end SkewRestorationClock.Cell
