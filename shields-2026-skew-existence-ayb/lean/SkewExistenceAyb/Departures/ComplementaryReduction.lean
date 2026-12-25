/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Departures.MixedInsertion
import SkewExistenceAyb.Induction.Losses

/-!
# What remains of `eq:complementary-test`

`complementary_test_of_cellSchur_eq` is one direction.  The other follows from two statements
named here:

* `VacancyTest`: the vacancy test on a connected diagram whose supports may overlap (proved as
  `vacancyTest` in `VacancyTest.lean`);
* `VacancyTransfer`: the test on `E` gives the test on `D = E + Y_+` (**not proved**).

`complementaryTest_of` assembles `ComplementaryTest` from them.
-/

namespace SkewExistenceAyb

open Finset Matrix SkewGluing
open PowerSeries (coeff)

/-- The quadratic value `v[a] (Mv)_a` of a connected diagram at the position `a`. -/
noncomputable def vacancyValue {D : Diagram} (hD : IsConnectedSkew D) (N : ℕ)
    (a : Fin (N + 1)) : HField :=
  coeff a.val (signal hD N)
    * (antiBoard N (reflectedRatio hD) *ᵥ fun k => coeff k.val (signal hD N)) a

/-- **The vacancy test** on any connected diagram: at two vacancies with equal quadratic values
the two single scalars give the same skew Schur function. -/
def VacancyTest : Prop :=
  ∀ (D : Diagram) (hD : IsConnectedSkew D) (N : ℕ), span D = N → 0 < N →
    ∀ a b : Fin (N + 1), a.val ∉ boundaryY D → a.val ∉ boundaryX D → b.val ∉ boundaryY D →
      b.val ∉ boundaryX D → a ≠ b → vacancyValue hD N a = vacancyValue hD N b →
      cellSchur (installed D {a.val}) = cellSchur (installed D {b.val})

/-- **The transfer of the test** from the symmetric word `E` to `D = E + Y_+`. -/
def VacancyTransfer : Prop :=
  ∀ (E : Diagram) (N : ℕ) (S : Finset (Fin (N + 1))) (Y : Fin (N + 1) → ℤ) (j : Fin (N + 1))
    (h : ComplementarySetting E N S Y j) (y : PowerSeries HField),
    IsMotion h.conn N (signAt S Y) y →
      coeff j.val (signal h.conn N) * coeff j.rev.val (signal h.conn N * y)
        = coeff j.rev.val (signal h.conn N) * coeff j.val (signal h.conn N * y) →
      ∀ hD : IsConnectedSkew (installed E (level S Y 1)),
        vacancyValue hD N j = vacancyValue hD N j.rev

/-- Installing `C` and then `C'` is installing their union. -/
theorem cellSchur_installed_installed {E : Diagram} (hE : IsConnectedSkew E) {C C' : Finset ℕ}
    (hC : Neutral E C) (hC' : Neutral (installed E C) C') (hU : Neutral E (C ∪ C')) :
    cellSchur (installed (installed E C) C') = cellSchur (installed E (C ∪ C')) := by
  have h1 := isConnectedSkew_installed hE hC
  have h2 := isConnectedSkew_installed h1 hC'
  have h3 := isConnectedSkew_installed hE hU
  obtain ⟨v, hv⟩ := Induction.eq_translate_of_boundary h3 h2
    (by rw [span_installed hE hU, span_installed h1 hC', span_installed hE hC])
    (by
      ext k
      rw [mem_boundaryX_installed hE hU, mem_boundaryX_installed h1 hC',
        mem_boundaryX_installed hE hC, mem_union, or_assoc])
    (by
      ext k
      rw [mem_boundaryY_installed hE hU, mem_boundaryY_installed h1 hC',
        mem_boundaryY_installed hE hC, mem_union, or_assoc])
  rw [hv, cellSchur_translate]

/-- **`eq:complementary-test`, conditional** on `VacancyTest` and `VacancyTransfer`. -/
theorem complementaryTest_of (hv : VacancyTest) (ht : VacancyTransfer) : ComplementaryTest := by
  intro E N S Y j h y hy
  refine ⟨fun test => ?_, complementary_test_of_cellSchur_eq h y hy⟩
  have rv : j.rev.val = N - j.val := by rw [Fin.val_rev]; omega
  have hj : j.val ≤ N := Nat.lt_succ_iff.1 j.isLt
  have nK : Neutral E (level S Y 1) := neutral_level h.span_eq h.neutral Y 1
  have hD := isConnectedSkew_installed h.conn nK
  have jr : j.rev.val ∉ boundaryY E ∧ j.rev.val ∉ boundaryX E := by
    obtain ⟨hY, hX⟩ := (h.neutral j).1 h.mem
    refine ⟨fun q => hX ?_, fun q => hY ?_⟩
    · rw [rv] at q
      exact (h.symm _ hj).2 q
    · rw [rv] at q
      have := (h.symm _ (Nat.sub_le N j.val)).1 q
      rwa [Nat.sub_sub_self hj] at this
  have jout : j.val ∉ level S Y 1 := by
    intro c
    obtain ⟨k, -, e1, e2⟩ := mem_level.1 c
    rw [Fin.ext e2, h.outside] at e1
    exact zero_ne_one e1
  have rout : j.rev.val ∉ level S Y 1 := by
    intro c
    obtain ⟨k, -, e1, e2⟩ := mem_level.1 c
    rw [Fin.ext e2, h.odd, h.outside, neg_zero] at e1
    exact zero_ne_one e1
  -- a position neutral in `E` outside `Y_+` is a vacancy of `D`
  have vac : ∀ v : Fin (N + 1), v.val ∉ boundaryY E → v.val ∉ boundaryX E →
      v.val ∉ level S Y 1 →
      v.val ∉ boundaryY (installed E (level S Y 1))
        ∧ v.val ∉ boundaryX (installed E (level S Y 1)) := by
    intro v hY hX hK
    rw [mem_boundaryY_installed h.conn nK, mem_boundaryX_installed h.conn nK]
    exact ⟨not_or.2 ⟨hY, hK⟩, not_or.2 ⟨hX, hK⟩⟩
  have one : ∀ v : Fin (N + 1), v.val ∉ boundaryY E → v.val ∉ boundaryX E →
      v.val ∉ level S Y 1 → cellSchur (installed (installed E (level S Y 1)) {v.val})
        = cellSchur (installed E (insert v.val (level S Y 1))) := by
    intro v hY hX hK
    have hle : v.val ≤ span E := by have := v.isLt; have := h.span_eq; omega
    have nC' : Neutral (installed E (level S Y 1)) {v.val} := by
      intro k hk
      rw [mem_singleton.1 hk]
      exact ⟨(span_installed h.conn nK).symm ▸ hle, vac v hY hX hK⟩
    have nU : Neutral E (level S Y 1 ∪ {v.val}) := by
      intro k hk
      rcases mem_union.1 hk with hk | hk
      · exact nK k hk
      · rw [mem_singleton.1 hk]
        exact ⟨hle, hY, hX⟩
    rw [cellSchur_installed_installed h.conn nK nC' nU, union_comm, ← insert_eq]
  obtain ⟨jY, jX⟩ := (h.neutral j).1 h.mem
  obtain ⟨v1, v2⟩ := vac j jY jX jout
  obtain ⟨v3, v4⟩ := vac j.rev jr.1 jr.2 rout
  have eq := hv _ hD N ((span_installed h.conn nK).trans h.span_eq) h.pos j j.rev v1 v2 v3 v4
    h.distinct (ht E N S Y j h y hy test hD)
  rwa [one j jY jX jout, one j.rev jr.1 jr.2 rout] at eq

end SkewExistenceAyb
