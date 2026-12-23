-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Core/InflatedChart.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Core/InflatedChart.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Core/InflatedChart.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Core.ClassTransport
import SkewClassInflation.InflateChart

/-!
# The inflated chart as a function of the original mark

Supports `prop:core-full` in `shields-2026-skew-ribbon-period.tex`, section "Strict descent and
actual realization" (`sec:descent`).

`inflMark ω` and `inflOuter ω A` are the marked inner and the outer of the inflated chart of
`SkewClassInflation.inflate_chart`: three alternatives by the width of `ω`.  The mark depends
on `ω` alone, so all mates in one full fiber carry the same inflated mark.  The outer is `A`
itself, except at width `q - 1` where it is `inflateCells A`.

`inflate_chart_pack` packages the conclusion of `inflate_chart` in this form.
`inflate_outer_function_eq` is the no-index-minus-one raising identity that keeps the whole
outer functions equal at width `q - 1`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewClassInflation SkewJacobiNegative

open scoped Classical in
/-- The marked inner of the inflated chart. -/
noncomputable def inflMark (ω : MarkedInner) : MarkedInner :=
  if ω.widthZ = 0 then ⟨inflateCells ω.E, {sw (inflateCells ω.E)}, ω.v, .a⟩
  else if ω.widthZ + 1 < ω.period then inflateMarked ω
  else emptyMarkH (inflateCells ω.W)

open scoped Classical in
/-- The outer of the inflated chart. -/
noncomputable def inflOuter (ω : MarkedInner) (A : Diagram) : Diagram :=
  if 0 < ω.widthZ ∧ ω.widthZ + 1 = ω.period then inflateCells A else A

theorem subset_inflateCells (D : Diagram) : D ⊆ inflateCells D := Finset.subset_union_left

theorem card_le_inflateCells (D : Diagram) : D.card ≤ (inflateCells D).card :=
  Finset.card_le_card (subset_inflateCells D)

theorem card_lt_inflateCells {D : Diagram} (hD : D.Nonempty) : D.card < (inflateCells D).card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.2 ⟨subset_inflateCells D, fun h => ?_⟩
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image D (fun y => y.2) hD
  have hmem : x + (0, 1) ∈ inflateCells D := by
    unfold inflateCells
    apply Finset.mem_union_right
    unfold SkewGluing.translate
    exact Finset.mem_image.2 ⟨x, hx, rfl⟩
  rw [← h] at hmem
  have := hmax _ hmem
  simp at this

theorem negOneCount_of_inflate_zeroFree {n : ℕ} {P : SkewClassInflation.Profile n}
    (hz : (Profile.inflate 1 P).ZeroFree) : P.negOneCount = 0 := by
  rw [Profile.negOneCount_eq_zero_iff]
  intro i j hij
  apply hz i j
  simp only [Profile.xi_inflate, Profile.zeta_inflate]
  omega

/-- The connected inflation chart of `inflate_chart`, with the mark and outer as functions of
`ω` and `A`. -/
theorem inflate_chart_pack {ω : MarkedInner} {A : Diagram} (hω : ω.IsLegal)
    (hA : IsConnectedSkew A) (hrow : ¬ SkewClassInflation.IsRowDiagram A) (hE2 : 2 ≤ ω.E.card)
    {n : ℕ} {P : SkewClassInflation.Profile n} {v : ℤ × ℤ}
    (hT : ω.compose A = translate v (profileCells P)) (hz : (Profile.inflate 1 P).ZeroFree) :
    (inflMark ω).IsLegal ∧ 2 ≤ (inflMark ω).E.card ∧ IsConnectedSkew (inflOuter ω A) ∧
      2 ≤ (inflOuter ω A).card ∧
      (inflMark ω).compose (inflOuter ω A) = inflateCells (ω.compose A) ∧
      ((0 < ω.widthZ ∧ ω.widthZ + 1 = ω.period) →
        ∀ (m : ℕ) (Q : SkewClassInflation.Profile m) (u : ℤ × ℤ),
          A = translate u (profileCells Q) → (Profile.inflate 1 Q).ZeroFree) := by
  obtain ⟨c1, c2, c3⟩ := InflateChart.inflate_chart hω hA hrow hE2 hT hz
  have hAc2 : 2 ≤ A.card := by
    by_contra hcon
    have hpos : 0 < A.card := Finset.card_pos.2 hA.2.1
    have h1 : A.card = 1 := by omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h1
    exact hrow ⟨x.1, fun y hy => by rw [hx] at hy; rw [Finset.mem_singleton.1 hy]⟩
  by_cases h0 : ω.widthZ = 0
  · obtain ⟨ω', l1, l2, l3, l4, l5, l6, l7, l8⟩ := c2 h0
    have e : inflMark ω = ω' := by
      unfold inflMark
      rw [if_pos h0]
      cases ω'
      simp only at l2 l3 l4 l5
      simp [l2, l3, l4, l5]
    have hne : ¬ (0 < ω.widthZ ∧ ω.widthZ + 1 = ω.period) := fun h => by omega
    have eo : inflOuter ω A = A := by unfold inflOuter; rw [if_neg hne]
    refine ⟨by rw [e]; exact l1, by rw [e, l2]; exact (hE2.trans (card_le_inflateCells _)), by rw [eo]; exact hA, by rw [eo]; exact hAc2, by rw [e, eo, l8], fun h => absurd h hne⟩
  · have hpos : 0 < ω.widthZ := by
      have := hω.2.2.1.1
      unfold MarkedInner.widthZ at this h0 ⊢; omega
    by_cases h1 : ω.widthZ + 1 < ω.period
    · obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := c1 hpos h1
      have e : inflMark ω = inflateMarked ω := by
        unfold inflMark; rw [if_neg h0, if_pos h1]
      have hne : ¬ (0 < ω.widthZ ∧ ω.widthZ + 1 = ω.period) := fun h => by omega
      have eo : inflOuter ω A = A := by unfold inflOuter; rw [if_neg hne]
      refine ⟨by rw [e]; exact k1, by rw [e]; exact hE2.trans (by rw [k5]; exact card_le_inflateCells _), by rw [eo]; exact hA, by rw [eo]; exact hAc2, by rw [e, eo, k8], fun h => absurd h hne⟩
    · have h2 : ω.widthZ + 1 = ω.period := by
        have := hω.2.2.1.2
        unfold MarkedInner.widthZ at *; omega
      obtain ⟨W, hWc, hωW, l1, l2, l3, l4⟩ := c3 hpos h2
      have e : inflMark ω = emptyMarkH (inflateCells W) := by
        unfold inflMark; rw [if_neg h0, if_neg h1]
        have : ω.W = W := by rw [hωW]; rfl
        rw [this]
      have ho : 0 < ω.widthZ ∧ ω.widthZ + 1 = ω.period := ⟨hpos, h2⟩
      have eo : inflOuter ω A = inflateCells A := by unfold inflOuter; rw [if_pos ho]
      have hWne : W.Nonempty := hWc.2.1
      refine ⟨by rw [e]; exact l1, ?_, by rw [eo]; exact isConnectedSkew_inflateCells hA, by rw [eo]; exact hAc2.trans (card_le_inflateCells _), by rw [e, eo]; exact l3.symm, fun _ => l4⟩
      rw [e]
      change 2 ≤ (inflateCells W).card
      have := card_lt_inflateCells hWne
      have := Finset.card_pos.2 hWne
      omega

/-- The whole outer functions agree after the raising identity: two Schur-equal connected
diagrams whose inflations are zero-free have Schur-equal cell inflations. -/
theorem inflate_outer_function_eq {A C : Diagram} (hA : IsConnectedSkew A) (hC : IsConnectedSkew C)
    (hAC : cellSchur A = cellSchur C)
    (hzA : ∀ (m : ℕ) (Q : SkewClassInflation.Profile m) (u : ℤ × ℤ),
      A = translate u (profileCells Q) → (Profile.inflate 1 Q).ZeroFree)
    (hzC : ∀ (m : ℕ) (Q : SkewClassInflation.Profile m) (u : ℤ × ℤ),
      C = translate u (profileCells Q) → (Profile.inflate 1 Q).ZeroFree) :
    cellSchur (inflateCells A) = cellSchur (inflateCells C) := by
  obtain ⟨m, QA, u, hu⟩ := exists_profile_cells hA
  obtain ⟨m', QC, u', hu'⟩ := exists_profile_cells hC
  have hSA : profileSchur QA = cellSchur A := by rw [hu, cellSchur_profileCells]
  have hSC : profileSchur QC = cellSchur C := by rw [hu', cellSchur_profileCells]
  have hrows : m = m' := by
    have := numRows_eq_of_cellSchur_eq hA hC hAC
    rw [hu, hu'] at this
    unfold profileCells at this
    rw [numRows_translate_cells, numRows_translate_cells] at this
    omega
  subst hrows
  have e : ∀ (Q : SkewClassInflation.Profile m) (w : ℤ × ℤ),
      cellSchur (inflateCells (translate w (profileCells Q))) = profileSchur (Profile.inflate 1 Q) := by
    intro Q w
    rw [inflateCells_translate, inflateCells_profileCells, cellSchur_profileCells]
  rw [hu, hu', e, e]
  exact Profile.profileSchur_inflate_one_eq (negOneCount_of_inflate_zeroFree (hzA m QA u hu))
    (negOneCount_of_inflate_zeroFree (hzC m QC u' hu')) (hSA.trans (hAC.trans hSC.symm))

end SkewRibbonPeriod
