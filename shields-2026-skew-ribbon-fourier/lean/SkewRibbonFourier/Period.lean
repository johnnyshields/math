/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonFourier.Counting
import SkewRibbonCoarsenings.RibbonExpansion

/-!
# A least period smaller than the inner weight

Formalizes `shields-2026-skew-ribbon-fourier.tex`, Three-part coarsenings and a proper subgroup
(`sec:frequencies`, second pair of `ex:period`).  The reflected difference has least period five,
but the common bits at positions two and seven exclude that inner weight.  Sorry-free.
-/

namespace SkewRibbonFourier

open SkewRibbonCoarsenings Finset

/-- Three copies of the weight-15 ribbon in `ex:period`, with one outer cut at `j`. -/
def period45Cuts (j : ℕ) : Finset ℕ := compCuts 3 {j} 15 {1, 6, 7, 8, 11}

private lemma inner_cuts : IsCutSet 15 {1, 6, 7, 8, 11} := by unfold IsCutSet; decide

/-- The two cuts exchanged in `ex:period` are precisely the joins. -/
theorem period45_support_a (x : ZMod 45) :
    vFun 45 (period45Cuts 1) (period45Cuts 2) x ≠ 0 ↔ x.val ∈ ({15, 30} : Finset ℕ) := by
  revert x
  decide +kernel

/-- The common cuts at 7 and 8 in each copy cancel in the reflected difference. -/
theorem period45_b (x : ZMod 45) :
    uFun 45 (period45Cuts 1) (period45Cuts 2) x = ![0, 1, 0, 0, -1] ⟨x.val % 5, by omega⟩ := by
  revert x
  decide +kernel

/-- The profile of `ex:period` has least positive period five, not just a period dividing five. -/
theorem period45_least :
    IsLeast {q : ℕ | 0 < q ∧ IsPeriod (uFun 45 (period45Cuts 1) (period45Cuts 2)) q} 5 := by
  refine ⟨⟨by decide, ?_⟩, ?_⟩
  · simp only [IsPeriod, period45_b]
    decide +kernel
  · rintro q ⟨hq, hper⟩
    have h := hper 1
    rw [period45_b, period45_b] at h
    by_contra! hlt
    interval_cases q <;> revert h <;> decide +kernel

/-- The two weight-45 ribbons of `ex:period` are Schur-equal by outer reversal, but are
neither identical nor related by a half-turn. -/
theorem period45_schur :
    IsCutSet 45 (period45Cuts 1) ∧ IsCutSet 45 (period45Cuts 2) ∧
    ribbon 45 (period45Cuts 1) = ribbon 45 (period45Cuts 2) ∧
    period45Cuts 2 ≠ period45Cuts 1 ∧ period45Cuts 2 ≠ revCuts 45 (period45Cuts 1) := by
  have h₁ : IsCutSet 3 {1} := by unfold IsCutSet; decide
  have h₂ : IsCutSet 3 {2} := by unfold IsCutSet; decide
  have hF : IsCutSet 45 (period45Cuts 1) := compCuts_isCutSet (by decide) h₁ inner_cuts
  have hH : IsCutSet 45 (period45Cuts 2) := compCuts_isCutSet (by decide) h₂ inner_cuts
  refine ⟨hF, hH, (ribbon_eq_iff (by decide) hF hH).mpr ?_,
    (vFun_ne_zero_iff hF hH).mp ?_, (uFun_ne_zero_iff hF hH).mp ?_⟩
  · change G (3 * 15) (compCuts 3 {1} 15 _) = G (3 * 15) (compCuts 3 {2} 15 _)
    rw [← Psi_G 15 _ (by decide) inner_cuts 3 _ h₁, ← Psi_G 15 _ (by decide) inner_cuts 3 _ h₂,
      ← show revCuts 3 {1} = {2} by decide, G_revCuts 3 _ h₁]
  · exact fun h => (period45_support_a 15).mpr (by decide) (congrFun h 15)
  · intro h
    have he := congrFun h 1
    rw [period45_b] at he
    revert he
    decide +kernel

/-- For either outer cut in `ex:period`, the same residue modulo five carries different bits.
Thus no outer ribbon and no inner ribbon of weight five can give this product. -/
theorem period45_not_inner_five (j : ℕ) (A E : Finset ℕ) (hE : IsCutSet 5 E) :
    compCuts 9 A 5 E ≠ period45Cuts j := by
  have bit (i : ℕ) (hi : i < 45) (hd : ¬15 ∣ i) :
      i ∈ period45Cuts j ↔ i % 15 ∈ ({1, 6, 7, 8, 11} : Finset ℕ) :=
    mem_compCuts_of_not_dvd (m := 3) (A := {j}) (by decide) inner_cuts hd hi
  have h₂ : 2 ∉ period45Cuts j := mt (bit 2 (by decide) (by decide)).mp (by decide)
  have h₇ : 7 ∈ period45Cuts j := (bit 7 (by decide) (by decide)).mpr (by decide)
  intro he
  rw [← he] at h₂ h₇
  have atTwo := mem_compCuts_of_not_dvd (m := 9) (A := A) (x := 2) (by decide) hE
    (by decide) (by decide)
  have atSeven := mem_compCuts_of_not_dvd (m := 9) (A := A) (x := 7) (by decide) hE
    (by decide) (by decide)
  exact h₂ (atTwo.mpr (atSeven.mp h₇))

end SkewRibbonFourier
