/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.Periods.Erasure

/-!
# Erasing a residue class

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Erasing common flags»
(`rem:residue-erasure`, after `sc:componentwise-erasure`).

For `d ∣ g` each residue class modulo `d` among the starts `[0, M]` is a union of gap-zero components
(`residue_isGapZeroUnion`), so the erasure of the class gives a setting (`residue_erasure_setting`).
For any set `O` of positions, erasing the own common flags `X_D ∩ Y_D ∩ O` of a board changes the
bit pair `(1_{Y_D}, 1 - 1_{X_D})` at a position only from `(1,0)` to `(0,1)`, and only on `O`
(`erased_support_bits`); on `O` the new support sets are the intersection and the union of the old
ones (`erased_support_sets`).

The remaining sentences of the remark (the new common function differs from the old one; the
resulting positive support is not contained in the old one; nonrotation and order of the two
readings need not be preserved) are negative and informal; the first and the last are given by the
instances in `Periods/Witness.lean`.

Sorry-free.
-/

namespace SkewCoframeRigidity.Periods

open SkewCofactorIndependence SkewCoframeRigidity.Coframe SkewCoframeRigidity.Exchange

variable {n : ℕ} {S : Setting n} {E : Type*} [Field E] [CharZero E] (p : Point S E)

/-- The residue class `i` modulo `d` among the starts `[0, M]`. -/
def residueClass (M d i : ℕ) : Finset ℕ := (Finset.range (M + 1)).filter fun y => y % d = i

/-- For `d ∣ g`, every residue class modulo `d` is a union of gap-zero components. -/
theorem residue_isGapZeroUnion {d : ℕ} (hd : d ∣ p.sigma.gcd id) (i : ℕ) :
    IsGapZeroUnion p.sigma S.M (residueClass S.M d i) := by
  refine ⟨Finset.filter_subset _ _, fun y y' hy hy' h => ?_⟩
  have key : ∀ a b : ℕ, Relation.EqvGen (joinRel p.sigma S.M 0) a b → a % d = b % d := by
    intro a b hab
    induction hab with
    | rel x y h =>
      obtain ⟨-, -, j, hj, rfl⟩ := h
      obtain ⟨c, hc⟩ := hd.trans (Finset.gcd_dvd (f := id) hj)
      simp only [id] at hc
      rw [hc, Nat.add_mul_mod_self_left]
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  have hmod := key y y' (Quot.eqvGen_exact h)
  unfold residueClass
  simp only [Finset.mem_filter, Finset.mem_range]
  rw [hmod]
  exact ⟨fun ⟨_, h2⟩ => ⟨by omega, h2⟩, fun ⟨_, h2⟩ => ⟨by omega, h2⟩⟩

/-- The setting obtained by erasing a residue class modulo `d ∣ g`. -/
theorem residue_erasure_setting {d : ℕ} (hd : d ∣ p.sigma.gcd id) (i : ℕ) :
    ∃ (m : ℕ) (S' : Setting m), IsErasedOf S.A (residueClass S.M d i) S'.A ∧
      IsErasedOf S.B (residueClass S.M d i) S'.B :=
  exists_erased_setting p (residue_isGapZeroUnion p hd i)

/-- The bit pair `(1_{Y_E}(y), 1 - 1_{X_E}(y))` of a board at a position `y ∈ [0, M]`. -/
def bits {m : ℕ} (E : BetaDiagram (m + 1)) (M y : ℕ) : Bool × Bool :=
  (decide (y ∈ flagY E), decide (y ∈ Finset.range (M + 1) \ flagX E))

variable {p}

/-- For any set `O` of positions: on `O`, a position with bits `(1,0)` gets bits `(0,1)`; every
other position keeps its bits. -/
theorem erased_support_bits {D : BetaDiagram (n + 1)} (hD : S.IsMember D) {O : Finset ℕ} {m : ℕ}
    {D' : BetaDiagram (m + 1)} (hE : IsErasedOf D O D') {y : ℕ} (hy : y ≤ S.M) :
    (y ∈ O ∧ bits D S.M y = (true, false) → bits D' S.M y = (false, true)) ∧
      (¬ (y ∈ O ∧ bits D S.M y = (true, false)) → bits D' S.M y = bits D S.M y) := by
  have hX := erased_flagX hD hE
  have hY := erased_flagY hD hE
  have hyr : y ∈ Finset.range (S.M + 1) := Finset.mem_range.2 (by omega)
  unfold bits
  simp only [hX, hY, commonFlags, Finset.mem_sdiff, Finset.mem_inter, hyr, true_and, Prod.mk.injEq,
    decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_true_iff, Bool.decide_iff, not_and]
  by_cases ha : y ∈ flagX D <;> by_cases hb : y ∈ flagY D <;> by_cases ho : y ∈ O <;>
    simp [ha, hb, ho]

/-- The same statement in the paper's words, for any set `O`: on `O` the new support sets
`(Y', Z')` (`Z = [0, M] ∖ X`) are the intersection `Y ∩ Z` and the union `Y ∪ Z` of the old ones, and
off `O` they are unchanged. -/
theorem erased_support_sets {D : BetaDiagram (n + 1)} (hD : S.IsMember D) {O : Finset ℕ} {m : ℕ}
    {D' : BetaDiagram (m + 1)} (hE : IsErasedOf D O D') {y : ℕ} (hy : y ≤ S.M) :
    (y ∈ O →
      (y ∈ flagY D' ↔ y ∈ flagY D ∧ y ∈ Finset.range (S.M + 1) \ flagX D) ∧
      (y ∈ Finset.range (S.M + 1) \ flagX D' ↔
        y ∈ flagY D ∨ y ∈ Finset.range (S.M + 1) \ flagX D)) ∧
    (y ∉ O →
      (y ∈ flagY D' ↔ y ∈ flagY D) ∧
      (y ∈ Finset.range (S.M + 1) \ flagX D' ↔ y ∈ Finset.range (S.M + 1) \ flagX D)) := by
  have hX := erased_flagX hD hE
  have hY := erased_flagY hD hE
  have hyr : y ∈ Finset.range (S.M + 1) := Finset.mem_range.2 (by omega)
  simp only [hX, hY, commonFlags, Finset.mem_sdiff, Finset.mem_inter, hyr, true_and]
  by_cases ha : y ∈ flagX D <;> by_cases hb : y ∈ flagY D <;> by_cases ho : y ∈ O <;>
    simp [ha, hb, ho]

end SkewCoframeRigidity.Periods
