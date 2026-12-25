/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.AfterChange.MeasuredGenerators

/-!
# The measured divisor on the new component

`subsec:after-change` of `shields-2026-skew-existence-ayb.tex`: "For `δ > 0` take `l` to be the gcd
of `a` and both exponents of each nonzero positive pair at `u < a` with both complementary
positions unexcluded."  The divisibility of `a` by `l`, the grid and the generation of `l` follow
from this definition.

The inputs independent of `l` are `SmallSquareData` at `l = 1`, where its divisibility and grid
fields are empty.
-/

namespace SkewExistenceAyb.AfterChange

variable {K : Type*}

/-- Both exponents `N - i` and `i - δ + u` of each nonzero pair `z^u_i`, `0 < u < a`, with both
complementary positions unexcluded.  The leading cost is not counted. -/
def retainedExponents [Zero K] (N H δ P : ℤ) (a : ℕ) (Z : ℕ → ℤ → K) : Set ℤ :=
  {e | ∃ (u : ℕ) (i : ℤ), 0 < u ∧ u < a ∧ Z u i ≠ 0 ∧ ¬Excluded P H i ∧
    ¬Excluded P H (N + δ - u - i) ∧ (e = N - i ∨ e = i - δ + u)}

/-- The gcd of `a` and the retained exponents. -/
theorem exists_measured [Zero K] (N H δ P : ℤ) (a : ℕ) (Z : ℕ → ℤ → K) :
    ∃ l : ℕ, AddSubgroup.closure (insert (a : ℤ) (retainedExponents N H δ P a Z))
      = AddSubgroup.zmultiples (l : ℤ) := by
  obtain ⟨g, hg⟩ :=
    Int.subgroup_cyclic (AddSubgroup.closure (insert (a : ℤ) (retainedExponents N H δ P a Z)))
  refine ⟨g.natAbs, ?_⟩
  rw [hg, ← AddSubgroup.zmultiples_eq_closure, Int.zmultiples_natAbs]

namespace SmallSquareData

variable [Field K] {N H δ P h : ℤ} {a : ℕ} {W Z : ℕ → ℤ → K} {f : ℤ → K}

/-- The data at the measured divisor.  `carrier` is the support of the leading carrier on `a` at
unexcluded pairs. -/
theorem at_measured (D : SmallSquareData N H δ P 1 a W Z)
    (C : LeadingComponent δ P h a f (Z 0)) (haN : (a : ℤ) ∣ N) (hhP : h ∣ P)
    (carrier : ∀ i, Z 0 i ≠ 0 → ¬Excluded P H i → ¬Excluded P H (N + δ - i) → (a : ℤ) ∣ i)
    {l : ℕ}
    (hl : AddSubgroup.closure (insert (a : ℤ) (retainedExponents N H δ P a Z))
      = AddSubgroup.zmultiples (l : ℤ)) :
    0 < l ∧ (l : ℤ) ∣ (a : ℤ) ∧ SmallSquareData N H δ P l a W Z := by
  have mem : ∀ e ∈ insert (a : ℤ) (retainedExponents N H δ P a Z), (l : ℤ) ∣ e := fun e he =>
    Int.mem_zmultiples_iff.1 (hl ▸ AddSubgroup.subset_closure he)
  have la := mem _ (Set.mem_insert _ _)
  have l0 : 0 < l := by
    refine Nat.pos_of_ne_zero fun c => C.a_pos.ne' ?_
    rwa [c, Nat.cast_zero, zero_dvd_iff, Int.natCast_eq_zero] at la
  have lN := la.trans haN
  have lδ := la.trans C.a_dvd_δ
  refine ⟨l0, la, { D with
    l_pos := by exact_mod_cast l0
    l_dvd_P := la.trans (C.a_dvd_h.trans hhP)
    l_dvd_N := lN
    l_dvd_δ := lδ
    grid := fun u hu i ne hiu mate => ?_ }⟩
  rcases Nat.eq_zero_or_pos u with rfl | u0
  · rw [Nat.cast_zero, sub_zero] at mate
    have li := la.trans (carrier i ne hiu mate)
    rw [Nat.cast_zero, add_zero]
    exact ⟨lN.sub li, li.sub lδ⟩
  exact ⟨mem _ (Set.mem_insert_of_mem _ ⟨u, i, u0, hu, ne, hiu, mate, .inl rfl⟩),
    mem _ (Set.mem_insert_of_mem _ ⟨u, i, u0, hu, ne, hiu, mate, .inr rfl⟩)⟩

/-- A retained exponent is the shift of a counted pair: itself or its mirror. -/
theorem retained_subset {l : ℤ} (D : SmallSquareData N H δ P l a W Z) (haδ : (a : ℤ) ≤ δ) :
    retainedExponents N H δ P a Z ⊆ countedShifts N H δ P a Z := by
  rintro e ⟨u, i, _, hu, ne, hiu, mate, he⟩
  have mirror : N + δ - u - (N + δ - u - i) = i := by ring
  have ne' : Z u (N + δ - u - i) ≠ 0 := fun c => ne (by
    have := D.skewZ u i
    rwa [c, add_zero] at this)
  have s := D.shift_pos u i ne
  have s' := D.shift_pos u _ ne'
  rcases he with rfl | rfl
  · exact ⟨u, N + δ - u - i, hu, by omega, by omega, by omega, by omega, ne', mate,
      mirror.symm ▸ hiu, by ring⟩
  · exact ⟨u, i, hu, by omega, by omega, by omega, by omega, ne, hiu, mate, rfl⟩

/-- **`PositivePeriod` at the measured divisor** `l` of `subsec:after-change`, with `P' ∣ l` when
the no-failure grid at `P'` is supplied. -/
theorem positive_period_measured [CharZero K] (D : SmallSquareData N H δ P 1 a W Z)
    (C : LeadingComponent δ P h a f (Z 0)) (haN : (a : ℤ) ∣ N) (hhP : h ∣ P)
    (carrier : ∀ i, Z 0 i ≠ 0 → ¬Excluded P H i → ¬Excluded P H (N + δ - i) → (a : ℤ) ∣ i) :
    ∃ l : ℕ, 0 < l ∧ (l : ℤ) ∣ (a : ℤ) ∧
      AddSubgroup.closure (insert (a : ℤ) (retainedExponents N H δ P a Z))
        = AddSubgroup.zmultiples (l : ℤ) ∧
      SmallSquareData N H δ P l a W Z ∧ PositivePeriod N l W ∧
      ∀ P' : ℤ, P' ∣ (a : ℤ) →
        (∀ (u : ℕ) (i : ℤ), 0 < u → u < a → Z u i ≠ 0 → ¬Excluded P H i →
          ¬Excluded P H (N + δ - u - i) → P' ∣ N - i ∧ P' ∣ i - δ + u) → P' ∣ (l : ℤ) := by
  obtain ⟨l, hl⟩ := exists_measured N H δ P a Z
  obtain ⟨l0, la, Dl⟩ := D.at_measured C haN hhP carrier hl
  have lmem : (l : ℤ) ∈ AddSubgroup.closure
      (insert (a : ℤ) (retainedExponents N H δ P a Z)) :=
    hl ▸ AddSubgroup.mem_zmultiples _
  refine ⟨l, l0, la, hl, Dl, ?_, fun P' Pa grid => ?_⟩
  · exact Dl.positive_period_of_component C la
      (AddSubgroup.closure_mono (Set.insert_subset_insert (Dl.retained_subset C.a_le_δ)) lmem)
  refine Int.mem_zmultiples_iff.1 ((AddSubgroup.closure_le _).2 ?_ lmem)
  rintro e (rfl | ⟨u, i, u0, hu, ne, hiu, mate, rfl | rfl⟩)
  · exact Int.mem_zmultiples_iff.2 Pa
  · exact Int.mem_zmultiples_iff.2 (grid u i u0 hu ne hiu mate).1
  · exact Int.mem_zmultiples_iff.2 (grid u i u0 hu ne hiu mate).2

end SmallSquareData

end SkewExistenceAyb.AfterChange
