/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.Padding
import SkewExistenceAyb.Grids.ExactGridWitness
import SkewExistenceAyb.Grids.SlotCounts

/-!
# The hypotheses of the padding construction and of `eq:slot-ranks` are satisfiable

The two composites of span `9` form a nonliteral coequal pair with ratio on the `3`-grid; listing
every slot, they can be padded.  Conditional on three statements of the companion paper, through
the grid of that pair.
-/

namespace SkewExistenceAyb.Grids

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
open SkewExistenceAyb.Induction PowerSeries

/-- `exists_padded` applies to the span-`9` pair at `p = 3`. -/
theorem exists_padded_witness (hP : PitchStatement) (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) :
    ∃ (q : ℕ) (A B : Diagram), 3 < q ∧ cellSchur A = cellSchur B ∧ ¬IsTranslate A B ∧
      (CommonTemplate q A B → CommonTemplate 3 Witness.A Witness.B) := by
  have sA := Witness.span_A
  have grid : ∀ j ≤ span Witness.A, ¬3 ∣ j →
      coeff j (ratio Witness.isConnectedSkew_A Witness.isConnectedSkew_B) = 0 := by
    intro j _ h3
    by_contra c
    have j0 : 0 < j := Nat.pos_of_ne_zero fun z => h3 (z ▸ dvd_zero 3)
    exact h3 ((Witness.three_dvd_gridDivisor hP hfix hfaith).1.trans
      (gridDivisor_dvd j0 (by omega) c))
  obtain ⟨q, F, A, B, -, -, -, Fq, LF, -, -, -, -, -, co, ne, -, -, tmp⟩ :=
    exists_padded Witness.isConnectedSkew_A Witness.isConnectedSkew_B Witness.cellSchur_eq
      Witness.isNonrotationPair.not_same (p := 3) (by norm_num) grid
      [some (.X, 0), some (.Y, 0)] [some (.X, 1), some (.Y, 1), some (.X, 2), some (.Y, 2)]
      (by decide) (by decide)
      (fun x hx => by
        simp only [List.mem_cons, Option.some.injEq, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> simp)
      (fun x hx => by
        simp only [List.mem_cons, Option.some.injEq, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> simp [sA])
      (fun _ _ => 0)
      (fun l r hr h1 h2 => by
        interval_cases r <;> cases l <;> simp at h1 h2)
  exact ⟨q, A, B, by simp at LF; omega, co, ne, tmp⟩

/-- `slot_counts` applies to the span-`9` pair at `p = 3`. -/
theorem slot_counts_witness (hP : PitchStatement) (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) (l : Label) {r : ℕ} (hr : r < 3) :
    ∑ k ∈ Finset.range (span Witness.A + 1) with k % 3 = r, bit Witness.A l k
      = ∑ k ∈ Finset.range (span Witness.A + 1) with k % 3 = r, bit Witness.B l k := by
  refine slot_counts Witness.isConnectedSkew_A Witness.isConnectedSkew_B Witness.cellSchur_eq
    (by norm_num) (fun j _ h3 => ?_) l hr
  by_contra c
  have j0 : 0 < j := Nat.pos_of_ne_zero fun z => h3 (z ▸ dvd_zero 3)
  have := Witness.span_A
  exact h3 ((Witness.three_dvd_gridDivisor hP hfix hfaith).1.trans
    (gridDivisor_dvd j0 (by omega) c))

end SkewExistenceAyb.Grids
