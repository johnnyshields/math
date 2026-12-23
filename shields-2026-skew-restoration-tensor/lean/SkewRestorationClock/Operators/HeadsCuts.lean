/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsCuts.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.UpperWitnesses

/-!
# Cuts of a padded inverse and the multiplier of the initial head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, "A cut before `i` balances the two counts below `i`") and
`sec:ribbon-outer` (the heads).

`isCut_of_balanced`: if every selected column below `d` is paired with a row below `d` (the cut
before `d` of the paper), the padded inverse has no entry from an input at or after `d` to an
output before `d` (`IsCut`), by `Ribbon.L_eq_zero_of_lt`.  `unitU_blk_agree`: with a cut at `w + 1`,
the series `U = 1 - L H` of the whole board agrees through degree `w` with the series of the
initial head block.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix Finset SkewRestorationClock.Ribbon

variable {K : Type*} [Field K] {m : ℕ}

/-- **A cut at `d` of the selection gives a cut of the padded inverse.** -/
theorem isCut_of_balanced {H : K⟦X⟧} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m H) L C I) (e : C ≃ I) (d : ℕ)
    (hd : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < d → ((e c : Fin (m + 1)) : ℕ) < d) :
    IsCut L d := by
  intro k l hk hl
  unfold ext
  by_cases h : k < m + 1 ∧ l < m + 1
  · simp only [h, and_self, ↓reduceDIte]
    by_cases hkC : (⟨k, h.1⟩ : Fin (m + 1)) ∈ C
    · by_cases hlI : (⟨l, h.2⟩ : Fin (m + 1)) ∈ I
      · set b : C → ℕ := fun c => if ((c : Fin (m + 1)) : ℕ) < d then 0 else 1 with hb
        have hcut : ∀ c c', b c < b c' →
            ((e c : Fin (m + 1)) : ℕ) < (c' : Fin (m + 1)) := by
          intro c c' hbc
          have h1 : ((c : Fin (m + 1)) : ℕ) < d := by
            by_contra hh
            by_cases h2 : ((c' : Fin (m + 1)) : ℕ) < d <;> simp [hb, hh, h2] at hbc
          have h2 : ¬ ((c' : Fin (m + 1)) : ℕ) < d := by
            intro hh; simp [hb, h1, hh] at hbc
          have := hd c h1
          omega
        obtain ⟨c', hc'⟩ : ∃ c' : C, e c' = ⟨⟨l, h.2⟩, hlI⟩ := e.surjective _
        have hcl : ¬ ((c' : Fin (m + 1)) : ℕ) < d := by
          intro hh
          have := hd c' hh
          rw [hc'] at this
          simp at this; omega
        have := L_eq_zero_of_lt hL e b hcut ⟨_, hkC⟩ c' (by simp [hb, hk, hcl])
        rw [hc'] at this
        exact this
      · exact hL.col_eq_zero _ _ hlI
    · exact hL.row_eq_zero _ hkC _
  · simp only [h, ↓reduceDIte]

/-- The series `U` of the whole board agrees through degree `w` with that of the initial head. -/
theorem unitU_blk_agree {H : K⟦X⟧} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) {w : ℕ}
    (hw : w + 1 ≤ m + 1) (hc0 : IsCut L (w + 1)) :
    ∀ n ≤ w, coeff n (unitU m L H) = coeff n (unitU w (blk L 0 0 (w + 1)) H) := by
  intro n hn
  have hnm : n < m + 1 := by omega
  have hnw : n < w + 1 := by omega
  simp only [unitU, map_sub, coeff_ofVec_of_lt _ hnm, coeff_ofVec_of_lt _ hnw]
  congr 1
  simp only [Matrix.mulVec, dotProduct, coeffVec, blk, Matrix.of_apply]
  have e1 : ∑ l : Fin (m + 1), L ⟨n, hnm⟩ l * coeff (l : ℕ) H =
      ∑ l ∈ range (m + 1), ext L n l * coeff l H := by
    rw [← Fin.sum_univ_eq_sum_range (fun l => ext L n l * coeff l H) (m + 1)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show ext L n l = L ⟨n, hnm⟩ l from ext_fin L ⟨n, hnm⟩ l]
  have e2 : ∑ l : Fin (w + 1), ext L (0 + n) (0 + l) * coeff (l : ℕ) H =
      ∑ l ∈ range (w + 1), ext L n l * coeff l H := by
    rw [← Fin.sum_univ_eq_sum_range (fun l => ext L n l * coeff l H) (w + 1)]
    simp
  have e3 : ∑ l ∈ range (m + 1), ext L n l * coeff l H =
      ∑ l ∈ range (w + 1), ext L n l * coeff l H := by
    symm
    apply Finset.sum_subset
    · intro l hl; simp only [mem_range] at hl ⊢; omega
    · intro l _ hl
      simp only [mem_range, not_lt] at hl
      rw [hc0 n l (by omega) hl, zero_mul]
  rw [e1, e3, ← e2]

/-- **`lem:include` for the head blocks of a board with balanced cuts**: the cuts of the padded
inverse and the agreement of the multiplier are derived from the balance of the selection at the
window boundaries `w + 1`, `a`, `a + w + 1`; `U = 1 - L H` is the multiplier of the whole board. -/
theorem lem_include_balanced {H : K⟦X⟧} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m H) L C I) (e : C ≃ I)
    (h0 : (0 : Fin (m + 1)) ∉ C) {w a : ℕ} (hw : a + (w + 1) ≤ m + 1)
    (hd0 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < w + 1 → ((e c : Fin (m + 1)) : ℕ) < w + 1)
    (hd1 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < a → ((e c : Fin (m + 1)) : ℕ) < a)
    (hd2 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < a + (w + 1) →
      ((e c : Fin (m + 1)) : ℕ) < a + (w + 1))
    (hI : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ I) ⊆
      Finset.univ.filter fun j => winEmb a w hw j ∈ I)
    (hC : (Finset.univ.filter fun j => winEmb a w hw j ∈ C) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ C)) :
    blk (projOpOf L H (unitU m L H)) a a (w + 1) - blk (projOpOf L H (unitU m L H)) 0 0 (w + 1) =
      Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧))
        (blk (projOpOf L H (unitU m L H)) a a (w + 1) 0) :=
  lem_include_blocks hL h0 hw (isCut_of_balanced hL e a hd1)
    (isCut_of_balanced hL e _ hd2) (isCut_of_balanced hL e _ hd0) _
    (unitU_blk_agree L (by omega) (isCut_of_balanced hL e _ hd0)) hI hC

end SkewRestorationClock.Operators
