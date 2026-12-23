/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/VaryCount.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.VaryFlags
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A cut balances the two flag counts

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two actual caps» (`lem:smaller`): "The
initial proper head has a cut after `a` ... The two populations are therefore `a + 2`, `a`" and
`sec:clock`: "A cut before `i` balances the two counts below `i`".

For any matrix `X`, the number of positions `k ≤ a` where adjoining row `k` raises the rank of the
northeast rectangle (`¬ RowInPrev X k`) minus the number where adjoining column `k` does
(`¬ ColInNext X k`) is the rank of the rectangle `{rows ≤ a} × {cols > a}` (a telescoping sum of
rank increments).  `count_flags_eq`: if `X x y = 0` for `x ≤ a < y`, the two counts are equal.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open Matrix Finset SkewRestorationClock.Operators

variable {n : ℕ} {K : Type*} [Field K]

theorem rank_neLE_le_succ_lt (X : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    (neLE X i).rank ≤ (neLT X i).rank + 1 := by
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  let v : {b // i ≤ b} → K := (neLE X i).row ⟨i, le_rfl⟩
  have hle : Submodule.span K (Set.range (neLE X i).row) ≤
      Submodule.span K (Set.range (neLT X i).row) ⊔ Submodule.span K {v} := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    by_cases hai : a.1 = i
    · have : a = ⟨i, le_rfl⟩ := Subtype.ext hai
      subst this
      exact Submodule.mem_sup_right (Submodule.subset_span rfl)
    · exact Submodule.mem_sup_left
        (Submodule.subset_span ⟨⟨a.1, lt_of_le_of_ne a.2 hai⟩, rfl⟩)
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_add_le_finrank_add_finrank
    (Submodule.span K (Set.range (neLT X i).row)) (Submodule.span K {v})
  have h3 : Module.finrank K (Submodule.span K {v}) ≤ 1 := by
    have := finrank_span_le_card (R := K) ({v} : Set ({b // i ≤ b} → K))
    simpa using this
  omega

theorem rank_neLE_le_succ_gt (X : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    (neLE X i).rank ≤ (neLEgt X i).rank + 1 := by
  have := rank_neLE_le_succ_lt (antiT X) i.rev
  rwa [rank_neLT_antiT, rank_neLE_antiT] at this

theorem rank_neLEgt_le (X : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    (neLEgt X i).rank ≤ (neLE X i).rank := by
  have := rank_neLT_le (antiT X) i.rev
  rwa [rank_neLT_antiT, rank_neLE_antiT] at this

theorem rank_neLEgt_eq_neLT (X : Matrix (Fin n) (Fin n) K) (i j : Fin n) (hj : (j : ℕ) = i + 1) :
    (neLEgt X i).rank = (neLT X j).rank := by
  let e1 : {a // a < j} ≃ {a // a ≤ i} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun a => by
      show a < j ↔ a ≤ i
      rw [Fin.lt_def, Fin.le_def]; omega)
  let e2 : {b // j ≤ b} ≃ {b // i < b} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun b => by
      show j ≤ b ↔ i < b
      rw [Fin.lt_def, Fin.le_def]; omega)
  have : neLT X j = (neLEgt X i).submatrix e1 e2 := by
    ext a b; rfl
  rw [this, Matrix.rank_submatrix]

theorem rank_neLT_zero (X : Matrix (Fin n) (Fin n) K) (i : Fin n) (h : (i : ℕ) = 0) :
    (neLT X i).rank = 0 := by
  have := Matrix.rank_le_card_height (neLT X i)
  have hc : Fintype.card {a : Fin n // a < i} = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun a => by have := a.2; rw [Fin.lt_def] at this; omega⟩
  omega

theorem rank_neLT_cut (X : Matrix (Fin n) (Fin n) K) {a : ℕ} (j : Fin n) (hj : (j : ℕ) = a + 1)
    (hcut : ∀ x y : Fin n, (x : ℕ) ≤ a → a < (y : ℕ) → X x y = 0) : (neLT X j).rank = 0 := by
  have : neLT X j = 0 := by
    ext x y
    have h1 := x.2
    have h2 := y.2
    rw [Fin.lt_def] at h1
    rw [Fin.le_def] at h2
    exact hcut x.1 y.1 (by omega) (by omega)
  rw [this, Matrix.rank_zero]

open Classical in
/-- **A cut balances the two flag counts.** -/
theorem count_flags_eq (X : Matrix (Fin n) (Fin n) K) {a : ℕ} (ha : a + 1 < n)
    (hcut : ∀ x y : Fin n, (x : ℕ) ≤ a → a < (y : ℕ) → X x y = 0) :
    ((range (a + 1)).filter fun k => ∃ hk : k < n, ¬ RowInPrev X ⟨k, hk⟩).card =
      ((range (a + 1)).filter fun k => ∃ hk : k < n, ¬ ColInNext X ⟨k, hk⟩).card := by
  classical
  let rL : ℕ → ℕ := fun k => if h : k < n then (neLT X ⟨k, h⟩).rank else 0
  let rE : ℕ → ℕ := fun k => if h : k < n then (neLE X ⟨k, h⟩).rank else 0
  have hC : ∀ k ∈ range (a + 1),
      ((if ∃ hk : k < n, ¬ RowInPrev X ⟨k, hk⟩ then 1 else 0 : ℕ) : ℤ) = (rE k : ℤ) - rL k := by
    intro k hk
    have hk' : k < n := by have := mem_range.mp hk; omega
    have h1 := rank_lt_iff_not_rowInPrev X ⟨k, hk'⟩
    have h2 := rank_neLT_le X ⟨k, hk'⟩
    have h3 := rank_neLE_le_succ_lt X ⟨k, hk'⟩
    simp only [rE, rL, dif_pos hk']
    have : (∃ hk : k < n, ¬ RowInPrev X ⟨k, hk⟩) ↔ ¬ RowInPrev X ⟨k, hk'⟩ := ⟨fun ⟨_, h⟩ => h,
      fun h => ⟨hk', h⟩⟩
    by_cases hf : RowInPrev X ⟨k, hk'⟩
    · have : ¬ (∃ hk : k < n, ¬ RowInPrev X ⟨k, hk⟩) := fun ⟨_, h⟩ => h hf
      rw [if_neg this]
      have := not_lt.mp (fun hlt => (h1.mp hlt) hf)
      omega
    · rw [if_pos ⟨hk', hf⟩]
      have := h1.mpr hf
      omega
  have hI : ∀ k ∈ range (a + 1),
      ((if ∃ hk : k < n, ¬ ColInNext X ⟨k, hk⟩ then 1 else 0 : ℕ) : ℤ) =
        (rE k : ℤ) - rL (k + 1) := by
    intro k hk
    have hk' : k < n := by have := mem_range.mp hk; omega
    have hk1 : k + 1 < n := by have := mem_range.mp hk; omega
    have h1 := rank_lt_iff_not_colInNext X ⟨k, hk'⟩
    have h3 := rank_neLE_le_succ_gt X ⟨k, hk'⟩
    have e := rank_neLEgt_eq_neLT X ⟨k, hk'⟩ ⟨k + 1, hk1⟩ rfl
    have h4 := rank_neLEgt_le X ⟨k, hk'⟩
    simp only [rE, rL, dif_pos hk', dif_pos hk1]
    by_cases hf : ColInNext X ⟨k, hk'⟩
    · have : ¬ (∃ hk : k < n, ¬ ColInNext X ⟨k, hk⟩) := fun ⟨_, h⟩ => h hf
      rw [if_neg this]
      have := not_lt.mp (fun hlt => (h1.mp hlt) hf)
      omega
    · rw [if_pos ⟨hk', hf⟩]
      have := h1.mpr hf
      omega
  have hsumC := Finset.sum_congr rfl hC
  have hsumI := Finset.sum_congr rfl hI
  have e0 : rL 0 = 0 := by
    simp only [rL, dif_pos (show 0 < n by omega)]
    exact rank_neLT_zero X _ rfl
  have e1 : rL (a + 1) = 0 := by
    simp only [rL, dif_pos ha]
    exact rank_neLT_cut X ⟨a + 1, ha⟩ rfl hcut
  have tele : ∑ k ∈ range (a + 1), ((rL (k + 1) : ℤ) - rL k) = (rL (a + 1) : ℤ) - rL 0 :=
    Finset.sum_range_sub (fun k => (rL k : ℤ)) (a + 1)
  have key : ∑ k ∈ range (a + 1), ((rE k : ℤ) - rL k) =
      ∑ k ∈ range (a + 1), ((rE k : ℤ) - rL (k + 1)) := by
    have : ∀ k ∈ range (a + 1), ((rE k : ℤ) - rL k) =
        ((rE k : ℤ) - rL (k + 1)) + ((rL (k + 1) : ℤ) - rL k) := fun k _ => by ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, tele, e0, e1]
    simp
  rw [Finset.card_filter, Finset.card_filter]
  have hZ : ((∑ k ∈ range (a + 1), (if ∃ hk : k < n, ¬ RowInPrev X ⟨k, hk⟩ then 1 else 0 : ℕ) : ℕ) :
      ℤ) = ((∑ k ∈ range (a + 1),
        (if ∃ hk : k < n, ¬ ColInNext X ⟨k, hk⟩ then 1 else 0 : ℕ) : ℕ) : ℤ) := by
    rw [Nat.cast_sum, Nat.cast_sum, hsumC, hsumI, key]
  exact_mod_cast hZ

end SkewRestorationClock.Domino
