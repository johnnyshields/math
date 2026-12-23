/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewParityWord.Criterion
import SkewParityWord.Layers

/-!
# Ordinarily equal sources give ordinarily equal states at each cut

Formalizes `shields-2026-skew-parity-word.tex`, «Run sizes and maximizing deletions»
(`sec:batches`), `prop:rank-cut`, the second sentence: ordinarily equal sources of common
`N, r` give ordinarily equal states at each cut `k`, by `thm:parity` in both directions.

Sorry-free.
-/

namespace SkewParityWord

open Finset

variable {N r : ℕ}

/-- Equal parity-word counts force equal layer sizes: the greedy blocks are determined by the
set of words of complete histories. -/
theorem FlagPair.card_layerStarts_eq_of_C_eq (F F' : FlagPair N r) (hC : ∀ w, F.C w = F'.C w)
    (k : ℕ) : (F.layerStarts (k + 1)).card = (F'.layerStarts (k + 1)).card := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hg : F.gamma k = F'.gamma k := by
      unfold FlagPair.gamma
      apply List.flatMap_congr
      intro a ha
      rw [ih a (List.mem_range.1 ha)]
    have h1 : ∀ G G' : FlagPair N r, (∀ w, G.C w = G'.C w) → G.gamma k = G'.gamma k →
        (G.layerStarts (k + 1)).card ≤ (G'.layerStarts (k + 1)).card := by
      intro G G' hGC hgg
      have hp := (G.greedy_block k).1
      rw [G.gamma_succ] at hp
      obtain ⟨w, hw⟩ := hp
      refine (G'.greedy_block k).2 _ ⟨w, ?_⟩
      rw [← hgg, ← hGC]
      exact hw
    exact le_antisymm (h1 F F' hC hg) (h1 F' F (fun w ↦ (hC w).symm) hg.symm)

theorem FlagPair.gamma_eq_of_C_eq (F F' : FlagPair N r) (hC : ∀ w, F.C w = F'.C w) (k : ℕ) :
    F.gamma k = F'.gamma k := by
  unfold FlagPair.gamma
  apply List.flatMap_congr
  intro a _
  rw [F.card_layerStarts_eq_of_C_eq F' hC a]

/-- The native row count of the state at the cut is `N - k + 1` minus an alternating sum of layer
sizes. -/
theorem FlagPair.cut_rows_eq (F : FlagPair N r) {k : ℕ} (hk : k ≤ N) {r₁ : ℕ}
    (G : FlagPair (N - k) r₁) (hG : G.target = F.cutTarget k) :
    (r₁ : ℤ) = ((N - k + 1 : ℕ) : ℤ) -
      ∑ j ∈ range (N + 1), (-1 : ℤ) ^ j * (F.layerStarts (j + 1 + k)).card := by
  classical
  have h1 : r₁ = ((range (N - k + 1)).filter fun i ↦ (F.disp i - k) % 2 = 0).card := by
    rw [G.card_eq_even_disp]
    exact congrArg Finset.card (Finset.filter_congr fun i hi ↦ by
      rw [F.disp_cut hk G hG i (by simpa [Nat.lt_succ_iff] using hi)])
  have h2 := Finset.card_filter_add_card_filter_not (s := range (N - k + 1))
    (fun i ↦ (F.disp i - k) % 2 = 0)
  rw [Finset.card_range] at h2
  have h3 : ((range (N - k + 1)).filter fun i ↦ ¬ (F.disp i - k) % 2 = 0) =
      (range (N + 1)).filter fun i ↦ (F.disp i - k) % 2 = 1 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, h⟩
      exact ⟨by omega, by omega⟩
    · rintro ⟨hi, h⟩
      have := F.disp_le (i := i) (by omega)
      exact ⟨by omega, by omega⟩
  have h4 := card_odd_eq_alt (range (N + 1)) (fun i ↦ F.disp i - k) (N + 1)
    (fun i hi ↦ by
      have := F.disp_le (i := i) (by simpa [Nat.lt_succ_iff] using hi)
      omega)
  have h5 : ∀ j, ((range (N + 1)).filter fun i ↦ j + 1 ≤ F.disp i - k) =
      F.layerStarts (j + 1 + k) := by
    intro j
    unfold FlagPair.layerStarts
    exact Finset.filter_congr fun i _ ↦ by omega
  simp only [h5] at h4
  rw [h3] at h2
  have h6 : (r₁ : ℤ) + ((range (N + 1)).filter fun i ↦ (F.disp i - k) % 2 = 1).card =
      ((N - k + 1 : ℕ) : ℤ) := by
    rw [h1]
    exact_mod_cast h2
  rw [h4] at h6
  linarith

/-- `prop:rank-cut`, second sentence: ordinarily equal sources of common `N, r` give ordinarily
equal states at each cut `k`.  The two states are weak flag pairs in the shortened frame with a
common native row count.

**Differs from the paper's route.**  The paper obtains the common native row count from the
bidegree of any feasible word; here it is read off the layer sizes by an alternating sum
(`FlagPair.cut_rows_eq`), which the equal characters share. -/
theorem FlagPair.cut_s_eq (F F' : FlagPair N r) (h : F.s = F'.s) {k : ℕ} (hk : k ≤ N) :
    ∃ (r₁ : ℕ) (G G' : FlagPair (N - k) r₁),
      G.target = F.cutTarget k ∧ G'.target = F'.cutTarget k ∧ G.s = G'.s := by
  have hC : ∀ w, F.C w = F'.C w := (parity_criterion F F').1 h
  obtain ⟨r₁, G, hG⟩ := F.cutTarget_weak k
  obtain ⟨r₂, G', hG'⟩ := F'.cutTarget_weak k
  have hlay := F.card_layerStarts_eq_of_C_eq F' hC
  have hr : r₁ = r₂ := by
    have e1 := F.cut_rows_eq hk G hG
    have e2 := F'.cut_rows_eq hk G' hG'
    have : ∑ j ∈ range (N + 1), (-1 : ℤ) ^ j * (F.layerStarts (j + 1 + k)).card =
        ∑ j ∈ range (N + 1), (-1 : ℤ) ^ j * (F'.layerStarts (j + 1 + k)).card := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show j + 1 + k = (j + k) + 1 by omega, hlay (j + k)]
    omega
  subst hr
  refine ⟨r₁, G, G', hG, hG', (parity_criterion G G').2 fun u ↦ ?_⟩
  have hg := F.gamma_eq_of_C_eq F' hC k
  have hprod : ∏ a ∈ range k, (F.layerStarts (a + 1)).card.factorial =
      ∏ a ∈ range k, (F'.layerStarts (a + 1)).card.factorial :=
    Finset.prod_congr rfl fun a _ ↦ by rw [hlay a]
  have e1 := F.rank_cut k (sigmaWord k u)
  have e2 := F'.rank_cut k (sigmaWord k u)
  rw [sigmaWord_sigmaWord] at e1 e2
  have e3 : F.C (F.gamma k ++ sigmaWord k u) = F'.C (F'.gamma k ++ sigmaWord k u) := by
    rw [hC, hg]
  rw [e1, e2, hprod] at e3
  have hpos : 0 < ∏ a ∈ range k, (F'.layerStarts (a + 1)).card.factorial :=
    Finset.prod_pos fun a _ ↦ Nat.factorial_pos _
  have := Nat.eq_of_mul_eq_mul_left hpos e3
  have hC1 : G.C u = histCount u (ground (N - k)) (F.cutTarget k) := by
    rw [FlagPair.C, hG]
  have hC2 : G'.C u = histCount u (ground (N - k)) (F'.cutTarget k) := by
    rw [FlagPair.C, hG']
  rw [hC1, hC2]
  exact this

end SkewParityWord
