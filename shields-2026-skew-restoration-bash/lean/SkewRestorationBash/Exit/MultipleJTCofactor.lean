/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleJTCuts
import SkewRestorationBash.Exit.StraightHeadJacobi

/-!
# A derivative near the top of a cut Jacobi--Trudi determinant has only low letters

Let `ξ`, `ζ` be the strictly decreasing row and column positions of a profile, top position `N`,
with a square cut at each position of a set `G` (one more row than column at or above each cut),
containing the cut `p` and the cut `N - p + 1`, and with a cut in every window of width `p`.  For a
letter `u > N - p` the partial derivative `∂_u` of the determinant is a sum of signed cofactors of
the entries equal to `h_u`.  Each such entry is a top row and a first-period column, and its
cofactor is a product of blocks all of whose letters have index below `p`.  So `∂_u` of the
determinant lies in `lowKernel p`.
-/

open MvPolynomial Finset

namespace SkewRestorationBash

open CornerGluing

section Cofactor

variable {n : ℕ}

/-- Removing one index from a filter removes it from the count. -/
theorem card_filter_succAbove (j : Fin (n + 1)) (P : Fin (n + 1) → Prop) [DecidablePred P] :
    (univ.filter fun k : Fin n => P (j.succAbove k)).card + (if P j then 1 else 0) =
      (univ.filter P).card := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succAbove _ j]
  ring

/-- The window condition on the surviving cuts. -/
theorem exists_surviving_cut (p : ℕ) (N : ℤ) (Gfull : Finset ℤ) (hp : (p : ℤ) ∈ Gfull)
    (hs : N - p + 1 ∈ Gfull) (hN : 2 * (p : ℤ) ≤ N + 1)
    (hspace : ∀ y : ℤ, 0 ≤ y → y + p ≤ N → ∃ g ∈ Gfull, y < g ∧ g ≤ y + p)
    (xb za : ℤ) (hza : za < p) (hxb : N - p + 1 ≤ xb) (hxbN : xb ≤ N) (hz0 : 0 ≤ za)
    (x y : ℤ) (hy : 0 ≤ y) (hxN : x ≤ N) (hxy : y + p ≤ x) :
    ∃ g ∈ Gfull, za < g ∧ g ≤ xb ∧ y < g ∧ g ≤ x := by
  by_cases h1 : y + p ≤ xb
  · by_cases h2 : za ≤ y
    · obtain ⟨g, hg, hg1, hg2⟩ := hspace y hy (by omega)
      exact ⟨g, hg, by omega, by omega, hg1, by omega⟩
    · exact ⟨p, hp, hza, by omega, by omega, by omega⟩
  · exact ⟨N - p + 1, hs, by omega, hxb, by omega, by omega⟩

/-- **A derivative near the top of a cut Jacobi--Trudi determinant has only low letters.** -/
theorem pderiv_jt_det_mem_lowKernel (p : ℕ) (u : ℕ+) (N : ℤ) (ξ ζ : Fin (n + 1) → ℤ)
    (hξ : Antitone ξ) (hζ : Antitone ζ) (hξN : ∀ k, ξ k ≤ N) (hζ0 : ∀ k, 0 ≤ ζ k)
    (hu : N - p < (u : ℤ))
    (Gfull : Finset ℤ) (hp : (p : ℤ) ∈ Gfull) (hs : N - p + 1 ∈ Gfull)
    (hN : 2 * (p : ℤ) ≤ N + 1)
    (hspace : ∀ y : ℤ, 0 ≤ y → y + p ≤ N → ∃ g ∈ Gfull, y < g ∧ g ≤ y + p)
    (hsq : ∀ g ∈ Gfull,
      (univ.filter fun k => g ≤ ξ k).card = (univ.filter fun k => g ≤ ζ k).card + 1) :
    pderiv u (Matrix.of fun i j : Fin (n + 1) => hh (ξ i - ζ j)).det ∈ lowKernel p := by
  set M := Matrix.of fun i j : Fin (n + 1) => hh (ξ i - ζ j) with hM
  rw [Matrix.derivation_det_eq_trace]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply]
  refine Subring.sum_mem _ fun i _ => Subring.sum_mem _ fun j _ => ?_
  by_cases hji : ξ j - ζ i = (u : ℤ)
  · have hder : pderiv u (M j i) = 1 := by
      simp only [hM, Matrix.of_apply]
      rw [pderiv_hh, if_pos (by exact_mod_cast hji)]
    rw [hder, mul_one, Matrix.adjugate_fin_succ_eq_det_submatrix]
    refine (lowKernel p).mul_mem ((lowKernel p).pow_mem ((lowKernel p).neg_mem
      (lowKernel p).one_mem) _) ?_
    have hζ0i := hζ0 i
    have hξj : N - p + 1 ≤ ξ j := by omega
    have hζi : ζ i < p := by have := hξN j; omega
    have hξ' : Antitone (fun k : Fin n => ξ (j.succAbove k)) :=
      hξ.comp_monotone (Fin.strictMono_succAbove j).monotone
    have hζ' : Antitone (fun k : Fin n => ζ (i.succAbove k)) :=
      hζ.comp_monotone (Fin.strictMono_succAbove i).monotone
    change (Matrix.of fun r c : Fin n => hh (ξ (j.succAbove r) - ζ (i.succAbove c))).det ∈
      lowKernel p
    refine jt_det_mem_lowKernel p (fun k => ξ (j.succAbove k)) (fun k => ζ (i.succAbove k)) hξ' hζ'
      (Gfull.filter fun g => ζ i < g ∧ g ≤ ξ j) ?_ ?_
    · intro g hg
      simp only [mem_filter] at hg
      obtain ⟨hgG, hg1, hg2⟩ := hg
      have h1 := card_filter_succAbove j (fun k => g ≤ ξ k)
      have h2 := card_filter_succAbove i (fun k => g ≤ ζ k)
      have h3 := hsq g hgG
      rw [if_pos hg2] at h1
      rw [if_neg (not_le.mpr hg1)] at h2
      omega
    · intro k l hkl
      by_contra hn
      have hxy : ζ (i.succAbove l) + p ≤ ξ (j.succAbove k) := by omega
      obtain ⟨g, hgG, h1, h2, h3, h4⟩ := exists_surviving_cut p N Gfull hp hs hN hspace (ξ j) (ζ i)
        hζi hξj (hξN j) (hζ0 i) (ξ (j.succAbove k)) (ζ (i.succAbove l)) (hζ0 _) (hξN _) hxy
      have hmem : g ∈ Gfull.filter fun g => ζ i < g ∧ g ≤ ξ j :=
        mem_filter.mpr ⟨hgG, h1, h2⟩
      have hlt : jtCutLabel (Gfull.filter fun g => ζ i < g ∧ g ≤ ξ j) (ζ (i.succAbove l)) <
          jtCutLabel (Gfull.filter fun g => ζ i < g ∧ g ≤ ξ j) (ξ (j.succAbove k)) := by
        unfold jtCutLabel
        apply card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨g, mem_filter.mpr ⟨hmem, h4⟩, fun hh => by
            have := (mem_filter.mp hh).2; omega⟩
        · intro g' hg'
          simp only [mem_filter] at hg' ⊢
          exact ⟨hg'.1, hg'.2.trans (by omega)⟩
      omega
  · have : pderiv u (M j i) = 0 := by
      simp only [hM, Matrix.of_apply]
      exact pderiv_hh_of_ne (by exact_mod_cast hji)
    rw [this, mul_zero]
    exact (lowKernel p).zero_mem

end Cofactor

end SkewRestorationBash
