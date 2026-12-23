/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleLowKernel

/-!
# A Jacobi--Trudi determinant with square cuts is a product of low blocks

For two strictly decreasing position lists `ξ`, `ζ` and a finite set `G` of cut positions at each
of which the numbers of `ξ` and of `ζ` at or above the cut agree, the matrix `(h_{ξ_i - ζ_j})` is
block triangular for the number of cuts below a position, aligned by index.  If positions in a common
block of rows and columns differ by less than `p`, every diagonal block has only letters of index
below `p`, so the determinant lies in `lowKernel p`.
-/

open MvPolynomial Finset

namespace SkewRestorationBash

open CornerGluing

section Cuts

variable {n : ℕ}

/-- The positions of an antitone list at or above `g` form an initial segment. -/
theorem filter_le_antitone (f : Fin n → ℤ) (hf : Antitone f) (g : ℤ) (k : Fin n) :
    g ≤ f k ↔ k.val < (univ.filter fun i => g ≤ f i).card := by
  constructor
  · intro hi
    have hsub : (univ.filter fun j : Fin n => j ≤ k) ⊆ univ.filter fun j => g ≤ f j := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      exact hi.trans (hf hj)
    have hcard : (univ.filter fun j : Fin n => j ≤ k).card = k.val + 1 := by
      have : (univ.filter fun j : Fin n => j ≤ k) = Finset.Iic k := by ext j; simp
      rw [this, Fin.card_Iic]
    have := card_le_card hsub
    omega
  · intro hi
    by_contra hn
    have hsub : (univ.filter fun j => g ≤ f j) ⊆ univ.filter fun j : Fin n => j < k := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      by_contra hjk
      exact hn (hj.trans (hf (not_lt.mp hjk)))
    have hcard : (univ.filter fun j : Fin n => j < k).card = k.val := by
      have : (univ.filter fun j : Fin n => j < k) = Finset.Iio k := by ext j; simp
      rw [this, Fin.card_Iio]
    have := card_le_card hsub
    omega

/-- The number of cuts at or below a position. -/
def jtCutLabel (G : Finset ℤ) (x : ℤ) : ℕ := (G.filter fun g => g ≤ x).card

theorem jtCutLabel_mono (G : Finset ℤ) {x y : ℤ} (h : x ≤ y) : jtCutLabel G x ≤ jtCutLabel G y := by
  unfold jtCutLabel
  exact card_le_card fun g hg => by
    simp only [mem_filter] at hg ⊢
    exact ⟨hg.1, hg.2.trans h⟩

theorem jtCutLabel_lt (G : Finset ℤ) {x y : ℤ} (h : jtCutLabel G x < jtCutLabel G y) : x < y := by
  by_contra hn
  exact absurd (jtCutLabel_mono G (not_lt.mp hn)) (not_le.mpr h)

/-- Equal labels mean the same cuts lie below both positions. -/
theorem jtCutLabel_eq_iff (G : Finset ℤ) {x y : ℤ} (h : jtCutLabel G x = jtCutLabel G y) :
    ∀ g ∈ G, (g ≤ x ↔ g ≤ y) := by
  intro g hg
  rcases le_total x y with hxy | hxy
  · have hsub : (G.filter fun g => g ≤ x) ⊆ (G.filter fun g => g ≤ y) := fun g hg => by
      simp only [mem_filter] at hg ⊢; exact ⟨hg.1, hg.2.trans hxy⟩
    have heq := eq_of_subset_of_card_le hsub (by unfold jtCutLabel at h; omega)
    constructor
    · intro hgx
      exact hgx.trans hxy
    · intro hgy
      have : g ∈ G.filter fun g => g ≤ x := by rw [heq]; exact mem_filter.mpr ⟨hg, hgy⟩
      exact (mem_filter.mp this).2
  · have hsub : (G.filter fun g => g ≤ y) ⊆ (G.filter fun g => g ≤ x) := fun g hg => by
      simp only [mem_filter] at hg ⊢; exact ⟨hg.1, hg.2.trans hxy⟩
    have heq := eq_of_subset_of_card_le hsub (by unfold jtCutLabel at h; omega)
    constructor
    · intro hgx
      have : g ∈ G.filter fun g => g ≤ y := by rw [heq]; exact mem_filter.mpr ⟨hg, hgx⟩
      exact (mem_filter.mp this).2
    · intro hgy
      exact hgy.trans hxy

/-- **A Jacobi--Trudi determinant with square cuts lies in `lowKernel p`.** -/
theorem jt_det_mem_lowKernel (p : ℕ) (ξ ζ : Fin n → ℤ) (hξ : Antitone ξ) (hζ : Antitone ζ)
    (G : Finset ℤ)
    (hcount : ∀ g ∈ G, (univ.filter fun k => g ≤ ξ k).card = (univ.filter fun k => g ≤ ζ k).card)
    (hdiff : ∀ k l : Fin n, jtCutLabel G (ξ k) = jtCutLabel G (ζ l) → ξ k - ζ l < p) :
    (Matrix.of fun i j : Fin n => hh (ξ i - ζ j)).det ∈ lowKernel p := by
  have halign : ∀ k : Fin n, jtCutLabel G (ξ k) = jtCutLabel G (ζ k) := by
    intro k
    unfold jtCutLabel
    have : (G.filter fun g => g ≤ ξ k) = G.filter fun g => g ≤ ζ k := by
      ext g
      simp only [mem_filter]
      constructor
      · rintro ⟨hg, hgk⟩
        refine ⟨hg, ?_⟩
        have h1 := (filter_le_antitone ξ hξ g k).mp hgk
        rw [hcount g hg] at h1
        exact (filter_le_antitone ζ hζ g k).mpr h1
      · rintro ⟨hg, hgk⟩
        refine ⟨hg, ?_⟩
        have h1 := (filter_le_antitone ζ hζ g k).mp hgk
        rw [← hcount g hg] at h1
        exact (filter_le_antitone ξ hξ g k).mpr h1
    rw [this]
  refine det_mem_of_blockTriangular (lowKernel p) _
    (fun k : Fin n => OrderDual.toDual (jtCutLabel G (ξ k))) ?_ ?_
  · intro i j hij
    have h1 : jtCutLabel G (ξ i) < jtCutLabel G (ξ j) := hij
    rw [halign j] at h1
    have h2 := jtCutLabel_lt G h1
    simp only [Matrix.of_apply]
    rw [hh_of_neg (by omega)]
  · intro i j hij
    have h1 : jtCutLabel G (ξ i) = jtCutLabel G (ξ j) := by simpa using hij
    rw [halign j] at h1
    exact hh_mem_lowKernel (hdiff i j h1)

end Cuts

end SkewRestorationBash
