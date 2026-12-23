/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleBoardWeight

/-!
# The weight of the head board determinant

A head board has strictly increasing natural row positions `r` and column positions `c` of equal
count.  Every nonzero Leibniz term pairs each row with a distinct column no larger than it, so it
is a bijection of the position sets with `σ x ≤ x`.  When the terminal rows (positions at least
`j p`) have residue below the overlap offset, there is one more terminal row than terminal column,
and the coarse sums differ by `j`, the weight count of `permutation_weight_le` bounds every term,
hence the determinant, by `j - 1`.
-/

namespace SkewRestorationBash

namespace PeriodBand

open MvPolynomial

theorem head_board_det_weight_le {σ K : Type*} [CommRing K] {w' : σ → ℕ} {M p w j : ℕ}
    (hp : 0 < p) (hw : w < p) (r c : Fin M → ℕ) (hr : StrictMono r) (hc : StrictMono c)
    (E : ℤ → MvPolynomial σ K) (hneg : ∀ d < 0, E d = 0)
    (hE : ∀ x y : ℕ, y ≤ x → WDeg.LE w' (entryWeight p w x y) (E ((x : ℤ) - y)))
    (hres : ∀ i, j * p ≤ r i → r i % p < w)
    (hcard : (Finset.univ.filter fun i => j * p ≤ r i).card =
      (Finset.univ.filter fun i => j * p ≤ c i).card + 1)
    (hsum : ∑ i, r i / p = ∑ i, c i / p + j) :
    WDeg.LE w' (j - 1) (Matrix.of fun i k => E ((r i : ℤ) - c k)).det := by
  classical
  refine WDeg.det_le _ (fun i k => entryWeight p w (r i) (c k)) (j - 1) (fun i k => ?_) ?_
  · by_cases hle : c k ≤ r i
    · exact hE _ _ hle
    · have : E ((r i : ℤ) - c k) = 0 := hneg _ (by omega)
      simp only [Matrix.of_apply, this]
      exact WDeg.zero
  · intro π hπ
    have hle : ∀ i, c i ≤ r (π i) := by
      intro i
      by_contra hlt
      apply hπ i
      simp only [Matrix.of_apply]
      exact hneg _ (by omega)
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM
      simp
    haveI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    let X : Finset ℕ := Finset.univ.image r
    let Y : Finset ℕ := Finset.univ.image c
    let τ : ℕ → ℕ := fun x => c (π.symm (Function.invFun r x))
    have hτ : ∀ l, τ (r l) = c (π.symm l) := by
      intro l
      simp only [τ, Function.leftInverse_invFun hr.injective l]
    have hbij : Set.BijOn τ ↑X ↑Y := by
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hx
        rw [hτ]
        exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
      · intro x hx x' hx' hxx
        obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨l', -, rfl⟩ := Finset.mem_image.mp hx'
        rw [hτ, hτ] at hxx
        have := π.symm.injective (hc.injective hxx)
        rw [this]
      · intro y hy
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
        refine ⟨r (π i), Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩
        rw [hτ]
        simp
    have hτle : ∀ x ∈ X, τ x ≤ x := by
      intro x hx
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hx
      rw [hτ]
      have := hle (π.symm l)
      simpa using this
    have hsumX : ∑ x ∈ X, x / p = ∑ i, r i / p :=
      Finset.sum_image (fun a _ b _ h => hr.injective h)
    have hsumY : ∑ y ∈ Y, y / p = ∑ i, c i / p :=
      Finset.sum_image (fun a _ b _ h => hc.injective h)
    have hcX : (X.filter (j * p ≤ ·)).card = (Finset.univ.filter fun i => j * p ≤ r i).card := by
      rw [Finset.filter_image, Finset.card_image_of_injective _ hr.injective]
    have hcY : (Y.filter (j * p ≤ ·)).card = (Finset.univ.filter fun i => j * p ≤ c i).card := by
      rw [Finset.filter_image, Finset.card_image_of_injective _ hc.injective]
    have hres' : ∀ x ∈ X, j * p ≤ x → x % p < w := by
      intro x hx hjx
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hx
      exact hres l hjx
    have key := permutation_weight_le hp hw hbij hτle hres' (by rw [hcX, hcY]; exact hcard)
      (by rw [hsumX, hsumY]; exact hsum)
    have hX : ∑ x ∈ X, entryWeight p w x (τ x) = ∑ l, entryWeight p w (r l) (c (π.symm l)) := by
      rw [Finset.sum_image (fun a _ b _ h => hr.injective h)]
      exact Finset.sum_congr rfl fun l _ => by rw [hτ]
    rw [hX, ← Equiv.sum_comp π (fun l => entryWeight p w (r l) (c (π.symm l)))] at key
    simp only [Equiv.symm_apply_apply] at key
    omega

end PeriodBand

end SkewRestorationBash
