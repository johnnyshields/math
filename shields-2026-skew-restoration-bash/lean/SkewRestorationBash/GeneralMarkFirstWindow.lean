/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PeriodicModule
import Shields.LinearAlgebra.Matrix.ToeplitzLower

/-!
# The first-window matrix of a profile with a cut at the period is invertible

If the proper rows and columns of a profile have a square cut at the period `p`, the rows and columns
below `p` form a square block of the raw matrix, and the raw matrix is lower triangular, so that block
has the leading block of the inverse as a right inverse.  The periodic module therefore has
`Invertible' I C raw` for the lists `I`, `C` of the rows and columns below `p`.
-/

open scoped Matrix
open Finset

namespace SkewRestorationBash

open PeriodicModule

/-- **The first-window block is invertible.**  The proper rows `rows` and proper columns `cols` of a
profile in the ambient window `Fin (d + 1)` have a square cut at `p`, the raw matrix of the profile has
the inverse `B`, and `I₀`, `C₀` are the positions of the rows and of the columns below `p`.  Then every
right-hand side on `I₀` has a unique solution supported on `C₀`. -/
theorem invertible'_of_cut_profile {K : Type*} [Field K] (raw : ℕ → K) {n d p : ℕ}
    (rows cols : Fin n ↪ Fin (d + 1)) (B : Matrix (Fin n) (Fin n) K)
    (hAB : (Shields.toeplitzLower raw (d + 1)).submatrix rows cols * B = 1)
    (hcut : ∀ i, (rows i).val < p ↔ (cols i).val < p) (I₀ C₀ : Finset ℕ)
    (hI : ∀ i, i ∈ I₀ ↔ ∃ j, (rows j).val = i ∧ i < p)
    (hC : ∀ c, c ∈ C₀ ↔ ∃ j, (cols j).val = c ∧ c < p) :
    Invertible' I₀ C₀ raw := by
  classical
  let J := {i : Fin n // (rows i).val < p}
  let r : J → ℕ := fun j => (rows j.1).val
  let s : J → ℕ := fun j => (cols j.1).val
  have hr : Function.Injective r := fun a b h =>
    Subtype.ext (rows.injective (Fin.ext h))
  have hs : Function.Injective s := fun a b h =>
    Subtype.ext (cols.injective (Fin.ext h))
  let A : Matrix J J K := Matrix.of fun i j => entry raw (r i) (s j)
  let Bs : Matrix J J K := Matrix.of fun k j => B k.1 j.1
  have hAs : A * Bs = 1 := by
    ext i j
    have h := congrFun (congrFun hAB i.1) j.1
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Shields.toeplitzLower_apply,
      Matrix.one_apply] at h
    rw [Matrix.mul_apply]
    have hzero : ∀ k : Fin n, ¬ (rows k).val < p →
        (if (cols k).val ≤ (rows i.1).val then raw ((rows i.1).val - (cols k).val) else 0) *
          B k j.1 = 0 := by
      intro k hk
      have hk' : ¬ (cols k).val < p := fun hh => hk ((hcut k).mpr hh)
      have : ¬ (cols k).val ≤ (rows i.1).val := by
        have := i.2
        omega
      simp [this]
    have hsum : ∑ k : J, (if (cols k.1).val ≤ (rows i.1).val then
          raw ((rows i.1).val - (cols k.1).val) else 0) * B k.1 j.1 =
        ∑ k : Fin n, (if (cols k).val ≤ (rows i.1).val then
          raw ((rows i.1).val - (cols k).val) else 0) * B k j.1 := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun k : Fin n => (rows k).val < p)]
      rw [Finset.sum_eq_zero (s := (Finset.univ : Finset {k : Fin n // ¬ (rows k).val < p}))
        (fun k _ => hzero k.1 k.2), add_zero]
    have e : (∑ k : J, A i k * Bs k j) = ∑ k : J, (if (cols k.1).val ≤ (rows i.1).val then
          raw ((rows i.1).val - (cols k.1).val) else 0) * B k.1 j.1 := rfl
    rw [e, hsum, h]
    by_cases hij : i = j
    · subst hij; simp
    · have : i.1 ≠ j.1 := fun hh => hij (Subtype.ext hh)
      simp [hij, this]
  have hsA : Bs * A = 1 := mul_eq_one_comm.mp hAs
  have hI0 : I₀ = Finset.univ.image r := by
    ext i
    rw [hI i, Finset.mem_image]
    constructor
    · rintro ⟨j, hj, hjp⟩
      exact ⟨⟨j, by omega⟩, Finset.mem_univ _, hj⟩
    · rintro ⟨j, -, hj⟩
      exact ⟨j.1, hj, by rw [← hj]; exact j.2⟩
  have hC0 : C₀ = Finset.univ.image s := by
    ext c
    rw [hC c, Finset.mem_image]
    constructor
    · rintro ⟨j, hj, hjp⟩
      exact ⟨⟨j, (hcut j).mpr (by omega)⟩, Finset.mem_univ _, hj⟩
    · rintro ⟨j, -, hj⟩
      exact ⟨j.1, hj, by rw [← hj]; exact (hcut j.1).mp j.2⟩
  have hsumC : ∀ (f : ℕ → K), ∑ c' ∈ C₀, f c' = ∑ j : J, f (s j) := by
    intro f
    rw [hC0, Finset.sum_image (fun a _ b _ hab => hs hab)]
  intro b
  let bR : J → K := fun j => b (r j)
  let yv : J → K := Bs *ᵥ bR
  refine ⟨fun c' => if hc' : ∃ j, s j = c' then yv hc'.choose else 0, ⟨?_, ?_⟩, ?_⟩
  · intro c' hc'
    have : ¬ ∃ j, s j = c' := fun h => by
      obtain ⟨j, rfl⟩ := h
      exact hc' ((hC (s j)).mpr ⟨j.1, rfl, (hcut j.1).mp j.2⟩)
    simp [this]
  · intro i hi
    obtain ⟨j0, -, rfl⟩ := Finset.mem_image.mp (by rw [← hI0]; exact hi)
    rw [hsumC]
    have hy : ∀ j : J, (if hc' : ∃ j', s j' = s j then yv hc'.choose else 0) = yv j := by
      intro j
      have hc' : ∃ j', s j' = s j := ⟨j, rfl⟩
      rw [dif_pos hc']
      have : hc'.choose = j := hs hc'.choose_spec
      rw [this]
    simp only [hy]
    have h3 : A *ᵥ yv = bR := by
      simp only [yv]; rw [Matrix.mulVec_mulVec, hAs, Matrix.one_mulVec]
    have h4 := congrFun h3 j0
    simp only [Matrix.mulVec, dotProduct, bR] at h4
    exact h4
  · rintro y ⟨hy0, hy⟩
    funext c'
    by_cases hc' : ∃ j, s j = c'
    · obtain ⟨j, rfl⟩ := hc'
      have hys : A *ᵥ (fun j' => y (s j')) = bR := by
        funext j0
        have hmem : r j0 ∈ I₀ := by rw [hI0]; exact Finset.mem_image.mpr ⟨j0, Finset.mem_univ _, rfl⟩
        have := hy (r j0) hmem
        rw [hsumC] at this
        simp only [Matrix.mulVec, dotProduct]
        exact this
      have h5 : (fun j' => y (s j')) = yv := by
        calc (fun j' => y (s j')) = (Bs * A) *ᵥ (fun j' => y (s j')) := by
              rw [hsA, Matrix.one_mulVec]
          _ = Bs *ᵥ (A *ᵥ (fun j' => y (s j'))) := by rw [Matrix.mulVec_mulVec]
          _ = yv := by rw [hys]
      have hc' : ∃ j', s j' = s j := ⟨j, rfl⟩
      rw [dif_pos hc']
      have : hc'.choose = j := hs hc'.choose_spec
      rw [this]
      exact congrFun h5 j
    · have h0 : y c' = 0 := hy0 c' (fun h => hc' (by
        obtain ⟨j, hj, hjp⟩ := (hC c').mp h
        exact ⟨⟨j, (hcut j).mpr (by rw [hj]; exact hjp)⟩, hj⟩))
      simp [hc', h0]

end SkewRestorationBash
