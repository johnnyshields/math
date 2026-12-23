/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleLeftEnd
import SkewRestorationBash.PeriodicModule

/-!
# The first-period flag block is invertible

A residue window has a full two-sided inverse of its raw block `H = (h_{r_j - s_{j'}})`.  If a
residue set `I` of rows and a residue set `C` of columns are exactly the positions of the labels of
the window, the matrix `(h_{i - c})_{i ∈ I, c ∈ C}` of the periodic module is that block up to the
labelling, so every right-hand side on `I` has a unique solution supported on `C`:
`Invertible' I C (residuePhysicalLetters c)`.
-/

open scoped Matrix
open Finset

namespace SkewRestorationBash

open SkewCornerDescent.Matrix PeriodicModule

section Inv

variable {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
  (c : SelectedCoordinate X hX)

/-- **The residue sets of a window's labels give an invertible periodic block.** -/
theorem invertible'_of_window {N p : ℕ} {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] {r s : J ↪ Fin p} (W : ResidueChildWindow c N p I J r s) (I₀ C₀ : Finset ℕ)
    (hI : ∀ i, i ∈ I₀ ↔ ∃ j, (r j).val = i) (hC : ∀ i, i ∈ C₀ ↔ ∃ j, (s j).val = i) :
    Invertible' I₀ C₀ (residuePhysicalLetters c) := by
  classical
  obtain ⟨h1, h2, -⟩ := W.child_receipt
  set Cinv := W.childInverse with hCinv
  set H := (residuePhysicalRawMatrix c p).submatrix r s with hH
  have hHentry : ∀ j j' : J, H j j' = entry (residuePhysicalLetters c) (r j).val (s j').val := by
    intro j j'
    simp only [hH, Matrix.submatrix_apply, residuePhysicalRawMatrix, Shields.toeplitzLower_apply,
      entry]
  have hI0 : I₀ = univ.image fun j => (r j).val := by
    ext i; simp [hI i]
  have hC0 : C₀ = univ.image fun j => (s j).val := by
    ext i; simp [hC i]
  have hinjC : Function.Injective fun j => (s j).val :=
    fun a b hab => s.injective (Fin.ext hab)
  have hsumC : ∀ (f : ℕ → OtherField c.top), ∑ c' ∈ C₀, f c' = ∑ j, f (s j).val := by
    intro f
    rw [hC0, Finset.sum_image (fun a _ b _ hab => hinjC hab)]
  intro b
  let bR : J → OtherField c.top := fun j => b (r j).val
  have hex : ∀ c' ∈ C₀, ∃ j, (s j).val = c' := fun c' hc' => (hC c').mp hc'
  refine ⟨fun c' => if hc' : ∃ j, (s j).val = c' then (Cinv *ᵥ bR) hc'.choose else 0, ⟨?_, ?_⟩, ?_⟩
  · intro c' hc'
    have : ¬ ∃ j, (s j).val = c' := fun h => hc' ((hC c').mpr h)
    simp [this]
  · intro i hi
    obtain ⟨j0, rfl⟩ := (hI i).mp hi
    rw [hsumC]
    have hy : ∀ j, (if hc' : ∃ j', (s j').val = (s j).val then (Cinv *ᵥ bR) hc'.choose else 0) =
        (Cinv *ᵥ bR) j := by
      intro j
      have hc' : ∃ j', (s j').val = (s j).val := ⟨j, rfl⟩
      rw [dif_pos hc']
      have : hc'.choose = j := hinjC hc'.choose_spec
      rw [this]
    simp only [hy]
    have h3 : H *ᵥ (Cinv *ᵥ bR) = bR := by rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
    have h4 := congrFun h3 j0
    simp only [Matrix.mulVec, dotProduct, hHentry, bR] at h4
    exact h4
  · rintro y ⟨hy0, hy⟩
    funext c'
    by_cases hc' : ∃ j, (s j).val = c'
    · obtain ⟨j, rfl⟩ := hc'
      have hys : H *ᵥ (fun j' => y (s j').val) = bR := by
        funext j0
        have := hy (r j0).val ((hI _).mpr ⟨j0, rfl⟩)
        rw [hsumC] at this
        simp only [Matrix.mulVec, dotProduct, hHentry]
        exact this
      have h5 : (fun j' => y (s j').val) = Cinv *ᵥ bR := by
        calc (fun j' => y (s j').val) = (Cinv * H) *ᵥ (fun j' => y (s j').val) := by
              rw [h2, Matrix.one_mulVec]
          _ = Cinv *ᵥ (H *ᵥ (fun j' => y (s j').val)) := by rw [Matrix.mulVec_mulVec]
          _ = Cinv *ᵥ bR := by rw [hys]
      have hc' : ∃ j', (s j').val = (s j).val := ⟨j, rfl⟩
      rw [dif_pos hc']
      have : hc'.choose = j := hinjC hc'.choose_spec
      rw [this]
      exact congrFun h5 j
    · have h0 : y c' = 0 := hy0 c' (fun h => hc' ((hC c').mp h))
      simp [hc', h0]

end Inv

end SkewRestorationBash
