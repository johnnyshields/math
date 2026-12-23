/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SameChildWholeStencil

/-!
# Common literal child labels in the two residue readings

Translation of the original beta endpoints induces equality of the local
physical positions after subtracting the two actual starts. The auxiliary
inverse and its two true cuts are unchanged when its child indices are
relabelled.
-/

namespace SkewRestorationBash

open SkewCornerDescent.Matrix

namespace ResidueChildWindow

variable {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y}
variable {c : SelectedCoordinate Y hY}
variable {N d : ℕ} {I J J' : Type*}
  [Fintype I] [Fintype J] [Fintype J'] [DecidableEq I]
  {r s : J ↪ Fin d} {r' s' : J' ↪ Fin d}

/-- Relabel the whole child by its exact local column and row positions. -/
def relabel (W : ResidueChildWindow c N d I J' r' s') (e : J ≃ J')
    (hr : ∀ j, r j = r' (e j)) (hs : ∀ j, s j = s' (e j)) :
    ResidueChildWindow c N d I J r s where
  start := W.start
  fits := W.fits
  rows := W.rows
  cols := W.cols
  inverse := W.inverse
  raw_mul_inverse := W.raw_mul_inverse
  inverse_mul_raw := W.inverse_mul_raw
  first_cut := W.first_cut
  last_cut := W.last_cut
  index := e.toEmbedding.trans W.index
  index_range i := by
    rw [W.index_range]
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨k, hk⟩ := e.surjective j
      exact ⟨k, by change W.index (e k) = i; rw [hk, hj]⟩
    · rintro ⟨k, hk⟩
      exact ⟨e k, hk⟩
  row_at j := (congrArg (strideWindow W.fits) (hr j)).trans (W.row_at (e j))
  col_at j := (congrArg (strideWindow W.fits) (hs j)).trans (W.col_at (e j))

end ResidueChildWindow

/-- An original endpoint translation, anchored at the actual least column,
lets the auxiliary use the original child's local flags verbatim. Its ambient
inverse and cut positions are preserved; no normalization of the child
itself is substituted. -/
theorem translated_original_child_windows_share_labels
    {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {N M d : ℕ} {I I₀ J J₀ : Type*}
    [Fintype I] [Fintype I₀] [Fintype J] [Fintype J₀] [DecidableEq I] [DecidableEq I₀]
    {r s : J ↪ Fin d} {r₀ s₀ : J₀ ↪ Fin d}
    (W : ResidueChildWindow c N d I J r s)
    (W₀ : ResidueChildWindow c M d I₀ J₀ r₀ s₀) (e : J ≃ J₀) (v : ℤ)
    (hr : ∀ j, ((W₀.rows (W₀.index (e j))).val : ℤ) = ((W.rows (W.index j)).val : ℤ) + v)
    (hs : ∀ j, ((W₀.cols (W₀.index (e j))).val : ℤ) = ((W.cols (W.index j)).val : ℤ) + v)
    (hstart : ∃ j : J,
      (W.cols (W.index j)).val = W.start ∧ (W₀.cols (W₀.index (e j))).val = W₀.start) :
    ∃ U : ResidueChildWindow c M d I₀ J r s,
      U.start = W₀.start ∧ U.rows = W₀.rows ∧ U.cols = W₀.cols ∧ U.inverse = W₀.inverse := by
  obtain ⟨j₀, h₁, h₂⟩ := hstart
  have hv : (W₀.start : ℤ) = (W.start : ℤ) + v := by
    have h := hs j₀
    rwa [h₁, h₂] at h
  have hR (j : J) : r j = r₀ (e j) := by
    have h₁ := congrArg (fun k : Fin N => (k.val : ℤ)) (W.row_at j)
    have h₂ := congrArg (fun k : Fin M => (k.val : ℤ)) (W₀.row_at (e j))
    change ((W.start + (r j).val : ℕ) : ℤ) = ((W.rows (W.index j)).val : ℤ) at h₁
    change ((W₀.start + (r₀ (e j)).val : ℕ) : ℤ) = ((W₀.rows (W₀.index (e j))).val : ℤ) at h₂
    rw [Nat.cast_add] at h₁ h₂
    have he : ((r j).val : ℤ) = ((r₀ (e j)).val : ℤ) := by linarith only [h₁, h₂, hr j, hv]
    exact Fin.ext (by exact_mod_cast he)
  have hS (j : J) : s j = s₀ (e j) := by
    have h₁ := congrArg (fun k : Fin N => (k.val : ℤ)) (W.col_at j)
    have h₂ := congrArg (fun k : Fin M => (k.val : ℤ)) (W₀.col_at (e j))
    change ((W.start + (s j).val : ℕ) : ℤ) = ((W.cols (W.index j)).val : ℤ) at h₁
    change ((W₀.start + (s₀ (e j)).val : ℕ) : ℤ) = ((W₀.cols (W₀.index (e j))).val : ℤ) at h₂
    rw [Nat.cast_add] at h₁ h₂
    have he : ((s j).val : ℤ) = ((s₀ (e j)).val : ℤ) := by linarith only [h₁, h₂, hs j, hv]
    exact Fin.ext (by exact_mod_cast he)
  exact ⟨W₀.relabel e hR hS, rfl, rfl, rfl, rfl⟩

end SkewRestorationBash
