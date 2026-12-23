/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.RankOnePolarization

/-!
# The residues of the two heads at a pin are the source tensor

At a pin the two readings of the mate have residues each zero or of matching form, summing to
`-c • coframeTensor w 1 S₀` with `c` the number of nonzero residues.  With one nonzero head its
residue is the source tensor; with two, the extreme row and column and the product through degree
`w` force each to be the source tensor.
-/

namespace SkewRestorationBash

variable {L : Type*} [Field L] [CharZero L] {w : ℕ}

/-- The tensor depends on its two series only through degree `w`. -/
theorem coframeTensor_eq_of_trunc_eq {u u' v v' : PowerSeries L}
    (hu : PowerSeries.trunc (w + 1) u = PowerSeries.trunc (w + 1) u')
    (hv : PowerSeries.trunc (w + 1) v = PowerSeries.trunc (w + 1) v') :
    coframeTensor w u v = coframeTensor w u' v' := by
  unfold coframeTensor
  congr 1
  · funext i
    have := congrArg (fun p : Polynomial L => p.coeff i.val) hu
    simpa [coframeColumn, PowerSeries.coeff_trunc, i.isLt] using this
  · funext j
    have := congrArg (fun p : Polynomial L => p.coeff (Fin.rev j).val) hv
    simpa [coframeRow, coframeColumn, PowerSeries.coeff_trunc, (Fin.rev j).isLt] using this

open Classical in
/-- Each nonzero head residue at a pin is the source tensor. -/
theorem head_residues_normalized (V : Bool → Matrix (Fin (w + 1)) (Fin (w + 1)) L)
    (S₀ : PowerSeries L) (hS : PowerSeries.constantCoeff S₀ = 1) (c : ℕ)
    (hform : ∀ σ, V σ = 0 ∨ ∃ u v : PowerSeries L, PowerSeries.constantCoeff u = 1 ∧
      PowerSeries.constantCoeff v = 1 ∧ V σ = -coframeTensor w u v)
    (hsum : V false + V true = (-(c : L)) • coframeTensor w 1 S₀)
    (hcount : (Finset.univ.filter fun σ => V σ ≠ 0).card = c)
    (hprod : ∀ σ (u v : PowerSeries L), PowerSeries.constantCoeff u = 1 →
      PowerSeries.constantCoeff v = 1 → V σ = -coframeTensor w u v →
      PowerSeries.trunc (w + 1) (u * v) = PowerSeries.trunc (w + 1) S₀) :
    ∀ σ, V σ ≠ 0 → V σ = -coframeTensor w 1 S₀ := by
  classical
  by_cases h0 : V false = 0 <;> by_cases h1 : V true = 0
  · intro σ hσ; cases σ <;> simp_all
  · -- only `true` is nonzero
    have hc : c = 1 := by
      rw [← hcount]
      have : Finset.univ.filter (fun σ => V σ ≠ 0) = {true} := by
        ext σ; cases σ <;> simp [h0, h1]
      rw [this]; rfl
    intro σ hσ
    cases σ
    · exact absurd h0 hσ
    · rw [h0, zero_add, hc] at hsum
      simpa using hsum
  · have hc : c = 1 := by
      rw [← hcount]
      have : Finset.univ.filter (fun σ => V σ ≠ 0) = {false} := by
        ext σ; cases σ <;> simp [h0, h1]
      rw [this]; rfl
    intro σ hσ
    cases σ
    · rw [h1, add_zero, hc] at hsum
      simpa using hsum
    · exact absurd h1 hσ
  · have hc : c = 2 := by
      rw [← hcount]
      have : Finset.univ.filter (fun σ => V σ ≠ 0) = Finset.univ := by
        ext σ; cases σ <;> simp [h0, h1]
      rw [this]; rfl
    obtain ⟨u₁, v₁, hu₁, hv₁, e₁⟩ := (hform false).resolve_left h0
    obtain ⟨u₂, v₂, hu₂, hv₂, e₂⟩ := (hform true).resolve_left h1
    have hT : coframeTensor w u₁ v₁ + coframeTensor w u₂ v₂ = 2 • coframeTensor w 1 S₀ := by
      rw [e₁, e₂, hc] at hsum
      ext i j
      have := congrFun (congrFun hsum i) j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
        nsmul_eq_mul] at this ⊢
      push_cast at this ⊢
      linear_combination (-1 : L) * this
    have h1' : PowerSeries.constantCoeff (1 : PowerSeries L) = 1 := by simp
    obtain ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ := trunc_factors_of_normalized_coframe_pair_eq_two w hu₁ hu₂ hv₁ hv₂
      h1' hS (by norm_num) hT
      (by simpa using hprod false u₁ v₁ hu₁ hv₁ e₁) (by simpa using hprod true u₂ v₂ hu₂ hv₂ e₂)
    intro σ hσ
    cases σ
    · rw [e₁, coframeTensor_eq_of_trunc_eq a₁ b₁]
    · rw [e₂, coframeTensor_eq_of_trunc_eq a₂ b₂]

/-- The product of the dichotomy's factors is the source series, from the export's
`Rs`, `q`, `gres` and the equality of the two tensors. -/
theorem hprod_of_export {w : ℕ} (g : (PowerSeries L)ˣ) (Rs q u v S : PowerSeries L)
    (hu : PowerSeries.constantCoeff u = 1) (hv : PowerSeries.constantCoeff v = 1)
    (hRg : PowerSeries.constantCoeff ((↑g⁻¹ : PowerSeries L) * Rs) = 1)
    (hq : PowerSeries.constantCoeff q = 1)
    (hT : coframeTensor w u v = coframeTensor w ((↑g⁻¹ : PowerSeries L) * Rs) q)
    (hS : PowerSeries.trunc (w + 1) (Rs * (q * (↑g⁻¹ : PowerSeries L))) =
      PowerSeries.trunc (w + 1) S) :
    PowerSeries.trunc (w + 1) (u * v) = PowerSeries.trunc (w + 1) S := by
  obtain ⟨h1, h2⟩ := trunc_factors_of_normalized_coframe_tensor_eq w hu hv hRg hq hT
  rw [← hS, ← PowerSeries.trunc_trunc_mul_trunc, h1, h2, PowerSeries.trunc_trunc_mul_trunc]
  congr 1
  ring

end SkewRestorationBash
