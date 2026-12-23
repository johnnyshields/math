/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/Pivot.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Cell.AdmitBoard
import SkewRestorationClock.Cell.EndHeads

/-!
# `eq:pivot`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:free-stop`, proof): "By `eq:free-first`, `B_1^σ - T_σ` is a column times `ρ`.  Its
first row is zero since the two corners vanish by nonspanning and terminal clipping, and
`ρ(e_w) = 1`.  As `T_σ = A_{-σ}^*`, `D e_w ∈ z^c R`, `[z^c] D e_w = -r`.  Indeed pairing with `e_w`
takes the constant output and the two terminal rows occur in reversed order."

* `first_row_of_free`: if `B - T = col ρ` as matrices and the corners `B_{0,w}`, `T_{0,w}` agree
  (both vanish), then the first rows of `B` and `T` agree.
* `pivot_of_first_rows`: with `T_σ = (A_{-σ})^*`, the first row of `T_σ` equal to a row `f_σ` for
  both readings, `D = A_+ - A_-` and `r = f_+ - f_-` zero beyond `d` (`c = w - d`), the vector
  `D e_w` has order at least `c` and `[z^c] D e_w = -r_d`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧}

/-- **The first rows agree.**  `B - T = c ρ` with equal corners at `(0, w)` gives `c_0 = 0` (as
`ρ(e_w) = W(0) ≠ 0`), so the first rows of `B` and `T` agree. -/
theorem first_row_of_free (hW : constantCoeff W ≠ 0)
    (B T : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (col : Fin (w + 1) → K)
    (hBT : B - T = Matrix.vecMulVec col (rhoRow w W))
    (hcorner : B 0 (Fin.last w) = T 0 (Fin.last w))
    (j : Fin (w + 1)) : B 0 j = T 0 j := by
  have h1 := congrFun (congrFun hBT 0) (Fin.last w)
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, rhoRow, Nat.sub_self,
    coeff_zero_eq_constantCoeff_apply, Fin.val_last, hcorner, sub_self] at h1
  have hc0 : col 0 = 0 := by
    have := h1.symm
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hW
  have h2 := congrFun (congrFun hBT 0) j
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, hc0, zero_mul] at h2
  exact sub_eq_zero.mp h2

theorem bilG_mono_left (W : K⟦X⟧) (j : ℕ) (hj : j ≤ w) (v : Fin (w + 1) → K) :
    bilG W (mono w j) v = ∑ k : Fin (w + 1), Operators.gram w W ⟨j, by omega⟩ k * v k := by
  simp only [bilG, dotProduct, Matrix.mulVec, mono]
  rw [Finset.sum_eq_single (⟨j, by omega⟩ : Fin (w + 1))]
  · simp
  · intro i _ hi
    have : (i : ℕ) ≠ j := fun h => hi (Fin.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem gram_apply' (W : K⟦X⟧) (i k : Fin (w + 1)) :
    Operators.gram w W i k = if (i : ℕ) + k ≤ w then coeff (w - i - k) W else 0 := by
  simp [Operators.gram]

theorem bilG_mono_right_top (W : K⟦X⟧) (v : Fin (w + 1) → K) :
    bilG W v (mono w w) = constantCoeff W * v 0 := by
  rw [bilG_comm, bilG_mono_left W w le_rfl]
  rw [Finset.sum_eq_single (0 : Fin (w + 1))]
  · simp [gram_apply']
  · intro k _ hk
    have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext (by simpa using h))
    have h2 : ¬ (w + (k : ℕ) ≤ w) := by omega
    simp [gram_apply', h2]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem bilG_mono_pair (W : K⟦X⟧) {b : ℕ} (hb : b ≤ w) (v : Fin (w + 1) → K)
    (hlow : ∀ k : Fin (w + 1), (k : ℕ) < b → v k = 0) :
    bilG W (mono w (w - b)) v = constantCoeff W * v ⟨b, by omega⟩ := by
  rw [bilG_mono_left W (w - b) (by omega)]
  rw [Finset.sum_eq_single (⟨b, by omega⟩ : Fin (w + 1))]
  · have h1 : w - b + b ≤ w := by omega
    have h2 : w - (w - b) - b = 0 := by omega
    simp only [gram_apply', h1, h2, ↓reduceIte, coeff_zero_eq_constantCoeff_apply]
  · intro k _ hk
    have hk' : (k : ℕ) ≠ b := fun h => hk (Fin.ext h)
    rcases Nat.lt_or_ge (k : ℕ) b with h | h
    · rw [hlow k h, mul_zero]
    · have : ¬ (w - b + (k : ℕ) ≤ w) := by omega
      simp [gram_apply', this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **`eq:pivot`.** -/
theorem pivot_of_first_rows (hW : constantCoeff W ≠ 0) (E : EndHeads K w W)
    (f : ℤˣ → Fin (w + 1) → K) (hT0 : ∀ σ j, E.T σ 0 j = f σ j) {d c : ℕ} (hcd : c + d = w)
    (hr0 : ∀ j : Fin (w + 1), d < (j : ℕ) → f 1 j - f (-1) j = 0) :
    Vz ((E.A 1 - E.A (-1)) *ᵥ mono w w) c ∧
      ((E.A 1 - E.A (-1)) *ᵥ mono w w) ⟨c, by omega⟩ =
        -(f 1 ⟨d, by omega⟩ - f (-1) ⟨d, by omega⟩) := by
  set D := E.A 1 - E.A (-1) with hD
  set v := D *ᵥ mono w w with hv
  have hadj : adj (gram w W) D = E.T (-1) - E.T 1 := by
    have h1 : E.T (-1) = adj (gram w W) (E.A 1) := by
      have := E.turn (-1); rwa [neg_neg] at this
    rw [hD, adj_sub, h1, E.turn 1]
  -- the pairing with `e_j`
  have hpair : ∀ j : ℕ, ∀ hj : j ≤ w,
      bilG W (mono w j) v = constantCoeff W * (f (-1) ⟨j, by omega⟩ - f 1 ⟨j, by omega⟩) := by
    intro j hj
    rw [hv, ← bilG_adj hW, hadj, bilG_mono_right_top, Matrix.sub_mulVec, Pi.sub_apply,
      mulVec_mono _ hj, mulVec_mono _ hj, hT0, hT0]
  -- the coefficients of `v`
  have hz : ∀ b : ℕ, (hb : b < c) → v ⟨b, by omega⟩ = 0 := by
    intro b
    induction b using Nat.strong_induction_on with
    | _ b ih =>
      intro hb
      have h1 := bilG_mono_pair W (b := b) (by omega) v
        (fun k' hk' => ih k' hk' (by omega))
      rw [hpair (w - b) (by omega)] at h1
      have h2 : f 1 ⟨w - b, by omega⟩ - f (-1) ⟨w - b, by omega⟩ = 0 :=
        hr0 _ (by change d < w - b; omega)
      have h3 : f (-1) ⟨w - b, by omega⟩ - f 1 ⟨w - b, by omega⟩ = 0 := by
        rw [← neg_sub, h2, neg_zero]
      rw [h3, mul_zero] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left hW
  refine ⟨fun i hi => hz i hi, ?_⟩
  have h1 := bilG_mono_pair W (b := c) (by omega) v (fun k' hk' => hz k' hk')
  have e : w - c = d := by omega
  have hp := hpair d (by omega)
  rw [e] at h1
  rw [hp] at h1
  have h5 : v ⟨c, by omega⟩ = f (-1) ⟨d, by omega⟩ - f 1 ⟨d, by omega⟩ :=
    mul_left_cancel₀ hW h1.symm
  rw [h5]; ring

end SkewRestorationClock.Cell
