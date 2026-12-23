/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/Form.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.HeadsNeighborsAssemble

/-!
# The form on `R_0` and the end of `lem:two-starts`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:two-starts`): "Since `Δ_+^* = -Δ_-`, the form `ρ(x Δ_+ y)` is symmetric on
`R_0^2`" and "Polarization of the symmetric form on `R_0^2` gives the assertion, since
`R_0^⊥ = 𝕂 e`".

On `R = 𝕂[z]/z^(w+1)` with `ρ(x) = [z^w] W x`, `R_0 = ker ρ` and `e = 1`, `InKe v` says
`v ∈ 𝕂 e`, that is, `π v = 0` (`piQ_eq_zero_iff`).  The orthogonal complement of `R_0` for the form
`(x, y) = ρ(x y)` is `𝕂 e` (`eq_smul_e0_of_orth`).

* `symm_of_paired`: for `Δ_+^* = -Δ_-` and `π (Δ_+ + Δ_-)|_{R_0} = 0`, the form
  `(x, y) ↦ ρ(x Δ_+ y)` is symmetric on `R_0 × R_0`.
* `two_starts_core`: if for every `u ∈ R_0` either `π Δ_+ u = 0` or `ρ(u Δ_+ u) = 0`, then
  `π Δ_+|_{R_0} = 0`.  The dichotomy is the conclusion of the second-derivative calculation of
  `lem:two-starts` (`z' ρ(u Δ_+ u) = 0`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K] {w : ℕ}

/-- `v ∈ 𝕂 e`: the vector is a constant of `R`. -/
def InKe (w : ℕ) (v : Fin (w + 1) → K) : Prop := ∃ c : K, v = c • e0 w

theorem inKe_zero : InKe w (0 : Fin (w + 1) → K) := ⟨0, by simp⟩

theorem InKe.add {v v' : Fin (w + 1) → K} (h : InKe w v) (h' : InKe w v') : InKe w (v + v') := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨c', rfl⟩ := h'
  exact ⟨c + c', by rw [add_smul]⟩

theorem InKe.smul {v : Fin (w + 1) → K} (a : K) (h : InKe w v) : InKe w (a • v) := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨a * c, by rw [smul_smul]⟩

theorem InKe.neg {v : Fin (w + 1) → K} (h : InKe w v) : InKe w (-v) := by
  have := h.smul (-1 : K)
  simpa using this

/-- `π v = 0` for `π : R → R / 𝕂 e` is `v ∈ 𝕂 e`. -/
theorem piQ_eq_zero_iff (v : Fin (w + 1) → K) : piQ K w v = 0 ↔ InKe w v := by
  unfold piQ InKe
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, ha⟩; exact ⟨a, ha.symm⟩
  · rintro ⟨a, ha⟩; exact ⟨a, ha.symm⟩

theorem bilG_add_right (W : K⟦X⟧) (a b c : Fin (w + 1) → K) :
    bilG W a (b + c) = bilG W a b + bilG W a c := by
  simp [bilG, Matrix.mulVec_add, dotProduct_add]

theorem bilG_add_left (W : K⟦X⟧) (a b c : Fin (w + 1) → K) :
    bilG W (a + b) c = bilG W a c + bilG W b c := by
  simp [bilG, add_dotProduct]

theorem bilG_smul_right (W : K⟦X⟧) (a b : Fin (w + 1) → K) (c : K) :
    bilG W a (c • b) = c * bilG W a b := by
  simp [bilG, Matrix.mulVec_smul, dotProduct_smul]

theorem bilG_neg_right (W : K⟦X⟧) (a b : Fin (w + 1) → K) :
    bilG W a (-b) = -bilG W a b := by
  simp [bilG, Matrix.mulVec_neg, dotProduct_neg]

theorem bilG_sub_right (W : K⟦X⟧) (a b c : Fin (w + 1) → K) :
    bilG W a (b - c) = bilG W a b - bilG W a c := by
  simp [bilG, Matrix.mulVec_sub, dotProduct_sub]

/-- `⟨x, c e⟩ = c ρ(x)`. -/
theorem bilG_smul_e0 (W : K⟦X⟧) (x : Fin (w + 1) → K) (c : K) :
    bilG W x (c • e0 w) = c * (rhoRow w W ⬝ᵥ x) := by
  rw [bilG_smul_right, bilG_comm, ← rho_eq_bilG]

/-- **`R_0^⊥ = 𝕂 e`.**  A vector orthogonal to `R_0` for the form `ρ(x y)` is a constant. -/
theorem eq_smul_e0_of_orth {W : K⟦X⟧} (hW : constantCoeff W ≠ 0) (z : Fin (w + 1) → K)
    (h : ∀ x, rhoRow w W ⬝ᵥ x = 0 → bilG W x z = 0) : InKe w z := by
  have hGu : IsUnit (gram w W).det := isUnit_det_gram hW
  set v : Fin (w + 1) → K := (constantCoeff W)⁻¹ • Pi.single (Fin.last w) 1 with hv
  have hρv : rhoRow w W ⬝ᵥ v = 1 := by
    simp [hv, rhoRow, dotProduct_smul, dotProduct_single, hW]
  obtain ⟨c, hc⟩ : ∃ c : K, c = bilG W v z := ⟨_, rfl⟩
  have key : ∀ x, bilG W x z = c * (rhoRow w W ⬝ᵥ x) := by
    intro x
    have h1 := h (x - (rhoRow w W ⬝ᵥ x) • v)
      (by simp [dotProduct_sub, dotProduct_smul, hρv])
    have e1 : bilG W (x - (rhoRow w W ⬝ᵥ x) • v) z =
        bilG W x z - (rhoRow w W ⬝ᵥ x) * bilG W v z := by
      simp [bilG, sub_dotProduct, smul_dotProduct]
    rw [e1, ← hc] at h1
    linear_combination h1
  refine ⟨c, ?_⟩
  have hz : gram w W *ᵥ (z - c • e0 w) = 0 := by
    funext i
    have := key (Pi.single i 1)
    have e2 : bilG W (Pi.single i 1) z = (gram w W *ᵥ z) i := by
      simp [bilG]
    have e3 : rhoRow w W ⬝ᵥ (Pi.single i (1 : K)) = (gram w W *ᵥ e0 w) i := by
      rw [gram_mulVec_e0]; simp [dotProduct_single]
    rw [e2, e3] at this
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply]
    linear_combination this
  have := congrArg (fun y => (gram w W)⁻¹ *ᵥ y) hz
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hGu, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this
  exact sub_eq_zero.mp this

section TwoStarts

variable {W : K⟦X⟧}

/-- **The form `ρ(x Δ_+ y)` is symmetric on `R_0 × R_0`**, from `Δ_+^* = -Δ_-` and
`π (Δ_+ + Δ_-)|_{R_0} = 0`. -/
theorem symm_of_paired (hW : constantCoeff W ≠ 0)
    (Dp Dm : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hstar : adj (gram w W) Dp = -Dm)
    (hpair : ∀ x, rhoRow w W ⬝ᵥ x = 0 → InKe w ((Dp + Dm) *ᵥ x))
    {x y : Fin (w + 1) → K} (hx : rhoRow w W ⬝ᵥ x = 0) (hy : rhoRow w W ⬝ᵥ y = 0) :
    bilG W x (Dp *ᵥ y) = bilG W y (Dp *ᵥ x) := by
  obtain ⟨c, hc⟩ := hpair x hx
  have h1 : bilG W x (Dp *ᵥ y) = - bilG W y (Dm *ᵥ x) :=
    calc bilG W x (Dp *ᵥ y) = bilG W (adj (gram w W) Dp *ᵥ x) y := (bilG_adj hW Dp x y).symm
      _ = bilG W (-(Dm *ᵥ x)) y := by rw [hstar, Matrix.neg_mulVec]
      _ = - bilG W y (Dm *ᵥ x) := by rw [bilG_comm, bilG_neg_right]
  have h2 : Dm *ᵥ x = c • e0 w - Dp *ᵥ x := by
    rw [← hc, Matrix.add_mulVec]; abel
  rw [h1, h2, bilG_sub_right, bilG_smul_e0, hy]
  ring

/-- **The end of `lem:two-starts`.**  If for every `u ∈ R_0` either `π Δ_+ u = 0` or
`ρ(u Δ_+ u) = 0`, then `π Δ_+|_{R_0} = 0`. -/
theorem two_starts_core [CharZero K] (hW : constantCoeff W ≠ 0)
    (Dp Dm : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hstar : adj (gram w W) Dp = -Dm)
    (hpair : ∀ x, rhoRow w W ⬝ᵥ x = 0 → InKe w ((Dp + Dm) *ᵥ x))
    (hquad : ∀ u, rhoRow w W ⬝ᵥ u = 0 → bilG W u (Dp *ᵥ u) ≠ 0 → InKe w (Dp *ᵥ u)) :
    ∀ x, rhoRow w W ⬝ᵥ x = 0 → InKe w (Dp *ᵥ x) := by
  have hq : ∀ u, rhoRow w W ⬝ᵥ u = 0 → bilG W u (Dp *ᵥ u) = 0 := by
    intro u hu
    by_contra hne
    obtain ⟨c, hc⟩ := hquad u hu hne
    rw [hc, bilG_smul_e0, hu, mul_zero] at hne
    exact hne rfl
  have hbil : ∀ x y, rhoRow w W ⬝ᵥ x = 0 → rhoRow w W ⬝ᵥ y = 0 →
      bilG W x (Dp *ᵥ y) = 0 := by
    intro x y hx hy
    have hxy : rhoRow w W ⬝ᵥ (x + y) = 0 := by rw [dotProduct_add, hx, hy, add_zero]
    have h0 := hq (x + y) hxy
    rw [Matrix.mulVec_add, bilG_add_right, bilG_add_left, bilG_add_left, hq x hx, hq y hy,
      symm_of_paired hW Dp Dm hstar hpair hx hy] at h0
    have h2 : (2 : K) * bilG W y (Dp *ᵥ x) = 0 := by linear_combination h0
    have h3 := (mul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [symm_of_paired hW Dp Dm hstar hpair hx hy]
    exact h3
  intro y hy
  exact eq_smul_e0_of_orth hW _ fun x hx => hbil x y hx hy

end TwoStarts

end SkewRestorationClock.Cell
