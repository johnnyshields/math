/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/RhoMotion.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.HeadAlgebra
import SkewRestorationClock.Operators.Variation

/-!
# The motion of `ρ`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `eq:rho-motion`): "From the initial cut, `∂_u ρ = ρ M_{u - (A^+ + A^-)u} (mod Kρ)`."

`ρ(x) = [z^w](W x)` with `W = H U^+ U^-`.  If `∂ H = H u`, `∂ U^σ = -U^σ g_σ` through degree `w`
(the logarithmic derivative `∂ log U^σ = -P^σ u` of `eq:motion`, `g_σ = A^σ u`), then
`∂ W = W (u - g_+ - g_-)` through degree `w` (`serD_W`), and the row `ρ` of coefficients satisfies
`∂ ρ = ρ M_{u - g_+ - g_-}` exactly (`rho_motion`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix Finset

variable {K : Type*} [Field K] (D : Derivation ℤ K K) {w : ℕ}

/-- `∂ W = W (u - g_+ - g_-)` through degree `w`. -/
theorem serD_W {H Up Um u gp gm : K⟦X⟧}
    (hH : ∀ n ≤ w, coeff n (serD D H) = coeff n (H * u))
    (hp : ∀ n ≤ w, coeff n (serD D Up) = coeff n (Up * (-gp)))
    (hm : ∀ n ≤ w, coeff n (serD D Um) = coeff n (Um * (-gm))) :
    ∀ n ≤ w, coeff n (serD D (H * (Up * Um))) = coeff n (H * (Up * Um) * (u - gp - gm)) := by
  intro n hn
  have c1 : coeff n (serD D H * (Up * Um)) = coeff n ((H * u) * (Up * Um)) :=
    coeff_mul_congr (B := n + 1) (fun k hk => hH k (by omega)) (fun _ _ => rfl) (by omega)
  have c2 : coeff n (H * (serD D Up * Um)) = coeff n (H * ((Up * (-gp)) * Um)) :=
    coeff_mul_congr (B := n + 1) (fun _ _ => rfl)
      (fun k hk => coeff_mul_congr (B := n + 1) (fun k' hk' => hp k' (by omega))
        (fun _ _ => rfl) hk) (by omega)
  have c3 : coeff n (H * (Up * serD D Um)) = coeff n (H * (Up * (Um * (-gm)))) :=
    coeff_mul_congr (B := n + 1) (fun _ _ => rfl)
      (fun k hk => coeff_mul_congr (B := n + 1) (fun _ _ => rfl)
        (fun k' hk' => hm k' (by omega)) hk) (by omega)
  have key : serD D (H * (Up * Um)) = serD D H * (Up * Um) + (H * (serD D Up * Um) +
      H * (Up * serD D Um)) := by
    rw [serD_mul, serD_mul]; ring
  rw [key, map_add, map_add, c1, c2, c3, ← map_add, ← map_add]
  congr 1
  ring

/-- The row `ρ` of coefficients: `ρ_j = [z^{w-j}] W`. -/
theorem rhoRow_mulMat (W g : K⟦X⟧) (j : Fin (w + 1)) :
    (rhoRow w W ᵥ* mulMat w g) j = coeff (w - (j : ℕ)) (W * g) := by
  simp only [Matrix.vecMul, dotProduct, rhoRow, mulMat_apply]
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hj := j.2
  set F : ℕ → K := fun i => coeff (w - i) W * (if (j : ℕ) ≤ i then coeff (i - j) g else 0) with hF
  have e1 : ∑ i : Fin (w + 1), coeff (w - (i : ℕ)) W * (if (j : ℕ) ≤ i then coeff ((i : ℕ) - j) g
      else 0) = ∑ i ∈ range (w + 1), F i := Fin.sum_univ_eq_sum_range F (w + 1)
  rw [e1]
  have e2 : ∑ i ∈ range (w + 1), F i = ∑ i ∈ Ico (j : ℕ) (w + 1), F i := by
    symm
    apply Finset.sum_subset
    · intro i hi; simp only [mem_Ico, mem_range] at hi ⊢; omega
    · intro i hi hi2
      simp only [mem_Ico, mem_range, not_and] at hi hi2
      simp [hF, show ¬ (j : ℕ) ≤ i by omega]
  rw [e2, Finset.sum_Ico_eq_sum_range]
  have e3 : w + 1 - (j : ℕ) = (w - j) + 1 := by omega
  rw [e3, ← Finset.sum_range_reflect (fun k => coeff k W * coeff (w - j - k) g) ((w - j) + 1)]
  refine Finset.sum_congr rfl fun t ht => ?_
  simp only [mem_range] at ht
  simp only [hF]
  rw [if_pos (by omega : (j : ℕ) ≤ j + t), show w - (j + t) = w - j - t by omega,
    show (j : ℕ) + t - j = t by omega, show w - j + 1 - 1 - t = w - j - t by omega]
  rw [show w - (j : ℕ) - (w - (j : ℕ) - t) = t by omega]

/-- `∂ ρ = ρ M_{u - g_+ - g_-}`: the exact form of `eq:rho-motion`. -/
theorem rho_motion {H Up Um u gp gm : K⟦X⟧}
    (hH : ∀ n ≤ w, coeff n (serD D H) = coeff n (H * u))
    (hp : ∀ n ≤ w, coeff n (serD D Up) = coeff n (Up * (-gp)))
    (hm : ∀ n ≤ w, coeff n (serD D Um) = coeff n (Um * (-gm))) (j : Fin (w + 1)) :
    D (rhoRow w (H * (Up * Um)) j) =
      (rhoRow w (H * (Up * Um)) ᵥ* mulMat w (u - gp - gm)) j := by
  rw [rhoRow_mulMat, rhoRow, ← coeff_serD]
  exact serD_W D hH hp hm _ (Nat.sub_le _ _)

end SkewRestorationClock.Operators
