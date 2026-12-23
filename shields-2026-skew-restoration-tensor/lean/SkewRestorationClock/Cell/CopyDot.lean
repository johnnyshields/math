/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyDot.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Cell.CopyHeadAction
import SkewRestorationClock.Domino.CopyLog

/-!
# The logarithmic derivative of the cell quotient

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:two-starts`, `eq:cell-dot`): "In the quotient defining `d_σ` the two log
derivatives on the first shifted head are the negatives of the intrinsic terminal and parent start
actions."

For a component `[g, y]` of the padded inverse `L` of a board of span `m`, the cell input
`U_A` (`compU`), the board input `U = 1 - L 𝓗` (`unitU`) and a variation `D 𝓗 = 𝓗 φ` through degree
`m` (`IsVariation`):

* `intrinsic_motion_gen`: `[z^k] (D U_A / U_A) = -(P_A ψ)(g + k)` with `P_A = T(1/U_A) L_A T(𝓗 U_A)`
  and `ψ(z) = [z^{z-g}] φ` (the driver read from the start of the cell);
* `dot_quotient`: for `Q = U_A / U`,
  `[z^k] (D Q / Q) = [z^k] (P φ) - (P_A ψ)(g + k)`, with `P = projOp m L 𝓗` of the board at the
  global rows `k` and `P_A` at the cell rows `g + k`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewRestorationClock.Operators SkewRestorationClock.Domino Matrix Finset PowerSeries

variable {K : Type*} [Field K] {n : ℕ}

/-- The driver read from position `g`. -/
noncomputable def phiVec (φ : K⟦X⟧) (g : Fin n) : Fin n → K :=
  fun z => if (g : ℕ) ≤ z then coeff ((z : ℕ) - g) φ else 0

theorem vecSeries_phiVec (φ : K⟦X⟧) (g : Fin n) {j : ℕ} (hj : (g : ℕ) + j < n) :
    coeff j (vecSeries (phiVec φ g) g) = coeff j φ := by
  rw [coeff_vecSeries _ _ hj]
  simp [phiVec]

/-- **The intrinsic motion of a component, for a general driver.** -/
theorem intrinsic_motion_gen {H : K⟦X⟧} {L : Matrix (Fin n) (Fin n) K}
    {C I : Finset (Fin n)} {g y : Fin n} (h : CompData (toep n H) L C I g y)
    (D : Derivation ℤ K K) {φ : K⟦X⟧} (hvar : IsVariation D n H φ) {k : ℕ}
    (hk : (g : ℕ) + k < n) :
    coeff k (serD D (compU H L g y) * (compU H L g y)⁻¹) =
      -((toep n (compU H L g y)⁻¹ * compInv L g y * toep n (H * compU H L g y)) *ᵥ
        phiVec φ g) ⟨g + k, hk⟩ := by
  have hpad := h.compInv_isPaddedInverse
  have hmot := borderU_motion D hpad g
  have hUlt : ∀ x : Fin n, x < g → borderU (toep n H) (compInv L g y) g x = 0 :=
    fun x hx => h.borderU_eq_zero_of_lt hx
  have hDlt : ∀ x : Fin n, x < g → D (borderU (toep n H) (compInv L g y) g x) = 0 :=
    fun x hx => by rw [hUlt x hx, map_zero]
  have hDser : serD D (compU H L g y) =
      vecSeries (fun c => D (borderU (toep n H) (compInv L g y) g c)) g := by
    ext m'
    simp only [coeff_serD, compU, vecSeries, coeff_mk]
    split_ifs
    · rfl
    · exact map_zero D
  have hv : ∀ i : Fin n, g ≤ i →
      (matD D (toep n H) *ᵥ borderU (toep n H) (compInv L g y) g) i =
        (toep n (H * compU H L g y) *ᵥ phiVec φ g) i := by
    intro i hi
    rw [matD_toep D hvar]
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_toep_vec (H * φ) _ g hUlt hi,
      sum_toep_vec (H * compU H L g y) (phiVec φ g) g (fun x hx => by simp [phiVec, not_le.mpr hx]) hi]
    have hgi := Fin.le_def.mp hi
    have : coeff ((i : ℕ) - g) (H * φ * vecSeries (borderU (toep n H) (compInv L g y) g) g) =
        coeff ((i : ℕ) - g) (H * compU H L g y * vecSeries (phiVec φ g) g) := by
      rw [show H * φ * vecSeries (borderU (toep n H) (compInv L g y) g) g =
          H * compU H L g y * φ by rw [compU]; ring]
      exact coeff_mul_congr_right _ _ _ (m := (i : ℕ) - g) (fun b hb => by
        rw [vecSeries_phiVec φ g (by have := i.2; omega)])
    exact this
  have hterm : ∀ x' k' : Fin n, compInv L g y x' k' *
      (matD D (toep n H) *ᵥ borderU (toep n H) (compInv L g y) g) k' =
      compInv L g y x' k' * (toep n (H * compU H L g y) *ᵥ phiVec φ g) k' := by
    intro x' k'
    by_cases hk' : k' ∈ Icc g y
    · rw [hv k' (Finset.mem_Icc.mp hk').1]
    · rw [compInv_apply_of_not_mem_right hk', zero_mul, zero_mul]
  have hxg : ((⟨g + k, hk⟩ : Fin n) : ℕ) - g = k := by simp
  have key := sum_toep_vec (compU H L g y)⁻¹
    (fun c => D (borderU (toep n H) (compInv L g y) g c)) g hDlt
    (i := ⟨g + k, hk⟩) (Fin.mk_le_mk.mpr (by omega))
  rw [hxg, ← hDser] at key
  have hLAv : ∀ x' : Fin n, (compInv L g y *ᵥ (matD D (toep n H) *ᵥ borderU (toep n H)
      (compInv L g y) g)) x' =
      (compInv L g y *ᵥ (toep n (H * compU H L g y) *ᵥ phiVec φ g)) x' := by
    intro x'
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k' _ => hterm x' k'
  rw [mul_comm, ← key, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x' _ => ?_
  have hx' : D (borderU (toep n H) (compInv L g y) g x') =
      -((compInv L g y *ᵥ (matD D (toep n H) *ᵥ borderU (toep n H) (compInv L g y) g)) x') := by
    have := congrFun hmot x'
    simpa using this
  rw [hx', hLAv x']
  simp only [Matrix.mulVec, dotProduct]
  ring

/-- **`eq:cell-dot`, exact form**: the logarithmic derivative of the cell quotient
`Q = U_A / U` is the board action at the global rows minus the intrinsic action at the cell rows. -/
theorem dot_quotient {m : ℕ} {H : K⟦X⟧} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m H) L C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) (hlast : Fin.last m ∉ I) {g y : Fin (m + 1)}
    (h : CompData (toep (m + 1) H) L C I g y) (D : Derivation ℤ K K) {φ : K⟦X⟧}
    (hvar : IsVariation D (m + 1) H φ) {k : ℕ} (hk : (g : ℕ) + k < m + 1) :
    coeff k (serD D (compU H L g y * (uSer H L)⁻¹) * (compU H L g y * (uSer H L)⁻¹)⁻¹) =
      coeff k (projSeries m L H φ) -
        ((toep (m + 1) (compU H L g y)⁻¹ * compInv L g y * toep (m + 1) (H * compU H L g y)) *ᵥ
          phiVec φ g) ⟨g + k, hk⟩ := by
  have hU1 : constantCoeff (compU H L g y) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_compU_zero h]; exact one_ne_zero
  have hU : constantCoeff (uSer H L) ≠ 0 := by
    rw [constantCoeff_uSer (by rwa [toep_eq_mulMat_gen]) h0]; exact one_ne_zero
  rw [log_deriv_quot D hU1 hU, map_sub, intrinsic_motion_gen h D hvar hk]
  have hlog := coeff_log_unit D hL hlast (fun i hi => hvar i (by omega)) (n := k) (by omega)
  rw [← uSer_eq_unitU, mul_comm] at hlog
  rw [hlog]
  ring

end SkewRestorationClock.Cell
