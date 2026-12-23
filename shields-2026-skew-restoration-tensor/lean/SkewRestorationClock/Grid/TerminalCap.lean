/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TerminalCap.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.NativeDiff
import SkewRestorationClock.Operators.StarDuality
import SkewRestorationClock.Operators.HeadsGauge
import SkewRestorationClock.Grid.FreeHeadNeutralAssembly

/-!
# The right-end `lem:include`: a neutral head agrees with the terminal head on `R_0`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers» (`lem:include`: "Its
projection thus agrees with the initial one modulo the first row and, by reflection, with the terminal one on
`R_0`") and `eq:two-frames` ("each neutral agrees with its initial off the first row and with its terminal on
`R_0`").

`projOpOf_antiT_adj`: the local star duality with two gauges: `P_{L^*, U'} = (P_{L, U})^*` for the Gram matrix of
`W = H U U'`, for every local matrix `L` (the local form of `Operators.blk_projOp_antiT_adj`).
`terminalCap_of_include`: let `LJ` be the initial head board of the turned read, `LB` a neutral board, and suppose the
turned neutral board `L_B^*` is nested against the initial cap of `LJ` (the terminal nesting of `LB`:
`IJ ⊆ rev CB`, `rev IB ⊆ insert 0 CJ`).  Then on `R_0 = ker ρ_W` the projection of `LB` agrees with the adjoint of the
initial head of the turned read, which is the terminal head of the plus read.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewRestorationClock.Operators SkewRestorationClock.Compensation PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ}

theorem projOpOf_antiT_adj {H U U' : K⟦X⟧} (hH : constantCoeff H ≠ 0) (hU : constantCoeff U ≠ 0)
    (hU' : constantCoeff U' ≠ 0) (B : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    projOpOf (antiT B) H U' = adj (gram w (H * U * U')) (projOpOf B H U) := by
  set W : K⟦X⟧ := H * U * U' with hWdef
  have hW : constantCoeff W ≠ 0 := by
    rw [hWdef, map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero hH hU) hU'
  have hGu := isUnit_det_gram (w := w) hW
  unfold projOpOf
  rw [adj_mul hGu, adj_mul hGu, adj_mulMat hGu, adj_mulMat hGu, adj_eq_antiT hW]
  have hHU : constantCoeff (H * U) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hH hU
  have s1 : H * U * W⁻¹ = U'⁻¹ := by
    rw [hWdef, PowerSeries.mul_inv_rev, mul_left_comm, PowerSeries.mul_inv_cancel _ hHU, mul_one]
  have s2 : W * U⁻¹ = H * U' := by
    rw [hWdef, mul_assoc H U U', mul_comm U U', ← mul_assoc, mul_assoc,
      PowerSeries.mul_inv_cancel _ hU, mul_one]
  have e3 : mulMat w (H * U) * (mulMat w W⁻¹ * antiT B * mulMat w W * mulMat w U⁻¹) =
      (mulMat w (H * U) * mulMat w W⁻¹) * antiT B * (mulMat w W * mulMat w U⁻¹) := by
    simp only [Matrix.mul_assoc]
  rw [e3, ← mulMat_mul, ← mulMat_mul, s1, s2]

theorem projOpOf_congr_gauge {H U U' : K⟦X⟧} (hU : constantCoeff U ≠ 0)
    (h : ∀ n ≤ w, coeff n U = coeff n U') (L : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    projOpOf L H U = projOpOf L H U' := by
  unfold projOpOf
  have e1 : mulMat w U⁻¹ = mulMat w U'⁻¹ := mulMat_congr (inv_coeff_congr h hU)
  have e2 : mulMat w (H * U) = mulMat w (H * U') := mulMat_congr fun n hn =>
    coeff_mul_congr (B := w + 1) (fun _ _ => rfl) (fun k hk => h k (by omega)) (by omega)
  rw [e1, e2]

/-- **The right-end `lem:include`.** -/
theorem terminalCap_of_include {H U U' : K⟦X⟧} (hH : constantCoeff H ≠ 0) (hU : constantCoeff U ≠ 0)
    (hU' : constantCoeff U' ≠ 0) {LJ LB : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    {CJ IJ CB IB : Finset (Fin (w + 1))} (hJ : IsPaddedInverse (mulMat w H) LJ CJ IJ)
    (hB : IsPaddedInverse (mulMat w H) LB CB IB) (h0J : 0 ∉ CJ)
    (iJ : IJ ⊆ CB.map Fin.revPerm.toEmbedding ∧ IB.map Fin.revPerm.toEmbedding ⊆ insert 0 CJ)
    (hUU' : ∀ n ≤ w, coeff n U' = coeff n (unitU w LJ H)) :
    ∀ x, rhoRow w (H * U * U') ⬝ᵥ x = 0 →
      projOpOf LB H U *ᵥ x = adj (gram w (H * U * U')) (projOpOf LJ H U') *ᵥ x := by
  intro x hx
  have hW : constantCoeff (H * U * U') ≠ 0 := by
    rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero hH hU) hU'
  have hGu := isUnit_det_gram (w := w) hW
  have hAT : IsPaddedInverse (mulMat w H) (antiT LB) (IB.map Fin.revPerm.toEmbedding)
      (CB.map Fin.revPerm.toEmbedding) := by
    have := hB.antiT
    rwa [antiT_mulMat] at this
  have hcap := initialCap_of_include hJ hAT iJ.1 iJ.2 h0J
  have hU'' : constantCoeff (unitU w LJ H) ≠ 0 := by
    rw [constantCoeff_unitU LJ H (hJ.row_eq_zero 0 h0J)]; exact one_ne_zero
  rw [projOpOf_congr_gauge hU'' (fun n hn => (hUU' n hn).symm) (L := LJ),
    projOpOf_congr_gauge hU'' (fun n hn => (hUU' n hn).symm) (L := antiT LB)] at hcap
  have hN : projOpOf LB H U = adj (gram w (H * U * U')) (projOpOf (antiT LB) H U') := by
    rw [projOpOf_antiT_adj hH hU hU', adj_adj hGu (gram_symm _)]
  rw [hN]
  have h2 : adj (gram w (H * U * U')) (projOpOf (antiT LB) H U' - projOpOf LJ H U') *ᵥ x = 0 :=
    adj_first_row_kills _ _ (fun i j hi => by
      simp only [Matrix.sub_apply, hcap i j hi, sub_self]) x hx
  rw [adj_sub, Matrix.sub_mulVec, sub_eq_zero] at h2
  exact h2

open SkewGluing SkewRestorationClock.Windows in
/-- **`NativeLineData` at a free head from the inclusions of `lem:include` and the line condition (L5).**
`LA` (`LJ`) is the initial head board of the plus (turned) read, with the gauges `U = unitU w LA H`,
`U' = unitU w LJ H`, `W = H U U'`, `I` the initial head, `T` the terminal head `(P_{LJ, U'})^*`.  The hypotheses
`hinc0`, `hinc1` are the initial and terminal nestings of the two neutral flag sets (`incl_of_betweenCaps`,
`neutral_between`); `hline` is the output of `lem:free-action`. -/
theorem nativeLineData_of_inclusions {r p w j : ℕ} (PH : Profile (r + 1))
    {LA LJ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    {CA IA CJ IJ : Finset (Fin (w + 1))}
    (hA : IsPaddedInverse (mulMat w jtSeries) LA CA IA)
    (hJ : IsPaddedInverse (mulMat w jtSeries) LJ CJ IJ) (h0A : 0 ∉ CA) (h0J : 0 ∉ CJ)
    (Z₀ Z₁ : Finset ℕ × Finset ℕ)
    (hinc₀ : (IA ⊆ Finset.univ.filter (fun r : Fin (w + 1) => (r : ℕ) ∈ Z₀.1) ∧
        (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ Z₀.2) ⊆ insert 0 CA) ∧
      (IJ ⊆ (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ Z₀.2).map Fin.revPerm.toEmbedding ∧
        (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ Z₀.1).map Fin.revPerm.toEmbedding ⊆
          insert 0 CJ))
    (hinc₁ : (IA ⊆ Finset.univ.filter (fun r : Fin (w + 1) => (r : ℕ) ∈ Z₁.1) ∧
        (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ Z₁.2) ⊆ insert 0 CA) ∧
      (IJ ⊆ (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ Z₁.2).map Fin.revPerm.toEmbedding ∧
        (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ Z₁.1).map Fin.revPerm.toEmbedding ⊆
          insert 0 CJ))
    (hline : ∀ L₀ L₁ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField,
      IsPaddedInverse (mulMat w jtSeries) L₀
        (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ Z₀.2)
        (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ Z₀.1) →
      IsPaddedInverse (mulMat w jtSeries) L₁
        (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ Z₁.2)
        (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ Z₁.1) →
      ∃ e : LambdaField, projOpOf
        (Operators.blk (Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1)) jtSeries
        (unitU w LA jtSeries) - projOpOf L₀ jtSeries (unitU w LA jtSeries) =
          e • E0 w (jtSeries * unitU w LA jtSeries * unitU w LJ jtSeries)) :
    ∃ (W U : LambdaField⟦X⟧) (I T : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField),
      constantCoeff W ≠ 0 ∧ constantCoeff U ≠ 0 ∧ constantCoeff (jtSeries * U) ≠ 0 ∧
      NativeLineData (p := p) PH j W U I T Z₀ Z₁ := by
  have hH : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hU : constantCoeff (unitU w LA jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU LA jtSeries (hA.row_eq_zero 0 h0A)]; exact one_ne_zero
  have hU' : constantCoeff (unitU w LJ jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU LJ jtSeries (hJ.row_eq_zero 0 h0J)]; exact one_ne_zero
  have hW : constantCoeff (jtSeries * unitU w LA jtSeries * unitU w LJ jtSeries) ≠ 0 := by
    rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero hH hU) hU'
  refine ⟨_, unitU w LA jtSeries, projOpOf LA jtSeries (unitU w LA jtSeries),
    adj (gram w (jtSeries * unitU w LA jtSeries * unitU w LJ jtSeries))
      (projOpOf LJ jtSeries (unitU w LJ jtSeries)), hW, hU, by rw [map_mul]; exact mul_ne_zero hH hU, ?_⟩
  intro L₀ L₁ h₀ h₁
  refine ⟨initialCap_of_include hA h₀ hinc₀.1.1 hinc₀.1.2 h0A,
    initialCap_of_include hA h₁ hinc₁.1.1 hinc₁.1.2 h0A, ?_, ?_, hline L₀ L₁ h₀ h₁⟩
  · intro x hx
    exact (terminalCap_of_include hH hU hU' hJ h₀ h0J hinc₀.2 (fun n _ => rfl) x hx).symm
  · intro x hx
    exact (terminalCap_of_include hH hU hU' hJ h₁ h0J hinc₁.2 (fun n _ => rfl) x hx).symm

end SkewRestorationClock.Grid
