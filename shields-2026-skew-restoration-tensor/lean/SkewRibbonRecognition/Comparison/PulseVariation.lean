-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/PulseVariation.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/PulseVariation.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/PulseVariation.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.ToeplitzShift

/-!
# The variation of the actual alphabet under an outside pulse

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, proof of `ph:finite-block`, the live crossing and "the high
variation is exactly `u^{M-b}` times the complete fine variation").

On the chart `H_full = P_full / G_full` of `ph:ordinary-source-chart`, the numerator pulse
`α_{a,i}` sits at the exponent `e = (M - a) r + i` and leaves the denominator fixed.

* `serDer d`: a derivation `d` of the coefficients, acting coefficientwise on power series; it is
  a derivation of `K⟦X⟧`.
* `pulse_coeff`: `∂_α h_m = [z^{m - e}] G⁻¹` for `H = P G⁻¹`, `∂_α P = z^e`, `∂_α G⁻¹ = 0`.
* `serDer_respSeries_pulse`: the response series of the alphabet shift by the period count of the
  pulse, `∂_α ℋ_δ(u) = u^c 𝒢_{δ - i}(u)` with `𝒢` the response series of `G⁻¹` and `e = c r + i`.
* `serDer_fixedBlock_pulse`, `pulse_section_inv`: the fixed symbol varies by `u^c E` with
  `E = (𝒢_{b - c - i})`, so the section variation hypothesis of
  `derMatrix_toeplitzSection_inv` holds on the actual alphabet, and the inverse fixed section
  varies by `-T_N(D⁻¹ u^c E D⁻¹)`.
* `serDer_leftRecord_pulse`: the left record `L = ℋ_{s - C₀} D⁻¹` varies by
  `u^c (𝒢_{s - C₀ - i} - L E) D⁻¹`.
* `toeplitzSection_rowRecord`: the row record `B D⁻¹` of the sections is the section of the left
  record `L = ℋ_{s - C₀} D⁻¹`.
* `pulse_meets_row`: a pulse read against a complete record `z^q G` collapses to the single row
  `q`, the row the pulse meets.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- A derivation of the coefficients, acting coefficientwise on power series. -/
noncomputable def serDer (d : Derivation ℚ K K) : Derivation ℚ K⟦X⟧ K⟦X⟧ :=
  Derivation.mk'
    { toFun := fun f => PowerSeries.mk fun n => d (coeff n f)
      map_add' := fun f g => by ext n; simp
      map_smul' := fun q f => by
        ext n
        simp only [coeff_mk, RingHom.id_apply, LinearMap.map_smul_of_tower]
        exact d.map_smul q _ }
    fun f g => by
      have e : ∀ n, d (coeff n (f * g))
          = coeff n (f * PowerSeries.mk fun n => d (coeff n g))
            + coeff n ((PowerSeries.mk fun n => d (coeff n f)) * g) := fun n => by
        simp only [coeff_mul, coeff_mk, map_sum, Derivation.leibniz, smul_eq_mul,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => by ring
      ext n
      simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_mk, smul_eq_mul, map_add, e]
      rw [mul_comm g]

@[simp]
theorem coeff_serDer (d : Derivation ℚ K K) (f : K⟦X⟧) (n : ℕ) :
    coeff n (serDer d f) = d (coeff n f) := by
  simp [serDer]

/-- **The pulse on the coefficients of a quotient.**  For `H = P G⁻¹`, a derivation sending the
numerator to the monomial `z^e` and annihilating every coefficient of `G⁻¹` sends the coefficient
`h_m` of `H` to `[z^{m - e}] G⁻¹`. -/
theorem pulse_coeff (d : Derivation ℚ K K) (P Ginv : K⟦X⟧) (e : ℕ)
    (hP : ∀ m, d (coeff m P) = if m = e then 1 else 0) (hG : ∀ m, d (coeff m Ginv) = 0) (m : ℕ) :
    d (coeff m (P * Ginv)) = if e ≤ m then coeff (m - e) Ginv else 0 := by
  have h : serDer d P = X ^ e := by
    ext n; rw [coeff_serDer, hP, coeff_X_pow]
  have h' : serDer d Ginv = 0 := by
    ext n; rw [coeff_serDer, hG, map_zero]
  rw [← coeff_serDer, Derivation.leibniz, h, h', smul_zero, zero_add, smul_eq_mul, mul_comm,
    coeff_X_pow_mul']

/-- **The pulse on a response series.**  If the derivation sends the alphabet `h` to the alphabet
`g` shifted by `e = c r + i` (as `pulse_coeff` does, with `g` the coefficients of `G⁻¹`), and
`δ - i < r`, then `∂ ℋ_δ(u) = u^c 𝒢_{δ - i}(u)`. -/
theorem serDer_respSeries_pulse (d : Derivation ℚ K K) (h g : ℤ → K) (r c : ℕ) (i : ℤ)
    (hg : ∀ m, m < 0 → g m = 0) (hd : ∀ m, d (h m) = g (m - ((c : ℤ) * r + i))) (δ : ℤ)
    (hδ : δ - i < r) :
    serDer d (respSeries h r δ) = X ^ c * respSeries g r (δ - i) := by
  ext n
  rw [coeff_serDer, respSeries, coeff_mk, hd, coeff_X_pow_mul', respSeries]
  split_ifs with hn
  · rw [coeff_mk]
    congr 1
    push_cast [Nat.cast_sub hn]
    ring
  · refine hg _ ?_
    have hn' : (n : ℤ) + 1 ≤ c := by exact_mod_cast (show n + 1 ≤ c by omega)
    have : ((n : ℤ) - c) * r ≤ -(r : ℤ) := by nlinarith
    linarith

variable {k : ℕ}

/-- **The pulse on the fixed symbol**: `∂ D(u) = u^c E` with `E = (𝒢_{b - c - i})`, the fixed
block of `g` on the shifted column values `C₀ + i`. -/
theorem serDer_fixedBlock_pulse (d : Derivation ℚ K K) (h g : ℤ → K) (r c : ℕ) (i : ℤ)
    (hg : ∀ m, m < 0 → g m = 0) (hd : ∀ m, d (h m) = g (m - ((c : ℤ) * r + i)))
    (B₀ C₀ : Fin k → ℤ) (hBC : ∀ b c', B₀ b - C₀ c' - i < r) :
    (fixedBlock h r B₀ C₀).map (serDer d)
      = (X : K⟦X⟧) ^ c • fixedBlock g r B₀ (fun c' => C₀ c' + i) := by
  ext b c'
  simp only [map_apply, fixedBlock, of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [serDer_respSeries_pulse d h g r c i hg hd _ (hBC b c'), show B₀ b - C₀ c' - i
    = B₀ b - (C₀ c' + i) by ring]

omit [Algebra ℚ K] in
theorem toeplitzSection_map {ι κ : Type*} (N : ℕ) (D : Matrix ι κ K⟦X⟧) (φ : K →+ K)
    (Φ : K⟦X⟧ → K⟦X⟧) (hΦ : ∀ f n, coeff n (Φ f) = φ (coeff n f)) :
    (toeplitzSection N D).map φ = toeplitzSection N (D.map Φ) := by
  ext ⟨j, b⟩ ⟨l, e⟩
  simp only [map_apply, toeplitzSection_apply]
  split_ifs <;> simp [hΦ]

/-- The section variation is the section of the coefficientwise variation. -/
theorem derMatrix_toeplitzSection {ι : Type*} [Fintype ι] [DecidableEq ι] (d : Derivation ℚ K K)
    (N : ℕ) (D : Matrix ι ι K⟦X⟧) :
    derMatrix d (toeplitzSection N D) = toeplitzSection N (D.map (serDer d)) :=
  toeplitzSection_map N D d.toLinearMap.toAddMonoidHom (serDer d) fun f n => coeff_serDer d f n

/-- **The inverse fixed section under an actual pulse.**  On the actual alphabet, a pulse of
period count `c` at the input `i` varies the inverse of the fixed section `T_N(D)` by
`-T_N(D⁻¹ u^c E D⁻¹)`, `E` the fixed block of the inverse alphabet `g`. -/
theorem pulse_section_inv (d : Derivation ℚ K K) (h g : ℤ → K) (N r c : ℕ) (i : ℤ)
    (hg : ∀ m, m < 0 → g m = 0) (hd : ∀ m, d (h m) = g (m - ((c : ℤ) * r + i)))
    (B₀ C₀ : Fin k → ℤ) (hBC : ∀ b c', B₀ b - C₀ c' - i < r)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det)
    (hT : IsUnit (toeplitzSection N (fixedBlock h r B₀ C₀)).det) :
    derMatrix d (toeplitzSection N (fixedBlock h r B₀ C₀)⁻¹)
      = -toeplitzSection N ((fixedBlock h r B₀ C₀)⁻¹
          * ((X : K⟦X⟧) ^ c • fixedBlock g r B₀ (fun c' => C₀ c' + i))
          * (fixedBlock h r B₀ C₀)⁻¹) :=
  derMatrix_toeplitzSection_inv d N c _ _ hD hT (by
    rw [derMatrix_toeplitzSection, serDer_fixedBlock_pulse d h g r c i hg hd B₀ C₀ hBC])

/-- **The pulse on the left record.**  `∂ L = u^c (𝒢_{s - C₀ - i} - L E) D⁻¹` for
`L = ℋ_{s - C₀} D⁻¹`, when `det D(u)` is a unit. -/
theorem serDer_leftRecord_pulse (d : Derivation ℚ K K) (h g : ℤ → K) (r c : ℕ) (i s : ℤ)
    (hg : ∀ m, m < 0 → g m = 0) (hd : ∀ m, d (h m) = g (m - ((c : ℤ) * r + i)))
    (B₀ C₀ : Fin k → ℤ) (hBC : ∀ b c', B₀ b - C₀ c' - i < r) (hsC : ∀ c', s - C₀ c' - i < r)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) :
    (fun b => serDer d (leftRecord h r s B₀ C₀ b))
      = (X : K⟦X⟧) ^ c • Matrix.vecMul ((fun c' => respSeries g r (s - (C₀ c' + i)))
          - Matrix.vecMul (leftRecord h r s B₀ C₀) (fixedBlock g r B₀ (fun c' => C₀ c' + i)))
          (fixedBlock h r B₀ C₀)⁻¹ := by
  set D := fixedBlock h r B₀ C₀
  set E := fixedBlock g r B₀ (fun c' => C₀ c' + i)
  set ρ : Fin k → K⟦X⟧ := fun c' => respSeries h r (s - C₀ c')
  set ρ' : Fin k → K⟦X⟧ := fun c' => respSeries g r (s - (C₀ c' + i))
  have hρ : (fun c' => serDer d (ρ c')) = (X : K⟦X⟧) ^ c • ρ' := by
    funext c'
    simp only [ρ, ρ', Pi.smul_apply, smul_eq_mul]
    rw [serDer_respSeries_pulse d h g r c i hg hd _ (hsC c'), show s - C₀ c' - i
      = s - (C₀ c' + i) by ring]
  have hDv : D.map (serDer d) = (X : K⟦X⟧) ^ c • E :=
    serDer_fixedBlock_pulse d h g r c i hg hd B₀ C₀ hBC
  have hinv : D⁻¹.map (serDer d) = -(D⁻¹ * ((X : K⟦X⟧) ^ c • E) * D⁻¹) := by
    have := derivation_inv (serDer d) D hD
    simpa only [derMatrix, hDv] using this
  have hvm : ∀ (v : Fin k → K⟦X⟧) (A : Matrix (Fin k) (Fin k) K⟦X⟧),
      (fun b => serDer d (Matrix.vecMul v A b))
        = Matrix.vecMul (fun c' => serDer d (v c')) A + Matrix.vecMul v (A.map (serDer d)) := by
    intro v A
    funext b
    simp only [Matrix.vecMul, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Pi.add_apply,
      map_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hL : leftRecord h r s B₀ C₀ = Matrix.vecMul ρ D⁻¹ := rfl
  rw [hL, hvm, hρ, hinv]
  rw [Matrix.vecMul_neg, Matrix.smul_vecMul, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
  simp only [Matrix.smul_vecMul, Matrix.vecMul_smul, Matrix.add_vecMul, Matrix.neg_vecMul,
    smul_add, smul_neg, sub_eq_add_neg]

omit [Algebra ℚ K] in
/-- **The row record of the section is the section of the left record.**  For the coarse row block
`ρ = ℋ_{s - C₀}` and the fixed symbol `D(u)`, the row record `B D⁻¹` of the sections is the section
of `L = ρ D⁻¹`: its entry at the coarse block `j` and the fixed block `(j', b)` is `[u^{j - j'}] L_b`
for `j' ≤ j`, and zero otherwise. -/
theorem toeplitzSection_rowRecord {ι κ : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ)
    (ρ : Matrix κ ι K⟦X⟧) (D : Matrix ι ι K⟦X⟧) (hD : IsUnit D.det) :
    toeplitzSection N ρ * (toeplitzSection N D)⁻¹ = toeplitzSection N (ρ * D⁻¹) := by
  rw [toeplitzSection_inv N D hD, ← toeplitzSection_mul]

/-- **The pulse meets a single row.**  Read against the complete record `z^q G`, the inverse
alphabet `G⁻¹` collapses to the indicator of the row `q`. -/
theorem pulse_meets_row (G Ginv : K⟦X⟧) (hG : Ginv * G = 1) (q m : ℕ) :
    coeff m (Ginv * (X ^ q * G)) = if m = q then 1 else 0 := by
  rw [mul_left_comm, hG, mul_one, coeff_X_pow]

end SkewRibbonRecognition.Comparison
