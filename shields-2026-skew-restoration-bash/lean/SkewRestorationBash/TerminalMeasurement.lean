/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Shields.LinearAlgebra.Matrix.TotallyNonneg.Reciprocal
import SkewRestorationBash.TerminalRealization
import SkewRestorationBash.TerminalSpectrum

/-!
# Measuring the terminal window in the original raws

For `a12terminal:modular` and `a20local:anchor-end`, the selected raws are precisely
those at the absolute offsets of the terminal window. Convolution with the
complete preceding coframe gives the constant term and the unit lower Toeplitz
linear map. At a shared preceding prefix, the exact remaining observation is
coefficientwise divisibility of the matched cap products with the common
opposite factor. The module does not produce that observation from original
whole equality or justify the general crossed cap order of
`a20local:terminal-spectrum`.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

open MvPolynomial

section Window

variable {K : Type*} [Field K]

/-- Raw coefficients outside the selected window. The selected slots are replaced,
not added to the old values of the same raws. -/
def fixedTerminalRaws (q w : ℕ) (a : ℕ → K) (k : ℕ) : K :=
  if q ≤ k ∧ k ≤ q + w then 0 else a k

/-- Each `X i` represents the actual, single physical raw at absolute offset `q+i`. -/
noncomputable def selectedTerminalRaws (q w : ℕ) (a : ℕ → K) :
    ℕ → MvPolynomial (Fin (w + 1)) K := fun k =>
  C (fixedTerminalRaws q w a k) + ∑ i : Fin (w + 1), if k = q + i.val then X i else 0

/-- No selected symbol changes any earlier raw (in particular the fixed unit at `q > 0`). -/
theorem selected_terminal_raw_before (q w : ℕ) (a : ℕ → K) {k : ℕ} (hk : k < q) :
    selectedTerminalRaws q w a k = C (a k) := by
  have hz (i : Fin (w + 1)) : k ≠ q + i.val := by omega
  simp [selectedTerminalRaws, fixedTerminalRaws, not_le_of_gt hk, hz]

/-- The actual raw at `q+i` is exactly the corresponding indeterminate. -/
theorem selected_terminal_raw_at (q w : ℕ) (a : ℕ → K) (i : Fin (w + 1)) :
    selectedTerminalRaws q w a (q + i.val) = X i := by
  have hi : i.val ≤ w := by omega
  unfold selectedTerminalRaws fixedTerminalRaws
  rw [ite_eq_left ⟨by omega, by omega⟩, map_zero, zero_add]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have hne : i.val ≠ j.val := fun h => hj (Fin.ext h.symm)
    simp [hne]
  · simp

private theorem conv_add_right {R : Type*} [CommRing R] (a b c : ℕ → R) (n : ℕ) :
    Shields.convCoeff a (fun i => b i + c i) n =
      Shields.convCoeff a b n + Shields.convCoeff a c n := by
  simp only [Shields.convCoeff, mul_add, Finset.sum_add_distrib]

private theorem conv_single_right {R : Type*} [CommRing R]
    (a : ℕ → R) (m j : ℕ) (x : R) :
    Shields.convCoeff a (fun k => if k = j then x else 0) m =
      if j ≤ m then a (m - j) * x else 0 := by
  unfold Shields.convCoeff
  by_cases h : j ≤ m
  · rw [if_pos h, Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))]
    · simp
    · intro k _ hk
      simp [hk]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro k hk
    have hk' : k < m + 1 := Finset.mem_range.mp hk
    have hne : k ≠ j := by omega
    simp [hne]

/-- Constant part of the terminal incoming vector, with selected slots set to zero. -/
def terminalIncomingBase (q w : ℕ) (a γ : ℕ → K) : Fin (w + 1) → K := fun i =>
  Shields.convCoeff γ (fixedTerminalRaws q w a) (q + i.val)

/-- Effective incoming coefficients of the complete preceding coframe multiplied
by the actual raw series, on the real terminal window. -/
noncomputable def measuredTerminalIncoming (q w : ℕ) (a γ : ℕ → K) :
    Fin (w + 1) → MvPolynomial (Fin (w + 1)) K := fun i =>
  Shields.convCoeff (fun k => C (γ k)) (selectedTerminalRaws q w a) (q + i.val)

/-- The physical affine map has lower Toeplitz linear part, with coefficient at
`(i,j)` given by the preceding coframe coefficient at `i-j`. -/
theorem measured_terminal_incoming_affine (q w : ℕ) (a γ : ℕ → K) (i : Fin (w + 1)) :
    measuredTerminalIncoming q w a γ i = C (terminalIncomingBase q w a γ i) +
      terminalLinearForm ((Shields.toeplitzLower γ (w + 1)).row i) := by
  let n := q + i.val
  let g : ℕ → MvPolynomial (Fin (w + 1)) K := fun k => C (γ k)
  change Shields.convCoeff g (selectedTerminalRaws q w a) n = _
  unfold selectedTerminalRaws
  rw [conv_add_right]
  have hfixed : Shields.convCoeff g (fun k => C (fixedTerminalRaws q w a k)) n =
      C (terminalIncomingBase q w a γ i) := by
    simp only [g, n, terminalIncomingBase, Shields.convCoeff, map_sum, map_mul]
  rw [hfixed]
  congr 1
  unfold terminalLinearForm
  rw [Shields.convCoeff]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  change Shields.convCoeff g (fun m => if m = q + j.val then X j else 0) n = _
  rw [conv_single_right]
  have hle : q + j.val ≤ n ↔ j.val ≤ i.val := by dsimp only [n]; omega
  have hsub : n - (q + j.val) = i.val - j.val := by dsimp only [n]; omega
  simp only [Matrix.row, Shields.toeplitzLower_apply, hle, hsub]
  by_cases hj : j.val ≤ i.val <;> simp [hj, g]

/-- The actual constant-one preceding coframe makes this affine map invertible. -/
theorem terminal_incoming_unit (γ : ℕ → K) (w : ℕ) (hγ : γ 0 = 1) :
    ∃ G : (Matrix (Fin (w + 1)) (Fin (w + 1)) K)ˣ,
      (↑G : Matrix (Fin (w + 1)) (Fin (w + 1)) K) = Shields.toeplitzLower γ (w + 1) := by
  apply (Matrix.isUnit_iff_isUnit_det _).2
  rw [Shields.det_toeplitzLower, hγ, one_pow]
  exact isUnit_one

/-- Applying the complete weak inverse to the physical incoming column gives
exactly the polynomial of the rowwise affine response. -/
theorem measured_terminal_weak_response (q w : ℕ) (a γ : ℕ → K)
    (P : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (i : Fin (w + 1)) :
    (P.map (C : K →+* MvPolynomial (Fin (w + 1)) K) *ᵥ measuredTerminalIncoming q w a γ) i =
      terminalAffineForm (Shields.toeplitzLower γ (w + 1)) (terminalIncomingBase q w a γ)
        (P.row i) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, terminalAffineForm,
    measured_terminal_incoming_affine, Matrix.row]

/-- The terminal residual is computed on the unchanged solved board, before any
selected-prime reduction: the actual last incoming entry plus the full final
row applied to the old weak solve. -/
theorem measured_terminal_residual (q w : ℕ) (a γ : ℕ → K)
    (H P : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (last : Fin (w + 1)) :
    terminalAffineForm (Shields.toeplitzLower γ (w + 1)) (terminalIncomingBase q w a γ)
      (terminalResidual H P last) = measuredTerminalIncoming q w a γ last +
        ((H.map (C : K →+* MvPolynomial (Fin (w + 1)) K)) *ᵥ
          ((P.map (C : K →+* MvPolynomial (Fin (w + 1)) K)) *ᵥ
            measuredTerminalIncoming q w a γ)) last := by
  unfold terminalResidual
  rw [← measured_terminal_weak_response q w a γ (1 + H * P) last]
  let f : K →+* MvPolynomial (Fin (w + 1)) K := C
  change (f.mapMatrix (1 + H * P) *ᵥ measuredTerminalIncoming q w a γ) last =
    measuredTerminalIncoming q w a γ last +
      (f.mapMatrix H *ᵥ (f.mapMatrix P *ᵥ measuredTerminalIncoming q w a γ)) last
  rw [map_add, map_one, map_mul, Matrix.add_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec, Pi.add_apply]

end Window

section Product

variable {R : Type*} [CommRing R]

/-- Difference of two whole Cauchy products with a common opposite factor. -/
private theorem conv_sub_left (a b c : ℕ → R) (n : ℕ) :
    Shields.convCoeff (fun j => a j - b j) c n =
      Shields.convCoeff a c n - Shields.convCoeff b c n := by
  simp only [Shields.convCoeff, sub_mul, Finset.sum_sub_distrib]

/-- Cancel a true constant-one opposite coframe at exactly the observed precision.
Divisibility is retained coefficientwise; no equality of either longer coframe
outside the observed horizon is invoked. -/
theorem cancel_terminal_product_modulo (f : R) (a b c : ℕ → R) (hc : c 0 = 1)
    (N : ℕ) (h : ∀ n ≤ N, f ∣ Shields.convCoeff a c n - Shields.convCoeff b c n) :
    ∀ n ≤ N, f ∣ a n - b n := by
  let d : ℕ → R := fun j => a j - b j
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hrest : f ∣ ∑ j ∈ (Finset.range (n + 1)).erase 0, d (n - j) * c j := by
      apply Finset.dvd_sum
      intro j hj
      have hj₀ := (Finset.mem_erase.mp hj).1
      have hjn := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
      have hlt : n - j < n := by omega
      exact dvd_mul_of_dvd_left (ih _ hlt (by omega)) _
    have htotal : f ∣ Shields.convCoeff d c n := by
      rw [conv_sub_left]
      exact h n hn
    have hsplit : Shields.convCoeff d c n =
        (∑ j ∈ (Finset.range (n + 1)).erase 0, d (n - j) * c j) + d n := by
      unfold Shields.convCoeff
      rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr (Nat.succ_pos n))]
      simp [hc]
    have he : Shields.convCoeff d c n -
        (∑ j ∈ (Finset.range (n + 1)).erase 0, d (n - j) * c j) = d n := by
      rw [hsplit]
      abel
    rw [← show d n = a n - b n from rfl, ← he]
    exact dvd_sub htotal hrest

end Product

section Incidence

variable {K : Type*} [Field K]

/-- The actual coframe through its terminal cut: before `q`, the common preceding
coframe; on `q+[0,w]`, the complete embedded weak solve. The value after the
observed cutoff is unused. -/
noncomputable def measuredTerminalCoframe (q w : ℕ) (a γ : ℕ → K)
    (P : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (k : ℕ) :
    MvPolynomial (Fin (w + 1)) K :=
  if hk : q ≤ k ∧ k - q < w + 1 then
    (P.map (C : K →+* MvPolynomial (Fin (w + 1)) K) *ᵥ measuredTerminalIncoming q w a γ)
      ⟨k - q, hk.2⟩
  else C (γ k)

private theorem measured_terminal_coframe_at (q w : ℕ) (a γ : ℕ → K)
    (P : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (i : Fin (w + 1)) :
    measuredTerminalCoframe q w a γ P (q + i.val) =
      terminalAffineForm (Shields.toeplitzLower γ (w + 1)) (terminalIncomingBase q w a γ)
        (P.row i) := by
  unfold measuredTerminalCoframe
  have hval : q + i.val - q = i.val := by omega
  rw [dif_pos ⟨by omega, by simpa only [hval] using i.isLt⟩]
  have he : (⟨q + i.val - q, by simpa only [hval] using i.isLt⟩ : Fin (w + 1)) = i :=
    Fin.ext hval
  rw [he, measured_terminal_weak_response]

/-- The ordered shared-prefix cap-product receipt supplies the affine packet for
the entire weak square. `hopposite` is the actual common opposite own coframe;
its constant coefficient, not a numeric evaluation, is one. -/
theorem terminal_affine_packet_of_product (q w : ℕ) (a γ : ℕ → K)
    (H P Q : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (last : Fin (w + 1))
    (opposite : ℕ → MvPolynomial (Fin (w + 1)) K) (hopposite : opposite 0 = 1)
    (h : let f := terminalAffineForm (Shields.toeplitzLower γ (w + 1))
            (terminalIncomingBase q w a γ) (terminalResidual H P last)
         ∀ k ≤ q + w, f ∣
           Shields.convCoeff (measuredTerminalCoframe q w a γ Q) opposite k -
             Shields.convCoeff (measuredTerminalCoframe q w a γ P) opposite k) :
    let f := terminalAffineForm (Shields.toeplitzLower γ (w + 1))
      (terminalIncomingBase q w a γ) (terminalResidual H P last)
    ∀ i, f ∣ terminalAffineForm (Shields.toeplitzLower γ (w + 1))
      (terminalIncomingBase q w a γ) (fun j => Q i j - P i j) := by
  dsimp only at h ⊢
  intro i
  have hi : q + i.val ≤ q + w := by omega
  have he := cancel_terminal_product_modulo _ _ _ opposite hopposite _ h (q + i.val) hi
  rw [measured_terminal_coframe_at, measured_terminal_coframe_at] at he
  simpa only [terminalAffineForm, map_sub, sub_mul, Finset.sum_sub_distrib, Matrix.row] using he

/-- At the shared-prefix cap-product entrance, consume the physical affine packet
on the actual square inverse lists. The only observation supplied by the caller
is the displayed cap-product divisibility to the real terminal cut. -/
theorem terminal_incidence_of_measured_product (q w : ℕ) (a γ : ℕ → K)
    (hγ : γ 0 = 1) (H : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (I C₀ I' C' : Finset (Fin (w + 1))) (B : Matrix C₀ I K) (B' : Matrix C' I' K)
    (hw : Fin.last w ∉ I) (hs : I.card = C₀.card) (hs' : I'.card = C'.card)
    (hAB : H.submatrix (Subtype.val : I → Fin (w + 1)) (Subtype.val : C₀ → Fin (w + 1)) * B =
      (1 : Matrix I I K))
    (hBA : B * H.submatrix (Subtype.val : I → Fin (w + 1)) (Subtype.val : C₀ → Fin (w + 1)) =
      (1 : Matrix C₀ C₀ K))
    (hAB' : H.submatrix (Subtype.val : I' → Fin (w + 1)) (Subtype.val : C' → Fin (w + 1)) * B' =
      (1 : Matrix I' I' K))
    (hBA' : B' * H.submatrix (Subtype.val : I' → Fin (w + 1)) (Subtype.val : C' → Fin (w + 1)) =
      (1 : Matrix C' C' K))
    (opposite : ℕ → MvPolynomial (Fin (w + 1)) K) (hopposite : opposite 0 = 1)
    (h : let P := terminalWeakInverse I C₀ B
         let Q := terminalWeakInverse I' C' B'
         let f := terminalAffineForm (Shields.toeplitzLower γ (w + 1))
           (terminalIncomingBase q w a γ) (terminalResidual H P (Fin.last w))
         ∀ k ≤ q + w, f ∣
           Shields.convCoeff (measuredTerminalCoframe q w a γ Q) opposite k -
             Shields.convCoeff (measuredTerminalCoframe q w a γ P) opposite k) :
    (I' = I ∧ C' = C₀) ∨
      (∃ i ∈ I, I' = insert (Fin.last w) (I.erase i) ∧ C' = C₀) ∨
      ∃ c ∉ C₀, I' = insert (Fin.last w) I ∧ C' = insert c C₀ := by
  obtain ⟨G, hG⟩ := terminal_incoming_unit γ w hγ
  apply terminal_incidence_of_affine_dvd H I C₀ I' C' B B' hw hs hs' hAB hBA hAB' hBA' G
    (terminalIncomingBase q w a γ)
  dsimp only
  rw [hG]
  exact terminal_affine_packet_of_product q w a γ H _ _ (Fin.last w) opposite hopposite h

end Incidence

section MatchedSymbols

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

private theorem linearForm_eval_measurement (a v : ι → K) :
    MvPolynomial.eval v (terminalLinearForm a) = a ⬝ᵥ v := by
  simp [terminalLinearForm, dotProduct]

/-- Divisibility by the true affine normal makes the linear row vanish on its
linear kernel. The affine constants need not match: evaluate at two points
on the same affine hyperplane and subtract. -/
theorem terminal_linear_kernel_of_affine_dvd (r s : ι → K) (last : ι)
    (hr : r last = 1) (a b : K)
    (h : C a + terminalLinearForm r ∣ C b + terminalLinearForm s)
    (v : ι → K) (hv : r ⬝ᵥ v = 0) : s ⬝ᵥ v = 0 := by
  have hzero (x : ι → K) (hx : a + r ⬝ᵥ x = 0) : b + s ⬝ᵥ x = 0 := by
    obtain ⟨f, hf⟩ := h
    have he := congrArg (MvPolynomial.eval x) hf
    simpa only [map_mul, map_add, MvPolynomial.eval_C, linearForm_eval_measurement,
      hx, zero_mul] using he
  let x₀ : ι → K := Pi.single last (-a)
  have hx₀ : a + r ⬝ᵥ x₀ = 0 := by
    simp [x₀, dotProduct, Pi.single_apply, mul_ite, hr]
  have hx : a + r ⬝ᵥ (x₀ + v) = 0 := by
    rw [dotProduct_add, hv, add_zero, hx₀]
  have he := hzero (x₀ + v) hx
  rw [dotProduct_add, ← add_assoc, hzero x₀ hx₀, zero_add] at he
  exact he

private theorem terminal_outer_mulVec (u s v : ι → K) :
    Matrix.vecMulVec u s *ᵥ v = (s ⬝ᵥ v) • u := by
  funext i
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, Pi.smul_apply, dotProduct,
    smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The matched cap's affine symbol can contain the native terminal rank-one
contribution in either order. Once the original bordered-product comparison has
supplied this divisibility receipt, it gives the actual solve on the kernel of
the complete terminal residual, without requiring identical preceding forests. -/
theorem terminal_hyperplane_of_matched_cap_symbol
    (G U : (Matrix ι ι K)ˣ) (P Q : Matrix ι ι K) (r native d : ι → K)
    (last : ι) (a : K) (htop : (r ᵥ* (↑G : Matrix ι ι K)) last = 1)
    (h : let ρ := r ᵥ* (↑G : Matrix ι ι K)
         let D := (↑U : Matrix ι ι K) * (Q - P) * (↑G : Matrix ι ι K) +
           Matrix.vecMulVec native ρ
         ∀ i, C a + terminalLinearForm ρ ∣ C (d i) + terminalLinearForm (D.row i))
    (v : ι → K) (hv : r ⬝ᵥ v = 0) : Q *ᵥ v = P *ᵥ v := by
  let g : Matrix ι ι K := ↑G
  let u : Matrix ι ι K := ↑U
  let ρ := r ᵥ* g
  let D := u * (Q - P) * g + Matrix.vecMulVec native ρ
  let x : ι → K := (↑G⁻¹ : Matrix ι ι K) *ᵥ v
  have hgv : g *ᵥ x = v := by
    change (↑G : Matrix ι ι K) *ᵥ ((↑G⁻¹ : Matrix ι ι K) *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  have hρx : ρ ⬝ᵥ x = 0 := by
    have he : (r ᵥ* g) ⬝ᵥ x = r ⬝ᵥ (g *ᵥ x) := by
      simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.row, Matrix.col,
        Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [he, hgv, hv]
  have hDx : D *ᵥ x = 0 := by
    funext i
    change D.row i ⬝ᵥ x = 0
    exact terminal_linear_kernel_of_affine_dvd ρ (D.row i) last htop a (d i) (h i) x hρx
  have hz : u *ᵥ ((Q - P) *ᵥ v) = 0 := by
    change (u * (Q - P) * g + Matrix.vecMulVec native ρ) *ᵥ x = 0 at hDx
    simpa only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, terminal_outer_mulVec,
      hρx, zero_smul, add_zero, hgv] using hDx
  have he := congrArg (fun z => (↑U⁻¹ : Matrix ι ι K) *ᵥ z) hz
  change (↑U⁻¹ : Matrix ι ι K) *ᵥ ((↑U : Matrix ι ι K) *ᵥ ((Q - P) *ᵥ v)) =
    (↑U⁻¹ : Matrix ι ι K) *ᵥ 0 at he
  rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero,
    Matrix.sub_mulVec] at he
  exact sub_eq_zero.mp he

end MatchedSymbols

section QuadraticCut

variable {R : Type*} [CommRing R]

/-- Two selected responses both start at absolute degree `q`, so their product
does not contribute to any actual terminal-window coefficient `q+i` with
`i<q`. This is the quadratic cutoff used before reading the ordered or crossed
affine symbols in `a20local:terminal-spectrum`. -/
theorem terminal_product_no_quadratic (γ η L R' : PowerSeries R) {q i : ℕ} (hi : i < q) :
    PowerSeries.coeff (q + i)
        ((γ + PowerSeries.X ^ q * L) * (η + PowerSeries.X ^ q * R')) =
      PowerSeries.coeff (q + i) (γ * η) + PowerSeries.coeff i (L * η) +
        PowerSeries.coeff i (γ * R') := by
  have he :
      (γ + PowerSeries.X ^ q * L) * (η + PowerSeries.X ^ q * R') =
        γ * η + PowerSeries.X ^ q * (L * η) + PowerSeries.X ^ q * (γ * R') +
          PowerSeries.X ^ (q + q) * (L * R') := by
    rw [pow_add]
    ring
  rw [he]
  simp only [map_add, PowerSeries.coeff_X_pow_mul', if_pos (show q ≤ q + i by omega),
    if_neg (show ¬ q + q ≤ q + i by omega), Nat.add_sub_cancel_left, add_zero]

end QuadraticCut

section Realization

variable {K : Type*} [Field K]

/-- The coefficient of the true terminal raw in the affine anchor form is one.
This is inherited from the actual terminal residual and the constant-one
preceding coframe, not an independent normalization. -/
theorem normalized_terminal_raw_row (w : ℕ) (γ : ℕ → K) (hγ : γ 0 = 1)
    (r : Fin (w + 1) → K) (hr : r (Fin.last w) = 1) :
    (r ᵥ* Shields.toeplitzLower γ (w + 1)) (Fin.last w) = 1 := by
  change (∑ i : Fin (w + 1), r i * Shields.toeplitzLower γ (w + 1) i (Fin.last w)) = 1
  rw [Finset.sum_eq_single (Fin.last w)]
  · rw [Shields.toeplitzLower_apply, if_pos le_rfl, Nat.sub_self, hγ, hr, one_mul]
  · intro i _ hi
    have hn : ¬ (Fin.last w).val ≤ i.val := by
      intro he
      apply hi
      apply Fin.ext
      have hi' := i.isLt
      change w ≤ i.val at he
      change i.val = w
      omega
    rw [Shields.toeplitzLower_apply, if_neg hn, mul_zero]
  · simp

/-- Converse on the same measured incoming column: an actual realized candidate
square, with its true inverse, has a coframe difference divisible by the entire
terminal equation. The candidate inverse and its regularity are supplied by
`TerminalEdit.realizes_modulo` on the literal edited flags. -/
theorem measured_terminal_candidate_dvd {q w r : ℕ} (a γ : ℕ → K)
    (H : Fin (w + 1) → Fin (w + 1) → MvPolynomial (Fin (w + 1)) K)
    {I C₀ J D : Finset (Fin (w + 1))}
    (hJ : J ⊆ insert (Fin.last w) I) (hD : C₀ ⊆ D)
    (rows cols : Fin r → Fin (w + 1))
    (hrows : Finset.univ.image rows = J) (hcols : Finset.univ.image cols = D)
    (hcols_inj : Function.Injective cols)
    (B : Matrix (Fin r) (Fin r) (MvPolynomial (Fin (w + 1)) K))
    (hB : B * (Matrix.of fun i j => H (rows i) (cols j)) = 1)
    (x : Fin (w + 1) → MvPolynomial (Fin (w + 1)) K) (hx : ∀ j ∉ C₀, x j = 0)
    (hsolve : ∀ i ∈ I, terminalRowEquation H C₀ (measuredTerminalIncoming q w a γ) x i = 0)
    (hw : Fin.last w ∉ I) :
    ∀ j : Fin r, terminalRowEquation H C₀ (measuredTerminalIncoming q w a γ) x (Fin.last w) ∣
      -(B *ᵥ (measuredTerminalIncoming q w a γ ∘ rows)) j - x (cols j) :=
  terminal_candidate_solve_dvd H hJ hD rows cols hrows hcols hcols_inj B hB
    (measuredTerminalIncoming q w a γ) x hx hsolve hw

end Realization

end SkewRestorationBash
