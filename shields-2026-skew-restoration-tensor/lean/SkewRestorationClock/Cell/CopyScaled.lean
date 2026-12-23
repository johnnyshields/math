/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyScaled.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.CopyDriver

/-!
# The driver for a rational basis vector

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal
head» (`eq:free-first`): "Take `u` in the basis `e_j - ρ(e_j) e_w` of `R_0` ... The matrices and
the basis use only letters through `w < S`, so the equality lifts to the original field."

The basis vectors of `R_0` have coefficients `ρ_j / ρ_w` in `Frac Λ`, and a `Λ`-valued derivation
`D₀` with `IsVariation (extendDer D₀) m jtSeries (z^p b)` exists only when the coefficients of
`z^p b` lie in `Λ`.  `exists_letterFree_integral_multiple` gives a letter-free integral multiple
`b' = den • b`; `freeFirst_vec_of_border_data_rat` runs the border chain with the driver
`z^p b'` (`exists_driver_vec`) and concludes `B_1^σ b = T_σ b` for the rational `b`
(`freeFirst_of_scaled`).  The tangency input is stated for every driver derivation of `z^p b'`
(`htan`), so no existence of a `Λ`-valued derivation for a rational `b` is assumed.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Grid SkewRestorationClock.Ribbon Matrix PowerSeries MvPolynomial

theorem notMem_vars_prod {S : ℕ+} {ι : Type*} (s : Finset ι) (f : ι → Lambda)
    (h : ∀ i ∈ s, S ∉ (f i).vars) : S ∉ (∏ i ∈ s, f i).vars := by
  intro hS
  have hS' := (MvPolynomial.vars_prod (s := s) (f := f)) hS
  obtain ⟨i, hi, hv⟩ := Finset.mem_biUnion.1 hS'
  exact h i hi hv

/-- **A letter-free integral multiple of a letter-free vector.** -/
theorem exists_letterFree_integral_multiple {S : ℕ+} {w : ℕ} (b : Fin (w + 1) → LambdaField)
    (hb : ∀ i, LetterFree S (b i)) :
    ∃ den : Lambda, den ≠ 0 ∧ S ∉ den.vars ∧ ∃ b' : Fin (w + 1) → Lambda,
      (∀ i, algebraMap Lambda LambdaField (b' i) = algebraMap Lambda LambdaField den * b i) ∧
        ∀ i, S ∉ (b' i).vars := by
  classical
  choose a c ha hc hc0 hab using hb
  refine ⟨∏ i, c i, Finset.prod_ne_zero_iff.2 fun i _ => hc0 i,
    notMem_vars_prod _ _ fun i _ => hc i,
    fun i => a i * ∏ j ∈ Finset.univ.erase i, c j, fun i => ?_, fun i => ?_⟩
  · rw [← Finset.mul_prod_erase Finset.univ c (Finset.mem_univ i)]
    simp only [map_mul, ← hab i]
    ring
  · intro hS
    obtain hS' := MvPolynomial.vars_mul _ _ hS
    rcases Finset.mem_union.1 hS' with h | h
    · exact ha i h
    · exact notMem_vars_prod _ _ (fun j _ => hc j) h

/-- **`B_1^σ b = T_σ b` for a rational letter-free `b`**, with the driver of an integral multiple.
The tangency `htan` is the input for every driver derivation of `z^p b'`, `b' ∈ Λ^{w+1}` a
multiple of `b` by a nonzero element of `Λ`. -/
theorem freeFirst_vec_of_border_data_rat {f : Lambda} (hf : Prime f) {S : ℕ+} {w : ℕ}
    {W : LambdaField⟦X⟧} {m n₁ n₂ t₁ t₂ s₁ s₂ p d : ℕ} [NeZero n₁] [NeZero n₂]
    (hp0 : 0 < p)
    (B₁ : BorderHeads jtSeries m n₁ t₁ s₁) (B₂ : BorderHeads jtSeries m n₂ t₂ s₂)
    (hpt₁ : p + w ≤ t₁) (hps₁ : p + w ≤ s₁) (hpt₂ : p + w ≤ t₂) (hps₂ : p + w ≤ s₂)
    (hd : p + w ≤ d) (hdm : d ≤ m)
    (hreg₁ : RegSer f d (gOf m jtSeries B₁.Z)) (hreg₂ : RegSer f d (gOf m jtSeries B₂.Z))
    (hG : SmallTo f d (gOf m jtSeries B₁.Z - gOf m jtSeries B₂.Z))
    (E : EndHeads LambdaField w W) (B1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (σ : ℤˣ) (b : Fin (w + 1) → LambdaField)
    (htan : ∀ b' : Fin (w + 1) → Lambda,
      (∃ den : Lambda, den ≠ 0 ∧ ∀ i, algebraMap Lambda LambdaField (b' i) =
        algebraMap Lambda LambdaField den * b i) →
      ∀ D₀ : Derivation ℤ Lambda Lambda,
        IsVariation (extendDer D₀) m jtSeries (PowerSeries.X ^ p *
          ofVec w (fun i => algebraMap Lambda LambdaField (b' i))) →
        FSmall f (algebraMap Lambda LambdaField (D₀ f)))
    (hmate : B₂.headSum p w hpt₂ hps₂ *ᵥ b = B1 σ *ᵥ b + E.T (-σ) *ᵥ b)
    (hsrc : B₁.headSum p w hpt₁ hps₁ *ᵥ b = (E.T 1 + E.T (-1)) *ᵥ b)
    (hlift : ∀ x : LambdaField, LetterFree S x → FSmall f x → x = 0)
    (hB : ∀ i j, LetterFree S (B1 σ i j)) (hT : ∀ τ i j, LetterFree S (E.T τ i j))
    (hb : ∀ i, LetterFree S (b i)) :
    B1 σ *ᵥ b = E.T σ *ᵥ b := by
  obtain ⟨den, hden, hdenS, b', hb'1, hb'S⟩ := exists_letterFree_integral_multiple b hb
  obtain ⟨D₀, hvar⟩ := exists_driver_vec p hp0 b'
  have hD := htan b' ⟨den, hden, hb'1⟩ D₀ (hvar m)
  set bI : Fin (w + 1) → LambdaField := fun i => algebraMap Lambda LambdaField (b' i) with hbIdef
  have hc0 : algebraMap Lambda LambdaField den ≠ 0 := fun h =>
    hden ((IsFractionRing.injective Lambda LambdaField) (by rw [h, map_zero]))
  have hbI : bI = algebraMap Lambda LambdaField den • b := funext fun i => by
    simp only [hbIdef, hb'1 i, Pi.smul_apply, smul_eq_mul]
  have hmateI : B₂.headSum p w hpt₂ hps₂ *ᵥ bI = B1 σ *ᵥ bI + E.T (-σ) *ᵥ bI := by
    rw [hbI, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, hmate, smul_add]
  have hsrcI : B₁.headSum p w hpt₁ hps₁ *ᵥ bI = (E.T 1 + E.T (-1)) *ᵥ bI := by
    rw [hbI, Matrix.mulVec_smul, Matrix.mulVec_smul, hsrc]
  have hbIf : ∀ i, LetterFree S (bI i) := fun i =>
    ⟨b' i, 1, hb'S i, by simp, one_ne_zero, by simp [hbIdef]⟩
  have hloc : SkewRestorationClock.Compensation.LocDer f (extendDer D₀) := fun a => by
    rw [extendDer_algebraMap]
    exact FLoc.algebraMap' hf _
  have hD' : FSmall f (extendDer D₀ (algebraMap Lambda LambdaField f)) := by
    rw [extendDer_algebraMap]
    exact hD
  have key := freeFirst_vec_of_border_data hf B₁ B₂ hpt₁ hps₁ hpt₂ hps₂ hd hdm hreg₁ hreg₂ hG E B1
    σ bI (extendDer D₀) hloc hD' (hvar m) hmateI hsrcI hlift hB hT hbIf
  exact freeFirst_of_scaled hc0 (by rw [← hbI]; exact key)

end SkewRestorationClock.Cell
