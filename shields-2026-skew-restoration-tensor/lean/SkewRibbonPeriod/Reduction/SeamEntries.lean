-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/SeamEntries.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/SeamEntries.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/SeamEntries.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.ClassTopSeam
import SkewRibbonPeriod.Reduction.SeamDet

/-!
# The entries of the top-degree matrix by band and residue

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, subsection "The whole marked-band determinant"): "The complete degree-`L`
determinant is therefore obtained by zeroing just the residue-inversion entries ... Keep only
`x_j = h_{jg+u}` among the high variables, while keeping every low variable physical."

For a row beta `a g + r` and a column beta `b g + s` (`r, s < g`):

* `topE_same_quot`: in one band (`a = b`) the entry is the specialization of `h_{r - s}`;
* `topE_split`: below the band (`b < a`, `s ≤ r`) it is the port `x_{a-b}` when `r - s = u`, and
  zero otherwise;
* `evalHn_complete_low`: a low generator specializes free of the high variables, through
  `portPsi : Λ → K`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open MvPolynomial Matrix SkewJacobiNegative SkewGluing

section Entries

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- **One band**: the entry is the specialized complete generator. -/
theorem topE_same_quot {g : ℕ} (u : ℕ) (lo x : ℕ → K) {β γ : ℕ}
    (h : β / g = γ / g) :
    topE g u lo x β γ = evalHn g u lo x (complete ((β : ℤ) - γ)) := by
  rw [evalHn_complete]
  have h1 := Nat.div_add_mod β g
  have h2 := Nat.div_add_mod γ g
  rw [h] at h1
  unfold topE
  by_cases hlt : β < γ
  · have : (β : ℤ) - γ < 0 := by omega
    simp [hlt, this]
  · have hr : ¬ β % g < γ % g := by omega
    have : ¬ ((β : ℤ) - γ < 0) := by omega
    have e : ((β : ℤ) - γ).toNat = β - γ := by omega
    simp [hlt, hr, this, e]

omit [Algebra ℚ K] in
/-- **Below the band**: the port `x_{a-b}` at residue difference `u`, and zero otherwise. -/
theorem topE_split {g u : ℕ} (lo x : ℕ → K) {a r b s : ℕ} (hr : r < g) (hs : s < g)
    (hle : s ≤ r) (hab : b < a) :
    topE g u lo x (a * g + r) (b * g + s) = if r - s = u then x (a - b) else 0 := by
  have hg : 0 < g := by omega
  have h1 : (b + 1) * g ≤ a * g := Nat.mul_le_mul_right g hab
  have e1 : (b + 1) * g = b * g + g := by ring
  have e2 : a * g + r - (b * g + s) = (a - b) * g + (r - s) := by
    rw [Nat.sub_mul]; omega
  have h3 : (a - b) * g + (r - s) ≠ 0 := by
    have : 1 ≤ a - b := by omega
    have : g ≤ (a - b) * g := Nat.le_mul_of_pos_left g (by omega)
    omega
  have h4 : ¬ (a - b) * g + (r - s) < g := by
    have : g ≤ (a - b) * g := Nat.le_mul_of_pos_left g (by omega)
    omega
  unfold topE hn
  rw [band_mod hr, band_mod hs, e2, band_mod (show r - s < g by omega),
    band_div (show r - s < g by omega)]
  have h5 : ¬ a * g + r < b * g + s := by omega
  have h6 : ¬ r < s := by omega
  simp only [h5, h6, or_self, ↓reduceIte, h3, h4]

/-- The specialization of `Λ` free of the high variables: `h_m ↦ h_m` in the constants. -/
noncomputable def portPsi : Lambda →+* PortK :=
  portEmb.comp ((MvPolynomial.C : PortField →+* PortPoly).comp (algebraMap Lambda PortField))

theorem portPsi_injective : Function.Injective portPsi := by
  unfold portPsi
  refine (IsFractionRing.injective PortPoly PortK).comp ?_
  exact (MvPolynomial.C_injective ℕ PortField).comp (IsFractionRing.injective Lambda PortField)

/-- **A low generator specializes free of the high variables.** -/
theorem evalHn_complete_low {g u : ℕ} {k : ℤ} (hk : k < g) :
    evalHn g u portLo portX (complete k) = portPsi (complete k) := by
  rcases lt_trichotomy k 0 with h | rfl | h
  · simp [h]
  · simp
  · rw [evalHn_complete, complete_of_pos h]
    have hk0 : k.toNat ≠ 0 := by omega
    have hkg : k.toNat < g := by omega
    simp only [show ¬ k < 0 by omega, ↓reduceIte, hn, hk0, hkg, portLo, portC, portPsi,
      RingHom.comp_apply]
    have e : Nat.toPNat' k.toNat = ⟨k.toNat, by omega⟩ :=
      PNat.eq (by rw [Nat.toPNat'_coe]; simp [Nat.pos_of_ne_zero hk0])
    rw [e]

/-- The inverse of a matrix commutes with a map of fields. -/
theorem map_inv_of_field {F E : Type*} [Field F] [Field E] {n : Type*} [Fintype n] [DecidableEq n]
    (f : F →+* E) (M : Matrix n n F) : (M.map f)⁻¹ = M⁻¹.map f := by
  have h1 := f.map_det M
  have h2 := f.map_adjugate M
  ext i j
  rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_eq_inv', Ring.inverse_eq_inv']
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  rw [← RingHom.mapMatrix_apply, ← h1, ← h2, RingHom.mapMatrix_apply, Matrix.map_apply,
    map_mul, map_inv₀]

end Entries

end SkewRibbonPeriod
