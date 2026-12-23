/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadBorder.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.ResidueConj
import SkewRestorationClock.Operators.HeadBlocks

/-!
# The principal `𝒦`-block of a spanning head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): "Take the residue of the entire principal `𝒦`-block at `χ_C = 0`.
By `eq:border` it is the outer product of `U_C/U^+` and the reversed `U_{C^*}/U^-`."

* `head_eq_borderInv`: a head whose selection is the proper selection `(C', I')` with the corner
  seats `0` and `w` restored is the bordered inverse of the proper inverse.
* `blk_kOp`: the principal block of `𝒦 = M_{1/U} L M_{1/U'}` at a window with cuts on both sides is
  the `𝒦` of the local block (`kOp` of `blk L`), with the multipliers truncated to the window.
* `blk_antiT`: the block of the antidiagonal transpose is the antidiagonal transpose of the block
  of the reflected window.
* `residue_head_kOp`: the expansion of the principal `𝒦`-block of a spanning head at the pole.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries Finset

section Head

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n] (M L' L : Matrix n n K)
  (a b : n) {C' I' : Finset n}

/-- A padded inverse of the bordered selection is the bordered inverse of the proper one. -/
theorem head_eq_borderInv (hL' : IsPaddedInverse M L' C' I') (ha : a ∉ C') (hb : b ∉ I')
    (hL : IsPaddedInverse M L (insert a C') (insert b I')) : L = borderInv M L' a b :=
  hL.unique (isPaddedInverse_borderInv (a := a) (b := b) hL' ha hb
    (borderChi_ne_zero (a := a) (b := b) hL' ha hb ⟨L, hL⟩))

end Head

section Block

variable {K : Type*} [Field K] {m : ℕ}

theorem blk_kOp (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (U U' : K⟦X⟧) (hU : constantCoeff U ≠ 0)
    {a w : ℕ} (hw : a + (w + 1) ≤ m + 1) (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1))) :
    blk (kOp L U U') a a (w + 1) = kOp (blk L a a (w + 1)) U U' := by
  have h1 : U'⁻¹ * U⁻¹ * U = U'⁻¹ := by
    rw [mul_assoc, PowerSeries.inv_mul_cancel U hU, mul_one]
  have e1 : kOp L U U' = projOpOf L (U'⁻¹ * U⁻¹) U := by
    unfold kOp projOpOf
    rw [mul_assoc U'⁻¹ U⁻¹ U] at *
    rw [PowerSeries.inv_mul_cancel U hU, mul_one]
  rw [e1, blk_projOpOf L _ U hw hc1 hc2, mul_assoc U'⁻¹ U⁻¹ U,
    PowerSeries.inv_mul_cancel U hU, mul_one]
  rfl

theorem blk_antiT (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) {a a' ℓ : ℕ} (h : a + ℓ + a' = m + 1) :
    blk (antiT L) a' a' ℓ = antiT (blk L a a ℓ) := by
  ext i j
  have hi := i.2
  have hj := j.2
  simp only [blk, Matrix.of_apply, antiT_apply]
  have e1 : ext (antiT L) (a' + (i : ℕ)) (a' + (j : ℕ)) =
      antiT L ⟨a' + i, by omega⟩ ⟨a' + j, by omega⟩ := ext_fin _ ⟨a' + i, by omega⟩ ⟨a' + j, by omega⟩
  rw [e1, antiT_apply]
  have e2 : ext L (a + ((j.rev : Fin ℓ) : ℕ)) (a + ((i.rev : Fin ℓ) : ℕ)) =
      L ⟨a + (j.rev : Fin ℓ), by simp only [Fin.val_rev]; omega⟩
        ⟨a + (i.rev : Fin ℓ), by simp only [Fin.val_rev]; omega⟩ :=
    ext_fin _ ⟨a + (j.rev : Fin ℓ), by simp only [Fin.val_rev]; omega⟩
      ⟨a + (i.rev : Fin ℓ), by simp only [Fin.val_rev]; omega⟩
  rw [e2]
  congr 1 <;> (apply Fin.ext; simp only [Fin.val_rev]; omega)

/-- **The principal `𝒦`-block of a spanning head** is the conjugated bordered inverse: the window
`[a, a + w]` has cuts on both sides, its selection is the proper selection `(C', I')` with the
corner seats `0` and `w` restored, and `L'` is the proper padded inverse. -/
theorem blk_kOp_eq {H : K⟦X⟧} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (U U' : K⟦X⟧)
    (hU : constantCoeff U ≠ 0) {a w : ℕ} (hw : a + (w + 1) ≤ m + 1) (hc1 : IsCut L a)
    (hc2 : IsCut L (a + (w + 1))) {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m H) L C I) (L' : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    {C' I' : Finset (Fin (w + 1))} (hL' : IsPaddedInverse (mulMat w H) L' C' I')
    (h0 : (0 : Fin (w + 1)) ∉ C') (hl : Fin.last w ∉ I')
    (hC : (Finset.univ.filter fun j => winEmb a w hw j ∈ C) = insert 0 C')
    (hI : (Finset.univ.filter fun j => winEmb a w hw j ∈ I) = insert (Fin.last w) I') :
    blk (kOp L U U') a a (w + 1) =
      mulMat w U⁻¹ * borderInv (mulMat w H) L' 0 (Fin.last w) * mulMat w U'⁻¹ := by
  have hb := isPaddedInverse_blk hL hw hc1 hc2
  rw [hC, hI] at hb
  rw [blk_kOp L U U' hU hw hc1 hc2, kOp,
    head_eq_borderInv (mulMat w H) L' _ (0 : Fin (w + 1)) (Fin.last w) hL' h0 hl hb]

/-- **The residue of the principal `𝒦`-block of a spanning head at the pole.** -/
theorem residue_head_kOp {F : Type*} [Field F] {H : K⟦X⟧}
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (U U' : K⟦X⟧)
    (hU : constantCoeff U ≠ 0) {a w : ℕ} (hw : a + (w + 1) ≤ m + 1) (hc1 : IsCut L a)
    (hc2 : IsCut L (a + (w + 1))) {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m H) L C I) (L' : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    {C' I' : Finset (Fin (w + 1))} (hL' : IsPaddedInverse (mulMat w H) L' C' I')
    (h0 : (0 : Fin (w + 1)) ∉ C') (hl : Fin.last w ∉ I')
    (hC : (Finset.univ.filter fun j => winEmb a w hw j ∈ C) = insert 0 C')
    (hI : (Finset.univ.filter fun j => winEmb a w hw j ∈ I) = insert (Fin.last w) I')
    (ι : K →+* LaurentSeries F)
    (π q lam : Fin (w + 1) → Fin (w + 1) → PowerSeries F) (υ ω : Fin (w + 1) → PowerSeries F)
    (γ : PowerSeries F)
    (hP : ∀ i k, ι (mulMat w U⁻¹ i k) = ofPowerSeries ℤ F (π i k))
    (hQ : ∀ l j, ι (mulMat w U'⁻¹ l j) = ofPowerSeries ℤ F (q l j))
    (hLr : ∀ k l, ι (L' k l) = ofPowerSeries ℤ F (lam k l))
    (hu : ∀ k, ι (borderU (mulMat w H) L' 0 k) = ofPowerSeries ℤ F (υ k))
    (hw' : ∀ l, ι (borderW (mulMat w H) L' (Fin.last w) l) = ofPowerSeries ℤ F (ω l))
    (hχ : ι (borderChi (mulMat w H) L' 0 (Fin.last w)) =
      single (1 : ℤ) (1 : F) * ofPowerSeries ℤ F γ)
    (hγ : constantCoeff γ ≠ 0) (i j : Fin (w + 1)) :
    ι (blk (kOp L U U') a a (w + 1) i j) =
      ofPowerSeries ℤ F (∑ k, ∑ l, π i k * lam k l * q l j) +
        single (-1 : ℤ) (1 : F) * ofPowerSeries ℤ F
          (γ⁻¹ * (∑ k, π i k * υ k) * (∑ l, ω l * q l j)) := by
  rw [blk_kOp_eq L U U' hU hw hc1 hc2 hL L' hL' h0 hl hC hI]
  exact residue_conj (mulMat w H) L' 0 (Fin.last w) ι (mulMat w U⁻¹) (mulMat w U'⁻¹) π q lam υ ω γ
    hP hQ hLr hu hw' hχ hγ i j

end Block

end SkewRestorationClock.Operators
