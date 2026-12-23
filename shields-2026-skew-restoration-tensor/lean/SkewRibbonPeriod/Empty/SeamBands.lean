-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/SeamBands.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/SeamBands.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/SeamBands.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.ResidueTop
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The band blocks of the top band

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, proof of `lem:empty-seams`, `eq:empty-floor`): "The residue-zero rows exhaust
residue-zero columns; every other nonnegative label has nonnegative band displacement, and the
total of those displacements is zero.  Consequently every nonselected edge stays in its original
body band."

The band key of a label `x` is `⊥` at residue zero and the band `⌊x/g⌋` otherwise.  In the masked
board of `bandTop_boardDet` a nonzero entry never raises the key from row to column, and entries
of equal key are unmasked.  So when the labels have equal key counts, the top band is `±` the
product of the square key blocks (`bandTop_boardDet_bands`): the residue-zero block, whose entries
are `h_{gk}`, and one block per open band, whose entries are `h_k` with `k < g`.

`eq_C_mul_of_mul_eq` separates variables: if `P₁ Q₁ = P₂ Q₂` with `P₁, P₂ ≠ 0` supported on a set
of variables `S` and `Q₁, Q₂` supported off it, then `Q₁` is a nonzero constant multiple of `Q₂`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset MvPolynomial

variable {s : ℕ}

/-- **Key blocks of the masked board.**  If a nonzero masked entry never has a column key above its
row key, entries of equal key are unmasked, and `τ` matches the column keys to the row keys, then
the masked determinant is `sign τ` times the product of the key blocks. -/
theorem residueTopMat_det_keys {α : Type*} [LinearOrder α] (g : ℕ) (X Y : Fin s → ℤ)
    (κ : ℤ → α) (τ : Equiv.Perm (Fin s)) (hτ : ∀ i, κ (Y (τ i)) = κ (X i))
    (hmono : ∀ x y, ¬ x % (g : ℤ) < y % (g : ℤ) → complete (x - y) ≠ 0 → κ y ≤ κ x)
    (hsame : ∀ x y, κ x = κ y → x % (g : ℤ) < y % (g : ℤ) → complete (x - y) = 0) :
    (residueTopMat g X Y).det = Equiv.Perm.sign τ *
      ∏ a ∈ univ.image (fun i => OrderDual.toDual (κ (X i))),
        ((boardMat X (Y ∘ τ)).toSquareBlock (fun i => OrderDual.toDual (κ (X i))) a).det := by
  classical
  set b : Fin s → αᵒᵈ := fun i => OrderDual.toDual (κ (X i)) with hb
  have hsub : (residueTopMat g X Y).submatrix id τ = (residueTopMat g X (Y ∘ τ)) := by
    ext i j; simp [residueTopMat]
  have htri : (residueTopMat g X (Y ∘ τ)).BlockTriangular b := by
    intro i j hij
    simp only [residueTopMat, Matrix.of_apply, Function.comp_apply]
    split_ifs with h
    · rfl
    · by_contra hne
      have := hmono _ _ h hne
      rw [hτ] at this
      exact absurd hij (not_lt.mpr this)
  have hblk : ∀ a, (residueTopMat g X (Y ∘ τ)).toSquareBlock b a =
      (boardMat X (Y ∘ τ)).toSquareBlock b a := by
    intro a
    refine Matrix.ext fun ⟨i, hi⟩ ⟨j, hj⟩ => ?_
    simp only [Matrix.toSquareBlock_def, Matrix.of_apply, residueTopMat, boardMat,
      Function.comp_apply]
    have hk : κ (X i) = κ (Y (τ j)) := by
      rw [hτ]; exact OrderDual.toDual.injective (hi.trans hj.symm)
    split_ifs with h
    · exact (hsame _ _ hk h).symm
    · rfl
  have hdet := htri.det
  simp only [hblk] at hdet
  have hp := Matrix.det_permute' τ (residueTopMat g X Y)
  rw [hsub, hdet] at hp
  have hs : (Equiv.Perm.sign τ : CompleteRing) * Equiv.Perm.sign τ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  calc (residueTopMat g X Y).det = (Equiv.Perm.sign τ : CompleteRing) * Equiv.Perm.sign τ *
        (residueTopMat g X Y).det := by rw [hs, one_mul]
    _ = _ := by rw [mul_assoc, ← hp]

/-- The band key: `⊥` at residue zero, the band `⌊x/g⌋` otherwise. -/
def bandKey (g : ℕ) (x : ℤ) : WithBot ℤ :=
  if x % (g : ℤ) = 0 then ⊥ else ((x / (g : ℤ) : ℤ) : WithBot ℤ)

theorem bandKey_mono {g : ℕ} (hg : 0 < g) (x y : ℤ) (hr : ¬ x % (g : ℤ) < y % (g : ℤ))
    (hne : complete (x - y) ≠ 0) : bandKey g y ≤ bandKey g x := by
  have hxy : y ≤ x := by
    by_contra h
    exact hne (complete_of_neg (by omega))
  unfold bandKey
  have hg' : (0 : ℤ) < g := by exact_mod_cast hg
  have hy0 := Int.emod_nonneg y hg'.ne'
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact bot_le
  · omega
  · exact WithBot.coe_le_coe.mpr (Int.ediv_le_ediv hg' hxy)

theorem bandKey_same {g : ℕ} (hg : 0 < g) (x y : ℤ) (hk : bandKey g x = bandKey g y)
    (hr : x % (g : ℤ) < y % (g : ℤ)) : complete (x - y) = 0 := by
  have hg' : (0 : ℤ) < g := by exact_mod_cast hg
  have hx0 := Int.emod_nonneg x hg'.ne'
  unfold bandKey at hk
  split_ifs at hk with h1 h2 h2
  · omega
  · exact absurd hk.symm (WithBot.coe_ne_bot)
  · exact absurd hk WithBot.coe_ne_bot
  · have e : x / (g : ℤ) = y / (g : ℤ) := WithBot.coe_injective hk
    apply complete_of_neg
    have := Int.emod_add_mul_ediv x g
    have := Int.emod_add_mul_ediv y g
    rw [e] at *
    linarith

/-- **Matching by fiber counts.**  Two labelings with the same key counts are matched by a
permutation. -/
theorem exists_perm_key {α : Type*} [DecidableEq α] (κ : ℤ → α) (X Y : Fin s → ℤ)
    (h : ∀ a, (univ.filter fun i => κ (X i) = a).card =
      (univ.filter fun j => κ (Y j) = a).card) :
    ∃ τ : Equiv.Perm (Fin s), ∀ i, κ (Y (τ i)) = κ (X i) := by
  classical
  have e : ∀ a, {i // κ (X i) = a} ≃ {j // κ (Y j) = a} := fun a =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact h a)
  exact ⟨Equiv.ofFiberEquiv e, fun i => Equiv.ofFiberEquiv_map e i⟩

/-- **`eq:empty-floor`, the band blocks.**  When the residue-zero labels and the labels of every
open band are equinumerous on the two sides, the top band of the board determinant is `±` the
product of the band-key blocks: the residue-zero block and the blocks of the open bands. -/
theorem bandTop_boardDet_bands {g : ℕ} (hg : 0 < g) (X Y : Fin s → ℤ)
    (h : ∀ a, (univ.filter fun i => bandKey g (X i) = a).card =
      (univ.filter fun j => bandKey g (Y j) = a).card) :
    ∃ τ : Equiv.Perm (Fin s), (∀ i, bandKey g (Y (τ i)) = bandKey g (X i)) ∧
      weightedHomogeneousComponent (bandW g) (bandTopDeg g X Y) (boardDet X Y) =
        Equiv.Perm.sign τ * ∏ a ∈ univ.image (fun i => OrderDual.toDual (bandKey g (X i))),
          ((boardMat X (Y ∘ τ)).toSquareBlock
            (fun i => OrderDual.toDual (bandKey g (X i))) a).det := by
  obtain ⟨τ, hτ⟩ := exists_perm_key (bandKey g) X Y h
  refine ⟨τ, hτ, ?_⟩
  rw [bandTop_boardDet hg]
  exact residueTopMat_det_keys g X Y (bandKey g) τ hτ (bandKey_mono hg) (bandKey_same hg)

/-! ### Separation of variables -/

/-- The partial evaluation at `x` of the variables in `S`: it sends a polynomial supported on `S`
to the constant `eval x P` and fixes a polynomial supported off `S`. -/
noncomputable def partialEval (S : Set ℕ+) (x : ℕ+ → ℚ) : CompleteRing →ₐ[ℚ] CompleteRing :=
  open Classical in aeval fun i => if i ∈ S then C (x i) else X i

theorem partialEval_on {S : Set ℕ+} (x : ℕ+ → ℚ) {P : CompleteRing} (hP : P ∈ supported ℚ S) :
    partialEval S x P = C (eval x P) := by
  classical
  rw [mem_supported] at hP
  have := hom_congr_vars (f₁ := (partialEval S x).toRingHom) (f₂ := C.comp (eval x))
    (p₁ := P) (p₂ := P) (by ext; simp [partialEval]) (fun i hi _ => by
      have : i ∈ S := hP hi
      simp [partialEval, this]) rfl
  simpa using this

theorem partialEval_off {S : Set ℕ+} (x : ℕ+ → ℚ) {Q : CompleteRing} (hQ : Q ∈ supported ℚ Sᶜ) :
    partialEval S x Q = Q := by
  classical
  rw [mem_supported] at hQ
  have := hom_congr_vars (f₁ := (partialEval S x).toRingHom) (f₂ := RingHom.id _)
    (p₁ := Q) (p₂ := Q) (by ext; simp [partialEval]) (fun i hi _ => by
      have : i ∉ S := hQ hi
      simp [partialEval, this]) rfl
  simpa using this

/-- **Separation of variables.**  If `P₁ Q₁ = P₂ Q₂` with `P₁, P₂ ≠ 0` supported on `S` and `Q₁`,
`Q₂` supported off `S`, then `Q₁ = c Q₂` for a nonzero rational `c`. -/
theorem eq_C_mul_of_mul_eq {S : Set ℕ+} {P₁ P₂ Q₁ Q₂ : CompleteRing}
    (hP₁ : P₁ ∈ supported ℚ S) (hP₂ : P₂ ∈ supported ℚ S) (hQ₁ : Q₁ ∈ supported ℚ Sᶜ)
    (hQ₂ : Q₂ ∈ supported ℚ Sᶜ) (h₁ : P₁ ≠ 0) (h₂ : P₂ ≠ 0) (h : P₁ * Q₁ = P₂ * Q₂) :
    ∃ c : ℚ, c ≠ 0 ∧ Q₁ = C c * Q₂ := by
  obtain ⟨x, hx⟩ : ∃ x : ℕ+ → ℚ, eval x (P₁ * P₂) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : P₁ * P₂ = 0 := MvPolynomial.funext fun x => by rw [hcon x, map_zero]
    exact mul_ne_zero h₁ h₂ this
  rw [map_mul] at hx
  have ha₁ : eval x P₁ ≠ 0 := left_ne_zero_of_mul hx
  have ha₂ : eval x P₂ ≠ 0 := right_ne_zero_of_mul hx
  have e := congrArg (partialEval S x) h
  rw [map_mul, map_mul, partialEval_on x hP₁, partialEval_on x hP₂, partialEval_off x hQ₁,
    partialEval_off x hQ₂] at e
  refine ⟨eval x P₂ / eval x P₁, div_ne_zero ha₂ ha₁, ?_⟩
  have : C (eval x P₁) * Q₁ = C (eval x P₁) * (C (eval x P₂ / eval x P₁) * Q₂) := by
    rw [e, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ ha₁]
  exact mul_left_cancel₀ (by simpa using ha₁) this

end SkewRibbonPeriod
