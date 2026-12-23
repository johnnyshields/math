/-
[COPIED] from edrei-spectral-classification/lean/EdreiClass/Transfer.lean

# The exterior transfer block

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §\ref{subsec:setup-quoted}
(`eq:K-nk`, `thm:transfer`, `eq:operator-det`) and the transfer determinant of
§\ref{subsec:functor-logistic} (`eq:reconstructed-fugacity-polynomial`).

Proved here:

* The principal-minor expansion `det(Id + ξ M) = ∑_J ξ^{|J|} det M[J,J]`, over an
  arbitrary commutative ring, with the nonnegativity of every coefficient for a totally
  nonnegative `M`.
* `eq:K-nk` — the transfer block itself.  `DualJacobiTrudi` builds the window `T_{n,k}`
  and the shift `S_n^k` transposed (`symbolWindow`, `shiftPowTr`), so `transferBlock` is
  the transpose of the paper's `\what K_{n,k}`; determinants, spectra and total
  nonnegativity are unaffected.
* `eq:operator-det` — the pencil determinant `det(p W + q S^k)` reduces to
  `det W · p^k · det(p Id_m + (-1)^k q K̂)`, by checkerboard conjugation and a
  block-triangular split.
* `thm:transfer` — that `K̂` is totally nonnegative and nonsingular, and the even-`k`
  branch, that every finite nontrivial zero `λ/(λ-1)` lies outside `[0,1]`.
* `eq:reconstructed-fugacity-polynomial` — for odd `k`, `𝒵_{n,k}(ξ) = det(Id_m + ξ K̂)`
  cleared of the division by `Δ_{n,k}`, and its principal-minor expansion with every
  coefficient nonnegative.

Not proved: that `K̂` is oscillatory.  `OscillatoryCriterion` records the three
Gantmacher–Krein hypotheses.  `oscillatoryCriterion_transferBlock_of_minors` proves two of
them and reduces the third to a single hypothesis about `W` itself: positivity of the
deleted-row/deleted-column minors at adjacent index pairs, which is what the skew-hook
estimate supplies.  That estimate, and the implication criterion ⟹ oscillatory, are
outside this module.

The scalar fugacity coordinate `s(p) = -(1-p)/p` of `eq:fugacity-map`, the logistic
correspondence `λ ↦ λ/(1+λ)` of `eq:logistic-spectrum`, and the fugacity zeros `-1/λ_j`
of `eq:reconstructed-fugacity-zeros` are `MomentToeplitz`'s; this module consumes
`fugacity` and `fugacityInv` from there rather than rebuilding them.

Sorry-free.
-/
import EdreiRecon.DualJacobiTrudi
import Shields.LinearAlgebra.Matrix.CauchyBinet
import Shields.LinearAlgebra.Matrix.TotallyNonneg.Compound
import Shields.LinearAlgebra.Matrix.TotallyNonneg.Spectrum
import EdreiRecon.Hessenberg
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Push
import Shields.LinearAlgebra.Matrix.Determinant.PrincipalMinors

open Finset

namespace EdreiRecon

export Shields (det_one_add_smul_eq_sum_principal minorGen minorGen_coeff minorGen_eval
  minorGen_natDegree_le)

/-! ## Index selections and total nonnegativity

The `k`-element selections are carried as strictly monotone maps `Fin k → Fin n`, and
total nonnegativity is nonnegativity of every minor on such a pair.  Both are
paper-independent and live in `Shields.LinearAlgebra.Matrix.CauchyBinet` and
`Shields.LinearAlgebra.Matrix.TotallyNonneg`, shared across the papers in this repository;
the re-export is so that every reference below resolves as before. -/

export Shields (increasingSelections mem_increasingSelections MinorsNonneg
  strictMono_eq_of_image_eq principal_det_nonneg)

/-! ## The principal-minor expansion

The elementary engine behind `eq:operator-det` and
`eq:reconstructed-fugacity-polynomial`: `det(Id_m + ξ M)` is the generating function of
the principal minors of `M`.  Mathlib supplies the coefficients of `det(1 + X • M)` over a
commutative ring; the transform is needed at a general scalar, so the polynomial is built
and evaluated. -/

section PrincipalMinors

variable {R : Type*} [CommRing R] {m : ℕ}

end PrincipalMinors

/-- **The coefficient nonnegativity of the principal-minor expansion.**  Every coefficient
of the principal-minor transform of a totally nonnegative matrix is nonnegative. -/
theorem sum_powersetCard_det_nonneg {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ r, MinorsNonneg r M) (r : ℕ) :
    0 ≤ ∑ s ∈ Finset.univ.powersetCard r,
          (M.submatrix (Subtype.val : s → Fin m) Subtype.val).det :=
  Finset.sum_nonneg fun s _ => principal_det_nonneg hM s

/-! ## The index split, and block-monotone extensions of a selection

`DualJacobiTrudi` carries `lowIdx`, `highIdx` and `jacobi_minor`; the three order facts
below and the extension of an increasing selection to a block-monotone permutation are
what Jacobi's identity needs on top of them. -/

-- [COPIED] from exterior-sinc-hierarchies/lean/ExtSinc/JacobiMinor.lean
section Split

variable {k m N : ℕ}

theorem lowIdx_lt (hN : k + m = N) (a : Fin k) : ((lowIdx hN a : Fin N) : ℕ) < k := a.isLt

theorem lowIdx_inj_iff (hN : k + m = N) (a b : Fin k) :
    lowIdx hN (m := m) a = lowIdx hN b ↔ a = b :=
  ⟨fun h => (strictMono_lowIdx hN).injective h, fun h => h ▸ rfl⟩

theorem highIdx_inj_iff (hN : k + m = N) (a b : Fin m) :
    highIdx hN (k := k) a = highIdx hN b ↔ a = b :=
  ⟨fun h => (strictMono_highIdx hN).injective h, fun h => h ▸ rfl⟩

theorem highIdx_ne_lowIdx (hN : k + m = N) (a : Fin m) (b : Fin k) :
    highIdx hN a ≠ lowIdx hN b := fun h => by
  have hv := congrArg Fin.val h
  rw [highIdx_val, lowIdx_val] at hv
  exact absurd b.isLt (by omega)

end Split


/-! ## The checkerboard conjugation `E_n · E_n`

`eq:K-nk` writes `K_{n,k} = E_n T_{n,k}^{-1} E_n` with `E_n = diag(1,-1,1,…)`, which
`EdreiRecon.Hessenberg.sigMat` already carries.  The conjugation itself, and the total
nonnegativity of `E_n A^{-1} E_n` for a totally nonnegative nonsingular `A`, are
paper-independent and live in `Shields.LinearAlgebra.Matrix.JacobiComplementaryMinor`.

`Shields.sigMat` is deliberately not among the names re-exported: `EdreiRecon.sigMat` is the
same matrix over an arbitrary commutative ring, which `eq:operator-duality` needs, and the
shared one is stated over `ℝ`.  The three shared lemmas mentioning it —
`sigMat_mul_self`, `sigmaConj_eq_conj`, `charpoly_sigmaConj` — stay behind with it; the
conjugation results below are stated in terms of `sigmaConj` alone and consume none of them. -/

export Shields (sigmaConj sigmaConj_apply sigmaConj_mul sigmaConj_neg det_submatrix_sigmaConj
  minorsNonneg_sigmaConj_inv)

-- [COPIED] from exterior-sinc-hierarchies/lean/ExtSinc/PencilSpectrum.lean
/-- The `k`-fold shift is checkerboard-odd: `E S_n^k E = (-1)^k S_n^k`. -/
theorem sigmaConj_shiftPowTr (k n : ℕ) :
    sigmaConj (shiftPowTr (R := ℝ) k n) = (-1 : ℝ) ^ k • shiftPowTr (R := ℝ) k n := by
  ext i j
  rw [sigmaConj_apply, Matrix.smul_apply, smul_eq_mul, shiftPowTr]
  simp only [Matrix.of_apply]
  by_cases h : (j : ℕ) = (i : ℕ) + k
  · rw [ite_eq_left h, h,
      show (i : ℕ) + ((i : ℕ) + k) = 2 * (i : ℕ) + k from by omega, pow_add, pow_mul]
    simp
  · rw [ite_eq_right h, mul_zero, mul_zero]

/-! ## The transfer block and `eq:operator-det`

`eq:K-nk`.  `DualJacobiTrudi` builds the window `T_{n,k}` and the shift `S_n^k` transposed
(`symbolWindow`, `shiftPowTr`), so the block defined here is the transpose of the paper's
`\what K_{n,k}`: rows `{k,…,n-1}` against columns `{0,…,m-1}`.  Determinants, spectra and
total nonnegativity are unaffected. -/

-- [COPIED] from edrei-spectral-classification/lean/EdreiClass/Transfer.lean
section BlockReduction

variable {R : Type*} [CommRing R] {k m n : ℕ}

/-- **The block reduction behind `eq:operator-det`.**  When the first `k` columns of `M`
vanish, `p Id_n + M` is block triangular for the split `{0,…,k-1} ∪ {k,…,n-1}`, with
`p Id_k` in the corner, so the determinant factors as `p^k` times the determinant of the
trailing block. -/
theorem det_smul_one_add_of_firstCols_zero (hn : k + m = n)
    {M : Matrix (Fin n) (Fin n) R} (hM : ∀ i j : Fin n, (j : ℕ) < k → M i j = 0) (p : R) :
    (p • (1 : Matrix (Fin n) (Fin n) R) + M).det
      = p ^ k * (p • (1 : Matrix (Fin m) (Fin m) R)
          + M.submatrix (highIdx hn) (highIdx hn)).det := by
  classical
  rw [← Matrix.det_submatrix_equiv_self (splitEquiv hn) (p • (1 : Matrix (Fin n) (Fin n) R) + M)]
  have hb : (p • (1 : Matrix (Fin n) (Fin n) R) + M).submatrix (splitEquiv hn) (splitEquiv hn)
      = Matrix.fromBlocks (p • (1 : Matrix (Fin k) (Fin k) R))
          ((p • (1 : Matrix (Fin n) (Fin n) R) + M).submatrix (lowIdx hn) (highIdx hn))
          0
          (p • (1 : Matrix (Fin m) (Fin m) R) + M.submatrix (highIdx hn) (highIdx hn)) := by
    ext a b
    match a, b with
    | Sum.inl a, Sum.inl b =>
      have hz : ∀ i : Fin n, M i (lowIdx hn b) = 0 := fun i => hM i _ (lowIdx_lt hn b)
      simp [Matrix.one_apply, lowIdx_inj_iff, hz]
    | Sum.inl a, Sum.inr b => rfl
    | Sum.inr a, Sum.inl b =>
      have hz : ∀ i : Fin n, M i (lowIdx hn b) = 0 := fun i => hM i _ (lowIdx_lt hn b)
      simp [hz, highIdx_ne_lowIdx hn a b]
    | Sum.inr a, Sum.inr b =>
      simp [Matrix.one_apply, highIdx_inj_iff]
  rw [hb, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]

end BlockReduction

section Transfer

variable {k m n : ℕ}

/-! ### Checkerboard conjugation as a ring map on the pencil -/

theorem sigmaConj_add {N : ℕ} (M P : Matrix (Fin N) (Fin N) ℝ) :
    sigmaConj (M + P) = sigmaConj M + sigmaConj P := by
  ext i j; simp [sigmaConj]; ring

theorem sigmaConj_smul {N : ℕ} (c : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) :
    sigmaConj (c • M) = c • sigmaConj M := by
  ext i j; simp [sigmaConj]; ring

theorem sigmaConj_one {N : ℕ} : sigmaConj (1 : Matrix (Fin N) (Fin N) ℝ) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h
    rw [sigmaConj_apply, Matrix.one_apply_eq, mul_one, ← two_mul, pow_mul]
    simp
  · simp [sigmaConj, Matrix.one_apply, h]

/-- The checkerboard conjugation preserves determinants: its sign exponent is `2 ∑ i`. -/
theorem det_sigmaConj {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) : (sigmaConj M).det = M.det := by
  have h := det_submatrix_sigmaConj M (id : Fin N → Fin N) id
  rw [Matrix.submatrix_id_id, Matrix.submatrix_id_id] at h
  simp only [id_eq] at h
  rw [h, show (∑ a : Fin N, ((a : ℕ) + (a : ℕ))) = 2 * ∑ a : Fin N, (a : ℕ) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring, pow_mul]
  simp

/-- `det(pA + qB) = det A · det(p Id + q A⁻¹B)` for an invertible `A`. -/
theorem det_smul_add_smul {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) (hA : IsUnit A.det)
    (p q : ℝ) :
    (p • A + q • B).det = A.det * (p • (1 : Matrix (Fin N) (Fin N) ℝ) + q • (A⁻¹ * B)).det := by
  have h : A * (p • (1 : Matrix (Fin N) (Fin N) ℝ) + q • (A⁻¹ * B)) = p • A + q • B := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv A hA, Matrix.one_mul]
  rw [← h, Matrix.det_mul]

/-! ### The shift moves columns -/

theorem mul_shiftPowTr_apply_high (hn : k + m = n) (hm : m + k = n)
    (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (v : Fin m) :
    (A * shiftPowTr (R := ℝ) k n) i (highIdx hn v) = A i (lowIdx hm v) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (lowIdx hm v)]
  · have hone : shiftPowTr (R := ℝ) k n (lowIdx hm v) (highIdx hn v) = 1 := by
      simp only [shiftPowTr, Matrix.of_apply, highIdx_val, lowIdx_val]
      exact ite_eq_left (by omega)
    rw [hone, mul_one]
  · intro l _ hl
    have hne : ¬ (((highIdx hn v : Fin n) : ℕ) = (l : ℕ) + k) := by
      rw [highIdx_val]
      intro hc
      exact hl (Fin.ext (by rw [lowIdx_val]; omega))
    simp only [shiftPowTr, Matrix.of_apply, ite_eq_right hne, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem mul_shiftPowTr_apply_low (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n)
    (hj : (j : ℕ) < k) : (A * shiftPowTr (R := ℝ) k n) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  have hne : ¬ ((j : ℕ) = (l : ℕ) + k) := by omega
  simp only [shiftPowTr, Matrix.of_apply, ite_eq_right hne, mul_zero]

/-! ### The transfer block and `eq:operator-det` -/

/-- **`eq:K-nk`**, transposed: `E_n W^{-1} E_n` restricted to rows `{k,…,n-1}` and columns
`{0,…,m-1}`. -/
noncomputable def transferBlock (hn : k + m = n) (hm : m + k = n)
    (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (sigmaConj W⁻¹).submatrix (highIdx hn) (lowIdx hm)

/-- **`eq:operator-det`.**  Checkerboard conjugation turns the pencil `p W + q S^k` into
`p Id_n + (-1)^k q (E_n W^{-1} E_n) S^k`, whose first `k` columns vanish; the
block-triangular split strips the factor `p^k` and leaves the transfer block. -/
theorem det_pencil_eq_transferBlock (hn : k + m = n) (hm : m + k = n)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsUnit W.det) (p q : ℝ) :
    (p • W + q • shiftPowTr (R := ℝ) k n).det
      = W.det * (p ^ k * (p • (1 : Matrix (Fin m) (Fin m) ℝ)
          + ((-1 : ℝ) ^ k * q) • transferBlock hn hm W).det) := by
  have hconj : sigmaConj (p • (1 : Matrix (Fin n) (Fin n) ℝ)
        + q • (W⁻¹ * shiftPowTr (R := ℝ) k n))
      = p • (1 : Matrix (Fin n) (Fin n) ℝ)
        + ((-1 : ℝ) ^ k * q) • (sigmaConj W⁻¹ * shiftPowTr (R := ℝ) k n) := by
    rw [sigmaConj_add, sigmaConj_smul, sigmaConj_smul, sigmaConj_one, sigmaConj_mul,
      sigmaConj_shiftPowTr, Matrix.mul_smul, smul_smul, mul_comm q ((-1 : ℝ) ^ k)]
  have hzero : ∀ i j : Fin n, (j : ℕ) < k →
      (((-1 : ℝ) ^ k * q) • (sigmaConj W⁻¹ * shiftPowTr (R := ℝ) k n)) i j = 0 := by
    intro i j hj
    simp only [Matrix.smul_apply, smul_eq_mul,
      mul_shiftPowTr_apply_low (sigmaConj W⁻¹) i j hj, mul_zero]
  have hblk : ((((-1 : ℝ) ^ k * q) • (sigmaConj W⁻¹ * shiftPowTr (R := ℝ) k n)).submatrix
      (highIdx hn) (highIdx hn)) = ((-1 : ℝ) ^ k * q) • transferBlock hn hm W := by
    ext u v
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, transferBlock]
    rw [mul_shiftPowTr_apply_high hn hm]
  have key : (p • (1 : Matrix (Fin n) (Fin n) ℝ) + q • (W⁻¹ * shiftPowTr (R := ℝ) k n)).det
      = p ^ k * (p • (1 : Matrix (Fin m) (Fin m) ℝ)
          + ((-1 : ℝ) ^ k * q) • transferBlock hn hm W).det := by
    rw [← det_sigmaConj, hconj, det_smul_one_add_of_firstCols_zero hn hzero p, hblk]
  rw [det_smul_add_smul W (shiftPowTr (R := ℝ) k n) hW p q, key]

/-- **`eq:operator-det` for the staircase minor.**  `𝒟_{n,k}(p) = Δ_{n,k} p^k
det(p Id_m + (-1)^k (1-p) K̂)`. -/
theorem staircaseMinor_eq_transferBlock (hn : k + m = n) (hm : m + k = n) {d : ℕ → ℝ}
    (hd0 : d 0 = 1) (hW : IsUnit (symbolWindow d k n).det) (p : ℝ) :
    staircaseMinor p d k n
      = (symbolWindow d k n).det * (p ^ k * (p • (1 : Matrix (Fin m) (Fin m) ℝ)
          + ((-1 : ℝ) ^ k * (1 - p)) • transferBlock hn hm (symbolWindow d k n)).det) := by
  rw [staircaseMinor_eq_det_pencilWindow p d hd0, pencilWindowTr,
    det_pencil_eq_transferBlock hn hm hW p (1 - p)]

end Transfer

/-! ## Jacobi's complementary-minor identity for `E_n A^{-1} E_n`

One lemma serves both the determinant of `K̂` (selection size `m`) and each of its entries
(selection size `1`).  The checkerboard sign that `det_submatrix_sigmaConj` produces is
exactly the sign Jacobi's identity carries, so the signed identity holds with no sign at
all. -/

-- [COPIED] from edrei-spectral-classification/lean/EdreiClass/Transfer.lean
section JacobiTransfer

/-- Two strictly monotone selections that complement the same selection coincide. -/
theorem strictMono_compl_eq {r s N : ℕ} (hrs : r + s = N) {f : Fin r → Fin N}
    (hf : StrictMono f) {g h : Fin s → Fin N} (hg : StrictMono g) (hh : StrictMono h)
    (hfg : ∀ a b, f a ≠ g b) (hfh : ∀ a b, f a ≠ h b) : g = h := by
  classical
  have key : ∀ {u : Fin s → Fin N}, StrictMono u → (∀ a b, f a ≠ u b) →
      Finset.univ.image u = (Finset.univ.image f)ᶜ := by
    intro u hu hfu
    refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
      simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun a hab => hfu a b hab
    · have h1 : (Finset.univ.image f).card = r := by
        rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
      have h2 : (Finset.univ.image u).card = s := by
        rw [Finset.card_image_of_injective _ hu.injective, Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_compl, h1, h2, Fintype.card_fin]
      omega
  exact strictMono_eq_of_image_eq hg hh ((key hg hfg).trans (key hh hfh).symm)

/-- **Jacobi's complementary-minor identity for `E_n A^{-1} E_n`, sign-free.**  A minor of
the checkerboard-conjugated inverse on rows `f` and columns `g`, times `det A`, is the
complementary minor of `A` on the rows complementing `g` and the columns complementing
`f`. -/
theorem det_submatrix_sigmaConj_inv_mul_det {N r s : ℕ} (hrs : r + s = N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsUnit A.det)
    {f g : Fin r → Fin N} (hf : StrictMono f) (hg : StrictMono g)
    {f' g' : Fin s → Fin N} (hf' : StrictMono f') (hg' : StrictMono g')
    (hfc : ∀ a b, f a ≠ f' b) (hgc : ∀ a b, g a ≠ g' b) :
    ((sigmaConj A⁻¹).submatrix f g).det * A.det = (A.submatrix g' f').det := by
  obtain ⟨ρ, hρ, hρf⟩ := exists_blockMono (k := r) (by omega : r ≤ N) hf
  obtain ⟨σ, hσ, hσg⟩ := exists_blockMono (k := r) (by omega : r ≤ N) hg
  have hρl : ∀ a : Fin r, ρ (lowIdx hrs a) = f a := hρf
  have hσl : ∀ a : Fin r, σ (lowIdx hrs a) = g a := hσg
  have hkey := jacobi_minor hrs A A⁻¹ (Matrix.mul_nonsing_inv A hA) hρ hσ
  simp only [hρl, hσl] at hkey
  have hcompl : ∀ {τ : Equiv.Perm (Fin N)} {u : Fin r → Fin N} {u' : Fin s → Fin N},
      BlockMono r τ → (∀ a : Fin r, τ (lowIdx hrs a) = u a) → StrictMono u →
      StrictMono u' → (∀ a b, u a ≠ u' b) → (fun b : Fin s => τ (highIdx hrs b)) = u' := by
    intro τ u u' hτ hτu hu hu' huu'
    refine strictMono_compl_eq hrs hu
      (fun a b hab => hτ.upper _ _ (strictMono_highIdx hrs hab) (le_highIdx hrs a)) hu'
      (fun a b hc => ?_) huu'
    rw [← hτu a] at hc
    have hval := congrArg Fin.val (τ.injective hc)
    rw [lowIdx_val, highIdx_val] at hval
    exact absurd a.isLt (by omega)
  rw [hcompl hρ hρl hf hf' hfc, hcompl hσ hσl hg hg' hgc] at hkey
  rw [det_submatrix_sigmaConj, ← hkey]
  ring

end JacobiTransfer

section TransferMinors

variable {k m n : ℕ}

/-- **The determinant of the transfer block.**  `det K̂ · Δ_{n,k} = Δ_{k,n}`, signed: no
absolute value is needed, the two checkerboard signs canceling. -/
theorem det_transferBlock_mul_det (hn : k + m = n) (hm : m + k = n)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsUnit W.det) :
    (transferBlock hn hm W).det * W.det = (W.submatrix (highIdx hm) (lowIdx hn)).det := by
  rw [transferBlock]
  exact det_submatrix_sigmaConj_inv_mul_det hm hW (strictMono_highIdx hn) (strictMono_lowIdx hm)
    (strictMono_lowIdx hn) (strictMono_highIdx hm) (highIdx_ne_lowIdx hn)
    (fun a b => (highIdx_ne_lowIdx hm b a).symm)

/-- The complementary window of `T_{n,k}` on the trailing rows and leading columns is the
dual window `T_{k,n}`, transposed. -/
theorem submatrix_symbolWindow_high_low (hn : k + m = n) (hm : m + k = n) (d : ℕ → ℝ) :
    (symbolWindow d k n).submatrix (highIdx hm) (lowIdx hn) = symbolWindow d n k := by
  ext a b
  have hb : (b : ℕ) < k := b.isLt
  have hva : ((highIdx hm a : Fin n) : ℕ) = m + (a : ℕ) := highIdx_val hm a
  have hvb : ((lowIdx hn b : Fin n) : ℕ) = (b : ℕ) := lowIdx_val hn b
  simp only [Matrix.submatrix_apply, symbolWindow, Matrix.of_apply, hva, hvb]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1
  omega

/-- The determinant of the transfer block, for the staircase windows. -/
theorem det_transferBlock_symbolWindow (hn : k + m = n) (hm : m + k = n) {d : ℕ → ℝ}
    (hW : IsUnit (symbolWindow d k n).det) :
    (transferBlock hn hm (symbolWindow d k n)).det * (symbolWindow d k n).det
      = (symbolWindow d n k).det := by
  rw [det_transferBlock_mul_det hn hm hW, submatrix_symbolWindow_high_low hn hm]

/-- **Each entry of the transfer block, signed.**  An entry times `Δ_{n,k}` is the minor of
`T_{n,k}` obtained by deleting one row and one column; again no sign. -/
theorem transferBlock_apply_mul_det (hn : k + m = n) (hm : m + k = n)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsUnit W.det) (u v : Fin m)
    {s : ℕ} (hs : 1 + s = n) {row col : Fin s → Fin n}
    (hrow : StrictMono row) (hcol : StrictMono col)
    (hrv : ∀ a, row a ≠ lowIdx hm v) (hcu : ∀ a, col a ≠ highIdx hn u) :
    transferBlock hn hm W u v * W.det = (W.submatrix row col).det := by
  have hsub : ∀ x : Fin n, StrictMono (fun _ : Fin 1 => x) := by
    intro x a b hab
    exact absurd (Subsingleton.elim a b) (ne_of_lt hab)
  have hone : ((sigmaConj W⁻¹).submatrix (fun _ : Fin 1 => highIdx hn u)
      (fun _ : Fin 1 => lowIdx hm v)).det = transferBlock hn hm W u v := by
    rw [Matrix.det_fin_one]; rfl
  rw [← hone]
  exact det_submatrix_sigmaConj_inv_mul_det hs hW (hsub _) (hsub _) hcol hrow
    (fun _ b => (hcu b).symm) (fun _ b => (hrv b).symm)

/-- Positivity of an entry of the transfer block is positivity of the corresponding
complementary minor, whenever `det W > 0`. -/
theorem transferBlock_apply_pos_iff (hn : k + m = n) (hm : m + k = n)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : 0 < W.det) (u v : Fin m)
    {s : ℕ} (hs : 1 + s = n) {row col : Fin s → Fin n}
    (hrow : StrictMono row) (hcol : StrictMono col)
    (hrv : ∀ a, row a ≠ lowIdx hm v) (hcu : ∀ a, col a ≠ highIdx hn u) :
    0 < transferBlock hn hm W u v ↔ 0 < (W.submatrix row col).det := by
  rw [← transferBlock_apply_mul_det hn hm (isUnit_iff_ne_zero.mpr hW.ne') u v hs hrow hcol hrv hcu]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- **The entry identity with the canonical complements.**  `Fin.succAbove` enumerates the
complement of a single index in increasing order, so the deleted-row/deleted-column minor
needs no auxiliary selection data. -/
theorem transferBlock_apply_mul_det_succAbove {k m s : ℕ} (hn : k + m = s + 1)
    (hm : m + k = s + 1) {W : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ} (hW : IsUnit W.det)
    (u v : Fin m) :
    transferBlock hn hm W u v * W.det
      = (W.submatrix (lowIdx hm v).succAbove (highIdx hn u).succAbove).det :=
  transferBlock_apply_mul_det hn hm hW u v (Nat.add_comm 1 s ▸ rfl)
    (Fin.strictMono_succAbove _) (Fin.strictMono_succAbove _)
    (fun a => Fin.succAbove_ne _ a) (fun a => Fin.succAbove_ne _ a)

end TransferMinors

/-! ## Total nonnegativity, nonsingularity, and the oscillation criterion

`thm:transfer`.  The first two hypotheses of the Gantmacher–Krein criterion are proved
here; the third is reduced to the sub- and super-diagonal complementary minors. -/

section Oscillation

variable {k m n : ℕ}

/-- Every minor of the transfer block is a minor of `E_n W^{-1} E_n`, so total
nonnegativity of `W` with `det W > 0` passes to `K̂`. -/
theorem minorsNonneg_transferBlock (hn : k + m = n) (hm : m + k = n)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : ∀ r, MinorsNonneg r W) (hdet : 0 < W.det) (r : ℕ) :
    MinorsNonneg r (transferBlock hn hm W) := by
  intro f g hf hg
  rw [mem_increasingSelections] at hf hg
  exact minorsNonneg_sigmaConj_inv hW hdet r _ _
    (mem_increasingSelections.mpr ((strictMono_highIdx hn).comp hf))
    (mem_increasingSelections.mpr ((strictMono_lowIdx hm).comp hg))

/-- **`thm:transfer`, nonsingularity.**  `K̂` is nonsingular exactly when the complementary
window `Δ_{k,n}` is, the second hypothesis of a strict stratum. -/
theorem det_transferBlock_ne_zero (hn : k + m = n) (hm : m + k = n)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsUnit W.det)
    (hc : (W.submatrix (highIdx hm) (lowIdx hn)).det ≠ 0) :
    (transferBlock hn hm W).det ≠ 0 :=
  fun h => hc (by rw [← det_transferBlock_mul_det hn hm hW, h, zero_mul])

/-! ### The spectrum of the transfer block

`thm:transfer` says `K̂` is *oscillatory*, and what `eq:logistic-spectrum` then consumes is
one consequence: that the eigenvalues are real and positive, so that `λ ↦ λ/(1+λ)` carries
them into `(0,1)`.  That consequence is available without the oscillation theorem, from total
nonnegativity and nonsingularity alone.

Both halves are `Shields.LinearAlgebra.Matrix.TotallyNonneg`.  Reality is the harder one --
smoothing by a totally positive kernel, then the Gantmacher--Krein comparison of Perron roots
across the compounds -- and nonnegativity is elementary: the coefficients of `det(1 + sK̂)` are
sums of principal minors, so `det(tI + K̂) > 0` for `t > 0` and `-t` is never a root. -/

/-- **The spectrum of `K̂` is real**: its characteristic polynomial has `m` real roots with
multiplicity. -/
theorem charpoly_roots_card_transferBlock (hn : k + m = n) (hm : m + k = n)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : ∀ r, MinorsNonneg r W) (hdet : 0 < W.det) :
    Multiset.card (transferBlock hn hm W).charpoly.roots = m :=
  Shields.charpoly_roots_card_of_minorsNonneg _ (minorsNonneg_transferBlock hn hm hW hdet)

/-- **Every eigenvalue of `K̂` is positive.**  Nonnegative because the principal minors are,
and nonzero because `K̂` is nonsingular -- `charpoly.eval 0 = (-1)^m det K̂`.

This is the hypothesis `λ_j(K̂) > 0` of `eq:logistic-spectrum`, discharged: with it,
`div_one_add_mem_Ioo` puts every zero `ρ = λ/(1+λ)` in `(0,1)` unconditionally. -/
theorem charpoly_roots_pos (hn : k + m = n) (hm : m + k = n)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : ∀ r, MinorsNonneg r W) (hdet : 0 < W.det)
    (hc : (W.submatrix (highIdx hm) (lowIdx hn)).det ≠ 0)
    {r : ℝ} (hr : r ∈ (transferBlock hn hm W).charpoly.roots) : 0 < r := by
  refine lt_of_le_of_ne
    (Shields.charpoly_roots_nonneg (minorsNonneg_transferBlock hn hm hW hdet) hr) ?_
  rintro rfl
  have heval : (transferBlock hn hm W).charpoly.eval 0 = 0 := (Polynomial.mem_roots'.mp hr).2
  rw [Matrix.eval_charpoly] at heval
  have hz : (Matrix.scalar (Fin m) (0 : ℝ) - transferBlock hn hm W)
      = -transferBlock hn hm W := by
    simp
  rw [hz, Matrix.det_neg] at heval
  exact det_transferBlock_ne_zero hn hm (isUnit_iff_ne_zero.mpr hdet.ne') hc
    (by simpa using mul_eq_zero.mp heval)

/-- The three hypotheses of the oscillation criterion invoked in `thm:transfer`: totally
nonnegative, nonsingular, and positive on the first sub- and super-diagonals. -/
structure OscillatoryCriterion {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : Prop where
  /-- Totally nonnegative. -/
  minorsNonneg : ∀ r, MinorsNonneg r M
  /-- Nonsingular. -/
  nonsingular : M.det ≠ 0
  /-- Positive on the first sub- and super-diagonals. -/
  offDiag_pos : ∀ u v : Fin m, ((u : ℕ) = (v : ℕ) + 1 ∨ (v : ℕ) = (u : ℕ) + 1) → 0 < M u v

/-- **`thm:transfer`, the reduction of the oscillation claim.**  On a strict stratum the
transfer block satisfies the first two hypotheses of the criterion outright.  The third
stays a hypothesis here; `transferBlock_apply_pos_iff` turns it into positivity of the sub-
and super-diagonal complementary minors, which is what the skew-hook estimate supplies. -/
theorem oscillatoryCriterion_transferBlock (hn : k + m = n) (hm : m + k = n)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : ∀ r, MinorsNonneg r W) (hdet : 0 < W.det)
    (hc : (W.submatrix (highIdx hm) (lowIdx hn)).det ≠ 0)
    (hoff : ∀ u v : Fin m, ((u : ℕ) = (v : ℕ) + 1 ∨ (v : ℕ) = (u : ℕ) + 1) →
      0 < transferBlock hn hm W u v) :
    OscillatoryCriterion (transferBlock hn hm W) where
  minorsNonneg := minorsNonneg_transferBlock hn hm hW hdet
  nonsingular := det_transferBlock_ne_zero hn hm (isUnit_iff_ne_zero.mpr hdet.ne') hc
  offDiag_pos := hoff

/-- **`thm:transfer`, the oscillation reduction with the skew-hook input in the type.**  The
only unproved ingredient is positivity of the `n-1` sized minors of `W` obtained by deleting
one row and one column, taken at adjacent index pairs; that is exactly what the skew-hook
estimate supplies, and it is stated here as a hypothesis about `W` rather than about `K̂`. -/
theorem oscillatoryCriterion_transferBlock_of_minors {k m s : ℕ} (hn : k + m = s + 1)
    (hm : m + k = s + 1) {W : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ}
    (hW : ∀ r, MinorsNonneg r W) (hdet : 0 < W.det)
    (hc : (W.submatrix (highIdx hm) (lowIdx hn)).det ≠ 0)
    (hhook : ∀ u v : Fin m, ((u : ℕ) = (v : ℕ) + 1 ∨ (v : ℕ) = (u : ℕ) + 1) →
      0 < (W.submatrix (lowIdx hm v).succAbove (highIdx hn u).succAbove).det) :
    OscillatoryCriterion (transferBlock hn hm W) :=
  oscillatoryCriterion_transferBlock hn hm hW hdet hc fun u v huv =>
    (transferBlock_apply_pos_iff hn hm hdet u v (Nat.add_comm 1 s ▸ rfl)
      (Fin.strictMono_succAbove _) (Fin.strictMono_succAbove _)
      (fun a => Fin.succAbove_ne _ a) (fun a => Fin.succAbove_ne _ a)).mpr (hhook u v huv)

end Oscillation

/-! ## The two parity branches, and the fugacity transform

`eq:logistic-spectrum` sends a positive eigenvalue `λ` of `K̂` to the zero
`ρ = λ/(1+λ) ∈ (0,1)`; the even-`k` branch of `thm:transfer` sends it to `λ/(λ-1)`, which
lies outside `[0,1]`.  The scalar coordinate `s(p) = -(1-p)/p` of `eq:fugacity-map` is
`MomentToeplitz.fugacity`, and the two lemmas below are what
`eq:reconstructed-fugacity-polynomial` needs from it. -/

section ParityBranches

/-- **`eq:logistic-spectrum`, the odd-rank branch.**  A positive eigenvalue is sent into
`(0,1)`. -/
theorem div_one_add_mem_Ioo {l : ℝ} (hl : 0 < l) : l / (1 + l) ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : (0 : ℝ) < 1 + l := by linarith
  exact ⟨div_pos hl h1, by rw [div_lt_one h1]; linarith⟩

/-- **`eq:logistic-spectrum`, with no hypothesis on the eigenvalue.**  Every eigenvalue of the
transfer block is positive (`charpoly_roots_pos`), so every zero `ρ = λ/(1+λ)` of the odd-rank
branch lies in `(0,1)`.  The paper states this under `λ_j(K̂) > 0`, which `thm:transfer`
supplies from oscillation; here it comes from total nonnegativity and nonsingularity. -/
theorem logistic_mem_Ioo_of_charpoly_root {k m n : ℕ} (hn : k + m = n) (hm : m + k = n)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : ∀ r, MinorsNonneg r W) (hdet : 0 < W.det)
    (hc : (W.submatrix (highIdx hm) (lowIdx hn)).det ≠ 0)
    {l : ℝ} (hl : l ∈ (transferBlock hn hm W).charpoly.roots) :
    l / (1 + l) ∈ Set.Ioo (0 : ℝ) 1 :=
  div_one_add_mem_Ioo (charpoly_roots_pos hn hm hW hdet hc hl)

/-- **`thm:transfer`, the even-rank branch.**  Every finite nontrivial zero `λ/(λ-1)` lies
outside `[0,1]`. -/
theorem logistic_reflect_notMem_Icc {l : ℝ} (hl : 0 < l) (hl1 : l ≠ 1) :
    l / (l - 1) ∉ Set.Icc (0 : ℝ) 1 := by
  rcases lt_or_gt_of_ne hl1 with h | h
  · have hneg : l - 1 < 0 := by linarith
    exact fun hmem => absurd hmem.1 (not_le.mpr (div_neg_of_pos_of_neg hl hneg))
  · have hpos : (0 : ℝ) < l - 1 := by linarith
    exact fun hmem => absurd hmem.2 (not_le.mpr ((lt_div_iff₀ hpos).mpr (by linarith)))

/-- The hypothesis `λ ≠ 1` in `logistic_reflect_notMem_Icc` cannot be dropped: at `λ = 1`
the even-rank branch is undefined and Lean's junk value `1/0 = 0` lies in `[0,1]`. -/
theorem logistic_reflect_one : (1 : ℝ) / (1 - 1) = 0 := by norm_num

/-- `(1 - s(p)) p = 1`: the factor `p^m = (1-z)^{-m}` of the fugacity transform. -/
theorem one_sub_fugacity_mul {p : ℝ} (hp : p ≠ 0) : (1 - fugacity p) * p = 1 := by
  rw [fugacity]
  field_simp
  ring

/-- The fugacity coordinate carries `(-∞,0)` back into `(0,1)`. -/
theorem fugacityInv_mem_Ioo {z : ℝ} (hz : z < 0) : fugacityInv z ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : (0 : ℝ) < 1 - z := by linarith
  refine ⟨?_, ?_⟩
  · rw [fugacityInv]; exact div_pos one_pos h1
  · rw [fugacityInv, div_lt_one h1]; linarith

end ParityBranches

section FugacityTransform

variable {k m n : ℕ}

/-- **The fugacity form of `eq:operator-det`.**  For odd `k` and `p ≠ 0`,
`𝒟_{n,k}(p) = Δ_{n,k} p^n det(Id_m + z K̂)` with `z = s(p)` the fugacity coordinate. -/
theorem staircaseMinor_eq_fugacity_det (hn : k + m = n) (hm : m + k = n) {d : ℕ → ℝ}
    (hd0 : d 0 = 1) (hW : IsUnit (symbolWindow d k n).det) (hk : Odd k) {p : ℝ} (hp : p ≠ 0) :
    staircaseMinor p d k n
      = (symbolWindow d k n).det * p ^ n *
          (1 + fugacity p • transferBlock hn hm (symbolWindow d k n)).det := by
  have hcoef : p * fugacity p = (-1 : ℝ) ^ k * (1 - p) := by
    rw [fugacity, hk.neg_one_pow]
    field_simp
  have hfac : p • ((1 : Matrix (Fin m) (Fin m) ℝ)
        + fugacity p • transferBlock hn hm (symbolWindow d k n))
      = p • (1 : Matrix (Fin m) (Fin m) ℝ)
        + ((-1 : ℝ) ^ k * (1 - p)) • transferBlock hn hm (symbolWindow d k n) := by
    rw [smul_add, smul_smul, hcoef]
  have hpow : p ^ k * p ^ m = p ^ n := by rw [← pow_add, hn]
  rw [staircaseMinor_eq_transferBlock hn hm hd0 hW p, ← hfac, Matrix.det_smul, Fintype.card_fin,
    ← hpow]
  ring

/-- **`eq:reconstructed-fugacity-polynomial`.**  With `p = 1/(1-z)` the fugacity transform
`(1-z)^m 𝒟_{n,k}(p)/p^k` is `Δ_{n,k} 𝒵_{n,k}(z)`, stated cleared of the division by
`Δ_{n,k}`. -/
theorem fugacityTransform_eq (hn : k + m = n) (hm : m + k = n) {d : ℕ → ℝ}
    (hd0 : d 0 = 1) (hW : IsUnit (symbolWindow d k n).det) (hk : Odd k) {z : ℝ} (hz : z < 0) :
    (1 - z) ^ m * (staircaseMinor (fugacityInv z) d k n / fugacityInv z ^ k)
      = (symbolWindow d k n).det
          * (1 + z • transferBlock hn hm (symbolWindow d k n)).det := by
  have hp : fugacityInv z ≠ 0 := ne_of_gt (fugacityInv_mem_Ioo hz).1
  have hfx : fugacity (fugacityInv z) = z :=
    fugacity_fugacityInv z (ne_of_lt (by linarith : (z : ℝ) < 1))
  have hone : (1 - z) * fugacityInv z = 1 := by
    have h := one_sub_fugacity_mul hp; rwa [hfx] at h
  have hcancel : (1 - z) ^ m * fugacityInv z ^ m = 1 := by rw [← mul_pow, hone, one_pow]
  have hmain := staircaseMinor_eq_fugacity_det hn hm hd0 hW hk hp
  rw [hfx] at hmain
  have hpn : fugacityInv z ^ n = fugacityInv z ^ m * fugacityInv z ^ k := by
    rw [← pow_add, Nat.add_comm m k, hn]
  rw [hmain, hpn]
  set D := (symbolWindow d k n).det
  set T := (1 + z • transferBlock hn hm (symbolWindow d k n)).det
  set q := fugacityInv z
  have hqk : q ^ k ≠ 0 := pow_ne_zero _ hp
  field_simp
  linear_combination D * T * hcancel

/-- **The principal-minor expansion of `eq:reconstructed-fugacity-polynomial`.** -/
theorem staircaseMinor_eq_fugacity_sum (hn : k + m = n) (hm : m + k = n) {d : ℕ → ℝ}
    (hd0 : d 0 = 1) (hW : IsUnit (symbolWindow d k n).det) (hk : Odd k) {p : ℝ} (hp : p ≠ 0) :
    staircaseMinor p d k n
      = (symbolWindow d k n).det * p ^ n *
          ∑ s : Finset (Fin m), fugacity p ^ s.card *
            ((transferBlock hn hm (symbolWindow d k n)).submatrix
              (Subtype.val : s → Fin m) Subtype.val).det := by
  rw [staircaseMinor_eq_fugacity_det hn hm hd0 hW hk hp,
    det_one_add_smul_eq_sum_principal _ (fugacity p)]

/-- **The coefficient nonnegativity of `eq:reconstructed-fugacity-polynomial`.**  Every
coefficient of `𝒵_{n,k}` is a sum of principal minors of a totally nonnegative matrix. -/
theorem transfer_fugacity_coeff_nonneg (hn : k + m = n) (hm : m + k = n)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : ∀ r, MinorsNonneg r W) (hdet : 0 < W.det) (r : ℕ) :
    0 ≤ ∑ s ∈ Finset.univ.powersetCard r,
          ((transferBlock hn hm W).submatrix (Subtype.val : s → Fin m) Subtype.val).det :=
  sum_powersetCard_det_nonneg (minorsNonneg_transferBlock hn hm hW hdet) r

end FugacityTransform

end EdreiRecon
