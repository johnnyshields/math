/-
# Oscillatory exterior transfer matrices

Formalizes `shields-2026-edrei-spectral-classification.tex`, §6 «Oscillatory exterior
transfer matrices» (`sec:transfer`, `thm:transfer`, `cor:principal-minor-transform`,
`cor:operator-dual`).

Proved here:

* `eq:principal-minor-transform` — the principal-minor expansion
  `det(Id + ξ M) = ∑_J ξ^{|J|} det M[J,J]`, over an arbitrary commutative ring, with
  the nonnegativity of every coefficient for a totally nonnegative `M`.
* `cor:principal-minor-transform` — the fugacity transform itself, in the odd-rank
  branch: `(1-ξ)^m P_{n,k}(1/(1-ξ)) = Δ_{n,k} det(Id_m + ξ K̂)`, and its expansion by
  principal minors with every coefficient nonnegative.
* `eq:K-nk` — the transfer block itself.  `Base/DualJT.lean` builds the window and the
  shift transposed, so `transferBlock` is the transpose of the paper's `K̂_{n,k}`;
  determinants, spectra and total nonnegativity are unaffected.
* `eq:operator-det` — the pencil determinant `det(p W + q S^k)` reduces to
  `det W · p^k · det(p Id_m + (-1)^k q K̂)`, by checkerboard conjugation and a
  block-triangular split.
* `eq:transfer-determinant` and `eq:transfer-entry` — both instances of one Jacobi
  complementary-minor identity for `Σ A⁻¹ Σ`, at selection size `m` and at size `1`.
  The paper writes the determinant with an absolute value; the signed identity
  `det K̂ · Δ_{n,k} = Δ_{k,n}` holds outright, the two `(-1)^Σ` factors canceling.
* `eq:logistic-spectrum` and `eq:fugacity-zeros` — the scalar algebra of the two
  parity branches, including that `λ/(λ-1) ∉ [0,1]` for `λ > 0`, `λ ≠ 1`, and that
  `eq:fugacity-coordinate` is a bijection `(0,1) ≃ (-∞,0)`.
* `cor:operator-dual` — as an unconditional statement about two multisets carrying the
  duality relation of `eq:P-duality` as a hypothesis, together with the inversion
  invariance of a self-dual spectrum and the forced eigenvalue `1` in odd dimension.
* `rem:transfer-not-Hermitian` — a `2 × 2` totally nonnegative witness with positive
  principal minors that is not symmetric, not normal, and not diagonally symmetrizable.

Not proved: that `K̂` is oscillatory.  `OscillatoryCriterion` records the three
Gantmacher–Krein hypotheses.  `oscillatoryCriterion_transferBlock_of_minors` proves two of
them and reduces the third to a single hypothesis about `W` itself: positivity of the
deleted-row/deleted-column minors of `eq:transfer-entry` at adjacent index pairs, which is
what the skew-hook estimate supplies.  That estimate, and the implication
criterion ⟹ oscillatory, are outside this module.

Sorry-free.
-/
import EdreiClass.Base
import Shields.LinearAlgebra.Matrix.Determinant.PrincipalMinors

open Finset

namespace EdreiClass

export Shields (det_one_add_smul_eq_sum_principal minorGen minorGen_coeff minorGen_eval
  minorGen_natDegree_le)

section PrincipalMinorsReal

variable {m : ℕ}

/-- **`eq:principal-minor-transform`, the coefficient nonnegativity.**  Every coefficient
of the principal-minor transform of a totally nonnegative matrix is nonnegative. -/
theorem sum_powersetCard_det_nonneg {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ r, MinorsNonneg r M) (r : ℕ) :
    0 ≤ ∑ s ∈ Finset.univ.powersetCard r,
          (M.submatrix (Subtype.val : s → Fin m) Subtype.val).det :=
  Finset.sum_nonneg fun s _ => principal_det_nonneg hM s

end PrincipalMinorsReal

/-! ## The principal-minor expansion

`eq:principal-minor-transform`.  `Base/TotallyNonneg.lean` builds `det(1 + X A)` over
`ℝ`; the transform is needed with a general scalar, so the polynomial is rebuilt over a
commutative ring and evaluated. -/

section PrincipalMinors

variable {R : Type*} [CommRing R] {m : ℕ}

end PrincipalMinors

section PrincipalMinorsReal

variable {m : ℕ}

end PrincipalMinorsReal

/-! ## The fugacity coordinate and the two parity branches

`eq:fugacity-coordinate`, `eq:logistic-spectrum`, `eq:fugacity-zeros`. -/

section Fugacity

/-- **`eq:fugacity-coordinate`.**  `ξ = -(1-p)/p`.

The definition is a division, so `p = 0` takes Lean's junk value: `fugacity 0 = 0`
by `div_zero`, which is also the true value `fugacity 1 = 0`.  **The two endpoints
of `[0,1]` therefore collide at `ξ = 0`**, and a pushforward along `fugacity` of a
measure carrying mass at both merges them into one atom of the summed mass.
`rem:rational-fugacity-atoms` is exactly the statement that they must not be merged:
`ξ(1) = 0` keeps the `θ_1` atom on the finite axis, while `ξ(p) → -∞` as `p ↓ 0`
carries the `θ_0` atom off it.  Every statement about the transported measure
restricts to `p > 0` first; `EdreiClass.Fugacity` carries the collision, the escape,
and the restricted masses. -/
noncomputable def fugacity (p : ℝ) : ℝ := -(1 - p) / p

/-- **`eq:fugacity-coordinate`, the inverse.**  `p = 1/(1-ξ)`. -/
noncomputable def fugacityInv (ξ : ℝ) : ℝ := (1 - ξ)⁻¹

theorem fugacityInv_fugacity {p : ℝ} (hp : p ≠ 0) : fugacityInv (fugacity p) = p := by
  rw [fugacityInv, fugacity]
  field_simp
  ring

theorem fugacity_fugacityInv {ξ : ℝ} (hξ : ξ ≠ 1) : fugacity (fugacityInv ξ) = ξ := by
  have h : (1 : ℝ) - ξ ≠ 0 := sub_ne_zero.mpr (Ne.symm hξ)
  rw [fugacity, fugacityInv]
  field_simp
  ring

/-- `(1 - ξ) p = 1`: the factor `p^m = (1-ξ)^{-m}` of `cor:principal-minor-transform`. -/
theorem one_sub_fugacity_mul {p : ℝ} (hp : p ≠ 0) : (1 - fugacity p) * p = 1 := by
  rw [fugacity]
  field_simp
  ring

theorem fugacity_neg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : fugacity p < 0 := by
  rw [fugacity]
  exact div_neg_of_neg_of_pos (by linarith) hp0

theorem fugacityInv_mem_Ioo {ξ : ℝ} (hξ : ξ < 0) : fugacityInv ξ ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : (1 : ℝ) < 1 - ξ := by linarith
  constructor
  · exact inv_pos.mpr (by linarith)
  · rw [fugacityInv, inv_lt_one_iff₀]
    exact Or.inr h1

/-- **`eq:fugacity-coordinate` is a bijection `p ∈ (0,1) ↔ ξ ∈ (-∞,0)`.** -/
theorem bijOn_fugacity : Set.BijOn fugacity (Set.Ioo (0 : ℝ) 1) (Set.Iio 0) := by
  have hmaps : Set.MapsTo fugacity (Set.Ioo (0 : ℝ) 1) (Set.Iio 0) :=
    fun _ hp => fugacity_neg hp.1 hp.2
  have hmaps' : Set.MapsTo fugacityInv (Set.Iio (0 : ℝ)) (Set.Ioo (0 : ℝ) 1) :=
    fun _ hξ => fugacityInv_mem_Ioo hξ
  refine Set.InvOn.bijOn ⟨fun p hp => fugacityInv_fugacity (ne_of_gt hp.1),
    fun ξ hξ => fugacity_fugacityInv (by simp only [Set.mem_Iio] at hξ; linarith)⟩ hmaps hmaps'

/-- **`eq:logistic-spectrum`.**  The odd-rank branch `λ ↦ λ/(1+λ)`. -/
noncomputable def logistic (l : ℝ) : ℝ := l / (1 + l)

theorem logistic_mem_Ioo {l : ℝ} (hl : 0 < l) : logistic l ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : (0 : ℝ) < 1 + l := by linarith
  constructor
  · exact div_pos hl h1
  · rw [logistic, div_lt_one h1]; linarith

/-- `1/(1+λ) = 1 - λ/(1+λ)`: the reflection of `eq:P-duality` acts on the spectrum by
inversion. -/
theorem logistic_inv {l : ℝ} (hl : 0 < l) : logistic l⁻¹ = 1 - logistic l := by
  have h1 : (1 : ℝ) + l ≠ 0 := by positivity
  rw [logistic, logistic]
  field_simp
  ring

/-- The logistic branch is inverted by `ρ ↦ ρ/(1-ρ)` on the positive reals. -/
theorem logistic_leftInv {l : ℝ} (hl : 0 < l) : logistic l / (1 - logistic l) = l := by
  rw [← logistic_inv hl, logistic, logistic]
  have h1 : (1 : ℝ) + l ≠ 0 := by positivity
  have h2 : (1 : ℝ) + l⁻¹ ≠ 0 := by positivity
  field_simp
  ring

/-- **`thm:transfer`, the even-rank branch.**  Every finite nontrivial zero `λ/(λ-1)`
lies outside `[0,1]`. -/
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

/-- **`eq:fugacity-zeros`.**  `-1/λ = -(1-ρ)/ρ` for `ρ = λ/(1+λ)`. -/
theorem fugacity_logistic {l : ℝ} (hl : 0 < l) : fugacity (logistic l) = -l⁻¹ := by
  have h1 : (1 : ℝ) + l ≠ 0 := by positivity
  rw [fugacity, logistic]
  field_simp
  ring

end Fugacity

/-! ## `cor:operator-dual`

The duality relation of `eq:P-duality` sends the parameter zeros of `f` to `1 - ρ`.
Through `eq:logistic-spectrum` that is inversion on the spectrum.  Stated
unconditionally about two multisets of positive reals. -/

section OperatorDual

/-- **`cor:operator-dual`.**  If the odd-rank parameter zeros of the dual symbol are the
reflections `1 - ρ` of those of the symbol, then the dual transfer spectrum is the
inverse of the transfer spectrum. -/
theorem multiset_eq_map_inv_of_logistic {L M : Multiset ℝ}
    (hL : ∀ x ∈ L, 0 < x) (hM : ∀ x ∈ M, 0 < x)
    (h : M.map logistic = L.map fun x => 1 - logistic x) :
    M = L.map (·⁻¹) := by
  have hrefl : L.map (fun x => 1 - logistic x) = (L.map (·⁻¹)).map logistic := by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun x hx => ?_
    simp only [Function.comp_apply]
    exact (logistic_inv (hL x hx)).symm
  have hpos : ∀ x ∈ L.map (·⁻¹), 0 < x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    exact inv_pos.mpr (hL y hy)
  have hkey : M.map logistic = (L.map (·⁻¹)).map logistic := h.trans hrefl
  have hback : ∀ (N : Multiset ℝ), (∀ x ∈ N, 0 < x) →
      (N.map logistic).map (fun r => r / (1 - r)) = N := by
    intro N hN
    rw [Multiset.map_map]
    refine (Multiset.map_congr rfl fun x hx => ?_).trans (Multiset.map_id' N)
    simp only [Function.comp_apply]
    exact logistic_leftInv (hN x hx)
  calc M = (M.map logistic).map (fun r => r / (1 - r)) := (hback M hM).symm
    _ = ((L.map (·⁻¹)).map logistic).map (fun r => r / (1 - r)) := by rw [hkey]
    _ = L.map (·⁻¹) := hback _ hpos

/-- **`cor:operator-dual`, the self-dual case.**  A self-dual symbol has an
inversion-invariant transfer spectrum. -/
theorem map_inv_eq_self_of_selfDual {L : Multiset ℝ} (hL : ∀ x ∈ L, 0 < x)
    (h : L.map logistic = L.map fun x => 1 - logistic x) :
    L.map (·⁻¹) = L :=
  (multiset_eq_map_inv_of_logistic hL hL h).symm

/-- **`cor:operator-dual`, the odd residual dimension.**  An inversion-invariant multiset
of positive reals of odd cardinality contains `1`.  Inversion pairs the elements below `1`
with those above it, so the two counts agree and the remaining count has the parity of the
whole. -/
theorem one_mem_of_odd_card_of_map_inv_eq {L : Multiset ℝ} (hL : ∀ x ∈ L, 0 < x)
    (hinv : L.map (·⁻¹) = L) (hodd : Odd (Multiset.card L)) : (1 : ℝ) ∈ L := by
  classical
  by_contra hone
  have hlt : Multiset.card (L.filter fun x => x < 1)
      = Multiset.card (L.filter fun x => 1 < x) := by
    conv_rhs => rw [← hinv]
    rw [Multiset.filter_map, Multiset.card_map]
    refine congrArg Multiset.card (Multiset.filter_congr fun x hx => ?_)
    have hx0 : 0 < x := hL x hx
    simp only [Function.comp_apply, one_lt_inv_iff₀]
    exact ⟨fun h => ⟨hx0, h⟩, fun h => h.2⟩
  have hsplit : L.filter (fun x => x < 1) + L.filter (fun x => ¬ x < 1) = L :=
    Multiset.filter_add_not _ L
  have hnot : L.filter (fun x => ¬ x < 1) = L.filter fun x => 1 < x := by
    refine Multiset.filter_congr fun x hx => ?_
    have hne : x ≠ 1 := fun h => hone (h ▸ hx)
    exact ⟨fun h => lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne), fun h => not_lt.mpr h.le⟩
  rw [hnot] at hsplit
  have hcard := congrArg Multiset.card hsplit
  rw [Multiset.card_add, hlt] at hcard
  rw [← hcard] at hodd
  obtain ⟨j, hj⟩ := hodd
  omega

end OperatorDual

/-! ## `rem:transfer-not-Hermitian`

A totally nonnegative matrix with positive principal minors need not be symmetric,
normal, or diagonally symmetrizable. -/

section NotHermitian

/-- The witness for `rem:transfer-not-Hermitian`. -/
def notHermitianWitness : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 1]

theorem notHermitianWitness_eq_rootFactor : notHermitianWitness = rootFactor (1 : ℝ) 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [notHermitianWitness, rootFactor]

/-- The witness is totally nonnegative. -/
theorem minorsNonneg_notHermitianWitness (r : ℕ) : MinorsNonneg r notHermitianWitness := by
  rw [notHermitianWitness_eq_rootFactor]
  exact minorsNonneg_rootFactor (by norm_num) r 2

/-- Its three principal minors are all `1`, so `det(Id + ξ A)` has positive coefficients. -/
theorem notHermitianWitness_principal :
    notHermitianWitness 0 0 = 1 ∧ notHermitianWitness 1 1 = 1 ∧ notHermitianWitness.det = 1 := by
  refine ⟨by norm_num [notHermitianWitness], by norm_num [notHermitianWitness], ?_⟩
  rw [Matrix.det_fin_two]
  norm_num [notHermitianWitness]

theorem notHermitianWitness_not_symm : notHermitianWitness.transpose ≠ notHermitianWitness := by
  intro h
  have := congrFun (congrFun h 0) 1
  norm_num [notHermitianWitness, Matrix.transpose_apply] at this

theorem notHermitianWitness_not_normal :
    notHermitianWitness * notHermitianWitness.transpose
      ≠ notHermitianWitness.transpose * notHermitianWitness := by
  intro h
  have := congrFun (congrFun h 0) 0
  rw [Matrix.mul_apply, Matrix.mul_apply] at this
  norm_num [notHermitianWitness, Matrix.transpose_apply, Fin.sum_univ_two] at this

/-- **`rem:transfer-not-Hermitian`, the diagonal symmetrizability clause.**  No positive
diagonal conjugation `D A D⁻¹` makes the witness symmetric: conjugation cannot change
which off-diagonal entries vanish, and `A 0 1 = 0 ≠ 1 = A 1 0`. -/
theorem notHermitianWitness_not_diagSymmetrizable (c : Fin 2 → ℝ) (hc : ∀ i, c i ≠ 0) :
    ¬ (Matrix.diagonal c * notHermitianWitness * Matrix.diagonal c⁻¹).transpose
        = Matrix.diagonal c * notHermitianWitness * Matrix.diagonal c⁻¹ := by
  intro h
  have h10 := congrFun (congrFun h 0) 1
  simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.diagonal_apply, Pi.inv_apply,
    Fin.sum_univ_two, notHermitianWitness] at h10
  norm_num at h10
  rcases h10 with h10 | h10
  · exact hc 1 h10
  · exact hc 0 h10

end NotHermitian

/-! ## The exterior transfer block

`eq:K-nk`.  `Base/DualJT.lean` builds the window `T_{n,k}` and the shift `S_n^k`
transposed (`symbolWindow`, `shiftPow`), so the block defined here is the transpose of
the paper's `\what K_{n,k}`: rows `{k,…,n-1}` against columns `{0,…,m-1}`.  Determinants,
spectra and total nonnegativity are unaffected. -/

section Split

variable {k m n : ℕ}

theorem lowIdx_inj_iff (hn : k + m = n) (a b : Fin k) :
    lowIdx hn (m := m) a = lowIdx hn b ↔ a = b :=
  ⟨fun h => (strictMono_lowIdx hn).injective h, fun h => h ▸ rfl⟩

theorem highIdx_inj_iff (hn : k + m = n) (a b : Fin m) :
    highIdx hn (k := k) a = highIdx hn b ↔ a = b :=
  ⟨fun h => (strictMono_highIdx hn).injective h, fun h => h ▸ rfl⟩

theorem highIdx_ne_lowIdx (hn : k + m = n) (a : Fin m) (b : Fin k) :
    highIdx hn a ≠ lowIdx hn b := fun h => by
  have hv := congrArg Fin.val h
  rw [highIdx_val, lowIdx_val] at hv
  exact absurd b.isLt (by omega)

end Split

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

theorem mul_shiftPow_apply_high (hn : k + m = n) (hm : m + k = n)
    (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (v : Fin m) :
    (A * shiftPow (R := ℝ) k n) i (highIdx hn v) = A i (lowIdx hm v) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (lowIdx hm v)]
  · have hone : shiftPow (R := ℝ) k n (lowIdx hm v) (highIdx hn v) = 1 := by
      simp only [shiftPow, Matrix.of_apply, highIdx_val, lowIdx_val]
      exact ite_eq_left (by omega)
    rw [hone, mul_one]
  · intro l _ hl
    have hne : ¬ (((highIdx hn v : Fin n) : ℕ) = (l : ℕ) + k) := by
      rw [highIdx_val]
      intro hc
      exact hl (Fin.ext (by rw [lowIdx_val]; omega))
    simp only [shiftPow, Matrix.of_apply, ite_eq_right hne, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem mul_shiftPow_apply_low (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n)
    (hj : (j : ℕ) < k) : (A * shiftPow (R := ℝ) k n) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  have hne : ¬ ((j : ℕ) = (l : ℕ) + k) := by omega
  simp only [shiftPow, Matrix.of_apply, ite_eq_right hne, mul_zero]

/-! ### The transfer block and `eq:operator-det` -/

/-- **`eq:K-nk`**, transposed: `Σ W⁻¹ Σ` restricted to rows `{k,…,n-1}` and columns
`{0,…,m-1}`. -/
noncomputable def transferBlock (hn : k + m = n) (hm : m + k = n)
    (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (sigmaConj W⁻¹).submatrix (highIdx hn) (lowIdx hm)

/-- **`eq:operator-det`.**  Checkerboard conjugation turns the pencil `p W + q S^k` into
`p Id_n + (-1)^k q (Σ W⁻¹ Σ) S^k`, whose first `k` columns vanish; the block-triangular
split strips the factor `p^k` and leaves the transfer block. -/
theorem det_pencil_eq_transferBlock (hn : k + m = n) (hm : m + k = n)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsUnit W.det) (p q : ℝ) :
    (p • W + q • shiftPow (R := ℝ) k n).det
      = W.det * (p ^ k * (p • (1 : Matrix (Fin m) (Fin m) ℝ)
          + ((-1 : ℝ) ^ k * q) • transferBlock hn hm W).det) := by
  have hconj : sigmaConj (p • (1 : Matrix (Fin n) (Fin n) ℝ)
        + q • (W⁻¹ * shiftPow (R := ℝ) k n))
      = p • (1 : Matrix (Fin n) (Fin n) ℝ)
        + ((-1 : ℝ) ^ k * q) • (sigmaConj W⁻¹ * shiftPow (R := ℝ) k n) := by
    rw [sigmaConj_add, sigmaConj_smul, sigmaConj_smul, sigmaConj_one, sigmaConj_mul,
      sigmaConj_shiftPow, Matrix.mul_smul, smul_smul, mul_comm q ((-1 : ℝ) ^ k)]
  have hzero : ∀ i j : Fin n, (j : ℕ) < k →
      (((-1 : ℝ) ^ k * q) • (sigmaConj W⁻¹ * shiftPow (R := ℝ) k n)) i j = 0 := by
    intro i j hj
    simp only [Matrix.smul_apply, smul_eq_mul,
      mul_shiftPow_apply_low (sigmaConj W⁻¹) i j hj, mul_zero]
  have hblk : ((((-1 : ℝ) ^ k * q) • (sigmaConj W⁻¹ * shiftPow (R := ℝ) k n)).submatrix
      (highIdx hn) (highIdx hn)) = ((-1 : ℝ) ^ k * q) • transferBlock hn hm W := by
    ext u v
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, transferBlock]
    rw [mul_shiftPow_apply_high hn hm]
  have key : (p • (1 : Matrix (Fin n) (Fin n) ℝ) + q • (W⁻¹ * shiftPow (R := ℝ) k n)).det
      = p ^ k * (p • (1 : Matrix (Fin m) (Fin m) ℝ)
          + ((-1 : ℝ) ^ k * q) • transferBlock hn hm W).det := by
    rw [← det_sigmaConj, hconj, det_smul_one_add_of_firstCols_zero hn hzero p, hblk]
  rw [det_smul_add_smul W (shiftPow (R := ℝ) k n) hW p q, key]

/-- **`eq:operator-det` for the staircase minor.**  `D_{n,k}(p) = Δ_{n,k} p^k
det(p Id_m + (-1)^k (1-p) K̂)`. -/
theorem staircaseMinor_eq_transferBlock (hn : k + m = n) (hm : m + k = n) {d : ℕ → ℝ}
    (hd0 : d 0 = 1) (hW : IsUnit (symbolWindow d k n).det) (p : ℝ) :
    staircaseMinor p d k n
      = (symbolWindow d k n).det * (p ^ k * (p • (1 : Matrix (Fin m) (Fin m) ℝ)
          + ((-1 : ℝ) ^ k * (1 - p)) • transferBlock hn hm (symbolWindow d k n)).det) := by
  rw [staircaseMinor_eq_det_pencilWindow p d hd0, pencilWindow,
    det_pencil_eq_transferBlock hn hm hW p (1 - p)]

end Transfer

/-! ## Jacobi's complementary-minor identity for `Σ A⁻¹ Σ`

One lemma serves both `eq:transfer-determinant` (selection size `m`) and
`eq:transfer-entry` (selection size `1`).  The checkerboard sign that
`det_submatrix_sigmaConj` produces is exactly the sign Jacobi's identity carries, so the
signed identity holds with no sign at all — the absolute value in
`eq:transfer-determinant` is unnecessary. -/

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

/-- **Jacobi's complementary-minor identity for `Σ A⁻¹ Σ`, sign-free.**  A minor of the
checkerboard-conjugated inverse on rows `f` and columns `g`, times `det A`, is the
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

/-- **`eq:transfer-determinant`, signed.**  `det K̂ · Δ_{n,k} = Δ_{k,n}`.  The paper states
this with an absolute value; no sign appears. -/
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

/-- **`eq:transfer-determinant` for the staircase windows.** -/
theorem det_transferBlock_symbolWindow (hn : k + m = n) (hm : m + k = n) {d : ℕ → ℝ}
    (hW : IsUnit (symbolWindow d k n).det) :
    (transferBlock hn hm (symbolWindow d k n)).det * (symbolWindow d k n).det
      = (symbolWindow d n k).det := by
  rw [det_transferBlock_mul_det hn hm hW, submatrix_symbolWindow_high_low hn hm]

/-- **`eq:transfer-entry`, signed.**  Each entry of the transfer block, times `Δ_{n,k}`, is
the minor of `T_{n,k}` obtained by deleting one row and one column; again no sign. -/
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
complementary minor of `eq:transfer-entry`, whenever `det W > 0`. -/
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

/-- **`eq:transfer-entry` with the canonical complements.**  `Fin.succAbove` enumerates
the complement of a single index in increasing order, so the deleted-row/deleted-column
minor needs no auxiliary selection data. -/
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

/-- Every minor of the transfer block is a minor of `Σ W⁻¹ Σ`, so total nonnegativity of
`W` with `det W > 0` passes to `K̂`. -/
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

/-- The three hypotheses of the oscillation criterion invoked in the proof of
`thm:transfer`: totally nonnegative, nonsingular, and positive on the first sub- and
super-diagonals. -/
structure OscillatoryCriterion {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : Prop where
  /-- Totally nonnegative. -/
  minorsNonneg : ∀ r, MinorsNonneg r M
  /-- Nonsingular. -/
  nonsingular : M.det ≠ 0
  /-- Positive on the first sub- and super-diagonals. -/
  offDiag_pos : ∀ u v : Fin m, ((u : ℕ) = (v : ℕ) + 1 ∨ (v : ℕ) = (u : ℕ) + 1) → 0 < M u v

/-- **`thm:transfer`, the reduction of the oscillation claim.**  On a strict stratum the
transfer block satisfies the first two hypotheses of the criterion outright.  The third
stays a hypothesis here; `transferBlock_apply_pos_iff` turns it into positivity of the
sub- and super-diagonal minors of `eq:transfer-entry`, which is what the skew-hook
estimate supplies. -/
theorem oscillatoryCriterion_transferBlock (hn : k + m = n) (hm : m + k = n)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : ∀ r, MinorsNonneg r W) (hdet : 0 < W.det)
    (hc : (W.submatrix (highIdx hm) (lowIdx hn)).det ≠ 0)
    (hoff : ∀ u v : Fin m, ((u : ℕ) = (v : ℕ) + 1 ∨ (v : ℕ) = (u : ℕ) + 1) →
      0 < transferBlock hn hm W u v) :
    OscillatoryCriterion (transferBlock hn hm W) where
  minorsNonneg := minorsNonneg_transferBlock hn hm hW hdet
  nonsingular := det_transferBlock_ne_zero hn hm (isUnit_iff_ne_zero.mpr hdet.ne') hc
  offDiag_pos := hoff

/-- **`thm:transfer`, the oscillation reduction with the skew-hook input in the type.**
The only unproved ingredient is positivity of the `n-1` sized minors of `W` obtained by
deleting one row and one column, taken at adjacent index pairs; that is exactly what the
skew-hook estimate supplies, and it is stated here as a hypothesis about `W` rather than
about `K̂`. -/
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

/-! ## `cor:principal-minor-transform`

The odd-rank branch of `eq:operator-det` in the fugacity coordinate, expanded by principal
minors, with every coefficient nonnegative. -/

section FugacityTransform

variable {k m n : ℕ}

/-- **`cor:principal-minor-transform`, first equality.**  For odd `k` and `p ≠ 0`,
`D_{n,k}(p) = Δ_{n,k} p^n det(Id_m + ξ K̂)` with `ξ` the fugacity coordinate of `p`. -/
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

/-- **`cor:principal-minor-transform`, as displayed.**  With `p = 1/(1-ξ)` the fugacity
transform `Z_{n,k}(ξ) = ((1-ξ)^m/Δ_{n,k}) P_{n,k}(p)` is the transfer determinant
`det(Id_m + ξ K̂)`, stated here cleared of the division by `Δ_{n,k}`. -/
theorem fugacityTransform_eq (hn : k + m = n) (hm : m + k = n) {d : ℕ → ℝ}
    (hd0 : d 0 = 1) (hW : IsUnit (symbolWindow d k n).det) (hk : Odd k) {ξ : ℝ} (hξ : ξ < 0) :
    (1 - ξ) ^ m * (staircaseMinor (fugacityInv ξ) d k n / fugacityInv ξ ^ k)
      = (symbolWindow d k n).det
          * (1 + ξ • transferBlock hn hm (symbolWindow d k n)).det := by
  have hp : fugacityInv ξ ≠ 0 := ne_of_gt (fugacityInv_mem_Ioo hξ).1
  have hfx : fugacity (fugacityInv ξ) = ξ :=
    fugacity_fugacityInv (ne_of_lt (by linarith : (ξ : ℝ) < 1))
  have hone : (1 - ξ) * fugacityInv ξ = 1 := by
    have h := one_sub_fugacity_mul hp; rwa [hfx] at h
  have hcancel : (1 - ξ) ^ m * fugacityInv ξ ^ m = 1 := by rw [← mul_pow, hone, one_pow]
  have hmain := staircaseMinor_eq_fugacity_det hn hm hd0 hW hk hp
  rw [hfx] at hmain
  have hpn : fugacityInv ξ ^ n = fugacityInv ξ ^ m * fugacityInv ξ ^ k := by
    rw [← pow_add, Nat.add_comm m k, hn]
  rw [hmain, hpn]
  set D := (symbolWindow d k n).det
  set T := (1 + ξ • transferBlock hn hm (symbolWindow d k n)).det
  set q := fugacityInv ξ
  have hqk : q ^ k ≠ 0 := pow_ne_zero _ hp
  field_simp
  linear_combination D * T * hcancel

/-- **`cor:principal-minor-transform`, second equality.**  The principal-minor expansion of
the transfer determinant. -/
theorem staircaseMinor_eq_fugacity_sum (hn : k + m = n) (hm : m + k = n) {d : ℕ → ℝ}
    (hd0 : d 0 = 1) (hW : IsUnit (symbolWindow d k n).det) (hk : Odd k) {p : ℝ} (hp : p ≠ 0) :
    staircaseMinor p d k n
      = (symbolWindow d k n).det * p ^ n *
          ∑ s : Finset (Fin m), fugacity p ^ s.card *
            ((transferBlock hn hm (symbolWindow d k n)).submatrix
              (Subtype.val : s → Fin m) Subtype.val).det := by
  rw [staircaseMinor_eq_fugacity_det hn hm hd0 hW hk hp,
    det_one_add_smul_eq_sum_principal _ (fugacity p)]

/-- **`cor:principal-minor-transform`, the coefficient nonnegativity.**  Every coefficient
of the fugacity transform is a sum of principal minors of a totally nonnegative matrix. -/
theorem transfer_fugacity_coeff_nonneg (hn : k + m = n) (hm : m + k = n)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : ∀ r, MinorsNonneg r W) (hdet : 0 < W.det) (r : ℕ) :
    0 ≤ ∑ s ∈ Finset.univ.powersetCard r,
          ((transferBlock hn hm W).submatrix (Subtype.val : s → Fin m) Subtype.val).det :=
  sum_powersetCard_det_nonneg (minorsNonneg_transferBlock hn hm hW hdet) r

end FugacityTransform


end EdreiClass
