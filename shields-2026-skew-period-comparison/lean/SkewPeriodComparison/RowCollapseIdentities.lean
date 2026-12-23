/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
import SkewPeriodComparison.ExactHighIdentity
import SkewPeriodComparison.RowCollapse
import SkewMarkedFactor.TwoRowFormulas

/-!
# Actual two-row identities for row collapse

Formalizes `lem:row-collapse` of `shields-2026-skew-period-comparison.tex`.
The overlap-two outer gives the exact signed identity. Canceling the row
normalizer in the polynomial ring before specialization gives both moment
families in a residue, including when the row normalizer vanishes there.
-/

namespace SkewPeriodComparison.RowCollapseIdentities

open MvPolynomial SkewGluing SkewGluing.Plan SkewMarkedFactor

/-- The actual outer with row lengths `i,j` and overlap two. -/
def overlapTwoOuter (i j : ℕ+) (hi : 2 ≤ (i : ℕ)) (hj : 2 ≤ (j : ℕ)) : Diagram :=
  twoRowInner ⟨i, j, 1, 0, by omega, by omega⟩

/-- The actual row moment before multiplication by the row normalizer. -/
noncomputable abbrev rowMoment (ω : MarkedInner) (j : ℕ) : Lambda :=
  cellSchur (rowComposite ω j)

private theorem rowMoment_one (ω : MarkedInner) : rowMoment ω 1 = cellSchur ω.E := by
  have h := SkewPeriodComparison.compositionMap_X_one ω
  simpa only [compositionMap_X, modifiedGen, PNat.one_coe, Nat.sub_self, pow_zero, one_mul] using h

/-- The exact signed first identity of `lem:row-collapse`, with its actual two-row outer. -/
theorem row_product_difference {ω : MarkedInner} (hω : ω.IsLegal)
    (i j : ℕ+) (hi : 2 ≤ (i : ℕ)) (hj : 2 ≤ (j : ℕ)) :
    let D := overlapTwoOuter i j hi hj
    let k : ℕ+ := ⟨(i : ℕ) + (j : ℕ) - 1, by omega⟩
    compositionMap ω (X i) * compositionMap ω (X j) -
        cellSchur ω.E * compositionMap ω (X k) =
      (-1 : Lambda) ^ signExponent ω D *
        (normalizerRow ω ^ ((i : ℕ) + (j : ℕ) - 2) * normalizerColumn ω ^ 2 *
          normalizerDiagonal ω) * cellSchur (ω.compose D) := by
  dsimp only
  let D := overlapTwoOuter i j hi hj
  let k : ℕ+ := ⟨(i : ℕ) + (j : ℕ) - 1, by omega⟩
  change compositionMap ω (X i) * compositionMap ω (X j) -
    cellSchur ω.E * compositionMap ω (X k) = _
  have hD : IsConnectedSkew D := twoRowInner_connected _
  have htop : (i : ℤ) + (j : ℤ) - 1 = (k : ℤ) := by
    change (i : ℤ) + (j : ℤ) - 1 = (((i : ℕ) + (j : ℕ) - 1 : ℕ) : ℤ)
    omega
  have hSchur : cellSchur D = X i * X j - X 1 * X k := by
    change cellSchur (twoRowInner _) = _
    rw [twoRowInner_schur]
    change SkewGluing.hh (i : ℤ) * SkewGluing.hh (j : ℤ) -
      SkewGluing.hh ((1 : ℕ+) : ℤ) * SkewGluing.hh ((i : ℤ) + (j : ℤ) - 1) = _
    rw [htop]
    simp only [SkewGluing.hh_pnat]
  have hCard : D.card = (i : ℕ) + (j : ℕ) := twoRowInner_card _
  have hRows : numRows D = 2 := numRows_translate_cells _ _
  have hSpan : span D = (i : ℕ) + (j : ℕ) - 1 := by
    have h := span_eq_of_isConnectedSkew hD
    change (span D : ℤ) = maxContent (twoRows (i : ℕ) (j : ℕ) 1 _ _) -
      minContent (twoRows (i : ℕ) (j : ℕ) 1 _ _) + 1 at h
    rw [twoRows_maxContent, twoRows_minContent] at h
    omega
  have hCols := span_add_one_eq_numRows_add_numCols hD
  have hNorm : normalizationFactor ω D =
      normalizerRow ω ^ ((i : ℕ) + (j : ℕ) - 2) * normalizerColumn ω ^ 2 *
        normalizerDiagonal ω := by
    have hc : D.card - numCols D = 2 := by omega
    have hz : D.card - span D = 1 := by omega
    rw [normalizationFactor, hc, hz, pow_one, hCard, hRows]
  have h := compositionMap_cellSchur hω hD
  rw [hSchur, map_sub, map_mul, map_mul, SkewPeriodComparison.compositionMap_X_one,
    fullNormalizer, hNorm] at h
  exact h

private theorem cancel_row_power {R : Type*} [CommRing R] [IsDomain R]
    (A B Z f bi bj bk s S : R) (hA : A ≠ 0) {m n k e : ℕ}
    (hmn : m + n = e) (hk : k = e)
    (h : (A ^ m * bi) * (A ^ n * bj) - f * (A ^ k * bk) = s * (A ^ e * B ^ 2 * Z) * S) :
    bi * bj - f * bk = s * (B ^ 2 * Z) * S := by
  subst k
  have hPow : A ^ m * A ^ n = A ^ e := by rw [← pow_add, hmn]
  apply mul_left_cancel₀ (pow_ne_zero e hA)
  calc
    _ = (A ^ m * bi) * (A ^ n * bj) - f * (A ^ e * bk) := by
      rw [mul_sub, ← hPow]
      ring
    _ = _ := h.trans (by ring)

/-- Cancel the common row normalizer in the original polynomial ring, not in the residue. -/
theorem row_moment_difference {ω : MarkedInner} (hω : ω.IsLegal)
    (i j : ℕ+) (hi : 2 ≤ (i : ℕ)) (hj : 2 ≤ (j : ℕ)) :
    let D := overlapTwoOuter i j hi hj
    rowMoment ω i * rowMoment ω j - cellSchur ω.E * rowMoment ω ((i : ℕ) + (j : ℕ) - 1) =
      (-1 : Lambda) ^ signExponent ω D *
        (normalizerColumn ω ^ 2 * normalizerDiagonal ω) * cellSchur (ω.compose D) := by
  dsimp only
  let D := overlapTwoOuter i j hi hj
  let A := normalizerRow ω
  let B := normalizerColumn ω
  let Z := normalizerDiagonal ω
  let e := (i : ℕ) + (j : ℕ) - 2
  have h := row_product_difference hω i j hi hj
  dsimp only at h
  let k : ℕ+ := ⟨(i : ℕ) + (j : ℕ) - 1, by omega⟩
  change compositionMap ω (X i) * compositionMap ω (X j) -
      cellSchur ω.E * compositionMap ω (X k) = _ at h
  rw [compositionMap_X ω i, compositionMap_X ω j, compositionMap_X ω k] at h
  change (A ^ ((i : ℕ) - 1) * rowMoment ω i) * (A ^ ((j : ℕ) - 1) * rowMoment ω j) -
      cellSchur ω.E * (A ^ (((i : ℕ) + (j : ℕ) - 1) - 1) *
        rowMoment ω ((i : ℕ) + (j : ℕ) - 1)) =
    (-1 : Lambda) ^ signExponent ω D * (A ^ e * B ^ 2 * Z) * cellSchur (ω.compose D) at h
  have hmn : (i : ℕ) - 1 + ((j : ℕ) - 1) = e := by dsimp only [e]; omega
  have hk : (i : ℕ) + (j : ℕ) - 1 - 1 = e := by dsimp only [e]; omega
  exact cancel_row_power (R := Lambda) A B Z (cellSchur ω.E) (rowMoment ω i) (rowMoment ω j)
    (rowMoment ω ((i : ℕ) + (j : ℕ) - 1)) ((-1) ^ signExponent ω D)
    (cellSchur (ω.compose D)) (normalizers_ne_zero hω.readoutLegal).1 hmn hk h

/-- Both geometric moment sequences at a residue with `BZ = 0` and `f ≠ 0`.
The ratios are taken from the actual two-cell row; no row-normalizer nonvanishing is required. -/
theorem row_moments_at_residue {K : Type*} [Field K] [Algebra ℚ K]
    {ω : MarkedInner} (hω : ω.IsLegal) (ev : Lambda →ₐ[ℚ] K)
    (hBZ : ev (normalizerColumn ω * normalizerDiagonal ω) = 0)
    (hf : ev (cellSchur ω.E) ≠ 0) :
    let f := ev (cellSchur ω.E)
    let τ := ev (rowMoment ω 2) / f
    let v := ev (compositionMap ω (X 2)) / f ^ 2
    ∀ j : ℕ+, ev (rowMoment ω j) = f * τ ^ ((j : ℕ) - 1) ∧
      ev (compositionMap ω (X j)) = f ^ (j : ℕ) * v ^ ((j : ℕ) - 1) := by
  dsimp only
  let f := ev (cellSchur ω.E)
  let R (n : ℕ) := ev (rowMoment ω n)
  let τ := R 2 / f
  let v := ev (compositionMap ω (X 2)) / f ^ 2
  let a := ev (normalizerRow ω)
  have hfτ : f * τ = R 2 := by
    dsimp only [τ]
    rw [mul_div_left_comm, div_self hf, mul_one]
  have hB₂Z : ev (normalizerColumn ω ^ 2 * normalizerDiagonal ω) = 0 := by
    rw [pow_two, mul_assoc, map_mul, hBZ, mul_zero]
  have h₁ : R 1 = f := congrArg ev (rowMoment_one ω)
  have hstep (n : ℕ) : f * R (n + 2) = R 2 * R (n + 1) := by
    cases n with
    | zero => rw [h₁, mul_comm]
    | succ n =>
      let j : ℕ+ := ⟨n + 2, by omega⟩
      have h := congrArg ev (row_moment_difference hω 2 j (by decide) (by dsimp [j]; omega))
      simp only [map_sub, map_mul, hB₂Z, mul_zero, zero_mul, sub_eq_zero] at h
      have hh : (2 : ℕ) + (n + 2) - 1 = n + 1 + 2 := by omega
      change R 2 * R (n + 2) = f * R (2 + (n + 2) - 1) at h
      simpa only [hh] using h.symm
  have hR (n : ℕ) : R (n + 1) = f * τ ^ n := by
    induction n with
    | zero => simpa only [pow_zero, mul_one] using h₁
    | succ n ih =>
      apply mul_left_cancel₀ hf
      change f * R (n + 2) = f * (f * τ ^ (n + 1))
      rw [hstep n, ih, pow_succ, ← hfτ]
      ring
  have hv : f * v = a * τ := by
    have h₂ : ev (compositionMap ω (X 2)) = a * R 2 := by
      rw [compositionMap_X, modifiedGen]
      simp only [map_mul, show ((2 : ℕ+) : ℕ) - 1 = 1 from rfl, pow_one]
      rfl
    dsimp only [v, τ]
    rw [h₂]
    field_simp [hf]
  intro j
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero j.ne_zero
  have hj : (j : ℕ) - 1 = n := by omega
  have hRow : ev (rowMoment ω j) = f * τ ^ n := by
    change R (j : ℕ) = _
    rw [hn]
    exact hR n
  change (ev (rowMoment ω j) = f * τ ^ ((j : ℕ) - 1)) ∧
    (ev (compositionMap ω (X j)) = f ^ (j : ℕ) * v ^ ((j : ℕ) - 1))
  rw [hj]
  refine ⟨hRow, ?_⟩
  rw [compositionMap_X, modifiedGen, map_mul, map_pow, hj, hRow, hn]
  change a ^ n * (f * τ ^ n) = f ^ n.succ * v ^ n
  calc
    _ = f * (a * τ) ^ n := by rw [mul_pow]; ring
    _ = _ := by rw [← hv, mul_pow, pow_succ]; ring

/-- The polynomial and degree clauses in the same residue, even if the middle alone
survives and the column factor vanishes. -/
theorem row_collapse_at_residue {K : Type*} [Field K] [Algebra ℚ K]
    {ω : MarkedInner} (hω : ω.IsLegal) (ev : Lambda →ₐ[ℚ] K)
    (hBZ : ev (normalizerColumn ω * normalizerDiagonal ω) = 0)
    (hf : ev (cellSchur ω.E) ≠ 0) {R : Lambda} {b : ℕ}
    (hR : R.IsWeightedHomogeneous rowWeight (b + 1))
    (hTop : R.coeff (Finsupp.single b.succPNat 1) ≠ 0) :
    ev (compositionMap ω R) = ev (cellSchur ω.E) ^ (b + 1) *
      Polynomial.aeval (ev (compositionMap ω (X 2)) / ev (cellSchur ω.E) ^ 2) (rowCollapse R) ∧
    (rowCollapse R).natDegree = b := by
  let f := ev (cellSchur ω.E)
  let v := ev (compositionMap ω (X 2)) / f ^ 2
  have he : ev.comp (compositionMap ω) =
      MvPolynomial.aeval (fun j : ℕ+ => f ^ (j : ℕ) * v ^ ((j : ℕ) - 1)) := by
    apply MvPolynomial.algHom_ext
    intro j
    simpa only [AlgHom.comp_apply, MvPolynomial.aeval_X] using
      (row_moments_at_residue hω ev hBZ hf j).2
  have hw : R.IsWeightedHomogeneous rowWeight (b.succPNat : ℕ) := hR
  constructor
  · exact (DFunLike.congr_fun he R).trans (rowCollapse_specialize hw f v)
  · exact rowCollapse_natDegree hw hTop

end SkewPeriodComparison.RowCollapseIdentities
