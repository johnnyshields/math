/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/PhysicalPoleTensor.lean (dependency closure of the cell admission)
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Shields.LinearAlgebra.Matrix.ToeplitzLower
import SkewRestorationClock.EmbeddedInverse
import SkewRestorationClock.RankOnePolarization

/-!
# The full physical anchor inverse and its pole tensor

The full inverse formula separates the complete negative inverse into the proper
solve and its Schur-complement term. The two boundary factors are constructed from
that same proper inverse. Physical flag placement and
Toeplitz conjugation put the factors in output-column and reversed-input-row order.
The specialization acts on a regular cleared numerator, never on a field inverse at
its pole.
-/

open scoped BigOperators Matrix

namespace SkewRestorationClock

section Border

variable {I C R : Type*} [Fintype I] [Fintype C] [CommRing R]

/-- The complete anchor restricted to its actual flags, with the extra row and column
last in their respective index types (not necessarily last in physical coordinates). -/
def anchorBorder (A : Matrix I C R) (b : I → R) (v : C → R) (h : R) :
    Matrix (I ⊕ Unit) (C ⊕ Unit) R :=
  Matrix.fromBlocks A (Matrix.of fun i (_ : Unit) => b i)
    (Matrix.of fun (_ : Unit) j => v j) (Matrix.of fun (_ _ : Unit) => h)

/-- The true scalar remaining after eliminating the complete proper matrix. -/
def anchorSchur (B : Matrix C I R) (b : I → R) (v : C → R) (h : R) : R :=
  h - v ⬝ᵥ (B *ᵥ b)

/-- The creation column: its coefficient at the added output column is one. -/
def anchorOutput (B : Matrix C I R) (b : I → R) : C ⊕ Unit → R :=
  Sum.elim (-(B *ᵥ b)) (fun _ => 1)

/-- The terminal residual row: its coefficient at the added input row is one. -/
def anchorInput (B : Matrix C I R) (v : C → R) : I ⊕ Unit → R :=
  Sum.elim (-(v ᵥ* B)) (fun _ => 1)

private def padProper (B : Matrix C I R) : Matrix (C ⊕ Unit) (I ⊕ Unit) R :=
  Matrix.fromBlocks B 0 0 0

private theorem anchor_border_mul_output [DecidableEq I] (A : Matrix I C R)
    (B : Matrix C I R) (b : I → R) (v : C → R) (h : R) (hAB : A * B = 1) :
    anchorBorder A b v h *ᵥ anchorOutput B b =
      Sum.elim (0 : I → R) (fun _ => anchorSchur B b v h) := by
  rw [anchorBorder, Matrix.fromBlocks_mulVec]
  funext i
  rcases i with i | ⟨⟩
  · change (A *ᵥ (-(B *ᵥ b))) i +
        (Matrix.of (fun i (_ : Unit) => b i) *ᵥ (fun _ => 1)) i = 0
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
    simp [Matrix.mulVec, dotProduct]
  · change (Matrix.of (fun (_ : Unit) j => v j) *ᵥ (-(B *ᵥ b))) () +
        (Matrix.of (fun (_ _ : Unit) => h) *ᵥ (fun _ => 1)) () = anchorSchur B b v h
    rw [Matrix.mulVec_neg, Pi.neg_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_unique, mul_one, anchorSchur]
    rw [sub_eq_add_neg, add_comm]

/-- The cleared block inverse follows from a right inverse calculation over the regular
ring. In particular no invertibility of the Schur scalar in that ring is required. -/
theorem anchor_border_mul_cleared_inverse [DecidableEq I] (A : Matrix I C R)
    (B : Matrix C I R) (b : I → R) (v : C → R) (h : R) (hAB : A * B = 1) :
    anchorBorder A b v h * (anchorSchur B b v h • padProper B +
      Matrix.vecMulVec (anchorOutput B b) (anchorInput B v)) =
      anchorSchur B b v h • (1 : Matrix (I ⊕ Unit) (I ⊕ Unit) R) := by
  have hvB : Matrix.of (fun (_ : Unit) j => v j) * B =
      Matrix.of (fun (_ : Unit) j => (v ᵥ* B) j) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.of_apply]
  have hp : anchorBorder A b v h * padProper B =
      Matrix.fromBlocks (1 : Matrix I I R) 0 (Matrix.of fun (_ : Unit) j => (v ᵥ* B) j) 0 := by
    rw [anchorBorder, padProper, Matrix.fromBlocks_multiply, hAB]
    simp only [Matrix.mul_zero, add_zero, hvB]
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_vecMulVec, hp,
    anchor_border_mul_output A B b v h hAB]
  ext i j
  rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩ <;>
    simp [Matrix.fromBlocks, Matrix.one_apply, Matrix.vecMulVec_apply, anchorInput, smul_eq_mul]

/-- The inverse of the complete bordered matrix after extension to the physical field.
The Schur scalar is inverted only there. -/
theorem anchor_border_inverse {K : Type*} [Field K] [DecidableEq I]
    (e : R →+* K) (A B : Matrix I I R) (b v : I → R) (h : R)
    (hAB : A * B = 1) (hχ : e (anchorSchur B b v h) ≠ 0) :
    ((anchorBorder A b v h).map e)⁻¹ = (padProper B).map e +
      (e (anchorSchur B b v h))⁻¹ •
        (Matrix.vecMulVec (anchorOutput B b) (anchorInput B v)).map e := by
  let χ := anchorSchur B b v h
  let T := Matrix.vecMulVec (anchorOutput B b) (anchorInput B v)
  have hc := congrArg (fun M : Matrix (I ⊕ Unit) (I ⊕ Unit) R => M.map e)
    (anchor_border_mul_cleared_inverse A B b v h hAB)
  change ((anchorBorder A b v h) * (χ • padProper B + T)).map e = (χ •
    (1 : Matrix (I ⊕ Unit) (I ⊕ Unit) R)).map e at hc
  simp only [Matrix.map_mul, Matrix.map_add e (map_add e),
    Matrix.map_smulₛₗ e e χ (map_mul e χ), Matrix.map_one e (map_zero e) (map_one e)] at hc
  have hχ' : e χ ≠ 0 := hχ
  apply Matrix.inv_eq_right_inv
  change (anchorBorder A b v h).map e * ((padProper B).map e + (e χ)⁻¹ • T.map e) = 1
  calc
    _ = (e χ)⁻¹ • ((anchorBorder A b v h).map e *
        (e χ • (padProper B).map e + T.map e)) := by
      simp only [Matrix.mul_add, Matrix.mul_smul, smul_add, smul_smul,
        inv_mul_cancel₀ hχ', one_smul]
    _ = _ := by rw [hc, smul_smul, inv_mul_cancel₀ hχ', one_smul]

/-- The connected determinant is the proper determinant times the scalar Schur complement.
In the coordinates where `h` is the only moving entry, this is the monic pole parameter. -/
theorem anchor_border_det [DecidableEq I] (A B : Matrix I I R) (b v : I → R) (h : R)
    (hAB : A * B = 1) :
    (anchorBorder A b v h).det = A.det * anchorSchur B b v h := by
  let : Invertible A := invertibleOfRightInverse A B hAB
  rw [anchorBorder, Matrix.det_fromBlocks₁₁]
  congr 1
  rw [Matrix.det_unique (n := Unit)]
  change h - (Matrix.of (fun (_ : Unit) j => v j) * B *
      Matrix.of (fun i (_ : Unit) => b i)) () () = anchorSchur B b v h
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, anchorSchur, Matrix.mulVec, dotProduct, Matrix.of_apply]

/-- Localizing at the full determinant rather than its proper minor selects precisely the
scalar in the cleared inverse. -/
theorem anchor_schur_vanish_iff_det {k : Type*} [Field k] [DecidableEq I]
    (ρ : R →+* k) (A B : Matrix I I R) (b v : I → R) (h : R) (hAB : A * B = 1) :
    ρ (anchorSchur B b v h) = 0 ↔ ρ (anchorBorder A b v h).det = 0 := by
  have hd : ρ A.det * ρ B.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_one, map_mul, map_one] using
      congrArg (fun M : Matrix I I R => ρ M.det) hAB
  have ha : ρ A.det ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hd
    exact zero_ne_one hd
  rw [anchor_border_det A B b v h hAB, map_mul, mul_eq_zero]
  exact ⟨Or.inr, fun hd' => hd'.resolve_left ha⟩

end Border

section Flags

variable {I ι R : Type*} [Fintype I] [Fintype ι] [DecidableEq ι] [CommRing R]

private def selector {J : Type*} (f : J → ι) : Matrix J ι R :=
  (1 : Matrix ι ι R).submatrix f id

/-- Position the creation column at the actual physical output flags. -/
def placedAnchorOutput (cols : (I ⊕ Unit) ↪ ι) (B : Matrix I I R) (b : I → R) : ι → R :=
  (selector cols).transpose *ᵥ anchorOutput B b

/-- Position the terminal residual row at the actual physical input flags. -/
def placedAnchorInput (rows : (I ⊕ Unit) ↪ ι) (B : Matrix I I R) (v : I → R) : ι → R :=
  anchorInput B v ᵥ* selector rows

omit [Fintype ι] in
private theorem selector_transpose_mulVec_at {J : Type*} [Fintype J] (f : J ↪ ι)
    (x : J → R) (j : J) : ((selector f).transpose *ᵥ x) (f j) = x j := by
  classical
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single j]
  · simp [selector, Matrix.one_apply]
  · intro k _ hk
    have hkj : f k ≠ f j := fun h => hk (f.injective h)
    simp [selector, hkj]
  · simp

omit [Fintype ι] in
/-- The actual added output is the constant term of the creation column. -/
theorem placed_anchor_output_boundary (cols : (I ⊕ Unit) ↪ ι) (B : Matrix I I R) (b : I → R) :
    placedAnchorOutput cols B b (cols (Sum.inr ())) = 1 :=
  selector_transpose_mulVec_at cols (anchorOutput B b) (Sum.inr ())

omit [Fintype ι] in
/-- The actual added input is the constant term of the reversed terminal residual row. -/
theorem placed_anchor_input_boundary (rows : (I ⊕ Unit) ↪ ι) (B : Matrix I I R) (v : I → R) :
    placedAnchorInput rows B v (rows (Sum.inr ())) = 1 := by
  have h : ((selector rows).transpose *ᵥ anchorInput B v) (rows (Sum.inr ())) = 1 :=
    selector_transpose_mulVec_at rows (anchorInput B v) (Sum.inr ())
  simpa only [placedAnchorInput, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.transpose_apply,
    mul_comm] using h

omit [Fintype I] [Fintype ι] [DecidableEq ι] [CommRing R] in
private theorem submatrix_anchor_border (H : Matrix ι ι R) (rows cols : (I ⊕ Unit) ↪ ι) :
    H.submatrix rows cols = anchorBorder (H.submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl))
      (fun i => H (rows (Sum.inl i)) (cols (Sum.inr ())))
      (fun j => H (rows (Sum.inr ())) (cols (Sum.inl j)))
      (H (rows (Sum.inr ())) (cols (Sum.inr ()))) := by
  ext (i | ⟨⟩) (j | ⟨⟩) <;> rfl

omit [Fintype ι] in
private theorem place_pad_proper (rows cols : (I ⊕ Unit) ↪ ι)
    (B : Matrix I I R) :
    Matrix.transpose (selector (R := R) cols) * padProper B * selector (R := R) rows =
      Matrix.transpose (selector (R := R) (cols ∘ Sum.inl)) * B *
        selector (R := R) (rows ∘ Sum.inl) := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, selector, padProper, Matrix.fromBlocks]
  rfl

omit [Fintype ι] in
private theorem selector_map {J K : Type*} [CommRing K] (e : R →+* K) (f : J → ι) :
    (selector (R := R) f).map e = selector f := by
  ext i j
  by_cases hij : f i = j <;> simp [selector, Matrix.one_apply, hij]

omit [Fintype ι] in
private theorem selector_transpose_map {J K : Type*} [CommRing K] (e : R →+* K) (f : J → ι) :
    (Matrix.transpose (selector (R := R) f)).map e = Matrix.transpose (selector (R := K) f) := by
  ext i j
  exact congrArg (fun M : Matrix J ι K => M j i) (selector_map e f)

omit [Fintype ι] in
/-- The physical negative inverse splits into the true proper negative inverse and
minus the outer product of the two placed boundary factors divided by the Schur scalar.
Only the true output columns and input rows participate in the embedding. -/
theorem embedded_negative_anchor_inverse {K : Type*} [Field K] [DecidableEq I]
    (e : R →+* K) (H : Matrix ι ι R) (rows cols : (I ⊕ Unit) ↪ ι)
    (B : Matrix I I R) (hAB : H.submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) * B = 1)
    (hχ : e (anchorSchur B (fun i => H (rows (Sum.inl i)) (cols (Sum.inr ())))
      (fun j => H (rows (Sum.inr ())) (cols (Sum.inl j)))
      (H (rows (Sum.inr ())) (cols (Sum.inr ())))) ≠ 0) :
    let b := fun i => H (rows (Sum.inl i)) (cols (Sum.inr ()))
    let v := fun j => H (rows (Sum.inr ())) (cols (Sum.inl j))
    let χ := anchorSchur B b v (H (rows (Sum.inr ())) (cols (Sum.inr ())))
    embeddedNegativeInverse rows cols ((H.submatrix rows cols).map e)⁻¹ =
      (embeddedNegativeInverse (Function.Embedding.inl.trans rows)
        (Function.Embedding.inl.trans cols) B).map e - (e χ)⁻¹ •
          (Matrix.vecMulVec (placedAnchorOutput cols B b) (placedAnchorInput rows B v)).map e := by
  dsimp only
  rw [submatrix_anchor_border H rows cols, anchor_border_inverse e _ B _ _ _ hAB hχ]
  have hp := congrArg (fun M : Matrix ι ι R => M.map e) (place_pad_proper rows cols B)
  simp only [Matrix.map_mul, selector_transpose_map, selector_map] at hp
  have hembed : (embeddedNegativeInverse (Function.Embedding.inl.trans rows)
      (Function.Embedding.inl.trans cols) B).map e =
      -((selector (R := K) (cols ∘ Sum.inl)).transpose * B.map e *
        selector (rows ∘ Sum.inl)) := by
    change ((-(Matrix.transpose (selector (R := R) (cols ∘ Sum.inl)) * B *
      selector (R := R) (rows ∘ Sum.inl)) : Matrix ι ι R)).map e = _
    simp only [Matrix.map_neg e (map_neg e), Matrix.map_mul, selector_transpose_map, selector_map]
    rfl
  rw [hembed]
  change -((selector (R := K) cols).transpose * (_ + _) * selector rows) =
    -((selector (R := K) (cols ∘ Sum.inl)).transpose * B.map e * selector (rows ∘ Sum.inl)) - _
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hp]
  have hplace : ((selector (R := K) cols).transpose *
      (Matrix.vecMulVec (anchorOutput B (fun i => H (rows (Sum.inl i)) (cols (Sum.inr ()))))
        (anchorInput B (fun j => H (rows (Sum.inr ())) (cols (Sum.inl j))))).map e) * selector rows =
      (Matrix.vecMulVec
        (placedAnchorOutput cols B (fun i => H (rows (Sum.inl i)) (cols (Sum.inr ()))))
        (placedAnchorInput rows B (fun j => H (rows (Sum.inr ())) (cols (Sum.inl j))))).map e := by
    simp only [placedAnchorOutput, placedAnchorInput, ← Matrix.vecMulVec_mul,
      ← Matrix.mul_vecMulVec, Matrix.map_mul, selector_map, selector_transpose_map]
    rfl
  let s : K := (e (anchorSchur B (fun i => H (rows (Sum.inl i)) (cols (Sum.inr ())))
    (fun j => H (rows (Sum.inr ())) (cols (Sum.inl j)))
    (H (rows (Sum.inr ())) (cols (Sum.inr ())))))⁻¹
  let M : Matrix ι ι K := Matrix.transpose (selector (R := K) (cols ∘ Sum.inl)) *
    B.map e * selector (R := K) (rows ∘ Sum.inl)
  exact (neg_add _ _).trans
    ((congrArg (fun N : Matrix ι ι K => -M + -(s • N)) hplace).trans
      (sub_eq_add_neg _ _).symm)

end Flags

section PhysicalRaw

variable {R I : Type*} [CommRing R]

private theorem toeplitz_replacing_top_entry {w : ℕ} (a : ℕ → R) (x : R)
    (i j : Fin (w + 1)) (h : i ≠ Fin.last w ∨ j ≠ 0) :
    Shields.toeplitzLower (fun k => if k = w then x else a k) (w + 1) i j =
      Shields.toeplitzLower a (w + 1) i j := by
  simp only [Shields.toeplitzLower_apply]
  by_cases hij : j.val ≤ i.val
  · simp only [ite_eq_left hij]
    have hdiff : i.val - j.val ≠ w := by
      intro hd
      have hi := i.isLt
      have hi' : i = Fin.last w := Fin.ext (by simp only [Fin.val_last]; omega)
      have hj' : j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      exact h.elim (fun h' => h' hi') (fun h' => h' hj')
    rw [ite_eq_right hdiff]
  · simp only [ite_eq_right hij]

/-- Moving the very top physical raw changes only the Schur corner, keeping the
proper matrix and both of its boundary solves fixed. -/
theorem physical_anchor_replace_top_raw (w : ℕ) (a : ℕ → R) (x : R)
    (rows cols : (I ⊕ Unit) ↪ Fin (w + 1))
    (hrow : rows (Sum.inr ()) = Fin.last w) (hcol : cols (Sum.inr ()) = 0) :
    let H := Shields.toeplitzLower a (w + 1)
    (Shields.toeplitzLower (fun k => if k = w then x else a k) (w + 1)).submatrix rows cols =
      anchorBorder (H.submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl))
        (fun i => H (rows (Sum.inl i)) (cols (Sum.inr ())))
        (fun j => H (rows (Sum.inr ())) (cols (Sum.inl j))) x := by
  dsimp only
  have hrs (i : I) : rows (Sum.inl i) ≠ Fin.last w := by
    intro hi
    have hh := rows.injective (hi.trans hrow.symm)
    cases hh
  have hcs (j : I) : cols (Sum.inl j) ≠ 0 := by
    intro hj
    have hh := cols.injective (hj.trans hcol.symm)
    cases hh
  ext i j
  rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩
  · exact toeplitz_replacing_top_entry a x _ _ (Or.inl (hrs i))
  · exact toeplitz_replacing_top_entry a x _ _ (Or.inl (hrs i))
  · exact toeplitz_replacing_top_entry a x _ _ (Or.inr (hcs j))
  · change Shields.toeplitzLower (fun k => if k = w then x else a k) (w + 1)
      (rows (Sum.inr ())) (cols (Sum.inr ())) = x
    rw [hrow, hcol]
    simp

end PhysicalRaw

section Series

variable {R : Type*} [CommRing R]

/-- Multiplication by a series on the inclusive interval `0, …, w`. -/
noncomputable def powerSeriesToeplitz (w : ℕ) :
    PowerSeries R →+* Matrix (Fin (w + 1)) (Fin (w + 1)) R where
  toFun p := Shields.toeplitzLower (fun n => PowerSeries.coeff n p) (w + 1)
  map_zero' := by
    ext i j
    by_cases hij : j.val ≤ i.val <;> simp [hij]
  map_one' := by
    simpa only [PowerSeries.coeff_one] using Shields.toeplitzLower_one (R := R) (w + 1)
  map_add' p q := by
    ext i j
    by_cases hij : j.val ≤ i.val <;> simp [hij]
  map_mul' p q := by
    change Shields.toeplitzLower (fun n => PowerSeries.coeff n (p * q)) (w + 1) =
      Shields.toeplitzLower (fun n => PowerSeries.coeff n p) (w + 1) *
        Shields.toeplitzLower (fun n => PowerSeries.coeff n q) (w + 1)
    rw [Shields.toeplitzLower_mul]
    congr 1
    funext n
    rw [PowerSeries.coeff_mul,
      ← Finset.Nat.sum_antidiagonal_swap (f := fun k =>
        PowerSeries.coeff k.1 p * PowerSeries.coeff k.2 q),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Shields.convCoeff]
    rfl

private theorem power_series_toeplitz_col_zero (w : ℕ) (p : PowerSeries R) :
    powerSeriesToeplitz w p *ᵥ Pi.single 0 1 = coframeColumn w p := by
  rw [Matrix.mulVec_single_one]
  funext i
  change Shields.toeplitzLower (fun k => PowerSeries.coeff k p) (w + 1) i 0 =
    PowerSeries.coeff i.val p
  simp

private theorem power_series_toeplitz_row_last (w : ℕ) (p : PowerSeries R) :
    Pi.single (Fin.last w) 1 ᵥ* powerSeriesToeplitz w p = coframeRow w p := by
  rw [Matrix.single_one_vecMul]
  funext j
  have hj : j.val ≤ w := Nat.lt_succ_iff.mp j.isLt
  change Shields.toeplitzLower (fun k => PowerSeries.coeff k p) (w + 1) (Fin.last w) j =
    PowerSeries.coeff j.rev.val p
  simp [hj, Fin.val_rev]

/-- Left multiplication acts on the output series; right multiplication acts on the
unreversed input series. Reversal is applied only when that series is read as a row. -/
theorem power_series_toeplitz_mul_coframe_tensor (w : ℕ) (p r l q : PowerSeries R) :
    powerSeriesToeplitz w p * coframeTensor w r l * powerSeriesToeplitz w q =
      coframeTensor w (p * r) (l * q) := by
  simp only [coframeTensor, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    ← power_series_toeplitz_col_zero, ← power_series_toeplitz_row_last,
    Matrix.mulVec_mulVec, Matrix.vecMul_vecMul, ← map_mul]

/-- The series with the given inclusive coefficient window and zero higher coefficients. -/
noncomputable def windowSeries {w : ℕ} (f : Fin (w + 1) → R) : PowerSeries R :=
  PowerSeries.mk (fun k => if hk : k < w + 1 then f ⟨k, hk⟩ else 0)

/-- Read the given window back in its forward output order. -/
theorem coframe_column_window_series {w : ℕ} (f : Fin (w + 1) → R) :
    coframeColumn w (windowSeries f) = f := by
  funext i
  change PowerSeries.coeff i.val (windowSeries f) = f i
  rw [windowSeries, PowerSeries.coeff_mk, dite_eq_left i.isLt]

/-- A physical terminal input row is encoded as a series in reverse coordinate order. -/
theorem coframe_row_window_series_rev {w : ℕ} (f : Fin (w + 1) → R) :
    coframeRow w (windowSeries (fun i => f i.rev)) = f := by
  funext j
  change coframeColumn w (windowSeries (fun i => f i.rev)) j.rev = f j
  rw [coframe_column_window_series, Fin.rev_rev]

private theorem window_series_constant {w : ℕ} (f : Fin (w + 1) → R) :
    PowerSeries.constantCoeff (windowSeries f) = f 0 := by
  simpa only [coframeColumn, Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply] using
    congrFun (coframe_column_window_series f) 0

private theorem coframe_tensor_map {k : Type*} [CommRing k] (ρ : R →+* k)
    (w : ℕ) (r l : PowerSeries R) :
    (coframeTensor w r l).map ρ = coframeTensor w (PowerSeries.map ρ r) (PowerSeries.map ρ l) := by
  ext i j
  simp [coframeTensor, Matrix.vecMulVec_apply, coframeRow, coframeColumn, map_mul]

private theorem constant_coeff_map {k : Type*} [CommRing k] (ρ : R →+* k) (p : PowerSeries R) :
    PowerSeries.constantCoeff (PowerSeries.map ρ p) = ρ (PowerSeries.constantCoeff p) := by
  simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using PowerSeries.coeff_map ρ 0 p

/-- A regular coframe with constant term one supplies its own regular reciprocal. -/
noncomputable def normalizedSeriesUnit (g : PowerSeries R)
    (hg : PowerSeries.constantCoeff g = 1) : (PowerSeries R)ˣ where
  val := g
  inv := PowerSeries.invOfUnit g 1
  val_inv := PowerSeries.mul_invOfUnit g 1 (by simpa using hg)
  inv_val := PowerSeries.invOfUnit_mul g 1 (by simpa using hg)

/-- At the physical Schur pole, the normalized full inverse has residue
`-(R/g) ⊗ rev_w(L*g)` in the same order as `coframeTensor`. This is obtained by
clearing the denominator of the actual inverse; the proper term vanishes on
specialization. The two normalized factors have constant terms one and their
unreversed series product is the original intrinsic product at the pole. -/
theorem physical_anchor_normalized_residue {I K k : Type*} [Fintype I] [DecidableEq I]
    [Field K] [Field k] (w : ℕ) (e : R →+* K) (ρ : R →+* k)
    (H : Matrix (Fin (w + 1)) (Fin (w + 1)) R) (rows cols : (I ⊕ Unit) ↪ Fin (w + 1))
    (hrow : rows (Sum.inr ()) = Fin.last w) (hcol : cols (Sum.inr ()) = 0)
    (B : Matrix I I R) (hAB : H.submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) * B = 1)
    (g : (PowerSeries R)ˣ) (hg : PowerSeries.constantCoeff (g : PowerSeries R) = 1) :
    let b := fun i => H (rows (Sum.inl i)) (cols (Sum.inr ()))
    let v := fun j => H (rows (Sum.inr ())) (cols (Sum.inl j))
    let χ := anchorSchur B b v (H (rows (Sum.inr ())) (cols (Sum.inr ())))
    let r := windowSeries (placedAnchorOutput cols B b)
    let l := windowSeries (fun j => placedAnchorInput rows B v j.rev)
    let U := PowerSeries.map ρ ((↑g⁻¹ : PowerSeries R) * r)
    let V := PowerSeries.map ρ (l * (g : PowerSeries R))
    let G := Units.map (powerSeriesToeplitz w).toMonoidHom g
    e (H.submatrix rows cols).det ≠ 0 → ρ (H.submatrix rows cols).det = 0 →
    ∃ M : Matrix (Fin (w + 1)) (Fin (w + 1)) R,
      M.map e = e χ • normalizedInverse (Units.map e.mapMatrix.toMonoidHom G)
        (embeddedNegativeInverse rows cols ((H.submatrix rows cols).map e)⁻¹) ∧
      M.map ρ = -coframeTensor w U V ∧
      PowerSeries.constantCoeff U = 1 ∧ PowerSeries.constantCoeff V = 1 ∧
      U * V = PowerSeries.map ρ (r * l) := by
  dsimp only
  intro hdet hres
  let b := fun i => H (rows (Sum.inl i)) (cols (Sum.inr ()))
  let v := fun j => H (rows (Sum.inr ())) (cols (Sum.inl j))
  let χ := anchorSchur B b v (H (rows (Sum.inr ())) (cols (Sum.inr ())))
  let r := windowSeries (placedAnchorOutput cols B b)
  let l := windowSeries (fun j => placedAnchorInput rows B v j.rev)
  let T := coframeTensor w r l
  let P := embeddedNegativeInverse (Function.Embedding.inl.trans rows)
    (Function.Embedding.inl.trans cols) B
  let F := embeddedNegativeInverse rows cols ((H.submatrix rows cols).map e)⁻¹
  let A := powerSeriesToeplitz w (↑g⁻¹ : PowerSeries R)
  let G := powerSeriesToeplitz w (g : PowerSeries R)
  have hχ' : e χ ≠ 0 := by
    intro hz
    apply hdet
    rw [submatrix_anchor_border H rows cols]
    exact (anchor_schur_vanish_iff_det e _ B _ _ _ hAB).mp hz
  have hρχ' : ρ χ = 0 := by
    apply (anchor_schur_vanish_iff_det ρ _ B _ _ _ hAB).mpr
    rwa [← submatrix_anchor_border H rows cols]
  have hT : T = Matrix.vecMulVec (placedAnchorOutput cols B b) (placedAnchorInput rows B v) := by
    simp only [T, r, l, coframeTensor, coframe_column_window_series, coframe_row_window_series_rev]
  have hF : F = P.map e - (e χ)⁻¹ • T.map e := by
    rw [hT]
    exact embedded_negative_anchor_inverse e H rows cols B hAB hχ'
  have hmap : (χ • P - T).map e = e χ • F := by
    rw [hF, smul_sub, smul_smul, mul_inv_cancel₀ hχ', one_smul,
      Matrix.map_sub e (map_sub e), Matrix.map_smul' e χ P (map_mul e)]
  refine ⟨A * (χ • P - T) * G, ?_, ?_, ?_, ?_, ?_⟩
  · change (A * (χ • P - T) * G).map e = e χ • (A.map e * F * G.map e)
    rw [Matrix.map_mul, Matrix.map_mul, hmap, Matrix.mul_smul, Matrix.smul_mul]
  · change (A * (χ • P - T) * G).map ρ =
      -coframeTensor w (PowerSeries.map ρ ((↑g⁻¹ : PowerSeries R) * r))
        (PowerSeries.map ρ (l * (g : PowerSeries R)))
    have hz : (χ • P - T).map ρ = -(T.map ρ) := by
      rw [Matrix.map_sub ρ (map_sub ρ), Matrix.map_smul' ρ χ P (map_mul ρ),
        hρχ', zero_smul, zero_sub]
    rw [Matrix.map_mul, Matrix.map_mul, hz, Matrix.mul_neg, Matrix.neg_mul,
      ← Matrix.map_mul, ← Matrix.map_mul]
    change -((powerSeriesToeplitz w (↑g⁻¹ : PowerSeries R) * coframeTensor w r l *
      powerSeriesToeplitz w (g : PowerSeries R)).map ρ) = _
    rw [power_series_toeplitz_mul_coframe_tensor, coframe_tensor_map]
  · have hr : PowerSeries.constantCoeff r = 1 := by
      change PowerSeries.constantCoeff (windowSeries (placedAnchorOutput cols B b)) = 1
      rw [window_series_constant, ← hcol, placed_anchor_output_boundary]
    have hi : PowerSeries.constantCoeff (↑g⁻¹ : PowerSeries R) = 1 := by
      simpa only [map_mul, hg, mul_one, map_one] using
        congrArg (fun p : PowerSeries R => PowerSeries.constantCoeff p) (Units.inv_mul g)
    change PowerSeries.constantCoeff (PowerSeries.map ρ ((↑g⁻¹ : PowerSeries R) * r)) = 1
    rw [constant_coeff_map, map_mul, hi, hr, mul_one, map_one]
  · have hl : PowerSeries.constantCoeff l = 1 := by
      change PowerSeries.constantCoeff
        (windowSeries (fun j => placedAnchorInput rows B v j.rev)) = 1
      rw [window_series_constant, Fin.rev_zero, ← hrow, placed_anchor_input_boundary]
    change PowerSeries.constantCoeff (PowerSeries.map ρ (l * (g : PowerSeries R))) = 1
    rw [constant_coeff_map, map_mul, hl, hg, mul_one, map_one]
  · change PowerSeries.map ρ ((↑g⁻¹ : PowerSeries R) * r) *
      PowerSeries.map ρ (l * (g : PowerSeries R)) = PowerSeries.map ρ (r * l)
    rw [← map_mul]
    congr 1
    calc
      _ = ((↑g⁻¹ : PowerSeries R) * (g : PowerSeries R)) * (r * l) := by ac_rfl
      _ = _ := by rw [Units.inv_mul, one_mul]

end Series

end SkewRestorationClock
