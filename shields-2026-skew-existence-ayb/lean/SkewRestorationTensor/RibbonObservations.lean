/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/RibbonObservations.lean (cited tensor)
import SkewRestorationTensor.CutIntervalFlags
import SkewRestorationTensor.EdgeLocalization
import SkewRestorationTensor.FieldReality
import SkewRestorationTensor.EmptyRowRestoration
import SkewRestorationTensor.PairedObservations

/-!
# Actual private-diagonal observations

A greatest disputed diagonal of the actual mate projection reduces private
triangle stationarity to the adjacent and long finite energy identities.
-/

open scoped BigOperators Matrix

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

/-- The `v`th upper diagonal of the actual private projection block in copy `i`,
padded with zero beyond the block. -/
noncomputable def actualPrivateDiagonal {n : ℕ} (P : Profile n) (p v i : ℕ) :
    Fin (p - 1) → LambdaField := fun j =>
  if j.val + v < p - 1 then
    ext (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
      (i * p + 1 + j.val) (i * p + 1 + j.val + v)
  else 0

/-- If every actual upper diagonal repeats, every actual private upper triangle repeats. -/
theorem private_triangles_of_diagonals {n p M : ℕ} (P : Profile n)
    (hdiag : ∀ v, v < p - 1 → ∀ i, i < M →
      actualPrivateDiagonal P p v i = actualPrivateDiagonal P p v 0) :
    ∀ i, i < M → ∀ j k : Fin (p - 1), j ≤ k →
      ∀ (ha : i * p + 1 + (p - 1) ≤ Prof.span P)
        (hb : 1 + (p - 1) ≤ Prof.span P),
      projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
        ⟨i * p + 1 + j.val, by have := j.isLt; omega⟩
        ⟨i * p + 1 + k.val, by have := k.isLt; omega⟩ =
      projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
        ⟨1 + j.val, by have := j.isLt; omega⟩
        ⟨1 + k.val, by have := k.isLt; omega⟩ := by
  intro i hi j k hjk ha hb
  let v := k.val - j.val
  have hv : v < p - 1 := by dsimp [v]; have := k.isLt; omega
  have he : j.val + v = k.val := by dsimp [v]; have := Fin.le_def.mp hjk; omega
  have h := congrFun (hdiag v hv i hi) j
  simp only [actualPrivateDiagonal, Nat.zero_mul, zero_add, he, k.isLt, ite_true] at h
  rw [Nat.add_assoc (i * p + 1) j.val v, he, Nat.add_assoc 1 j.val v, he] at h
  have hL : ext (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
      (i * p + 1 + j.val) (i * p + 1 + k.val) =
      projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
        ⟨i * p + 1 + j.val, by have := j.isLt; omega⟩
        ⟨i * p + 1 + k.val, by have := k.isLt; omega⟩ :=
    ext_fin _ ⟨i * p + 1 + j.val, by have := j.isLt; omega⟩
      ⟨i * p + 1 + k.val, by have := k.isLt; omega⟩
  have hR : ext (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
      (1 + j.val) (1 + k.val) =
      projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
        ⟨1 + j.val, by have := j.isLt; omega⟩
        ⟨1 + k.val, by have := k.isLt; omega⟩ :=
    ext_fin _ ⟨1 + j.val, by have := j.isLt; omega⟩ ⟨1 + k.val, by have := k.isLt; omega⟩
  rw [hL, hR] at h
  exact h

/-- The exact finite observation required at a greatest disputed diagonal.
The coefficient is the actual reflected head contrast when `v = 0`; it
vanishes from the energy formula for positive displacements. -/
def ActualRibbonDiagonalEnergy {n : ℕ} (P : Profile n) (p M : ℕ) : Prop :=
  ∀ v, v < p - 1 →
    (∃ i, i < M ∧ actualPrivateDiagonal P p v i ≠ actualPrivateDiagonal P p v 0) →
    (∀ d, v < d → d < p - 1 → ∀ i, i < M →
      actualPrivateDiagonal P p d i = actualPrivateDiagonal P p d 0) →
    ∃ c : LambdaField,
      (∀ i, i < M - 1 →
        ribbonEnergy (fun j => actualPrivateDiagonal P p v (i + 1) j -
          actualPrivateDiagonal P p v i j) =
        (if v = 0 then c else 0) * ribbonCoordinateSum
          (fun j => actualPrivateDiagonal P p v (i + 1) j - actualPrivateDiagonal P p v i j)) ∧
      ribbonEnergy (fun j => actualPrivateDiagonal P p v (M - 1) j -
        actualPrivateDiagonal P p v 0 j) =
        -(if v = 0 then c else 0) * ribbonCoordinateSum
          (fun j => actualPrivateDiagonal P p v (M - 1) j - actualPrivateDiagonal P p v 0 j)

/-- The finite greatest-disputed-diagonal argument: the actual energy
observation forces all actual private triangles to be stationary. -/
theorem private_triangles_of_maximal_energy {n p M : ℕ} (P : Profile n)
    (hM : 2 ≤ M) (energy : ActualRibbonDiagonalEnergy P p M) :
    ∀ i, i < M → ∀ j k : Fin (p - 1), j ≤ k →
      ∀ (ha : i * p + 1 + (p - 1) ≤ Prof.span P)
        (hb : 1 + (p - 1) ≤ Prof.span P),
      projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
        ⟨i * p + 1 + j.val, by have := j.isLt; omega⟩
        ⟨i * p + 1 + k.val, by have := k.isLt; omega⟩ =
      projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
        ⟨1 + j.val, by have := j.isLt; omega⟩
        ⟨1 + k.val, by have := k.isLt; omega⟩ := by
  classical
  let _ : IsFormallyReal LambdaField := complete_letter_field_formally_real
  apply private_triangles_of_diagonals P
  by_contra hn
  push Not at hn
  obtain ⟨v, hv, i, hi, hne⟩ := hn
  let S := (Finset.range (p - 1)).filter fun d =>
    ∃ j, j < M ∧ actualPrivateDiagonal P p d j ≠ actualPrivateDiagonal P p d 0
  have hSne : S.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv, i, hi, hne⟩⟩
  let d := S.max' hSne
  have hd := Finset.mem_filter.mp (Finset.max'_mem S hSne)
  have hdlt : d < p - 1 := Finset.mem_range.mp hd.1
  have higher : ∀ q, d < q → q < p - 1 → ∀ i, i < M →
      actualPrivateDiagonal P p q i = actualPrivateDiagonal P p q 0 := by
    intro q hdq hq i hi
    by_contra hbad
    have hqS : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, i, hi, hbad⟩
    have := Finset.le_max' S q hqS
    omega
  obtain ⟨c, hadj, hlong⟩ := energy d hdlt hd.2 higher
  let c₁ := if d = 0 then c else 0
  have hstep := ribbon_diagonal_stationary (actualPrivateDiagonal P p d) M c₁ (-c₁) hM
    (by simp) hadj hlong
  have all : ∀ i, i < M → actualPrivateDiagonal P p d i = actualPrivateDiagonal P p d 0 := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      have hs := hstep i (by omega)
      exact hs.trans (ih (by omega))
  obtain ⟨j, hj, hjne⟩ := hd.2
  exact hjne (all j hj)

/-- Once the greatest-displacement energy observation is proved for the
actual mate, the empty-overlap ribbon chart restores on that mate. -/
theorem restore_empty_overlap_ribbon_of_maximal_energy {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p) (hw : χ.ω.width = 0)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (energy : ActualRibbonDiagonalEnergy (cellProfile H).2 p (span χ.D)) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.period = p ∧ ψ.ω.width = 0 := by
  have hM := (chart_numerics hp.symm hχ).2.2.1
  apply restore_empty_overlap_ribbon_of_private_triangles hF hH hS hχ hch hp hw ribbon
  exact private_triangles_of_maximal_energy (cellProfile H).2 hM energy

/-- The matrix of multiplication by a monomial on a finite coefficient window. -/
def finiteMonomialShift {K : Type*} [Zero K] [One K] (ℓ v : ℕ) :
    Matrix (Fin ℓ) (Fin ℓ) K :=
  fun i j => if i.val = j.val + v then 1 else 0

/-- A monomial shift selects the corresponding earlier row. -/
theorem finiteMonomialShift_mul {K : Type*} [Semiring K] {ℓ v : ℕ}
    (A : Matrix (Fin ℓ) (Fin ℓ) K) (i j : Fin ℓ) :
    (finiteMonomialShift (K := K) ℓ v * A) i j =
      if h : v ≤ i.val then A ⟨i.val - v, by have := i.isLt; omega⟩ j else 0 := by
  classical
  rw [Matrix.mul_apply]
  by_cases h : v ≤ i.val
  · let k : Fin ℓ := ⟨i.val - v, by have := i.isLt; omega⟩
    rw [Finset.sum_eq_single k]
    · have he : i.val = k.val + v := by dsimp [k]; omega
      rw [dite_eq_left h]
      change finiteMonomialShift (K := K) ℓ v i k * A k j = A k j
      rw [finiteMonomialShift, ite_eq_left he, one_mul]
    · intro a _ ha
      have he : i.val ≠ a.val + v := by
        intro hh
        apply ha
        apply Fin.ext
        dsimp [k]
        omega
      simp [finiteMonomialShift, he]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro a _
      have he : i.val ≠ a.val + v := by omega
      simp [finiteMonomialShift, he]

/-- A matrix with no upper displacement beyond `v` becomes lower triangular
after left multiplication by the monomial shift of degree `v`. -/
theorem finiteMonomialShift_mul_lower {K : Type*} [Semiring K] {ℓ v : ℕ}
    (A : Matrix (Fin ℓ) (Fin ℓ) K)
    (band : ∀ i j : Fin ℓ, i.val + v < j.val → A i j = 0) :
    ∀ i j : Fin ℓ, i < j → (finiteMonomialShift (K := K) ℓ v * A) i j = 0 := by
  intro i j hij
  rw [finiteMonomialShift_mul]
  split_ifs with hv
  · apply band
    have hh : (i.val - v) + v = i.val := Nat.sub_add_cancel hv
    rw [hh]
    exact Fin.lt_def.mp hij
  · rfl

/-- The trace of the square of a lower triangular matrix is the sum of the
squares of its diagonal entries, without any order on the field. -/
theorem trace_square_of_lower {K : Type*} [CommSemiring K] {ℓ : ℕ}
    (A : Matrix (Fin ℓ) (Fin ℓ) K)
    (lower : ∀ i j : Fin ℓ, i < j → A i j = 0) :
    Matrix.trace (A * A) = ∑ i : Fin ℓ, A i i * A i i := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_eq_single i
  · intro j _ hne
    rcases lt_or_gt_of_ne hne with h | h
    · rw [lower j i h, mul_zero]
    · rw [lower i j h, zero_mul]
  · simp

/-- A padded upper diagonal of a finite square matrix. -/
def finiteUpperDiagonal {K : Type*} [Zero K] {ℓ : ℕ}
    (A : Matrix (Fin ℓ) (Fin ℓ) K) (v : ℕ) : Fin ℓ → K :=
  fun i => if h : i.val + v < ℓ then A i ⟨i.val + v, h⟩ else 0

/-- At a greatest upper displacement, the trace of the squared shifted
matrix is exactly the sum of squares on that displacement. -/
theorem trace_shift_square_eq_diagonal_energy {K : Type*} [Field K] {ℓ v : ℕ}
    (A : Matrix (Fin ℓ) (Fin ℓ) K)
    (band : ∀ i j : Fin ℓ, i.val + v < j.val → A i j = 0) :
    Matrix.trace ((finiteMonomialShift (K := K) ℓ v * A) *
      (finiteMonomialShift (K := K) ℓ v * A)) =
        ∑ i : Fin ℓ, finiteUpperDiagonal A v i * finiteUpperDiagonal A v i := by
  classical
  rw [trace_square_of_lower _ (finiteMonomialShift_mul_lower A band)]
  let S := (Finset.univ : Finset (Fin ℓ)).filter (fun i => v ≤ i.val)
  let T := (Finset.univ : Finset (Fin ℓ)).filter (fun i => i.val + v < ℓ)
  have hS : (∑ i ∈ S, (finiteMonomialShift (K := K) ℓ v * A) i i *
      (finiteMonomialShift (K := K) ℓ v * A) i i) =
      ∑ i : Fin ℓ, (finiteMonomialShift (K := K) ℓ v * A) i i *
        (finiteMonomialShift (K := K) ℓ v * A) i i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hv : ¬ v ≤ i.val := by
      intro h
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [finiteMonomialShift_mul, dite_eq_right hv, zero_mul]
  have hT : (∑ i ∈ T, finiteUpperDiagonal A v i * finiteUpperDiagonal A v i) =
      ∑ i : Fin ℓ, finiteUpperDiagonal A v i * finiteUpperDiagonal A v i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hv : ¬ i.val + v < ℓ := by
      intro h
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp [finiteUpperDiagonal, hv]
  rw [← hS, ← hT]
  apply Finset.sum_bij (fun i hi => ⟨i.val - v, by have := i.isLt; omega⟩)
  · intro i hi
    have hv := (Finset.mem_filter.mp hi).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change i.val - v + v < ℓ
    rw [Nat.sub_add_cancel hv]
    exact i.isLt
  · intro i hi j hj he
    apply Fin.ext
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    have hv := congrArg Fin.val he
    change i.val - v = j.val - v at hv
    omega
  · intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    let i : Fin ℓ := ⟨j.val + v, hj'⟩
    have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [i]; omega⟩
    refine ⟨i, hi, ?_⟩
    apply Fin.ext
    change j.val + v - v = j.val
    omega
  · intro i hi
    have hv := (Finset.mem_filter.mp hi).2
    rw [finiteMonomialShift_mul, dite_eq_left hv]
    have hj : i.val - v + v < ℓ := by rw [Nat.sub_add_cancel hv]; exact i.isLt
    simp only [finiteUpperDiagonal, dite_eq_left hj]
    have he : (⟨i.val - v + v, hj⟩ : Fin ℓ) = i := Fin.ext (Nat.sub_add_cancel hv)
    rw [he]

/-- The actual private projection block, with its physical offset retained. -/
noncomputable def actualPrivateBlock {n : ℕ} (P : Profile n) (p i : ℕ) :
    Matrix (Fin (p - 1)) (Fin (p - 1)) LambdaField :=
  blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
    (i * p + 1) (i * p + 1) (p - 1)

/-- The upper diagonal of the actual block is the actual private-diagonal vector. -/
theorem actual_private_block_diagonal {n : ℕ} (P : Profile n) (p v i : ℕ) :
    finiteUpperDiagonal (actualPrivateBlock P p i) v = actualPrivateDiagonal P p v i := by
  funext j
  by_cases h : j.val + v < p - 1
  · simp only [finiteUpperDiagonal, dite_eq_left h, actualPrivateDiagonal, ite_eq_left h,
      actualPrivateBlock, SkewRestorationClock.Operators.blk, Matrix.of_apply]
    simp only [Nat.add_assoc]
  · simp [finiteUpperDiagonal, actualPrivateDiagonal, h]

/-- If all greater actual private diagonals are stationary, the difference
between any two private blocks has no larger upper displacement. -/
theorem actual_private_difference_band {n p M v : ℕ} (P : Profile n)
    (higher : ∀ d, v < d → d < p - 1 → ∀ i, i < M →
      actualPrivateDiagonal P p d i = actualPrivateDiagonal P p d 0)
    {i j : ℕ} (hi : i < M) (hj : j < M) :
    ∀ r c : Fin (p - 1), r.val + v < c.val →
      (actualPrivateBlock P p i - actualPrivateBlock P p j) r c = 0 := by
  intro r c hrc
  let d := c.val - r.val
  have hgt : v < d := by dsimp [d]; omega
  have hd : d < p - 1 := by dsimp [d]; have := c.isLt; omega
  have he : r.val + d = c.val := by dsimp [d]; omega
  have h1 := congrFun (higher d hgt hd i hi) r
  have h2 := congrFun (higher d hgt hd j hj) r
  have hvalid : r.val + d < p - 1 := by rw [he]; exact c.isLt
  simp only [actualPrivateDiagonal, hvalid, ite_true] at h1 h2
  have he1 : i * p + 1 + r.val + d = i * p + 1 + c.val := by omega
  have he2 : j * p + 1 + r.val + d = j * p + 1 + c.val := by omega
  have he0 : 0 * p + 1 + r.val + d = 0 * p + 1 + c.val := by omega
  rw [he1, he0] at h1
  rw [he2, he0] at h2
  change ext (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
      (i * p + 1 + r.val) (i * p + 1 + c.val) -
    ext (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
      (j * p + 1 + r.val) (j * p + 1 + c.val) = 0
  exact sub_eq_zero.mpr (h1.trans h2.symm)

/-- The quadratic trace in the actual maximal-displacement edge comparison is
the sum of squares of the actual private-diagonal increment. -/
theorem actual_private_increment_trace {n p M v : ℕ} (P : Profile n)
    (higher : ∀ d, v < d → d < p - 1 → ∀ i, i < M →
      actualPrivateDiagonal P p d i = actualPrivateDiagonal P p d 0)
    {i j : ℕ} (hi : i < M) (hj : j < M) :
    let Δ := actualPrivateBlock P p i - actualPrivateBlock P p j
    Matrix.trace ((finiteMonomialShift (K := LambdaField) (p - 1) v * Δ) *
      (finiteMonomialShift (K := LambdaField) (p - 1) v * Δ)) =
    ribbonEnergy (fun r => actualPrivateDiagonal P p v i r - actualPrivateDiagonal P p v j r) := by
  dsimp only
  let Δ := actualPrivateBlock P p i - actualPrivateBlock P p j
  change Matrix.trace ((finiteMonomialShift (K := LambdaField) (p - 1) v * Δ) *
    (finiteMonomialShift (K := LambdaField) (p - 1) v * Δ)) = _
  have hband := actual_private_difference_band P higher hi hj
  rw [trace_shift_square_eq_diagonal_energy Δ hband]
  unfold ribbonEnergy
  apply Finset.sum_congr rfl
  intro r _
  have hd : finiteUpperDiagonal Δ v r =
      actualPrivateDiagonal P p v i r - actualPrivateDiagonal P p v j r := by
    by_cases h : r.val + v < p - 1
    · simp only [finiteUpperDiagonal, dite_eq_left h, Δ, Matrix.sub_apply]
      have h1 := congrFun (actual_private_block_diagonal P p v i) r
      have h2 := congrFun (actual_private_block_diagonal P p v j) r
      simp only [finiteUpperDiagonal, dite_eq_left h] at h1 h2
      rw [h1, h2]
    · simp [finiteUpperDiagonal, actualPrivateDiagonal, h]
  rw [hd]

/-- The raw edge matrix with a common response multiplier. -/
def finiteEdge {K : Type*} [Ring K] {ℓ : ℕ}
    (B C T Z : Matrix (Fin ℓ) (Fin ℓ) K) : Matrix (Fin ℓ) (Fin ℓ) K :=
  C * T * (1 - B) + Z * B - C * Z

/-- Polarizing the edge and two self edges produces the quadratic trace and
the linear response terms used in the stationary-chain argument. -/
theorem trace_edge_polarization {K : Type*} [Field K] {ℓ : ℕ}
    (B C T Z : Matrix (Fin ℓ) (Fin ℓ) K) (comm : T * Z = Z * T) :
    let Δ := C - B
    Matrix.trace (T * ((2 : K) • finiteEdge B C T Z -
      finiteEdge B B T Z - finiteEdge C C T Z)) =
    Matrix.trace (T * T * Δ) + Matrix.trace ((T * Δ) * (T * Δ)) -
      2 * Matrix.trace (T * Z * Δ) := by
  let Δ := C - B
  have hmat : (2 : K) • finiteEdge B C T Z - finiteEdge B B T Z - finiteEdge C C T Z =
      Δ * T + Δ * T * Δ + B * T * C - C * T * B - Z * Δ - Δ * Z := by
    dsimp [finiteEdge, Δ]
    simp only [two_smul]
    noncomm_ring
  have hcross : Matrix.trace (T * (B * T * C)) = Matrix.trace (T * (C * T * B)) := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (T * B) (T * C)
  have hcomm : Matrix.trace (T * (Δ * Z)) = Matrix.trace (T * (Z * Δ)) := by
    calc
      _ = Matrix.trace (Z * (T * Δ)) := by
        simpa only [Matrix.mul_assoc] using Matrix.trace_mul_cycle T Δ Z
      _ = _ := by rw [← Matrix.mul_assoc, ← comm, Matrix.mul_assoc]
  change Matrix.trace (T * ((2 : K) • finiteEdge B C T Z -
      finiteEdge B B T Z - finiteEdge C C T Z)) =
    Matrix.trace (T * T * Δ) + Matrix.trace ((T * Δ) * (T * Δ)) -
      2 * Matrix.trace (T * Z * Δ)
  rw [hmat]
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub]
  have hlin : Matrix.trace (T * (Δ * T)) = Matrix.trace (T * T * Δ) := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_cycle T Δ T
  rw [hlin, hcross, hcomm]
  simp only [Matrix.mul_assoc]
  ring

/-- The actual mate profile has both cut endpoints for every private interval. -/
theorem ribbon_mate_profile_band_cuts {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p) (hw : χ.ω.width = 0)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) :
    ∀ j, j < span χ.D →
      heightB (cellProfile H).2.cells (j * p) = 1 ∧
        heightB (cellProfile H).2.cells ((j + 1) * p - 1) = 1 := by
  intro j hj
  have ht := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon j hj
  rw [hw, add_zero] at ht
  rw [diagram_profile_height H hH, diagram_profile_height H hH]
  exact ⟨ht.1.1, ht.2.1⟩

/-- The shifted edge formula holds for actual mate private intervals at any
positive block separation, with all cut hypotheses supplied by ribbon cut transfer. -/
theorem ribbon_mate_private_edge {F H : Diagram} {χ : Chart} {p i d : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p) (hw : χ.ω.width = 0)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hd : 0 < d) (hid : i + d < span χ.D) (u : LambdaField⟦X⟧) :
    let P := (cellProfile H).2
    let m := Prof.span P
    let Q := projOp m (Prof.properPaddedInverse P) jtSeries
    let f := (X : LambdaField⟦X⟧) ^ (d * p) * u
    blk (matD (properDirection m f) Q) (i * p + 1 + d * p) (i * p + 1) (p - 1) =
      blk Q (i * p + 1 + d * p) (i * p + 1 + d * p) (p - 1) * Tmat u (p - 1) *
          (1 - blk Q (i * p + 1) (i * p + 1) (p - 1)) +
        Zmat Q u (d * p) (p - 1) * blk Q (i * p + 1) (i * p + 1) (p - 1) -
        blk Q (i * p + 1 + d * p) (i * p + 1 + d * p) (p - 1) *
          Zmat Q u (d * p) (p - 1) := by
  let P := (cellProfile H).2
  have hp2 : 2 ≤ p := (chart_numerics hp.symm hχ).2.1
  have hspanH : span H = span χ.D * p := by
    have he := (span_eq_of_cellSchur_eq hF hH hS).symm.trans
      (chart_numerics_of_isChartOf hp.symm hχ hch).1
    simpa [hw] using he
  have hspan : Prof.span P = span χ.D * p :=
    (diagram_profile_operator_span H hH).trans hspanH
  have hfit : i * p + 1 + d * p + (p - 1) ≤ Prof.span P + 1 := by
    rw [hspan]
    have hm := Nat.mul_le_mul_right p (show i + d + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, Nat.add_mul, one_mul] at hm
    omega
  have hcuts := ribbon_mate_profile_band_cuts hF hH hS hχ hch hp hw ribbon
  have hbefore : heightB P.cells (d * p - 1) = 1 := by
    have h := (hcuts (d - 1) (by omega)).2
    have he : d - 1 + 1 = d := Nat.sub_add_cancel hd
    rw [he] at h
    exact h
  have hsender : heightB P.cells (i * p + 1 - 1) = 1 := by
    simpa using (hcuts i (by omega)).1
  have hreceiver : i * p + 1 + d * p + (p - 1) - 1 < Prof.span P →
      heightB P.cells (i * p + 1 + d * p + (p - 1) - 1) = 1 := by
    intro _
    have h := (hcuts (i + d) hid).2
    have he : i * p + 1 + d * p + (p - 1) - 1 = (i + d + 1) * p - 1 := by
      rw [Nat.add_mul, Nat.add_mul, one_mul]
      omega
    rwa [he]
  exact proper_edge_motion P u (s := d * p) (ℓ := p - 1) (a := i * p + 1)
    (Nat.mul_pos hd (by omega)) (by omega) hfit hbefore (Or.inr hsender) hreceiver

/-- The truncated input and response multipliers commute on any finite window. -/
theorem edge_input_response_commute {K : Type*} [Field K] {m : ℕ}
    (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (u : K⟦X⟧) (s w : ℕ) :
    Tmat u (w + 1) * Zmat Q u s (w + 1) =
      Zmat Q u s (w + 1) * Tmat u (w + 1) := by
  let z : K⟦X⟧ := PowerSeries.mk fun k => coeff (k + s) (drive Q u s)
  have hT : Tmat u (w + 1) = mulMat w u := by
    ext i j
    rfl
  have hZ : Zmat Q u s (w + 1) = mulMat w z := by
    ext i j
    simp [Zmat, mulMat_apply, z]
  rw [hT, hZ, ← mulMat_mul, ← mulMat_mul, mul_comm]

/-- The actual shifted edge derivative, polarized against the two local self
edge matrices, satisfies the stationary-chain trace identity. -/
theorem proper_edge_polarized_trace {n s w a : ℕ} (P : Profile n) (u : LambdaField⟦X⟧)
    (hs : 0 < s) (hw : a + s + (w + 1) ≤ Prof.span P + 1)
    (hinput : heightB P.cells (s - 1) = 1)
    (hsender : a = 0 ∨ heightB P.cells (a - 1) = 1)
    (hreceiver : a + s + (w + 1) - 1 < Prof.span P →
      heightB P.cells (a + s + (w + 1) - 1) = 1) :
    let m := Prof.span P
    let Q := projOp m (Prof.properPaddedInverse P) jtSeries
    let f := (X : LambdaField⟦X⟧) ^ s * u
    let B := blk Q a a (w + 1)
    let C := blk Q (a + s) (a + s) (w + 1)
    let T := Tmat u (w + 1)
    let Z := Zmat Q u s (w + 1)
    let Δ := C - B
    Matrix.trace (T * ((2 : LambdaField) • blk (matD (properDirection m f) Q) (a + s) a (w + 1) -
      finiteEdge B B T Z - finiteEdge C C T Z)) =
    Matrix.trace (T * T * Δ) + Matrix.trace ((T * Δ) * (T * Δ)) -
      2 * Matrix.trace (T * Z * Δ) := by
  let m := Prof.span P
  let Q := projOp m (Prof.properPaddedInverse P) jtSeries
  let f := (X : LambdaField⟦X⟧) ^ s * u
  let B := blk Q a a (w + 1)
  let C := blk Q (a + s) (a + s) (w + 1)
  let T := Tmat u (w + 1)
  let Z := Zmat Q u s (w + 1)
  have he := proper_edge_motion P u hs (Nat.succ_pos w) hw hinput hsender hreceiver
  change blk (matD (properDirection m f) Q) (a + s) a (w + 1) = finiteEdge B C T Z at he
  change Matrix.trace (T * ((2 : LambdaField) • blk (matD (properDirection m f) Q)
      (a + s) a (w + 1) - finiteEdge B B T Z - finiteEdge C C T Z)) =
    Matrix.trace (T * T * (C - B)) + Matrix.trace ((T * (C - B)) * (T * (C - B))) -
      2 * Matrix.trace (T * Z * (C - B))
  rw [he]
  exact trace_edge_polarization B C T Z (edge_input_response_commute Q u s w)

/-- Multiplication by a monomial is the finite shift matrix. -/
theorem Tmat_monomial {K : Type*} [Field K] (w v : ℕ) :
    Tmat ((X : K⟦X⟧) ^ v) (w + 1) = finiteMonomialShift (K := K) (w + 1) v := by
  ext i j
  simp only [Tmat, Matrix.of_apply, finiteMonomialShift, coeff_X_pow]
  by_cases h : (j : ℕ) ≤ i
  · simp only [h, ite_true]
    have he : (i : ℕ) - j = v ↔ (i : ℕ) = j.val + v := by omega
    simp [he]
  · have he : (i : ℕ) ≠ j.val + v := by omega
    simp [h, he]

/-- At a greatest disputed displacement, the actual mate's polarized edge
trace has the printed sum of squares as its quadratic term. -/
theorem ribbon_mate_polarized_diagonal {F H : Diagram} {χ : Chart} {p i d v : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p) (hw : χ.ω.width = 0)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hd : 0 < d) (hid : i + d < span χ.D)
    (higher : ∀ q, v < q → q < p - 1 → ∀ j, j < span χ.D →
      actualPrivateDiagonal (cellProfile H).2 p q j =
        actualPrivateDiagonal (cellProfile H).2 p q 0) :
    let P := (cellProfile H).2
    let m := Prof.span P
    let Q := projOp m (Prof.properPaddedInverse P) jtSeries
    let u := (X : LambdaField⟦X⟧) ^ v
    let f := (X : LambdaField⟦X⟧) ^ (d * p) * u
    let B := actualPrivateBlock P p i
    let C := actualPrivateBlock P p (i + d)
    let T := finiteMonomialShift (K := LambdaField) (p - 1) v
    let Z := Zmat Q u (d * p) (p - 1)
    let Δ := C - B
    Matrix.trace (T * ((2 : LambdaField) •
      blk (matD (properDirection m f) Q) (i * p + 1 + d * p) (i * p + 1) (p - 1) -
        finiteEdge B B T Z - finiteEdge C C T Z)) =
      Matrix.trace (T * T * Δ) +
        ribbonEnergy (fun r => actualPrivateDiagonal P p v (i + d) r -
          actualPrivateDiagonal P p v i r) - 2 * Matrix.trace (T * Z * Δ) := by
  let P := (cellProfile H).2
  let m := Prof.span P
  let Q := projOp m (Prof.properPaddedInverse P) jtSeries
  let u := (X : LambdaField⟦X⟧) ^ v
  let f := (X : LambdaField⟦X⟧) ^ (d * p) * u
  let B := actualPrivateBlock P p i
  let C := actualPrivateBlock P p (i + d)
  let T := finiteMonomialShift (K := LambdaField) (p - 1) v
  let Z := Zmat Q u (d * p) (p - 1)
  let Δ := C - B
  have hp2 : 2 ≤ p := (chart_numerics hp.symm hχ).2.1
  have hlen : p - 2 + 1 = p - 1 := by omega
  have hT : Tmat u (p - 1) = T := by
    have ht := Tmat_monomial (K := LambdaField) (p - 2) v
    rw [hlen] at ht
    exact ht
  have hcomm : T * Z = Z * T := by
    have hc := edge_input_response_commute Q u (d * p) (p - 2)
    rw [hlen, hT] at hc
    exact hc
  have hrec : i * p + 1 + d * p = (i + d) * p + 1 := by
    rw [Nat.add_mul]
    omega
  have hedge := ribbon_mate_private_edge hF hH hS hχ hch hp hw ribbon hd hid u
  rw [hrec, hT] at hedge
  change blk (matD (properDirection m f) Q) ((i + d) * p + 1) (i * p + 1) (p - 1) =
    finiteEdge B C T Z at hedge
  have htrace := trace_edge_polarization B C T Z hcomm
  have hquad := actual_private_increment_trace P higher hid (by omega : i < span χ.D)
  change Matrix.trace (T * ((2 : LambdaField) •
      blk (matD (properDirection m f) Q) (i * p + 1 + d * p) (i * p + 1) (p - 1) -
        finiteEdge B B T Z - finiteEdge C C T Z)) =
      Matrix.trace (T * T * Δ) +
        ribbonEnergy (fun r => actualPrivateDiagonal P p v (i + d) r -
          actualPrivateDiagonal P p v i r) - 2 * Matrix.trace (T * Z * Δ)
  change Matrix.trace ((T * Δ) * (T * Δ)) =
    ribbonEnergy (fun r => actualPrivateDiagonal P p v (i + d) r -
      actualPrivateDiagonal P p v i r) at hquad
  dsimp only at htrace
  rw [hquad] at htrace
  rw [hrec, hedge]
  exact htrace

/-- Two monomial shifts compose to the shift by the sum of their degrees. -/
theorem finiteMonomialShift_mul_self {K : Type*} [Field K] (w v : ℕ) :
    finiteMonomialShift (K := K) (w + 1) v * finiteMonomialShift (K := K) (w + 1) v =
      finiteMonomialShift (K := K) (w + 1) (v + v) := by
  calc
    _ = mulMat w ((X : K⟦X⟧) ^ v) * mulMat w ((X : K⟦X⟧) ^ v) := by
      have h := Tmat_monomial (K := K) w v
      have hT : Tmat ((X : K⟦X⟧) ^ v) (w + 1) = mulMat w ((X : K⟦X⟧) ^ v) := by
        ext i j
        rfl
      rw [← hT, h]
    _ = mulMat w ((X : K⟦X⟧) ^ (v + v)) := by rw [pow_add, mulMat_mul]
    _ = _ := by
      have h := Tmat_monomial (K := K) w (v + v)
      have hT : Tmat ((X : K⟦X⟧) ^ (v + v)) (w + 1) =
          mulMat w ((X : K⟦X⟧) ^ (v + v)) := by
        ext i j
        rfl
      rw [← hT, h]

/-- The `T²` linear trace vanishes at every positive greatest displacement. -/
theorem trace_double_shift_vanish {K : Type*} [Field K] {w v : ℕ} (hv : 0 < v)
    (A : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (band : ∀ i j : Fin (w + 1), i.val + v < j.val → A i j = 0) :
    Matrix.trace (finiteMonomialShift (K := K) (w + 1) v *
      finiteMonomialShift (K := K) (w + 1) v * A) = 0 := by
  rw [finiteMonomialShift_mul_self]
  simp only [Matrix.trace, Matrix.diag_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [finiteMonomialShift_mul]
  split_ifs with hi
  · apply band
    change i.val - (v + v) + v < i.val
    omega
  · rfl

/-- The double-shift trace vanishes on every finite window, including the
empty window. -/
theorem trace_double_shift_vanish_any {K : Type*} [Field K] {ℓ v : ℕ} (hv : 0 < v)
    (A : Matrix (Fin ℓ) (Fin ℓ) K)
    (band : ∀ i j : Fin ℓ, i.val + v < j.val → A i j = 0) :
    Matrix.trace (finiteMonomialShift (K := K) ℓ v *
      finiteMonomialShift (K := K) ℓ v * A) = 0 := by
  cases ℓ with
  | zero => simp [Matrix.trace]
  | succ w => exact trace_double_shift_vanish hv A band

/-- At a positive greatest displacement, the actual polarized mate-edge
identity has no `T²` trace term. -/
theorem ribbon_mate_positive_polarized_diagonal {F H : Diagram} {χ : Chart} {p i d v : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p) (hw : χ.ω.width = 0)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hd : 0 < d) (hid : i + d < span χ.D) (hv : 0 < v)
    (higher : ∀ q, v < q → q < p - 1 → ∀ j, j < span χ.D →
      actualPrivateDiagonal (cellProfile H).2 p q j =
        actualPrivateDiagonal (cellProfile H).2 p q 0) :
    let P := (cellProfile H).2
    let m := Prof.span P
    let Q := projOp m (Prof.properPaddedInverse P) jtSeries
    let u := (X : LambdaField⟦X⟧) ^ v
    let f := (X : LambdaField⟦X⟧) ^ (d * p) * u
    let B := actualPrivateBlock P p i
    let C := actualPrivateBlock P p (i + d)
    let T := finiteMonomialShift (K := LambdaField) (p - 1) v
    let Z := Zmat Q u (d * p) (p - 1)
    let Δ := C - B
    Matrix.trace (T * ((2 : LambdaField) •
      blk (matD (properDirection m f) Q) (i * p + 1 + d * p) (i * p + 1) (p - 1) -
        finiteEdge B B T Z - finiteEdge C C T Z)) =
      ribbonEnergy (fun r => actualPrivateDiagonal P p v (i + d) r -
        actualPrivateDiagonal P p v i r) - 2 * Matrix.trace (T * Z * Δ) := by
  let P := (cellProfile H).2
  let m := Prof.span P
  let Q := projOp m (Prof.properPaddedInverse P) jtSeries
  let u := (X : LambdaField⟦X⟧) ^ v
  let f := (X : LambdaField⟦X⟧) ^ (d * p) * u
  let B := actualPrivateBlock P p i
  let C := actualPrivateBlock P p (i + d)
  let T := finiteMonomialShift (K := LambdaField) (p - 1) v
  let Z := Zmat Q u (d * p) (p - 1)
  let Δ := C - B
  have hband := actual_private_difference_band P higher hid (by omega : i < span χ.D)
  have hz : Matrix.trace (T * T * Δ) = 0 :=
    trace_double_shift_vanish_any hv Δ hband
  have h := ribbon_mate_polarized_diagonal hF hH hS hχ hch hp hw ribbon hd hid higher
  change Matrix.trace (T * ((2 : LambdaField) •
      blk (matD (properDirection m f) Q) (i * p + 1 + d * p) (i * p + 1) (p - 1) -
        finiteEdge B B T Z - finiteEdge C C T Z)) =
      Matrix.trace (T * T * Δ) +
        ribbonEnergy (fun r => actualPrivateDiagonal P p v (i + d) r -
          actualPrivateDiagonal P p v i r) - 2 * Matrix.trace (T * Z * Δ) at h
  change Matrix.trace (T * ((2 : LambdaField) •
      blk (matD (properDirection m f) Q) (i * p + 1 + d * p) (i * p + 1) (p - 1) -
        finiteEdge B B T Z - finiteEdge C C T Z)) =
      ribbonEnergy (fun r => actualPrivateDiagonal P p v (i + d) r -
        actualPrivateDiagonal P p v i r) - 2 * Matrix.trace (T * Z * Δ)
  simpa only [hz, zero_add] using h

/-- The trace of a shifted matrix is the sum of its corresponding upper
diagonal, including zero padding at the far boundary. -/
theorem trace_shift_eq_diagonal_sum {K : Type*} [Field K] {ℓ v : ℕ}
    (A : Matrix (Fin ℓ) (Fin ℓ) K) :
    Matrix.trace (finiteMonomialShift (K := K) ℓ v * A) =
      ∑ i : Fin ℓ, finiteUpperDiagonal A v i := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply]
  let S := (Finset.univ : Finset (Fin ℓ)).filter (fun i => v ≤ i.val)
  let T := (Finset.univ : Finset (Fin ℓ)).filter (fun i => i.val + v < ℓ)
  have hS : (∑ i ∈ S, (finiteMonomialShift (K := K) ℓ v * A) i i) =
      ∑ i : Fin ℓ, (finiteMonomialShift (K := K) ℓ v * A) i i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hv : ¬ v ≤ i.val := by
      intro h
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [finiteMonomialShift_mul, dite_eq_right hv]
  have hT : (∑ i ∈ T, finiteUpperDiagonal A v i) =
      ∑ i : Fin ℓ, finiteUpperDiagonal A v i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hv : ¬ i.val + v < ℓ := by
      intro h
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp [finiteUpperDiagonal, hv]
  rw [← hS, ← hT]
  apply Finset.sum_bij (fun i hi => ⟨i.val - v, by have := i.isLt; omega⟩)
  · intro i hi
    have hv := (Finset.mem_filter.mp hi).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change i.val - v + v < ℓ
    rw [Nat.sub_add_cancel hv]
    exact i.isLt
  · intro i hi j hj he
    apply Fin.ext
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    have hv := congrArg Fin.val he
    change i.val - v = j.val - v at hv
    omega
  · intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    let i : Fin ℓ := ⟨j.val + v, hj'⟩
    have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [i]; omega⟩
    refine ⟨i, hi, ?_⟩
    apply Fin.ext
    change j.val + v - v = j.val
    omega
  · intro i hi
    have hv := (Finset.mem_filter.mp hi).2
    rw [finiteMonomialShift_mul, dite_eq_left hv]
    have hj : i.val - v + v < ℓ := by rw [Nat.sub_add_cancel hv]; exact i.isLt
    simp only [finiteUpperDiagonal, dite_eq_left hj]
    have he : (⟨i.val - v + v, hj⟩ : Fin ℓ) = i := Fin.ext (Nat.sub_add_cancel hv)
    rw [he]

/-- At maximal displacement, only the constant coefficient of a response
multiplier contributes to its shifted trace. -/
theorem trace_shift_toeplitz_eq_constant {K : Type*} [Field K] {w v : ℕ}
    (A : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (z : K⟦X⟧)
    (band : ∀ i j : Fin (w + 1), i.val + v < j.val → A i j = 0) :
    Matrix.trace (finiteMonomialShift (K := K) (w + 1) v * mulMat w z * A) =
      coeff 0 z * ∑ i : Fin (w + 1), finiteUpperDiagonal A v i := by
  have hT : finiteMonomialShift (K := K) (w + 1) v =
      mulMat w ((X : K⟦X⟧) ^ v) := by
    have h := Tmat_monomial (K := K) w v
    have h' : Tmat ((X : K⟦X⟧) ^ v) (w + 1) = mulMat w ((X : K⟦X⟧) ^ v) := by
      ext i j
      rfl
    exact h.symm.trans h'
  have hmat : finiteMonomialShift (K := K) (w + 1) v * mulMat w z =
      mulMat w ((X : K⟦X⟧) ^ v * z) := by
    rw [hT, mulMat_mul]
  rw [← trace_shift_eq_diagonal_sum A]
  rw [hmat]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mulMat_apply, finiteMonomialShift]
  by_cases hji : (j : ℕ) ≤ i
  · simp only [hji, ite_true]
    by_cases he : i.val = j.val + v
    · have hsub : i.val - j.val = v := by omega
      rw [hsub, coeff_X_pow_mul']
      simp [he]
    · by_cases hsmall : i.val - j.val < v
      · rw [coeff_X_pow_mul']
        have hn : ¬ v ≤ i.val - j.val := by omega
        simp [hn, he]
      · have hz : A j i = 0 := band j i (by omega)
        simp [hz]
  · have he : i.val ≠ j.val + v := by omega
    simp [hji, he]

/-- In a maximal-displacement trace, the actual shifted response enters only
through its constant local coefficient. -/
theorem trace_shift_Zmat_eq_constant {K : Type*} [Field K] {m ℓ v s : ℕ}
    (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (u : K⟦X⟧)
    (A : Matrix (Fin ℓ) (Fin ℓ) K)
    (band : ∀ i j : Fin ℓ, i.val + v < j.val → A i j = 0) :
    Matrix.trace (finiteMonomialShift (K := K) ℓ v * Zmat Q u s ℓ * A) =
      coeff s (drive Q u s) * ∑ i : Fin ℓ, finiteUpperDiagonal A v i := by
  cases ℓ with
  | zero => simp [Matrix.trace]
  | succ w =>
    let z : K⟦X⟧ := PowerSeries.mk fun k => coeff (k + s) (drive Q u s)
    have hZ : Zmat Q u s (w + 1) = mulMat w z := by
      ext i j
      simp [Zmat, mulMat_apply, z]
    rw [hZ, trace_shift_toeplitz_eq_constant A z band]
    simp [z]

/-- A positive local monomial has zero constant projected response when its
shift position is itself a height-one cut. -/
theorem proper_positive_drive_constant_zero {n s v : ℕ} (P : Profile n)
    (hs : s < Prof.span P) (hcut : heightB P.cells s = 1) (hv : 0 < v) :
    let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
    coeff s (drive Q ((X : LambdaField⟦X⟧) ^ v) s) = 0 := by
  let m := Prof.span P
  let Q := projOp m (Prof.properPaddedInverse P) jtSeries
  change coeff s (drive Q ((X : LambdaField⟦X⟧) ^ v) s) = 0
  rw [drive, coeff_ofVec_of_lt _ (show s < m + 1 by omega)]
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : (j : ℕ) ≤ s
  · have hz : coeffVec m ((X : LambdaField⟦X⟧) ^ s *
        (X : LambdaField⟦X⟧) ^ v) j = 0 := by
      change coeff (j : ℕ) ((X : LambdaField⟦X⟧) ^ s * (X : LambdaField⟦X⟧) ^ v) = 0
      rw [← pow_add]
      simp [coeff_X_pow, show (j : ℕ) ≠ s + v by omega]
    rw [hz, mul_zero]
  · have hj' : s < (j : ℕ) := by omega
    have hQ : Q ⟨s, by omega⟩ j = 0 := by
      apply proper_proj_crossing_zero P hs hcut
      · change s ≤ s
        omega
      · exact hj'
    change Q ⟨s, by omega⟩ j * _ = 0
    rw [hQ, zero_mul]

/-- At a positive greatest displacement, the actual mate edge and its two
self-edge expressions have trace equal to the squared diagonal increment. -/
theorem ribbon_mate_positive_edge_energy {F H : Diagram} {χ : Chart} {p i d v : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p) (hw : χ.ω.width = 0)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hd : 0 < d) (hid : i + d < span χ.D) (hv : 0 < v)
    (higher : ∀ q, v < q → q < p - 1 → ∀ j, j < span χ.D →
      actualPrivateDiagonal (cellProfile H).2 p q j =
        actualPrivateDiagonal (cellProfile H).2 p q 0) :
    let P := (cellProfile H).2
    let m := Prof.span P
    let Q := projOp m (Prof.properPaddedInverse P) jtSeries
    let u := (X : LambdaField⟦X⟧) ^ v
    let f := (X : LambdaField⟦X⟧) ^ (d * p) * u
    let B := actualPrivateBlock P p i
    let C := actualPrivateBlock P p (i + d)
    let T := finiteMonomialShift (K := LambdaField) (p - 1) v
    let Z := Zmat Q u (d * p) (p - 1)
    Matrix.trace (T * ((2 : LambdaField) •
      blk (matD (properDirection m f) Q) (i * p + 1 + d * p) (i * p + 1) (p - 1) -
        finiteEdge B B T Z - finiteEdge C C T Z)) =
      ribbonEnergy (fun r => actualPrivateDiagonal P p v (i + d) r -
        actualPrivateDiagonal P p v i r) := by
  let P := (cellProfile H).2
  let m := Prof.span P
  let Q := projOp m (Prof.properPaddedInverse P) jtSeries
  let u := (X : LambdaField⟦X⟧) ^ v
  let f := (X : LambdaField⟦X⟧) ^ (d * p) * u
  let B := actualPrivateBlock P p i
  let C := actualPrivateBlock P p (i + d)
  let T := finiteMonomialShift (K := LambdaField) (p - 1) v
  let Z := Zmat Q u (d * p) (p - 1)
  let Δ := C - B
  have hp2 : 2 ≤ p := (chart_numerics hp.symm hχ).2.1
  have hspanH : span H = span χ.D * p := by
    have he := (span_eq_of_cellSchur_eq hF hH hS).symm.trans
      (chart_numerics_of_isChartOf hp.symm hχ hch).1
    simpa [hw] using he
  have hspan : m = span χ.D * p :=
    (diagram_profile_operator_span H hH).trans hspanH
  have hs : d * p < m := by
    rw [hspan]
    exact Nat.mul_lt_mul_of_pos_right (by omega : d < span χ.D) (by omega)
  have hcut : heightB P.cells (d * p) = 1 :=
    (ribbon_mate_profile_band_cuts hF hH hS hχ hch hp hw ribbon d (by omega)).1
  have hzero : coeff (d * p) (drive Q u (d * p)) = 0 :=
    proper_positive_drive_constant_zero P hs hcut hv
  have hband := actual_private_difference_band P higher hid (by omega : i < span χ.D)
  have hresp : Matrix.trace (T * Z * Δ) = 0 := by
    rw [trace_shift_Zmat_eq_constant Q u Δ hband, hzero, zero_mul]
  have he := ribbon_mate_positive_polarized_diagonal hF hH hS hχ hch hp hw ribbon hd hid hv higher
  change Matrix.trace (T * ((2 : LambdaField) •
      blk (matD (properDirection m f) Q) (i * p + 1 + d * p) (i * p + 1) (p - 1) -
        finiteEdge B B T Z - finiteEdge C C T Z)) =
      ribbonEnergy (fun r => actualPrivateDiagonal P p v (i + d) r -
        actualPrivateDiagonal P p v i r) - 2 * Matrix.trace (T * Z * Δ) at he
  change Matrix.trace (T * ((2 : LambdaField) •
      blk (matD (properDirection m f) Q) (i * p + 1 + d * p) (i * p + 1) (p - 1) -
        finiteEdge B B T Z - finiteEdge C C T Z)) =
      ribbonEnergy (fun r => actualPrivateDiagonal P p v (i + d) r -
        actualPrivateDiagonal P p v i r)
  simpa only [hresp, mul_zero, sub_zero] using he

/-- At zero overlap, the actual source boundary words repeat at every positive
private phase.  This is derived from the legal mark, not from mate stationarity. -/
theorem ribbon_source_private_words {F : Diagram} {χ : Chart} {p : ℕ}
    (_hF : IsConnectedSkew F) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F)
    (hp : χ.period = p) (hw : χ.ω.width = 0) :
    ∀ r, 0 < r → r < p → ∀ i, i < span χ.D →
      wordX F (i * p + r) = wordX F r ∧ wordY F (i * p + r) = wordY F r := by
  have hempty : χ.ω.W = ∅ := by
    have hs : span χ.ω.W = 0 := hw
    simpa [span, contents] using hs
  intro r hr hrp i hi
  exact chart_empty_private_words hχ hch hp hempty i hi r hr hrp

/-- The actual source private projection blocks are stationary at zero
overlap, in every copy of a ribbon-outer chart. -/
theorem ribbon_source_private_blocks {F : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F)
    (hp : χ.period = p) (hw : χ.ω.width = 0)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) :
    ∀ i, i < span χ.D →
      actualPrivateBlock (cellProfile F).2 p i = actualPrivateBlock (cellProfile F).2 p 0 := by
  let P := (cellProfile F).2
  have hp2 : 2 ≤ p := (chart_numerics hp.symm hχ).2.1
  have hM : 2 ≤ span χ.D := (chart_numerics hp.symm hχ).2.2.1
  have hspanF : span F = span χ.D * p := by
    have hh := (chart_numerics_of_isChartOf hp.symm hχ hch).1
    simpa [hw] using hh
  have hspan : Prof.span P = span χ.D * p :=
    (diagram_profile_operator_span F hF).trans hspanF
  have cuts (i : ℕ) (hi : i < span χ.D) :
      heightB P.cells (i * p) = 1 ∧ heightB P.cells ((i + 1) * p - 1) = 1 := by
    have hh := ribbon_band_cut_transfer hF hF rfl hχ hch hp ribbon i hi
    rw [hw, add_zero] at hh
    rw [diagram_profile_height F hF, diagram_profile_height F hF]
    exact ⟨hh.1.1, hh.2.1⟩
  intro i hi
  have hfit : i * p + 1 + (p - 1) ≤ Prof.span P := by
    rw [hspan]
    have hh := Nat.mul_le_mul_right p (show i + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at hh
    omega
  have hfit0 : 1 + (p - 1) ≤ Prof.span P := by
    rw [hspan]
    have hh := Nat.mul_le_mul_right p hM
    omega
  have hleft : heightB P.cells (i * p + 1 - 1) = 1 := by
    simpa using (cuts i hi).1
  have hright : heightB P.cells (i * p + 1 + (p - 1) - 1) = 1 := by
    have he : i * p + 1 + (p - 1) - 1 = (i + 1) * p - 1 := by
      rw [Nat.add_mul, one_mul]
      omega
    rw [he]
    exact (cuts i hi).2
  have hleft0 : heightB P.cells (1 - 1) = 1 := by
    simpa using (cuts 0 (by omega)).1
  have hright0 : heightB P.cells (1 + (p - 1) - 1) = 1 := by
    simpa using (cuts 0 (by omega)).2
  have hwords : ∀ j < p - 1,
      wordX P.cells (i * p + 1 + j) = wordX P.cells (1 + j) ∧
        wordY P.cells (i * p + 1 + j) = wordY P.cells (1 + j) := by
    intro j hj
    have he := ribbon_source_private_words hF hχ hch hp hw (1 + j) (by omega) (by omega) i hi
    have hP1 := diagram_profile_words F hF (i * p + (1 + j))
    have hP0 := diagram_profile_words F hF (1 + j)
    have hx := hP1.1.trans (he.1.trans hP0.1.symm)
    have hy := hP1.2.trans (he.2.trans hP0.2.symm)
    simpa only [Nat.add_assoc] using And.intro hx hy
  have he := proper_cut_blocks_eq_of_words P (a := i * p + 1) (c := 1) (ℓ := p - 1)
    (by omega) (by omega) (by omega) hfit hfit0 hleft hright hleft0 hright0 hwords
  ext j k
  simp only [actualPrivateBlock, SkewRestorationClock.Operators.blk, Matrix.of_apply,
    Nat.zero_mul, zero_add]
  have hL := ext_fin (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
    ⟨i * p + 1 + j.val, by have := j.isLt; omega⟩
    ⟨i * p + 1 + k.val, by have := k.isLt; omega⟩
  have hR := ext_fin (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
    ⟨1 + j.val, by have := j.isLt; omega⟩
    ⟨1 + k.val, by have := k.isLt; omega⟩
  rw [hL, hR]
  exact he j k

/-- The turned source has the same private-block stationarity in the opposite
reading, derived from the rotated chart and its reflected ribbon heights. -/
theorem ribbon_source_turned_private_blocks {F : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F)
    (hp : χ.period = p) (hw : χ.ω.width = 0)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) :
    ∀ i, i < span χ.D →
      actualPrivateBlock (cellProfile (rotate F)).2 p i =
        actualPrivateBlock (cellProfile (rotate F)).2 p 0 := by
  have hpr : χ.rotate.period = p := chart_turn_period hp
  have hwr : χ.rotate.ω.width = 0 := by
    change χ.ω.rotate.width = 0
    rw [MarkedInner.width_rotate]
    exact hw
  have hrr : ∀ j, j < span χ.rotate.D → heightB χ.rotate.D j = 1 := by
    intro j hj
    change j < span (rotate χ.D) at hj
    rw [span_rotate] at hj
    change heightB (rotate χ.D) j = 1
    rw [heightB_rotate_reflect hχ.1 hj]
    apply ribbon
    omega
  intro i hi
  apply ribbon_source_private_blocks (isConnectedSkew_rotate hF) hχ.rotate
    (TwoRoots.chart_rotate hχ hch) hpr hwr hrr i
  change i < span (rotate χ.D)
  rwa [span_rotate]

/-- The local constant response to a constant input is the actual head
diagonal of the proper projection. -/
theorem proper_constant_drive_eq_head {n s : ℕ} (P : Profile n) (hs : s ≤ Prof.span P) :
    let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
    coeff s (drive Q 1 s) = Q ⟨s, by omega⟩ ⟨s, by omega⟩ := by
  classical
  let m := Prof.span P
  let Q := projOp m (Prof.properPaddedInverse P) jtSeries
  let i : Fin (m + 1) := ⟨s, by omega⟩
  change coeff s (drive Q 1 s) = Q i i
  rw [drive, coeff_ofVec_of_lt _ (show s < m + 1 by omega)]
  simp only [mul_one, Matrix.mulVec, dotProduct, coeffVec_apply]
  rw [Finset.sum_eq_single i]
  · simp [i, coeff_X_pow]
  · intro j _ hj
    have hne : (j : ℕ) ≠ s := fun h => hj (Fin.ext (by simpa [i] using h))
    simp [coeff_X_pow, hne]
  · simp

/-- A head isolated by cuts on both sides has an actual projection diagonal
equal to zero or one. -/
theorem proper_cut_head_diagonal_binary {n s : ℕ} (P : Profile n)
    (hs : 0 < s) (hsm : s < Prof.span P)
    (hleft : heightB P.cells (s - 1) = 1) (hright : heightB P.cells s = 1) :
    let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
    Q ⟨s, by omega⟩ ⟨s, by omega⟩ = 0 ∨ Q ⟨s, by omega⟩ ⟨s, by omega⟩ = 1 := by
  classical
  let m := Prof.span P
  let Q := projOp m (Prof.properPaddedInverse P) jtSeries
  let i : Fin (m + 1) := ⟨s, by omega⟩
  have hQ : Q * Q = Q := proper_projection_idempotent P
  have he := congrArg (fun A : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField => A i i) hQ
  rw [Matrix.mul_apply, Finset.sum_eq_single i] at he
  · have hz : Q i i * (Q i i - 1) = 0 := by linear_combination he
    rcases mul_eq_zero.mp hz with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hjl | hjr
    · have hz : Q j i = 0 := by
        apply proper_proj_crossing_zero P (p := s - 1) (by omega) hleft
        · change (j : ℕ) ≤ s - 1
          have := Fin.lt_def.mp hjl
          change (j : ℕ) < s at this
          omega
        · change s - 1 < s
          omega
      rw [hz, mul_zero]
    · have hz : Q i j = 0 := by
        apply proper_proj_crossing_zero P hsm hright
        · change s ≤ s
          omega
        · change s < (j : ℕ)
          exact Fin.lt_def.mp hjr
      rw [hz, zero_mul]
  · simp

/-- The two actual head contrasts at separations `1` and `M - 1` have opposite signs.
This includes the two-copy case, where their common contrast is zero. -/
theorem ribbon_mate_head_contrast {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p) (hw : χ.ω.width = 0)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) :
    let P := (cellProfile H).2
    let M := span χ.D
    let direct := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
    let turned := projOp (Prof.span P.rotate) (Prof.properPaddedInverse P.rotate) jtSeries
    ext direct ((M - 1) * p) ((M - 1) * p) - ext turned ((M - 1) * p) ((M - 1) * p) =
      -(ext direct p p - ext turned p p) := by
  let P := (cellProfile H).2
  let M := span χ.D
  let A := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
  let B := projOp (Prof.span P.rotate) (Prof.properPaddedInverse P.rotate) jtSeries
  obtain ⟨_, hp2, hM, _⟩ := chart_numerics hp.symm hχ
  have hspan : Prof.span P = M * p := by
    rw [diagram_profile_operator_span H hH, ← span_eq_of_cellSchur_eq hF hH hS,
      (chart_numerics_of_isChartOf hp.symm hχ hch).1, hw, add_zero]
  have cut := ribbon_mate_profile_band_cuts hF hH hS hχ hch hp hw ribbon
  have turned (i : ℕ) (hi : i < M) :
      heightB P.rotate.cells (i * p) = 1 ∧ heightB P.rotate.cells ((i + 1) * p - 1) = 1 := by
    have h := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon i hi
    rw [hw, add_zero] at h
    have hr := isConnectedSkew_rotate hH
    have h1 := (diagram_profile_height (rotate H) hr (i * p)).trans h.1.2
    have h2 := (diagram_profile_height (rotate H) hr ((i + 1) * p - 1)).trans h.2.2
    rw [cellProfile_rotate hH] at h1 h2
    exact ⟨h1, h2⟩
  have reflect (i : ℕ) (hi : 0 < i) (hiM : i < M) :
      ext A (i * p) (i * p) = ext B ((M - i) * p) ((M - i) * p) := by
    have hpos : 0 < i * p := Nat.mul_pos hi (by omega)
    have hLt : i * p < Prof.span P := by
      rw [hspan]
      exact Nat.mul_lt_mul_of_pos_right hiM (by omega)
    have he : Prof.span P - i * p = (M - i) * p := by rw [hspan, Nat.sub_mul]
    have hcL : heightB P.cells (i * p - 1) = 1 := by
      have hz := (cut (i - 1) (by omega)).2
      rwa [show i - 1 + 1 = i by omega] at hz
    have htL : heightB P.rotate.cells (Prof.span P - i * p - 1) = 1 := by
      rw [he]
      have hz := (turned (M - i - 1) (by omega)).2
      rwa [show M - i - 1 + 1 = M - i by omega] at hz
    have htR : heightB P.rotate.cells (Prof.span P - i * p) = 1 := by
      rw [he]
      exact (turned (M - i) (by omega)).1
    have hr := proper_cut_head_reflect P hpos hLt hcL (cut i hiM).1 htL htR
    let j : Fin (Prof.span P + 1) := ⟨i * p, by omega⟩
    let k : Fin (Prof.span P.rotate + 1) := ⟨Prof.span P - i * p, by
      have := operator_span_rotate P
      omega⟩
    change A j j = B k k at hr
    rw [← he]
    exact (ext_fin A j j).trans (hr.trans (ext_fin B k k).symm)
  have h1 := reflect 1 (by omega) (by omega)
  have h2 := reflect (M - 1) (by omega) (by omega)
  rw [one_mul] at h1
  rw [show M - (M - 1) = 1 by omega, one_mul] at h2
  change ext A ((M - 1) * p) ((M - 1) * p) - ext B ((M - 1) * p) ((M - 1) * p) =
    -(ext A p p - ext B p p)
  rw [← h1, ← h2]
  ring

private theorem trace_self_edge {K : Type*} [Field K] {ℓ : ℕ}
    (B T Z : Matrix (Fin ℓ) (Fin ℓ) K) (comm : T * Z = Z * T) :
    Matrix.trace (T * finiteEdge B B T Z) = Matrix.trace (T * (B * T * (1 - B))) := by
  have h : Matrix.trace (T * (B * Z)) = Matrix.trace (T * (Z * B)) := by
    calc
      _ = Matrix.trace (Z * (T * B)) := by
        simpa only [Matrix.mul_assoc] using Matrix.trace_mul_cycle T B Z
      _ = _ := by rw [← Matrix.mul_assoc, ← comm, Matrix.mul_assoc]
  simp only [finiteEdge, Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub, h,
    add_sub_cancel_right]

/-- The self term in the polarized edge trace can be measured by the actual low monomial
variation on the cut interval. For a constant driver both traces are zero. -/
theorem proper_interval_self_trace {n a b : ℕ} (P : Profile n) (v : ℕ)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < Prof.span P)
    (hleft : heightB P.cells (a - 1) = 1) (hright : heightB P.cells b = 1)
    (Z : Matrix (Fin (b - a + 1)) (Fin (b - a + 1)) LambdaField)
    (comm : Commute (mulMat (b - a) ((X : LambdaField⟦X⟧) ^ v)) Z) :
    let m := Prof.span P
    let Q := projOp m (Prof.properPaddedInverse P) jtSeries
    let B := intervalBoard hab hb.le Q
    let u := (X : LambdaField⟦X⟧) ^ v
    let T := mulMat (b - a) u
    Matrix.trace (T * intervalBoard hab hb.le (matD (properDirection m u) Q)) =
      Matrix.trace (T * finiteEdge B B T Z) := by
  let m := Prof.span P
  let L := Prof.properPaddedInverse P
  let Q := projOp m L jtSeries
  let B := intervalBoard hab hb.le Q
  let u := (X : LambdaField⟦X⟧) ^ v
  let T := mulMat (b - a) u
  let A := mulMat (b - a) (projSeries m L jtSeries u)
  change Matrix.trace (T * intervalBoard hab hb.le (matD (properDirection m u) Q)) =
    Matrix.trace (T * finiteEdge B B T Z)
  rw [trace_self_edge B T Z comm.eq]
  by_cases hv : v = 0
  · have hu : u = 1 := by simp [u, hv]
    have ht : T = 1 := by change mulMat (b - a) u = 1; rw [hu, mulMat_one]
    have hD : properDirection m u = 0 := by
      rw [hu]
      unfold properDirection
      apply Finset.sum_eq_zero
      intro j _
      simp [coeff_one]
    have hDQ : matD (properDirection m u) Q = 0 := by
      rw [hD]
      ext i j
      simp [matD_apply]
    have hB : B * B = B := proper_interval_projection_idempotent P ha hab hb hleft hright
    have hz : B * (1 - B) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hB, sub_self]
    rw [hDQ, ht, Matrix.mul_one, hz]
    simp [intervalBoard]
  · have hf : coeff 0 u = 0 := by simp [u, coeff_X_pow, Ne.symm hv]
    have h : intervalBoard hab hb.le (matD (properDirection m u) Q) =
        A * B - B * A + B * T * (1 - B) := proper_interval_motion P u hf ha hab hb hleft hright
    have hc : T * A = A * T := mulMat_comm _ _
    have ht : Matrix.trace (T * (B * A)) = Matrix.trace (T * (A * B)) := by
      calc
        _ = Matrix.trace (A * (T * B)) := by
          simpa only [Matrix.mul_assoc] using Matrix.trace_mul_cycle T B A
        _ = _ := by rw [← Matrix.mul_assoc, ← hc, Matrix.mul_assoc]
    rw [h]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub, ht,
      sub_self, zero_add]

end SkewRestorationTensor
