/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Tactic.Abel
import SkewCornerDescent.Matrix.OriginalPolynomialFamilies
import SkewCornerDescent.TriangularPrimes
import SkewRestorationBash.CommonCut
import SkewRestorationBash.OrdinaryStrideProjection
import SkewRestorationBash.PhysicalPoleTensor
import SkewRestorationBash.PhysicalRawShift

/-!
# Maximal repeated packets and complete regular projections

At a selected maximal prime, factor the original whole residue over its actual
lower coefficient field. Matching the monic triangular factors retains all their
occurrences and both endpoint responses, without ordering them
(`a22repeatpacket:maximal`).

A regular high block is kept on its entire closed physical interval. Its local
inverse includes the terminal input and the complete bordered term. The physical
same-offset insertion and the relative grid-gauge stencil use that full block
(`rs:regular-high-stencil`).
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

section OriginalPacket

open CornerGluing MvPolynomial SkewCornerDescent SkewCornerDescent.Matrix
open SkewCornerDescent.Matrix.SelectedCoordinate

private theorem monic_packet_rel {S : ℕ+} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (J : ι → ResidueHigherIndex S) (K : κ → ResidueHigherIndex S)
    (A : ι → ResidueHigherPolynomial S) (B : κ → ResidueHigherPolynomial S)
    (hJ : ∀ i j, j ∈ (A i).vars → j < J i) (hK : ∀ i j, j ∈ (B i).vars → j < K i)
    {a b : residueLowerField S S} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : MvPolynomial.C a * (∏ i, (X (J i) + A i)) =
      MvPolynomial.C b * (∏ i, (X (K i) + B i))) :
    Multiset.Rel (fun i j => J i = K j ∧ A i = B j)
      (Finset.univ : Finset ι).val (Finset.univ : Finset κ).val := by
  let L := (Finset.univ : Finset ι).val
  let R := (Finset.univ : Finset κ).val
  let p (i : ι) := X (J i) + A i
  let q (j : κ) := X (K j) + B j
  have hL : ∀ z ∈ L.map p, Prime z := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz
    exact monicTriangularPolynomial_prime (hJ i)
  have hR : ∀ z ∈ R.map q, Prime z := by
    intro z hz
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hz
    exact monicTriangularPolynomial_prime (hK j)
  have hua : IsUnit (MvPolynomial.C a : ResidueHigherPolynomial S) :=
    (isUnit_iff_ne_zero.mpr ha).map MvPolynomial.C
  have hub : IsUnit (MvPolynomial.C b : ResidueHigherPolynomial S) :=
    (isUnit_iff_ne_zero.mpr hb).map MvPolynomial.C
  have he : MvPolynomial.C a * (L.map p).prod = MvPolynomial.C b * (R.map q).prod := h
  have hass : Associated (L.map p).prod (R.map q).prod := by
    have hA := associated_unit_mul_right (L.map p).prod _ hua
    rw [he] at hA
    exact hA.trans (associated_unit_mul_left (R.map q).prod _ hub)
  have hrel : Multiset.Rel (fun i j => Associated (p i) (q j)) L R :=
    Multiset.rel_map.mp (prime_factors_unique hL hR hass)
  exact hrel.mono fun i _ j _ hij =>
    (monicTriangularPolynomial_associated_iff (hJ i) (hK j)).mp hij

set_option maxHeartbeats 1200000 in
-- The original polynomial family carries dependent indices from each parent.
/-- The full leading retained packet of two original wholes matches in the single
selected residue, with every protected physical top and every occurrence. This
uses the original eliminations and their produced nonzero lower scalars. Distinct
other primes of the selected span are permitted (`a22repeatpacket:maximal`). -/
theorem maximal_original_packet_matching {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n m : ℕ} (P : Profile n) (Q : Profile m)
    (hP : 0 < originalSelectedCount (hD := hY) P)
    (hQ : 0 < originalSelectedCount (hD := hY) Q)
    (hPmax : ∀ A ∈ edgeComponents (diagramInterior P.cells), span A ≤ (c.top : ℕ))
    (hQmax : ∀ A ∈ edgeComponents (diagramInterior Q.cells), span A ≤ (c.top : ℕ))
    (hwhole : P.schur = Q.schur) :
    let p := fun i => (originalHessenbergDistance (hD := hY) P i i,
      c.regularResidue (c.originalHessenbergResponse P i i))
    let q := fun i => (originalHessenbergDistance (hD := hY) Q i i,
      c.regularResidue (c.originalHessenbergResponse Q i i))
    Multiset.Rel (fun i j => p i = q j) Finset.univ.val Finset.univ.val := by
  dsimp only
  obtain ⟨J, A, a, ha, hj, hpf⟩ := c.originalHessenberg_polynomial_factorization P hP hPmax
  obtain ⟨K, B, b, hb, hk, hqf⟩ := c.originalHessenberg_polynomial_factorization Q hQ hQmax
  have hpoly : MvPolynomial.C a * (∏ i, (X (J i) + A i)) =
      MvPolynomial.C b * (∏ i, (X (K i) + B i)) := by
    apply residueHigherEval_injective c.top
    have hc (u : residueLowerField c.top c.top) :
        residueHigherEval c.top (MvPolynomial.C u) = (u : OtherField c.top) := by
      rw [residueHigherEval, MvPolynomial.aeval_C]
      rfl
    simp only [map_mul, hc]
    calc
      _ = c.residueMap P.schur := hpf.symm
      _ = c.residueMap Q.schur := congrArg c.residueMap hwhole
      _ = _ := hqf
  have hmatch := monic_packet_rel J K A B (fun i => (hj i).1) (fun j => (hk j).1) ha hb hpoly
  apply hmatch.mono
  intro i _ j _ hij
  apply Prod.ext
  · rw [← (hj i).2.2, ← (hk j).2.2, hij.1]
  · rw [← (hj i).2.1, ← (hk j).2.1, hij.1, hij.2]

/-- A retained connected child with a distinct original whole is regular at the
chosen prime. This also permits a distinct child at the same maximal span. -/
theorem distinct_child_full_matrix_regular {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n : ℕ} (P : Profile n)
    (hne : P.schur ≠ cellSchur Y hY.1) :
    IsUnit ((jtMatrix P.xi P.zeta).map c.residueMap) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  change (c.residueMap.mapMatrix (jtMatrix P.xi P.zeta)).det ≠ 0
  rw [← RingHom.map_det, ← schur_eq_det_jtMatrix]
  apply (c.residueMap_ne_zero_iff _).mpr
  intro hd
  have hp : Irreducible P.schur := irreducible_schur n P
  have hass := (irreducible_cellSchur hY).associated_of_dvd hp hd
  have he := cellSchur_eq_of_associated hY.1 P.isSkew_cells
    (show Associated (cellSchur Y hY.1) (cellSchur P.cells P.isSkew_cells) by
      rw [cellSchur_cells]
      exact hass)
  rw [cellSchur_cells] at he
  exact hne he.symm

end OriginalPacket

section PhysicalInsertion

open SkewCoframeRigidity.Coframe (CohField)

private theorem physical_shift_eq_ordinary (N q : ℕ) :
    physicalShift N q = ordinaryStrideShift CohField N q := by
  ext i j
  simp only [physical_shift_apply, ordinaryStrideShift, Matrix.of_apply]

/-- Restrict the actual quadratic raw insertion across the two true cuts of a
whole child. The shift has the same offset on that child; it is not a new raw.
No cut inside the child is assumed. -/
theorem physical_regular_window_insertion {N a d : ℕ} (h : a + d ≤ N)
    (P : Matrix (Fin N) (Fin N) CohField) (q : ℕ)
    (hbefore : ∀ i j : Fin N, i.val < a → a ≤ j.val → P i j = 0)
    (hafter : ∀ i j : Fin N, i.val < a + d → a + d ≤ j.val → P i j = 0) :
    (P * physicalShift N q * P).submatrix (strideWindow h) (strideWindow h) =
      P.submatrix (strideWindow h) (strideWindow h) * physicalShift d q *
        P.submatrix (strideWindow h) (strideWindow h) := by
  have hz (m : ℕ) : Shields.toeplitzLower (fun _ => (0 : CohField)) m = 0 := by
    ext i j
    by_cases hij : j.val ≤ i.val <;> simp [hij]
  have hi (j : Fin d) : a ≤ (strideWindow h j).val := by
    change a ≤ a + j.val
    omega
  have hj (i : Fin d) : (strideWindow h i).val < a + d := by
    change a + i.val < a + d
    exact Nat.add_lt_add_left i.isLt a
  have he := ordinary_stride_project (ell := 0) P (fun _ => 0) q h
    (by simpa only [add_zero] using h)
    (fun i j hk => hbefore i _ hk (hi j))
    (fun i j hk => hafter _ j (hj i) (by simpa only [add_zero] using hk))
    (fun _ _ => rfl)
  simpa only [pathEdge, zero_add, add_zero, hz, Matrix.mul_zero, Matrix.zero_mul, sub_zero,
    physical_shift_eq_ordinary] using he

/-- The actual derivative of an entire negative embedded inverse restricts to the
same-offset quadratic insertion on a regular retained child. Its projected block
is the complete child inverse, not the child's proper minor. -/
theorem projected_regular_physical_derivative {N a d t : ℕ} (h : a + (d + 1) ≤ N + 1)
    {I C J : Type*} [Fintype I] [Fintype C] [Fintype J] [DecidableEq I] [DecidableEq C]
    [DecidableEq (J ⊕ Unit)]
    (rows : I ↪ Fin (N + 1)) (cols : C ↪ Fin (N + 1)) (B : Matrix C I CohField)
    (childRows childCols : (J ⊕ Unit) ↪ Fin (d + 1)) (ht : 0 < t)
    (hAB : (physicalRawMatrix (N + 1)).submatrix rows cols * B = 1)
    (hBA : B * (physicalRawMatrix (N + 1)).submatrix rows cols = 1)
    (hbefore : ∀ i j : Fin (N + 1), i.val < a → a ≤ j.val →
      embeddedNegativeInverse rows cols B i j = 0)
    (hafter : ∀ i j : Fin (N + 1), i.val < a + (d + 1) → a + (d + 1) ≤ j.val →
      embeddedNegativeInverse rows cols B i j = 0)
    (hblock : (embeddedNegativeInverse rows cols B).submatrix
      (strideWindow h) (strideWindow h) = embeddedNegativeInverse childRows childCols
        ((physicalRawMatrix (d + 1)).submatrix childRows childCols)⁻¹) :
    let P := embeddedNegativeInverse rows cols B
    let Pchild := embeddedNegativeInverse childRows childCols
      ((physicalRawMatrix (d + 1)).submatrix childRows childCols)⁻¹
    (matrixDerivative (rawLetterDerivation t) P).submatrix (strideWindow h) (strideWindow h) =
      Pchild * physicalShift (d + 1) t * Pchild := by
  dsimp only
  rw [physical_embedded_inverse_derivative ht rows cols B hAB hBA,
    physical_regular_window_insertion h _ t hbefore hafter, hblock]

end PhysicalInsertion

section PhysicalWindow

variable {K : Type*} [CommRing K] {N start len cut : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) K
local notation "Block" => Matrix (Fin len) (Fin len) K

/-- A true physical cut has zero output-before/input-from crossing. Its
opposite crossing is not required to vanish. -/
def HasPhysicalInverseCut {R : Type*} [Zero R] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) R) (cut : ℕ) : Prop :=
  ∀ i j : Fin N, i.val < cut → cut ≤ j.val → M i j = 0

private theorem lower_has_cut {A : Mat} (hA : A.IsLowerTriangular) (c : ℕ) :
    HasPhysicalInverseCut A c := by
  intro i j hi hj
  exact hA (show i.val < j.val from hi.trans_le hj)

private theorem cut_mul {A B : Mat} (hA : HasPhysicalInverseCut A cut)
    (hB : HasPhysicalInverseCut B cut) : HasPhysicalInverseCut (A * B) cut := by
  intro i j hi hj
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k.val < cut
  · rw [hB k j hk hj, mul_zero]
  · rw [hA i k hi (le_of_not_gt hk), zero_mul]

private theorem units_inv_lower (G : Matˣ) (hG : (G : Mat).IsLowerTriangular) :
    (↑G⁻¹ : Mat).IsLowerTriangular := by
  let := G.invertible
  rw [Matrix.coe_units_inv]
  exact Matrix.blockTriangular_inv_of_blockTriangular hG

private def windowEquiv (h : start + len ≤ N) :
    Fin len ≃ {i : Fin N // start ≤ i.val ∧ i.val < start + len} where
  toFun i := ⟨strideWindow h i, by
    change start ≤ start + i.val ∧ start + i.val < start + len
    have := i.isLt
    omega⟩
  invFun i := ⟨i.val.val - start, by have := i.property; omega⟩
  left_inv i := by
    apply Fin.ext
    change start + i.val - start = i.val
    omega
  right_inv i := by
    apply Subtype.ext
    apply Fin.ext
    change start + (i.val.val - start) = i.val.val
    have := i.property
    omega

private theorem window_sum (h : start + len ≤ N) (f : Fin N → K)
    (hz : ∀ j, j.val < start ∨ start + len ≤ j.val → f j = 0) :
    (∑ j, f j) = ∑ j : Fin len, f (strideWindow h j) := by
  classical
  let p (j : Fin N) := start ≤ j.val ∧ j.val < start + len
  have hzero : (∑ j : {j // ¬ p j}, f j.val) = 0 := by
    refine Finset.sum_eq_zero fun j _ => hz j.val ?_
    have hj := j.property
    dsimp only [p] at hj
    omega
  rw [← Fintype.sum_subtype_add_sum_subtype p f, hzero, add_zero]
  exact ((windowEquiv h).sum_comp (fun j => f j.val)).symm

private theorem window_product (h : start + len ≤ N) (A B : Mat)
    (ha : HasPhysicalInverseCut A (start + len)) (hb : HasPhysicalInverseCut B start) :
    (A * B).submatrix (strideWindow h) (strideWindow h) =
      A.submatrix (strideWindow h) (strideWindow h) *
        B.submatrix (strideWindow h) (strideWindow h) := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  refine window_sum h _ fun k hk => ?_
  rcases hk with hk | hk
  · have hj : start ≤ (strideWindow h j).val := by change start ≤ start + j.val; omega
    rw [hb k _ hk hj, mul_zero]
  · have hi : (strideWindow h i).val < start + len := by
      change start + i.val < start + len
      exact Nat.add_lt_add_left i.isLt start
    rw [ha _ k hi hk, zero_mul]

private theorem window_one (h : start + len ≤ N) :
    (1 : Mat).submatrix (strideWindow h) (strideWindow h) = 1 := by
  apply Matrix.submatrix_one
  intro i j e
  apply (windowEquiv h).injective
  exact Subtype.ext e

/-- Restrict the incoming lower triangular gauge, and its inverse, to the
complete physical child interval. -/
def regularWindowGauge (h : start + len ≤ N) (G : Matˣ) (hG : (G : Mat).IsLowerTriangular) :
    Blockˣ where
  val := (G : Mat).submatrix (strideWindow h) (strideWindow h)
  inv := (↑G⁻¹ : Mat).submatrix (strideWindow h) (strideWindow h)
  val_inv := by
    rw [← window_product h _ _ (lower_has_cut hG _) (lower_has_cut (units_inv_lower G hG) _),
      Units.mul_inv, window_one h]
  inv_val := by
    rw [← window_product h _ _ (lower_has_cut (units_inv_lower G hG) _) (lower_has_cut hG _),
      Units.inv_mul, window_one h]

/-- Conjugation on a complete high block uses the true restriction of both
incoming multipliers. An opposite crossing is retained, and nobody asserts any
physical cut inside the child. -/
theorem normalized_regular_window (h : start + len ≤ N) (G : Matˣ) (P : Mat)
    (hG : (G : Mat).IsLowerTriangular)
    (hbefore : HasPhysicalInverseCut P start) (hafter : HasPhysicalInverseCut P (start + len)) :
    (normalizedInverse G P).submatrix (strideWindow h) (strideWindow h) =
      normalizedInverse (regularWindowGauge h G hG)
        (P.submatrix (strideWindow h) (strideWindow h)) := by
  have hi := lower_has_cut (units_inv_lower G hG) (start + len)
  rw [normalizedInverse, window_product h _ _ (cut_mul hi hafter) (lower_has_cut hG _),
    window_product h _ _ hi hbefore]
  rfl

/-- A complete spectator has no earlier input, and later compensating columns
cannot enter the child across its true final cut. The local action keeps the
terminal input at the inclusive last coordinate of the window. -/
theorem regular_window_spectator_action (h : start + len ≤ N) (Q : Mat)
    (hQ : HasPhysicalInverseCut Q (start + len)) (v : Fin N → K)
    (hv : ∀ j, j.val < start → v j = 0) (i : Fin len) :
    (Q *ᵥ v) (strideWindow h i) =
      (Q.submatrix (strideWindow h) (strideWindow h) *ᵥ (v ∘ strideWindow h)) i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
  refine window_sum h _ fun j hj => ?_
  rcases hj with hj | hj
  · rw [hv j hj, mul_zero]
  · have hi : (strideWindow h i).val < start + len := by
      change start + i.val < start + len
      exact Nat.add_lt_add_left i.isLt start
    rw [hQ _ j hi hj, zero_mul]

/-- True before/after support is preserved by the actual lower gauge. -/
theorem normalized_physical_cut (G : Matˣ) (hG : (G : Mat).IsLowerTriangular)
    (P : Mat) (hP : HasPhysicalInverseCut P cut) :
    HasPhysicalInverseCut (normalizedInverse G P) cut :=
  cut_mul (cut_mul (lower_has_cut (units_inv_lower G hG) _) hP) (lower_has_cut hG _)

end PhysicalWindow

section ActualCut

open SkewCoframeRigidity.Coframe (CohField letterOf letterOf_of_neg)

/-- A genuine square cut of the actual retained flags gives the one-sided
physical zero of the entire negative inverse. It does not delete the
opposite crossing or any retained flag at the cut. -/
theorem physical_embedded_inverse_has_cut {N : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (rows cols : I ↪ Fin N) (B : Matrix I I CohField) (L : ℕ)
    (hcut : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) L)
    (hAB : (physicalRawMatrix N).submatrix rows cols * B = 1)
    (hBA : B * (physicalRawMatrix N).submatrix rows cols = 1) :
    HasPhysicalInverseCut (embeddedNegativeInverse rows cols B) L := by
  let row (i : I) := (rows i).val
  let col (i : I) := (cols i).val
  let A := cutRawMatrix (letterOf physicalLetters) row col
  have hA : A = (physicalRawMatrix N).submatrix rows cols := by
    ext i j
    exact (physical_raw_matrix_apply (rows i) (cols j)).symm
  have hu : IsUnit A := by
    rw [hA]
    exact ⟨⟨_, B, hAB, hBA⟩, rfl⟩
  have hB : A⁻¹ = B := by rw [hA]; exact Matrix.inv_eq_right_inv hAB
  have he := full_inverse_reindexed_at_cut (letterOf physicalLetters)
    (fun _ h => letterOf_of_neg physicalLetters h) row col L hcut hu
  have hz (i j : I) (hi : (cols i).val < L) (hj : L ≤ (rows j).val) : B i j = 0 := by
    let x : BeforeCut row L := ⟨i, (hcut i).mpr hi⟩
    let y : FromCut row L := ⟨j, not_lt.mpr hj⟩
    have hh := congrArg (fun M : Matrix (BeforeCut row L ⊕ FromCut row L)
      (BeforeCut row L ⊕ FromCut row L) CohField => M (Sum.inl x) (Sum.inr y)) he
    change A⁻¹ i j = 0 at hh
    rwa [hB] at hh
  intro i j hi hj
  let E := ((1 : Matrix (Fin N) (Fin N) CohField).submatrix cols id).transpose
  let S := (1 : Matrix (Fin N) (Fin N) CohField).submatrix rows id
  change (-(E * B * S)) i j = 0
  rw [Matrix.mul_assoc, Matrix.neg_apply]
  apply neg_eq_zero.mpr
  simp only [E, S, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  change (1 : Matrix (Fin N) (Fin N) CohField) (cols k) i *
    (∑ l, B k l * (1 : Matrix (Fin N) (Fin N) CohField) (rows l) j) = 0
  by_cases hk : cols k = i
  · have hs : ∑ l, B k l * (1 : Matrix (Fin N) (Fin N) CohField) (rows l) j = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : rows l = j
      · have hki : (cols k).val < L := by rwa [hk]
        have hlj : L ≤ (rows l).val := by rwa [hl]
        rw [hz k l hki hlj, zero_mul]
      · rw [Matrix.one_apply_ne hl, mul_zero]
    rw [hs, mul_zero]
  · rw [Matrix.one_apply_ne hk, zero_mul]

end ActualCut

section Border

variable {R K J : Type*} [CommRing R] [Field K] [Fintype J] [DecidableEq J]

/-- A regular child retains its full bordered inverse after the single selected
residue. In the same-offset physical insertion the two mixed Schur terms and the
double bordered term are all present. The tensor uses the terminal input row
and least output column of this child, not those of its proper cap. -/
theorem regular_bordered_insertion {d : ℕ} (e : R →+* K)
    (H : Matrix (Fin (d + 1)) (Fin (d + 1)) R)
    (rows cols : (J ⊕ Unit) ↪ Fin (d + 1)) (B : Matrix J J R)
    (hAB : H.submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) * B = 1)
    (q : ℕ) :
    let b := fun i => H (rows (Sum.inl i)) (cols (Sum.inr ()))
    let v := fun j => H (rows (Sum.inr ())) (cols (Sum.inl j))
    let χ := anchorSchur B b v (H (rows (Sum.inr ())) (cols (Sum.inr ())))
    e χ ≠ 0 →
      let P := embeddedNegativeInverse rows cols ((H.submatrix rows cols).map e)⁻¹
      let P₀ := (embeddedNegativeInverse (Function.Embedding.inl.trans rows)
        (Function.Embedding.inl.trans cols) B).map e
      let W := (Matrix.vecMulVec (placedAnchorOutput cols B b)
        (placedAnchorInput rows B v)).map e
      let T := ordinaryStrideShift K (d + 1) q
      P * T * P =
        P₀ * T * P₀ - (e χ)⁻¹ • (P₀ * T * W + W * T * P₀) +
          ((e χ)⁻¹)^2 • (W * T * W) := by
  dsimp only
  intro hχ
  rw [embedded_negative_anchor_inverse e H rows cols B hAB hχ]
  ext i j
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_add,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end Border

section GridStencil

variable {K : Type*} [CommRing K] {d : ℕ}
local notation "Vec" => Fin (d + 1) → K
local notation "Mat" => Matrix (Fin (d + 1)) (Fin (d + 1)) K

private theorem grid_shift_zero : ordinaryStrideShift K (d + 1) 0 = (1 : Mat) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [ordinaryStrideShift]
  · have hv : i.val ≠ j.val := fun e => h (Fin.ext e)
    simp [ordinaryStrideShift, h, hv]

private theorem stride_mulVec_coordinate (q : ℕ) (v : Vec) (i : Fin (d + 1)) :
    (ordinaryStrideShift K (d + 1) q *ᵥ v) i =
      if _h : q ≤ i.val then v ⟨i.val - q, (Nat.sub_le _ _).trans_lt i.isLt⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, ordinaryStrideShift, Matrix.of_apply]
  by_cases h : q ≤ i.val
  · rw [dite_eq_left h]
    let j : Fin (d + 1) := ⟨i.val - q, (Nat.sub_le _ _).trans_lt i.isLt⟩
    rw [Finset.sum_eq_single j]
    · have he : i.val = j.val + q := (Nat.sub_add_cancel h).symm
      rw [ite_eq_left he, one_mul]
    · intro k _ hk
      have he : i.val ≠ k.val + q := by
        intro h'
        apply hk
        apply Fin.ext
        dsimp [j]
        omega
      rw [ite_eq_right he, zero_mul]
    · simp
  · rw [dite_eq_right h]
    refine Finset.sum_eq_zero fun j _ => ?_
    have he : i.val ≠ j.val + q := by omega
    rw [ite_eq_right he, zero_mul]

private theorem stride_as_toeplitz (q : ℕ) :
    ordinaryStrideShift K (d + 1) q =
      Shields.toeplitzLower (fun k => if k = q then (1 : K) else 0) (d + 1) := by
  ext i j
  simp only [ordinaryStrideShift, Matrix.of_apply, Shields.toeplitzLower_apply]
  by_cases hj : j.val ≤ i.val
  · rw [ite_eq_left hj]
    by_cases hi : i.val = j.val + q
    · rw [ite_eq_left hi, ite_eq_left (by omega : i.val - j.val = q)]
    · rw [ite_eq_right hi, ite_eq_right (by omega : i.val - j.val ≠ q)]
  · rw [ite_eq_right hj, ite_eq_right (by omega : i.val ≠ j.val + q)]

private theorem toeplitz_stride_commute (a : ℕ → K) (q : ℕ) :
    Shields.toeplitzLower a (d + 1) * ordinaryStrideShift K (d + 1) q =
      ordinaryStrideShift K (d + 1) q * Shields.toeplitzLower a (d + 1) := by
  have hseq (b : ℕ → K) :
      powerSeriesToeplitz d (PowerSeries.mk b) = Shields.toeplitzLower b (d + 1) := by
    change Shields.toeplitzLower (fun k => PowerSeries.coeff k (PowerSeries.mk b)) (d + 1) = _
    simp only [PowerSeries.coeff_mk]
  rw [stride_as_toeplitz, ← hseq a, ← hseq (fun k => if k = q then 1 else 0)]
  rw [← map_mul, ← map_mul, mul_comm]

/-- The physical pivot equations are covariant under any grid shift, including
the actual truncation at the child's terminal coordinate. The convolution
sequence is the same sequence at every occurrence. -/
theorem spectator_grid_shift_preserves_pivots (μ : ℕ → K) (v : Vec) {p w q : ℕ}
    (hq : p ∣ q)
    (hv : ∀ i : Fin (d + 1), i.val % p = w →
      (Shields.toeplitzLower μ (d + 1) *ᵥ v) i = 0) :
    ∀ i : Fin (d + 1), i.val % p = w →
      (Shields.toeplitzLower μ (d + 1) *ᵥ
        (ordinaryStrideShift K (d + 1) q *ᵥ v)) i = 0 := by
  intro i hi
  rw [Matrix.mulVec_mulVec, toeplitz_stride_commute, ← Matrix.mulVec_mulVec,
    stride_mulVec_coordinate]
  by_cases hj : q ≤ i.val
  · rw [dite_eq_left hj]
    apply hv
    change (i.val - q) % p = w
    calc
      _ = ((i.val - q) + q) % p := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hq, add_zero, Nat.mod_mod]
      _ = _ := by rw [Nat.sub_add_cancel hj, hi]
  · rw [dite_eq_right hj]

private theorem toeplitz_shift_sum (a : ℕ → K) :
    Shields.toeplitzLower a (d + 1) =
      ∑ q : Fin (d + 1), a q.val • ordinaryStrideShift K (d + 1) q.val := by
  ext i j
  simp only [Shields.toeplitzLower_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    ordinaryStrideShift, Matrix.of_apply]
  by_cases hij : j.val ≤ i.val
  · rw [ite_eq_left hij]
    let t : Fin (d + 1) := ⟨i.val - j.val, (Nat.sub_le _ _).trans_lt i.isLt⟩
    rw [Finset.sum_eq_single t]
    · have h : i.val = j.val + t.val := by dsimp [t]; omega
      rw [ite_eq_left h, mul_one]
    · intro q _ hq
      have h : i.val ≠ j.val + q.val := by
        intro h
        apply hq
        apply Fin.ext
        dsimp [t]
        omega
      rw [ite_eq_right h, mul_zero]
    · simp
  · rw [ite_eq_right hij]
    symm
    refine Finset.sum_eq_zero fun q _ => ?_
    have h : i.val ≠ j.val + q.val := by omega
    rw [ite_eq_right h, mul_zero]

private theorem toeplitz_grid_action (a : ℕ → K) (ha : a 0 = 1) (v : Vec) :
    Shields.toeplitzLower a (d + 1) *ᵥ v =
      v + ∑ q : Fin d, a (q.val + 1) • (ordinaryStrideShift K (d + 1) (q.val + 1) *ᵥ v) := by
  rw [toeplitz_shift_sum, Fin.sum_univ_succ]
  simp only [Fin.val_zero, ha, grid_shift_zero, one_smul, Matrix.add_mulVec,
    Matrix.one_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, Fin.val_succ]

private theorem lower_mulVec_prefix {A : Mat} (hA : A.IsLowerTriangular)
    {x y : Vec} {cut : ℕ} (hxy : ∀ j, j.val < cut → x j = y j)
    (i : Fin (d + 1)) (hi : i.val < cut) : (A *ᵥ x) i = (A *ᵥ y) i := by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j.val < cut
  · rw [hxy j hj]
  · have h : i < j := by change i.val < j.val; omega
    simp only [hA h, zero_mul]

private theorem stride_no_prefix {lo cut p q : ℕ} (hq : p ≤ q) (hcut : cut ≤ lo + p)
    {v : Vec} (hv : ∀ j, j.val < lo → v j = 0)
    (i : Fin (d + 1)) (hi : i.val < cut) :
    (ordinaryStrideShift K (d + 1) q *ᵥ v) i = 0 := by
  simp only [Matrix.mulVec, dotProduct, ordinaryStrideShift, Matrix.of_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h : i.val = j.val + q
  · rw [hv j (by omega), mul_zero]
  · rw [ite_eq_right h, zero_mul]

/-- Changing the full block by a relative grid Toeplitz unit preserves the exact
reference response through the current native band, including its zero earlier
prefix. Later shifted inputs must have zero reference output through the band;
the result proves the cancellation for the entire conjugation, not only for its
right multiplier. -/
theorem regular_grid_stencil (U : Matˣ) (a : ℕ → K) (Q : Mat) (v : Vec)
    {p lo cut : ℕ} (hcut : cut ≤ lo + p)
    (hU : (U : Mat) = Shields.toeplitzLower a (d + 1)) (ha : a 0 = 1)
    (hgrid : ∀ q, 0 < q → a q ≠ 0 → p ∣ q)
    (hbefore : ∀ j, j.val < lo → (Q *ᵥ v) j = 0)
    (hlater : ∀ q, 0 < q → p ∣ q → ∀ i : Fin (d + 1), i.val < cut →
      (Q *ᵥ (ordinaryStrideShift K (d + 1) q *ᵥ v)) i = 0) :
    ∀ i : Fin (d + 1), i.val < cut → (normalizedInverse U Q *ᵥ v) i = (Q *ᵥ v) i := by
  have hUlow : (U : Mat).IsLowerTriangular := by
    intro i j hij
    rw [hU, Shields.toeplitzLower_apply, ite_eq_right (not_le.mpr (show i.val < j.val from hij))]
  have hUinv : (↑U⁻¹ : Mat).IsLowerTriangular := by
    let := U.invertible
    rw [Matrix.coe_units_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular hUlow
  have hin (i : Fin (d + 1)) (hi : i.val < cut) :
      (Q *ᵥ ((U : Mat) *ᵥ v)) i = (Q *ᵥ v) i := by
    rw [hU, toeplitz_grid_action a ha, Matrix.mulVec_add, Matrix.mulVec_sum]
    simp only [Pi.add_apply, Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply]
    have hzero (q : Fin d) :
        a (q.val + 1) • (Q *ᵥ (ordinaryStrideShift K (d + 1) (q.val + 1) *ᵥ v)) i = 0 := by
      by_cases hq : a (q.val + 1) = 0
      · rw [hq, zero_smul]
      · rw [hlater _ (by omega) (hgrid _ (by omega) hq) i hi, smul_zero]
    simp only [hzero, Finset.sum_const_zero, add_zero]
  have hout (i : Fin (d + 1)) (hi : i.val < cut) :
      ((U : Mat) *ᵥ (Q *ᵥ v)) i = (Q *ᵥ v) i := by
    rw [hU, toeplitz_grid_action a ha]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    have hzero (q : Fin d) :
        a (q.val + 1) •
          (ordinaryStrideShift K (d + 1) (q.val + 1) *ᵥ (Q *ᵥ v)) i = 0 := by
      by_cases hq : a (q.val + 1) = 0
      · rw [hq, zero_smul]
      · have hdiv := hgrid _ (by omega) hq
        have hle : p ≤ q.val + 1 := Nat.le_of_dvd (by omega) hdiv
        rw [stride_no_prefix hle hcut hbefore i hi, smul_zero]
    simp only [hzero, Finset.sum_const_zero, add_zero]
  intro i hi
  calc
    _ = ((↑U⁻¹ : Mat) *ᵥ (Q *ᵥ ((U : Mat) *ᵥ v))) i := by
      simp only [normalizedInverse, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = ((↑U⁻¹ : Mat) *ᵥ ((U : Mat) *ᵥ (Q *ᵥ v))) i :=
      lower_mulVec_prefix hUinv (fun j hj => (hin j hj).trans (hout j hj).symm) i hi
    _ = _ := by rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

/-- The relative-grid stencil for an actual closed child block. The raw
inverse is taken on both complete retained flag lists, including the terminal
input and least output of the child. The two incoming gauges may differ on
every later grid coefficient. -/
theorem regular_high_stencil_of_full_child {J : Type*} [Fintype J] [DecidableEq J]
    (H : Mat) (rows cols : (J ⊕ Unit) ↪ Fin (d + 1))
    (Gref G U : Matˣ) (hG : G = Gref * U) (a : ℕ → K) (v : Vec)
    {p lo cut : ℕ} (hcut : cut ≤ lo + p)
    (hU : (U : Mat) = Shields.toeplitzLower a (d + 1)) (ha : a 0 = 1)
    (hgrid : ∀ q, 0 < q → a q ≠ 0 → p ∣ q) :
    let P := embeddedNegativeInverse rows cols (H.submatrix rows cols)⁻¹
    let Qref := normalizedInverse Gref P
    (∀ j, j.val < lo → (Qref *ᵥ v) j = 0) →
    (∀ q, 0 < q → p ∣ q → ∀ i : Fin (d + 1), i.val < cut →
      (Qref *ᵥ (ordinaryStrideShift K (d + 1) q *ᵥ v)) i = 0) →
    ∀ i : Fin (d + 1), i.val < cut →
      (normalizedInverse G P *ᵥ v) i = (Qref *ᵥ v) i := by
  intro P Qref hbefore hlater
  have he : normalizedInverse G P = normalizedInverse U Qref := by
    rw [hG]
    simp only [Qref, normalizedInverse, mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
  rw [he]
  exact regular_grid_stencil U a Qref v hcut hU ha hgrid hbefore hlater

end GridStencil

/-- Assemble the regular high stencil inside the full physical response.
The two actual square cuts provide the only ambient support used. Later
compensators and unknown exterior prefixes are not part of the child solve. -/
theorem projected_complete_regular_high_stencil {K I J : Type*} [Field K] [Fintype I]
    [Fintype J] [DecidableEq J] {N start d p lo cut : ℕ} (hw : start + (d + 1) ≤ N)
    (rows cols : I ↪ Fin N) (B : Matrix I I K)
    (Hchild : Matrix (Fin (d + 1)) (Fin (d + 1)) K)
    (childRows childCols : (J ⊕ Unit) ↪ Fin (d + 1))
    (G : (Matrix (Fin N) (Fin N) K)ˣ)
    (hG : (G : Matrix (Fin N) (Fin N) K).IsLowerTriangular)
    (Gref U : (Matrix (Fin (d + 1)) (Fin (d + 1)) K)ˣ)
    (hrelative : regularWindowGauge hw G hG = Gref * U)
    (v : Fin N → K) (hinput : ∀ j, j.val < start → v j = 0)
    (a : ℕ → K) (hcut : cut ≤ lo + p)
    (hU : (U : Matrix (Fin (d + 1)) (Fin (d + 1)) K) = Shields.toeplitzLower a (d + 1))
    (ha : a 0 = 1) (hgrid : ∀ q, 0 < q → a q ≠ 0 → p ∣ q) :
    let P := embeddedNegativeInverse rows cols B
    let Pchild := embeddedNegativeInverse childRows childCols
      (Hchild.submatrix childRows childCols)⁻¹
    let Qref := normalizedInverse Gref Pchild
    let localInput := v ∘ strideWindow hw
    HasPhysicalInverseCut P start →
    HasPhysicalInverseCut P (start + (d + 1)) →
    P.submatrix (strideWindow hw) (strideWindow hw) = Pchild →
    (∀ j, j.val < lo → (Qref *ᵥ localInput) j = 0) →
    (∀ q, 0 < q → p ∣ q → ∀ i : Fin (d + 1), i.val < cut →
      (Qref *ᵥ (ordinaryStrideShift K (d + 1) q *ᵥ localInput)) i = 0) →
    (∀ i : Fin N, i.val < start → (normalizedInverse G P *ᵥ v) i = 0) ∧
      (∀ i : Fin (d + 1), i.val < cut →
        (normalizedInverse G P *ᵥ v) (strideWindow hw i) = (Qref *ᵥ localInput) i) := by
  intro P Pchild Qref localInput hbefore hafter hblock hzero hlater
  have hQpre := normalized_physical_cut G hG P hbefore
  have hQpost := normalized_physical_cut G hG P hafter
  constructor
  · intro i hi
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j.val < start
    · rw [hinput j hj, mul_zero]
    · rw [hQpre i j hi (le_of_not_gt hj), zero_mul]
  · intro i hi
    rw [regular_window_spectator_action hw _ hQpost v hinput,
      normalized_regular_window hw G P hG hbefore hafter, hblock]
    exact regular_high_stencil_of_full_child Hchild childRows childCols Gref
      (regularWindowGauge hw G hG) U hrelative a localInput hcut hU ha hgrid hzero hlater i hi

end SkewRestorationBash
