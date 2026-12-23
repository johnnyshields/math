/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.MixedUnitBirth
import SkewRestorationBash.CapBlockProduct
import SkewRestorationBash.SourceCutBlocks
import SkewRestorationBash.Exit.CapDetBridge
import SkewRestorationBash.Exit.BalancedCapMultiplicity
import SkewRestorationBash.Exit.UpperCapBridge
import Batteries.Tactic.OpenPrivate

/-!
# The cap totals of the scalar-unit starts of a mate and of its source

The scalar-unit counterpart of `hr_of_cap_products`.  For connected diagrams `F`, `H` of equal cell
function and equal span, with a genuine square cut before `w + 1` in each and in its half-turn, the
number of scalar-unit starts in the cap window `[1, w]`, summed over the two readings, is the same
for `H` and for `F` (`unit_cap_count_sum_eq`).  It is the hypothesis `hr` of
`mixed_unit_excluded_of_data`.

The steps, and what each uses:

1. **The unit valuation of a cap.**  The coherent determinant of the actual cap of a diagram below
   a square cut, with the unit `h₀` kept as an independent letter, is a principal minor of the
   Jacobi--Trudi matrix of its profile on the indices below the cut (`cap_raw_det_minor`, for any
   raw sequence).  That minor is block triangular for the interior blocks, so its valuation at the
   coherent unit is the number of blocks below the cut whose determinant is the pivot `h₀`, that is,
   of the isolated scalar units (`unit_minor_valuation_blocks`); these are counted by the unit
   starts below the cut (`unit_blocks_below_card`).  Together: `cap_unit_valuation`.
2. **The paired product with the unit independent.**  The paired cap product of the mate and the
   source is an equality in the polynomial ring with the unit fixed to one (`ofCut_cap_product_eq`);
   the four coherent determinants are homogeneous of the ranks of the caps, and the paired rank sum
   is the same for both (`true_cap_pair_of_cuts`, with the ranks of the caps read off their slots by
   `cap_rank_eq_card` and `rotate_cap_rank_eq`).  Fixing the unit is injective on the homogeneous
   polynomials of one degree (`biasFixUnit_injective_homogeneous`, through the scaling of all
   letters by the inverse of the first), so the equality holds with the unit independent.
3. **The count.**  Applying the unit valuation to both sides of that equality gives
   `unit_cap_count_sum_eq`.

`open private` reaches the block valuation of `MixedCoefficientBirth` and the start formula of
`MixedUnitStarts`, which are private there; no declaration of those modules changes.

Sorry-free.
-/

open private coherent_actual_block_valuation unitBirthRaw actual_birth_block_det_raw
  actual_birth_block_eq_iff from SkewRestorationBash.MixedCoefficientBirth
open private actual_birth_start_cast from SkewRestorationBash.MixedUnitStarts

open scoped Matrix
open MvPolynomial

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.CapRecognition (WeakCap)
open SkewCoframeRigidity.Coframe (CohField CohRing)

attribute [local instance] Classical.propDecidable

section HomInj

variable {w : ℕ}

/-- The scaling of all variables by the inverse of the first, into the fraction field. -/
noncomputable def unitScale (w : ℕ) :
    MvPolynomial (Fin (w + 1)) ℤ →+*
      FractionRing (MvPolynomial (Fin (w + 1)) ℤ) :=
  eval₂Hom (algebraMap ℤ _) fun i =>
    algebraMap (MvPolynomial (Fin (w + 1)) ℤ) (FractionRing (MvPolynomial (Fin (w + 1)) ℤ))
      (X i) /
    algebraMap (MvPolynomial (Fin (w + 1)) ℤ) (FractionRing (MvPolynomial (Fin (w + 1)) ℤ))
      (X 0)

theorem unitScale_homogeneous {d : ℕ} {P : MvPolynomial (Fin (w + 1)) ℤ}
    (hP : P.IsHomogeneous d) :
    algebraMap (MvPolynomial (Fin (w + 1)) ℤ) (FractionRing (MvPolynomial (Fin (w + 1)) ℤ)) P =
      algebraMap (MvPolynomial (Fin (w + 1)) ℤ) (FractionRing (MvPolynomial (Fin (w + 1)) ℤ))
        (X 0) ^ d * unitScale w P := by
  classical
  set F := FractionRing (MvPolynomial (Fin (w + 1)) ℤ)
  set e := algebraMap (MvPolynomial (Fin (w + 1)) ℤ) F with he
  have hx0 : e (X 0) ≠ 0 := by
    intro h
    exact X_ne_zero (0 : Fin (w + 1)) ((IsFractionRing.injective _ F) (h.trans (map_zero e).symm))
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : m.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact hP (mem_support_iff.mp hm)
  have hsum : ∑ i ∈ m.support, m i = d := by
    rw [← hdeg]; rfl
  simp only [monomial_eq, map_mul, unitScale, eval₂Hom_C, Finsupp.prod, map_prod, map_pow,
    Finset.prod_div_distrib, div_pow, Finset.prod_pow_eq_pow_sum, eval₂Hom_X', map_pow,
    hsum]
  have hc : e (C (P.coeff m)) = algebraMap ℤ F (P.coeff m) :=
    congrArg (fun f : ℤ →+* F => f (P.coeff m)) (RingHom.ext_int (e.comp C) (algebraMap ℤ F))
  rw [hc]
  have hx0d : e (X 0) ^ d ≠ 0 := pow_ne_zero _ hx0
  rw [← he]
  field_simp
  ring

/-- The scaling factors through the fixed-unit specialization. -/
theorem unitScale_eq_comp (w : ℕ) :
    ∃ ι : MvPolynomial ℕ+ ℤ →+* FractionRing (MvPolynomial (Fin (w + 1)) ℤ),
      unitScale w = ι.comp (biasFixUnit w) := by
  classical
  set F := FractionRing (MvPolynomial (Fin (w + 1)) ℤ)
  set e := algebraMap (MvPolynomial (Fin (w + 1)) ℤ) F with he
  have hx0 : e (X 0) ≠ 0 := by
    intro h
    exact X_ne_zero (0 : Fin (w + 1)) ((IsFractionRing.injective _ F) (h.trans (map_zero e).symm))
  refine ⟨eval₂Hom (algebraMap ℤ F)
    (fun j : ℕ+ => if hj : (j : ℕ) < w + 1 then e (X ⟨j, hj⟩) / e (X 0) else 0), ?_⟩
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [unitScale, biasFixUnit]
  · intro i
    by_cases hi : 0 < (i : ℕ)
    · have hb : biasFixUnit w (X i) = X ⟨(i : ℕ), hi⟩ := by
        simp only [biasFixUnit, eval₂Hom_X', dite_eq_left hi]
      rw [RingHom.comp_apply, hb]
      simp only [unitScale, eval₂Hom_X']
      let j : ℕ+ := ⟨(i : ℕ), hi⟩
      have hj : (eval₂Hom (algebraMap ℤ F)
          (fun j : ℕ+ => if hj : (j : ℕ) < w + 1 then e (X ⟨j, hj⟩) / e (X 0) else 0)) (X j) =
          e (X i) / e (X 0) := by
        rw [eval₂Hom_X']
        have hlt : ((j : ℕ+) : ℕ) < w + 1 := i.isLt
        simp only [hlt, dite_true]
        rfl
      exact hj.symm
    · have hi0 : (i : ℕ) = 0 := by omega
      have : i = 0 := Fin.ext hi0
      subst this
      have hb : biasFixUnit w (X 0) = 1 := by
        simp only [biasFixUnit, eval₂Hom_X']
        simp
      rw [RingHom.comp_apply, hb, map_one]
      simp only [unitScale, eval₂Hom_X']
      rw [div_self hx0]

/-- **Fixing the unit is injective on the homogeneous polynomials of one degree.** -/
theorem biasFixUnit_injective_homogeneous {w d : ℕ} {P Q : MvPolynomial (Fin (w + 1)) ℤ}
    (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d)
    (h : biasFixUnit w P = biasFixUnit w Q) : P = Q := by
  classical
  obtain ⟨ι, hι⟩ := unitScale_eq_comp w
  have h1 := unitScale_homogeneous hP
  have h2 := unitScale_homogeneous hQ
  have hs : unitScale w P = unitScale w Q := by rw [hι]; simp only [RingHom.comp_apply, h]
  rw [hs] at h1
  have hx0 : algebraMap (MvPolynomial (Fin (w + 1)) ℤ) (FractionRing (MvPolynomial (Fin (w + 1)) ℤ))
      (X 0) ^ d * unitScale w Q =
      algebraMap (MvPolynomial (Fin (w + 1)) ℤ) (FractionRing (MvPolynomial (Fin (w + 1)) ℤ)) Q :=
    h2.symm
  exact IsFractionRing.injective _ _ (h1.trans hx0)

end HomInj


section CapSide

open SkewCoframeRigidity.Coframe (rowPos colPos rowPos_cast colPos_cast rowPos_strictAnti
  rowPos_sub_colPos)

local notation "nativeBeta" D => profileBetaDiagram (Sigma.snd (cellProfile D))

/-- **The determinant of an actual cap board for a raw sequence is a principal minor of the profile
matrix.** -/
theorem cap_raw_det_minor {R : Type*} [CommRing R] (raw : ℤ → R) {D : Diagram} {w : ℕ}
    (A : OneTailActualCap D w)
    (C : OrdinaryGapBoard (physicalRawMatrix (w + 1))) (hrows : C.rows = A.rows)
    (hcols : C.cols = A.cols) :
    (Matrix.of fun a b : Fin C.rank =>
        raw (((C.rowEmb a).val : ℤ) - ((C.colEmb b).val : ℤ))).det =
      ((Matrix.of fun j k : Fin (cellProfile D).1 =>
          raw ((cellProfile D).2.xi j.succ - (cellProfile D).2.zeta k.castSucc)).submatrix
        (Subtype.val : (Finset.univ.filter fun i : Fin (cellProfile D).1 =>
            rowPos (nativeBeta D) i < w + 1) → Fin (cellProfile D).1)
        (Subtype.val : (Finset.univ.filter fun i : Fin (cellProfile D).1 =>
            rowPos (nativeBeta D) i < w + 1) → Fin (cellProfile D).1)).det := by
  classical
  set T : Finset (Fin (cellProfile D).1) := Finset.univ.filter fun i : Fin (cellProfile D).1 =>
    rowPos (nativeBeta D) i < w + 1 with hT
  have hmemR : ∀ a, C.rowEmb a ∈ A.rows := fun a => by
    rw [← hrows]; exact (C.rowIso a).property
  have hmemC : ∀ a, C.colEmb a ∈ A.cols := fun a => by
    rw [← hcols]; exact (C.colIso a).property
  let s : Fin C.rank → MarkedCapSeat D w := fun a => A.rowEquiv.symm ⟨C.rowEmb a, hmemR a⟩
  let t : Fin C.rank → MarkedCapSeat D w := fun a => A.colEquiv.symm ⟨C.colEmb a, hmemC a⟩
  have hs : ∀ a, rowPos (nativeBeta D) (s a).val = (C.rowEmb a).val := fun a => by
    have h := A.row_position (s a)
    simp only [s, Equiv.apply_symm_apply] at h
    exact h.symm
  have ht : ∀ a, colPos (nativeBeta D) (t a).val = (C.colEmb a).val := fun a => by
    have h := A.col_position (t a)
    simp only [t, Equiv.apply_symm_apply] at h
    exact h.symm
  -- both lists are strictly decreasing in the profile index
  have hgs : StrictAnti (fun a => (s a).val) := by
    intro a b hab
    change (s b).val < (s a).val
    by_contra hle
    push Not at hle
    have h1 := (rowPos_strictAnti (nativeBeta D)).antitone hle
    have h2 : (C.rowEmb a).val < (C.rowEmb b).val := C.rowEmb_strictMono hab
    rw [hs, hs] at h1
    omega
  have hgt : StrictAnti (fun a => (t a).val) := by
    intro a b hab
    change (t b).val < (t a).val
    by_contra hle
    push Not at hle
    have h1 := (colPos_strictAnti (nativeBeta D)).antitone hle
    have h2 : (C.colEmb a).val < (C.colEmb b).val := C.colEmb_strictMono hab
    rw [ht, ht] at h1
    omega
  have hTcard : T.card = C.rank := by
    have h1 : T.card = Fintype.card (MarkedCapSeat D w) := by
      rw [Fintype.card_subtype]
    have h2 : Fintype.card (MarkedCapSeat D w) = A.rows.card := by
      rw [← Fintype.card_coe A.rows]
      exact Fintype.card_congr A.rowEquiv
    rw [h1, h2, ← hrows]
  have hsT : ∀ a, (s a).val ∈ T := fun a => by
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (s a).property
  have htT : ∀ a, (t a).val ∈ T := fun a => by
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (t a).property
  -- the two lists coincide
  have hst : ∀ a, (s a).val = (t a).val := by
    have e1 := Finset.orderEmbOfFin_unique hTcard (f := fun a => (s (Fin.rev a)).val)
      (fun a => hsT _) (by
        intro a b hab
        exact hgs (Fin.rev_lt_rev.mpr hab))
    have e2 := Finset.orderEmbOfFin_unique hTcard (f := fun a => (t (Fin.rev a)).val)
      (fun a => htT _) (by
        intro a b hab
        exact hgt (Fin.rev_lt_rev.mpr hab))
    intro a
    have := congrFun (e1.trans e2.symm) (Fin.rev a)
    simpa using this
  -- the determinant
  have hent : ∀ a b, ((C.rowEmb a).val : ℤ) - (C.colEmb b).val =
      (cellProfile D).2.xi (s a).val.succ - (cellProfile D).2.zeta (s b).val.castSucc := by
    intro a b
    have h := rowPos_sub_colPos (nativeBeta D) (s a).val (s b).val
    have hb : colPos (nativeBeta D) (s b).val = (C.colEmb b).val := by
      rw [hst b]; exact ht b
    rw [hs a, hb] at h
    exact h
  have hmat : (Matrix.of fun a b : Fin C.rank =>
      raw (((C.rowEmb a).val : ℤ) - ((C.colEmb b).val : ℤ))) =
      (Matrix.of fun j k : Fin (cellProfile D).1 =>
          raw ((cellProfile D).2.xi j.succ - (cellProfile D).2.zeta k.castSucc)).submatrix
        (fun a => (s a).val) (fun a => (s a).val) := by
    apply Matrix.ext
    intro a b
    exact congrArg raw (hent a b)
  have hinj : Function.Injective (fun a => (s a).val) := hgs.injective
  have hrange : Set.range (fun a => (s a).val) = ↑T := by
    have hsub : Finset.univ.image (fun a => (s a).val) ⊆ T := fun x hx => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
      exact hsT a
    have hcard : (Finset.univ.image (fun a => (s a).val)).card = T.card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hTcard]
    have := Finset.eq_of_subset_of_card_le hsub (by rw [hcard])
    ext x
    constructor
    · rintro ⟨a, rfl⟩; exact hsT a
    · intro hx
      have : x ∈ Finset.univ.image (fun a => (s a).val) := by rw [← this] at hx; exact hx
      obtain ⟨a, -, ha⟩ := Finset.mem_image.mp this
      exact ⟨a, ha⟩
  rw [hmat]
  exact det_submatrix_range _ T _ hinj hrange

end CapSide


section Blocks

open CornerGluing SkewCornerDescent.Matrix

/-- The matrix of a raw sequence on the indices of a profile is block upper triangular for the
interior blocks, whenever the raw sequence vanishes at negative arguments. -/
theorem raw_interior_blockTriangular {R : Type*} [CommRing R] {n : ℕ} (P : CornerGluing.Profile n)
    (raw : ℤ → R) (hraw : ∀ z : ℤ, z < 0 → raw z = 0) :
    (Matrix.of fun i j : Fin n => raw (P.xi i.succ - P.zeta j.castSucc)).BlockTriangular
      (interiorBlock P) := by
  intro i j hij
  obtain ⟨k, hk, hjk, hki⟩ := exists_interiorCut_of_block_lt P i j hij
  have hb := (Finset.mem_filter.mp hk).2.2
  have hr := P.xi_strictAnti.antitone (show k.succ ≤ i.succ by
    change k.val + 1 ≤ i.val + 1
    have h := Fin.le_def.mp hki
    omega)
  have hc := P.zeta_strictAnti.antitone
    (show j.castSucc ≤ (previousIndex k).castSucc by
      change j.val ≤ k.val - 1
      have h := Fin.lt_def.mp hjk
      omega)
  change raw (P.xi i.succ - P.zeta j.castSucc) = 0
  apply hraw
  omega


/-- **The unit valuation of a principal minor below a square cut: the diagonal part.**  The
valuation of the determinant of the principal minor on the indices below the cut is the number of
the blocks below the cut that are isolated scalar units. -/
theorem unit_minor_valuation_blocks {n : ℕ} (P : CornerGluing.Profile n) {L : ℤ}
    (hcut : ∀ k : Fin n, P.xi k.succ < L ↔ P.zeta k.castSucc < L) :
    coherentUnitValuation (algebraMap CohRing CohField
      ((Matrix.of fun j k : Fin n => unitBirthRaw (P.xi j.succ - P.zeta k.castSucc)).submatrix
        (Subtype.val : {k : Fin n // P.xi k.succ < L} → Fin n) Subtype.val).det) =
    WithZero.exp (-((((Finset.univ.filter fun k : Fin n => P.xi k.succ < L).image
        (interiorBlock P)).filter fun a => ∃ i : Fin n, interiorBlock P i = a ∧
          coherentUnitBirthBlock P ((actualBirthPlacement P).block i)).card : ℤ)) := by
  classical
  set M : Matrix (Fin n) (Fin n) CohRing :=
    Matrix.of fun j k : Fin n => unitBirthRaw (P.xi j.succ - P.zeta k.castSucc) with hM
  set S : Finset (Fin n) := Finset.univ.filter fun k : Fin n => P.xi k.succ < L with hS
  have hbt0 : M.BlockTriangular (interiorBlock P) :=
    raw_interior_blockTriangular P unitBirthRaw (fun z hz => by simp [unitBirthRaw, hz])
  have hbt := hbt0.submatrix
    (f := (Subtype.val : {k : Fin n // P.xi k.succ < L} → Fin n))
  have hSsame : ∀ i j : Fin n, interiorBlock P i = interiorBlock P j → j ∈ S → i ∈ S := by
    intro i j hij hj
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [hcut] at hj ⊢
    exact (same_block_same_side P L hcut hij).mpr hj
  have himg : (Finset.univ : Finset {k : Fin n // P.xi k.succ < L}).image
      ((interiorBlock P) ∘ Subtype.val) = S.image (interiorBlock P) := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, hS,
      Finset.mem_filter]
    constructor
    · rintro ⟨⟨k, hk⟩, rfl⟩
      exact ⟨k, hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, hk⟩, rfl⟩
  have key := coframe_prefix_det_order (algebraMap CohRing CohField) coherentUnitValuation
    (M.submatrix (Subtype.val : {k : Fin n // P.xi k.succ < L} → Fin n) Subtype.val)
    ((interiorBlock P) ∘ Subtype.val)
    (fun a => ∃ i : Fin n, interiorBlock P i = a ∧
      coherentUnitBirthBlock P ((actualBirthPlacement P).block i)) hbt ?_
  · rw [key, himg]
  · intro a ha
    rw [himg] at ha
    obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp ha
    let e : {s : {k : Fin n // P.xi k.succ < L} // interiorBlock P s.val = interiorBlock P j} ≃
        {i : Fin n // interiorBlock P i = interiorBlock P j} :=
      { toFun := fun s => ⟨s.1.1, s.2⟩
        invFun := fun i => ⟨⟨i.1, by
          have := hSsame i.1 j i.2 hjS
          simpa [hS] using this⟩, i.2⟩
        left_inv := fun s => rfl
        right_inv := fun i => rfl }
    have hdet : ((M.submatrix (Subtype.val : {k : Fin n // P.xi k.succ < L} → Fin n)
        Subtype.val).toSquareBlock ((interiorBlock P) ∘ Subtype.val) (interiorBlock P j)).det =
        (M.toSquareBlock (interiorBlock P) (interiorBlock P j)).det := by
      have := Matrix.det_submatrix_equiv_self e
        (M.toSquareBlock (interiorBlock P) (interiorBlock P j))
      rw [← this]
      rfl
    rw [hdet, ← actual_birth_block_det_raw P j unitBirthRaw]
    have hv := coherent_actual_block_valuation P ((actualBirthPlacement P).block j)
    rw [hv]
    have hiff : coherentUnitBirthBlock P ((actualBirthPlacement P).block j) ↔
        ∃ i : Fin n, interiorBlock P i = interiorBlock P j ∧
          coherentUnitBirthBlock P ((actualBirthPlacement P).block i) := by
      constructor
      · intro hu
        exact ⟨j, rfl, hu⟩
      · rintro ⟨i, hi, hu⟩
        have := (actual_birth_block_eq_iff P i j).mpr hi
        rwa [this] at hu
    congr 2
    exact if_congr hiff rfl rfl

/-- **The isolated scalar-unit blocks below a square cut are counted by the unit starts below
it.** -/
theorem unit_blocks_below_card {n : ℕ} (P : CornerGluing.Profile n) {L : ℤ}
    (hcut : ∀ k : Fin n, P.xi k.succ < L ↔ P.zeta k.castSucc < L) :
    (((Finset.univ.filter fun k : Fin n => P.xi k.succ < L).image (interiorBlock P)).filter
        fun a => ∃ i : Fin n, interiorBlock P i = a ∧
          coherentUnitBirthBlock P ((actualBirthPlacement P).block i)).card =
      ((coframeBirthStartSet (actualBirthPlacement P) (coherentUnitBirthBlock P)).sort.filter
        (fun x => decide (x < L))).length := by
  classical
  set U : Finset (Fin n) := Finset.univ.filter fun b => coherentUnitBirthBlock P b with hU
  have hstart : ∀ b : Fin n, (((actualBirthPlacement P).start b : ℕ) : ℤ) =
      P.zeta b.rev.castSucc := fun b => actual_birth_start_cast P b
  have hinj : Function.Injective
      (fun b : Fin n => (((actualBirthPlacement P).start b : ℕ) : ℤ)) := by
    intro b d h
    simp only [hstart] at h
    have h1 := Fin.castSucc_injective _ (P.zeta_strictAnti.injective h)
    exact Fin.rev_injective h1
  have hlast : ∀ i : Fin n, interiorBlock P (interiorBlockLast P i) = interiorBlock P i :=
    fun i => (mem_interiorBlockFiber P i _).mp (interiorBlockLast_mem P i)
  -- the sorted list is counted by the finset
  have h1 : ((coframeBirthStartSet (actualBirthPlacement P) (coherentUnitBirthBlock P)).sort.filter
      (fun x => decide (x < L))).length =
      ((U.image fun b => (((actualBirthPlacement P).start b : ℕ) : ℤ)).filter (· < L)).card := by
    have hnd : ((coframeBirthStartSet (actualBirthPlacement P)
        (coherentUnitBirthBlock P)).sort.filter (fun x => decide (x < L))).Nodup :=
      (Finset.sort_nodup _ _).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext x
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_sort, decide_eq_true_eq,
      Finset.mem_filter, coframeBirthStartSet, hU]
  rw [h1]
  conv_rhs => rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
  symm
  refine Finset.card_bij (fun b _ => interiorBlock P b.rev) ?_ ?_ ?_
  · intro b hb
    simp only [hU, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    obtain ⟨hu, hl⟩ := hb
    rw [hstart] at hl
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨⟨b.rev, (hcut _).mpr hl, rfl⟩, b.rev, rfl, ?_⟩
    have := hu.1
    rw [this]
    exact hu
  · intro b hb d hd he
    simp only [hU, Finset.mem_filter, Finset.mem_univ, true_and] at hb hd
    have := interior_empty_row_isolated P b.rev hb.1.2 d.rev he.symm
    exact Fin.rev_injective this.symm
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at ha
    obtain ⟨⟨k, hk, rfl⟩, i', hi', hu'⟩ := ha
    refine ⟨(interiorBlockLast P i').rev, ?_, ?_⟩
    · simp only [hU, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hu', ?_⟩
      rw [hstart, Fin.rev_rev]
      have h2 := (same_block_same_side P L hcut (i := k) (j := interiorBlockLast P i')
        (hi'.symm.trans (hlast i').symm)).mp ((hcut k).mp hk)
      exact h2
    · rw [Fin.rev_rev, hlast, hi']


end Blocks

section Cap

open CornerGluing SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (rowPos colPos rowPos_cast colPos_cast)

local notation "nativeBeta" D => profileBetaDiagram (Sigma.snd (cellProfile D))

/-- The inclusion of the polynomial ring of an actual cap into the coherent ring: the letter `h_k`
of the cap is the coherent letter of the same index, and `h_0` is the independent unit. -/
noncomputable def cohEmbed (w : ℕ) : MvPolynomial (Fin (w + 1)) ℤ →+* CohRing :=
  eval₂Hom (Int.castRingHom CohRing) fun i => MvPolynomial.X i.val

/-- The coherent determinant of the actual cap of `G` below a square cut. -/
noncomputable def capCoherentDet (G : SkewGluing.Diagram) (w : ℕ)
    (hc : HasPhysicalSquareCutBefore G (w + 1)) : MvPolynomial (Fin (w + 1)) ℤ :=
  ((((OneTailActualCap.ofCut G w hc).physicalBoard).mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).toBias.coherentDet)

theorem cohEmbed_coherentDet {w n : ℕ} (B : BiasBoard w n) :
    cohEmbed w B.coherentDet =
      (Matrix.of fun a b : Fin n =>
        unitBirthRaw (((B.rows a : ℕ) : ℤ) - ((B.cols b : ℕ) : ℤ))).det := by
  rw [BiasBoard.coherentDet, RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  by_cases h : B.cols j ≤ B.rows i
  · have h' : (B.cols j : ℕ) ≤ B.rows i := Fin.le_def.mp h
    rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]
    have hz : ¬ (((B.rows i : ℕ) : ℤ) - ((B.cols j : ℕ) : ℤ) < 0) := by omega
    simp only [unitBirthRaw, hz, ite_false, cohEmbed, eval₂Hom_X']
    congr 1
    omega
  · have h' : ¬ (B.cols j : ℕ) ≤ B.rows i := fun he => h (Fin.le_def.mpr he)
    rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)]
    have hz : (((B.rows i : ℕ) : ℤ) - ((B.cols j : ℕ) : ℤ) < 0) := by omega
    simp [unitBirthRaw, hz]

theorem cap_rows_filter_eq (D : SkewGluing.Diagram) (w : ℕ) :
    (Finset.univ.filter fun i : Fin (cellProfile D).1 => rowPos (nativeBeta D) i < w + 1) =
      Finset.univ.filter fun i : Fin (cellProfile D).1 =>
        (cornerOfDiagram D).xi i.succ < ((w + 1 : ℕ) : ℤ) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h := rowPos_cast (nativeBeta D) i
  have h' : (rowPos (nativeBeta D) i : ℤ) = (cellProfile D).2.xi i.succ := by
    rw [h]
    change (cellProfile D).2.xi i.succ - (cellProfile D).2.zeta (Fin.last _) = _
    rw [(cellProfile D).2.zeta_last]; ring
  change rowPos (nativeBeta D) i < w + 1 ↔ (cellProfile D).2.xi i.succ < ((w + 1 : ℕ) : ℤ)
  omega

theorem cap_cohEmbed_det_minor {D : SkewGluing.Diagram} {w : ℕ} (A : OneTailActualCap D w)
    (C : OrdinaryGapBoard (physicalRawMatrix (w + 1))) (hrows : C.rows = A.rows)
    (hcols : C.cols = A.cols) :
    cohEmbed w C.toBias.coherentDet =
      ((Matrix.of fun j k : Fin (cellProfile D).1 =>
          unitBirthRaw ((cellProfile D).2.xi j.succ - (cellProfile D).2.zeta k.castSucc)).submatrix
        (Subtype.val : (Finset.univ.filter fun i : Fin (cellProfile D).1 =>
            rowPos (nativeBeta D) i < w + 1) → Fin (cellProfile D).1)
        (Subtype.val : (Finset.univ.filter fun i : Fin (cellProfile D).1 =>
            rowPos (nativeBeta D) i < w + 1) → Fin (cellProfile D).1)).det := by
  rw [cohEmbed_coherentDet]
  exact cap_raw_det_minor unitBirthRaw A C hrows hcols

/-- **The unit valuation of the coherent determinant of an actual cap is the number of scalar-unit
starts in the cap window.** -/
theorem cap_unit_valuation (G : SkewGluing.Diagram) (w : ℕ)
    (hc : HasPhysicalSquareCutBefore G (w + 1)) :
    coherentUnitValuation (algebraMap CohRing CohField (cohEmbed w (capCoherentDet G w hc))) =
      WithZero.exp (-(unitCapLen w (mixedUnitStarts G) : ℤ)) := by
  classical
  unfold capCoherentDet
  rw [cap_cohEmbed_det_minor (OneTailActualCap.ofCut G w hc) _ rfl rfl]
  have hcutP := physical_cut_xi_zeta hc
  set P := cornerOfDiagram G with hP
  have hv := unit_minor_valuation_blocks P (L := ((w + 1 : ℕ) : ℤ)) hcutP
  rw [unit_blocks_below_card P hcutP] at hv
  have hT : ∀ (M : Matrix (Fin (cellProfile G).1) (Fin (cellProfile G).1) CohRing),
      (M.submatrix (Subtype.val : (Finset.univ.filter fun i : Fin (cellProfile G).1 =>
            rowPos (nativeBeta G) i < w + 1) → Fin (cellProfile G).1) Subtype.val).det =
      (M.submatrix (Subtype.val : {k : Fin (cellProfile G).1 // P.xi k.succ < ((w + 1 : ℕ) : ℤ)} →
          Fin (cellProfile G).1) Subtype.val).det := by
    intro M
    let e : {k : Fin (cellProfile G).1 // P.xi k.succ < ((w + 1 : ℕ) : ℤ)} ≃
        (Finset.univ.filter fun i : Fin (cellProfile G).1 => rowPos (nativeBeta G) i < w + 1) :=
      Equiv.subtypeEquivRight (fun k => by
        rw [cap_rows_filter_eq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hP])
    rw [← Matrix.det_submatrix_equiv_self e]
    rfl
  rw [hT]
  have e1 : unitCapLen w (mixedUnitStarts G) =
      (List.filter (fun x => decide (x < ((w + 1 : ℕ) : ℤ)))
        ((coframeBirthStartSet (actualBirthPlacement P) (coherentUnitBirthBlock P)).sort fun a b =>
          a ≤ b)).length := by
    unfold unitCapLen mixedUnitStarts
    congr 2
  rw [e1]
  exact hv

end Cap

section Rank

open SkewCoframeRigidity.Coframe (rowPos colPos rowPos_cast colPos_cast)

local notation "nativeBeta" D => profileBetaDiagram (Sigma.snd (cellProfile D))

/-- The rank of an actual cap board is the number of slots below the cut. -/
theorem cap_rank_eq_card {D : SkewGluing.Diagram} {w : ℕ} (A : OneTailActualCap D w)
    (C : OrdinaryGapBoard (physicalRawMatrix (w + 1))) (hrows : C.rows = A.rows) :
    C.rank = (lowerCapSlots (profileProperCap (cellProfile D).2) (w + 1)).card := by
  classical
  rw [← seats_eq_lowerCapSlots]
  have h1 : (Finset.univ.filter fun i : Fin (cellProfile D).1 =>
      rowPos (nativeBeta D) i < w + 1).card = Fintype.card (MarkedCapSeat D w) := by
    rw [Fintype.card_subtype]
  have h2 : Fintype.card (MarkedCapSeat D w) = A.rows.card := by
    rw [← Fintype.card_coe A.rows]
    exact Fintype.card_congr A.rowEquiv
  rw [h1, h2, ← hrows]

/-- The slots of the lower cap of the half-turn are the reflected slots of the upper cap. -/
theorem lower_rotate_slots_card {r : ℕ} (P : SkewGluing.Profile r) (q w' : ℕ)
    (hT : P.xi 0 = ((q + w' : ℕ) : ℤ))
    (hcut : ∀ i : Fin r, P.rotate.xi i.succ < (q : ℤ) ↔ P.rotate.zeta i.castSucc < (q : ℤ)) :
    (lowerCapSlots (profileProperCap P.rotate) q).card =
      (upperCapSlots (profileProperCap P) w').card := by
  classical
  have hmem : ∀ i : Fin r, i ∈ lowerCapSlots (profileProperCap P.rotate) q ↔
      i.rev ∈ upperCapSlots (profileProperCap P) w' := by
    intro i
    simp only [lowerCapSlots, upperCapSlots, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : (profileProperCap P.rotate).X i < (q : ℤ) ↔ P.rotate.xi i.succ < (q : ℤ) := Iff.rfl
    rw [h1, hcut i]
    rw [SkewGluing.Profile.zeta_rotate]
    have h2 : (profileProperCap P).X i.rev = P.xi i.rev.succ := rfl
    rw [h2, show (i.castSucc).rev = i.rev.succ from Fin.rev_castSucc i]
    omega
  refine Finset.card_bij (fun i _ => i.rev) (fun i hi => (hmem i).mp hi) ?_ ?_
  · intro a _ b _ h
    exact Fin.rev_injective h
  · intro b hb
    exact ⟨b.rev, (hmem b.rev).mpr (by simpa using hb), by simp⟩


/-- The rank of the actual cap of the half-turn is the number of upper slots of the diagram. -/
theorem rotate_cap_rank_eq {D : SkewGluing.Diagram} (hD : IsConnectedSkew D) {w w' : ℕ}
    (hS : span D = w + 1 + w') (hc : HasPhysicalSquareCutBefore (rotate D) (w + 1))
    (A : OneTailActualCap (rotate D) w) (C : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hrows : C.rows = A.rows) :
    C.rank = (upperCapSlots (profileProperCap (cellProfile D).2) w').card := by
  classical
  rw [cap_rank_eq_card A C hrows]
  have e := cellProfile_rotate hD
  have hcut : ∀ i : Fin (cellProfile D).1,
      (cellProfile D).2.rotate.xi i.succ < ((w + 1 : ℕ) : ℤ) ↔
        (cellProfile D).2.rotate.zeta i.castSucc < ((w + 1 : ℕ) : ℤ) := by
    have hc' := hc
    unfold HasPhysicalSquareCutBefore at hc'
    rw [e] at hc'
    intro i
    have h := hc' i
    set P := (cellProfile D).2.rotate with hP
    have hr := rowPos_cast (profileBetaDiagram P) i
    have hcl := colPos_cast (profileBetaDiagram P) i
    change (rowPos (profileBetaDiagram P) i : ℤ) = P.xi i.succ - P.zeta (Fin.last _) at hr
    change (colPos (profileBetaDiagram P) i : ℤ) = P.zeta i.castSucc - P.zeta (Fin.last _) at hcl
    rw [P.zeta_last, sub_zero] at hr hcl
    change rowPos (profileBetaDiagram P) i < w + 1 ↔ colPos (profileBetaDiagram P) i < w + 1 at h
    omega
  have hT : (cellProfile D).2.xi 0 = ((w + 1 + w' : ℕ) : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hD, hS]
  rw [e]
  exact lower_rotate_slots_card _ (w + 1) w' hT hcut

end Rank

section CapCount

theorem mul_eq_of_fix_eq {w : ℕ} {P₁ P₂ P₃ P₄ : MvPolynomial (Fin (w + 1)) ℤ} {a b c d : ℕ}
    (h₁ : P₁.IsHomogeneous a) (h₂ : P₂.IsHomogeneous b) (h₃ : P₃.IsHomogeneous c)
    (h₄ : P₄.IsHomogeneous d) (hs : a + b = c + d)
    (hfix : biasFixUnit w (P₁ * P₂) = biasFixUnit w (P₃ * P₄)) : P₁ * P₂ = P₃ * P₄ :=
  biasFixUnit_injective_homogeneous (d := a + b) (h₁.mul h₂) (hs ▸ h₃.mul h₄) hfix

/-- **The cap totals of the unit starts of a mate agree with those of its source.**  For connected
diagrams `F`, `H` of equal cell function and equal span `N + 1`, with genuine square cuts before
`w + 1` in each and in its half-turn, the number of scalar-unit starts in the cap window `[1, w]`
summed over the two readings is the same for `H` and for `F`.  The coherent determinants of the
four actual caps are homogeneous of the ranks of the caps; the paired cap product and the paired
rank sum give the equality of the products with the unit kept as an independent letter, and the
unit valuation of a cap determinant counts the scalar-unit blocks below the cut. -/
theorem unit_cap_count_sum_eq {F H : SkewGluing.Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur F) {N w : ℕ} (hwN : w ≤ N)
    (hNF : span F = N + 1) (hNH : span H = N + 1)
    (cH : HasPhysicalSquareCutBefore H (w + 1)) (cF : HasPhysicalSquareCutBefore F (w + 1))
    (cHr : HasPhysicalSquareCutBefore (rotate H) (w + 1))
    (cFr : HasPhysicalSquareCutBefore (rotate F) (w + 1)) :
    unitCapLen w (mixedUnitStarts (rotate H)) + unitCapLen w (mixedUnitStarts H) =
      unitCapLen w (mixedUnitStarts (rotate F)) + unitCapLen w (mixedUnitStarts F) := by
  classical
  have hHS : span H = w + 1 + (N - w) := by omega
  have hFS : span F = w + 1 + (N - w) := by omega
  have hprod := ofCut_cap_product_eq hH hF hwhole hHS hFS cH cF cHr cFr
  have hpair := (true_cap_pair_of_cuts hH hF hwhole hHS hFS cH cF cHr cFr).2
  -- the ranks of the four caps
  have rkH := cap_rank_eq_card (OneTailActualCap.ofCut H w cH)
    (((OneTailActualCap.ofCut H w cH).physicalBoard).mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)) rfl
  have rkF := cap_rank_eq_card (OneTailActualCap.ofCut F w cF)
    (((OneTailActualCap.ofCut F w cF).physicalBoard).mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)) rfl
  have rkHr := rotate_cap_rank_eq hH hHS cHr (OneTailActualCap.ofCut (rotate H) w cHr)
    (((OneTailActualCap.ofCut (rotate H) w cHr).physicalBoard).mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)) rfl
  have rkFr := rotate_cap_rank_eq hF hFS cFr (OneTailActualCap.ofCut (rotate F) w cFr)
    (((OneTailActualCap.ofCut (rotate F) w cFr).physicalBoard).mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)) rfl
  -- the homogeneous degrees
  have hh1 := (((OneTailActualCap.ofCut H w cH).physicalBoard).mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).toBias.coherentDet_homogeneous
  have hh2 := (((OneTailActualCap.ofCut (rotate H) w cHr).physicalBoard).mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).toBias.coherentDet_homogeneous
  have hh3 := (((OneTailActualCap.ofCut F w cF).physicalBoard).mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).toBias.coherentDet_homogeneous
  have hh4 := (((OneTailActualCap.ofCut (rotate F) w cFr).physicalBoard).mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).toBias.coherentDet_homogeneous
  have heq : capCoherentDet H w cH * capCoherentDet (rotate H) w cHr =
      capCoherentDet F w cF * capCoherentDet (rotate F) w cFr :=
    mul_eq_of_fix_eq hh1 hh2 hh3 hh4 (by omega) (by
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) (Int.cast_injective (α := ℚ))
    simp only [map_mul]
    exact hprod)
  have hv := congrArg (fun K => coherentUnitValuation
    (algebraMap CohRing CohField (cohEmbed w K))) heq
  simp only [map_mul] at hv
  rw [cap_unit_valuation H w cH, cap_unit_valuation (rotate H) w cHr,
    cap_unit_valuation F w cF, cap_unit_valuation (rotate F) w cFr, ← WithZero.exp_add,
    ← WithZero.exp_add, WithZero.exp_inj] at hv
  omega

end CapCount

end SkewRestorationBash
