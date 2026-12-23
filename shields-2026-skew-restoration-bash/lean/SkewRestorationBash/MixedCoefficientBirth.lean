/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Matrix.Adjugate
import SkewCornerDescent.Matrix.OriginalNormalOrders
import SkewCornerDescent.Matrix.OriginalMultiplicity
import SkewCornerDescent.Matrix.OriginalBlockRankBounds
import SkewCornerDescent.Matrix.OriginalResponseSupport
import SkewCornerDescent.Matrix.ResidueEndpointGradient
import SkewAreaInduction.HalfBand
import SkewAreaInduction.MixedAdmission
import SkewRestorationBash.CommonCut
import SkewRestorationBash.MixedPrivateBirth

/-!
# Physical single-coframe order bounds

`rs:coframe-birth` has two distinct conclusions.  The upper order bound follows by forward
substitution on the actual square blocks.  To attain that bound at a selected start one must
also prove nonvanishing of the highest cleared term.  The fresh-raw calculation below is at
one selected positive connected prime in its actual residue field; the unit at zero is a
separate coherent normal coordinate.
-/

open scoped BigOperators Matrix WithZero

namespace SkewRestorationBash

open WithZero (exp log)
open CornerGluing
open SkewCornerDescent.Matrix

section PoleOrder

variable {K : Type*} [Field K]

/-- The nonnegative pole part of a genuine discrete valuation.  Regular coefficients,
including the zero coefficient, have order zero. -/
noncomputable def coframePoleOrder (v : Valuation K ℤᵐ⁰) (x : K) : ℕ := (log (v x)).toNat

/-- Integral valuation bounds are exactly natural pole-order bounds. -/
theorem coframe_pole_order_le_iff (v : Valuation K ℤᵐ⁰) (x : K) (n : ℕ) :
    coframePoleOrder v x ≤ n ↔ v x ≤ exp (n : ℤ) := by
  by_cases h : v x = 0
  · simp [coframePoleOrder, h]
  · rw [← WithZero.log_le_iff_le_exp h]
    change (log (v x)).toNat ≤ n ↔ log (v x) ≤ (n : ℤ)
    omega

@[simp] theorem coframe_pole_order_zero (v : Valuation K ℤᵐ⁰) : coframePoleOrder v 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply (coframe_pole_order_le_iff v 0 0).mpr
  rw [map_zero]
  exact zero_le

theorem coframe_pole_order_add (v : Valuation K ℤᵐ⁰) (x y : K) :
    coframePoleOrder v (x + y) ≤ max (coframePoleOrder v x) (coframePoleOrder v y) := by
  apply (coframe_pole_order_le_iff v _ _).mpr
  apply (v.map_add x y).trans
  exact max_le ((coframe_pole_order_le_iff v x _).mp (le_max_left _ _))
    ((coframe_pole_order_le_iff v y _).mp (le_max_right _ _))

theorem coframe_pole_order_mul (v : Valuation K ℤᵐ⁰) (x y : K) :
    coframePoleOrder v (x * y) ≤ coframePoleOrder v x + coframePoleOrder v y := by
  apply (coframe_pole_order_le_iff v _ _).mpr
  rw [map_mul, Nat.cast_add, WithZero.exp_add]
  exact mul_le_mul' ((coframe_pole_order_le_iff v x _).mp le_rfl)
    ((coframe_pole_order_le_iff v y _).mp le_rfl)

private theorem pole_order_sum_le (v : Valuation K ℤᵐ⁰) {ι : Type*}
    (s : Finset ι) (f : ι → K) (n : ℕ) (h : ∀ i ∈ s, coframePoleOrder v (f i) ≤ n) :
    coframePoleOrder v (∑ i ∈ s, f i) ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (coframe_pole_order_add v _ _).trans
      (max_le (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private theorem exp_mono {i j : ℕ} (h : i ≤ j) : exp (i : ℤ) ≤ exp (j : ℤ) := by
  rw [WithZero.exp_le_exp]
  exact_mod_cast h

private theorem pole_order_le_of_mul (v : Valuation K ℤᵐ⁰) {a x : K} {d n : ℕ}
    (ha : v a = exp (-(d : ℤ))) (hx : coframePoleOrder v (a * x) ≤ n) :
    coframePoleOrder v x ≤ n + d := by
  apply (coframe_pole_order_le_iff v _ _).mpr
  have hv := (coframe_pole_order_le_iff v _ _).mp hx
  rw [map_mul, ha] at hv
  have he : (exp (-(d : ℤ)))⁻¹ = exp (d : ℤ) := by rw [WithZero.exp_neg, inv_inv]
  have hpos : (0 : ℤᵐ⁰) < exp (-(d : ℤ)) := WithZero.exp_pos
  rw [Nat.cast_add, WithZero.exp_add, mul_comm (exp (n : ℤ)), ← he]
  exact (le_inv_mul_iff₀ hpos).mpr hv

end PoleOrder

section NormalCoordinates

open IsDedekindDomain.HeightOneSpectrum

/-- Pull the `X`-adic valuation back along the full original affine normal-field map.
No finite evaluation of independent raw generators is used. -/
noncomputable def selectedCoframeValuation {D : Diagram} {hD : IsConnectedSkew D}
    (c : SelectedCoordinate D hD) : Valuation actualField ℤᵐ⁰ :=
  ((Polynomial.idealX (OtherField c.top)).valuation _).comap c.normalFieldMap

private theorem polynomial_valuation_X {F : Type*} [Field F] :
    (Polynomial.idealX F).intValuation (Polynomial.X : Polynomial F) = exp (-1 : ℤ) := by
  exact intValuation_singleton _ Polynomial.X_ne_zero (Polynomial.idealX_span _)

/-- The true connected prime has pole-clearing exponent one in its normal chart. -/
theorem selected_coframe_valuation_prime {D : Diagram} {hD : IsConnectedSkew D}
    (c : SelectedCoordinate D hD) :
    selectedCoframeValuation c (originalMap (cellSchur D hD.1)) = exp (-1 : ℤ) := by
  rw [selectedCoframeValuation, Valuation.comap_apply, c.normalFieldMap_prime,
    valuation_of_algebraMap, polynomial_valuation_X]

private theorem selected_coframe_valuation_eq_int {D : Diagram} {hD : IsConnectedSkew D}
    (c : SelectedCoordinate D hD) (f : Lambda) :
    selectedCoframeValuation c (originalMap f) =
      (Polynomial.idealX (OtherField c.top)).intValuation (c.normalChart f) := by
  change (Polynomial.idealX (OtherField c.top)).valuation
    (FractionRing (Polynomial (OtherField c.top))) (c.normalFieldMap (originalMap f)) = _
  rw [c.normalFieldMap_originalMap]
  exact valuation_of_algebraMap _ _

/-- Every untouched original raw polynomial has a regular value in this chart. -/
theorem selected_coframe_valuation_polynomial {D : Diagram} {hD : IsConnectedSkew D}
    (c : SelectedCoordinate D hD) (f : Lambda) :
    selectedCoframeValuation c (originalMap f) ≤ 1 := by
  rw [selected_coframe_valuation_eq_int]
  exact intValuation_le_one _ _

end NormalCoordinates

section BlockSubstitution

variable {A K ι : Type*} [CommRing A] [Field K] [Fintype ι] [DecidableEq ι]

/-- In the full lower-block solve, `start` is the least column of its complete physical
component.  `selected` counts that component once, not each flag in its JT matrix. -/
structure CoframeBlockPlacement (ι : Type*) (m : ℕ) where
  block : ι → Fin m
  start : Fin m → ℕ
  row : ι → ℤ
  col : ι → ℕ
  start_order : StrictMono start
  start_le_col : ∀ i, start (block i) ≤ col i
  col_pos : ∀ i, 0 < col i
  physical_cut : ∀ i j, block i < block j → row i < (col j : ℤ)

/-- Physical square submatrix on one complete component, without deleting common flags. -/
def coframeBirthBlock {m : ℕ} (P : CoframeBlockPlacement ι m) (raw : ℤ → A) (b : Fin m) :
    Matrix {i // P.block i = b} {i // P.block i = b} A :=
  fun i j => raw (P.row i - P.col j)

/-- The actual coframe determined by its physical creation solve: unit constant and the
literal output coordinates. -/
noncomputable def birthCoframe {m : ℕ} (P : CoframeBlockPlacement ι m) (x : ι → K) :
    Polynomial K :=
  1 + ∑ i, Polynomial.C (x i) * Polynomial.X ^ P.col i

private theorem block_count_step {m : ℕ} (active : Fin m → Prop) (b : Fin m)
    [DecidablePred active] :
    (Finset.univ.filter fun j => active j ∧ j ≤ b).card =
      (Finset.univ.filter fun j => active j ∧ j < b).card + (if active b then 1 else 0) := by
  by_cases h : active b
  · have hEq : (Finset.univ.filter fun j => active j ∧ j ≤ b) =
        insert b (Finset.univ.filter fun j => active j ∧ j < b) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hj, hjb⟩
        rcases lt_or_eq_of_le hjb with hlt | he
        · exact Or.inr ⟨hj, hlt⟩
        · exact Or.inl he
      · rintro (rfl | ⟨hj, hjb⟩)
        · exact ⟨h, le_rfl⟩
        · exact ⟨hj, hjb.le⟩
    rw [hEq, Finset.card_insert_of_notMem (by simp), ite_eq_left h]
  · have hEq : (Finset.univ.filter fun j => active j ∧ j ≤ b) =
        (Finset.univ.filter fun j => active j ∧ j < b) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hj, hjb⟩
        exact ⟨hj, lt_of_le_of_ne hjb (fun he => h (he ▸ hj))⟩
      · rintro ⟨hj, hjb⟩
        exact ⟨hj, hjb.le⟩
    rw [hEq, ite_eq_right h, add_zero]

/-- Actual forward substitution gives the upper pole bound at every retained output.
The only local analytic inputs are regularity of raw polynomials and the valuation of
one actual diagonal determinant (one for a selected block, zero otherwise). -/
theorem coframe_solve_pole_bound {m : ℕ} (P : CoframeBlockPlacement ι m)
    (raw : ℤ → A) (hneg : ∀ u < 0, raw u = 0) (φ : A →+* K)
    (v : Valuation K ℤᵐ⁰) (hraw : ∀ a, v (φ a) ≤ 1)
    (active : Fin m → Prop) [DecidablePred active]
    (hdet : ∀ b, v (φ (coframeBirthBlock P raw b).det) =
      exp (-(if active b then 1 else 0 : ℤ)))
    (x : ι → K)
    (hsolve : ∀ i, (∑ j, φ (raw (P.row i - P.col j)) * x j) = -φ (raw (P.row i))) :
    ∀ i, coframePoleOrder v (x i) ≤
      (Finset.univ.filter fun j => active j ∧ j ≤ P.block i).card := by
  classical
  let n (b : Fin m) := (Finset.univ.filter fun j => active j ∧ j ≤ b).card
  let n₀ (b : Fin m) := (Finset.univ.filter fun j => active j ∧ j < b).card
  have hbound (k : ℕ) : ∀ i, (P.block i).val = k → coframePoleOrder v (x i) ≤ n (P.block i) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i hi
      let b := P.block i
      let J := {j // P.block j = b}
      let D := coframeBirthBlock P raw b
      let V : Matrix J J K := D.map φ
      let y : J → K := fun j => x j.val
      let f : J → K := fun j => -(φ (raw (P.row j.val)) +
        ∑ a ∈ Finset.univ.filter (fun a => P.block a < b),
          φ (raw (P.row j.val - P.col a)) * x a)
      have hf (j : J) : coframePoleOrder v (f j) ≤ n₀ b := by
        dsimp only [f]
        have hsum : coframePoleOrder v (∑ a ∈ Finset.univ.filter (fun a => P.block a < b),
            φ (raw (P.row j.val - P.col a)) * x a) ≤ n₀ b := by
          apply pole_order_sum_le
          intro a ha
          have hab := (Finset.mem_filter.mp ha).2
          have halt : (P.block a).val < k := by
            change (P.block a).val < (P.block i).val at hab
            simpa only [hi] using hab
          have hu := ih (P.block a).val halt a rfl
          have hcount : n (P.block a) ≤ n₀ b := by
            apply Finset.card_le_card
            intro d hd
            have hd' := (Finset.mem_filter.mp hd).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd'.1, hd'.2.trans_lt hab⟩
          refine (coframe_pole_order_mul v _ _).trans ?_
          have hr : coframePoleOrder v (φ (raw (P.row j.val - P.col a))) ≤ 0 :=
            (coframe_pole_order_le_iff v _ _).mpr (by simpa using hraw _)
          omega
        apply (coframe_pole_order_le_iff v _ _).mpr
        rw [Valuation.map_neg]
        apply (coframe_pole_order_le_iff v _ _).mp
        apply (coframe_pole_order_add v _ _).trans
        refine max_le ?_ hsum
        exact (coframe_pole_order_le_iff v _ _).mpr ((hraw _).trans (by simp))
      have hV : V *ᵥ y = f := by
        funext j
        have heWhole := hsolve j.val
        let g (a : ι) := φ (raw (P.row j.val - P.col a)) * x a
        change ∑ a, g a = -φ (raw (P.row j.val)) at heWhole
        have hrestrict : (∑ a, g a) = ∑ a ∈ Finset.univ.filter (fun a => P.block a ≤ b), g a := by
          symm
          apply Finset.sum_filter_of_ne
          intro a _ hg
          by_contra hn
          have ha : b < P.block a := lt_of_not_ge hn
          have hz := P.physical_cut j.val a (j.property.trans_lt ha)
          apply hg
          dsimp [g]
          rw [hneg _ (by omega), φ.map_zero, zero_mul]
        have hunion : Finset.univ.filter (fun a => P.block a ≤ b) =
            (Finset.univ.filter (fun a => P.block a < b)) ∪
              (Finset.univ.filter (fun a => P.block a = b)) := by
          ext a
          simp [le_iff_lt_or_eq]
        have hdis : Disjoint (Finset.univ.filter fun a => P.block a < b)
            (Finset.univ.filter fun a => P.block a = b) := by
          rw [Finset.disjoint_left]
          intro a ha ha'
          have h1 := (Finset.mem_filter.mp ha).2
          have h2 := (Finset.mem_filter.mp ha').2
          exact (ne_of_lt h1) h2
        rw [hrestrict, hunion, Finset.sum_union hdis] at heWhole
        have hlocal : (V *ᵥ y) j = ∑ a ∈ Finset.univ.filter (fun a => P.block a = b), g a := by
          change (∑ a : {j // P.block j = b}, g a.val) = _
          symm
          exact Finset.sum_subtype (Finset.univ.filter fun a => P.block a = b)
            (fun _ => by simp) g
        rw [hlocal]
        change _ = -(φ (raw (P.row j.val)) + ∑ a ∈
          Finset.univ.filter (fun a => P.block a < b), g a)
        linear_combination heWhole
      have hadj : V.adjugate *ᵥ f = V.det • y := by
        rw [← hV, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
          Matrix.one_mulVec]
      let j : J := ⟨i, rfl⟩
      have hprod : coframePoleOrder v (V.det * x i) ≤ n₀ b := by
        have hentry := congrFun hadj j
        change (V.adjugate *ᵥ f) j = V.det * x i at hentry
        rw [← hentry, Matrix.mulVec, dotProduct]
        apply pole_order_sum_le
        intro a _
        have ha : V.adjugate j a = φ (D.adjugate j a) := by
          have he := congrFun (congrFun (φ.map_adjugate D).symm j) a
          exact he
        rw [ha]
        have hv0 := (coframe_pole_order_le_iff v (φ (D.adjugate j a)) 0).mpr
          (by simpa using hraw (D.adjugate j a))
        have hm := (coframe_pole_order_mul v (φ (D.adjugate j a)) (f a))
        exact hm.trans (by have := hf a; omega)
      have hvD : v V.det = exp (-((if active b then 1 else 0 : ℕ) : ℤ)) := by
        have hD := hdet b
        change v ((φ.mapMatrix D).det) = _
        rw [← RingHom.map_det]
        by_cases hb : active b <;> simpa [hb] using hD
      have hstep := pole_order_le_of_mul v hvD hprod
      change coframePoleOrder v (x i) ≤ n b
      rw [show n b = n₀ b + (if active b then 1 else 0) from block_count_step active b]
      exact hstep
  exact fun i => hbound (P.block i).val i rfl

/-- The selected starts are read once from complete physical components, in absolute
coordinates of the true creation solve. -/
def coframeBirthStartSet {m : ℕ} (P : CoframeBlockPlacement ι m) (active : Fin m → Prop)
    [DecidablePred active] : Finset ℤ :=
  (Finset.univ.filter active).image fun b => (P.start b : ℤ)

private theorem sort_start_le_of_count (S : Finset ℤ) (d : ℤ) {r : ℕ} (hr : 0 < r)
    (hcount : r ≤ (S.filter (· ≤ d)).card) : mixedBirthAt S.sort r ≤ d := by
  have hrS : r ≤ S.card := hcount.trans (Finset.card_le_card (Finset.filter_subset _ _))
  let i : Fin S.card := ⟨r - 1, by omega⟩
  let e := S.orderIsoOfFin rfl
  have heq : mixedBirthAt S.sort r = (e i : ℤ) := by
    have hindex : r - 1 < S.sort.length := by rw [Finset.length_sort]; omega
    have he : mixedBirthAt S.sort r = S.sort.getD (r - 1) 0 := by
      cases r with
      | zero => omega
      | succ _ => rfl
    rw [he, List.getD_eq_getElem _ _ hindex]
    change _ = ((S.orderIsoOfFin rfl i : S) : ℤ)
    rw [Finset.coe_orderIsoOfFin_apply, Finset.orderEmbOfFin_apply]
    rfl
  rw [heq]
  by_contra hbad
  let T := S.filter (· ≤ d)
  have hs : T ⊆ S := Finset.filter_subset _ _
  let f : (↥T) → Fin (r - 1) := fun a =>
    let z : (↥S) := ⟨a, hs a.property⟩
    ⟨(e.symm z).val, by
      have ha := (Finset.mem_filter.mp a.property).2
      have hlt : z < e i := by change (a : ℤ) < (e i : ℤ); omega
      have ht : e.symm z < i := by
        simpa only [OrderIso.symm_apply_apply] using e.symm.strictMono hlt
      exact ht⟩
  have hinj : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    have h' : (e.symm ⟨a.val, hs a.property⟩) = (e.symm ⟨b.val, hs b.property⟩) :=
      Fin.ext (congrArg (fun u : Fin (r - 1) => u.val) h)
    have hh := e.symm.injective h'
    exact congrArg (fun x : ↥S => (x : ℤ)) hh
  have h := Fintype.card_le_of_injective f hinj
  have hT : T.card ≤ r - 1 := by simpa using h
  change r ≤ T.card at hcount
  omega

/-- The source upper part of `rs:coframe-birth`, on the actual physical solve and its selected
start set.  No threshold on the solved coefficients is given as an input: it is derived
from the actual block cuts and the local determinant valuations. -/
theorem coframe_occurrence_cut_of_block_solve {m : ℕ} (P : CoframeBlockPlacement ι m)
    (raw : ℤ → A) (hneg : ∀ u < 0, raw u = 0) (φ : A →+* K)
    (v : Valuation K ℤᵐ⁰) (hraw : ∀ a, v (φ a) ≤ 1)
    (active : Fin m → Prop) [DecidablePred active]
    (hdet : ∀ b, v (φ (coframeBirthBlock P raw b).det) =
      exp (-(if active b then 1 else 0 : ℤ)))
    (x : ι → K)
    (hsolve : ∀ i, (∑ j, φ (raw (P.row i - P.col j)) * x j) = -φ (raw (P.row i))) :
    MixedCoefficientOccurrenceCut (coframePoleOrder v) (birthCoframe P x)
      (coframeBirthStartSet P active).sort := by
  classical
  let S := coframeBirthStartSet P active
  have hsolveBound := coframe_solve_pole_bound P raw hneg φ v hraw active hdet x hsolve
  have hInjective : Function.Injective (fun b => (P.start b : ℤ)) :=
    fun a b h => P.start_order.injective (by
      change (P.start a : ℤ) = (P.start b : ℤ) at h
      exact_mod_cast h)
  intro d
  let T := S.filter (· ≤ (d : ℤ))
  have hBound : coframePoleOrder v ((birthCoframe P x).coeff d) ≤ T.card := by
    unfold birthCoframe
    rw [Polynomial.coeff_add, Polynomial.finsetSum_coeff]
    apply (coframe_pole_order_add v _ _).trans
    apply max_le
    · by_cases hd : d = 0
      · subst d
        apply (coframe_pole_order_le_iff v _ _).mpr
        simp
      · simp [Polynomial.coeff_one, hd]
    · apply pole_order_sum_le
      intro i _
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hi : P.col i = d
      · simp only [hi, ite_true, mul_one]
        apply (hsolveBound i).trans
        let U := Finset.univ.filter fun j => active j ∧ j ≤ P.block i
        have hm : U.image (fun b => (P.start b : ℤ)) ⊆ T := by
          intro a ha
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
          have hb' := (Finset.mem_filter.mp hb).2
          have hstart := (P.start_order.monotone hb'.2).trans (P.start_le_col i)
          refine Finset.mem_filter.mpr ⟨?_, by exact_mod_cast hstart.trans_eq hi⟩
          apply Finset.mem_image.mpr
          exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'.1⟩, rfl⟩
        change U.card ≤ T.card
        rw [← Finset.card_image_of_injective U hInjective]
        exact Finset.card_le_card hm
      · simp [Ne.symm hi]
  have hr : coframePoleOrder v ((birthCoframe P x).coeff d) ≤ S.card :=
    hBound.trans (Finset.card_le_card (Finset.filter_subset _ _))
  refine ⟨by simpa only [Finset.length_sort] using hr, ?_⟩
  by_cases hn : coframePoleOrder v ((birthCoframe P x).coeff d) = 0
  · rw [hn]
    exact Int.natCast_nonneg d
  · exact sort_start_le_of_count S d (Nat.pos_of_ne_zero hn) hBound

end BlockSubstitution

section ActualProfile

open SkewAreaInduction
open SkewCoframeRigidity.Coframe
open IsDedekindDomain.HeightOneSpectrum
open SkewCornerDescent.Matrix.SelectedCoordinate

private def birthGluingProfile {n : ℕ} (P : CornerGluing.Profile n) : SkewGluing.Profile n :=
  ⟨P.r, P.g, P.r_pos, P.g_lt_castSucc, P.g_lt_succ⟩

private def birthProfileBeta {n : ℕ} (P : CornerGluing.Profile n) :=
  profileBetaDiagram (birthGluingProfile P)

private theorem actual_hh_eq (z : ℤ) :
    originalMap (hh z) = letterOf physicalCoframeLetters z := by
  by_cases h : 0 ≤ z
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [letterOf_of_nonneg _ (Int.natCast_nonneg k), hh_natCast]
    rfl
  · rw [hh_of_neg (lt_of_not_ge h), map_zero, letterOf_of_neg _ (lt_of_not_ge h)]

private theorem actual_col_lit {n : ℕ} (P : Profile n) (i : Fin n) :
    (colPos (birthProfileBeta P) i : ℤ) = P.zeta i.castSucc := by
  rw [colPos_cast]
  change P.zeta i.castSucc - P.zeta (Fin.last n) = P.zeta i.castSucc
  rw [P.zeta_last, sub_zero]

private theorem actual_col_strict_anti {n : ℕ} (P : Profile n) :
    StrictAnti (colPos (birthProfileBeta P)) := by
  intro i j hi
  have hij : i.castSucc < j.castSucc := by exact hi
  have h := P.zeta_strictAnti hij
  rw [← actual_col_lit P i, ← actual_col_lit P j] at h
  exact_mod_cast h

private theorem last_block_label {n : ℕ} (P : Profile n) (i : Fin n) :
    interiorBlock P (interiorBlockLast P i) = interiorBlock P i :=
  (mem_interiorBlockFiber P i _).mp (interiorBlockLast_mem P i)

private theorem block_last_mono {n : ℕ} (P : Profile n) {i j : Fin n}
    (h : interiorBlock P i ≤ interiorBlock P j) :
    interiorBlockLast P i ≤ interiorBlockLast P j := by
  apply (interiorBlock_label_le_iff_le_last P j (interiorBlockLast P i)).mp
  simpa only [last_block_label] using h

private theorem last_block_lt_of_reverse {n : ℕ} {i j : Fin n} (h : i.rev < j.rev) : j < i := by
  change i.rev.val < j.rev.val at h
  change j.val < i.val
  simp only [Fin.val_rev] at h
  omega

/-- The order of the actual complete components, increasing from the true creation column.
Using the last index of each complete block retains its least physical column. Unused
indices have empty fibers, not false selected occurrences. -/
def actualBirthPlacement {n : ℕ} (P : Profile n) : CoframeBlockPlacement (Fin n) n where
  block i := (interiorBlockLast P i).rev
  start i := colPos (birthProfileBeta P) i.rev
  row i := P.xi i.succ
  col i := colPos (birthProfileBeta P) i
  start_order := by
    intro i j h
    apply actual_col_strict_anti P
    apply last_block_lt_of_reverse
    simpa only [Fin.rev_rev] using h
  start_le_col := by
    intro i
    rw [Fin.rev_rev]
    apply (actual_col_strict_anti P).antitone
    exact ((mem_interiorBlockFiber_iff P i i).mp (by simp)).2
  col_pos := colPos_pos _
  physical_cut := by
    intro i j hij
    rw [actual_col_lit]
    have hlast := last_block_lt_of_reverse hij
    have hlabel : interiorBlock P j < interiorBlock P i := by
      by_contra h
      exact (not_le_of_gt hlast) (block_last_mono P (le_of_not_gt h))
    obtain ⟨k, hk, hjk, hki⟩ := exists_interiorCut_of_block_lt P i j hlabel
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
    omega

private theorem actual_birth_block_eq_iff {n : ℕ} (P : Profile n) (i j : Fin n) :
    (actualBirthPlacement P).block i = (actualBirthPlacement P).block j ↔
      interiorBlock P i = interiorBlock P j := by
  change (interiorBlockLast P i).rev = (interiorBlockLast P j).rev ↔ _
  constructor
  · intro h
    have he : interiorBlockLast P i = interiorBlockLast P j := by
      simpa only [Fin.rev_rev] using congrArg Fin.rev h
    rw [← last_block_label P i, ← last_block_label P j, he]
  · intro h
    exact congrArg Fin.rev (le_antisymm (block_last_mono P h.le) (block_last_mono P h.ge))

private theorem actual_birth_block_det_raw {R : Type*} [CommRing R] {n : ℕ} (P : Profile n)
    (i : Fin n) (raw : ℤ → R) :
    (coframeBirthBlock (actualBirthPlacement P) raw ((actualBirthPlacement P).block i)).det =
      ((Matrix.of fun j k : Fin n => raw (P.xi j.succ - P.zeta k.castSucc)).toSquareBlock
        (interiorBlock P) (interiorBlock P i)).det := by
  let e : {j // interiorBlock P j = interiorBlock P i} ≃
      {j // (actualBirthPlacement P).block j = (actualBirthPlacement P).block i} :=
    { toFun := fun j => ⟨j, (actual_birth_block_eq_iff P _ _).mpr j.property⟩
      invFun := fun j => ⟨j, (actual_birth_block_eq_iff P _ _).mp j.property⟩
      left_inv := fun j => rfl
      right_inv := fun j => rfl }
  let T := ((Matrix.of fun j k : Fin n => raw (P.xi j.succ - P.zeta k.castSucc)).toSquareBlock
    (interiorBlock P) (interiorBlock P i))
  have he : coframeBirthBlock (actualBirthPlacement P) raw ((actualBirthPlacement P).block i) =
      Matrix.reindex e e T := by
    ext j k
    change raw (P.xi j.val.succ - (colPos (birthProfileBeta P) k.val : ℤ)) =
      raw (P.xi j.val.succ - P.zeta k.val.castSucc)
    rw [actual_col_lit]
  rw [he, Matrix.det_reindex_self]

/-- The least-column label and the original first-row label name the same complete
physical component; their reindexed Jacobi--Trudi determinants agree exactly. -/
theorem actual_birth_block_det {n : ℕ} (P : Profile n) (i : Fin n) :
    (coframeBirthBlock (actualBirthPlacement P) hh ((actualBirthPlacement P).block i)).det =
      ((jtMatrix (fun j : Fin n => P.xi j.succ) (fun j => P.zeta j.castSucc)).toSquareBlock
        (interiorBlock P) (interiorBlock P i)).det :=
  actual_birth_block_det_raw P i hh

/-- A complete actual block tests positive prime selection by its original tied determinant.
Repeated equal wholes thus cost one order at each of their own placed blocks. -/
def selectedBirthBlock {D : Diagram} {hD : IsConnectedSkew D} {n : ℕ}
    (P : Profile n) (i : Fin n) : Prop :=
  cellSchur D hD.1 ∣ (coframeBirthBlock (actualBirthPlacement P) hh i).det

private theorem selected_actual_block_valuation {D : Diagram} {hD : IsConnectedSkew D}
    (c : SelectedCoordinate D hD) {n : ℕ} (P : Profile n) (b : Fin n)
    [DecidablePred (selectedBirthBlock (hD := hD) P)] :
    selectedCoframeValuation c
      (originalMap ((coframeBirthBlock (actualBirthPlacement P) hh b).det)) =
      exp (-(if selectedBirthBlock (hD := hD) P b then 1 else 0 : ℤ)) := by
  let f := (coframeBirthBlock (actualBirthPlacement P) hh b).det
  by_cases hselected : selectedBirthBlock (hD := hD) P b
  · rw [ite_eq_left hselected]
    by_cases hb : ∃ i : Fin n, (actualBirthPlacement P).block i = b
    · obtain ⟨i, rfl⟩ := hb
      have hs := hselected
      unfold selectedBirthBlock at hs
      rw [actual_birth_block_det P i] at hs
      have hpos : P.zeta i.castSucc < P.xi i.succ := by
        by_contra hn
        have he : P.xi i.succ = P.zeta i.castSucc := by
          have := P.zeta_le_xi_succ i
          omega
        rw [interior_empty_block_det P i he] at hs
        exact (irreducible_cellSchur hD).not_dvd_one hs
      have hval := ((dvd_originalBlock_iff (hD := hD) P i hpos).mp hs).symm
      rw [actual_birth_block_det P i, originalBlock_det_eq_cellSchur P i hpos, hval,
        selected_coframe_valuation_prime]
    · have : IsEmpty {i // (actualBirthPlacement P).block i = b} :=
        ⟨fun i => hb ⟨i.val, i.property⟩⟩
      unfold selectedBirthBlock at hselected
      rw [Matrix.det_isEmpty] at hselected
      exact ((irreducible_cellSchur hD).not_dvd_one hselected).elim
  · rw [ite_eq_right hselected, neg_zero, WithZero.exp_zero]
    rw [selected_coframe_valuation_eq_int, intValuation_eq_one_iff, Polynomial.idealX_span,
      Ideal.mem_span_singleton]
    have hnd : ¬cellSchur D hD.1 ^ 1 ∣ f := by
      simpa only [pow_one, f, selectedBirthBlock] using hselected
    simpa only [pow_one, f] using (c.normalChart_prime_pow_dvd_iff f 1).not.mpr hnd

/-- The original right coframe in the original rational field satisfies the source
coefficient-occurrence cutoff at every positive connected prime. The matrix solve,
physical cut, and diagonal determinant weights are all produced from the profile. -/
theorem selected_physical_coframe_occurrence_cut {D : Diagram} {hD : IsConnectedSkew D}
    (c : SelectedCoordinate D hD) {n : ℕ} (P : Profile n) :
    letI : DecidablePred (selectedBirthBlock (hD := hD) P) := Classical.decPred _
    MixedCoefficientOccurrenceCut (coframePoleOrder (selectedCoframeValuation c))
      (physicalCoframe (birthProfileBeta P))
      (coframeBirthStartSet (actualBirthPlacement P) (selectedBirthBlock (hD := hD) P)).sort := by
  classical
  let F := birthProfileBeta P
  let x := coframeVecOf physicalCoframeLetters F
  have hM : properMatrixOf physicalCoframeLetters F =
      (jtMatrix (fun j : Fin n => P.xi j.succ) (fun j => P.zeta j.castSucc)).map originalMap := by
    ext i j
    exact (actual_hh_eq (P.xi i.succ - P.zeta j.castSucc)).symm
  have hdet : (properMatrixOf physicalCoframeLetters F).det ≠ 0 := by
    rw [hM]
    change (originalMap.mapMatrix (jtMatrix _ _)).det ≠ 0
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff _ originalMap_injective).mpr P.minor_ne_zero
  change MixedCoefficientOccurrenceCut (coframePoleOrder (selectedCoframeValuation c))
    (birthCoframe (actualBirthPlacement P) x) _
  apply coframe_occurrence_cut_of_block_solve (raw := hh) (φ := originalMap)
  · exact fun _ hz => hh_of_neg hz
  · exact selected_coframe_valuation_polynomial c
  · intro b
    exact selected_actual_block_valuation c P b
  · intro i
    have he := congrFun (properMatrix_mulVec_coframeVecOf physicalCoframeLetters F hdet) i
    rw [hM, Matrix.mulVec, dotProduct] at he
    change (∑ j, originalMap (hh (P.xi i.succ - P.zeta j.castSucc)) * x j) =
      -letterOf physicalCoframeLetters (P.xi i.succ - P.zeta (Fin.last n)) at he
    rw [P.zeta_last, sub_zero, ← actual_hh_eq] at he
    simpa only [actualBirthPlacement, actual_col_lit] using he

end ActualProfile

section CoherentUnit

open MvPolynomial
open SkewAreaInduction
open SkewCoframeRigidity.Coframe
open IsDedekindDomain.HeightOneSpectrum

private def unitSplitIndex (i : ℕ) : ℕ+ := ⟨i + 1, Nat.succ_pos _⟩

private theorem unitSplitIndex_injective : Function.Injective unitSplitIndex := by
  intro i j h
  have hv := congrArg (fun a : ℕ+ => (a : ℕ)) h
  change i + 1 = j + 1 at hv
  omega

private noncomputable def coherentUnitChart : CohRing →+*
    Polynomial (OtherField (1 : ℕ+)) :=
  (splitOverField (1 : ℕ+)).comp (MvPolynomial.rename unitSplitIndex).toRingHom

private theorem coherentUnitChart_injective : Function.Injective coherentUnitChart :=
  (splitOverField_injective 1).comp (MvPolynomial.rename_injective _ unitSplitIndex_injective)

private noncomputable def coherentUnitFieldMap : CohField →+*
    FractionRing (Polynomial (OtherField (1 : ℕ+))) :=
  IsFractionRing.lift (g := (algebraMap _ _).comp coherentUnitChart)
    ((IsFractionRing.injective _ _).comp coherentUnitChart_injective)

/-- The X-adic valuation in the coherent unit coordinate.  It is on the raw field with
independent `ν=H₀`, not on the field in which the physical unit has been fixed to one. -/
noncomputable def coherentUnitValuation : Valuation CohField ℤᵐ⁰ :=
  ((Polynomial.idealX (OtherField (1 : ℕ+))).valuation _).comap coherentUnitFieldMap

private theorem coherent_valuation_polynomial (f : CohRing) :
    coherentUnitValuation (algebraMap CohRing CohField f) =
      (Polynomial.idealX (OtherField (1 : ℕ+))).intValuation (coherentUnitChart f) := by
  unfold coherentUnitValuation
  rw [Valuation.comap_apply, coherentUnitFieldMap, IsFractionRing.lift_algebraMap]
  exact valuation_of_algebraMap _ _

private theorem coherent_unit_chart_zero :
    coherentUnitChart (MvPolynomial.X 0) = Polynomial.X := by
  have h : unitSplitIndex 0 = (1 : ℕ+) := by rfl
  simp [coherentUnitChart, splitOverField, h]

/-- A real scalar unit contributes one at the coherent normal prime. -/
theorem coherent_unit_valuation_pivot : coherentUnitValuation (cohLetters 0) = exp (-1 : ℤ) := by
  rw [cohLetters, coherent_valuation_polynomial, coherent_unit_chart_zero, polynomial_valuation_X]

private theorem unit_intValuation_map {K L : Type*} [Field K] [Field L]
    (e : K →+* L) (f : Polynomial K) :
    (Polynomial.idealX L).intValuation (f.map e) =
      (Polynomial.idealX K).intValuation f := by
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨q, hq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf 0
  simp only [map_zero, sub_zero] at hq hnd
  have hu : (Polynomial.idealX K).intValuation q = 1 := by
    rwa [intValuation_eq_one_iff, Polynomial.idealX_span, Ideal.mem_span_singleton]
  have hmap : (Polynomial.idealX L).intValuation (q.map e) = 1 := by
    rw [intValuation_eq_one_iff, Polynomial.idealX_span, Ideal.mem_span_singleton,
      Polynomial.X_dvd_iff, Polynomial.coeff_map]
    exact (map_ne_zero_iff _ e.injective).2 (Polynomial.X_dvd_iff.not.mp hnd)
  conv_lhs => rw [hq]
  conv_rhs => rw [hq]
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    map_mul, map_pow, map_mul, map_pow, hmap, hu,
    polynomial_valuation_X, polynomial_valuation_X]

/-- Renaming the independent coherent generators into the original alphabet,
with the coherent unit sent to `h₁`, preserves every polynomial normal order. -/
theorem coherent_unit_valuation_of_rename (e : ℕ → ℕ+) (he : Function.Injective e)
    (h₀ : e 0 = (1 : ℕ+)) (f : CohRing) :
    (Polynomial.idealX (OtherField (1 : ℕ+))).intValuation
      (splitOverField 1 (MvPolynomial.rename e f)) =
        coherentUnitValuation (algebraMap CohRing CohField f) := by
  let ρ : {j : ℕ+ // j ≠ (1 : ℕ+)} → {j : ℕ+ // j ≠ (1 : ℕ+)} := fun j =>
    ⟨e ((j.val : ℕ) - 1), fun hj => j.property (by
      have hz := he (hj.trans h₀.symm)
      apply Subtype.ext
      have hp := j.val.pos
      change (j.val : ℕ) = 1
      omega)⟩
  have hρ : Function.Injective ρ := by
    intro i j h
    have hh := he (congrArg Subtype.val h)
    have hi := i.val.pos
    have hj := j.val.pos
    apply Subtype.ext
    apply Subtype.ext
    change (i.val : ℕ) = (j.val : ℕ)
    omega
  let ι : OtherField (1 : ℕ+) →+* OtherField (1 : ℕ+) :=
    IsFractionRing.lift (g := (algebraMap _ _).comp (MvPolynomial.rename ρ).toRingHom)
      ((IsFractionRing.injective (OtherPolynomial 1) (OtherField 1)).comp
        (MvPolynomial.rename_injective (R := ℚ) ρ hρ))
  have hX : splitOverField 1 (MvPolynomial.X (1 : ℕ+)) = Polynomial.X := by
    simp [splitOverField]
  have hchart : (splitOverField 1).comp (MvPolynomial.rename e).toRingHom =
      (Polynomial.mapRingHom ι).comp coherentUnitChart := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [coherentUnitChart, splitOverField, splitGenerator]
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      change (r : OtherField (1 : ℕ+)) = ι (r : OtherField (1 : ℕ+))
      exact (map_ratCast ι r).symm
    · intro j
      by_cases hj : j = 0
      · subst j
        simp [h₀, coherent_unit_chart_zero, hX]
      · have hjs : unitSplitIndex j ≠ (1 : ℕ+) := by
          intro heq
          have h := congrArg (fun k : ℕ+ => (k : ℕ)) heq
          change j + 1 = 1 at h
          omega
        have hje : e j ≠ (1 : ℕ+) := fun hej => hj (he (hej.trans h₀.symm))
        have hr : ρ ⟨unitSplitIndex j, hjs⟩ = ⟨e j, hje⟩ := by
          apply Subtype.ext
          change e (j + 1 - 1) = e j
          simp
        have hOther (a : ℕ+) (ha : a ≠ (1 : ℕ+)) :
            splitOverField 1 (MvPolynomial.X a) =
              Polynomial.C (algebraMap (OtherPolynomial 1) (OtherField 1)
                (MvPolynomial.X ⟨a, ha⟩)) := by
          simp [splitOverField, splitGenerator_other _ _ ha]
        change splitOverField 1 (MvPolynomial.rename e (MvPolynomial.X j)) =
          (splitOverField 1 (MvPolynomial.rename unitSplitIndex (MvPolynomial.X j))).map ι
        rw [MvPolynomial.rename_X, MvPolynomial.rename_X, hOther _ hje, hOther _ hjs,
          Polynomial.map_C]
        apply congrArg Polynomial.C
        symm
        unfold ι
        rw [IsFractionRing.lift_algebraMap]
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          MvPolynomial.rename_X, hr]
  rw [show splitOverField 1 (MvPolynomial.rename e f) = (coherentUnitChart f).map ι from
    RingHom.congr_fun hchart f, unit_intValuation_map, coherent_valuation_polynomial]

private def unitOtherIndex (i : ℕ+) : {j : ℕ+ // j ≠ (1 : ℕ+)} :=
  ⟨unitSplitIndex i, fun h => by
    have hv := congrArg (fun a : ℕ+ => (a : ℕ)) h
    change (i : ℕ) + 1 = 1 at hv
    have := i.pos
    omega⟩

private theorem unitOtherIndex_injective : Function.Injective unitOtherIndex :=
  fun _ _ h => Subtype.ext (unitSplitIndex_injective (congrArg Subtype.val h))

private noncomputable def unitPositiveAlphabet : Lambda →+* OtherField (1 : ℕ+) :=
  (algebraMap _ _).comp (MvPolynomial.rename unitOtherIndex).toRingHom

private theorem unitPositiveAlphabet_injective : Function.Injective unitPositiveAlphabet :=
  (IsFractionRing.injective _ _).comp (MvPolynomial.rename_injective _ unitOtherIndex_injective)

private noncomputable def unitBirthRaw (z : ℤ) : CohRing :=
  if z < 0 then 0 else MvPolynomial.X z.toNat

private noncomputable def unitChartConstant : CohRing →+* OtherField (1 : ℕ+) :=
  Polynomial.constantCoeff.comp coherentUnitChart

private theorem unitChartConstant_raw (z : ℤ) :
    unitChartConstant (unitBirthRaw z) = if 0 < z then unitPositiveAlphabet (hh z) else 0 := by
  by_cases hz : 0 < z
  · let j : ℕ+ := ⟨z.toNat, by omega⟩
    have hj : (j : ℤ) = z := Int.toNat_of_nonneg hz.le
    have hjN : unitSplitIndex j ≠ (1 : ℕ+) := (unitOtherIndex j).property
    rw [ite_eq_left hz, unitBirthRaw, ite_eq_right (not_lt_of_ge hz.le), ← hj, hh_pnat]
    change unitChartConstant (MvPolynomial.X (j : ℕ)) = _
    simp [unitChartConstant, coherentUnitChart, unitPositiveAlphabet, splitOverField,
      splitGenerator_other, hjN, unitOtherIndex]
  · rcases lt_or_eq_of_le (le_of_not_gt hz) with h | rfl
    · simp [unitBirthRaw, h, hz]
    · simp [unitBirthRaw, unitChartConstant, coherent_unit_chart_zero]

private theorem positive_top_det_ne_zero {n : ℕ} (P : SkewGluing.Profile n) :
    (ordinaryTopBoard P).det ≠ 0 := by
  rw [← profile_ordinary_top_eq_det]
  let d := SkewGluing.betaMon P.xi P.zeta
  have hdegree : d.degree = n + 1 := by
    have h (i : Fin (n + 1)) : 0 < (P.xi i - P.zeta i).toNat := by
      have he := P.xi_sub_zeta i
      have hp : (0 : ℤ) < (P.r i : ℤ) := by exact_mod_cast P.r_pos i
      omega
    change (Finsupp.degree : (ℕ+ →₀ ℕ) →+ ℕ)
      (∑ i : Fin (n + 1), SkewGluing.hExp (P.xi i - P.zeta i).toNat) = n + 1
    rw [map_sum]
    simp [SkewGluing.hExp, h, Finsupp.degree_single]
  intro hz
  have hc := congrArg (fun f : Lambda => f.coeff d) hz
  rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left hdegree,
    SkewGluing.Profile.schur_eq_betaDet] at hc
  have hco := (SkewGluing.betaDet_extremal P.xi_strictAnti P.zeta_strictAnti
    (fun i => by have := P.xi_sub_zeta i; omega)).1
  exact one_ne_zero (hco.symm.trans (by simpa using hc))

private theorem unit_positive_slice_constant_det {n : ℕ} (P : Profile n) {a m : ℕ}
    (h : a + m < n)
    (hblock : ∀ i, interiorBlock P (interiorSliceIndex a m h i) =
      interiorBlock P (interiorSliceIndex a m h 0))
    (hne : P.zeta (interiorSliceIndex a m h 0).castSucc <
      P.xi (interiorSliceIndex a m h 0).succ) :
    unitChartConstant (Matrix.of (fun i j : Fin (m + 1) =>
      unitBirthRaw (P.xi (interiorSliceIndex a m h i).succ -
        P.zeta (interiorSliceIndex a m h j).castSucc))).det ≠ 0 := by
  let Q := interiorSliceProfile P a m h hblock hne
  rw [RingHom.map_det]
  have he : unitChartConstant.mapMatrix (Matrix.of (fun i j : Fin (m + 1) =>
      unitBirthRaw (P.xi (interiorSliceIndex a m h i).succ -
        P.zeta (interiorSliceIndex a m h j).castSucc))) =
      unitPositiveAlphabet.mapMatrix (ordinaryTopBoard (birthGluingProfile Q)) := by
    ext i j
    obtain ⟨hxi, hzeta⟩ := interiorSliceProfile_beta P a m h hblock hne
    have hdiff : P.xi (interiorSliceIndex a m h i).succ -
        P.zeta (interiorSliceIndex a m h j).castSucc = Q.xi i - Q.zeta j := by
      unfold Q
      rw [hxi, hzeta]
      change _ = (_ - _) - (_ - _)
      ring
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, unitChartConstant_raw,
      hdiff, ordinaryTopBoard, rawIndex]
    change (if 0 < Q.xi i - Q.zeta j then unitPositiveAlphabet (hh (Q.xi i - Q.zeta j)) else 0) =
      unitPositiveAlphabet (if 0 < Q.xi i - Q.zeta j then hh (Q.xi i - Q.zeta j) else 0)
    split_ifs <;> simp
  rw [he, ← RingHom.map_det]
  exact (map_ne_zero_iff _ unitPositiveAlphabet_injective).mpr
    (positive_top_det_ne_zero (birthGluingProfile Q))

/-- The selected scalar components are the actual common unit at the least-column seat,
not every row or column sharing a label inside a positive component. -/
def coherentUnitBirthBlock {n : ℕ} (P : Profile n) (b : Fin n) : Prop :=
  (actualBirthPlacement P).block b.rev = b ∧
    P.xi b.rev.succ = P.zeta b.rev.castSucc

private theorem coherent_actual_block_valuation {n : ℕ} (P : Profile n) (b : Fin n)
    [DecidablePred (coherentUnitBirthBlock P)] :
    coherentUnitValuation (algebraMap CohRing CohField
      ((coframeBirthBlock (actualBirthPlacement P) unitBirthRaw b).det)) =
      exp (-(if coherentUnitBirthBlock P b then 1 else 0 : ℤ)) := by
  by_cases hb : ∃ i : Fin n, (actualBirthPlacement P).block i = b
  · obtain ⟨i, rfl⟩ := hb
    rw [actual_birth_block_det_raw P i]
    have hLast := last_block_label P i
    have hlast : interiorBlockLast P (interiorBlockLast P i) = interiorBlockLast P i :=
      le_antisymm (block_last_mono P hLast.le) (block_last_mono P hLast.ge)
    have hUnit : coherentUnitBirthBlock P ((actualBirthPlacement P).block i) ↔
        P.xi i.succ = P.zeta i.castSucc := by
      unfold coherentUnitBirthBlock
      have hseat : (actualBirthPlacement P).block i = (interiorBlockLast P i).rev := rfl
      rw [hseat, Fin.rev_rev]
      have hfixed : (actualBirthPlacement P).block (interiorBlockLast P i) =
          (interiorBlockLast P i).rev := congrArg Fin.rev hlast
      rw [hfixed]
      constructor
      · rintro ⟨_, hu⟩
        have hi := interior_empty_row_isolated P _ hu i hLast.symm
        exact (congrArg (fun j : Fin n => P.xi j.succ = P.zeta j.castSucc) hi).mpr hu
      · intro hu
        have hi := interior_empty_row_isolated P _ hu _ hLast
        exact ⟨rfl, (congrArg (fun j : Fin n => P.xi j.succ = P.zeta j.castSucc) hi).mpr hu⟩
    by_cases hu : P.xi i.succ = P.zeta i.castSucc
    · rw [ite_eq_left (hUnit.mpr hu)]
      let : Unique {j : Fin n // interiorBlock P j = interiorBlock P i} :=
        ⟨⟨⟨i, rfl⟩⟩, fun j => Subtype.ext (interior_empty_row_isolated P i hu j.val j.property)⟩
      rw [Matrix.det_unique]
      change coherentUnitValuation (algebraMap _ _ (unitBirthRaw (P.xi i.succ -
        P.zeta i.castSucc))) = _
      rw [hu, sub_self]
      exact coherent_unit_valuation_pivot
    · rw [ite_eq_right (fun h => hu (hUnit.mp h)), neg_zero, WithZero.exp_zero]
      rw [coherent_valuation_polynomial, intValuation_eq_one_iff, Polynomial.idealX_span,
        Ideal.mem_span_singleton]
      intro hd
      have hzero := (Polynomial.X_dvd_iff.mp hd)
      let T := (Matrix.of fun j k : Fin n => unitBirthRaw (P.xi j.succ - P.zeta k.castSucc)).toSquareBlock
        (interiorBlock P) (interiorBlock P i)
      have hpre : P.zeta i.castSucc < P.xi i.succ :=
        lt_of_le_of_ne (P.zeta_le_xi_succ i) (Ne.symm hu)
      have hConst : unitChartConstant T.det ≠ 0 := by
        rw [← Matrix.det_reindex_self (interiorBlockIndexEquiv P i).symm]
        exact unit_positive_slice_constant_det P (interiorBlock_interval_bound P i)
          (interiorBlock_slice_same P i) (interiorBlock_first_nonempty P i hpre)
      exact hConst hzero
  · have : IsEmpty {j // (actualBirthPlacement P).block j = b} :=
      ⟨fun j => hb ⟨j.val, j.property⟩⟩
    have hn : ¬coherentUnitBirthBlock P b := fun h => hb ⟨b.rev, h.1⟩
    rw [Matrix.det_isEmpty, map_one, map_one, ite_eq_right hn, neg_zero, WithZero.exp_zero]

/-- The genuine coherent coframe satisfies the source occurrence cutoff at `ν=H₀`; the
selected list consists exactly of the actual isolated unit blocks. -/
theorem coherent_physical_coframe_occurrence_cut {n : ℕ} (P : Profile n) :
    letI : DecidablePred (coherentUnitBirthBlock P) := Classical.decPred _
    MixedCoefficientOccurrenceCut (coframePoleOrder coherentUnitValuation)
      (coframe (birthProfileBeta P))
      (coframeBirthStartSet (actualBirthPlacement P) (coherentUnitBirthBlock P)).sort := by
  classical
  let F := birthProfileBeta P
  let x := coframeVecOf cohLetters F
  have hraw (z : ℤ) : algebraMap CohRing CohField (unitBirthRaw z) = letterOf cohLetters z := by
    by_cases hz : z < 0
    · rw [unitBirthRaw, ite_eq_left hz, map_zero, letterOf_of_neg _ hz]
    · rw [unitBirthRaw, ite_eq_right hz, letterOf_of_nonneg _ (le_of_not_gt hz)]
      rfl
  have hdet : (properMatrixOf cohLetters F).det ≠ 0 :=
    properDet_cohLetters_ne_zero (profileBetaDiagram_connected (birthGluingProfile P))
  change MixedCoefficientOccurrenceCut (coframePoleOrder coherentUnitValuation)
    (birthCoframe (actualBirthPlacement P) x) _
  apply coframe_occurrence_cut_of_block_solve (raw := unitBirthRaw)
    (φ := algebraMap CohRing CohField)
  · exact fun z hz => ite_eq_left hz
  · intro f
    rw [coherent_valuation_polynomial]
    exact intValuation_le_one _ _
  · intro b
    exact coherent_actual_block_valuation P b
  · intro i
    have he := congrFun (properMatrix_mulVec_coframeVecOf cohLetters F hdet) i
    rw [Matrix.mulVec, dotProduct] at he
    change (∑ j, letterOf cohLetters (P.xi i.succ - P.zeta j.castSucc) * x j) =
      -letterOf cohLetters (P.xi i.succ - P.zeta (Fin.last n)) at he
    rw [P.zeta_last, sub_zero] at he
    simpa only [actualBirthPlacement, actual_col_lit, hraw] using he

end CoherentUnit

section FreshGain

variable {E : Type*} [Field E]

/-- The only crossing carrying the fresh raw is the actual last row of the new block
against the least column of the preceding selected block.  After removing the previous
nonzero factor, differentiating the normalized gain sees just that entry. -/
theorem coframe_fresh_crossing_gain_ne_zero
    {I J : Type*} [Fintype I] [Fintype J]
    (δ : E →+ E) (hprod : ∀ x y : E, δ (x * y) = x * δ y + y * δ x)
    (raw : ℤ → E) (row : I → ℤ) (col : J → ℤ) (t : I) (r : J)
    (hrmax : ∀ i ≠ t, row i < row t) (hcmin : ∀ j ≠ r, col r < col j)
    (hraw : ∀ z, δ (raw z) = if z = row t - col r then 1 else 0)
    (left : I → E) (g : J → E) (a old : E)
    (hLeft : ∀ i, δ (left i) = 0) (hg : ∀ j, δ (g j) = 0)
    (ha : δ a = 0) (hTop : left t ≠ 0) (hgr : g r = 1) (hold : old ≠ 0) :
    old * ((∑ i, ∑ j, left i * raw (row i - col j) * g j) + a) ≠ 0 := by
  classical
  have hs : ∀ i j, row i - col j = row t - col r ↔ i = t ∧ j = r := by
    intro i j
    constructor
    · intro h
      have hi : row i ≤ row t := by
        by_cases he : i = t
        · simp [he]
        · exact (hrmax i he).le
      have hj : col r ≤ col j := by
        by_cases he : j = r
        · simp [he]
        · exact (hcmin j he).le
      constructor
      · by_contra he
        have := hrmax i he
        omega
      · by_contra he
        have := hcmin j he
        omega
    · rintro ⟨rfl, rfl⟩
      rfl
  apply mul_ne_zero hold
  intro hzero
  have hderiv : δ ((∑ i, ∑ j, left i * raw (row i - col j) * g j) + a) = left t := by
    rw [map_add, ha, add_zero, map_sum]
    simp only [map_sum, hprod, hLeft, hg, hraw, hs, mul_zero,
      add_zero, zero_add, mul_ite, mul_one]
    rw [Finset.sum_eq_single t]
    · rw [Finset.sum_eq_single r]
      · simp [hgr]
      · intro j _ hj
        simp [hj]
      · simp
    · intro i _ hi
      simp [hi]
    · simp
  rw [hzero, map_zero] at hderiv
  exact hTop hderiv.symm

open SkewCornerDescent.Matrix.SelectedCoordinate

/-- The fresh-raw test in the actual `SelectedCoordinate` residue field.  This does not
require the previous gain `old` to omit the fresh generator.  Independence is tested
on the normalized ratios and residue row after the previous factor is removed. -/
theorem selected_coframe_fresh_gain_ne_zero {D : Diagram} {hD : IsConnectedSkew D}
    (c : SelectedCoordinate D hD) {I J : Type*}
    [Fintype I] [Fintype J]
    (row : I → ℤ) (col : J → ℤ) (t : I) (r : J)
    (hrmax : ∀ i ≠ t, row i < row t) (hcmin : ∀ j ≠ r, col r < col j)
    (j : ℕ+) (hj : c.top < j) (hraw : (j : ℤ) = row t - col r)
    (left : I → OtherField c.top) (g : J → OtherField c.top) (a old : OtherField c.top)
    (hLeft : ∀ i, residueGeneratorDeriv c.top ⟨j, ne_of_gt hj⟩ (left i) = 0)
    (hg : ∀ k, residueGeneratorDeriv c.top ⟨j, ne_of_gt hj⟩ (g k) = 0)
    (ha : residueGeneratorDeriv c.top ⟨j, ne_of_gt hj⟩ a = 0)
    (hTop : left t ≠ 0) (hgr : g r = 1) (hold : old ≠ 0) :
    old * ((∑ i, ∑ k, left i * c.residueMap (hh (row i - col k)) * g k) + a) ≠ 0 := by
  let δ₀ := residueGeneratorDeriv c.top ⟨j, ne_of_gt hj⟩
  let dhom : OtherField c.top →+ OtherField c.top := δ₀.toLinearMap.toAddMonoidHom
  refine coframe_fresh_crossing_gain_ne_zero dhom ?_ (fun z => c.residueMap (hh z))
    row col t r hrmax hcmin ?_ left g a old ?_ ?_ ?_ hTop hgr hold
  · intro x y
    change δ₀ (x * y) = x * δ₀ y + y * δ₀ x
    simpa only [smul_eq_mul] using δ₀.leibniz x y
  · intro z
    change δ₀ (c.residueMap (hh z)) = _
    dsimp only [δ₀]
    rw [c.residue_hh_higher_derivative j hj z, hraw]
  · intro i; exact hLeft i
  · intro k; exact hg k
  · exact ha

variable [Algebra ℚ E]

/-- Fresh-generator independence propagates through the whole preceding regular
solve once its incoming vector is independent.  The differentiated coupling is
not dropped before the actual raw-index comparison. -/
theorem coframe_regular_solve_fixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (δ : Derivation ℚ E E) (A : Matrix ι ι E) (x y : ι → E)
    (hA : ∀ i j, δ (A i j) = 0) (hy : ∀ i, δ (y i) = 0)
    (hunit : IsUnit A.det) (hsolve : A *ᵥ x = y) : ∀ i, δ (x i) = 0 := by
  let u : ι → E := fun i => δ (x i)
  have hu : A *ᵥ u = 0 := by
    funext i
    have he := congrArg δ (congrFun hsolve i)
    rw [hy i, Matrix.mulVec, dotProduct, map_sum] at he
    change (∑ j, δ (A i j * x j)) = 0 at he
    simpa only [Matrix.mulVec, dotProduct, u, Derivation.leibniz, smul_eq_mul, hA,
      mul_zero, zero_add, add_zero, Pi.zero_apply] using he
  have he : u = 0 := by
    have he' := congrArg (fun z => A⁻¹ *ᵥ z) hu
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at he'
    exact he'
  intro i
  exact congrFun he i

/-- Every entry of a preceding actual regular block fixes the next fresh variable.
The row is strictly before the new last row and the column is no earlier than the
preceding selected least column. -/
theorem selected_coframe_preceding_entry_fixed {D : Diagram} {hD : IsConnectedSkew D}
    (c : SelectedCoordinate D hD) (j : ℕ+) (hj : c.top < j) {t r a b : ℤ}
    (hraw : (j : ℤ) = t - r) (ha : a < t) (hb : r ≤ b) :
    residueGeneratorDeriv c.top ⟨j, ne_of_gt hj⟩ (c.residueMap (hh (a - b))) = 0 := by
  rw [c.residue_hh_higher_derivative j hj, ite_eq_right (by omega)]

/-- In the coherent unit chart, a positive fresh physical raw still has its own
derivative.  The unit variable contributes zero to this residue calculation. -/
theorem coherent_unit_residue_fresh_derivative (j : ℕ+) (z : ℤ) :
    residueGeneratorDeriv (1 : ℕ+) (unitOtherIndex j) (unitChartConstant (unitBirthRaw z)) =
      if z = (j : ℤ) then 1 else 0 := by
  rw [unitChartConstant_raw]
  by_cases hz : 0 < z
  · let k : ℕ+ := ⟨z.toNat, by omega⟩
    have hk : (k : ℤ) = z := Int.toNat_of_nonneg hz.le
    rw [ite_eq_left hz, ← hk, hh_pnat]
    have hm : unitPositiveAlphabet (MvPolynomial.X k) =
        residueGenerator (1 : ℕ+) (unitOtherIndex k) := by
      simp [unitPositiveAlphabet, residueGenerator]
    rw [hm, residueGeneratorDeriv_generator]
    have hidx : unitOtherIndex k = unitOtherIndex j ↔ (k : ℤ) = (j : ℤ) := by
      constructor
      · intro he
        exact congrArg (fun p : ℕ+ => (p : ℤ)) (unitOtherIndex_injective he)
      · intro he
        have hk : k = j := by exact_mod_cast he
        exact congrArg unitOtherIndex hk
    simp only [hidx, eq_comm]
  · have hneq : z ≠ (j : ℤ) := by
      intro he
      have hp : (0 : ℤ) < (j : ℤ) := by exact_mod_cast j.pos
      omega
    rw [ite_eq_right hz, map_zero, ite_eq_right hneq]

end FreshGain

section ExactFirst

variable {K : Type*} [Field K]

/-- The physical order bound excludes the chosen order at every earlier coefficient. -/
theorem coframe_order_lt_before_placed_start
    (v : Valuation K ℤᵐ⁰) (g : Polynomial K) {xs : List ℤ}
    (hcut : MixedCoefficientOccurrenceCut (coframePoleOrder v) g xs)
    (hsort : xs.Pairwise (· ≤ ·)) {k d : ℕ} (hk : 0 < k) (hk' : k ≤ xs.length)
    (hd : (d : ℤ) < mixedBirthAt xs k) : coframePoleOrder v (g.coeff d) < k := by
  by_contra h
  obtain ⟨hn, hdeg⟩ := hcut d
  let n := coframePoleOrder v (g.coeff d)
  have hkn : k ≤ n := le_of_not_gt h
  have hn0 : 0 < n := hk.trans_le hkn
  have hat (j : ℕ) (hj : 0 < j) : mixedBirthAt xs j = xs.getD (j - 1) 0 := by
    cases j with
    | zero => omega
    | succ _ => rfl
  have hki : k - 1 < xs.length := by omega
  have hni : n - 1 < xs.length := by omega
  have ha : xs.getD (k - 1) 0 ≤ xs.getD (n - 1) 0 := by
    rw [List.getD_eq_get xs 0 ⟨k - 1, hki⟩, List.getD_eq_get xs 0 ⟨n - 1, hni⟩]
    exact hsort.rel_get_of_le (show (⟨k - 1, hki⟩ : Fin xs.length) ≤ ⟨n - 1, hni⟩ by
      change k - 1 ≤ n - 1
      omega)
  rw [hat k hk] at hd
  change mixedBirthAt xs n ≤ (d : ℤ) at hdeg
  rw [hat n hn0] at hdeg
  omega

open IsDedekindDomain.HeightOneSpectrum
open SkewCornerDescent.Matrix.SelectedCoordinate

private theorem selected_regular_nonzero_residue_valuation {D : Diagram}
    {hD : IsConnectedSkew D} (c : SelectedCoordinate D hD) (f : Lambda)
    (hf : c.residueMap f ≠ 0) :
    selectedCoframeValuation c (originalMap f) = 1 := by
  rw [selected_coframe_valuation_eq_int, intValuation_eq_one_iff, Polynomial.idealX_span,
    Ideal.mem_span_singleton]
  have hn : ¬ cellSchur D hD.1 ∣ f := fun h => hf ((c.residueMap_eq_zero_iff f).mpr h)
  have hnd : ¬cellSchur D hD.1 ^ 1 ∣ f := by
    simpa only [pow_one] using hn
  simpa only [pow_one] using (c.normalChart_prime_pow_dvd_iff f 1).not.mpr hnd

/-- A nonzero actual cleared residue proves exact order, rather than merely a lower estimate.
The supplied equality is the cleared physical coefficient, not a specialization of a
singular inverse. -/
theorem selected_coframe_pole_order_of_cleared_fraction {D : Diagram}
    {hD : IsConnectedSkew D} (c : SelectedCoordinate D hD) (x : actualField)
    (k : ℕ) (f y : Lambda) (hf : c.residueMap f ≠ 0) (hy : c.residueMap y ≠ 0)
    (hclear : originalMap (cellSchur D hD.1) ^ k * x = originalMap f / originalMap y) :
    coframePoleOrder (selectedCoframeValuation c) x = k := by
  let v := selectedCoframeValuation c
  have h : selectedCoframeValuation c (originalMap (cellSchur D hD.1) ^ k * x) =
      selectedCoframeValuation c (originalMap f / originalMap y) :=
    congrArg (fun a => selectedCoframeValuation c a) hclear
  rw [map_mul, map_pow, map_div₀, selected_coframe_valuation_prime,
    selected_regular_nonzero_residue_valuation c f hf,
    selected_regular_nonzero_residue_valuation c y hy, div_one, ← WithZero.exp_nsmul] at h
  change exp (k • (-1 : ℤ)) * v x = 1 at h
  have hx : v x ≠ 0 := by
    intro hx
    rw [hx, mul_zero] at h
    exact zero_ne_one h
  have hl := congrArg (fun u : ℤᵐ⁰ => log u) h
  rw [WithZero.log_mul WithZero.exp_ne_zero hx, WithZero.log_exp, WithZero.log_one] at hl
  have hl' : log (v x) = (k : ℤ) := by simp only [nsmul_eq_mul] at hl; omega
  change (log (v x)).toNat = k
  simp [hl']

end ExactFirst

section ConnectedCramer

open SkewAreaInduction
open IsDedekindDomain.HeightOneSpectrum
open SkewCornerDescent.Matrix.SelectedCoordinate

/-- Reorder the Cramer column replacement by moving the new zero column to the end of
the decreasing physical column list. All other columns retain their relative order. -/
def coframeCreationCols {n : ℕ} (cols : Fin (n + 1) → ℤ) (k : Fin (n + 1)) :
    Fin (n + 1) → ℤ := Fin.lastCases 0 (fun j => cols (k.succAbove j))

/-- At the actual start of the newest component, the numerator in Cramer's rule becomes
an actual connected profile. Across earlier seams the new adjacent inequality is the old
weak ordered inequality; after the replaced seat it is the connected last-block inequality. -/
def connectedCramerPair {n : ℕ} (rows cols : Fin (n + 1) → ℤ)
    (hr : StrictAnti rows) (hc : StrictAnti cols) (hcol : ∀ i, 0 < cols i)
    (hweak : ∀ i, cols i ≤ rows i) (k : Fin (n + 1))
    (htop : ∀ j : Fin n, j.castSucc < k → cols j.castSucc ≤ rows j.succ) :
    Profile.BetaPair n where
  xi := rows
  zeta := coframeCreationCols cols k
  xi_strictAnti := hr
  zeta_strictAnti := by
    intro i j hij
    obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt (hij.trans_le (Fin.le_last _)))
    induction j using Fin.lastCases with
    | last => simpa [coframeCreationCols] using hcol (k.succAbove a)
    | cast b =>
      simp only [coframeCreationCols, Fin.lastCases_castSucc]
      exact hc (Fin.strictMono_succAbove _ (Fin.castSucc_lt_castSucc_iff.mp hij))
  zeta_last := by simp [coframeCreationCols]
  zeta_le_xi_succ := by
    intro j
    simp only [coframeCreationCols, Fin.lastCases_castSucc]
    by_cases h : j.castSucc < k
    · rw [Fin.succAbove_of_castSucc_lt _ _ h]
      exact htop j h
    · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
      exact hweak j.succ
  xi_last_pos := (hcol _).trans_le (hweak _)

private def coframeCreationPerm {n : ℕ} (k : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquiv' (Fin.last n)).trans (finSuccEquiv' k).symm

private theorem coframeCreationPerm_last {n : ℕ} (k : Fin (n + 1)) :
    coframeCreationPerm k (Fin.last n) = k := by
  simp [coframeCreationPerm]

private theorem coframeCreationPerm_cast {n : ℕ} (k : Fin (n + 1)) (j : Fin n) :
    coframeCreationPerm k j.castSucc = k.succAbove j := by
  simp [coframeCreationPerm, finSuccEquiv'_last_apply_castSucc]

/-- The actual Cramer replacement matrix becomes the connected numerator after only a
column permutation. This identity holds for the physical and coherent alphabets alike. -/
theorem coframe_cramer_column_reorder {R : Type*} [CommRing R] {n : ℕ}
    (raw : ℤ → R) (rows cols : Fin (n + 1) → ℤ) (k : Fin (n + 1)) :
    ((Matrix.of (fun i j => raw (rows i - cols j))).updateCol k (fun i => raw (rows i))).submatrix
        id (coframeCreationPerm k) =
      Matrix.of (fun i j => raw (rows i - coframeCreationCols cols k j)) := by
  ext i j
  induction j using Fin.lastCases with
  | last =>
    simp [Matrix.submatrix_apply, coframeCreationPerm_last,
      coframeCreationCols]
  | cast j =>
    simp [Matrix.submatrix_apply, coframeCreationPerm_cast,
      coframeCreationCols, Fin.succAbove_ne]

/-- The selected connected prime is absent from the original Cramer numerator of this
placed start: the numerator is connected and its span is strictly larger. This uses
the intact tied determinant, not its value after assigning independent copies of a raw. -/
theorem selected_coframe_cramer_residue_ne_zero {D : Diagram} {hD : IsConnectedSkew D}
    (c : SelectedCoordinate D hD) {n : ℕ} (rows cols : Fin (n + 1) → ℤ)
    (hr : StrictAnti rows) (hc : StrictAnti cols) (hcol : ∀ i, 0 < cols i)
    (hweak : ∀ i, cols i ≤ rows i) (k : Fin (n + 1))
    (htop : ∀ j : Fin n, j.castSucc < k → cols j.castSucc ≤ rows j.succ)
    (hspan : (c.top : ℤ) < rows 0) :
    c.residueMap
      (((jtMatrix rows cols).updateCol k (fun i => hh (rows i))).det) ≠ 0 := by
  let P := Profile.ofBetaPair (connectedCramerPair rows cols hr hc hcol hweak k htop)
  have hb := Profile.equivBetaPair.right_inv (connectedCramerPair rows cols hr hc hcol hweak k htop)
  have hxi : P.xi = rows := congrArg Profile.BetaPair.xi hb
  have hzeta : P.zeta = coframeCreationCols cols k := congrArg Profile.BetaPair.zeta hb
  have hn : cellSchur D hD.1 ≠ cellSchur P.cells P.isConnectedSkew_cells.1 := by
    intro h
    have hN := congrArg polynomialSpan h
    rw [polynomialSpan_cellSchur hD, polynomialSpan_cellSchur P.isConnectedSkew_cells,
      P.span_cells_eq_topVar, ← c.span_eq] at hN
    have he : (c.top : ℤ) = ((P.topVar : ℕ) : ℤ) :=
      congrArg (fun a : ℕ => (a : ℤ)) hN
    rw [P.topVar_coe, hxi] at he
    exact (ne_of_lt hspan) he
  intro hzero
  have hd := (c.residueMap_eq_zero_iff _).mp hzero
  have hp := Matrix.det_permute' (coframeCreationPerm k)
    ((jtMatrix rows cols).updateCol k (fun i => hh (rows i)))
  rw [show ((jtMatrix rows cols).updateCol k (fun i => hh (rows i))).submatrix
    id (coframeCreationPerm k) = jtMatrix P.xi P.zeta from
      by rw [hxi, hzeta]; exact coframe_cramer_column_reorder hh rows cols k] at hp
  rw [← schur_eq_det_jtMatrix, ← cellSchur_cells] at hp
  exact not_dvd_distinct_component hD P.isConnectedSkew_cells hn
    (hp ▸ dvd_mul_of_dvd_right hd _)

/-- The exact original coefficient of the complete prefix's creation solve at a
retained output seat. The source creation column is the true column at zero. -/
noncomputable def coframePrefixCreation {R K : Type*} [CommRing R] [Field K] {n : ℕ}
    (raw : ℤ → R) (φ : R →+* K) (rows cols : Fin (n + 1) → ℤ)
    (k : Fin (n + 1)) : K :=
  -(((Matrix.of (fun i j => raw (rows i - cols j))).map φ)⁻¹ *ᵥ
    (fun i => φ (raw (rows i)))) k

private theorem pole_order_eq_of_mul_val_one {K : Type*} [Field K]
    (v : Valuation K ℤᵐ⁰) {a x : K} {d : ℕ}
    (ha : v a = exp (-(d : ℤ))) (hx : v (a * x) = 1) :
    coframePoleOrder v x = d := by
  rw [map_mul, ha] at hx
  have hv : v x ≠ 0 := by
    intro h
    rw [h, mul_zero] at hx
    exact zero_ne_one hx
  have he := congrArg (fun u : ℤᵐ⁰ => log u) hx
  rw [WithZero.log_mul WithZero.exp_ne_zero hv, WithZero.log_exp, WithZero.log_one] at he
  have hl : log (v x) = (d : ℤ) := by omega
  simp [coframePoleOrder, hl]

/-- Cramer's rule computes the exact pole order at the last component's first seat
from the actual complete prefix denominator and connected numerator. -/
theorem coframe_prefix_creation_exact {R K : Type*} [CommRing R] [Field K] {n : ℕ}
    (raw : ℤ → R) (φ : R →+* K) (v : Valuation K ℤᵐ⁰)
    (rows cols : Fin (n + 1) → ℤ) (k : Fin (n + 1)) (d : ℕ)
    (hdet : v (φ (Matrix.of (fun i j => raw (rows i - cols j))).det) = exp (-(d : ℤ)))
    (hnum : v (φ ((Matrix.of (fun i j => raw (rows i - cols j))).updateCol k
      (fun i => raw (rows i))).det) = 1) :
    coframePoleOrder v (coframePrefixCreation raw φ rows cols k) = d := by
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of (fun i j => raw (rows i - cols j))
  let B := φ.mapMatrix A
  let b : Fin (n + 1) → K := fun i => φ (raw (rows i))
  have hB : B.det = φ A.det := (RingHom.map_det φ A).symm
  have hB0 : B.det ≠ 0 := by
    intro hb
    rw [← hB, hb, map_zero] at hdet
    exact WithZero.exp_ne_zero hdet.symm
  have he := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer B b
    (isUnit_iff_ne_zero.mpr hB0)) k
  change B.det * (B⁻¹ *ᵥ b) k = Matrix.cramer B b k at he
  rw [Matrix.cramer_apply] at he
  have hcol : B.updateCol k b = φ.mapMatrix (A.updateCol k (fun i => raw (rows i))) := by
    ext i j
    by_cases hj : j = k <;>
      simp [RingHom.mapMatrix_apply, Matrix.map_apply, B, b, hj]
  rw [hB, hcol, ← RingHom.map_det] at he
  apply pole_order_eq_of_mul_val_one v hdet
  change v (φ A.det * -((B⁻¹ *ᵥ b) k)) = 1
  rw [mul_neg, Valuation.map_neg, he]
  exact hnum

/-- Exact single-coframe birth in the selected connected positive chart. The geometric
prefix at the true end of the block supplies `htop` and determinant valuation; the
numerator proof uses irreducibility, not a possible cancellation of tied raw gains. -/
theorem selected_coframe_prefix_exact_birth {D : Diagram} {hD : IsConnectedSkew D}
    (c : SelectedCoordinate D hD) {n : ℕ} (rows cols : Fin (n + 1) → ℤ)
    (hr : StrictAnti rows) (hc : StrictAnti cols) (hcol : ∀ i, 0 < cols i)
    (hweak : ∀ i, cols i ≤ rows i) (k : Fin (n + 1)) (d : ℕ)
    (htop : ∀ j : Fin n, j.castSucc < k → cols j.castSucc ≤ rows j.succ)
    (hspan : (c.top : ℤ) < rows 0)
    (hdet : selectedCoframeValuation c (originalMap (jtMatrix rows cols).det) =
      exp (-(d : ℤ))) :
    coframePoleOrder (selectedCoframeValuation c)
      (coframePrefixCreation hh originalMap rows cols k) = d := by
  apply coframe_prefix_creation_exact hh originalMap (selectedCoframeValuation c)
    rows cols k d hdet
  apply selected_regular_nonzero_residue_valuation c
  exact selected_coframe_cramer_residue_ne_zero c rows cols hr hc hcol hweak k htop hspan

/-- A true connected Cramer numerator at a scalar unit remains nonzero at `ν=0`.
This is the rank-degree monomial of the connected numerator, not a specialization
in the fixed-unit physical field. -/
theorem coherent_unit_cramer_nonzero_constant {n : ℕ} (rows cols : Fin (n + 1) → ℤ)
    (hr : StrictAnti rows) (hc : StrictAnti cols) (hcol : ∀ i, 0 < cols i)
    (hweak : ∀ i, cols i ≤ rows i) (k : Fin (n + 1))
    (htop : ∀ j : Fin n, j.castSucc < k → cols j.castSucc ≤ rows j.succ) :
    unitChartConstant ((Matrix.of (fun i j => unitBirthRaw (rows i - cols j))).updateCol
      k (fun i => unitBirthRaw (rows i))).det ≠ 0 := by
  let P := Profile.ofBetaPair (connectedCramerPair rows cols hr hc hcol hweak k htop)
  have hb := Profile.equivBetaPair.right_inv (connectedCramerPair rows cols hr hc hcol hweak k htop)
  have hxi : P.xi = rows := congrArg Profile.BetaPair.xi hb
  have hzeta : P.zeta = coframeCreationCols cols k := congrArg Profile.BetaPair.zeta hb
  let M := (Matrix.of (fun i j => unitBirthRaw (rows i - cols j))).updateCol
    k (fun i => unitBirthRaw (rows i))
  have he := Matrix.det_permute' (coframeCreationPerm k) M
  rw [show M.submatrix id (coframeCreationPerm k) =
      Matrix.of (fun i j => unitBirthRaw (P.xi i - P.zeta j)) from
        by rw [hxi, hzeta]; exact coframe_cramer_column_reorder unitBirthRaw rows cols k] at he
  have hm : unitChartConstant.mapMatrix (Matrix.of (fun i j =>
      unitBirthRaw (P.xi i - P.zeta j))) =
      unitPositiveAlphabet.mapMatrix (ordinaryTopBoard (birthGluingProfile P)) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, unitChartConstant_raw,
      ordinaryTopBoard, rawIndex]
    change (if 0 < P.xi i - P.zeta j then unitPositiveAlphabet (hh (P.xi i - P.zeta j)) else 0) =
      unitPositiveAlphabet (if 0 < P.xi i - P.zeta j then hh (P.xi i - P.zeta j) else 0)
    split_ifs <;> simp
  intro hz
  have h := congrArg unitChartConstant he
  change unitChartConstant _ = _ at h
  rw [map_mul, show unitChartConstant M.det = 0 from hz, mul_zero, RingHom.map_det,
    hm, ← RingHom.map_det] at h
  exact positive_top_det_ne_zero (birthGluingProfile P)
    ((map_eq_zero_iff _ unitPositiveAlphabet_injective).mp h)

/-- The exact denominator order for the actual square prefix. Its diagonal pieces have
order one at the selected occurrence and zero at every other genuine block. -/
theorem coframe_prefix_det_order {R K ι : Type*} [CommRing R] [Field K]
    [Fintype ι] [DecidableEq ι] (φ : R →+* K) (v : Valuation K ℤᵐ⁰)
    (A : Matrix ι ι R) (block : ι → ℕ) (active : ℕ → Prop) [DecidablePred active]
    (ht : A.BlockTriangular block)
    (hdiag : ∀ b ∈ Finset.univ.image block,
      v (φ (A.toSquareBlock block b).det) = exp (-(if active b then 1 else 0 : ℤ))) :
    v (φ A.det) = exp (-(((Finset.univ.image block).filter active).card : ℤ)) := by
  rw [ht.det, map_prod, map_prod]
  rw [Finset.prod_congr rfl (fun b hb => hdiag b hb)]
  have hprod (s : Finset ℕ) :
      (∏ b ∈ s, exp (-(if active b then 1 else 0 : ℤ))) =
        exp (-((s.filter active).card : ℤ)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, Finset.filter_insert]
      by_cases hb : active a
      · have haa : a ∉ s.filter active := fun h => ha (Finset.mem_filter.mp h).1
        rw [ite_eq_left hb, ite_eq_left hb, Finset.card_insert_of_notMem haa, Nat.cast_add,
          Nat.cast_one, neg_add, WithZero.exp_add, mul_comm]
      · rw [ite_eq_right hb, ite_eq_right hb, neg_zero, WithZero.exp_zero, one_mul]
  exact hprod _

open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe

/-- A true square cut identifies the original coframe coefficient with the complete
prefix Cramer solve on the actual retained labels, independently of their enumeration. -/
theorem coframe_coeff_eq_true_prefix_creation
    {R K : Type*} [CommRing R] [Field K] {m n : ℕ} (raw : ℤ → R) (φ : R →+* K)
    (h : ℕ → K) (hraw : ∀ z, φ (raw z) = letterOf h z) (D : BetaDiagram (m + 1))
    (hA : IsUnit (properMatrixOf h D)) {L : ℕ}
    (hcut : HasSquareCutBefore (rowPos D) (colPos D) L)
    (e : Fin (n + 1) ≃ BeforeCut (rowPos D) L) (k : Fin (n + 1)) :
    (coframeOf h D).coeff (colPos D (e k).val) =
      coframePrefixCreation raw φ (fun i => (rowPos D (e i).val : ℤ))
        (fun i => (colPos D (e i).val : ℤ)) k := by
  classical
  let f : ℤ → K := letterOf h
  let M := cutRawMatrix f (rowPos D) (colPos D)
  let T := M.toSquareBlockProp (fun i => rowPos D i < L)
  let b : Fin m → K := topVecOf h D
  have hM : M = properMatrixOf h D := by
    ext i j
    change f ((rowPos D i : ℤ) - colPos D j) = f (D.row i.succ - D.col j.castSucc)
    rw [rowPos_sub_colPos]
  have hMv : IsUnit M := hM.symm ▸ hA
  have hneg : ∀ s < 0, f s = 0 := fun _ hs => letterOf_of_neg h hs
  have hsolve := inverse_mulVec_before_cut f hneg (rowPos D) (colPos D)
    L hcut hMv b (e k)
  change (M⁻¹ *ᵥ b) (e k).val = (T⁻¹ *ᵥ (b ∘ Subtype.val)) (e k) at hsolve
  have hTb : ((Matrix.of (fun i j => raw ((rowPos D (e i).val : ℤ) -
      colPos D (e j).val))).map φ) = T.submatrix e e := by
    ext i j
    change φ (raw ((rowPos D (e i).val : ℤ) - colPos D (e j).val)) =
      f ((rowPos D (e i).val : ℤ) - colPos D (e j).val)
    exact hraw _
  rw [coframeOf_eq_uniPoly, uniPoly_coeff_apply (coframeVecOf h D) (colPos D)
    (colPos_injective D) (colPos_pos D)]
  unfold coframePrefixCreation coframeVecOf
  change -(((properMatrixOf h D)⁻¹ *ᵥ b) (e k).val) = _
  rw [← hM, hsolve, hTb, Matrix.inv_submatrix_equiv]
  congr 1
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  let term : BeforeCut (rowPos D) L → K := fun j => (T⁻¹) (e k) j * b j.val
  calc
    _ = ∑ j : BeforeCut (rowPos D) L, term j := rfl
    _ = ∑ j : Fin (n + 1), term (e j) := (e.sum_comp term).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      change (T⁻¹) (e k) (e i) * f (D.row (e i).val.succ - D.col (Fin.last m)) =
        (T⁻¹) (e k) (e i) * φ (raw (rowPos D (e i).val))
      rw [hraw, rowPos_cast]

/-- Exact first birth for a coherent scalar unit on the actual prefix, with its true
determinant count. The prefix numerator cannot vanish at the genuine unit coordinate. -/
theorem coherent_unit_prefix_exact_birth {n : ℕ} (rows cols : Fin (n + 1) → ℤ)
    (hr : StrictAnti rows) (hc : StrictAnti cols) (hcol : ∀ i, 0 < cols i)
    (hweak : ∀ i, cols i ≤ rows i) (k : Fin (n + 1)) (d : ℕ)
    (htop : ∀ j : Fin n, j.castSucc < k → cols j.castSucc ≤ rows j.succ)
    (hdet : coherentUnitValuation (algebraMap CohRing CohField
      (Matrix.of (fun i j => unitBirthRaw (rows i - cols j))).det) = exp (-(d : ℤ))) :
    coframePoleOrder coherentUnitValuation
      (coframePrefixCreation unitBirthRaw (algebraMap CohRing CohField) rows cols k) = d := by
  apply coframe_prefix_creation_exact unitBirthRaw (algebraMap CohRing CohField)
    coherentUnitValuation rows cols k d hdet
  rw [coherent_valuation_polynomial, intValuation_eq_one_iff, Polynomial.idealX_span,
    Ideal.mem_span_singleton]
  intro h
  exact coherent_unit_cramer_nonzero_constant rows cols hr hc hcol hweak k htop
    (Polynomial.X_dvd_iff.mp h)

end ConnectedCramer

end SkewRestorationBash
