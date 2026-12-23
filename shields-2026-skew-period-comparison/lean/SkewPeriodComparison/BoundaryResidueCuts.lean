/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
import SkewCornerDescent.Matrix.OriginalSignedFactors
import SkewCornerDescent.Matrix.ResidueBandFractions
import CornerGluing.TransportCoefficient
/-!
# Arbitrary-prime cuts in the endpoint residue

Formalizes the residue computation in `lem:endpoint-ancestry` of
`shields-2026-skew-period-comparison.tex`. The selected-prime Schur complement
cuts all occurrences at once, with the full nonselected inverse retained.
-/

namespace SkewPeriodComparison.BoundaryResidueCuts

open CornerGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open MvPolynomial
open scoped MonomialOrder

private noncomputable abbrev κ {n : ℕ} (P : Profile n) : Lambda :=
  cellSchur (diagramInterior P.cells) P.isSkew_cells.interior

private noncomputable abbrev selectedCorner {D : Diagram} (hD : IsConnectedSkew D) : Lambda :=
  cellSchur (diagramInterior D) hD.1.interior

private noncomputable def residueLex (s : ℕ+) : MonomialOrder {j : ℕ+ // j ≠ s} where
  syn := Lex (({j : ℕ+ // j ≠ s}ᵒᵈ) →₀ ℕ)
  toSyn := (Finsupp.domCongr (OrderDual.toDual : {j : ℕ+ // j ≠ s} ≃ _)).trans
    { toEquiv := toLex, map_add' := toLex_add }
  toSyn_monotone := by
    intro a b hab
    refine Finsupp.toLex_monotone ?_
    intro i
    exact hab (OrderDual.ofDual i)

private noncomputable abbrev embed (s : ℕ+) : OtherPolynomial s →+* OtherField s :=
  algebraMap (OtherPolynomial s) (OtherField s)

private noncomputable def highDegree (s : ℕ+) (P : OtherPolynomial s) : ℤ :=
  Finsupp.weight (fun j : {j : ℕ+ // j ≠ s} => if s < j.val then (1 : ℕ) else 0)
    ((residueLex s).degree P)

private theorem highDegree_mul (s : ℕ+) {P Q : OtherPolynomial s} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    highDegree s (P * Q) = highDegree s P + highDegree s Q := by
  unfold highDegree
  rw [MonomialOrder.degree_mul hP hQ, map_add, Nat.cast_add]

/-- The total exponent in surviving indices above `s` of the largest-index-first
leading Laurent monomial. A nonzero fraction representation is part of the predicate. -/
def HasLeadingExponent (s : ℕ+) (x : OtherField s) (d : ℤ) : Prop :=
  ∃ P Q : OtherPolynomial s, P ≠ 0 ∧ Q ≠ 0 ∧
    x = embed s P / embed s Q ∧ highDegree s P - highDegree s Q = d

private theorem embed_ne {s : ℕ+} {P : OtherPolynomial s} (hP : P ≠ 0) : embed s P ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (OtherPolynomial s) (OtherField s))).mpr hP

/-- The exponent is independent of the numerator and denominator used to compute it. -/
theorem HasLeadingExponent.unique {s : ℕ+} {x : OtherField s} {a b : ℤ}
    (ha : HasLeadingExponent s x a) (hb : HasLeadingExponent s x b) : a = b := by
  obtain ⟨P, Q, hP, hQ, hA, hDa⟩ := ha
  obtain ⟨R, S, hR, hS, hB, hDb⟩ := hb
  have he := (div_eq_div_iff (embed_ne hQ) (embed_ne hS)).mp (hA.symm.trans hB)
  have he' : P * S = R * Q := (IsFractionRing.injective (OtherPolynomial s) (OtherField s)) (by
    simpa only [map_mul] using he)
  have hh := congrArg (highDegree s) he'
  rw [highDegree_mul s hP hS, highDegree_mul s hR hQ] at hh
  omega

theorem HasLeadingExponent.mul {s : ℕ+} {x y : OtherField s} {a b : ℤ}
    (hx : HasLeadingExponent s x a) (hy : HasLeadingExponent s y b) :
    HasLeadingExponent s (x * y) (a + b) := by
  obtain ⟨P, Q, hP, hQ, rfl, hDa⟩ := hx
  obtain ⟨R, S, hR, hS, rfl, hDb⟩ := hy
  refine ⟨P * R, Q * S, mul_ne_zero hP hR, mul_ne_zero hQ hS, ?_, ?_⟩
  · rw [map_mul, map_mul, div_mul_div_comm]
  · rw [highDegree_mul s hP hR, highDegree_mul s hQ hS]
    omega

private theorem degree_zero_above {s : ℕ+} {K : ℕ+} {P : OtherPolynomial s}
    (h : P ∈ supported ℚ {j : {j : ℕ+ // j ≠ s} | j.val < K})
    (i : {j : ℕ+ // j ≠ s}) (hi : K ≤ i.val) : (residueLex s).degree P i = 0 := by
  classical
  by_cases hP : P = 0
  · simp [hP]
  by_contra hn
  have he := (residueLex s).degree_mem_support hP
  have hv := (mem_vars_iff_mem_support i).mpr ⟨_, he, Finsupp.mem_support_iff.mpr hn⟩
  exact (not_lt_of_ge hi) (mem_supported.mp h hv)

private theorem highDegree_low {s : ℕ+} {P : OtherPolynomial s}
    (hP : P ∈ supported ℚ {j : {j : ℕ+ // j ≠ s} | j.val < s}) : highDegree s P = 0 := by
  classical
  unfold highDegree
  rw [Finsupp.weight_apply, Finsupp.sum]
  suffices h : ∑ i ∈ ((residueLex s).degree P).support,
      (residueLex s).degree P i • (if s < i.val then (1 : ℕ) else 0) = 0 by
    exact_mod_cast h
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : s < i.val
  · rw [degree_zero_above hP i hi.le, zero_smul]
  · rw [ite_eq_right hi, smul_zero]

/-- A nonzero rational function in the strictly lower residue generators has
no exponent in the surviving higher generators. -/
theorem exponent_low {s : ℕ+} {x : OtherField s}
    (hx : x ∈ residueLowerField s s) (hx₀ : x ≠ 0) : HasLeadingExponent s x 0 := by
  obtain ⟨P, hP, Q, hQ, hQ₀, heq⟩ := residueLowerField_fraction s s hx
  refine ⟨P, Q, fun h => hx₀ (by rw [heq, h, map_zero, zero_div]), hQ₀, heq, ?_⟩
  rw [highDegree_low hP, highDegree_low hQ, sub_self]

private theorem residueLex_lt {s : ℕ+} (k : {j : ℕ+ // j ≠ s}) (d e : _ →₀ ℕ)
    (hd : ∀ i, k ≤ i → d i = 0) (he : ∀ i, k < i → e i = 0) (hk : 0 < e k) :
    d ≺[residueLex s] e := by
  show toLex (Finsupp.equivMapDomain (OrderDual.toDual : {j : ℕ+ // j ≠ s} ≃ _) d) <
    toLex (Finsupp.equivMapDomain (OrderDual.toDual : {j : ℕ+ // j ≠ s} ≃ _) e)
  rw [Finsupp.Lex.lt_iff]
  refine ⟨OrderDual.toDual k, ?_, ?_⟩
  · intro i hi
    have h' : k < OrderDual.ofDual i := hi
    simp [Finsupp.equivMapDomain_apply, hd _ h'.le, he _ h']
  · simp [Finsupp.equivMapDomain_apply, hd k le_rfl, hk]

private theorem exponent_monic {s K : ℕ+} (hK : s < K) {A : OtherField s}
    (hA : A ∈ residueLowerField s K) :
    HasLeadingExponent s (residueGenerator s ⟨K, hK.ne'⟩ + A) 1 := by
  obtain ⟨P, hP, Q, hQ, hQ₀, rfl⟩ := residueLowerField_fraction s K hA
  let k : {j : ℕ+ // j ≠ s} := ⟨K, hK.ne'⟩
  have hX : (X k : OtherPolynomial s) ≠ 0 := X_ne_zero _
  have hXd : (residueLex s).degree (X k * Q) = Finsupp.single k 1 + (residueLex s).degree Q := by
    rw [MonomialOrder.degree_mul hX hQ₀, MonomialOrder.degree_X]
  have hlt : (residueLex s).degree P ≺[residueLex s] (residueLex s).degree (X k * Q) := by
    rw [hXd]
    apply residueLex_lt k
    · intro i hi
      exact degree_zero_above hP i hi
    · intro i hi
      have hne : k ≠ i := hi.ne
      simp only [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right hne, zero_add]
      exact degree_zero_above hQ i hi.le
    · simp only [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
  have hdeg := MonomialOrder.degree_add_of_lt hlt
  have hP₀ : X k * Q + P ≠ 0 := by
    intro hz
    rw [hz, MonomialOrder.degree_zero, hXd] at hdeg
    have h := congrArg (fun d : {j : ℕ+ // j ≠ s} →₀ ℕ => d k) hdeg
    simp only [Finsupp.zero_apply, Finsupp.add_apply, Finsupp.single_eq_same] at h
    omega
  refine ⟨X k * Q + P, Q, hP₀, hQ₀, ?_, ?_⟩
  · change embed s (X k) + embed s P / embed s Q = _
    rw [map_add, map_mul, add_div, mul_div_cancel_right₀ _ (embed_ne hQ₀)]
  · unfold highDegree
    rw [hdeg, hXd, map_add, Nat.cast_add, Finsupp.weight_single, smul_eq_mul]
    simp only [k, ite_eq_left hK, one_mul, Nat.cast_one]
    omega

private theorem exponent_prod {α : Type*} {s : ℕ+} (t : Finset α) (x : α → OtherField s)
    (d : α → ℤ) (h : ∀ i ∈ t, HasLeadingExponent s (x i) (d i)) :
    HasLeadingExponent s (∏ i ∈ t, x i) (∑ i ∈ t, d i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact exponent_low (Subfield.one_mem _) one_ne_zero
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

section Cuts

attribute [local instance] Classical.propDecidable

variable {D : Diagram} {hD : IsConnectedSkew D} (c : SelectedCoordinate D hD)

/-- The actual corner with all occurrences of the selected prime removed. Empty
corner rows remain unit factors. -/
noncomputable def cornerWithoutPrime {n : ℕ} (P : Profile n) : Lambda :=
  ∏ b ∈ Finset.univ.filter (fun b : OriginalBlocks P => ¬originalBlockSelected (hD := hD) P b),
    originalBlockPolynomial P b

/-- The exact removed-prime multiplicity and the remaining original corner. -/
theorem corner_eq_prime_pow_mul {n : ℕ} (P : Profile n) :
    κ P = cellSchur D hD.1 ^ originalSelectedCount (hD := hD) P * cornerWithoutPrime (hD := hD) P := by
  exact P.minorDet_eq_interiorSchur.symm.trans (originalComplementary_det_inventory (hD := hD) P)

/-- All nonselected original factors survive, with no maximum-span premise. -/
theorem cornerWithoutPrime_residue_ne_zero {n : ℕ} (P : Profile n) :
    c.residueMap (cornerWithoutPrime (hD := hD) P) ≠ 0 := by
  rw [cornerWithoutPrime, map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro b hb
  exact (c.residueMap_ne_zero_iff _).mpr (Finset.mem_filter.mp hb).2

/-- Literal specialization of `ψ^v s_T / κ(s_T)` after canceling the selected prime powers.
The product is the original ordered diagonal of the all-occurrence cut, with the full
Schur-complement inverse and the exact orientation sign. -/
theorem normalized_residue_response_product {n : ℕ} (P : Profile n) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      c.residueMap P.schur / c.residueMap (cornerWithoutPrime (hD := hD) P) =
        ((ε : OtherField c.top) * c.residueMap (selectedCorner hD) ^
          originalSelectedCount (hD := hD) P) *
        ∏ i, c.regularResidue (c.originalHessenbergResponse P i i) := by
  obtain ⟨ε, hε, he⟩ := c.originalHessenberg_residue_signed_factorization P
  refine ⟨ε, hε, ?_⟩
  apply (div_eq_iff (cornerWithoutPrime_residue_ne_zero c P)).mpr
  rw [originalRemovedMatrix_det_inventory, map_mul, map_pow] at he
  rw [he]
  change (ε : OtherField c.top) * (c.residueMap (selectedCorner hD) ^ _ *
      c.residueMap (cornerWithoutPrime (hD := hD) P)) * _ = _
  ac_rfl

private theorem selectedCorner_residue_low :
    c.residueMap (selectedCorner hD) ∈ residueLowerField c.top c.top :=
  c.residue_lower_polynomial (CornerGluing.interiorSchur_mem_below hD c.top c.span_eq)

private theorem selectedCorner_residue_ne_zero : c.residueMap (selectedCorner hD) ≠ 0 := by
  apply (c.residueMap_ne_zero_iff _).mpr
  intro hdvd
  have hs := polynomialSpan_le_of_dvd (cellSchur_ne_zero _ _) hdvd
  rw [CornerGluing.polynomialSpan_cellSchur hD, ← c.span_eq] at hs
  have hl : polynomialSpan (selectedCorner hD) < (c.top : ℕ) := by
    apply (Finset.sup_lt_iff c.top.pos).mpr
    intro j hj
    exact mem_supported.mp (CornerGluing.interiorSchur_mem_below hD c.top c.span_eq) hj
  exact (not_lt_of_ge hs) hl

/-- The selected coordinate is strictly below the actual parent span. Every
diagonal of the cut has total leading exponent one, even with larger
nonselected connected components. -/
theorem cut_response_leading_exponent {n : ℕ} (P : Profile n)
    (hspan : (c.top : ℤ) < P.xi 0)
    (i : Fin (originalSelectedCount (hD := hD) P + 1)) :
    HasLeadingExponent c.top (c.regularResidue (c.originalHessenbergResponse P i i)) 1 := by
  let v := originalSelectedCount (hD := hD) P
  have hi : (c.top : ℤ) < originalHessenbergDistance (hD := hD) P i i := by
    by_cases hv : 0 < v
    · exact c.originalHessenbergDistance_gt_top P hv i i le_rfl
    · have hz : v = 0 := by omega
      have hzero : i = 0 := Fin.ext (by have := i.isLt; change i.val < v + 1 at this; omega)
      have hlast : i = Fin.last v := Fin.ext (by rw [Fin.val_last, hz]; exact congrArg Fin.val hzero)
      unfold originalHessenbergDistance
      rw [show originalHessenbergRows (hD := hD) P i = none from hzero ▸
          originalHessenbergRows_zero P,
        show originalHessenbergCols (hD := hD) P i = none from hlast ▸
          originalHessenbergCols_last P,
        originalRowSplitEquiv_corner, originalColSplitEquiv_corner, P.zeta_last, sub_zero]
      exact hspan
  let K : ℕ+ := ⟨(originalHessenbergDistance (hD := hD) P i i).toNat, by
    have hp : 0 < (c.top : ℤ) := by exact_mod_cast c.top.pos
    omega⟩
  have hK : (K : ℤ) = originalHessenbergDistance (hD := hD) P i i := by
    apply Int.toNat_of_nonneg
    have hp : 0 < (c.top : ℤ) := by exact_mod_cast c.top.pos
    omega
  have hk : c.top < K := by exact_mod_cast (show (c.top : ℤ) < (K : ℤ) by omega)
  obtain ⟨A, hA, he⟩ := c.originalLocalResponse_residue_triangular P
    (originalHessenbergRows P i) (originalHessenbergCols P i) K hk hK.symm
  change c.regularResidue (c.originalHessenbergResponse P i i) =
    c.residueMap (X K) + A at he
  rw [he, c.residueMap_other K hk.ne']
  exact exponent_monic hk hA

/-- The repeated-cut residue has leading high-variable exponent `v + 1`.
The actual corner multiplicity is recovered by `originalSelectedCount_eq_primeOrder`. -/
theorem normalized_residue_leading_exponent {n : ℕ} (P : Profile n)
    (hspan : (c.top : ℤ) < P.xi 0) :
    HasLeadingExponent c.top
      (c.residueMap P.schur / c.residueMap (cornerWithoutPrime (hD := hD) P))
      ((originalSelectedCount (hD := hD) P : ℤ) + 1) := by
  obtain ⟨ε, hε, he⟩ := normalized_residue_response_product c P
  rw [he]
  have hε₀ : (ε : OtherField c.top) ≠ 0 := by rcases hε with h | h <;> simp [h]
  let v := originalSelectedCount (hD := hD) P
  have hl := exponent_low ((residueLowerField c.top c.top).mul_mem
    ((residueLowerField c.top c.top).intCast_mem ε)
    ((residueLowerField c.top c.top).pow_mem (selectedCorner_residue_low c) v))
    (mul_ne_zero hε₀ (pow_ne_zero v (selectedCorner_residue_ne_zero c)))
  have hp := exponent_prod Finset.univ
    (fun i => c.regularResidue (c.originalHessenbergResponse P i i)) (fun _ => 1)
    (fun i _ => cut_response_leading_exponent c P hspan i)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Nat.cast_add, Nat.cast_one, zero_add] using hl.mul hp

private abbrev start {n : ℕ} {P : Profile n} (b : OriginalSelectedBlocks (hD := hD) P) : Fin n :=
  b.val.val

private noncomputable abbrev stop {n : ℕ} {P : Profile n}
    (b : OriginalSelectedBlocks (hD := hD) P) : Fin n :=
  interiorBlockLast P (start b)

private def suffixRow {n : ℕ} (a : Fin n) (i : Fin (n - a.val)) : Fin (n + 1) :=
  ⟨a.val + 1 + i.val, by have := a.isLt; have := i.isLt; omega⟩

private def suffixCol {n : ℕ} (a b : Fin n) (i : Fin (n - a.val)) : Fin (n + 1) :=
  ⟨if a.val + i.val < b.val then a.val + i.val else a.val + i.val + 1,
    by have := a.isLt; have := i.isLt; split <;> omega⟩

private theorem suffixRow_strictMono {n : ℕ} (a : Fin n) : StrictMono (suffixRow a) := by
  intro i j hij
  change i.val < j.val at hij
  change a.val + 1 + i.val < a.val + 1 + j.val
  omega

private theorem suffixCol_strictMono {n : ℕ} (a b : Fin n) : StrictMono (suffixCol a b) := by
  intro i j hij
  change i.val < j.val at hij
  change (if a.val + i.val < b.val then a.val + i.val else a.val + i.val + 1) <
    (if a.val + j.val < b.val then a.val + j.val else a.val + j.val + 1)
  split <;> split <;> omega

private noncomputable def suffixBeta {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hD) P) : Profile.BetaPair (n - (start b).val - 1) := by
  let a := start b
  let z := stop b
  let m := n - a.val - 1
  have hm : m + 1 = n - a.val := by have := a.isLt; dsimp [m]; omega
  let row (i : Fin (m + 1)) := suffixRow a (Fin.cast hm i)
  let col (i : Fin (m + 1)) := suffixCol a z (Fin.cast hm i)
  have hr : row (Fin.last m) = Fin.last n := by
    apply Fin.ext
    show a.val + 1 + m = n
    dsimp [m]
    have := a.isLt
    omega
  have hc : col (Fin.last m) = Fin.last n := by
    apply Fin.ext
    show (if a.val + m < z.val then a.val + m else a.val + m + 1) = n
    have := a.isLt
    have := z.isLt
    dsimp [m]
    split <;> omega
  refine ⟨P.xi ∘ row, P.zeta ∘ col, ?_, ?_, ?_, ?_, ?_⟩
  · exact P.xi_strictAnti.comp_strictMono fun i j hij => suffixRow_strictMono a hij
  · exact P.zeta_strictAnti.comp_strictMono fun i j hij => suffixCol_strictMono a z hij
  · change P.zeta (col _) = 0
    rw [hc, P.zeta_last]
  · intro i
    change P.zeta (col i.castSucc) ≤ P.xi (row i.succ)
    have hi := i.isLt
    have ha := a.isLt
    have hz := z.isLt
    by_cases h : a.val + i.val < z.val
    · let p : Fin n := ⟨a.val + i.val, by omega⟩
      let q : Fin n := ⟨a.val + i.val + 1, by omega⟩
      have hp : p ∈ interiorBlockFiber P a :=
        (mem_interiorBlockFiber_iff P a p).mpr ⟨by
          rw [b.val.property]; change a.val ≤ a.val + i.val; omega, by
          change a.val + i.val ≤ z.val; omega⟩
      have hq : q ∈ interiorBlockFiber P a :=
        (mem_interiorBlockFiber_iff P a q).mpr ⟨by
          rw [b.val.property]; change a.val ≤ a.val + i.val + 1; omega, by
          change a.val + i.val + 1 ≤ z.val; omega⟩
      have he := interior_block_adjacent_overlap P (i := p) (j := q) rfl
        (((mem_interiorBlockFiber P a q).mp hq).trans ((mem_interiorBlockFiber P a p).mp hp).symm)
      have hcol : col i.castSucc = p.castSucc := by
        apply Fin.ext
        exact ite_eq_left h
      have hrow : row i.succ = q.succ := by
        apply Fin.ext
        change a.val + 1 + (i.val + 1) = a.val + i.val + 1 + 1
        omega
      rwa [hcol, hrow]
    · let q : Fin n := ⟨a.val + i.val + 1, by
        change i.val < n - a.val - 1 at hi
        omega⟩
      have hcol : col i.castSucc = q.castSucc := by
        apply Fin.ext
        exact ite_eq_right h
      have hrow : row i.succ = q.succ := by
        apply Fin.ext
        change a.val + 1 + (i.val + 1) = a.val + i.val + 1 + 1
        omega
      rw [hcol, hrow]
      exact P.zeta_le_xi_succ q
  · change 0 < P.xi (row _)
    rw [hr]
    exact P.xi_pos _

/-- The literal connected suffix after a selected JT cut, with `n - i` rows. -/
noncomputable def suffixProfile {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hD) P) : Profile (n - b.val.val.val - 1) :=
  Profile.ofBetaPair (suffixBeta P b)

/-- The normalized suffix keeps the original top beta and the global last column. -/
theorem suffix_endpoints {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hD) P) :
    (suffixProfile P b).xi 0 = P.xi b.val.val.succ ∧
      (suffixProfile P b).zeta (Fin.last _) = 0 := by
  refine ⟨?_, (suffixProfile P b).zeta_last⟩
  have he := congrArg (fun B : Profile.BetaPair (n - b.val.val.val - 1) => B.xi 0)
    (Profile.equivBetaPair.right_inv (suffixBeta P b))
  change (suffixProfile P b).xi 0 = _ at he
  exact he

private theorem suffix_betas {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hD) P) :
    (suffixProfile P b).xi = (suffixBeta P b).xi ∧
      (suffixProfile P b).zeta = (suffixBeta P b).zeta := by
  have he := Profile.equivBetaPair.right_inv (suffixBeta P b)
  exact ⟨congrArg Profile.BetaPair.xi he, congrArg Profile.BetaPair.zeta he⟩

private theorem after_stop_label_lt {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hD) P) {i : Fin n} (hi : stop b < i) :
    interiorBlock P (stop b) < interiorBlock P i := by
  apply lt_of_le_of_ne (interiorBlock_mono P hi.le)
  intro he
  have hm : i ∈ interiorBlockFiber P (start b) := by
    apply (mem_interiorBlockFiber P _ _).2
    exact he.symm.trans (interiorBlockLast_label P _)
  exact (not_lt_of_ge ((mem_interiorBlockFiber_iff P _ _).1 hm).2) hi

private def southwestIndex {n : ℕ} (z : Fin n) (i : Fin (n - (z.val + 1))) : Fin n :=
  ⟨z.val + 1 + i.val, by have := i.isLt; omega⟩

/-- The complete untouched southwest part of the corner matrix after a cut. -/
noncomputable def southwestCorner {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hD) P) : Lambda :=
  (jtMatrix (fun i => P.xi (southwestIndex (stop b) i).succ)
    (fun j => P.zeta (southwestIndex (stop b) j).castSucc)).det

/-- The suffix corner is the selected proper cofactor times the full southwest block. -/
theorem suffix_corner {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hD) P) :
    κ (suffixProfile P b) = selectedCorner hD * southwestCorner P b := by
  let a := start b
  let z := stop b
  let l := interiorBlockLength P a
  let r := n - (z.val + 1)
  let m := n - a.val - 1
  have hal : (interiorBlockFirst P a).val = a.val := congrArg Fin.val b.val.property
  have haz : a.val ≤ z.val := by
    have he := interiorBlockFirst_le_last P a
    exact hal ▸ Fin.le_def.mp he
  have hl : l = z.val - a.val := by unfold l interiorBlockLength; rw [hal]
  have hm : l + r = m := by
    have hz := z.isLt
    dsimp only [r, m]
    omega
  let e : Fin l ⊕ Fin r ≃ Fin m := finSumFinEquiv.trans (finCongr hm)
  let Q := suffixProfile P b
  let M := jtMatrix (fun i : Fin m => Q.xi i.succ) (fun j : Fin m => Q.zeta j.castSucc)
  let S := M.submatrix e e
  have hvalL (i : Fin l) : (e (.inl i)).val = i.val := rfl
  have hvalR (i : Fin r) : (e (.inr i)).val = l + i.val := rfl
  have hXi (i : Fin m) : Q.xi i.succ = P.xi ⟨a.val + 1 + (i.val + 1), by
      have hh := i.isLt
      change i.val < n - a.val - 1 at hh
      omega⟩ := by
    change (suffixProfile P b).xi i.succ = _
    rw [(suffix_betas P b).1]
    rfl
  have hZeta (i : Fin m) : Q.zeta i.castSucc = P.zeta (suffixCol a z ⟨i.val, by
      have hh := i.isLt
      change i.val < n - a.val - 1 at hh
      omega⟩) := by
    change (suffixProfile P b).zeta i.castSucc = _
    rw [(suffix_betas P b).2]
    rfl
  have hLL : S.toBlocks₁₁ = originalSelectedMinor P a := by
    apply Matrix.ext
    intro i j
    change hh (Q.xi (e (.inl i)).succ - Q.zeta (e (.inl j)).castSucc) = _
    rw [hXi, hZeta]
    change hh (P.xi _ - P.zeta _) = hh (P.xi _ - P.zeta _)
    have hi := i.isLt
    have hj := j.isLt
    rw [show suffixCol a z ⟨(e (.inl j)).val, _⟩ =
        (interiorSliceIndex (interiorBlockFirst P a).val l
          (interiorBlock_interval_bound P a) j.castSucc).castSucc by
      apply Fin.ext
      change (if a.val + (e (.inl j)).val < z.val then _ else _) =
        (interiorBlockFirst P a).val + j.val
      rw [hvalL, hal, ite_eq_left (by omega)]]
    have hx : (⟨a.val + 1 + ((e (.inl i)).val + 1), by
        have hh := (e (.inl i)).isLt
        change (e (.inl i)).val < n - a.val - 1 at hh
        omega⟩ : Fin (n + 1)) =
        (interiorSliceIndex (interiorBlockFirst P a).val l
          (interiorBlock_interval_bound P a) i.succ).succ := by
      apply Fin.ext
      change a.val + 1 + ((e (.inl i)).val + 1) =
        (interiorBlockFirst P a).val + (i.val + 1) + 1
      rw [hvalL, hal]
      omega
    rw [hx]
  have hrow (i : Fin r) :
      a.val + 1 + ((e (.inr i)).val + 1) = z.val + 1 + i.val + 1 := by
    rw [hvalR]
    omega
  have hRR : S.toBlocks₂₂ =
      jtMatrix (fun i => P.xi (southwestIndex z i).succ)
        (fun j => P.zeta (southwestIndex z j).castSucc) := by
    apply Matrix.ext
    intro i j
    change hh (Q.xi (e (.inr i)).succ - Q.zeta (e (.inr j)).castSucc) = _
    rw [hXi, hZeta]
    change hh (P.xi _ - P.zeta _) = hh (P.xi _ - P.zeta _)
    have hy : suffixCol a z ⟨(e (.inr j)).val, by
        have hh := (e (.inr j)).isLt
        change (e (.inr j)).val < n - a.val - 1 at hh
        omega⟩ = (southwestIndex z j).castSucc := by
      apply Fin.ext
      change (if a.val + (e (.inr j)).val < z.val then _ else _) = z.val + 1 + j.val
      rw [hvalR, ite_eq_right (by omega)]
      omega
    rw [hy]
    congr 3
    exact Fin.ext (hrow i)
  have hRL : S.toBlocks₂₁ = 0 := by
    apply Matrix.ext
    intro i j
    change hh (Q.xi (e (.inr i)).succ - Q.zeta (e (.inl j)).castSucc) = 0
    rw [hXi, hZeta]
    have hx : (⟨a.val + 1 + ((e (.inr i)).val + 1), by
        have hh := (e (.inr i)).isLt
        change (e (.inr i)).val < n - a.val - 1 at hh
        omega⟩ : Fin (n + 1)) =
        (southwestIndex z i).succ := Fin.ext (hrow i)
    rw [hx]
    apply hh_of_neg
    have above : z < southwestIndex z i := by
      change z.val < z.val + 1 + i.val
      omega
    have hzero := interior_block_endpoint_separation P (southwestIndex z i) z
      (after_stop_label_lt P b above)
    have hc : suffixCol a z ⟨(e (.inl j)).val, by
        have hh := (e (.inl j)).isLt
        change (e (.inl j)).val < n - a.val - 1 at hh
        omega⟩ ≤ z.castSucc := by
      have hj := j.isLt
      change (if a.val + (e (.inl j)).val < z.val then _ else _) ≤ z.val
      rw [hvalL, ite_eq_left (by omega)]
      omega
    have hzeta := P.zeta_strictAnti.antitone hc
    omega
  have hs := Matrix.det_submatrix_equiv_self e M
  change S.det = M.det at hs
  have hdet : S.det = (originalSelectedMinor P a).det * southwestCorner P b := by
    rw [← Matrix.fromBlocks_toBlocks S, hLL, hRR, hRL, Matrix.det_fromBlocks_zero₂₁]
    rfl
  have hselected := originalRemovedDiagonal_selected_cofactor (hD := hD) P b.val b.property
  rw [originalRemovedDiagonal_det_selected (hD := hD) P b.val b.property] at hselected
  change (originalSelectedMinor P a).det = selectedCorner hD at hselected
  rw [hselected] at hdet
  exact Q.minorDet_eq_interiorSchur.symm.trans (hs.symm.trans hdet)

/-- The suffix span is strictly larger than the selected component span. -/
theorem suffix_span_gt {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hD) P) : (c.top : ℤ) < (suffixProfile P b).xi 0 := by
  rw [(suffix_endpoints P b).1]
  have h := c.originalLastCapDistance_gt_top P b
  simpa only [originalLastCapDistance, P.zeta_last, sub_zero] using h

private theorem before_start_label_lt {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hD) P) {i : Fin n} (hi : i < start b) :
    interiorBlock P i < interiorBlock P (start b) := by
  apply lt_of_le_of_ne (interiorBlock_mono P hi.le)
  intro he
  have hm := (mem_interiorBlockFiber P (start b) i).2 he
  have hl := ((mem_interiorBlockFiber_iff P _ _).1 hm).1
  rw [b.val.property] at hl
  exact (not_lt_of_ge hl) hi

private def northeastIndex {n : ℕ} (a : Fin n) (i : Fin a.val) : Fin n :=
  ⟨i.val, i.isLt.trans a.isLt⟩

/-- The complete untouched northeast part of the corner matrix before a cut. -/
noncomputable def northeastCorner {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hD) P) : Lambda :=
  (jtMatrix (fun i => P.xi (northeastIndex (start b) i).succ)
    (fun j => P.zeta (northeastIndex (start b) j).castSucc)).det

private theorem skipCol_val {n : ℕ} (z i : Fin n) :
    (z.castSucc.succAbove i).val = if i.val < z.val then i.val else i.val + 1 := by
  by_cases h : i.val < z.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ (show i.castSucc < z.castSucc from h), ite_eq_left h]
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (show z.castSucc ≤ i.castSucc from le_of_not_gt h),
      ite_eq_right h]
    rfl

/-- Deleting the top row and the selected last column leaves the old
northeast corner and the complete connected suffix. -/
theorem suffix_cofactor {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hD) P) :
    betaDet (fun i : Fin n => P.xi i.succ)
      (P.zeta ∘ (interiorBlockLast P b.val.val).castSucc.succAbove) =
      northeastCorner P b * (suffixProfile P b).schur := by
  let a := start b
  let z := stop b
  let t := n - a.val - 1
  have ha := a.isLt
  have haz : a.val ≤ z.val := by
    have he := interiorBlockFirst_le_last P a
    rw [b.val.property] at he
    exact he
  have hm : t + 1 = n - a.val := by dsimp only [t]; omega
  let e : Fin a.val ⊕ Fin (t + 1) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (by dsimp only [t]; omega))
  let Q := suffixProfile P b
  let M := jtMatrix (fun i : Fin n => P.xi i.succ) (P.zeta ∘ z.castSucc.succAbove)
  let S := M.submatrix e e
  have hRow (i : Fin (t + 1)) : Q.xi i = P.xi (e (.inr i)).succ := by
    change (suffixProfile P b).xi i = _
    rw [(suffix_betas P b).1]
    change P.xi (suffixRow a (Fin.cast hm i)) = P.xi (e (.inr i)).succ
    congr 1
    apply Fin.ext
    change a.val + 1 + i.val = (a.val + i.val) + 1
    omega
  have hCol (i : Fin (t + 1)) : Q.zeta i = P.zeta (z.castSucc.succAbove (e (.inr i))) := by
    change (suffixProfile P b).zeta i = _
    rw [(suffix_betas P b).2]
    change P.zeta (suffixCol a z (Fin.cast hm i)) = _
    congr 1
    apply Fin.ext
    rw [skipCol_val]
    rfl
  have hLeft (i : Fin a.val) : z.castSucc.succAbove (e (.inl i)) =
      (northeastIndex a i).castSucc := by
    apply Fin.ext
    rw [skipCol_val]
    change (if i.val < z.val then i.val else i.val + 1) = i.val
    rw [ite_eq_left (i.isLt.trans_le haz)]
  have hLL : S.toBlocks₁₁ = jtMatrix (fun i => P.xi (northeastIndex a i).succ)
      (fun i => P.zeta (northeastIndex a i).castSucc) := by
    apply Matrix.ext
    intro i j
    change hh (P.xi (e (.inl i)).succ - P.zeta (z.castSucc.succAbove (e (.inl j)))) = _
    rw [hLeft]
    rfl
  have hRR : S.toBlocks₂₂ = jtMatrix Q.xi Q.zeta := by
    apply Matrix.ext
    intro i j
    change hh (P.xi (e (.inr i)).succ - P.zeta (z.castSucc.succAbove (e (.inr j)))) =
      hh (Q.xi i - Q.zeta j)
    rw [hRow, hCol]
  have hRL : S.toBlocks₂₁ = 0 := by
    apply Matrix.ext
    intro i j
    change hh (P.xi (e (.inr i)).succ - P.zeta (z.castSucc.succAbove (e (.inl j)))) = 0
    rw [hLeft]
    apply hh_of_neg
    have hj : northeastIndex a j < a := j.isLt
    have hi : a ≤ e (.inr i) := by change a.val ≤ a.val + i.val; omega
    have he := (before_start_label_lt P b hj).trans_le (interiorBlock_mono P hi)
    have := interior_block_endpoint_separation P (e (.inr i)) (northeastIndex a j) he
    omega
  have he := Matrix.det_submatrix_equiv_self e M
  change S.det = M.det at he
  change M.det = _
  rw [← he, ← Matrix.fromBlocks_toBlocks S, hLL, hRR, hRL, Matrix.det_fromBlocks_zero₂₁]
  rfl

private theorem restricted_corner_det {n m : ℕ} (P : Profile n) (f : Fin m → Fin n)
    (hf : Function.Injective f) (p : ℕ → Prop)
    (hp : ∀ j, j ∈ Set.range f ↔ p (interiorBlock P j)) :
    (jtMatrix (fun i => P.xi (f i).succ) (fun j => P.zeta (f j).castSucc)).det =
      ∏ b ∈ Finset.univ.filter (fun b : OriginalBlocks P => p (interiorBlock P b.val)),
        originalBlockPolynomial P b := by
  classical
  let M := jtMatrix (fun i : Fin n => P.xi i.succ) (fun j : Fin n => P.zeta j.castSucc)
  let N := M.submatrix f f
  let label := interiorBlock P ∘ f
  have htri : N.BlockTriangular label := fun i j hij => interior_polynomial_blockTriangular P hij
  change N.det = _
  rw [htri.det]
  symm
  apply Finset.prod_bij (fun b _ => interiorBlock P b.val)
  · intro b hb
    have hp' := (Finset.mem_filter.mp hb).2
    obtain ⟨j, hj⟩ := (hp b.val).2 hp'
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, congrArg (interiorBlock P) hj⟩
  · intro b _ d _ h
    exact originalBlocks_label_injective P h
  · intro a ha
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha
    let b : OriginalBlocks P := ⟨interiorBlockFirst P (f i), interiorBlockFirst_idem P (f i)⟩
    have hlabel : interiorBlock P b.val = label i :=
      (mem_interiorBlockFiber P (f i) _).mp (interiorBlockFirst_mem P (f i))
    refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_⟩, hlabel.trans hi⟩
    rw [hlabel]
    exact (hp (f i)).mp ⟨i, rfl⟩
  · intro b hb
    let a := interiorBlock P b.val
    have hb' : p a := (Finset.mem_filter.mp hb).2
    let e : {i : Fin m // label i = a} ≃ {i : Fin n // interiorBlock P i = a} :=
      Equiv.ofBijective (fun i => ⟨f i.val, i.property⟩) (by
        constructor
        · intro i j h
          exact Subtype.ext (hf (congrArg Subtype.val h))
        · intro i
          obtain ⟨j, hj⟩ := (hp i.val).2 (i.property.symm ▸ hb')
          refine ⟨⟨j, ?_⟩, Subtype.ext hj⟩
          change interiorBlock P (f j) = a
          rw [hj, i.property])
    exact (Matrix.det_submatrix_equiv_self e (M.toSquareBlock (interiorBlock P) a)).symm

/-- The southwest block is precisely the product of the original blocks strictly
after the cut occurrence. -/
theorem southwestCorner_product {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hD) P) :
    southwestCorner P b =
      ∏ d ∈ Finset.univ.filter (fun d : OriginalBlocks P =>
        interiorBlock P b.val.val < interiorBlock P d.val), originalBlockPolynomial P d := by
  let z := stop b
  let f := southwestIndex z
  change (jtMatrix (fun i => P.xi (f i).succ) (fun j => P.zeta (f j).castSucc)).det = _
  refine (restricted_corner_det P f ?_ (fun k => interiorBlock P (start b) < k) ?_).trans ?_
  · intro i j h
    apply Fin.ext
    have he := congrArg Fin.val h
    change z.val + 1 + i.val = z.val + 1 + j.val at he
    omega
  · intro i
    constructor
    · rintro ⟨j, rfl⟩
      have hj : z < f j := by change z.val < z.val + 1 + j.val; omega
      rw [← interiorBlockLast_label P (start b)]
      exact after_stop_label_lt P b hj
    · intro h
      have hi : z < i := by
        by_contra! hn
        have he := interiorBlock_mono P hn
        rw [interiorBlockLast_label P (start b)] at he
        exact (not_le_of_gt h) he
      have hz := z.isLt
      have hin := i.isLt
      change z.val < i.val at hi
      refine ⟨⟨i.val - (z.val + 1), by omega⟩, ?_⟩
      apply Fin.ext
      change z.val + 1 + (i.val - (z.val + 1)) = i.val
      omega
  · exact Finset.prod_congr (Finset.filter_congr_decidable _ _ _) (fun _ _ => rfl)

/-- The northeast block is precisely the product of the original blocks strictly
before the cut occurrence. -/
theorem northeastCorner_product {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hD) P) :
    northeastCorner P b =
      ∏ d ∈ Finset.univ.filter (fun d : OriginalBlocks P =>
        interiorBlock P d.val < interiorBlock P b.val.val), originalBlockPolynomial P d := by
  let a := start b
  let f := northeastIndex a
  change (jtMatrix (fun i => P.xi (f i).succ) (fun j => P.zeta (f j).castSucc)).det = _
  refine (restricted_corner_det P f ?_ (fun k => k < interiorBlock P (start b)) ?_).trans ?_
  · intro i j h
    apply Fin.ext
    have he := congrArg Fin.val h
    exact he
  · intro i
    constructor
    · rintro ⟨j, rfl⟩
      exact before_start_label_lt P b (show f j < a from j.isLt)
    · intro h
      have hi : i < a := by
        by_contra! hn
        exact (not_le_of_gt h) (interiorBlock_mono P hn)
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
  · exact Finset.prod_congr (Finset.filter_congr_decidable _ _ _) (fun _ _ => rfl)

/-- The original corner has the selected occurrence between the two unchanged products. -/
theorem corner_single_cut {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hD) P) :
    κ P = northeastCorner P b * cellSchur D hD.1 * southwestCorner P b := by
  classical
  let a := interiorBlock P b.val.val
  let F := originalBlockPolynomial P
  let L := Finset.univ.filter (fun d : OriginalBlocks P => interiorBlock P d.val < a)
  let R := Finset.univ.filter (fun d : OriginalBlocks P => a < interiorBlock P d.val)
  have hL : b.val ∉ L := by simp [L, a]
  have hR : b.val ∉ R := by simp [R, a]
  have hdis : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro d hl hr
    exact (lt_asymm (Finset.mem_filter.mp hl).2) (Finset.mem_filter.mp hr).2
  have hall : (Finset.univ : Finset (OriginalBlocks P)) = insert b.val (L ∪ R) := by
    ext d
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, true_iff]
    rcases lt_trichotomy (interiorBlock P d.val) a with hl | he | hr
    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩))
    · exact Or.inl (originalBlocks_label_injective P he)
    · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩))
  have hψ : F b.val = cellSchur D hD.1 := by
    have hn := originalBlockSelected_nonempty (hD := hD) P b.val b.property
    change originalBlockPolynomial P b.val = _
    rw [originalBlockPolynomial, interior_block_det_eq_profile P _ hn]
    exact originalSelectedProfile_schur P b
  have hDet : κ P = ∏ d : OriginalBlocks P, F d :=
    P.minorDet_eq_interiorSchur.symm.trans (interior_det_eq_original_product P)
  rw [hDet, hall, Finset.prod_insert (by simp [hL, hR]), hψ, Finset.prod_union hdis]
  rw [northeastCorner_product P b, southwestCorner_product P b]
  change cellSchur D hD.1 * ((∏ d ∈ L, F d) * ∏ d ∈ R, F d) =
    (∏ d ∈ L, F d) * cellSchur D hD.1 * ∏ d ∈ R, F d
  ac_rfl

/-- Integral cross-multiplication of the unsigned boundary cofactor ratio.
The endpoint cofactor sign is external to the beta determinant. -/
theorem suffix_cofactor_cross {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hD) P) :
    betaDet (fun i : Fin n => P.xi i.succ)
      (P.zeta ∘ (interiorBlockLast P b.val.val).castSucc.succAbove) *
        cellSchur D hD.1 * κ (suffixProfile P b) =
      κ P * selectedCorner hD * (suffixProfile P b).schur := by
  rw [suffix_cofactor P b, suffix_corner P b, corner_single_cut P b]
  ac_rfl

end Cuts

end SkewPeriodComparison.BoundaryResidueCuts
