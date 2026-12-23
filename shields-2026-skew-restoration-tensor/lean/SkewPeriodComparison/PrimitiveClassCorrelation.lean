-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/PrimitiveClassCorrelation.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/PrimitiveClassCorrelation.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/PrimitiveClassCorrelation.lean (dependency closure of the cell admission)
import SkewPeriodComparison.PrimitiveParallelClasses
import SkewPeriodComparison.EndpointCofactor
import SkewRibbonPeriod.CellCut.DetDerivation
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Endpoint correlation of parallel atom words

Formalizes `lem:class-correlation`. Differentiating above the shorter windows gives the
endpoint cofactors of each actual merged window. Their aggregate separates in the original
polynomial ring, without assuming independence of the normalized top polynomials.

The general cofactor factorization retains the endpoint sign `(-1) ^ (rowsLeft + rowsRight - 2)`.
The sign cancels for same-class endpoints, which have equal row counts.
-/

namespace SkewPeriodComparison.PrimitiveClassCorrelation

open Finset MvPolynomial Matrix
open SkewClassInflation (ConnectedProfile)
open SkewJacobiNegative SkewJacobiNegative.GeneralHessenberg
open AtomInventory AtomInventoryWindows

private theorem degreeOf_zero_of_pderiv_zero {p : CompleteRing} {i : ℕ+}
    (h : pderiv i p = 0) : p.degreeOf i = 0 := by
  classical
  by_contra hn
  obtain ⟨d, hd, hid⟩ := (mem_vars_iff_mem_support _).mp (mem_vars_iff_degreeOf_ne_zero.mpr hn)
  let m := d - Finsupp.single i 1
  have hpos : 0 < d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hid)
  have he : m + Finsupp.single i 1 = d := by
    ext j
    by_cases hji : j = i
    · subst j
      simp only [m, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    · have hz : Finsupp.single i (1 : ℕ) j = 0 := Finsupp.single_eq_of_ne hji
      simp [m, hz]
  have hc := coeff_pderiv (i := i) p m
  rw [h, he] at hc
  exact (mul_ne_zero (mem_support_iff.mp hd) (by positivity : (m i : ℚ) + 1 ≠ 0))
    (by simpa using hc.symm)

private theorem top_not_dvd_small {X : ConnectedProfile} (hX : PositiveBlock X)
    {p : CompleteRing} (hp : pderiv (sp X) p = 0) (hne : p ≠ 0) : ¬ topPoly X ∣ p := by
  rintro ⟨q, rfl⟩
  have hvar : sp X ∈ (topPoly X).vars := by
    by_contra h
    exact kk_ne_zero X hX (pderiv_eq_zero_of_notMem_vars h)
  have hd := mem_vars_iff_degreeOf_ne_zero.mp hvar
  have eq := degreeOf_zero_of_pderiv_zero hp
  rw [degreeOf_mul_eq (topPoly_ne_zero X) (right_ne_zero_of_mul hne)] at eq
  exact hd (by omega)

private theorem pderiv_prod_eq_zero {ι : Type*} (S : Finset ι) (f : ι → CompleteRing)
    (v : ℕ+) (h : ∀ i ∈ S, pderiv v (f i) = 0) : pderiv v (∏ i ∈ S, f i) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [prod_insert hi, pderiv_mul, h i (mem_insert_self _ _),
      ih (fun j hj => h j (mem_insert_of_mem hj)), zero_mul, mul_zero, zero_add]

open Classical in
/-- A single coefficient of the class-correlation difference after removing common
powers: exactly the class `X` is missing its top factor and its corner factor. -/
noncomputable def classDefect (T : Finset ConnectedProfile)
    (a : ConnectedProfile → CompleteRing) : CompleteRing :=
  ∑ X ∈ T, (∏ Y ∈ T.erase X, topPoly Y * kk Y) * a X

/-- Separate the aggregate for each actual class. Other terms vanish modulo the pivot
class's prime; the surviving corners and endpoint coefficient omit that prime's top
variable. Descending in span handles tied spans without treating them as one class. -/
theorem classDefect_eq_zero_iff (T : Finset ConnectedProfile)
    (hT : ∀ X ∈ T, PositiveBlock X) (hinj : (T : Set ConnectedProfile).InjOn atomData)
    (a : ConnectedProfile → CompleteRing) (hBelow : ∀ X ∈ T, NoVar (spN X) (a X)) :
    classDefect T a = 0 ↔ ∀ X ∈ T, a X = 0 := by
  classical
  refine ⟨?_, fun h => sum_eq_zero fun X hX => by rw [h X hX, mul_zero]⟩
  induction T using Finset.strongInductionOn
  next T ih =>
    intro h
    by_cases hn : T.Nonempty
    · obtain ⟨P, hP, hmax⟩ := exists_max_image T spN hn
      let f := fun X => (∏ Y ∈ T.erase X, topPoly Y * kk Y) * a X
      have hother : topPoly P ∣ ∑ X ∈ T.erase P, f X := by
        refine Finset.dvd_sum fun X hX => dvd_mul_of_dvd_left ?_ _
        have hmem : P ∈ T.erase X := mem_erase.mpr ⟨(mem_erase.mp hX).1.symm, hP⟩
        exact (dvd_mul_right (topPoly P) (kk P)).trans (dvd_prod_of_mem _ hmem)
      have hPdiv : topPoly P ∣ f P := by
        change ∑ X ∈ T, f X = 0 at h
        rw [← sum_erase_add _ _ hP] at h
        have he : f P = -(∑ X ∈ T.erase P, f X) := eq_neg_of_add_eq_zero_right h
        rw [he]
        exact dvd_neg.mpr hother
      have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp (topPoly_irreducible P (hT P hP))
      have hprod : ¬ topPoly P ∣ ∏ Y ∈ T.erase P, topPoly Y * kk Y := by
        intro hd
        obtain ⟨Y, hY, hdY⟩ := (hprime.dvd_finsetProd_iff (fun Y => topPoly Y * kk Y)).mp hd
        obtain ⟨hYP, hYT⟩ := mem_erase.mp hY
        rcases hprime.dvd_mul.mp hdY with hdY | hdY
        · have hh := atomData_eq_of_associated P Y (hT P hP) (hT Y hYT)
            ((topPoly_irreducible P (hT P hP)).associated_of_dvd (topPoly_irreducible Y (hT Y hYT)) hdY)
          exact hYP (hinj hP hYT hh).symm
        · exact top_not_dvd_small (hT P hP) (noVar_kk Y (sp P) (hmax Y hYT))
            (kk_ne_zero Y (hT Y hYT)) hdY
      have hdiv := (hprime.dvd_mul.mp hPdiv).resolve_left hprod
      have hz : a P = 0 := by
        by_contra he
        exact top_not_dvd_small (hT P hP) (hBelow P hP (sp P) le_rfl) he hdiv
      have hsub : T.erase P ⊆ T := erase_subset _ _
      have hsmall : classDefect (T.erase P) a = 0 := by
        have hfactor : ∑ X ∈ T.erase P, f X = (topPoly P * kk P) * classDefect (T.erase P) a := by
          unfold classDefect
          rw [mul_sum]
          refine sum_congr rfl fun X hX => ?_
          have hm : P ∈ T.erase X := mem_erase.mpr ⟨(mem_erase.mp hX).1.symm, hP⟩
          unfold f
          have he : (T.erase X).erase P = (T.erase P).erase X := by
            ext Y
            simp only [mem_erase]
            tauto
          rw [← mul_prod_erase _ _ hm, he, mul_assoc]
        change ∑ X ∈ T, f X = 0 at h
        rw [← sum_erase_add _ _ hP, hfactor, show f P = 0 by simp [f, hz], add_zero] at h
        exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (topPoly_ne_zero P) (kk_ne_zero P (hT P hP)))
      intro X hX
      by_cases he : X = P
      · simpa only [he] using hz
      · exact ih (T.erase P) (erase_ssubset hP) (fun Y hY => hT Y (hsub hY))
          (hinj.mono hsub) (fun Y hY => hBelow Y (hsub hY)) hsmall X (mem_erase.mpr ⟨he, hX⟩)
    · simp [not_nonempty_iff_eq_empty.mp hn]

/-! ### The exact differentiated cluster sum, above the shorter windows -/

/-- The contribution of the first window, merging its `j` seams. -/
noncomputable def headDeriv : ConnectedProfile → List ConnectedProfile → ℕ → ℕ+ → CompleteRing
  | X, L, 0, v => pderiv v (topPoly X) * (L.map topPoly).prod
  | _, [], _ + 1, _ => 0
  | X, Y :: L, j + 1, v => headDeriv (atomMerge X Y) L j v

/-- Translate the first-window derivative over all starts; external atoms contribute their
top polynomials. This uses the full derivative in the merged cluster. -/
noncomputable def fullWindowDeriv : ConnectedProfile → List ConnectedProfile → ℕ → ℕ+ → CompleteRing
  | X, [], j, v => headDeriv X [] j v
  | X, Y :: L, j, v => headDeriv X (Y :: L) j v + topPoly X * fullWindowDeriv Y L j v

private theorem headDeriv_vanish (X : ConnectedProfile) (L : List ConnectedProfile) (j : ℕ)
    (v : ℕ+) (h : Mx ((X :: L).map spN) (j + 1) < (v : ℕ)) : headDeriv X L j v = 0 := by
  induction L generalizing X j with
  | nil =>
    cases j with
    | zero =>
      have he : win (([X] : List ConnectedProfile).map spN) 1 0 = spN X := by simp [win]
      have hn := le_Mx (σ := [spN X]) (k := 1) (a := 0) (by simp)
      change Mx [spN X] 1 < (v : ℕ) at h
      change win [spN X] 1 0 = spN X at he
      rw [he] at hn
      simp only [headDeriv, below_topPoly X v (hn.trans_lt h), zero_mul]
    | succ j => rfl
  | cons Y L ih =>
    cases j with
    | zero =>
      have hn : spN X ≤ Mx ((X :: Y :: L).map spN) 1 := by
        have hm := le_Mx (σ := (X :: Y :: L).map spN) (k := 1) (a := 0) (by simp)
        simpa [win] using hm
      simp only [headDeriv, below_topPoly X v (hn.trans_lt h), zero_mul]
    | succ j =>
      apply ih (atomMerge X Y) j
      have hmerge := Mx_merge (spN X) (spN Y) (L.map spN) (j + 1)
      exact (by simpa only [List.map_cons, spN_merge] using hmerge.trans_lt h)

private theorem fullWindowDeriv_vanish (X : ConnectedProfile) (L : List ConnectedProfile) (j : ℕ)
    (v : ℕ+) (h : Mx ((X :: L).map spN) (j + 1) < (v : ℕ)) : fullWindowDeriv X L j v = 0 := by
  induction L generalizing X with
  | nil => exact headDeriv_vanish X [] j v h
  | cons Y L ih =>
    have htail : Mx ((Y :: L).map spN) (j + 1) ≤ Mx ((X :: Y :: L).map spN) (j + 1) :=
      Mx_tail (spN X) ((Y :: L).map spN) (j + 1)
    rw [fullWindowDeriv, headDeriv_vanish X (Y :: L) j v h, ih Y (htail.trans_lt h), mul_zero,
      add_zero]

private theorem fullWindowDeriv_zero_cost (X : ConnectedProfile) (L : List ConnectedProfile)
    (v : ℕ+) : fullWindowDeriv X L 0 v = pderiv v (((X :: L).map topPoly).prod) := by
  induction L generalizing X with
  | nil => simp [fullWindowDeriv, headDeriv]
  | cons Y L ih =>
    rw [fullWindowDeriv, headDeriv, ih]
    change _ = pderiv v (topPoly X * ((Y :: L).map topPoly).prod)
    rw [pderiv_mul]

private theorem partA_above_short (X Y : ConnectedProfile) (L : List ConnectedProfile)
    (c : ℕ) (v : ℕ+) (ht : c ≤ L.length)
    (hv : Mx ((X :: Y :: L).map spN) (c + 1) < (v : ℕ)) :
    pderiv v (homogeneousComponent (rowSum (X :: Y :: L) - (c + 1))
        (atomSchur X * clusterSum Y L)) =
      topPoly X * pderiv v (homogeneousComponent (rowSum (Y :: L) - (c + 1))
        (clusterSum Y L)) := by
  classical
  have hlen : c + 1 ≤ ((X :: Y :: L).map spN).length := by simp; omega
  have hb : Bd ((X :: Y :: L).map spN) c < (v : ℕ) := by rwa [Bd_eq hlen]
  have htX : spN X < (v : ℕ) :=
    (spN_le_Bd (X :: Y :: L) (List.mem_cons_self ..) c).trans_lt hb
  have hR := rowSum_cons X (Y :: L)
  have hRY := length_le_rowSum (Y :: L)
  simp only [List.length_cons] at hRY
  have hrows : rowsOf X = X.1 + 1 := rfl
  rw [hc_mul, atomSchur_totalDegree, map_sum, sum_eq_single (X.1 + 1)]
  · have hle : X.1 + 1 ≤ rowSum (X :: Y :: L) - (c + 1) := by omega
    rw [ite_eq_left hle, pderiv_mul, (below_atomSchur X).hom _ v htX, zero_mul, zero_add]
    have he : rowSum (X :: Y :: L) - (c + 1) - (X.1 + 1) = rowSum (Y :: L) - (c + 1) := by omega
    rw [he]
    rfl
  · intro i hi hne
    have hi' : i ≤ X.1 := by rw [mem_range] at hi; omega
    by_cases hin : i ≤ rowSum (X :: Y :: L) - (c + 1)
    · rw [ite_eq_left hin]
      by_cases hz : rowSum (Y :: L) < rowSum (X :: Y :: L) - (c + 1) - i
      · rw [hc_clusterSum_eq_zero hz, mul_zero, map_zero]
      · have hB := below_component L Y (rowSum (X :: Y :: L) - (c + 1) - i) (by omega)
        have hk : rowSum (Y :: L) - (rowSum (X :: Y :: L) - (c + 1) - i) ≤ c := by omega
        have hh : Bd ((Y :: L).map spN)
            (rowSum (Y :: L) - (rowSum (X :: Y :: L) - (c + 1) - i)) < (v : ℕ) :=
          (Bd_mono hk |>.trans (Bd_tail (spN X) ((Y :: L).map spN) c)).trans_lt hb
        rw [pderiv_mul, (below_atomSchur X).hom i v htX, hB v hh, zero_mul, mul_zero, add_zero]
    · rw [ite_eq_right hin, map_zero]
  · exact fun h => (h (by simp)).elim

/-- At degree `R - j`, above the maximum span of `j` atoms, only the homogeneous
top of a fully merged `j + 1`-atom window can contribute to the derivative. -/
theorem pderiv_hc_above_short (X : ConnectedProfile) (L : List ConnectedProfile) (j : ℕ)
    (v : ℕ+) (hj : j ≤ L.length) (hv : Mx ((X :: L).map spN) j < (v : ℕ)) :
    pderiv v (homogeneousComponent (rowSum (X :: L) - j) (atomSchur (atomFold X L))) =
      (-1) ^ j * fullWindowDeriv X L j v := by
  rw [schur_atomFold]
  induction L generalizing X j with
  | nil =>
    have he : j = 0 := by simpa using hj
    subst j
    rw [Nat.sub_zero, hc_full, fullWindowDeriv_zero_cost, pow_zero, one_mul]
  | cons Y L ih =>
    cases j with
    | zero => rw [Nat.sub_zero, hc_full, fullWindowDeriv_zero_cost, pow_zero, one_mul]
    | succ c =>
      have hc : c ≤ L.length := by simpa using hj
      have hlt : Mx ((Y :: L).map spN) (c + 1) < (v : ℕ) :=
        (Mx_tail (spN X) ((Y :: L).map spN) (c + 1)).trans_lt hv
      have hmer : Mx ((atomMerge X Y :: L).map spN) c < (v : ℕ) := by
        have hh := Mx_merge (spN X) (spN Y) (L.map spN) c
        simpa only [List.map_cons, spN_merge] using hh.trans_lt hv
      have hskip : pderiv v (homogeneousComponent (rowSum (Y :: L) - (c + 1))
          (clusterSum Y L)) = (-1) ^ (c + 1) * fullWindowDeriv Y L (c + 1) v := by
        by_cases h : c + 1 ≤ L.length
        · exact ih Y (c + 1) h hlt
        · have he : c = L.length := by omega
          subst c
          have hlen : L.length + 1 ≤ rowSum (Y :: L) := by simpa using length_le_rowSum (Y :: L)
          have hBd : Bd ((Y :: L).map spN) (L.length + 1) < (v : ℕ) := by
            refine (Bd_le_sum _ _).trans_lt ?_
            have hsum : ((Y :: L).map spN).sum = win ((Y :: L).map spN) (L.length + 1) 0 := by
              rw [← win_length]; simp
            rw [hsum]
            exact (le_Mx (by simp)).trans_lt hlt
          have hh := below_component L Y (rowSum (Y :: L) - (L.length + 1)) (Nat.sub_le _ _)
          rw [show rowSum (Y :: L) - (rowSum (Y :: L) - (L.length + 1)) = L.length + 1 by omega] at hh
          rw [hh v hBd, fullWindowDeriv_vanish Y L (L.length + 1) v]
          · rw [mul_zero]
          · simp [Mx]
      have hzero (W : ConnectedProfile) :
          fullWindowDeriv W L c v = headDeriv W L c v := by
        cases L with
        | nil => rfl
        | cons Z L =>
          have hh := Mx_tail (spN Y) ((Z :: L).map spN) (c + 1)
          rw [fullWindowDeriv, fullWindowDeriv_vanish Z L c v (hh.trans_lt hlt), mul_zero, add_zero]
      rw [clusterSum_cons, map_sub, map_sub, partA_above_short X Y L c v hc hv, hskip,
        rowSum_sub_merge X Y L c (by have := length_le_rowSum (atomMerge X Y :: L); simp at this; omega),
        ih (atomMerge X Y) c hc hmer, hzero, fullWindowDeriv, headDeriv, pow_succ]
      ring

/-! ### Endpoint coefficients for the homogeneous Jacobi--Trudi board -/

/-- The ordinary-degree-one part of one Jacobi--Trudi entry. -/
noncomputable def topEntry (e : ℤ) : CompleteRing :=
  if 0 < e then complete e else 0

private theorem totalDegree_complete_le (e : ℤ) : (complete e).totalDegree ≤ 1 := by
  rcases lt_trichotomy e 0 with h | rfl | h
  · rw [complete_of_neg h]
    simp
  · rw [complete_zero]
    simp
  · rw [complete_of_pos h]
    have he : 0 < e.toNat := by omega
    change (MvPolynomial.X (⟨e.toNat, he⟩ : ℕ+) : CompleteRing).totalDegree ≤ 1
    exact (MvPolynomial.totalDegree_X (R := ℚ) (⟨e.toNat, he⟩ : ℕ+)).le

private theorem hc1_complete (e : ℤ) : homogeneousComponent 1 (complete e) = topEntry e := by
  rcases lt_trichotomy e 0 with h | rfl | h
  · rw [complete_of_neg h, map_zero, topEntry, ite_eq_right h.not_gt]
  · rw [complete_zero, topEntry, ite_eq_right (lt_irrefl _)]
    apply homogeneousComponent_eq_zero
    change (MvPolynomial.C (1 : ℚ) : CompleteRing).totalDegree < 1
    rw [totalDegree_C]
    decide
  · rw [topEntry, ite_eq_left h, complete_of_pos h]
    have he : 0 < e.toNat := by omega
    change homogeneousComponent 1 (MvPolynomial.X (⟨e.toNat, he⟩ : ℕ+) : CompleteRing) = _
    exact homogeneousComponent_eq_self (isHomogeneous_X ℚ _)

private theorem pderiv_topEntry (v : ℕ+) (e : ℤ) :
    pderiv v (topEntry e) = if (v : ℤ) = e then 1 else 0 := by
  by_cases h : (v : ℤ) = e
  · have hp : 0 < e := by rw [← h]; exact_mod_cast v.pos
    rw [ite_eq_left h, topEntry, ite_eq_left hp, complete_of_pos hp]
    have he : (⟨e.toNat, by omega⟩ : ℕ+) = v := by
      apply PNat.eq
      change e.toNat = (v : ℕ)
      omega
    rw [he, pderiv_X_self]
  · rw [ite_eq_right h, topEntry]
    split_ifs with hp
    · rw [← SkewClassInflation.gluing_hh_eq_complete]
      exact SkewJacobiNegative.Gluing.pderiv_hh_of_ne (Ne.symm h)
    · exact map_zero _

private theorem hc_prod_card {ι : Type*} (s : Finset ι) (f : ι → CompleteRing)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ 1) :
    homogeneousComponent s.card (∏ i ∈ s, f i) =
      ∏ i ∈ s, homogeneousComponent 1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hf : (∏ k ∈ s, f k).totalDegree ≤ s.card := by
      calc
        _ ≤ ∑ k ∈ s, (f k).totalDegree := totalDegree_finsetProd _ _
        _ ≤ ∑ _ ∈ s, 1 := sum_le_sum fun k hk => h k (mem_insert_of_mem hk)
        _ = _ := by simp
    rw [card_insert_of_notMem hi, prod_insert hi, prod_insert hi, add_comm s.card 1,
      homogeneousComponent_add_mul _ _ (h i (mem_insert_self _ _)) hf,
      ih (fun k hk => h k (mem_insert_of_mem hk))]

/-- The all-positive-entries part of the actual Jacobi--Trudi matrix. -/
noncomputable def topBoard (X : ConnectedProfile) :
    Matrix (Fin (X.1 + 1)) (Fin (X.1 + 1)) CompleteRing :=
  Matrix.of fun i j => topEntry (X.2.xi i - X.2.zeta j)

theorem topPoly_eq_det_topBoard (X : ConnectedProfile) : topPoly X = (topBoard X).det := by
  classical
  unfold topPoly atomSchur BetaDiagram.schur
  rw [Matrix.det_apply, Matrix.det_apply, map_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul,
    ← map_intCast (MvPolynomial.C : ℚ →+* CompleteRing), homogeneousComponent_C_mul]
  congr 1
  have he := hc_prod_card univ (fun i : Fin (X.1 + 1) => complete (X.2.xi (σ i) - X.2.zeta i))
    (fun _ _ => totalDegree_complete_le _)
  simpa only [card_univ, Fintype.card_fin, BetaDiagram.matrix, Matrix.of_apply, topBoard,
    hc1_complete, SkewJacobiNegative.Gluing.Profile.toBetaDiagram] using he

private theorem entry_at_top_iff (X : ConnectedProfile) (i j : Fin (X.1 + 1)) :
    X.2.xi i - X.2.zeta j = X.2.xi 0 ↔ i = 0 ∧ j = Fin.last X.1 := by
  have hx := X.2.xi_strictAnti.antitone (Fin.zero_le i)
  have hz := X.2.zeta_nonneg j
  constructor
  · intro h
    exact ⟨X.2.xi_strictAnti.injective (by omega),
      X.2.zeta_strictAnti.injective (by rw [X.2.zeta_last]; omega)⟩
  · rintro ⟨rfl, rfl⟩
    rw [X.2.zeta_last, sub_zero]

/-- The left endpoint summand at row `i`, with the paper's common sign. -/
noncomputable def leftTerm (X : ConnectedProfile) (i : Fin (X.1 + 1)) : CompleteRing :=
  (-1) ^ X.1 * SkewRibbonPeriod.cof (topBoard X) i (Fin.last X.1)

/-- The right endpoint summand at column `j`, with the paper's common sign. -/
noncomputable def rightTerm (X : ConnectedProfile) (j : Fin (X.1 + 1)) : CompleteRing :=
  (-1) ^ X.1 * SkewRibbonPeriod.cof (topBoard X) 0 j

/-- Coefficient of the product of the two endpoint series at a specified deficit. The
double index retains all pairs that have the same deficit. -/
noncomputable def endpointCross (X Y : ConnectedProfile) (d : ℕ) : CompleteRing :=
  ∑ i : Fin (X.1 + 1), ∑ j : Fin (Y.1 + 1),
    if X.2.xi 0 - X.2.xi i + Y.2.zeta j = (d : ℤ) then leftTerm X i * rightTerm Y j else 0

private theorem topBoard_deriv_eq (X : ConnectedProfile) (v : ℕ+)
    (i j : Fin (X.1 + 1)) :
    pderiv v (topBoard X i j) = if (v : ℤ) = X.2.xi i - X.2.zeta j then 1 else 0 :=
  pderiv_topEntry _ _

private theorem pderiv_topPoly_eq_cof_sum (X : ConnectedProfile) (v : ℕ+) :
    pderiv v (topPoly X) = ∑ i : Fin (X.1 + 1), ∑ j : Fin (X.1 + 1),
      if (v : ℤ) = X.2.xi i - X.2.zeta j then SkewRibbonPeriod.cof (topBoard X) i j else 0 := by
  rw [topPoly_eq_det_topBoard, SkewRibbonPeriod.derivation_det]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [topBoard_deriv_eq]
  split_ifs <;> simp

theorem kk_eq_top_cof (X : ConnectedProfile) :
    kk X = SkewRibbonPeriod.cof (topBoard X) 0 (Fin.last X.1) := by
  unfold kk
  rw [pderiv_topPoly_eq_cof_sum]
  have he : ((sp X : ℕ+) : ℤ) = X.2.xi 0 := spN_cast X
  simp_rw [he, eq_comm (a := X.2.xi 0), entry_at_top_iff]
  rw [sum_eq_single 0]
  · simp only [true_and, sum_ite_eq', mem_univ, ite_true]
  · intro i _ hi
    simp [hi]
  · simp

private theorem vanish_leftTerm (X : ConnectedProfile) (i : Fin (X.1 + 1)) :
    NoVar (spN X) (leftTerm X i) := by
  apply Vanish.mul (vanish_neg_one_pow _)
  intro v hv
  unfold SkewRibbonPeriod.cof
  apply SkewPeriodComparison.derivation_det_eq_zero
  intro r c
  rw [Matrix.updateCol_apply]
  split_ifs with h
  · simp only [Pi.single_apply]
    split_ifs <;> simp
  · rw [topBoard_deriv_eq, ite_eq_right]
    intro he
    have hcr : c < Fin.last X.1 := lt_of_le_of_ne (Fin.le_last _) h
    have hz := X.2.zeta_strictAnti hcr
    have hx := X.2.xi_strictAnti.antitone (Fin.zero_le r)
    rw [X.2.zeta_last] at hz
    have hv' : (spN X : ℤ) ≤ (v : ℤ) := by exact_mod_cast hv
    rw [spN_cast] at hv'
    omega

private theorem vanish_rightTerm (X : ConnectedProfile) (j : Fin (X.1 + 1)) :
    NoVar (spN X) (rightTerm X j) := by
  apply Vanish.mul (vanish_neg_one_pow _)
  intro v hv
  rw [SkewRibbonPeriod.cof_eq_updateRow]
  apply SkewPeriodComparison.derivation_det_eq_zero
  intro r c
  rw [Matrix.updateRow_apply]
  split_ifs with h
  · simp only [Pi.single_apply]
    split_ifs <;> simp
  · rw [topBoard_deriv_eq, ite_eq_right]
    intro he
    have hx := X.2.xi_strictAnti (lt_of_le_of_ne (Fin.zero_le r) (Ne.symm h))
    have hz := X.2.zeta_nonneg c
    have hv' : (spN X : ℤ) ≤ (v : ℤ) := by exact_mod_cast hv
    rw [spN_cast] at hv'
    omega

/-- A same-span endpoint correlation has no generator at or above that span. -/
theorem endpointCross_noVar {X Y : ConnectedProfile} (h : spN X = spN Y) (d : ℕ) :
    NoVar (spN X) (endpointCross X Y d) := by
  unfold endpointCross
  apply Vanish.sum
  intro i _
  apply Vanish.sum
  intro j _
  split_ifs
  · apply (vanish_leftTerm X i).mul
    rw [h]
    exact vanish_rightTerm Y j
  · exact Vanish.zero _

/-! ### Cofactors across a contracted seam -/

private def mergeLeft (X Y : ConnectedProfile) (i : Fin (X.1 + 1)) :
    Fin (X.1 + Y.1 + 1) := ⟨i.val, by have := i.isLt; omega⟩

private def mergeRight (X Y : ConnectedProfile) (j : Fin (Y.1 + 1)) :
    Fin (X.1 + Y.1 + 1) := ⟨X.1 + j.val, by have := j.isLt; omega⟩

private theorem merge_xi_left (X Y : ConnectedProfile) (i : Fin (X.1 + 1)) :
    (atomMerge X Y).2.xi (mergeLeft X Y i) = X.2.xi i + Y.2.xi 0 := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
  · exact merge_xi_zero X.2 Y.2
  · let r : Fin (X.1 + Y.1) := i.castAdd Y.1
    have he : mergeLeft X Y i.succ = r.succ := Fin.ext rfl
    rw [he]
    have hr : r.val < X.1 := i.isLt
    exact (merge_xi_succ X.2 Y.2 r).trans (dite_eq_left hr)

private theorem merge_xi_right_succ (X Y : ConnectedProfile) (i : Fin Y.1) :
    (atomMerge X Y).2.xi (mergeRight X Y i.succ) = Y.2.xi i.succ := by
  let r : Fin (X.1 + Y.1) := i.natAdd X.1
  have he : mergeRight X Y i.succ = r.succ := Fin.ext (by change X.1 + (i.val + 1) = _; rfl)
  rw [he]
  have h := merge_xi_succ X.2 Y.2 r
  rw [dite_eq_right (by dsimp [r]; simp)] at h
  have he' : (⟨r.val - X.1 + 1, by
      have hi := i.isLt
      dsimp [r]
      omega⟩ : Fin (Y.1 + 1)) = i.succ :=
    Fin.ext (by dsimp [r]; simp)
  exact h.trans (congrArg Y.2.xi he')

private theorem merge_zeta_left_castSucc (X Y : ConnectedProfile) (i : Fin X.1) :
    (atomMerge X Y).2.zeta (mergeLeft X Y i.castSucc) = X.2.zeta i.castSucc + Y.2.xi 0 := by
  let r : Fin (X.1 + Y.1) := i.castAdd Y.1
  have he : mergeLeft X Y i.castSucc = r.castSucc := Fin.ext rfl
  rw [he]
  have hr : r.val < X.1 := i.isLt
  exact (merge_zeta_castSucc X.2 Y.2 r).trans (dite_eq_left hr)

private theorem merge_zeta_right (X Y : ConnectedProfile) (i : Fin (Y.1 + 1)) :
    (atomMerge X Y).2.zeta (mergeRight X Y i) = Y.2.zeta i := by
  by_cases h : i.val < Y.1
  · let j : Fin Y.1 := ⟨i.val, h⟩
    let r : Fin (X.1 + Y.1) := j.natAdd X.1
    have he : mergeRight X Y i = r.castSucc := Fin.ext rfl
    rw [he]
    have hh := merge_zeta_castSucc X.2 Y.2 r
    rw [dite_eq_right (by dsimp [r]; simp)] at hh
    have he' : (⟨r.val - X.1, by omega⟩ : Fin (Y.1 + 1)) = i := Fin.ext (by dsimp [r, j]; simp)
    rwa [he'] at hh
  · have hi : i = Fin.last Y.1 := Fin.ext (by simp; omega)
    subst i
    have he : mergeRight X Y (Fin.last Y.1) = Fin.last ((atomMerge X Y).1) := Fin.ext rfl
    rw [he, (atomMerge X Y).2.zeta_last, Y.2.zeta_last]

private theorem succAbove_val {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    (i.succAbove j).val = if j.val < i.val then j.val else j.val + 1 := by
  by_cases h : j.val < i.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, ite_eq_left h]
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (Nat.le_of_not_gt h), ite_eq_right h]
    rfl

private theorem cof_eq_signed_minor {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) CompleteRing)
    (i j : Fin (n + 1)) :
    SkewRibbonPeriod.cof M i j = (-1) ^ (i.val + j.val) *
      (M.submatrix i.succAbove j.succAbove).det := by
  rw [SkewRibbonPeriod.cof_eq_updateRow, ← Matrix.adjugate_apply,
    Matrix.adjugate_fin_succ_eq_det_submatrix]

/-- A cofactor crossing a zero-merge seam is the product of the corresponding left
and right endpoint cofactors. The signs follow from the exact row and column indices. -/
theorem cof_atomMerge (X Y : ConnectedProfile) (i : Fin (X.1 + 1)) (j : Fin (Y.1 + 1)) :
    SkewRibbonPeriod.cof (topBoard (atomMerge X Y)) (mergeLeft X Y i) (mergeRight X Y j) =
      SkewRibbonPeriod.cof (topBoard X) i (Fin.last X.1) *
        SkewRibbonPeriod.cof (topBoard Y) 0 j := by
  let P := mergeLeft X Y i
  let Q := mergeRight X Y j
  let B : Matrix (Fin (X.1 + Y.1)) (Fin (X.1 + Y.1)) CompleteRing :=
    (topBoard (atomMerge X Y)).submatrix P.succAbove Q.succAbove
  have hrow₁ (r : Fin X.1) :
      P.succAbove (r.castAdd Y.1) = mergeLeft X Y (i.succAbove r) := by
    apply Fin.ext
    rw [succAbove_val]
    change (if r.val < i.val then r.val else r.val + 1) = (i.succAbove r).val
    exact (succAbove_val i r).symm
  have hrow₂ (r : Fin Y.1) :
      P.succAbove (r.natAdd X.1) = mergeRight X Y r.succ := by
    apply Fin.ext
    rw [succAbove_val]
    change (if X.1 + r.val < i.val then X.1 + r.val else X.1 + r.val + 1) =
      X.1 + (r.val + 1)
    have hi : i.val ≤ X.1 := Nat.le_of_lt_succ i.isLt
    rw [ite_eq_right (by omega)]
    omega
  have hcol₁ (c : Fin X.1) :
      Q.succAbove (c.castAdd Y.1) = mergeLeft X Y c.castSucc := by
    apply Fin.ext
    rw [succAbove_val]
    change (if c.val < X.1 + j.val then c.val else c.val + 1) = c.val
    rw [ite_eq_left (by have := c.isLt; omega)]
  have hcol₂ (c : Fin Y.1) :
      Q.succAbove (c.natAdd X.1) = mergeRight X Y (j.succAbove c) := by
    apply Fin.ext
    rw [succAbove_val]
    change (if X.1 + c.val < X.1 + j.val then X.1 + c.val
      else X.1 + c.val + 1) = X.1 + (j.succAbove c).val
    rw [succAbove_val]
    by_cases h : c.val < j.val
    · rw [ite_eq_left (by omega), ite_eq_left h]
    · rw [ite_eq_right (by omega), ite_eq_right h, Nat.add_assoc]
  have hTL : B.submatrix (Fin.castAdd Y.1) (Fin.castAdd Y.1) =
      (topBoard X).submatrix i.succAbove (Fin.last X.1).succAbove := by
    apply Matrix.ext
    intro r c
    rw [Matrix.submatrix_apply, Fin.succAbove_last]
    change topBoard (atomMerge X Y) (P.succAbove (r.castAdd Y.1))
      (Q.succAbove (c.castAdd Y.1)) = topBoard X (i.succAbove r) c.castSucc
    rw [hrow₁, hcol₁]
    change topEntry ((atomMerge X Y).2.xi (mergeLeft X Y (i.succAbove r)) -
      (atomMerge X Y).2.zeta (mergeLeft X Y c.castSucc)) = _
    rw [merge_xi_left, merge_zeta_left_castSucc]
    change _ = topEntry (X.2.xi (i.succAbove r) - X.2.zeta c.castSucc)
    congr 1
    ring
  have hBR : B.submatrix (Fin.natAdd X.1) (Fin.natAdd X.1) =
      (topBoard Y).submatrix (0 : Fin (Y.1 + 1)).succAbove j.succAbove := by
    apply Matrix.ext
    intro r c
    change topBoard (atomMerge X Y) (P.succAbove (r.natAdd X.1))
      (Q.succAbove (c.natAdd X.1)) = topBoard Y r.succ (j.succAbove c)
    rw [hrow₂, hcol₂]
    change topEntry ((atomMerge X Y).2.xi (mergeRight X Y r.succ) -
      (atomMerge X Y).2.zeta (mergeRight X Y (j.succAbove c))) = _
    rw [merge_xi_right_succ, merge_zeta_right]
    rfl
  have hBL (c : Fin X.1) (r : Fin Y.1) : B (r.natAdd X.1) (c.castAdd Y.1) = 0 := by
    change topBoard (atomMerge X Y) (P.succAbove (r.natAdd X.1)) (Q.succAbove (c.castAdd Y.1)) = 0
    rw [hrow₂, hcol₁]
    change topEntry ((atomMerge X Y).2.xi (mergeRight X Y r.succ) -
      (atomMerge X Y).2.zeta (mergeLeft X Y c.castSucc)) = 0
    rw [merge_xi_right_succ, merge_zeta_left_castSucc, topEntry]
    have hx := Y.2.xi_strictAnti (Fin.succ_pos r)
    have hz := X.2.zeta_nonneg c.castSucc
    rw [ite_eq_right (by omega)]
  have hdet := det_split' (a := X.1) (b := Y.1) B hBL
  rw [hTL, hBR] at hdet
  let M : Matrix (Fin (X.1 + Y.1 + 1)) (Fin (X.1 + Y.1 + 1)) CompleteRing := topBoard (atomMerge X Y)
  change SkewRibbonPeriod.cof M P Q = _
  rw [cof_eq_signed_minor M P Q]
  simp only [cof_eq_signed_minor, Fin.val_last, Fin.val_zero, zero_add]
  change (-1 : CompleteRing) ^ (i.val + (X.1 + j.val)) * B.det = _
  rw [hdet, ← Nat.add_assoc, pow_add]
  ring

/-! ### Endpoint extraction from a fully merged window -/

/-- Merge all the seams of a nonempty window from left to right. -/
def mergeAtoms (X : ConnectedProfile) (L : List ConnectedProfile) : ConnectedProfile :=
  L.foldl atomMerge X

private theorem mergeAtoms_snoc (X Y : ConnectedProfile) (L : List ConnectedProfile) :
    mergeAtoms X (L ++ [Y]) = atomMerge (mergeAtoms X L) Y := by simp [mergeAtoms]

private theorem mergeAtoms_span (X : ConnectedProfile) (L : List ConnectedProfile) :
    spN (mergeAtoms X L) = spN X + (L.map spN).sum := by
  induction L using List.reverseRecOn with
  | nil => simp [mergeAtoms]
  | append_singleton L Y ih =>
    rw [mergeAtoms_snoc, spN_merge, ih, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]

private theorem mergeAtoms_rows_le (X : ConnectedProfile) (L : List ConnectedProfile) :
    X.1 ≤ (mergeAtoms X L).1 := by
  induction L using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton L Y ih =>
    rw [mergeAtoms_snoc]
    exact ih.trans (Nat.le_add_right _ _)

private def firstRow (X : ConnectedProfile) (L : List ConnectedProfile) (i : Fin (X.1 + 1)) :
    Fin ((mergeAtoms X L).1 + 1) :=
  ⟨i.val, i.isLt.trans_le (Nat.succ_le_succ (mergeAtoms_rows_le X L))⟩

private theorem xi_congr_val {A B : ConnectedProfile} (h : A = B)
    (i : Fin (A.1 + 1)) (j : Fin (B.1 + 1)) (hv : i.val = j.val) : A.2.xi i = B.2.xi j := by
  subst B
  exact congrArg A.2.xi (Fin.ext hv)

private theorem last_cof_congr_val {A B : ConnectedProfile} (h : A = B)
    (i : Fin (A.1 + 1)) (j : Fin (B.1 + 1)) (hv : i.val = j.val) :
    SkewRibbonPeriod.cof (topBoard A) i (Fin.last A.1) =
      SkewRibbonPeriod.cof (topBoard B) j (Fin.last B.1) := by
  subst B
  rw [Fin.ext hv]

private theorem firstRow_xi (X : ConnectedProfile) (L : List ConnectedProfile)
    (i : Fin (X.1 + 1)) :
    (mergeAtoms X L).2.xi (firstRow X L i) =
      X.2.xi i + ((L.map spN).sum : ℤ) := by
  induction L using List.reverseRecOn with
  | nil =>
    change X.2.xi i = X.2.xi i + 0
    rw [add_zero]
  | append_singleton L Y ih =>
    rw [xi_congr_val (mergeAtoms_snoc X Y L) (firstRow X (L ++ [Y]) i)
      (mergeLeft (mergeAtoms X L) Y (firstRow X L i)) rfl,
      merge_xi_left, ih, List.map_append, List.sum_append, Nat.cast_add]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ← spN_cast,
      add_assoc]

private theorem merged_xi_le_after_first (X : ConnectedProfile) (L : List ConnectedProfile)
    (i : Fin ((mergeAtoms X L).1 + 1)) (hi : X.1 < i.val) :
    (mergeAtoms X L).2.xi i ≤ ((L.map spN).sum : ℤ) := by
  revert i
  induction L using List.reverseRecOn with
  | nil =>
    intro i hi
    have h : i.val < X.1 + 1 := i.isLt
    omega
  | append_singleton L Y ih =>
    intro i hi
    let W := mergeAtoms X L
    generalize h : mergeAtoms X (L ++ [Y]) = P at *
    rw [mergeAtoms_snoc] at h
    cases h
    rw [List.map_append, List.sum_append, Nat.cast_add]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, spN_cast]
    by_cases hit : i.val < W.1 + 1
    · let j : Fin (W.1 + 1) := ⟨i.val, hit⟩
      have he : i = mergeLeft W Y j := Fin.ext rfl
      have hih := ih j hi
      rw [he, merge_xi_left]
      omega
    · have hiN : i.val < W.1 + Y.1 + 1 := i.isLt
      let j : Fin Y.1 := ⟨i.val - (W.1 + 1), by omega⟩
      have he : i = mergeRight W Y j.succ := Fin.ext (by dsimp [mergeRight, j]; omega)
      rw [he, merge_xi_right_succ]
      have hx := Y.2.xi_strictAnti.antitone (Fin.zero_le j.succ)
      have hz : 0 ≤ ((L.map spN).sum : ℤ) := by positivity
      omega

private theorem cof_firstRow (X : ConnectedProfile) (L : List ConnectedProfile)
    (i : Fin (X.1 + 1)) :
    SkewRibbonPeriod.cof (topBoard (mergeAtoms X L)) (firstRow X L i)
      (Fin.last ((mergeAtoms X L).1)) =
      SkewRibbonPeriod.cof (topBoard X) i (Fin.last X.1) * (L.map kk).prod := by
  induction L using List.reverseRecOn with
  | nil =>
    change SkewRibbonPeriod.cof (topBoard X) i (Fin.last X.1) = _
    simp
  | append_singleton L Y ih =>
    rw [last_cof_congr_val (mergeAtoms_snoc X Y L) (firstRow X (L ++ [Y]) i)
      (mergeLeft (mergeAtoms X L) Y (firstRow X L i)) rfl]
    have hlast : Fin.last ((atomMerge (mergeAtoms X L) Y).1) =
        mergeRight (mergeAtoms X L) Y (Fin.last Y.1) := Fin.ext rfl
    rw [hlast, cof_atomMerge, ih, ← kk_eq_top_cof, List.map_append,
      List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]

private theorem sum_on_image {α β R : Type*} [Fintype α] [Fintype β] [AddCommMonoid R]
    (e : α ↪ β) (f : β → R) (h : ∀ x, (∀ y, e y ≠ x) → f x = 0) :
    ∑ x, f x = ∑ y, f (e y) := by
  classical
  rw [← sum_map]
  symm
  refine sum_subset (subset_univ _) fun x _ hx => h x fun y he => ?_
  exact hx (mem_map.mpr ⟨y, mem_univ _, he⟩)

private theorem neg_one_even_exp (n : ℕ) : ((-1 : CompleteRing) ^ (n + n)) = 1 := by
  rw [← two_mul, pow_mul]
  norm_num

/-- The full derivative of a merged window at a generator above both proper end-deleted
windows. For equal class endpoints the explicit row-sign factor is `1`. -/
theorem pderiv_merged_window (X Y : ConnectedProfile) (L : List ConnectedProfile)
    (v : ℕ+) (d : ℕ)
    (hleft : spN X + (L.map spN).sum < (v : ℕ))
    (hright : (L.map spN).sum + spN Y < (v : ℕ))
    (hd : spN X + (L.map spN).sum + spN Y = (v : ℕ) + d) :
    pderiv v (topPoly (mergeAtoms X (L ++ [Y]))) =
      (-1) ^ (X.1 + Y.1) * endpointCross X Y d * (L.map kk).prod := by
  classical
  rw [mergeAtoms_snoc, pderiv_topPoly_eq_cof_sum]
  let W := mergeAtoms X L
  let A := atomMerge W Y
  let e : Fin (X.1 + 1) ↪ Fin (A.1 + 1) :=
    ⟨fun i => mergeLeft W Y (firstRow X L i), fun _ _ h =>
      Fin.ext (congrArg (fun z : Fin (A.1 + 1) => z.val) h)⟩
  let f : Fin (Y.1 + 1) ↪ Fin (A.1 + 1) :=
    ⟨mergeRight W Y, fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  have hrow (p : Fin (A.1 + 1)) (hp : ∀ i, e i ≠ p) : X.1 < p.val := by
    by_contra hn
    exact hp ⟨p.val, by omega⟩ (Fin.ext rfl)
  have hcol (q : Fin (A.1 + 1)) (hq : ∀ j, f j ≠ q) : q.val < W.1 := by
    by_contra hn
    have hN : q.val < W.1 + Y.1 + 1 := q.isLt
    refine hq ⟨q.val - W.1, by omega⟩ (Fin.ext ?_)
    change W.1 + (q.val - W.1) = q.val
    omega
  have hr (p : Fin (A.1 + 1)) (hp : X.1 < p.val) :
      A.2.xi p ≤ (((L.map spN).sum + spN Y : ℕ) : ℤ) := by
    have h := merged_xi_le_after_first X (L ++ [Y])
    rw [List.map_append, List.sum_append] at h
    have hh : (mergeAtoms X (L ++ [Y])).2.xi
        (⟨p.val, by rw [mergeAtoms_snoc]; exact p.isLt⟩) ≤ _ := h _ hp
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hh
    rw [xi_congr_val (mergeAtoms_snoc X Y L) _ p rfl] at hh
    exact hh
  have hc (q : Fin (A.1 + 1)) (hq : q.val < W.1) : Y.2.xi 0 ≤ A.2.zeta q := by
    let j : Fin W.1 := ⟨q.val, hq⟩
    have he : q = mergeLeft W Y j.castSucc := Fin.ext rfl
    rw [he, merge_zeta_left_castSucc]
    exact le_add_of_nonneg_left (W.2.zeta_nonneg _)
  have ht : ((v : ℕ) : ℤ) = (spN X : ℤ) + ((L.map spN).sum : ℤ) + spN Y - d := by omega
  have hle : A.2.xi 0 = (spN X : ℤ) + ((L.map spN).sum : ℤ) + spN Y := by
    rw [← spN_cast, spN_merge, mergeAtoms_span]
    push_cast
    rfl
  have hleft' : (spN X : ℤ) + ((L.map spN).sum : ℤ) < (v : ℤ) := by exact_mod_cast hleft
  have hright' : ((L.map spN).sum : ℤ) + (spN Y : ℤ) < (v : ℤ) := by exact_mod_cast hright
  let g := fun (p q : Fin (A.1 + 1)) =>
    if (v : ℤ) = A.2.xi p - A.2.zeta q then SkewRibbonPeriod.cof (topBoard A) p q else 0
  change (∑ p, ∑ q, g p q) = _
  rw [sum_on_image e (fun p => ∑ q, g p q) (by
    intro p hp
    apply sum_eq_zero
    intro q _
    unfold g
    rw [ite_eq_right]
    have hp' := hr p (hrow p hp)
    have hz := A.2.zeta_nonneg q
    rw [Nat.cast_add] at hp'
    omega)]
  have hsum (i : Fin (X.1 + 1)) : (∑ q, g (e i) q) = ∑ j, g (e i) (f j) := by
    apply sum_on_image f
    intro q hq
    unfold g
    rw [ite_eq_right]
    have hq' := hc q (hcol q hq)
    have hx := A.2.xi_strictAnti.antitone (Fin.zero_le (e i))
    rw [hle] at hx
    rw [← spN_cast Y] at hq'
    omega
  simp_rw [hsum]
  unfold endpointCross
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  unfold g
  have hidx : A.2.xi (e i) - A.2.zeta (f j) =
      X.2.xi i + ((L.map spN).sum : ℤ) + Y.2.xi 0 - Y.2.zeta j := by
    change (atomMerge W Y).2.xi (mergeLeft W Y (firstRow X L i)) -
      (atomMerge W Y).2.zeta (mergeRight W Y j) = _
    rw [merge_xi_left, merge_zeta_right, firstRow_xi]
  have hEq : ((v : ℤ) = A.2.xi (e i) - A.2.zeta (f j)) ↔
      X.2.xi 0 - X.2.xi i + Y.2.zeta j = (d : ℤ) := by
    rw [hidx, ht, spN_cast, spN_cast]
    omega
  by_cases h : X.2.xi 0 - X.2.xi i + Y.2.zeta j = (d : ℤ)
  · rw [ite_eq_left (hEq.mpr h), ite_eq_left h]
    change SkewRibbonPeriod.cof (topBoard (atomMerge W Y))
        (mergeLeft W Y (firstRow X L i)) (mergeRight W Y j) = _
    rw [cof_atomMerge, cof_firstRow]
    unfold leftTerm rightTerm
    rw [pow_add]
    have hX := neg_one_even_exp X.1
    have hY := neg_one_even_exp Y.1
    rw [pow_add] at hX hY
    calc
      _ = ((-1 : CompleteRing) ^ X.1 * (-1) ^ X.1) *
        ((-1 : CompleteRing) ^ Y.1 * (-1) ^ Y.1) *
        (SkewRibbonPeriod.cof (topBoard X) i (Fin.last X.1) *
          (L.map kk).prod * SkewRibbonPeriod.cof (topBoard Y) 0 j) := by rw [hX, hY]; ring
      _ = _ := by ring
  · rw [ite_eq_right (fun he => h (hEq.mp he)), ite_eq_right h, mul_zero, zero_mul]

private theorem headDeriv_eq_take (X : ConnectedProfile) (L : List ConnectedProfile)
    (j : ℕ) (v : ℕ+) (hj : j ≤ L.length) :
    headDeriv X L j v = pderiv v (topPoly (mergeAtoms X (L.take j))) *
      ((L.drop j).map topPoly).prod := by
  induction L generalizing X j with
  | nil =>
    have h : j = 0 := by simpa using hj
    subst j
    rfl
  | cons Y L ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [headDeriv, ih (atomMerge X Y) j (by simp only [List.length_cons] at hj; omega)]
      rfl

private theorem headDeriv_eq_zero_of_lt (X : ConnectedProfile) (L : List ConnectedProfile)
    (j : ℕ) (v : ℕ+) (hj : L.length < j) : headDeriv X L j v = 0 := by
  induction L generalizing X j with
  | nil =>
    cases j with
    | zero => simp at hj
    | succ j => rfl
  | cons Y L ih =>
    cases j with
    | zero => simp at hj
    | succ j =>
      rw [headDeriv]
      exact ih _ _ (Nat.lt_of_succ_lt_succ hj)

/-- One start of a derivative window, in row-order indices. -/
noncomputable def windowDerivTerm (w : List ConnectedProfile) (d : ConnectedProfile)
    (j i : ℕ) (v : ℕ+) : CompleteRing :=
  ((w.take i).map topPoly).prod *
    pderiv v (topPoly (mergeAtoms (w.getD i d) ((w.drop (i + 1)).take j))) *
      ((w.drop (i + j + 1)).map topPoly).prod

private theorem windowDerivTerm_zero (X d : ConnectedProfile) (L : List ConnectedProfile)
    (j : ℕ) (v : ℕ+) (hj : j ≤ L.length) :
    windowDerivTerm (X :: L) d j 0 v = headDeriv X L j v := by
  rw [headDeriv_eq_take X L j v hj]
  simp only [windowDerivTerm, List.take_zero, List.map_nil, List.prod_nil, one_mul,
    List.getD_cons_zero, List.drop_succ_cons, List.drop_zero, Nat.zero_add]

private theorem windowDerivTerm_succ (X d : ConnectedProfile) (L : List ConnectedProfile)
    (j i : ℕ) (v : ℕ+) :
    windowDerivTerm (X :: L) d j (i + 1) v = topPoly X * windowDerivTerm L d j i v := by
  unfold windowDerivTerm
  rw [show i + 1 + j + 1 = (i + j + 1) + 1 by omega]
  simp only [List.take_succ_cons, List.map_cons, List.prod_cons, List.getD_cons_succ,
    List.drop_succ_cons, mul_assoc]

/-- Exact finite sum over the actual starts of the surviving merged windows. -/
theorem fullWindowDeriv_eq_sum (X d : ConnectedProfile) (L : List ConnectedProfile)
    (j : ℕ) (v : ℕ+) :
    fullWindowDeriv X L j v =
      ∑ i ∈ range ((X :: L).length - j), windowDerivTerm (X :: L) d j i v := by
  induction L generalizing X with
  | nil =>
    cases j with
    | zero =>
      simp only [fullWindowDeriv, List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_zero,
        range_one, sum_singleton, windowDerivTerm_zero X d [] 0 v (Nat.zero_le _)]
    | succ j => simp [fullWindowDeriv, headDeriv]
  | cons Y L ih =>
    by_cases h : j ≤ (Y :: L).length
    · have he : (X :: Y :: L).length - j = ((Y :: L).length - j) + 1 := by
        simp only [List.length_cons] at h ⊢
        omega
      rw [fullWindowDeriv, ih, he, sum_range_succ', windowDerivTerm_zero X d (Y :: L) j v h]
      simp only [windowDerivTerm_succ, ← mul_sum, add_comm]
    · have hj : (X :: Y :: L).length - j = 0 := by simp only [List.length_cons] at h ⊢; omega
      have hj' : (Y :: L).length - j = 0 := by omega
      rw [fullWindowDeriv, ih, hj, hj', sum_range_zero, headDeriv_eq_zero_of_lt X (Y :: L) j v
        (Nat.lt_of_not_ge h), mul_zero, add_zero]
      rw [sum_range_zero]

/-! ### Windows of a repeated class motif -/

open PrimitiveParallelClasses (classCount classCount_append classCount_slice_range
  classCount_window_add product_by_class length_copies getD_copies)

/-- The actual class includes its row count, span and top polynomial. -/
abbrev AtomClass := ℕ × ℤ × CompleteRing

private def classSpan (c : AtomClass) : ℕ := c.2.1.toNat

private theorem classSpan_atomData (X : ConnectedProfile) : classSpan (atomData X) = spN X := by
  change (X.2.xi 0).toNat = spN X
  have h := spN_cast X
  omega

private theorem class_eq_spN {X Y : ConnectedProfile} (h : atomData X = atomData Y) :
    spN X = spN Y := by simpa only [classSpan_atomData] using congrArg classSpan h

private theorem class_eq_rows {X Y : ConnectedProfile} (h : atomData X = atomData Y) :
    X.1 = Y.1 := Nat.succ.inj (congrArg Prod.fst h)

private theorem motif_length {w : List ConnectedProfile} {u : List AtomClass} {n : ℕ}
    (h : w.map atomData = (List.replicate n u).flatten) : w.length = n * u.length := by
  simpa only [List.length_map, length_copies] using congrArg List.length h

private theorem motif_class {w : List ConnectedProfile} {u : List AtomClass} {n : ℕ}
    (h : w.map atomData = (List.replicate n u).flatten)
    (d : ConnectedProfile) {i : ℕ} (hi : i < w.length) :
    atomData (w.getD i d) = u.getD (i % u.length) (atomData d) := by
  rw [← List.getD_map w d atomData, h]
  exact getD_copies u n i (atomData d) (hi.trans_eq (motif_length h))

private theorem sum_getD_map {α : Type*} (w : List α) (d : α) (f : α → ℕ) :
    (∑ i ∈ range w.length, f (w.getD i d)) = (w.map f).sum := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih, List.map_cons,
      List.sum_cons, add_comm]

private theorem win_eq_sum_range (s : List ℕ) (m i : ℕ) :
    win s m i = ∑ k ∈ range m, s.getD (i + k) 0 := by
  unfold win
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

private theorem win_eq_slice_sum (s : List ℕ) (m i : ℕ) (hi : i + m ≤ s.length) :
    win s m i = ((s.drop i).take m).sum := by
  rw [win_eq_sum_range]
  induction s generalizing i m with
  | nil =>
    have h : m = 0 := by simp at hi; omega
    simp [h]
  | cons x s ih =>
    simp only [List.length_cons] at hi
    cases i with
    | zero =>
      cases m with
      | zero => simp
      | succ m =>
        have ih' := ih m 0 (by omega)
        simpa only [Nat.zero_add, Nat.add_zero, List.drop_zero, sum_range_succ', List.getD_cons_succ,
          List.getD_cons_zero, List.take_succ_cons, List.sum_cons, add_comm] using congrArg (x + ·) ih'
    | succ i =>
      rw [List.drop_succ_cons, ← ih m i (by omega)]
      refine sum_congr rfl fun k _ => ?_
      rw [show i.succ + k = (i + k).succ by omega, List.getD_cons_succ]

private theorem motif_span_window {w : List ConnectedProfile} {u : List AtomClass}
    {n k i : ℕ} (h : w.map atomData = (List.replicate n u).flatten) (ht : 0 < u.length)
    (hi : i + k * u.length ≤ w.length) :
    win (w.map spN) (k * u.length) i = k * (u.map classSpan).sum := by
  by_cases he : u = []
  · subst u
    simp [win]
  · let d : AtomClass := (0, 0, 0)
    let f := fun j => classSpan (u.getD j d)
    have hWin : win (w.map spN) (k * u.length) i =
        FusionWindows.span f u.length i (i + k * u.length) := by
      unfold win FusionWindows.span
      refine sum_congr rfl fun j hj => ?_
      have hj' := (mem_Ico.mp hj).2.trans_le hi
      let D := w.getD j (Classical.choice (show Nonempty ConnectedProfile from
        ⟨w[j]'hj'⟩))
      have hh : (w.map spN).getD j 0 = spN (w[j]'hj') := by
        rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map]
      rw [hh, ← classSpan_atomData]
      have hD := motif_class h D hj'
      rw [List.getD_eq_getElem _ _ hj'] at hD
      have hd := Nat.mod_lt j ht
      change atomData (w[j]'hj') = _ at hD
      unfold f
      rw [hD, List.getD_eq_getElem _ _ hd, List.getD_eq_getElem _ _ hd]
    rw [hWin, FusionWindows.span_mul_period f ht, sum_getD_map]

open Classical in
private theorem sum_class_mask (u : List AtomClass) (c : AtomClass) :
    (u.map fun x => if x = c then (1 : ℕ) else 0).sum = (u : Multiset AtomClass).count c := by
  induction u with
  | nil => simp
  | cons e u ih =>
    change (if e = c then 1 else 0) + (u.map fun x => if x = c then (1 : ℕ) else 0).sum =
      Multiset.count c (e ::ₘ (u : Multiset AtomClass))
    rw [ih, Multiset.count_cons]
    by_cases h : e = c
    · subst e
      simp [add_comm]
    · simp [h, Ne.symm h]

open Classical in
private theorem motif_class_window {w : List ConnectedProfile} {u : List AtomClass}
    {n k i : ℕ} (h : w.map atomData = (List.replicate n u).flatten) (ht : 0 < u.length)
    (c : AtomClass) (d : ConnectedProfile) (hi : i + k * u.length ≤ w.length) :
    classCount ((w.drop i).take (k * u.length)) c = k * (u : Multiset AtomClass).count c := by
  let f := fun j => if u.getD j (atomData d) = c then (1 : ℕ) else 0
  have hWin : classCount ((w.drop i).take (k * u.length)) c =
      FusionWindows.span f u.length i (i + k * u.length) := by
    rw [classCount_slice_range w i _ d c hi]
    unfold FusionWindows.span
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine sum_congr rfl fun j hj => ?_
    have hj' : i + j < w.length := by have := mem_range.mp hj; omega
    rw [motif_class h d hj']
  rw [hWin, FusionWindows.span_mul_period f ht]
  change k * (∑ j ∈ range u.length, (fun x : AtomClass => if x = c then (1 : ℕ) else 0)
    (u.getD j (atomData d))) = _
  rw [sum_getD_map u (atomData d) (fun x : AtomClass => if x = c then 1 else 0)]
  rw [sum_class_mask]

private theorem take_window_head (w : List ConnectedProfile) (d : ConnectedProfile) {i j : ℕ}
    (hi : i < w.length) (hj : 0 < j) :
    (w.drop i).take j = w.getD i d :: ((w.drop (i + 1)).take (j - 1)) := by
  have h := List.drop_eq_getElem_cons hi
  rw [← List.getD_eq_getElem _ d hi] at h
  rw [h, show j = (j - 1) + 1 by omega, List.take_succ_cons]
  rw [Nat.add_sub_cancel]

private theorem take_window_last (w : List ConnectedProfile) (d : ConnectedProfile) {i j : ℕ}
    (h : i + j < w.length) :
    ((w.drop i).take (j + 1)) = (w.drop i).take j ++ [w.getD (i + j) d] := by
  have hj : j < (w.drop i).length := by rw [List.length_drop]; omega
  rw [List.take_succ_eq_append_getElem hj, List.getD_eq_getElem _ _ h, List.getElem_drop]

open Classical in
private theorem classCount_add_single (w : List ConnectedProfile) (Z : ConnectedProfile) (c : AtomClass) :
    classCount (w ++ [Z]) c = classCount w c + if atomData Z = c then 1 else 0 := by
  rw [classCount_append]
  simp [classCount, Multiset.count_singleton, eq_comm]

open Classical in
private theorem classCount_add_head (w : List ConnectedProfile) (Z : ConnectedProfile) (c : AtomClass) :
    classCount (Z :: w) c = (if atomData Z = c then 1 else 0) + classCount w c := by
  rw [← List.singleton_append, classCount_append]
  simp [classCount, Multiset.count_singleton, eq_comm]

private theorem map_sum_slice_spN (w : List ConnectedProfile) (j i : ℕ) (hi : i + j ≤ w.length) :
    (((w.drop i).take j).map spN).sum = win (w.map spN) j i := by
  rw [win_eq_slice_sum _ _ _ (by simpa using hi), List.map_take, List.map_drop]

private theorem motif_end_class {w : List ConnectedProfile} {u : List AtomClass} {n i k : ℕ}
    (h : w.map atomData = (List.replicate n u).flatten) (d : ConnectedProfile)
    (hi : i + k * u.length < w.length) :
    atomData (w.getD (i + k * u.length) d) = atomData (w.getD i d) := by
  rw [motif_class h d hi, motif_class h d (by omega : i < w.length), Nat.add_mul_mod_self_right]

private theorem motif_win_parts {w : List ConnectedProfile} {u : List AtomClass} {n i k : ℕ}
    (h : w.map atomData = (List.replicate n u).flatten) (ht : 0 < u.length) (hk : 0 < k)
    (d : ConnectedProfile) (hi : i + k * u.length < w.length) :
    let j := k * u.length
    let A := w.getD i d
    let B := w.getD (i + j) d
    let I := (w.drop (i + 1)).take (j - 1)
    spN A + (I.map spN).sum = k * (u.map classSpan).sum ∧
      (I.map spN).sum + spN B = k * (u.map classSpan).sum := by
  let j := k * u.length
  let A := w.getD i d
  let B := w.getD (i + j) d
  let I := (w.drop (i + 1)).take (j - 1)
  have hj : 0 < j := Nat.mul_pos hk ht
  have hA : (w.drop i).take j = A :: I := take_window_head w d (by omega) hj
  have hB : (w.drop (i + 1)).take j = I ++ [B] := by
    have he := take_window_last w d (i := i + 1) (j := j - 1) (by
      change i + j < w.length at hi
      omega)
    rwa [show i + 1 + (j - 1) = i + j by omega, Nat.sub_add_cancel hj] at he
  have h₁ := motif_span_window h ht (i := i) (k := k) hi.le
  have h₂ := motif_span_window h ht (i := i + 1) (k := k) (by omega)
  rw [← map_sum_slice_spN _ _ _ hi.le, hA, List.map_cons, List.sum_cons] at h₁
  rw [← map_sum_slice_spN _ _ _ (by omega), hB, List.map_append, List.sum_append] at h₂
  refine ⟨h₁, ?_⟩
  change (I.map spN).sum + spN B = _
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using h₂

private theorem windowDeriv_motif {w : List ConnectedProfile} {u : List AtomClass} {n i k : ℕ}
    (h : w.map atomData = (List.replicate n u).flatten) (ht : 0 < u.length) (hk : 0 < k)
    (d : ConnectedProfile) (hi : i + k * u.length < w.length) (v : ℕ+)
    (q : ℕ) (hq : 0 < q) (hv : (v : ℕ) = k * (u.map classSpan).sum + q) :
    let j := k * u.length
    let A := w.getD i d
    let B := w.getD (i + j) d
    let I := (w.drop (i + 1)).take (j - 1)
    let O := w.take i ++ w.drop (i + j + 1)
    windowDerivTerm w d j i v =
      ((O.map topPoly).prod * (I.map kk).prod) *
        (if q ≤ spN A then endpointCross A B (spN A - q) else 0) := by
  let j := k * u.length
  let A := w.getD i d
  let B := w.getD (i + j) d
  let I := (w.drop (i + 1)).take (j - 1)
  let O := w.take i ++ w.drop (i + j + 1)
  have hj : 0 < j := Nat.mul_pos hk ht
  have hB : (w.drop (i + 1)).take j = I ++ [B] := by
    have he := take_window_last w d (i := i + 1) (j := j - 1) (by
      change i + j < w.length at hi
      omega)
    rwa [show i + 1 + (j - 1) = i + j by omega, Nat.sub_add_cancel hj] at he
  obtain ⟨h₁, h₂⟩ := motif_win_parts h ht hk d hi
  change spN A + (I.map spN).sum = _ at h₁
  change (I.map spN).sum + spN B = _ at h₂
  have hc : atomData A = atomData B := (motif_end_class h d hi).symm
  have hr : A.1 = B.1 := class_eq_rows hc
  have hs : spN A = spN B := class_eq_spN hc
  change windowDerivTerm w d j i v = ((O.map topPoly).prod * (I.map kk).prod) * _
  unfold windowDerivTerm
  rw [hB]
  by_cases hh : q ≤ spN A
  · rw [ite_eq_left hh]
    have hd : spN A + (I.map spN).sum + spN B = (v : ℕ) + (spN A - q) := by omega
    have hep := pderiv_merged_window A B I v (spN A - q) (by omega) (by omega) hd
    rw [← hr, neg_one_even_exp, one_mul] at hep
    change ((w.take i).map topPoly).prod *
      pderiv v (topPoly (mergeAtoms A (I ++ [B]))) *
        ((w.drop (i + j + 1)).map topPoly).prod = _
    rw [hep]
    simp only [O, List.map_append, List.prod_append]
    ring
  · rw [ite_eq_right hh, mul_zero]
    have hgt : spN (mergeAtoms A (I ++ [B])) < (v : ℕ) := by
      rw [mergeAtoms_span, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      omega
    change ((w.take i).map topPoly).prod *
      pderiv v (topPoly (mergeAtoms A (I ++ [B]))) *
        ((w.drop (i + j + 1)).map topPoly).prod = _
    rw [below_topPoly _ v hgt, mul_zero, zero_mul]

open Classical in
private theorem motif_window_counts {w : List ConnectedProfile} {u : List AtomClass} {n i k : ℕ}
    (h : w.map atomData = (List.replicate n u).flatten) (ht : 0 < u.length) (hk : 0 < k)
    (d : ConnectedProfile) (hi : i + k * u.length < w.length) (c : AtomClass) :
    let j := k * u.length
    let A := w.getD i d
    let I := (w.drop (i + 1)).take (j - 1)
    let O := w.take i ++ w.drop (i + j + 1)
    let m := (u : Multiset AtomClass).count c
    classCount I c = k * m - (if atomData A = c then 1 else 0) ∧
      classCount O c = (n - k) * m - (if atomData A = c then 1 else 0) := by
  let j := k * u.length
  let A := w.getD i d
  let B := w.getD (i + j) d
  let I := (w.drop (i + 1)).take (j - 1)
  let O := w.take i ++ w.drop (i + j + 1)
  let m := (u : Multiset AtomClass).count c
  let e := if atomData A = c then 1 else 0
  have hj : 0 < j := Nat.mul_pos hk ht
  have htag : atomData B = atomData A := motif_end_class h d hi
  have hA : (w.drop i).take j = A :: I := take_window_head w d (by omega) hj
  have hB : (w.drop i).take (j + 1) = (A :: I) ++ [B] :=
    (take_window_last w d hi).trans (congrArg (· ++ [B]) hA)
  have hh := motif_class_window h ht c d hi.le
  change classCount ((w.drop i).take j) c = k * m at hh
  rw [hA, classCount_add_head] at hh
  change e + classCount I c = k * m at hh
  have htot : classCount w c = n * m := by
    have he := motif_class_window h ht (k := n) (i := 0) c d (by rw [motif_length h, zero_add])
    rwa [List.drop_zero, ← motif_length h, List.take_length] at he
  have he := classCount_window_add w i (j + 1) c
  rw [← Nat.add_assoc, hB, classCount_add_single, classCount_add_head, htag, htot] at he
  change classCount O c + (e + classCount I c + e) = n * m at he
  have hnk : k ≤ n := by
    have hh : k * u.length < n * u.length := by
      have hm := motif_length h
      omega
    exact (Nat.lt_of_mul_lt_mul_right hh).le
  have hsub : (n - k) * m = n * m - k * m := Nat.sub_mul _ _ _
  change classCount I c = k * m - e ∧ classCount O c = (n - k) * m - e
  omega

open Classical in
private noncomputable def commonFactors (T : Finset ConnectedProfile) (u : List AtomClass)
    (n k : ℕ) : CompleteRing :=
  ∏ Z ∈ T, topPoly Z ^ ((n - k) * (u : Multiset AtomClass).count (atomData Z) - 1) *
    kk Z ^ (k * (u : Multiset AtomClass).count (atomData Z) - 1)

private theorem commonFactors_ne_zero (T : Finset ConnectedProfile) (u : List AtomClass)
    (n k : ℕ) (hT : ∀ Z ∈ T, PositiveBlock Z) : commonFactors T u n k ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro Z hZ
  exact mul_ne_zero (pow_ne_zero _ (topPoly_ne_zero Z)) (pow_ne_zero _ (kk_ne_zero Z (hT Z hZ)))

open Classical in
private theorem groupedWindowFactors {w : List ConnectedProfile} {u : List AtomClass} {n i k : ℕ}
    (h : w.map atomData = (List.replicate n u).flatten) (ht : 0 < u.length)
    (hk : 0 < k) (hkn : k < n) (d : ConnectedProfile) (hi : i + k * u.length < w.length)
    (T : Finset ConnectedProfile) (hinj : (T : Set ConnectedProfile).InjOn atomData)
    (hcover : ∀ Z ∈ w, atomData Z ∈ T.image atomData)
    (hcount : ∀ Z ∈ T, 0 < (u : Multiset AtomClass).count (atomData Z))
    {P : ConnectedProfile} (hP : P ∈ T) (hclass : atomData (w.getD i d) = atomData P) :
    let j := k * u.length
    let I := (w.drop (i + 1)).take (j - 1)
    let O := w.take i ++ w.drop (i + j + 1)
    (O.map topPoly).prod * (I.map kk).prod =
      commonFactors T u n k * (∏ Y ∈ T.erase P, topPoly Y * kk Y) := by
  let j := k * u.length
  let I := (w.drop (i + 1)).take (j - 1)
  let O := w.take i ++ w.drop (i + j + 1)
  have hO (Z : ConnectedProfile) (hZ : Z ∈ O) : atomData Z ∈ T.image atomData := by
    apply hcover
    exact (List.mem_append.mp hZ).elim List.mem_of_mem_take List.mem_of_mem_drop
  have hI (Z : ConnectedProfile) (hZ : Z ∈ I) : atomData Z ∈ T.image atomData :=
    hcover Z (List.mem_of_mem_drop (List.mem_of_mem_take hZ))
  have h₁ := product_by_class T O hinj hO (fun d => d.2.2)
  have h₂ := product_by_class T I hinj hI kkD
  have htop : (O.map topPoly).prod = ∏ Z ∈ T, topPoly Z ^ classCount O (atomData Z) := h₁
  have hkk : (I.map kk).prod = ∏ Z ∈ T, kk Z ^ classCount I (atomData Z) := by
    have hm : I.map kk = I.map (fun Z => kkD (atomData Z)) :=
      List.map_congr_left fun Z _ => kk_eq_kkD Z
    rw [hm, h₂]
    exact prod_congr rfl fun Z _ => by rw [kk_eq_kkD]
  change (O.map topPoly).prod * (I.map kk).prod = _
  rw [htop, hkk, ← prod_mul_distrib]
  let f := fun Z => if Z = P then (1 : CompleteRing) else topPoly Z * kk Z
  have hfilter : (∏ Z ∈ T, f Z) = ∏ Z ∈ T.erase P, topPoly Z * kk Z := by
    rw [← mul_prod_erase _ _ hP, show f P = 1 by simp [f], one_mul]
    exact prod_congr rfl fun Y hY => ite_eq_right (mem_erase.mp hY).1
  rw [← hfilter, commonFactors, ← prod_mul_distrib]
  refine prod_congr rfl fun Z hZ => ?_
  obtain ⟨hIn, hOut⟩ := motif_window_counts h ht hk d hi (atomData Z)
  change classCount I (atomData Z) = k * (u : Multiset AtomClass).count (atomData Z) - _ at hIn
  change classCount O (atomData Z) = (n - k) * (u : Multiset AtomClass).count (atomData Z) - _ at hOut
  rw [hclass] at hIn hOut
  by_cases he : Z = P
  · subst Z
    rw [ite_eq_left rfl] at hIn hOut
    rw [hIn, hOut, show f P = 1 by simp [f], mul_one]
  · have hne : atomData P ≠ atomData Z := fun e => he (hinj hP hZ e).symm
    rw [ite_eq_right hne, Nat.sub_zero] at hIn hOut
    rw [hIn, hOut, show f Z = topPoly Z * kk Z from ite_eq_right he]
    have hIn' := Nat.mul_pos hk (hcount Z hZ)
    have hOut' := Nat.mul_pos (Nat.sub_pos_of_lt hkn) (hcount Z hZ)
    have hp : topPoly Z ^ ((n - k) * (u : Multiset AtomClass).count (atomData Z)) =
        topPoly Z ^ ((n - k) * (u : Multiset AtomClass).count (atomData Z) - 1) * topPoly Z :=
      (congrArg (topPoly Z ^ ·) (Nat.sub_add_cancel hOut').symm).trans (pow_succ _ _)
    have hq : kk Z ^ (k * (u : Multiset AtomClass).count (atomData Z)) =
        kk Z ^ (k * (u : Multiset AtomClass).count (atomData Z) - 1) * kk Z :=
      (congrArg (kk Z ^ ·) (Nat.sub_add_cancel hIn').symm).trans (pow_succ _ _)
    rw [hp, hq]
    ring

open Classical in
/-- The coefficient of the aggregate endpoint product at motif lag `j`, retaining each
occurrence in the class. The generator is at height `q` above the shorter window. -/
noncomputable def aggregateAtHeight (w : List ConnectedProfile) (d P : ConnectedProfile)
    (j q : ℕ) : CompleteRing :=
  ∑ i ∈ range (w.length - j),
    if atomData (w.getD i d) = atomData P ∧ q ≤ spN P then
      endpointCross (w.getD i d) (w.getD (i + j) d) (spN P - q)
    else 0

private theorem aggregateAtHeight_noVar {w : List ConnectedProfile} {u : List AtomClass} {n k : ℕ}
    (h : w.map atomData = (List.replicate n u).flatten) (d P : ConnectedProfile) (q : ℕ) :
    NoVar (spN P) (aggregateAtHeight w d P (k * u.length) q) := by
  classical
  unfold aggregateAtHeight
  apply Vanish.sum
  intro i hi
  split_ifs with hclass
  · have hi' : i + k * u.length < w.length := by have := mem_range.mp hi; omega
    have he := motif_end_class h d hi'
    have h₁ := class_eq_spN hclass.1
    rw [← h₁]
    exact endpointCross_noVar (class_eq_spN he.symm) _
  · exact Vanish.zero _

private theorem fullWindowDeriv_eq_classDefect (X : ConnectedProfile) (L : List ConnectedProfile)
    (u : List AtomClass) {n k : ℕ} (h : (X :: L).map atomData = (List.replicate n u).flatten)
    (ht : 0 < u.length) (hk : 0 < k) (hkn : k < n) (v : ℕ+) (q : ℕ)
    (hq : 0 < q) (hv : (v : ℕ) = k * (u.map classSpan).sum + q)
    (T : Finset ConnectedProfile) (hinj : (T : Set ConnectedProfile).InjOn atomData)
    (hcover : ∀ Z ∈ X :: L, atomData Z ∈ T.image atomData)
    (hcount : ∀ Z ∈ T, 0 < (u : Multiset AtomClass).count (atomData Z)) :
    fullWindowDeriv X L (k * u.length) v = commonFactors T u n k *
      classDefect T (fun P => aggregateAtHeight (X :: L) X P (k * u.length) q) := by
  classical
  let w := X :: L
  let j := k * u.length
  let R := range (w.length - j)
  let F := commonFactors T u n k
  let t := fun P => ∏ Y ∈ T.erase P, topPoly Y * kk Y
  let a := fun (i : ℕ) P => if atomData (w.getD i X) = atomData P ∧ q ≤ spN P then
      endpointCross (w.getD i X) (w.getD (i + j) X) (spN P - q) else 0
  rw [fullWindowDeriv_eq_sum X X L, classDefect, mul_sum]
  change (∑ i ∈ R, windowDerivTerm w X j i v) = ∑ P ∈ T, F * (t P * ∑ i ∈ R, a i P)
  have hs : (∑ P ∈ T, F * (t P * ∑ i ∈ R, a i P)) =
      ∑ i ∈ R, ∑ P ∈ T, F * (t P * a i P) := by
    simp_rw [mul_sum]
    exact sum_comm
  rw [hs]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i + j < w.length := by have := mem_range.mp hi; omega
  have hA : w.getD i X ∈ w := by
    have hh : i < w.length := by omega
    rw [List.getD_eq_getElem _ _ hh]
    exact List.getElem_mem hh
  obtain ⟨P, hP, hcls⟩ := mem_image.mp (hcover _ hA)
  have hcls' : atomData (w.getD i X) = atomData P := hcls.symm
  rw [sum_eq_single P]
  · have hf := groupedWindowFactors h ht hk hkn X hi' T hinj hcover hcount hP hcls'
    rw [windowDeriv_motif h ht hk X hi' v q hq hv, hf, class_eq_spN hcls']
    have he : a i P = if q ≤ spN P then
        endpointCross (w.getD i X) (w.getD (i + j) X) (spN P - q) else 0 := by
      simp only [a, hcls', true_and]
    rw [he, mul_assoc]
  · intro Y hY hYP
    have hn : atomData (w.getD i X) ≠ atomData Y := fun he =>
      hYP (hinj hY hP (he.symm.trans hcls'))
    have ha : a i Y = 0 := ite_eq_right (fun h => hn h.1)
    rw [ha, mul_zero, mul_zero]
  · exact fun hn => (hn hP).elim

private theorem mx_motif (X : ConnectedProfile) (L : List ConnectedProfile)
    (u : List AtomClass) {n k : ℕ}
    (h : (X :: L).map atomData = (List.replicate n u).flatten)
    (ht : 0 < u.length) (hkn : k ≤ n) :
    Mx ((X :: L).map spN) (k * u.length) = k * (u.map classSpan).sum := by
  have hm := motif_length h
  have hl := Nat.mul_le_mul_right u.length hkn
  apply le_antisymm
  · refine Mx_le fun i hi => ?_
    simp only [List.length_map] at hi
    rw [motif_span_window h ht (by omega)]
  · rw [← motif_span_window h ht (i := 0) (by omega)]
    exact le_Mx (by simp only [List.length_map]; omega)

private theorem commonFactors_perm {u u' : List AtomClass}
    (he : (u : Multiset AtomClass) = (u' : Multiset AtomClass))
    (T : Finset ConnectedProfile) (n k : ℕ) :
    commonFactors T u n k = commonFactors T u' n k := by
  unfold commonFactors
  rw [he]

/-- At a positive generator height above the shorter window, Schur equality identifies
the aggregate endpoint-product coefficient class by class. The actual class words are
repetitions of two possibly differently ordered motifs with a common class inventory. -/
theorem class_correlation_at_height
    (X Y : ConnectedProfile) (L M : List ConnectedProfile) (u u' : List AtomClass)
    {n k : ℕ} (hu : (X :: L).map atomData = (List.replicate n u).flatten)
    (hu' : (Y :: M).map atomData = (List.replicate n u').flatten)
    (he : atomSchur (atomFold X L) = atomSchur (atomFold Y M))
    (hperm : (u : Multiset AtomClass) = (u' : Multiset AtomClass))
    (ht : 0 < u.length) (hk : 0 < k) (hkn : k < n)
    (T : Finset ConnectedProfile) (hT : ∀ Z ∈ T, PositiveBlock Z)
    (hinj : (T : Set ConnectedProfile).InjOn atomData)
    (hcover : ∀ Z ∈ X :: L, atomData Z ∈ T.image atomData)
    (hcover' : ∀ Z ∈ Y :: M, atomData Z ∈ T.image atomData)
    (hcount : ∀ Z ∈ T, 0 < (u : Multiset AtomClass).count (atomData Z))
    (q : ℕ) (hq : 0 < q) (P : ConnectedProfile) (hP : P ∈ T) :
    aggregateAtHeight (X :: L) X P (k * u.length) q =
      aggregateAtHeight (Y :: M) Y P (k * u.length) q := by
  have hlen : u.length = u'.length := congrArg Multiset.card hperm
  have hsum : (u.map classSpan).sum = (u'.map classSpan).sum :=
    congrArg (fun s : Multiset AtomClass => (s.map classSpan).sum) hperm
  let j := k * u.length
  let g := (u.map classSpan).sum
  let v : ℕ+ := ⟨k * g + q, by omega⟩
  have hvl : (v : ℕ) = k * (u.map classSpan).sum + q := rfl
  have hvr : (v : ℕ) = k * (u'.map classSpan).sum + q := by rw [← hsum]; exact hvl
  have hRows : rowSum (X :: L) = rowSum (Y :: M) := by
    rw [← atomFold_rows, ← atomFold_rows]
    exact BetaDiagram.row_count_of_schur_eq _ _ he
  have hm := motif_length hu
  have hm' := motif_length hu'
  have hj : j ≤ L.length := by
    have hl := Nat.mul_lt_mul_of_pos_right hkn ht
    change k * u.length ≤ L.length
    simp only [List.length_cons] at hm
    omega
  have hj' : j ≤ M.length := by
    have hl := Nat.mul_lt_mul_of_pos_right hkn ht
    change k * u.length ≤ M.length
    simp only [List.length_cons, ← hlen] at hm'
    omega
  have hv₁ : Mx ((X :: L).map spN) j < (v : ℕ) := by
    change Mx ((X :: L).map spN) (k * u.length) < _
    rw [mx_motif X L u hu ht hkn.le, hvl]
    omega
  have hv₂ : Mx ((Y :: M).map spN) j < (v : ℕ) := by
    change Mx ((Y :: M).map spN) (k * u.length) < _
    rw [hlen, mx_motif Y M u' hu' (hlen ▸ ht) hkn.le, hvr]
    omega
  have h₁ := pderiv_hc_above_short X L j v hj hv₁
  have h₂ := pderiv_hc_above_short Y M j v hj' hv₂
  rw [hRows, he, h₂] at h₁
  have hfull := (mul_left_cancel₀ (neg_one_pow_ne_zero j) h₁).symm
  have hC₁ := fullWindowDeriv_eq_classDefect X L u hu ht hk hkn v q hq hvl T hinj hcover hcount
  have hcount' (Z : ConnectedProfile) (hZ : Z ∈ T) :
      0 < (u' : Multiset AtomClass).count (atomData Z) := by rw [← hperm]; exact hcount Z hZ
  have hC₂ := fullWindowDeriv_eq_classDefect Y M u' hu' (hlen ▸ ht) hk hkn v q hq hvr
    T hinj hcover' hcount'
  rw [← hlen, ← commonFactors_perm hperm] at hC₂
  change fullWindowDeriv X L (k * u.length) v = fullWindowDeriv Y M (k * u.length) v at hfull
  rw [hC₁, hC₂] at hfull
  have hC := mul_left_cancel₀ (commonFactors_ne_zero T u n k hT) hfull
  let a := fun P => aggregateAtHeight (X :: L) X P (k * u.length) q
  let b := fun P => aggregateAtHeight (Y :: M) Y P (k * u.length) q
  have hz : classDefect T (fun P => a P - b P) = 0 := by
    unfold classDefect
    simp_rw [mul_sub, sum_sub_distrib]
    exact sub_eq_zero.mpr hC
  have hBelow (Z : ConnectedProfile) (_ : Z ∈ T) : NoVar (spN Z) (a Z - b Z) := by
    apply (aggregateAtHeight_noVar hu X Z q).sub
    change NoVar (spN Z) (aggregateAtHeight (Y :: M) Y Z (k * u.length) q)
    rw [hlen]
    exact aggregateAtHeight_noVar hu' Y Z q
  exact sub_eq_zero.mp ((classDefect_eq_zero_iff T hT hinj _ hBelow).mp hz P hP)

open Classical in
private theorem motif_representatives (w w' : List ConnectedProfile) (u u' : List AtomClass) (n : ℕ)
    (hn : 0 < n) (hu : w.map atomData = (List.replicate n u).flatten)
    (hu' : w'.map atomData = (List.replicate n u').flatten)
    (hperm : (u : Multiset AtomClass) = (u' : Multiset AtomClass))
    (hw : ∀ Z ∈ w, PositiveBlock Z)
    (P : ConnectedProfile) (hP : PositiveBlock P) (hPm : atomData P ∈ u) :
    ∃ T : Finset ConnectedProfile, P ∈ T ∧ (∀ Z ∈ T, PositiveBlock Z) ∧
      (T : Set ConnectedProfile).InjOn atomData ∧
      (∀ Z ∈ w, atomData Z ∈ T.image atomData) ∧
      (∀ Z ∈ w', atomData Z ∈ T.image atomData) ∧
      ∀ Z ∈ T, 0 < (u : Multiset AtomClass).count (atomData Z) := by
  let S := u.toFinset
  have hrep (c : ↥S) : ∃ Z, PositiveBlock Z ∧ atomData Z = c := by
    have hm : c.val ∈ w.map atomData := by
      rw [hu, List.mem_flatten]
      exact ⟨u, List.mem_replicate.mpr ⟨hn.ne', rfl⟩, List.mem_toFinset.mp c.2⟩
    obtain ⟨Z, hZ, h⟩ := List.mem_map.mp hm
    exact ⟨Z, hw Z hZ, h⟩
  choose r hr he using hrep
  let f : ↥S → ConnectedProfile := fun c => if c.val = atomData P then P else r c
  let T := S.attach.image f
  have hfc (c : ↥S) : atomData (f c) = c := by
    unfold f
    split_ifs with h
    · exact h.symm
    · exact he c
  have hcover (c : AtomClass) (hc : c ∈ u) : c ∈ T.image atomData :=
    mem_image.mpr ⟨f ⟨c, List.mem_toFinset.mpr hc⟩, mem_image.mpr ⟨_, mem_attach _ _, rfl⟩,
      hfc ⟨c, List.mem_toFinset.mpr hc⟩⟩
  refine ⟨T, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine mem_image.mpr ⟨⟨atomData P, List.mem_toFinset.mpr hPm⟩, mem_attach _ _, ?_⟩
    simp [f]
  · intro Z hZ
    obtain ⟨c, -, rfl⟩ := mem_image.mp hZ
    unfold f
    split_ifs
    · exact hP
    · exact hr c
  · intro Z hZ Y hY hZY
    obtain ⟨c, -, rfl⟩ := mem_image.mp hZ
    obtain ⟨b, -, rfl⟩ := mem_image.mp hY
    exact congrArg f (Subtype.ext ((hfc c).symm.trans (hZY.trans (hfc b))))
  · intro Z hZ
    have hh := List.mem_map_of_mem (f := atomData) hZ
    rw [hu, List.mem_flatten] at hh
    obtain ⟨a, ha, hm⟩ := hh
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp ha
    exact hcover _ hm
  · intro Z hZ
    have hh := List.mem_map_of_mem (f := atomData) hZ
    rw [hu', List.mem_flatten] at hh
    obtain ⟨a, ha, hm⟩ := hh
    obtain ⟨_, ha⟩ := List.mem_replicate.mp ha
    have hm' : atomData Z ∈ (u' : Multiset AtomClass) := by rwa [ha] at hm
    exact hcover _ (Multiset.mem_coe.mp (hperm.symm ▸ hm'))
  · intro Z hZ
    obtain ⟨c, -, rfl⟩ := mem_image.mp hZ
    rw [hfc]
    exact Multiset.count_pos.mpr (List.mem_toFinset.mp c.2)

open Classical in
/-- The unnormalized aggregate at a deficit from the span of the actual class. -/
noncomputable def aggregateDeficit (w : List ConnectedProfile) (d P : ConnectedProfile)
    (j δ : ℕ) : CompleteRing :=
  ∑ i ∈ range (w.length - j),
    if atomData (w.getD i d) = atomData P then endpointCross (w.getD i d) (w.getD (i + j) d) δ else 0

private theorem aggregateAtHeight_eq_deficit (w : List ConnectedProfile) (d P : ConnectedProfile)
    (j δ : ℕ) (hδ : δ < spN P) :
    aggregateAtHeight w d P j (spN P - δ) = aggregateDeficit w d P j δ := by
  classical
  unfold aggregateAtHeight aggregateDeficit
  simp only [Nat.sub_le, and_true]
  rw [show spN P - (spN P - δ) = δ by omega]

private theorem endpointCross_zero (P : ConnectedProfile) : endpointCross P P 0 = kk P ^ 2 := by
  have hindex (i j : Fin (P.1 + 1)) :
      P.2.xi 0 - P.2.xi i + P.2.zeta j = (0 : ℤ) ↔ i = 0 ∧ j = Fin.last P.1 := by
    have hi := P.2.xi_strictAnti.antitone (Fin.zero_le i)
    have hj := P.2.zeta_nonneg j
    constructor
    · intro h
      exact ⟨P.2.xi_strictAnti.injective (by omega),
        P.2.zeta_strictAnti.injective (by rw [P.2.zeta_last]; omega)⟩
    · rintro ⟨rfl, rfl⟩
      rw [P.2.zeta_last, sub_self, zero_add]
  unfold endpointCross
  simp only [Nat.cast_zero, hindex]
  rw [sum_eq_single 0]
  · simp only [true_and, sum_ite_eq', mem_univ, ite_true, leftTerm, rightTerm, ← kk_eq_top_cof]
    have he := neg_one_even_exp P.1
    rw [pow_add] at he
    calc
      _ = (((-1 : CompleteRing) ^ P.1) * (-1) ^ P.1) * kk P ^ 2 := by ring
      _ = _ := by rw [he, one_mul]
  · intro i _ hi
    simp [hi]
  · simp

private abbrev EndpointField := FractionRing CompleteRing
private noncomputable abbrev fieldMap := algebraMap CompleteRing EndpointField

private noncomputable def referenceEndpointProduct (P : ConnectedProfile) : PowerSeries EndpointField :=
  PowerSeries.mk (fun d => fieldMap (endpointCross P P d))

/-- The common endpoint-product series used for normalization is a unit. -/
theorem reference_endpoint_constant_ne_zero (P : ConnectedProfile) (hP : PositiveBlock P) :
    PowerSeries.constantCoeff (referenceEndpointProduct P) ≠ 0 := by
  unfold referenceEndpointProduct
  rw [PowerSeries.constantCoeff_mk, endpointCross_zero]
  intro h
  exact (pow_ne_zero 2 (kk_ne_zero P hP))
    ((IsFractionRing.injective CompleteRing EndpointField) (h.trans (map_zero _).symm))

/-- The sum of endpoint products of the given class, divided by the endpoint product
of a reference block in that class. Coefficients at and beyond the class span are not compared. -/
noncomputable def normalizedClassCorrelation (w : List ConnectedProfile) (d P : ConnectedProfile)
    (j : ℕ) : PowerSeries EndpointField :=
  PowerSeries.mk (fun δ => fieldMap (aggregateDeficit w d P j δ)) * (referenceEndpointProduct P)⁻¹

/-- **`lem:class-correlation`.** For Schur-equal actual zero-join words with known repeated
class motifs, each aggregate normalized endpoint coefficient is determined below the
class span. The motifs may have different order but have the same inventory. -/
theorem class_correlation (X Y : ConnectedProfile) (L M : List ConnectedProfile) (u u' : List AtomClass)
    {n k : ℕ} (hu : (X :: L).map atomData = (List.replicate n u).flatten)
    (hu' : (Y :: M).map atomData = (List.replicate n u').flatten)
    (hX : ∀ Z ∈ X :: L, PositiveBlock Z)
    (he : atomSchur (atomFold X L) = atomSchur (atomFold Y M))
    (hperm : (u : Multiset AtomClass) = (u' : Multiset AtomClass))
    (ht : 0 < u.length) (hk : 0 < k) (hkn : k < n)
    (P : ConnectedProfile) (hP : PositiveBlock P) (hPm : atomData P ∈ u)
    (δ : ℕ) (hδ : δ < spN P) :
    PowerSeries.coeff δ (normalizedClassCorrelation (X :: L) X P (k * u.length)) =
      PowerSeries.coeff δ (normalizedClassCorrelation (Y :: M) Y P (k * u.length)) := by
  obtain ⟨T, hPT, hT, hinj, hcover, hcover', hcount⟩ :=
    motif_representatives (X :: L) (Y :: M) u u' n (by omega) hu hu' hperm hX P hP hPm
  unfold normalizedClassCorrelation
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine sum_congr rfl fun ij hij => ?_
  simp only [PowerSeries.coeff_mk]
  congr 2
  have hij' := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  have hδ' : ij.1 < spN P := by omega
  have hh := class_correlation_at_height X Y L M u u' hu hu' he hperm ht hk hkn
    T hT hinj hcover hcover' hcount (spN P - ij.1) (Nat.sub_pos_of_lt hδ') P hPT
  simpa only [aggregateAtHeight_eq_deficit _ _ _ _ _ hδ'] using hh

private theorem cof_eq_adj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι CompleteRing) (i j : ι) :
    SkewRibbonPeriod.cof A i j = A.adjugate j i := by
  rw [SkewRibbonPeriod.cof_eq_updateRow, Matrix.adjugate_apply]

private theorem endpoint_cof_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι CompleteRing) (v : ℕ+) (p q : ι) :
    (∑ i, ∑ j, pderiv v (A i j) * SkewRibbonPeriod.cof A i q * SkewRibbonPeriod.cof A p j) =
      SkewRibbonPeriod.cof A p q * pderiv v A.det -
        A.det * pderiv v (SkewRibbonPeriod.cof A p q) := by
  let D : Derivation ℚ CompleteRing CompleteRing := pderiv v
  have h : (A * A.adjugate).map ⇑D = (A.det • (1 : Matrix ι ι CompleteRing)).map ⇑D := by
    rw [Matrix.mul_adjugate]
  rw [SkewPeriodComparison.map_derivation_mul, smul_one_eq_diagonal, diagonal_map (map_zero D)] at h
  have hr := congrArg (A.adjugate * ·) h
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, Matrix.adjugate_mul, smul_mul, Matrix.one_mul] at hr
  have he := congrFun (congrFun hr q) p
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Matrix.map_apply]
    at he
  have hprod : (A.adjugate * A.map ⇑D * A.adjugate) q p =
      ∑ i, ∑ j, D (A i j) * A.adjugate q i * A.adjugate j p := by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, sum_mul, Matrix.map_apply]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  rw [hprod] at he
  simp only [cof_eq_adj]
  change (∑ i, ∑ j, D (A i j) * A.adjugate q i * A.adjugate j p) =
    A.adjugate q p * D A.det - A.det * D (A.adjugate q p)
  linear_combination he

/-- The same-block endpoint product is determined through deficits below its span, by
the top Schur polynomial and its corner coefficient. -/
theorem endpointCross_self (P : ConnectedProfile) (d : ℕ) (hd : d < spN P) :
    let v : ℕ+ := ⟨spN P - d, Nat.sub_pos_of_lt hd⟩
    endpointCross P P d = kk P * pderiv v (topPoly P) - topPoly P * pderiv v (kk P) := by
  let v : ℕ+ := ⟨spN P - d, Nat.sub_pos_of_lt hd⟩
  have hv : (v : ℤ) = P.2.xi 0 - d := by
    have he := spN_cast P
    change (((spN P - d : ℕ)) : ℤ) = _
    omega
  change endpointCross P P d = _
  have h := endpoint_cof_sum (topBoard P) v 0 (Fin.last P.1)
  rw [← topPoly_eq_det_topBoard, ← kk_eq_top_cof] at h
  rw [← h]
  unfold endpointCross
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [topBoard_deriv_eq]
  have he : (v : ℤ) = P.2.xi i - P.2.zeta j ↔
      P.2.xi 0 - P.2.xi i + P.2.zeta j = (d : ℤ) := by rw [hv]; omega
  by_cases hc : P.2.xi 0 - P.2.xi i + P.2.zeta j = (d : ℤ)
  · rw [ite_eq_left hc, ite_eq_left (he.mpr hc), one_mul, leftTerm, rightTerm]
    calc
      _ = ((-1 : CompleteRing) ^ (P.1 + P.1)) *
          (SkewRibbonPeriod.cof (topBoard P) i (Fin.last P.1) *
            SkewRibbonPeriod.cof (topBoard P) 0 j) := by rw [pow_add]; ring
      _ = _ := by rw [neg_one_even_exp, one_mul]
  · rw [ite_eq_right hc, ite_eq_right (fun hp => hc (he.mp hp)), zero_mul, zero_mul]

/-- The two endpoint products of actual blocks in the same class agree below their span. -/
theorem endpointCross_self_eq_of_class {P Q : ConnectedProfile} (h : atomData P = atomData Q)
    (d : ℕ) (hd : d < spN P) : endpointCross P P d = endpointCross Q Q d := by
  have hs := class_eq_spN h
  have ht : topPoly P = topPoly Q := congrArg (fun c : AtomClass => c.2.2) h
  have hk : kk P = kk Q := by rw [kk_eq_kkD, kk_eq_kkD, h]
  rw [endpointCross_self P d hd, endpointCross_self Q d (hs ▸ hd), ht, hk]
  have he : (⟨spN P - d, Nat.sub_pos_of_lt hd⟩ : ℕ+) =
      (⟨spN Q - d, Nat.sub_pos_of_lt (hs ▸ hd)⟩ : ℕ+) := PNat.eq (by simp [hs])
  rw [he]

/-- The signed left endpoint series in natural deficit order. -/
noncomputable def leftEndpoint (P : ConnectedProfile) : PowerSeries EndpointField :=
  ∑ i : Fin (P.1 + 1), PowerSeries.monomial (P.2.xi 0 - P.2.xi i).toNat (fieldMap (leftTerm P i))

/-- The signed right endpoint series in natural deficit order. -/
noncomputable def rightEndpoint (P : ConnectedProfile) : PowerSeries EndpointField :=
  ∑ j : Fin (P.1 + 1), PowerSeries.monomial (P.2.zeta j).toNat (fieldMap (rightTerm P j))

/-- The finite cofactor sum is the coefficient of the product of both endpoint series. -/
theorem coeff_endpoint_product (X Y : ConnectedProfile) (d : ℕ) :
    PowerSeries.coeff d (leftEndpoint X * rightEndpoint Y) = fieldMap (endpointCross X Y d) := by
  unfold leftEndpoint rightEndpoint endpointCross
  rw [sum_mul, map_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, map_sum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [PowerSeries.monomial_mul_monomial, PowerSeries.coeff_monomial]
  have hi : 0 ≤ X.2.xi 0 - X.2.xi i :=
    sub_nonneg.mpr (X.2.xi_strictAnti.antitone (Fin.zero_le i))
  have hj := Y.2.zeta_nonneg j
  have he : d = (X.2.xi 0 - X.2.xi i).toNat + (Y.2.zeta j).toNat ↔
      X.2.xi 0 - X.2.xi i + Y.2.zeta j = (d : ℤ) := by omega
  by_cases h : X.2.xi 0 - X.2.xi i + Y.2.zeta j = (d : ℤ)
  · rw [ite_eq_left h, ite_eq_left (he.mpr h), map_mul]
  · rw [ite_eq_right h, ite_eq_right (fun he' => h (he.mp he')), map_zero]

theorem left_endpoint_constant_ne_zero (P : ConnectedProfile) (hP : PositiveBlock P) :
    PowerSeries.constantCoeff (leftEndpoint P) ≠ 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  unfold leftEndpoint
  rw [map_sum]
  simp only [PowerSeries.coeff_monomial]
  rw [sum_eq_single 0]
  · simp only [sub_self, Int.toNat_zero, ite_true, leftTerm, ← kk_eq_top_cof]
    have he : (-1 : CompleteRing) ^ P.1 * kk P ≠ 0 :=
      mul_ne_zero (AtomInventoryWindows.neg_one_pow_ne_zero _) (kk_ne_zero P hP)
    exact fun h => he ((IsFractionRing.injective CompleteRing EndpointField) (h.trans (map_zero _).symm))
  · intro i _ hi
    apply ite_eq_right
    have he := P.2.xi_strictAnti (lt_of_le_of_ne (Fin.zero_le i) (Ne.symm hi))
    omega
  · simp

open Classical in
/-- Sum of the actual left endpoint ratios, counting each starting occurrence separately. -/
noncomputable def classRatioCorrelation (w : List ConnectedProfile) (d P : ConnectedProfile)
    (j : ℕ) : PowerSeries EndpointField :=
  ∑ i ∈ range (w.length - j),
    if atomData (w.getD i d) = atomData P then
      leftEndpoint (w.getD i d) * (leftEndpoint (w.getD (i + j) d))⁻¹ else 0

private theorem coeff_mul_congr_left (a b c : PowerSeries EndpointField) (δ : ℕ)
    (h : ∀ e ≤ δ, PowerSeries.coeff e a = PowerSeries.coeff e b) :
    PowerSeries.coeff δ (a * c) = PowerSeries.coeff δ (b * c) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine sum_congr rfl fun ij hij => ?_
  have hh := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [h ij.1 (by omega)]

private theorem referenceEndpointProduct_eq (P : ConnectedProfile) :
    referenceEndpointProduct P = leftEndpoint P * rightEndpoint P := by
  ext d
  rw [coeff_endpoint_product]
  exact PowerSeries.coeff_mk _ _

private theorem normalize_endpoint_to_ratio {A B P : ConnectedProfile}
    (hclass : atomData B = atomData P) (hB : PositiveBlock B) (hP : PositiveBlock P)
    (δ : ℕ) (hδ : δ < spN P) :
    PowerSeries.coeff δ (leftEndpoint A * rightEndpoint B * (referenceEndpointProduct P)⁻¹) =
      PowerSeries.coeff δ (leftEndpoint A * (leftEndpoint B)⁻¹) := by
  let q := referenceEndpointProduct P
  let L := leftEndpoint A * (leftEndpoint B)⁻¹
  have hinv : (leftEndpoint B)⁻¹ * leftEndpoint B = 1 :=
    PowerSeries.inv_mul_cancel _ (left_endpoint_constant_ne_zero B hB)
  have hkill : q * q⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (reference_endpoint_constant_ne_zero P hP)
  have hfac : leftEndpoint A * rightEndpoint B * q⁻¹ =
      (leftEndpoint B * rightEndpoint B * q⁻¹) * L := by
    unfold L
    calc
      _ = leftEndpoint A * rightEndpoint B * q⁻¹ * ((leftEndpoint B)⁻¹ * leftEndpoint B) := by
        rw [hinv, mul_one]
      _ = _ := by ac_rfl
  change PowerSeries.coeff δ (leftEndpoint A * rightEndpoint B * q⁻¹) = PowerSeries.coeff δ L
  calc
    _ = PowerSeries.coeff δ ((leftEndpoint B * rightEndpoint B * q⁻¹) * L) := by rw [hfac]
    _ = PowerSeries.coeff δ ((q * q⁻¹) * L) := by
      apply coeff_mul_congr_left
      intro e he
      apply coeff_mul_congr_left
      intro g hg
      have hSpan := class_eq_spN hclass
      have hbg : g < spN B := by omega
      have href : q = leftEndpoint P * rightEndpoint P := referenceEndpointProduct_eq P
      rw [href, coeff_endpoint_product, coeff_endpoint_product,
        endpointCross_self_eq_of_class hclass g hbg]
    _ = _ := by rw [hkill, one_mul]

/-- Below the class span, the normalized endpoint correlation is exactly the sum of the
actual left endpoint ratios. This conversion uses the same-class self-product identity. -/
theorem normalizedClassCorrelation_coeff_eq_ratio
    (w : List ConnectedProfile) (u : List AtomClass) {n k : ℕ}
    (h : w.map atomData = (List.replicate n u).flatten)
    (hw : ∀ Z ∈ w, PositiveBlock Z) (d P : ConnectedProfile) (hP : PositiveBlock P)
    (δ : ℕ) (hδ : δ < spN P) :
    PowerSeries.coeff δ (normalizedClassCorrelation w d P (k * u.length)) =
      PowerSeries.coeff δ (classRatioCorrelation w d P (k * u.length)) := by
  classical
  let j := k * u.length
  let a := fun i => w.getD i d
  let b := fun i => w.getD (i + j) d
  let R := range (w.length - j)
  let C := fun i => atomData (a i) = atomData P
  have hs : PowerSeries.mk (fun e => fieldMap (aggregateDeficit w d P j e)) =
      ∑ i ∈ R, if C i then leftEndpoint (a i) * rightEndpoint (b i) else 0 := by
    ext e
    rw [PowerSeries.coeff_mk, map_sum]
    unfold aggregateDeficit
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : C i
    · rw [ite_eq_left hi, ite_eq_left hi, coeff_endpoint_product]
    · rw [ite_eq_right hi, ite_eq_right hi, map_zero, map_zero]
  unfold normalizedClassCorrelation
  change PowerSeries.coeff δ (PowerSeries.mk (fun e => fieldMap (aggregateDeficit w d P j e)) *
    (referenceEndpointProduct P)⁻¹) = _
  rw [hs, sum_mul, map_sum]
  unfold classRatioCorrelation
  rw [map_sum]
  refine sum_congr rfl fun i hi => ?_
  by_cases hh : C i
  · rw [ite_eq_left hh, ite_eq_left hh]
    have hir : i + j < w.length := by have := mem_range.mp hi; omega
    have he : atomData (b i) = atomData P := (motif_end_class h d hir).trans hh
    have hb : PositiveBlock (b i) := hw _ (by
      change w.getD (i + j) d ∈ w
      rw [List.getD_eq_getElem _ _ hir]
      exact List.getElem_mem hir)
    exact normalize_endpoint_to_ratio he hb hP δ hδ
  · rw [ite_eq_right hh, ite_eq_right hh, zero_mul]

/-- The ratio form of `lem:class-correlation`, with all occurrences retained. -/
theorem class_correlation_ratios
    (X Y : ConnectedProfile) (L M : List ConnectedProfile) (u u' : List AtomClass)
    {n k : ℕ} (hu : (X :: L).map atomData = (List.replicate n u).flatten)
    (hu' : (Y :: M).map atomData = (List.replicate n u').flatten)
    (hX : ∀ Z ∈ X :: L, PositiveBlock Z) (hY : ∀ Z ∈ Y :: M, PositiveBlock Z)
    (he : atomSchur (atomFold X L) = atomSchur (atomFold Y M))
    (hperm : (u : Multiset AtomClass) = (u' : Multiset AtomClass))
    (ht : 0 < u.length) (hk : 0 < k) (hkn : k < n)
    (P : ConnectedProfile) (hP : PositiveBlock P) (hPm : atomData P ∈ u)
    (δ : ℕ) (hδ : δ < spN P) :
    PowerSeries.coeff δ (classRatioCorrelation (X :: L) X P (k * u.length)) =
      PowerSeries.coeff δ (classRatioCorrelation (Y :: M) Y P (k * u.length)) := by
  have heq : u.length = u'.length := congrArg Multiset.card hperm
  have hl := normalizedClassCorrelation_coeff_eq_ratio _ _ (k := k) hu hX X P hP δ hδ
  have hr := normalizedClassCorrelation_coeff_eq_ratio _ _ (k := k) hu' hY Y P hP δ hδ
  rw [← heq] at hr
  exact hl.symm.trans ((class_correlation X Y L M u u' hu hu' hX he hperm
    ht hk hkn P hP hPm δ hδ).trans hr)

private theorem periodic_word_copies {α : Type*} (w : List α) (d : α) {n t : ℕ}
    (hn : 0 < n) (ht : 0 < t) (hLen : w.length = n * t)
    (hPer : ∀ i, i + t < w.length → w.getD (i + t) d = w.getD i d) :
    w = (List.replicate n (w.take t)).flatten := by
  have htake : (w.take t).length = t := List.length_take_of_le
    (hLen.symm ▸ Nat.le_mul_of_pos_left t hn)
  have hphase (i : ℕ) (hi : i < w.length) : w.getD i d = w.getD (i % t) d := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases h : i < t
      · rw [Nat.mod_eq_of_lt h]
      · have hs : i - t + t = i := Nat.sub_add_cancel (Nat.le_of_not_gt h)
        have hprev := hPer (i - t) (by rwa [hs])
        rw [hs] at hprev
        rw [hprev, ih (i - t) (by omega) (by omega), ← Nat.mod_eq_sub_mod (Nat.le_of_not_gt h)]
  apply List.ext_getElem
  · rw [length_copies, htake, hLen]
  · intro i hi hi'
    rw [← List.getD_eq_getElem _ d hi, ← List.getD_eq_getElem _ d hi',
      getD_copies _ _ _ _ (by rw [htake, ← hLen]; exact hi), htake, hphase i hi]
    have hit : i % t < (w.take t).length := by rw [htake]; exact Nat.mod_lt _ ht
    have hiw : i % t < w.length := (Nat.mod_le _ _).trans_lt hi
    rw [List.getD_eq_getElem _ _ hit, List.getD_eq_getElem _ _ hiw, List.getElem_take]

/-- The cyclic class period produced by `parallel_class_order` gives the repeated-list
presentation used by the correlation theorems. -/
theorem periodic_classes_copies (w : List ConnectedProfile) (d : ConnectedProfile)
    {n t : ℕ} (hn : 0 < n) (ht : 0 < t) (hLen : w.length = n * t)
    (hPer : ∀ i, atomData (w.getD ((i + t) % w.length) d) =
      atomData (w.getD (i % w.length) d)) :
    w.map atomData = (List.replicate n ((w.map atomData).take t)).flatten := by
  apply periodic_word_copies (w.map atomData) (atomData d) hn ht (by simpa using hLen)
  intro i hi
  have hi' : i + t < w.length := by simpa using hi
  rw [List.getD_map w d atomData, List.getD_map w d atomData]
  simpa only [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt (show i < w.length by omega)] using hPer i

end SkewPeriodComparison.PrimitiveClassCorrelation
