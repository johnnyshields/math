/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonFourier.Grid.Defs
import SkewRibbonClock.Bridge.Boundary

/-!
# The marked identity and the ratio of the row series

Formalizes `shields-2026-skew-ribbon-fourier.tex`, section `sec:columns`
(`lem:marked-gap`, `eq:marked`, `eq:slots`, `eq:ratio`, the supported rows).

`marked_of_G_eq` is `lem:marked-gap` for cut sets with equal inventories: the series `bdry h S` of
`eq:slots`, for generic generators `h` in any commutative ring, agree in the product of the
series of a ribbon and of its reversal.  It is the marked product identity of the sibling
development, transported along the ring map `h_l ↦ -h_l` (the paper writes `(1 - h) U = 0` at a
cut where the sibling writes `(1 + h) R = 0`) and identified with `bdry` by uniqueness of the
boundary series.  For generators supported on the multiples of `d`, `bdry` is supported there and
equals the row series (`bdry_gridGen_mul`); `ratio` is `eq:ratio` for the row series, and
`ratio_eq` gives both quotients of `eq:ratio`.  `S_supported` is the linear coefficient of the
monomial `X i` in `Rcoef i`, which is `c_{d i} - f_{d i}`.  Sorry-free.
-/

namespace SkewRibbonFourier

namespace Grid

open SkewRibbonCoarsenings SkewRibbonAYB SkewRibbonClock Finset

/-! ### The series `bdry` -/

theorem sum_Ioc_zero_eq_range {B : Type*} [AddCommMonoid B] (F : ℕ → B) (k : ℕ) :
    ∑ l ∈ Ioc 0 k, F l = ∑ a ∈ range k, F (a + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), ih, Finset.sum_range_succ]

section Bdry

variable {B : Type*} [CommRing B]

theorem bdry_zero (h : ℕ → B) (S : Finset ℕ) : bdry h S 0 = 1 := by
  rw [bdry]; simp

theorem bdry_of_notMem (h : ℕ → B) {S : Finset ℕ} {i : ℕ} (hi : 0 < i) (hS : i ∉ S) :
    bdry h S i = 0 := by
  rw [bdry]; simp [hi.ne', hS]

theorem bdry_of_mem (h : ℕ → B) {S : Finset ℕ} {i : ℕ} (hi : 0 < i) (hS : i ∈ S) :
    bdry h S i = ∑ l ∈ Ioc 0 i, h l * bdry h S (i - l) := by
  rw [bdry]
  simp only [hi.ne', hS, ite_true, ite_false]
  exact Finset.sum_attach (Ioc 0 i) (fun l => h l * bdry h S (i - l))

/-- The coefficient of a product of two series given by sequences. -/
theorem coeff_mk_mul_mk (f g : ℕ → B) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.mk f * PowerSeries.mk g) =
      ∑ a ∈ range (k + 1), f a * g (k - a) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [PowerSeries.coeff_mk]

/-- The series `bdry h S` is the boundary solution for the generators `1 - h` and the cut set `S`
(`eq:slots`). -/
theorem isBoundary_bdry (N : ℕ) {S : Finset ℕ} (hS : IsCutSet N S) (h : ℕ → B) :
    IsBoundary N (PowerSeries.mk fun l => if l = 0 then (1 : B) else -h l) S
      (PowerSeries.mk (bdry h S)) where
  zero := by simp [bdry_zero]
  proper := fun i hi _ hS => by simp [bdry_of_notMem h hi hS]
  cut := by
    intro k hk
    have hk0 : 0 < k := (Finset.mem_Ioo.mp (hS hk)).1
    rw [coeff_mk_mul_mk, Finset.sum_range_succ']
    simp only [Nat.sub_zero, ite_true, one_mul, Nat.add_one_ne_zero, ite_false]
    rw [bdry_of_mem h hk0 hk, sum_Ioc_zero_eq_range]
    simp only [neg_mul]
    rw [Finset.sum_neg_distrib]
    ring

end Bdry

/-! ### `lem:marked-gap` -/

section Marked

/-- The ring map `Λ_ℤ → B` sending `h_l` to `-h l` (for `l > 0`). -/
noncomputable def negSpec {B : Type*} [CommRing B] (h : ℕ → B) : Lam →+* B :=
  MvPolynomial.eval₂Hom (Int.castRingHom B) fun j : ℕ+ => -h j

theorem negSpec_hgen {B : Type*} [CommRing B] (h : ℕ → B) (l : ℕ) :
    negSpec h (hgen l) = if l = 0 then 1 else -h l := by
  by_cases hl : l = 0
  · subst hl; simp [hgen_zero]
  · have hl' : 0 < l := Nat.pos_of_ne_zero hl
    have : hgen l = MvPolynomial.X ⟨l, hl'⟩ := by simp [hgen, hl']
    rw [this]
    simp only [hl, ↓reduceIte]
    exact MvPolynomial.eval₂_X _ _ _

/-- The coefficients of the boundary series `R_U`, specialized along `negSpec h`, are `bdry h S`
for the cut set `S` of `U`, up to degree `N`. -/
theorem coeff_map_Rvec {B : Type*} [CommRing B] {N : ℕ} (U : CutList N) (h : ℕ → B) {i : ℕ}
    (hi : i ≤ N) :
    PowerSeries.coeff i (PowerSeries.map (negSpec h) (ser (Rvec hgen U))) =
      bdry h (cutSetOf U) i := by
  have h1 := (Rvec_isBoundary hgen hgen_zero U).map (negSpec h)
  have hη : PowerSeries.map (negSpec h) (PowerSeries.mk hgen) =
      PowerSeries.mk fun l => if l = 0 then (1 : B) else -h l := by
    ext l; simp [negSpec_hgen]
  rw [hη] at h1
  have h2 := isBoundary_bdry N (isCutSet_cutSetOf U) h
  have := h1.coeff_eq (by simp [PowerSeries.constantCoeff_mk]) h2 i hi
  simpa using this

/-- The marked product of the boundary series of `U` and of its reversal, specialized along
`negSpec h`, is the product of the corresponding `bdry` series. -/
theorem coeff_map_product {B : Type*} [CommRing B] {N : ℕ} (U : CutList N) (h : ℕ → B) {i : ℕ}
    (hi : i ≤ N) :
    PowerSeries.coeff i (PowerSeries.map (negSpec h) (ser (Rvec hgen U) * ser (Lvec hgen U))) =
      ∑ l ∈ range (i + 1), bdry h (cutSetOf U) l * bdry h (revCuts N (cutSetOf U)) (i - l) := by
  rw [map_mul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' := Finset.mem_range.mp ha
  rw [coeff_map_Rvec U h (by omega), show Lvec hgen U = Rvec hgen U.rev from rfl,
    coeff_map_Rvec U.rev h (by omega), cutSetOf_rev]

/-- `lem:marked-gap`: equal inventories give the marked identity `eq:marked` for every
specialization of the generators, below `z^N`. -/
theorem marked_of_G_eq {N : ℕ} {F H : Finset ℕ} (hN : 0 < N) (hF : IsCutSet N F)
    (hH : IsCutSet N H) (hG : G N F = G N H) : MarkedIdentity N F H := by
  intro B _ h i hi
  have hr : ribbon N F = ribbon N H := (schur_eq_iff_G_eq hN hF hH).mpr hG
  have hp := congrFun (product_eq hN hF hH hr) ⟨i, by omega⟩
  rw [serMul_apply, serMul_apply] at hp
  have := congrArg (negSpec h) hp
  rw [← PowerSeries.coeff_map, ← PowerSeries.coeff_map] at this
  rw [coeff_map_product _ h hi.le, coeff_map_product _ h hi.le, cutSetOf_ofFinset hF,
    cutSetOf_ofFinset hH] at this
  exact this

end Marked

/-! ### Sparsity and the row series -/

section Sparse

/-- Generators supported on the multiples of `d`: `h_{d j} = X j`, all other `h` zero. -/
noncomputable def gridGen (d : ℕ) (l : ℕ) : K := if d ∣ l then MvPolynomial.X (l / d) else 0

theorem rowSeries_of_pos (b : ℕ → Prop) [DecidablePred b] {j : ℕ} (hj : 0 < j) :
    rowSeries b j = if b j then ∑ l ∈ Ioc 0 j, MvPolynomial.X l * rowSeries b (j - l) else 0 := by
  rw [rowSeries]
  simp only [hj.ne', ite_false]
  split_ifs with hb
  · exact Finset.sum_attach (Ioc 0 j) (fun l => MvPolynomial.X l * rowSeries b (j - l))
  · rfl

/-- Reindexing a sum supported on the multiples of `d`. -/
theorem sum_dmul {C : Type*} [AddCommMonoid C] {d : ℕ} (hd : 0 < d) (s t : Finset ℕ)
    (hst : ∀ a ∈ s, d * a ∈ t) (hback : ∀ l ∈ t, d ∣ l → l / d ∈ s) (g : ℕ → C)
    (hg : ∀ l, ¬ d ∣ l → g l = 0) : ∑ l ∈ t, g l = ∑ a ∈ s, g (d * a) := by
  rw [← Finset.sum_image (f := g) (s := s) (g := fun a => d * a)
    (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hd hab)]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro l hl
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl
    exact hst a ha
  · intro l hl hnot
    by_cases hdl : d ∣ l
    · exfalso
      apply hnot
      refine Finset.mem_image.mpr ⟨l / d, hback l hl hdl, ?_⟩
      exact Nat.mul_div_cancel' hdl
    · exact hg l hdl

theorem bdry_gridGen_off {d : ℕ} (S : Finset ℕ) :
    ∀ i, ¬ d ∣ i → bdry (gridGen d) S i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hdi
    have hi : 0 < i := Nat.pos_of_ne_zero fun h0 => hdi (h0 ▸ dvd_zero d)
    by_cases hS : i ∈ S
    · rw [bdry_of_mem _ hi hS]
      refine Finset.sum_eq_zero fun l hl => ?_
      have hl' := Finset.mem_Ioc.mp hl
      by_cases hdl : d ∣ l
      · have : ¬ d ∣ i - l := fun h' => hdi (by
          have := Nat.dvd_add h' hdl
          rwa [Nat.sub_add_cancel hl'.2] at this)
        rw [ih (i - l) (by omega) this, mul_zero]
      · simp [gridGen, hdl]
    · exact bdry_of_notMem _ hi hS

/-- For generators supported on the multiples of `d`, `bdry` at the grid position `d j` is the
row series of the bit word `j ↦ d j ∈ S` (`eq:slots` against `eq:ratio`). -/
theorem bdry_gridGen_mul {d : ℕ} (hd : 0 < d) (S : Finset ℕ) :
    ∀ j, bdry (gridGen d) S (d * j) = rowSeries (gridBit d S) j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [bdry_zero, rowSeries_zero]
    have hdj : 0 < d * j := Nat.mul_pos hd hj
    by_cases hS : d * j ∈ S
    · have hb : gridBit d S j := hS
      rw [bdry_of_mem _ hdj hS, rowSeries_of_pos _ hj]
      simp only [hb, ite_true]
      rw [sum_dmul hd (Ioc 0 j) (Ioc 0 (d * j))
        (fun a ha => by
          have := Finset.mem_Ioc.mp ha
          exact Finset.mem_Ioc.mpr ⟨Nat.mul_pos hd this.1, Nat.mul_le_mul_left d this.2⟩)
        (fun l hl hdl => by
          have h1 := Finset.mem_Ioc.mp hl
          obtain ⟨a, rfl⟩ := hdl
          rw [Nat.mul_div_cancel_left _ hd]
          exact Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero fun h => by simp [h] at h1,
            Nat.le_of_mul_le_mul_left h1.2 hd⟩)
        (fun l => gridGen d l * bdry (gridGen d) S (d * j - l))
        (fun l hl => by simp [gridGen, hl])]
      refine Finset.sum_congr rfl fun a ha => ?_
      have := Finset.mem_Ioc.mp ha
      rw [← Nat.mul_sub, ih (j - a) (by omega)]
      simp [gridGen, Nat.mul_div_cancel_left _ hd]
    · have hb : ¬ gridBit d S j := hS
      rw [bdry_of_notMem _ hdj hS, rowSeries_of_pos _ hj]
      simp only [hb, ite_false]

/-- The marked product of two sparse series at the grid position `d j` is the convolution of the
row series. -/
theorem marked_sum_gridGen {d : ℕ} (hd : 0 < d) (S S' : Finset ℕ) (j : ℕ) :
    ∑ l ∈ range (d * j + 1), bdry (gridGen d) S l * bdry (gridGen d) S' (d * j - l) =
      conv (rowSeries (gridBit d S)) (rowSeries (gridBit d S')) j := by
  rw [sum_dmul hd (range (j + 1)) (range (d * j + 1))
    (fun a ha => by
      have := Finset.mem_range.mp ha
      exact Finset.mem_range.mpr (by nlinarith))
    (fun l hl hdl => by
      have h1 := Finset.mem_range.mp hl
      obtain ⟨a, rfl⟩ := hdl
      rw [Nat.mul_div_cancel_left _ hd]
      exact Finset.mem_range.mpr (by
        have : d * a < d * (j + 1) := by nlinarith
        exact Nat.lt_of_mul_lt_mul_left this))
    (fun l => bdry (gridGen d) S l * bdry (gridGen d) S' (d * j - l))
    (fun l hl => by simp [bdry_gridGen_off S l hl])]
  unfold conv
  refine Finset.sum_congr rfl fun a ha => ?_
  have := Finset.mem_range.mp ha
  rw [← Nat.mul_sub, bdry_gridGen_mul hd, bdry_gridGen_mul hd]

end Sparse

/-! ### `eq:ratio` -/

section Ratio

variable {N d m : ℕ} {F H : Finset ℕ} {bt : ZMod N → ℤ}

/-- `eq:ratio`, in the product form `V_1 V_4 = V_2 V_3` below `w^m`. -/
theorem ratio (hg : GridData N d m F H bt) {j : ℕ} (hj : j < m) :
    conv (rowSeries (gridBit d F)) (rowSeries (gridBit d (revCuts N F))) j =
      conv (rowSeries (gridBit d H)) (rowSeries (gridBit d (revCuts N H))) j := by
  have hd : 0 < d := by have := hg.three_d; omega
  have hlt : d * j < N := by rw [hg.N_eq]; exact Nat.mul_lt_mul_of_pos_left hj hd
  have := hg.marked K (gridGen d) (d * j) hlt
  rwa [marked_sum_gridGen hd, marked_sum_gridGen hd] at this

theorem rcoef_zero (d : ℕ) (F H : Finset ℕ) : Rcoef d F H 0 = 1 := Rcoef_zero d F H

theorem conv_comm (a b : ℕ → K) (j : ℕ) : conv a b j = conv b a j := by
  unfold conv
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun l hl => ?_
  have := Finset.mem_range.mp hl
  rw [mul_comm]
  congr 2
  omega

/-- `eq:ratio`: `V_F = R V_H` and `V_{H*} = R V_{F*}` below `w^m`, with `R = V_F / V_H`. -/
theorem ratio_eq (hg : GridData N d m F H bt) :
    (∀ j < m, rowSeries (gridBit d F) j = conv (Rcoef d F H) (rowSeries (gridBit d H)) j) ∧
    (∀ j < m, rowSeries (gridBit d (revCuts N H)) j =
      conv (Rcoef d F H) (rowSeries (gridBit d (revCuts N F))) j) := by
  refine ⟨fun j _ => (Rcoef_spec d F H j).symm, ?_⟩
  set V1 := rowSeries (gridBit d F)
  set V2 := rowSeries (gridBit d H)
  set V3 := rowSeries (gridBit d (revCuts N H))
  set V4 := rowSeries (gridBit d (revCuts N F))
  set R := Rcoef d F H
  have hP : IsUnit (PowerSeries.mk V2) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [V2, rowSeries_zero]
  have h1 : PowerSeries.mk R * PowerSeries.mk V2 = PowerSeries.mk V1 := by
    refine PowerSeries.ext fun j => ?_
    rw [coeff_mk_mul_mk, PowerSeries.coeff_mk]
    exact Rcoef_spec d F H j
  have hdiv : (PowerSeries.X : PowerSeries K) ^ m ∣
      (PowerSeries.mk V3 - PowerSeries.mk R * PowerSeries.mk V4) * PowerSeries.mk V2 := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro j hj
    have e : (PowerSeries.mk V3 - PowerSeries.mk R * PowerSeries.mk V4) * PowerSeries.mk V2 =
        PowerSeries.mk V2 * PowerSeries.mk V3 - PowerSeries.mk V1 * PowerSeries.mk V4 := by
      rw [← h1]; ring
    rw [e, map_sub, coeff_mk_mul_mk, coeff_mk_mul_mk]
    have := ratio hg hj
    unfold conv at this
    rw [sub_eq_zero]
    exact this.symm
  have hdiv' := (hP.dvd_mul_right).mp hdiv
  intro j hj
  have := (PowerSeries.X_pow_dvd_iff.mp hdiv') j hj
  rw [map_sub, sub_eq_zero, PowerSeries.coeff_mk, coeff_mk_mul_mk] at this
  exact this

end Ratio

/-! ### The linear coefficient of `R` -/

section Linear

/-- The coefficient functional of the linear monomial `X i`: the value at `0` of `∂_i`. -/
noncomputable def lin (i : ℕ) (P : K) : ℤ :=
  MvPolynomial.constantCoeff (MvPolynomial.pderiv i P)

theorem lin_mul (i : ℕ) (P Q : K) :
    lin i (P * Q) =
      MvPolynomial.constantCoeff P * lin i Q + MvPolynomial.constantCoeff Q * lin i P := by
  unfold lin
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]

theorem lin_sub (i : ℕ) (P Q : K) : lin i (P - Q) = lin i P - lin i Q := by
  unfold lin; rw [map_sub, map_sub]

theorem lin_sum {ι : Type*} (i : ℕ) (s : Finset ι) (f : ι → K) :
    lin i (∑ x ∈ s, f x) = ∑ x ∈ s, lin i (f x) := by
  unfold lin; rw [map_sum, map_sum]

theorem lin_zero (i : ℕ) : lin i (0 : K) = 0 := by simp [lin]

theorem lin_X (i l : ℕ) : lin i (MvPolynomial.X l : K) = if l = i then 1 else 0 := by
  classical
  unfold lin
  rw [MvPolynomial.pderiv_X]
  by_cases h : l = i
  · subst h; simp
  · simp [h]

/-- The constant term of a row series is `1` in row `0` and `0` below. -/
theorem constantCoeff_rowSeries (b : ℕ → Prop) [DecidablePred b] (j : ℕ) :
    MvPolynomial.constantCoeff (rowSeries b j) = if j = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [rowSeries_zero]
  · rw [rowSeries_of_pos b hj]
    simp only [hj.ne', ite_false]
    split_ifs
    · rw [map_sum]
      exact Finset.sum_eq_zero fun l hl => by simp
    · simp

/-- The linear coefficient of a row series: only the one-gap prefix contributes. -/
theorem lin_rowSeries (b : ℕ → Prop) [DecidablePred b] (i j : ℕ) :
    lin i (rowSeries b j) = if 0 < j ∧ j = i ∧ b j then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [rowSeries_zero, lin]
  · rw [rowSeries_of_pos b hj]
    by_cases hb : b j
    · simp only [hb, ite_true]
      rw [lin_sum]
      have : ∀ l ∈ Ioc 0 j, lin i (MvPolynomial.X l * rowSeries b (j - l)) =
          if l = i ∧ j = l then 1 else 0 := by
        intro l hl
        have hl' := Finset.mem_Ioc.mp hl
        rw [lin_mul, lin_X, constantCoeff_rowSeries]
        simp only [MvPolynomial.constantCoeff_X, zero_mul, zero_add]
        by_cases h1 : l = i <;> by_cases h2 : j = l <;> simp [h1, h2]
        omega
      rw [Finset.sum_congr rfl this]
      by_cases hij : j = i
      · subst hij
        rw [Finset.sum_eq_single j]
        · simp [hj]
        · intro l _ hne; simp [hne, Ne.symm hne]
        · intro hn; exact absurd (Finset.mem_Ioc.mpr ⟨hj, le_rfl⟩) hn
      · rw [Finset.sum_eq_zero]
        · simp [hij]
        · intro l _
          by_cases h : l = i ∧ j = l
          · exfalso; exact hij (h.2.trans h.1)
          · simp [h]
    · simp [hb, lin_zero]

theorem constantCoeff_Rcoef (d : ℕ) (F H : Finset ℕ) (j : ℕ) :
    MvPolynomial.constantCoeff (Rcoef d F H j) = if j = 0 then 1 else 0 := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [Rcoef_zero]
    · have h : Rcoef d F H j = rowSeries (gridBit d F) j -
          ∑ l ∈ range j, Rcoef d F H l * rowSeries (gridBit d H) (j - l) := by
        conv_lhs => rw [Rcoef]
        congr 1
        exact Finset.sum_attach (range j) (fun l => Rcoef d F H l * rowSeries (gridBit d H) (j - l))
      rw [h, map_sub, map_sum, constantCoeff_rowSeries, Finset.sum_eq_zero]
      · simp [hj.ne']
      · intro l hl
        have := Finset.mem_range.mp hl
        rw [map_mul, constantCoeff_rowSeries]
        simp [show j - l ≠ 0 by omega]

/-- The coefficient of the linear monomial `X i` in `R_j` is `[d i ∈ F] - [d i ∈ H]` for `j = i`
and zero otherwise. -/
theorem lin_Rcoef (d : ℕ) (F H : Finset ℕ) (i j : ℕ) (hj : 0 < j) :
    lin i (Rcoef d F H j) =
      (if j = i ∧ gridBit d F j then 1 else 0) - (if j = i ∧ gridBit d H j then 1 else 0) := by
  have h : Rcoef d F H j = rowSeries (gridBit d F) j -
      ∑ l ∈ range j, Rcoef d F H l * rowSeries (gridBit d H) (j - l) := by
    conv_lhs => rw [Rcoef]
    congr 1
    exact Finset.sum_attach (range j) (fun l => Rcoef d F H l * rowSeries (gridBit d H) (j - l))
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [h, lin_sub, lin_sum, lin_rowSeries, Finset.sum_range_succ']
  have hz : ∑ l ∈ range k,
      lin i (Rcoef d F H (l + 1) * rowSeries (gridBit d H) (k + 1 - (l + 1))) = 0 := by
    refine Finset.sum_eq_zero fun l hl => ?_
    have := Finset.mem_range.mp hl
    rw [lin_mul, constantCoeff_Rcoef, constantCoeff_rowSeries,
      show k + 1 - (l + 1) = k - l by omega]
    simp [show k - l ≠ 0 by omega]
  rw [hz, zero_add, lin_mul, Rcoef_zero, constantCoeff_rowSeries, lin_rowSeries]
  simp

end Linear

section Supported

variable {N d m : ℕ} {F H : Finset ℕ} {bt : ZMod N → ℤ}

/-- Every supported row `i` of `S` (`a_{d i} ≠ 0`) has `R_i ≠ 0`: the coefficient of the linear
monomial `X i` in `R_i` is `c_{d i} - f_{d i}`. -/
theorem S_supported (hg : GridData N d m F H bt) {i : ℕ} (hi0 : 0 < i) (him : i < m)
    (hS : vFun N F H ((d * i : ℕ) : ZMod N) ≠ 0) : Rcoef d F H i ≠ 0 := by
  intro h0
  have hd : 0 < d := by have := hg.three_d; omega
  have hlt : d * i < N := by rw [hg.N_eq]; exact Nat.mul_lt_mul_of_pos_left him hd
  have h1 := lin_Rcoef d F H i i hi0
  rw [h0] at h1
  have h2 : lin i (0 : K) = 0 := lin_zero i
  rw [h2] at h1
  apply hS
  unfold vFun
  rw [cutInd_natCast hlt, cutInd_natCast hlt]
  unfold gridBit at h1
  by_cases hF : d * i ∈ F <;> by_cases hH : d * i ∈ H <;> simp [hF, hH] at h1 ⊢

end Supported

end Grid

end SkewRibbonFourier
