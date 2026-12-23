/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonTensor.Defs

/-!
# Boundary series, gradient, reflection and projection masks

Formalizes `shields-2026-skew-ribbon-tensor.tex`, section `sec:responses`
(`eq:gradient`, `eq:quotient`, `eq:reflection`, `eq:coordinates`, `lem:mask`, `eq:mask`).

This module bridges the recursive boundary series `uSeries`, `vSeries` of `Defs.lean` to the
`IsBoundary` predicate of `SkewRibbonClock` and the bordered-determinant vectors `Rvec`, `Lvec`
of `SkewRibbonAYB`, proving the gradient identity `pderiv_signedChi_eq_uSeries_mul`
(`eq:gradient`), the grid specialization `uSeries_grid_eq_sampleU`, the quotient reversal identity
`sampleR_eq_rev` (`eq:quotient`), the reflection identity `reflection_identity` (`eq:reflection`),
the projection and mask algebra (`coordN`, `projPi`, `matL`, `matD`, `matT`, `eq:coordinates`,
`lem:mask`, `eq:mask`), and the first-order linearized boundary variation lemmas.  Sorry-free.
-/

open scoped Matrix

namespace SkewRibbonTensor

open SkewRibbonCoarsenings SkewRibbonClock Finset Matrix

/-! ### Boundary characterization and bridge to `Rvec` and `signedChi` -/

theorem coeff_mk_mul_uSeries {B : Type*} [CommRing B] (h : ℕ → B) (S : Finset ℕ) (k : ℕ) :
    PowerSeries.coeff k
        (PowerSeries.mk (fun l => if l = 0 then 1 else h l) * PowerSeries.mk (uSeries h S)) =
      vSeries h S k := by
  rw [PowerSeries.coeff_mul]
  simp only [PowerSeries.coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (if a = 0 then 1 else h a) * uSeries h S b) k]
  rfl

/-- `uSeries` satisfies the `IsBoundary` characterization for `1 + ∑_{l ≥ 1} h_l z^l` and `S`. -/
theorem uSeries_isBoundary {B : Type*} [CommRing B] (h : ℕ → B) {N : ℕ} {S : Finset ℕ}
    (hS : IsCutSet N S) :
    IsBoundary N (PowerSeries.mk (fun l => if l = 0 then 1 else h l)) S
      (PowerSeries.mk (uSeries h S)) where
  zero := by rw [PowerSeries.coeff_mk, uSeries_zero]
  proper := fun i hi _ hiS => by rw [PowerSeries.coeff_mk, uSeries_of_notMem h hi hiS]
  cut := fun k hk => by
    have hk0 : 0 < k := (Finset.mem_Ioo.mp (hS hk)).1
    rw [coeff_mk_mul_uSeries, vSeries_of_mem h hk0 hk]

private theorem eta_eq_of_zero {B : Type*} [CommRing B] {h : ℕ → B} (h0 : h 0 = 1) :
    (fun l => if l = 0 then 1 else h l) = h := by
  funext l
  split_ifs with hl
  · subst hl; exact h0.symm
  · rfl

/-- General identification of `uSeries` with `SkewRibbonAYB.Rvec` when `h 0 = 1`. -/
theorem uSeries_eq_Rvec_of_zero {B : Type*} [CommRing B] (h : ℕ → B) (h0 : h 0 = 1)
    {N : ℕ} {S : Finset ℕ} (hS : IsCutSet N S) {i : ℕ} (hi : i ≤ N) :
    uSeries h S i =
      SkewRibbonAYB.Rvec h (SkewRibbonAYB.CutList.ofFinset N S hS) ⟨i, by omega⟩ := by
  have hb1 : IsBoundary N (PowerSeries.mk h) S (PowerSeries.mk (uSeries h S)) := by
    simpa only [eta_eq_of_zero h0] using uSeries_isBoundary h hS
  have hb2 : IsBoundary N (PowerSeries.mk h) S
      (ser (SkewRibbonAYB.Rvec h (SkewRibbonAYB.CutList.ofFinset N S hS))) := by
    have hr := Rvec_isBoundary h h0 (SkewRibbonAYB.CutList.ofFinset N S hS)
    rwa [cutSetOf_ofFinset hS] at hr
  have hη : PowerSeries.constantCoeff (PowerSeries.mk h) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    exact h0
  have heq := IsBoundary.coeff_eq hη hb1 hb2 i hi
  rw [PowerSeries.coeff_mk] at heq
  rw [heq]
  exact coeff_ser (SkewRibbonAYB.Rvec h (SkewRibbonAYB.CutList.ofFinset N S hS)) ⟨i, by omega⟩

/-- Identification of `uSeries hgen S i` with `SkewRibbonAYB.Rvec hgen` on `CutList.ofFinset`. -/
theorem uSeries_eq_Rvec {N : ℕ} {S : Finset ℕ} (hS : IsCutSet N S) {i : ℕ} (hi : i ≤ N) :
    uSeries hgen S i =
      SkewRibbonAYB.Rvec hgen (SkewRibbonAYB.CutList.ofFinset N S hS) ⟨i, by omega⟩ :=
  uSeries_eq_Rvec_of_zero hgen hgen_zero hS hi

/-- Identification of `SkewRibbonAYB.Lvec` with `uSeries` of the reversed cut set `revCuts N S`. -/
theorem Lvec_eq_uSeries_rev_of_zero {B : Type*} [CommRing B] (h : ℕ → B) (h0 : h 0 = 1)
    {N : ℕ} {S : Finset ℕ} (hS : IsCutSet N S) {i : ℕ} (hi : i ≤ N) :
    SkewRibbonAYB.Lvec h (SkewRibbonAYB.CutList.ofFinset N S hS) ⟨i, by omega⟩ =
      uSeries h (revCuts N S) i := by
  let U := SkewRibbonAYB.CutList.ofFinset N S hS
  have hb1 : IsBoundary N (PowerSeries.mk h) (revCuts N S) (ser (SkewRibbonAYB.Lvec h U)) := by
    change IsBoundary N (PowerSeries.mk h) (revCuts N S) (ser (SkewRibbonAYB.Rvec h U.rev))
    have hr := Rvec_isBoundary h h0 U.rev
    rwa [cutSetOf_rev, cutSetOf_ofFinset hS] at hr
  have hb2 : IsBoundary N (PowerSeries.mk h) (revCuts N S)
      (PowerSeries.mk (uSeries h (revCuts N S))) := by
    simpa only [eta_eq_of_zero h0] using uSeries_isBoundary h (revCuts_isCutSet hS)
  have hη : PowerSeries.constantCoeff (PowerSeries.mk h) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    exact h0
  have heq := IsBoundary.coeff_eq hη hb1 hb2 i hi
  rw [PowerSeries.coeff_mk] at heq
  rw [← heq]
  exact (coeff_ser (SkewRibbonAYB.Lvec h U) ⟨i, by omega⟩).symm

/-- Terminal value of `vSeries` equals the bordered determinant `chi` when `h 0 = 1`. -/
theorem vSeries_eq_chi_of_zero {B : Type*} [CommRing B] (h : ℕ → B) (h0 : h 0 = 1)
    {N : ℕ} {S : Finset ℕ} (hS : IsCutSet N S) :
    vSeries h S N = SkewRibbonAYB.chi h (SkewRibbonAYB.CutList.ofFinset N S hS) := by
  have hv : vSeries h S N =
      SkewRibbonAYB.serMul (SkewRibbonAYB.hFull h)
        (SkewRibbonAYB.Rvec h (SkewRibbonAYB.CutList.ofFinset N S hS)) (Fin.last N) := by
    rw [serMul_apply, PowerSeries.coeff_mul, Fin.val_last]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a (ser (SkewRibbonAYB.hFull h)) *
        PowerSeries.coeff b
          (ser (SkewRibbonAYB.Rvec h (SkewRibbonAYB.CutList.ofFinset N S hS)))) N]
    unfold vSeries
    refine Finset.sum_congr rfl fun l hl => ?_
    have hlN : l ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    simp only [ser, PowerSeries.coeff_mk, SkewRibbonAYB.serExt_of_lt _ (by omega : l < N + 1),
      SkewRibbonAYB.serExt_of_lt _ (by omega : N - l < N + 1), SkewRibbonAYB.hFull]
    rw [uSeries_eq_Rvec_of_zero h h0 hS (by omega : N - l ≤ N)]
    by_cases hl0 : l = 0
    · subst hl0; simp [h0]
    · simp [hl0]
  rw [hv, SkewRibbonAYB.hFull_eq, SkewRibbonAYB.serMul_add_left, Pi.add_apply,
    SkewRibbonAYB.top_coeff_hVec_Rvec, SkewRibbonAYB.serMul_smul_left,
    SkewRibbonAYB.serMul_unitVec_last_left _
      (SkewRibbonAYB.Rvec_zero h (SkewRibbonAYB.CutList.ofFinset N S hS)),
    Pi.smul_apply, smul_eq_mul]
  simp only [SkewRibbonAYB.unitVec, Pi.single_eq_same, mul_one]
  rw [SkewRibbonAYB.chi_eq_dot, add_comm]

/-- Terminal value `vSeries hgen S N` equals `signedChi N S`. -/
theorem vSeries_eq_signedChi {N : ℕ} (hN : 0 < N) {S : Finset ℕ} (hS : IsCutSet N S) :
    vSeries hgen S N = signedChi N S := by
  rw [vSeries_eq_chi_of_zero hgen hgen_zero hS, ← signedChi_eq_chi hN hS]

/-- `eq:gradient`: `∂_{h_j} χ_S = ∑_{a=0}^{N-j} uSeries hgen S a * uSeries hgen S* (N - j - a)`
for `1 ≤ j ≤ N`. -/
theorem pderiv_signedChi_eq_uSeries_mul {N : ℕ} (hN : 0 < N) {S : Finset ℕ} (hS : IsCutSet N S)
    {j : ℕ} (hj : 0 < j) (hjN : j ≤ N) :
    MvPolynomial.pderiv (⟨j, hj⟩ : ℕ+) (signedChi N S) =
      ∑ a ∈ Finset.range (N - j + 1),
        uSeries hgen S a * uSeries hgen (revCuts N S) (N - j - a) := by
  have hderiv := SkewRibbonAYB.deriv_chi_eq_coeff_full hgen_zero
    (SkewRibbonAYB.CutList.ofFinset N S hS) hjN (SkewRibbonAYB.coordDerivFull_hgen hj N)
  rw [signedChi_eq_chi hN hS]
  refine hderiv.trans ?_
  rw [serMul_apply, PowerSeries.coeff_mul]
  have hrev : ((Fin.rev (⟨j, by omega⟩ : Fin (N + 1)) : Fin (N + 1)) : ℕ) = N - j := by
    simp only [Fin.val_rev]; omega
  rw [hrev, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b =>
      PowerSeries.coeff a (ser (SkewRibbonAYB.Rvec hgen (SkewRibbonAYB.CutList.ofFinset N S hS))) *
      PowerSeries.coeff b (ser (SkewRibbonAYB.Lvec hgen (SkewRibbonAYB.CutList.ofFinset N S hS))))
    (N - j)]
  refine Finset.sum_congr rfl fun a ha => ?_
  have haN : a ≤ N - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have heq1 := coeff_ser (SkewRibbonAYB.Rvec hgen (SkewRibbonAYB.CutList.ofFinset N S hS))
    ⟨a, by omega⟩
  have heq2 := coeff_ser (SkewRibbonAYB.Lvec hgen (SkewRibbonAYB.CutList.ofFinset N S hS))
    ⟨N - j - a, by omega⟩
  simp only at heq1 heq2
  rw [heq1, heq2, uSeries_eq_Rvec hS (by omega),
    Lvec_eq_uSeries_rev_of_zero hgen hgen_zero hS (by omega)]

/-! ### Grid specialization and quotient reversal (`eq:quotient`) -/

private theorem uSeries_grid_aux {d m : ℕ} (hd : 0 < d) (h : ℕ → GridRing)
    (hh_grid : ∀ k, 0 < k → k < m → h (d * k) = MvPolynomial.X k)
    (hh_off : ∀ i, i < d * m → ¬ d ∣ i → h i = 0)
    (S : Finset ℕ) :
    ∀ i, i < d * m →
      (¬ d ∣ i → uSeries h S i = 0) ∧
      (∀ {j : ℕ} (hj : j < m), i = d * j →
        uSeries h S i = sampleU m (sampleCuts d m S) ⟨j, hj⟩) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    constructor
    · intro hndvd
      have hi0 : 0 < i := Nat.pos_of_ne_zero (fun hz => by subst hz; exact hndvd (dvd_zero d))
      by_cases hiS : i ∈ S
      · rw [uSeries_of_mem h hi0 hiS]
        refine neg_eq_zero.mpr (Finset.sum_eq_zero fun l hl => ?_)
        have hlIoc := Finset.mem_Ioc.mp hl
        by_cases hdl : d ∣ l
        · have hndvd_sub : ¬ d ∣ (i - l) := by
            intro hsub
            apply hndvd
            have hsum := Nat.dvd_add hsub hdl
            rwa [Nat.sub_add_cancel hlIoc.2] at hsum
          have hsub0 := (ih (i - l) (by omega) (by omega)).1 hndvd_sub
          rw [hsub0, mul_zero]
        · rw [hh_off l (by omega) hdl, zero_mul]
      · exact uSeries_of_notMem h hi0 hiS
    · rintro j hj rfl
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp only [Nat.mul_zero, uSeries_zero, sampleU, uSeries_zero]
      · have hdj0 : 0 < d * j := Nat.mul_pos hd hj0
        by_cases hdjS : d * j ∈ S
        · have hjP : j ∈ sampleCuts d m S := mem_sampleCuts.mpr ⟨hj0, hj, hdjS⟩
          rw [uSeries_of_mem h hdj0 hdjS, sampleU]
          dsimp only
          rw [uSeries_of_mem (fun l => MvPolynomial.X l) hj0 hjP]
          congr 1
          have hflt : ∑ l ∈ Finset.Ioc 0 (d * j), h l * uSeries h S (d * j - l) =
              ∑ l ∈ (Finset.Ioc 0 (d * j)).filter (fun l => d ∣ l),
                h l * uSeries h S (d * j - l) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun l hl => ?_
            have hlIoc := Finset.mem_Ioc.mp hl
            by_cases hdl : d ∣ l
            · simp [hdl]
            · simp [hdl, hh_off l (by omega) hdl]
          rw [hflt]
          symm
          refine Finset.sum_bij (fun k _ => d * k) ?_ ?_ ?_ ?_
          · intro k hk
            have hkIoc := Finset.mem_Ioc.mp hk
            simp only [Finset.mem_filter, Finset.mem_Ioc]
            exact ⟨⟨Nat.mul_pos hd hkIoc.1, Nat.mul_le_mul_left d hkIoc.2⟩, dvd_mul_right d k⟩
          · intro k₁ _ k₂ _ heq
            exact Nat.eq_of_mul_eq_mul_left hd heq
          · intro l hl
            simp only [Finset.mem_filter, Finset.mem_Ioc] at hl
            obtain ⟨⟨hl0, hldj⟩, ⟨k, rfl⟩⟩ := hl
            have hk0 : 0 < k := by
              by_contra hk0'
              have hk0'' : k = 0 := by omega
              subst hk0''
              simp at hl0
            have hkj : k ≤ j := Nat.le_of_mul_le_mul_left hldj hd
            exact ⟨k, Finset.mem_Ioc.mpr ⟨hk0, hkj⟩, rfl⟩
          · intro k hk
            have hkIoc := Finset.mem_Ioc.mp hk
            have hkm : k < m := lt_of_le_of_lt hkIoc.2 hj
            rw [hh_grid k hkIoc.1 hkm, ← Nat.mul_sub_left_distrib]
            have hsub_lt : d * (j - k) < d * j := by
              rw [Nat.mul_lt_mul_left hd]
              omega
            have hsub_eq := (ih (d * (j - k)) hsub_lt (by omega)).2 (by omega : j - k < m) rfl
            dsimp only [sampleU] at hsub_eq
            rw [hsub_eq]
        · have hjP : j ∉ sampleCuts d m S := fun hmem => hdjS (mem_sampleCuts.mp hmem).2.2
          rw [uSeries_of_notMem h hdj0 hdjS, sampleU]
          exact (uSeries_of_notMem (fun l => MvPolynomial.X l) hj0 hjP).symm

/-- At the grid specialization, `uSeries` vanishes off multiples of `d`. -/
theorem uSeries_grid_eq_zero {N d m : ℕ} (_hd : 0 < d) (hN : N = d * m) (h : ℕ → GridRing)
    (hh_off : ∀ i, i < N → ¬ d ∣ i → h i = 0) (S : Finset ℕ) {i : ℕ}
    (hi : i < N) (hndvd : ¬ d ∣ i) :
    uSeries h S i = 0 := by
  subst hN
  revert hi hndvd
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hndvd hi
    have hi0 : 0 < i := Nat.pos_of_ne_zero (fun hz => by subst hz; exact hndvd (dvd_zero d))
    by_cases hiS : i ∈ S
    · rw [uSeries_of_mem h hi0 hiS]
      refine neg_eq_zero.mpr (Finset.sum_eq_zero fun l hl => ?_)
      have hlIoc := Finset.mem_Ioc.mp hl
      by_cases hdl : d ∣ l
      · have hndvd_sub : ¬ d ∣ (i - l) := by
          intro hsub
          apply hndvd
          have hsum := Nat.dvd_add hsub hdl
          rwa [Nat.sub_add_cancel hlIoc.2] at hsum
        rw [ih (i - l) (by omega) hndvd_sub (by omega), mul_zero]
      · rw [hh_off l (by omega) hdl, zero_mul]
    · exact uSeries_of_notMem h hi0 hiS

/-- At the grid specialization, `uSeries` at multiples of `d` equals `sampleU`. -/
theorem uSeries_grid_eq_sampleU {N d m : ℕ} (hd : 0 < d) (hN : N = d * m) (h : ℕ → GridRing)
    (hh_grid : ∀ k, 0 < k → k < m → h (d * k) = MvPolynomial.X k)
    (hh_off : ∀ i, i < N → ¬ d ∣ i → h i = 0) (S : Finset ℕ) {j : ℕ} (hj : j < m) :
    uSeries h S (d * j) = sampleU m (sampleCuts d m S) ⟨j, hj⟩ := by
  subst hN
  have hlt : d * j < d * m := (Nat.mul_lt_mul_left hd).mpr hj
  exact (uSeries_grid_aux hd h hh_grid hh_off S (d * j) hlt).2 hj rfl

/-- Ring homomorphism sending `Lam = ℤ[h_1, h_2, …]` to `GridRing = ℚ[x_1, x_2, …]` via
`h_k ↦ x_k`. -/
noncomputable def lamToGrid : Lam →+* GridRing :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Int.castRingHom ℚ))
    (fun k : ℕ+ => MvPolynomial.X (k : ℕ))

private theorem uSeries_map {B C : Type*} [CommRing B] [CommRing C] (φ : B →+* C)
    (h : ℕ → B) (S : Finset ℕ) (i : ℕ) :
    φ (uSeries h S i) = uSeries (φ ∘ h) S i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp [uSeries_zero]
    · by_cases hiS : i ∈ S
      · rw [uSeries_of_mem h hi0 hiS, uSeries_of_mem (φ ∘ h) hi0 hiS, map_neg, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun l hl => ?_
        have hlIoc := Finset.mem_Ioc.mp hl
        rw [map_mul, Function.comp_apply, ih (i - l) (by omega)]
      · rw [uSeries_of_notMem h hi0 hiS, uSeries_of_notMem (φ ∘ h) hi0 hiS, map_zero]

private theorem uSeries_congr_pos {B : Type*} [CommRing B] {h₁ h₂ : ℕ → B}
    (hh : ∀ l, 0 < l → h₁ l = h₂ l) (S : Finset ℕ) (i : ℕ) :
    uSeries h₁ S i = uSeries h₂ S i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp [uSeries_zero]
    · by_cases hiS : i ∈ S
      · rw [uSeries_of_mem h₁ hi0 hiS, uSeries_of_mem h₂ hi0 hiS]
        congr 1
        refine Finset.sum_congr rfl fun l hl => ?_
        have hlIoc := Finset.mem_Ioc.mp hl
        rw [hh l hlIoc.1, ih (i - l) (by omega)]
      · rw [uSeries_of_notMem h₁ hi0 hiS, uSeries_of_notMem h₂ hi0 hiS]

private theorem lamToGrid_uSeries (S : Finset ℕ) (i : ℕ) :
    lamToGrid (uSeries hgen S i) = uSeries (fun l => MvPolynomial.X l) S i := by
  rw [uSeries_map]
  refine uSeries_congr_pos (fun l hl => ?_) S i
  simp only [Function.comp_apply, hgen, dite_eq_left hl, lamToGrid, MvPolynomial.coe_eval₂Hom]
  exact MvPolynomial.eval₂_X _ _ (⟨l, hl⟩ : ℕ+)

/-- `eq:quotient`: under `AllGridEq N d F G'`, the sampled quotients for `P → Q` and `Q* → P*`
agree in `Trunc m GridRing`. -/
theorem sampleR_eq_rev {N d m : ℕ} (hd : 0 < d) (hm : 0 < m) (hN : N = d * m)
    {F G' : Finset ℕ} (hF : IsCutSet N F) (hG' : IsCutSet N G') (hall : AllGridEq N d F G') :
    let P := sampleCuts d m F
    let Q := sampleCuts d m G'
    sampleR m P Q = sampleR m (revCuts m Q) (revCuts m P) := by
  intro P Q
  have hP : IsCutSet m P := sampleCuts_isCutSet d m F
  have hQ : IsCutSet m Q := sampleCuts_isCutSet d m G'
  have hG : G m P = G m Q := (allGridEq_iff_sample_G_eq hd hm hN hF hG').mp hall
  have hrib : ribbon m P = ribbon m Q := (ribbon_eq_iff hm hP hQ).mpr hG
  have hprod := SkewRibbonAYB.product_eq hm hP hQ hrib
  have hmul : tMul (sampleU m P) (sampleU m (revCuts m P)) =
      tMul (sampleU m Q) (sampleU m (revCuts m Q)) := by
    ext ⟨i, hi⟩
    have hcoeff : ∀ (S : Finset ℕ) (hS : IsCutSet m S),
        tMul (sampleU m S) (sampleU m (revCuts m S)) ⟨i, hi⟩ =
          lamToGrid (SkewRibbonAYB.serMul
            (SkewRibbonAYB.Rvec hgen (SkewRibbonAYB.CutList.ofFinset m S hS))
            (SkewRibbonAYB.Lvec hgen (SkewRibbonAYB.CutList.ofFinset m S hS))
            ⟨i, by omega⟩) := by
      intro S hS
      rw [serMul_apply, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b =>
          PowerSeries.coeff a
            (ser (SkewRibbonAYB.Rvec hgen (SkewRibbonAYB.CutList.ofFinset m S hS))) *
          PowerSeries.coeff b
            (ser (SkewRibbonAYB.Lvec hgen (SkewRibbonAYB.CutList.ofFinset m S hS))))
        i]
      rw [map_sum]
      have hLHS : tMul (sampleU m S) (sampleU m (revCuts m S)) ⟨i, hi⟩ =
          ∑ a ∈ Finset.range (i + 1),
            uSeries (fun l => MvPolynomial.X l) S a *
              uSeries (fun l => MvPolynomial.X l) (revCuts m S) (i - a) := by
        rw [tMul_comm]
        simp only [tMul]
        have hflt : ∑ j : Fin m, (if h : j.val ≤ i then
              sampleU m (revCuts m S) ⟨i - j.val, by omega⟩ * sampleU m S j else 0) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val ≤ i),
              sampleU m S j * sampleU m (revCuts m S) ⟨i - j.val, by omega⟩ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j.val ≤ i
          · simp only [hj, dite_true, ite_true, mul_comm]
          · simp [hj]
        rw [hflt]
        symm
        refine Finset.sum_bij (fun a ha =>
            (⟨a, by have := Finset.mem_range.mp ha; omega⟩ : Fin m))
          ?_ ?_ ?_ ?_
        · intro a ha
          have := Finset.mem_range.mp ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · intro a₁ _ a₂ _ h
          exact congrArg Fin.val h
        · intro j hj
          have := (Finset.mem_filter.mp hj).2
          exact ⟨j.val, Finset.mem_range.mpr (by omega), Fin.ext rfl⟩
        · intro a _
          rfl
      rw [hLHS]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha_le : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have heq1 := coeff_ser (SkewRibbonAYB.Rvec hgen (SkewRibbonAYB.CutList.ofFinset m S hS))
        ⟨a, by omega⟩
      have heq2 := coeff_ser (SkewRibbonAYB.Lvec hgen (SkewRibbonAYB.CutList.ofFinset m S hS))
        ⟨i - a, by omega⟩
      simp only at heq1 heq2
      rw [heq1, heq2, ← uSeries_eq_Rvec hS (by omega),
        Lvec_eq_uSeries_rev_of_zero hgen hgen_zero hS (by omega),
        map_mul, lamToGrid_uSeries, lamToGrid_uSeries]
    rw [hcoeff P hP, hcoeff Q hQ, hprod]
  have hInvP : tMul (sampleU m P) (tInv (sampleU m P) 1) = tOne :=
    tMul_tInv (sampleU m P) 1 (fun hm' => by rw [sampleU_zero P hm', mul_one])
  have hInvQr : tMul (sampleU m (revCuts m Q)) (tInv (sampleU m (revCuts m Q)) 1) = tOne :=
    tMul_tInv (sampleU m (revCuts m Q)) 1 (fun hm' => by rw [sampleU_zero _ hm', mul_one])
  calc sampleR m P Q
      = tMul (sampleR m P Q) tOne := (tMul_one _).symm
    _ = tMul (tMul (sampleU m Q) (tInv (sampleU m P) 1))
          (tMul (sampleU m (revCuts m Q)) (tInv (sampleU m (revCuts m Q)) 1)) := by
        rw [hInvQr]; rfl
    _ = tMul (tMul (tMul (sampleU m Q) (sampleU m (revCuts m Q)))
          (tInv (sampleU m P) 1)) (tInv (sampleU m (revCuts m Q)) 1) := by
        rw [← tMul_assoc (tMul (sampleU m Q) (tInv (sampleU m P) 1)),
          tMul_assoc (sampleU m Q) (tInv (sampleU m P) 1) (sampleU m (revCuts m Q)),
          tMul_comm (tInv (sampleU m P) 1) (sampleU m (revCuts m Q)),
          ← tMul_assoc (sampleU m Q)]
    _ = tMul (tMul (tMul (sampleU m P) (sampleU m (revCuts m P)))
          (tInv (sampleU m P) 1)) (tInv (sampleU m (revCuts m Q)) 1) := by
        rw [hmul]
    _ = tMul (tMul (tMul (sampleU m P) (tInv (sampleU m P) 1))
          (sampleU m (revCuts m P))) (tInv (sampleU m (revCuts m Q)) 1) := by
        rw [tMul_assoc (sampleU m P), tMul_comm (sampleU m (revCuts m P)),
          ← tMul_assoc (sampleU m P)]
    _ = tMul (tMul tOne (sampleU m (revCuts m P))) (tInv (sampleU m (revCuts m Q)) 1) := by
        rw [hInvP]
    _ = sampleR m (revCuts m Q) (revCuts m P) := by
        rw [one_tMul]; rfl

/-! ### Reflection identity (`eq:reflection`) -/

/-- `eq:reflection`: over any commutative ring,
`Uf Ufs - Ug Ugs = (Uf Ugs) (Ufs / Ugs - Ug / Uf)`. -/
theorem reflection_identity {m : ℕ} {A : Type*} [CommRing A]
    (Uf Ufs Ug Ugs : Trunc m A)
    (hUf : ∀ hm : 0 < m, Uf ⟨0, hm⟩ = 1)
    (hUgs : ∀ hm : 0 < m, Ugs ⟨0, hm⟩ = 1) :
    tMul Uf Ufs - tMul Ug Ugs =
      tMul (tMul Uf Ugs) (tMul Ufs (tInv Ugs 1) - tMul Ug (tInv Uf 1)) := by
  have h1 : tMul (tMul Uf Ugs) (tMul Ufs (tInv Ugs 1)) = tMul Uf Ufs := by
    calc tMul (tMul Uf Ugs) (tMul Ufs (tInv Ugs 1))
        = tMul Uf (tMul Ufs (tMul Ugs (tInv Ugs 1))) := by
          rw [tMul_assoc, ← tMul_assoc Ugs, tMul_comm Ugs Ufs, tMul_assoc Ufs]
      _ = tMul Uf (tMul Ufs tOne) := by
          rw [tMul_tInv Ugs 1 (fun hm => by rw [hUgs hm, mul_one])]
      _ = tMul Uf Ufs := by rw [tMul_one]
  have h2 : tMul (tMul Uf Ugs) (tMul Ug (tInv Uf 1)) = tMul Ug Ugs := by
    calc tMul (tMul Uf Ugs) (tMul Ug (tInv Uf 1))
        = tMul Ugs (tMul Ug (tMul Uf (tInv Uf 1))) := by
          rw [tMul_comm Uf Ugs, tMul_assoc Ugs, ← tMul_assoc Uf Ug, tMul_comm Uf Ug,
            tMul_assoc Ug]
      _ = tMul Ugs (tMul Ug tOne) := by
          rw [tMul_tInv Uf 1 (fun hm => by rw [hUf hm, mul_one])]
      _ = tMul Ug Ugs := by rw [tMul_one, tMul_comm]
  rw [tMul_sub, h1, h2]

/-! ### Projection and mask algebra (`eq:coordinates`, `lem:mask`, `eq:mask`) -/

section MaskAlgebra

variable {m : ℕ} {A : Type*} [CommRing A]

/-- Coordinate matrix `N = M_{1/U} C + M_{1/V} (I - C)` of `eq:coordinates`. -/
def coordN (U V : Trunc m A) (C : Fin m → A) : Matrix (Fin m) (Fin m) A :=
  mulMat (tInv U 1) * Matrix.diagonal C +
    mulMat (tInv V 1) * Matrix.diagonal (fun i => 1 - C i)

/-- Projection `Π = M_{1/U} C N⁻¹` of `eq:coordinates`. -/
def projPi (U V : Trunc m A) (C : Fin m → A) : Matrix (Fin m) (Fin m) A :=
  mulMat (tInv U 1) * Matrix.diagonal C * invUnitri (coordN U V C)

/-- Lower-unitriangular factor `L = C M_V + (I - C) M_U` of `lem:mask`. -/
def matL (U V : Trunc m A) (C : Fin m → A) : Matrix (Fin m) (Fin m) A :=
  Matrix.diagonal C * mulMat V + Matrix.diagonal (fun i => 1 - C i) * mulMat U

/-- Target difference `D = M_R⁻¹ Π M_R - Π` of `lem:mask`. -/
def matD (U V R : Trunc m A) (C : Fin m → A) : Matrix (Fin m) (Fin m) A :=
  mulMat (tInv R 1) * projPi U V C * mulMat R - projPi U V C

/-- Commutator response `T = [Π, M_R]` of `lem:mask`. -/
def matT (U V R : Trunc m A) (C : Fin m → A) : Matrix (Fin m) (Fin m) A :=
  comm (projPi U V C) (mulMat R)

private theorem diag_add_one_sub (C : Fin m → A) :
    Matrix.diagonal C + Matrix.diagonal (fun i => 1 - C i) = 1 := by
  ext i j
  rw [Matrix.add_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, ite_true]
    ring
  · simp [hij]

private theorem diag_mul_diag (C : Fin m → A) (hC : ∀ i, C i * C i = C i) :
    Matrix.diagonal C * Matrix.diagonal C = Matrix.diagonal C := by
  ext i j
  rw [Matrix.diagonal_mul]
  by_cases hij : i = j
  · subst hij; simp [hC i]
  · simp [hij]

private theorem diag_mul_one_sub (C : Fin m → A) (hC : ∀ i, C i * C i = C i) :
    Matrix.diagonal C * Matrix.diagonal (fun i => 1 - C i) = 0 := by
  ext i j
  rw [Matrix.diagonal_mul, Matrix.zero_apply]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq]
    have := hC i
    linear_combination -this
  · simp [Matrix.diagonal_apply_ne _ hij]

private theorem one_sub_mul_diag (C : Fin m → A) (hC : ∀ i, C i * C i = C i) :
    Matrix.diagonal (fun i => 1 - C i) * Matrix.diagonal C = 0 := by
  ext i j
  rw [Matrix.diagonal_mul, Matrix.zero_apply]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq]
    have := hC i
    linear_combination -this
  · simp [Matrix.diagonal_apply_ne _ hij]

theorem isUnitri_coordN (U V : Trunc m A) (C : Fin m → A) : IsUnitri (coordN U V C) := by
  refine ⟨isLowerTri_add (isLowerTri_mul (isLowerTri_mulMat _) (isLowerTri_diagonal _))
    (isLowerTri_mul (isLowerTri_mulMat _) (isLowerTri_diagonal _)), fun i => ?_⟩
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 i)
  simp only [coordN, Matrix.add_apply]
  rw [mul_diag_of_isLowerTri (isLowerTri_mulMat _) (isLowerTri_diagonal _),
    mul_diag_of_isLowerTri (isLowerTri_mulMat _) (isLowerTri_diagonal _),
    mulMat_diag _ i hm, mulMat_diag _ i hm, tInv_zero hm, tInv_zero hm,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  ring

theorem isUnitri_matL (U V : Trunc m A) (C : Fin m → A)
    (hU0 : ∀ hm : 0 < m, U ⟨0, hm⟩ = 1) (hV0 : ∀ hm : 0 < m, V ⟨0, hm⟩ = 1) :
    IsUnitri (matL U V C) := by
  refine ⟨isLowerTri_add (isLowerTri_mul (isLowerTri_diagonal _) (isLowerTri_mulMat _))
    (isLowerTri_mul (isLowerTri_diagonal _) (isLowerTri_mulMat _)), fun i => ?_⟩
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 i)
  simp only [matL, Matrix.add_apply]
  rw [mul_diag_of_isLowerTri (isLowerTri_diagonal _) (isLowerTri_mulMat _),
    mul_diag_of_isLowerTri (isLowerTri_diagonal _) (isLowerTri_mulMat _),
    mulMat_diag _ i hm, mulMat_diag _ i hm, hV0 hm, hU0 hm,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  ring

theorem projPi_eq_conj (U V : Trunc m A) (C : Fin m → A) (hC : ∀ i, C i * C i = C i) :
    projPi U V C = coordN U V C * Matrix.diagonal C * invUnitri (coordN U V C) := by
  have hNC : coordN U V C * Matrix.diagonal C = mulMat (tInv U 1) * Matrix.diagonal C := by
    rw [coordN, add_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      diag_mul_diag C hC, one_sub_mul_diag C hC, Matrix.mul_zero, add_zero]
  rw [projPi, hNC]

theorem projPi_mul_projPi (U V : Trunc m A) (C : Fin m → A) (hC : ∀ i, C i * C i = C i) :
    projPi U V C * projPi U V C = projPi U V C := by
  rw [projPi_eq_conj U V C hC]
  calc (coordN U V C * Matrix.diagonal C * invUnitri (coordN U V C)) *
        (coordN U V C * Matrix.diagonal C * invUnitri (coordN U V C))
      = coordN U V C * Matrix.diagonal C * (invUnitri (coordN U V C) * coordN U V C) *
          Matrix.diagonal C * invUnitri (coordN U V C) := by
        simp only [Matrix.mul_assoc]
    _ = coordN U V C * (Matrix.diagonal C * Matrix.diagonal C) *
          invUnitri (coordN U V C) := by
        rw [invUnitri_mul (isUnitri_coordN U V C), Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = coordN U V C * Matrix.diagonal C * invUnitri (coordN U V C) := by
        rw [diag_mul_diag C hC]

theorem projPi_diag (U V : Trunc m A) (C : Fin m → A) (i : Fin m) :
    projPi U V C i i = C i := by
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 i)
  unfold projPi
  rw [mul_diag_of_isLowerTri
      (isLowerTri_mul (isLowerTri_mulMat _) (isLowerTri_diagonal _))
      (isUnitri_invUnitri (coordN U V C)).1,
    mul_diag_of_isLowerTri (isLowerTri_mulMat _) (isLowerTri_diagonal _),
    mulMat_diag _ i hm, tInv_zero hm, Matrix.diagonal_apply_eq,
    (isUnitri_invUnitri (coordN U V C)).2 i, one_mul, mul_one]

theorem matT_eq_mul_matD (U V R : Trunc m A) (C : Fin m → A)
    (hR0 : ∀ hm : 0 < m, R ⟨0, hm⟩ = 1) :
    matT U V R C = mulMat R * matD U V R C := by
  rw [matD, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mulMat_mul_tInv R 1 (fun hm => by rw [hR0 hm, mul_one]), Matrix.one_mul, matT, comm]

theorem one_sub_projPi (U V : Trunc m A) (C : Fin m → A) :
    1 - projPi U V C =
      mulMat (tInv V 1) * Matrix.diagonal (fun i => 1 - C i) * invUnitri (coordN U V C) := by
  have hsum : mulMat (tInv U 1) * Matrix.diagonal C +
      mulMat (tInv V 1) * Matrix.diagonal (fun i => 1 - C i) = coordN U V C := rfl
  have h1 : projPi U V C +
      mulMat (tInv V 1) * Matrix.diagonal (fun i => 1 - C i) * invUnitri (coordN U V C) = 1 := by
    rw [projPi, ← add_mul, hsum, mul_invUnitri (isUnitri_coordN U V C)]
  exact (eq_sub_of_add_eq' h1).symm

private theorem matL_mul_projPi (U V : Trunc m A) (C : Fin m → A)
    (hU0 : ∀ hm : 0 < m, U ⟨0, hm⟩ = 1) (hV0 : ∀ hm : 0 < m, V ⟨0, hm⟩ = 1)
    (hC : ∀ i, C i * C i = C i) :
    matL U V C * projPi U V C = Matrix.diagonal C * mulMat V := by
  have hU : mulMat U * mulMat (tInv U 1) = 1 :=
    mulMat_mul_tInv U 1 (fun hm => by rw [hU0 hm, mul_one])
  have hV : mulMat V * mulMat (tInv V 1) = 1 :=
    mulMat_mul_tInv V 1 (fun hm => by rw [hV0 hm, mul_one])
  have hL1 : matL U V C * (mulMat (tInv U 1) * Matrix.diagonal C) =
      Matrix.diagonal C * mulMat V * mulMat (tInv U 1) * Matrix.diagonal C := by
    calc matL U V C * (mulMat (tInv U 1) * Matrix.diagonal C)
        = Matrix.diagonal C * mulMat V * mulMat (tInv U 1) * Matrix.diagonal C +
            Matrix.diagonal (fun i => 1 - C i) * (mulMat U * mulMat (tInv U 1)) *
              Matrix.diagonal C := by
          rw [matL, add_mul]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal C * mulMat V * mulMat (tInv U 1) * Matrix.diagonal C := by
          rw [hU, Matrix.mul_one, one_sub_mul_diag C hC, add_zero]
  have hL2 : Matrix.diagonal C * mulMat V * coordN U V C =
      Matrix.diagonal C * mulMat V * mulMat (tInv U 1) * Matrix.diagonal C := by
    calc Matrix.diagonal C * mulMat V * coordN U V C
        = Matrix.diagonal C * mulMat V * mulMat (tInv U 1) * Matrix.diagonal C +
            Matrix.diagonal C * (mulMat V * mulMat (tInv V 1)) *
              Matrix.diagonal (fun i => 1 - C i) := by
          rw [coordN, mul_add]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal C * mulMat V * mulMat (tInv U 1) * Matrix.diagonal C := by
          rw [hV, Matrix.mul_one, diag_mul_one_sub C hC, add_zero]
  calc matL U V C * projPi U V C
      = matL U V C * (mulMat (tInv U 1) * Matrix.diagonal C) * invUnitri (coordN U V C) := by
        rw [projPi]; simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal C * mulMat V * (coordN U V C * invUnitri (coordN U V C)) := by
        rw [hL1, ← hL2]; simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal C * mulMat V := by
        rw [mul_invUnitri (isUnitri_coordN U V C), Matrix.mul_one]

private theorem matL_mul_one_sub_projPi (U V : Trunc m A) (C : Fin m → A)
    (hU0 : ∀ hm : 0 < m, U ⟨0, hm⟩ = 1) (hV0 : ∀ hm : 0 < m, V ⟨0, hm⟩ = 1)
    (hC : ∀ i, C i * C i = C i) :
    matL U V C * (1 - projPi U V C) = Matrix.diagonal (fun i => 1 - C i) * mulMat U := by
  have hU : mulMat U * mulMat (tInv U 1) = 1 :=
    mulMat_mul_tInv U 1 (fun hm => by rw [hU0 hm, mul_one])
  have hV : mulMat V * mulMat (tInv V 1) = 1 :=
    mulMat_mul_tInv V 1 (fun hm => by rw [hV0 hm, mul_one])
  have hL1 : matL U V C * (mulMat (tInv V 1) * Matrix.diagonal (fun i => 1 - C i)) =
      Matrix.diagonal (fun i => 1 - C i) * mulMat U * mulMat (tInv V 1) *
        Matrix.diagonal (fun i => 1 - C i) := by
    calc matL U V C * (mulMat (tInv V 1) * Matrix.diagonal (fun i => 1 - C i))
        = Matrix.diagonal C * (mulMat V * mulMat (tInv V 1)) *
              Matrix.diagonal (fun i => 1 - C i) +
            Matrix.diagonal (fun i => 1 - C i) * mulMat U * mulMat (tInv V 1) *
              Matrix.diagonal (fun i => 1 - C i) := by
          rw [matL, add_mul]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => 1 - C i) * mulMat U * mulMat (tInv V 1) *
            Matrix.diagonal (fun i => 1 - C i) := by
          rw [hV, Matrix.mul_one, diag_mul_one_sub C hC, zero_add]
  have hL2 : Matrix.diagonal (fun i => 1 - C i) * mulMat U * coordN U V C =
      Matrix.diagonal (fun i => 1 - C i) * mulMat U * mulMat (tInv V 1) *
        Matrix.diagonal (fun i => 1 - C i) := by
    calc Matrix.diagonal (fun i => 1 - C i) * mulMat U * coordN U V C
        = Matrix.diagonal (fun i => 1 - C i) * (mulMat U * mulMat (tInv U 1)) *
              Matrix.diagonal C +
            Matrix.diagonal (fun i => 1 - C i) * mulMat U * mulMat (tInv V 1) *
              Matrix.diagonal (fun i => 1 - C i) := by
          rw [coordN, mul_add]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => 1 - C i) * mulMat U * mulMat (tInv V 1) *
            Matrix.diagonal (fun i => 1 - C i) := by
          rw [hU, Matrix.mul_one, one_sub_mul_diag C hC, zero_add]
  calc matL U V C * (1 - projPi U V C)
      = matL U V C * (mulMat (tInv V 1) * Matrix.diagonal (fun i => 1 - C i)) *
          invUnitri (coordN U V C) := by
        rw [one_sub_projPi]; simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun i => 1 - C i) * mulMat U *
          (coordN U V C * invUnitri (coordN U V C)) := by
        rw [hL1, ← hL2]; simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun i => 1 - C i) * mulMat U := by
        rw [mul_invUnitri (isUnitri_coordN U V C), Matrix.mul_one]

/-- `eq:mask` #2: `L⁻¹ C M_V = Π`. -/
theorem invUnitri_matL_mul_diag_mul_V (U V : Trunc m A) (C : Fin m → A)
    (hU0 : ∀ hm : 0 < m, U ⟨0, hm⟩ = 1) (hV0 : ∀ hm : 0 < m, V ⟨0, hm⟩ = 1)
    (hC : ∀ i, C i * C i = C i) :
    invUnitri (matL U V C) * Matrix.diagonal C * mulMat V = projPi U V C := by
  calc invUnitri (matL U V C) * Matrix.diagonal C * mulMat V
      = invUnitri (matL U V C) * (Matrix.diagonal C * mulMat V) := Matrix.mul_assoc _ _ _
    _ = invUnitri (matL U V C) * (matL U V C * projPi U V C) := by
        rw [matL_mul_projPi U V C hU0 hV0 hC]
    _ = (invUnitri (matL U V C) * matL U V C) * projPi U V C := (Matrix.mul_assoc _ _ _).symm
    _ = projPi U V C := by rw [invUnitri_mul (isUnitri_matL U V C hU0 hV0), Matrix.one_mul]

/-- `eq:mask` #3: `L⁻¹ (I - C) M_U = I - Π`. -/
theorem invUnitri_matL_mul_one_sub_diag_mul_U (U V : Trunc m A) (C : Fin m → A)
    (hU0 : ∀ hm : 0 < m, U ⟨0, hm⟩ = 1) (hV0 : ∀ hm : 0 < m, V ⟨0, hm⟩ = 1)
    (hC : ∀ i, C i * C i = C i) :
    invUnitri (matL U V C) * Matrix.diagonal (fun i => 1 - C i) * mulMat U =
      1 - projPi U V C := by
  calc invUnitri (matL U V C) * Matrix.diagonal (fun i => 1 - C i) * mulMat U
      = invUnitri (matL U V C) * (Matrix.diagonal (fun i => 1 - C i) * mulMat U) :=
        Matrix.mul_assoc _ _ _
    _ = invUnitri (matL U V C) * (matL U V C * (1 - projPi U V C)) := by
        rw [matL_mul_one_sub_projPi U V C hU0 hV0 hC]
    _ = (invUnitri (matL U V C) * matL U V C) * (1 - projPi U V C) :=
        (Matrix.mul_assoc _ _ _).symm
    _ = 1 - projPi U V C := by
        rw [invUnitri_mul (isUnitri_matL U V C hU0 hV0), Matrix.one_mul]

/-- `eq:mask` #1: `L T N = [C, M_R]`. -/
theorem matL_mul_matT_mul_coordN (U V R : Trunc m A) (C : Fin m → A)
    (hU0 : ∀ hm : 0 < m, U ⟨0, hm⟩ = 1) (hV0 : ∀ hm : 0 < m, V ⟨0, hm⟩ = 1)
    (hC : ∀ i, C i * C i = C i) :
    matL U V C * matT U V R C * coordN U V C = comm (Matrix.diagonal C) (mulMat R) := by
  set Dc := Matrix.diagonal C
  set Dc' := Matrix.diagonal (fun i => 1 - C i)
  have hPiN : projPi U V C * coordN U V C = mulMat (tInv U 1) * Dc := by
    rw [projPi, Matrix.mul_assoc, invUnitri_mul (isUnitri_coordN U V C), Matrix.mul_one]
  have hLPi : matL U V C * projPi U V C = Dc * mulMat V := matL_mul_projPi U V C hU0 hV0 hC
  have hUinv : mulMat U * mulMat (tInv U 1) = 1 :=
    mulMat_mul_tInv U 1 (fun hm => by rw [hU0 hm, mul_one])
  have hVinv : mulMat V * mulMat (tInv V 1) = 1 :=
    mulMat_mul_tInv V 1 (fun hm => by rw [hV0 hm, mul_one])
  have h1 : matL U V C * projPi U V C * mulMat R * coordN U V C =
      Dc * mulMat V * mulMat R * mulMat (tInv U 1) * Dc + Dc * mulMat R * Dc' := by
    rw [hLPi]
    change Dc * mulMat V * mulMat R * (mulMat (tInv U 1) * Dc + mulMat (tInv V 1) * Dc') = _
    rw [mul_add]
    have hVpart : Dc * mulMat V * mulMat R * (mulMat (tInv V 1) * Dc') = Dc * mulMat R * Dc' := by
      calc Dc * mulMat V * mulMat R * (mulMat (tInv V 1) * Dc')
          = Dc * (mulMat V * mulMat R) * mulMat (tInv V 1) * Dc' := by
            simp only [Matrix.mul_assoc]
        _ = Dc * (mulMat R * (mulMat V * mulMat (tInv V 1))) * Dc' := by
            rw [mulMat_comm V R]; simp only [Matrix.mul_assoc]
        _ = Dc * mulMat R * Dc' := by rw [hVinv, Matrix.mul_one]
    rw [hVpart]
    simp only [Matrix.mul_assoc]
  have h2 : matL U V C * mulMat R * (projPi U V C * coordN U V C) =
      Dc * mulMat V * mulMat R * mulMat (tInv U 1) * Dc + Dc' * mulMat R * Dc := by
    rw [hPiN]
    change (Dc * mulMat V + Dc' * mulMat U) * mulMat R * (mulMat (tInv U 1) * Dc) = _
    rw [add_mul, add_mul]
    have hUpart : Dc' * mulMat U * mulMat R * (mulMat (tInv U 1) * Dc) = Dc' * mulMat R * Dc := by
      calc Dc' * mulMat U * mulMat R * (mulMat (tInv U 1) * Dc)
          = Dc' * (mulMat U * mulMat R) * mulMat (tInv U 1) * Dc := by
            simp only [Matrix.mul_assoc]
        _ = Dc' * (mulMat R * (mulMat U * mulMat (tInv U 1))) * Dc := by
            rw [mulMat_comm U R]; simp only [Matrix.mul_assoc]
        _ = Dc' * mulMat R * Dc := by rw [hUinv, Matrix.mul_one]
    rw [hUpart]
    simp only [Matrix.mul_assoc]
  have hDc' : Dc' = 1 - Dc := by
    have hsum := diag_add_one_sub C
    exact eq_sub_of_add_eq' hsum
  calc matL U V C * matT U V R C * coordN U V C
      = matL U V C * (projPi U V C * mulMat R - mulMat R * projPi U V C) * coordN U V C := rfl
    _ = matL U V C * projPi U V C * mulMat R * coordN U V C -
          matL U V C * mulMat R * (projPi U V C * coordN U V C) := by
        rw [Matrix.mul_sub, Matrix.sub_mul,
          ← Matrix.mul_assoc (matL U V C) (projPi U V C) (mulMat R),
          ← Matrix.mul_assoc (matL U V C) (mulMat R) (projPi U V C),
          Matrix.mul_assoc (matL U V C * mulMat R) (projPi U V C) (coordN U V C)]
    _ = Dc * mulMat R * Dc' - Dc' * mulMat R * Dc := by
        rw [h1, h2, add_sub_add_left_eq_sub]
    _ = Dc * mulMat R * (1 - Dc) - (1 - Dc) * mulMat R * Dc := by rw [hDc']
    _ = Dc * mulMat R - mulMat R * Dc := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
          sub_sub_sub_cancel_right]
    _ = comm (Matrix.diagonal C) (mulMat R) := rfl

theorem matT_eq_invUnitri_mul_comm_mul_invUnitri (U V R : Trunc m A) (C : Fin m → A)
    (hU0 : ∀ hm : 0 < m, U ⟨0, hm⟩ = 1) (hV0 : ∀ hm : 0 < m, V ⟨0, hm⟩ = 1)
    (hC : ∀ i, C i * C i = C i) :
    matT U V R C =
      invUnitri (matL U V C) * comm (Matrix.diagonal C) (mulMat R) * invUnitri (coordN U V C) := by
  calc matT U V R C
      = (invUnitri (matL U V C) * matL U V C) * matT U V R C *
          (coordN U V C * invUnitri (coordN U V C)) := by
        rw [invUnitri_mul (isUnitri_matL U V C hU0 hV0),
          mul_invUnitri (isUnitri_coordN U V C), Matrix.one_mul, Matrix.mul_one]
    _ = invUnitri (matL U V C) * (matL U V C * matT U V R C * coordN U V C) *
          invUnitri (coordN U V C) := by
        simp only [Matrix.mul_assoc]
    _ = invUnitri (matL U V C) * comm (Matrix.diagonal C) (mulMat R) *
          invUnitri (coordN U V C) := by
        rw [matL_mul_matT_mul_coordN U V R C hU0 hV0 hC]

theorem matT_vanishesBelow_of_comm (U V R : Trunc m A) (C : Fin m → A)
    (hU0 : ∀ hm : 0 < m, U ⟨0, hm⟩ = 1) (hV0 : ∀ hm : 0 < m, V ⟨0, hm⟩ = 1)
    (hC : ∀ i, C i * C i = C i) {k : ℕ}
    (hK : VanishesBelow (comm (Matrix.diagonal C) (mulMat R)) k) :
    VanishesBelow (matT U V R C) k := by
  rw [matT_eq_invUnitri_mul_comm_mul_invUnitri U V R C hU0 hV0 hC]
  exact vanishesBelow_mul_right_lower
    (vanishesBelow_mul_left_lower (isUnitri_invUnitri _).1 hK)
    (isUnitri_invUnitri _).1

theorem matT_leadingDiag_of_comm (U V R : Trunc m A) (C : Fin m → A)
    (hU0 : ∀ hm : 0 < m, U ⟨0, hm⟩ = 1) (hV0 : ∀ hm : 0 < m, V ⟨0, hm⟩ = 1)
    (hC : ∀ i, C i * C i = C i) {k : ℕ}
    (hK : VanishesBelow (comm (Matrix.diagonal C) (mulMat R)) k)
    {i j : Fin m} (hij : i.val = j.val + k) :
    matT U V R C i j = comm (Matrix.diagonal C) (mulMat R) i j := by
  rw [matT_eq_invUnitri_mul_comm_mul_invUnitri U V R C hU0 hV0 hC]
  have hLK : VanishesBelow (invUnitri (matL U V C) * comm (Matrix.diagonal C) (mulMat R)) k :=
    vanishesBelow_mul_left_lower (isUnitri_invUnitri _).1 hK
  rw [mul_right_unitri_leadingDiag hLK (isUnitri_invUnitri _) hij,
    mul_left_unitri_leadingDiag (isUnitri_invUnitri _) hK hij]

private theorem diagonal_comm_of_const {C : Fin m → A} (hconst : ∀ i j : Fin m, C i = C j)
    (M : Matrix (Fin m) (Fin m) A) :
    Matrix.diagonal C * M = M * Matrix.diagonal C := by
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, hconst i j, mul_comm]

theorem projPi_eq_diagonal_of_const (U V : Trunc m A) (C : Fin m → A)
    (hC : ∀ i, C i * C i = C i) (hconst : ∀ i j : Fin m, C i = C j) :
    projPi U V C = Matrix.diagonal C := by
  rw [projPi_eq_conj U V C hC, ← diagonal_comm_of_const hconst (coordN U V C),
    Matrix.mul_assoc, mul_invUnitri (isUnitri_coordN U V C), Matrix.mul_one]

theorem matT_eq_zero_of_const (U V R : Trunc m A) (C : Fin m → A)
    (hC : ∀ i, C i * C i = C i) (hconst : ∀ i j : Fin m, C i = C j) :
    matT U V R C = 0 := by
  rw [matT, projPi_eq_diagonal_of_const U V C hC hconst, comm,
    diagonal_comm_of_const hconst (mulMat R), sub_self]

theorem matD_eq_zero_of_const (U V R : Trunc m A) (C : Fin m → A)
    (hR0 : ∀ hm : 0 < m, R ⟨0, hm⟩ = 1) (hC : ∀ i, C i * C i = C i)
    (hconst : ∀ i j : Fin m, C i = C j) :
    matD U V R C = 0 := by
  rw [matD, projPi_eq_diagonal_of_const U V C hC hconst, Matrix.mul_assoc (mulMat (tInv R 1)),
    diagonal_comm_of_const hconst (mulMat R), ← Matrix.mul_assoc,
    mulMat_tInv_mul R 1 (fun hm => by rw [hR0 hm, mul_one]), Matrix.one_mul, sub_self]

/-! ### First-order linearized boundary variation -/

/-- Solving the first-order linearized boundary system `δU = C *ᵥ Z`, `δV = -(1 - C) *ᵥ Z`,
`tMul (tInv U 1) δU - tMul (tInv V 1) δV = X` in `Trunc m A`. -/
theorem linearized_boundary_solve (U V : Trunc m A) (C : Fin m → A)
    (δU δV Z X : Trunc m A)
    (hδU : δU = Matrix.diagonal C *ᵥ Z)
    (hδV : δV = -(Matrix.diagonal (fun i => 1 - C i) *ᵥ Z))
    (hX : tMul (tInv U 1) δU - tMul (tInv V 1) δV = X) :
    coordN U V C *ᵥ Z = X ∧
      Z = invUnitri (coordN U V C) *ᵥ X ∧
      tMul (tInv U 1) δU = projPi U V C *ᵥ X := by
  have hNZ : coordN U V C *ᵥ Z = X := by
    calc coordN U V C *ᵥ Z
        = (mulMat (tInv U 1) * Matrix.diagonal C) *ᵥ Z +
            (mulMat (tInv V 1) * Matrix.diagonal (fun i => 1 - C i)) *ᵥ Z := by
          rw [coordN, Matrix.add_mulVec]
      _ = mulMat (tInv U 1) *ᵥ δU - mulMat (tInv V 1) *ᵥ δV := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hδU,
            show Matrix.diagonal (fun i => 1 - C i) *ᵥ Z = -δV by rw [hδV, neg_neg],
            Matrix.mulVec_neg, sub_eq_add_neg]
      _ = tMul (tInv U 1) δU - tMul (tInv V 1) δV := by
          rw [mulMat_mulVec, mulMat_mulVec]
      _ = X := hX
  have hZ : Z = invUnitri (coordN U V C) *ᵥ X := by
    calc Z = (invUnitri (coordN U V C) * coordN U V C) *ᵥ Z := by
          rw [invUnitri_mul (isUnitri_coordN U V C), Matrix.one_mulVec]
      _ = invUnitri (coordN U V C) *ᵥ (coordN U V C *ᵥ Z) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = invUnitri (coordN U V C) *ᵥ X := by rw [hNZ]
  have hU : tMul (tInv U 1) δU = projPi U V C *ᵥ X := by
    calc tMul (tInv U 1) δU
        = mulMat (tInv U 1) *ᵥ (Matrix.diagonal C *ᵥ (invUnitri (coordN U V C) *ᵥ X)) := by
          rw [← mulMat_mulVec, hδU, ← hZ]
      _ = projPi U V C *ᵥ X := by
          rw [projPi, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact ⟨hNZ, hZ, hU⟩

/-- Companion projection formula for `δV`: `tMul (tInv V 1) δV = -(1 - projPi U V C) *ᵥ X`. -/
theorem linearized_boundary_solve_V (U V : Trunc m A) (C : Fin m → A)
    (δU δV Z X : Trunc m A)
    (hδU : δU = Matrix.diagonal C *ᵥ Z)
    (hδV : δV = -(Matrix.diagonal (fun i => 1 - C i) *ᵥ Z))
    (hX : tMul (tInv U 1) δU - tMul (tInv V 1) δV = X) :
    tMul (tInv V 1) δV = -((1 - projPi U V C) *ᵥ X) := by
  have ⟨_, hZ, _⟩ := linearized_boundary_solve U V C δU δV Z X hδU hδV hX
  calc tMul (tInv V 1) δV
      = -(mulMat (tInv V 1) *ᵥ (Matrix.diagonal (fun i => 1 - C i) *ᵥ
          (invUnitri (coordN U V C) *ᵥ X))) := by
        rw [← mulMat_mulVec, hδV, Matrix.mulVec_neg, ← hZ]
    _ = -((1 - projPi U V C) *ᵥ X) := by
        rw [one_sub_projPi, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- First-order variation of the quotient `R = U'/U = V'/V` between two boundary systems sharing
the same mask `C`: `δR = matT U V R C *ᵥ X`. -/
theorem linearized_quotient_variation (U V R : Trunc m A) (C : Fin m → A)
    (hU0 : ∀ hm : 0 < m, U ⟨0, hm⟩ = 1) (hV0 : ∀ hm : 0 < m, V ⟨0, hm⟩ = 1)
    (hC : ∀ i, C i * C i = C i)
    (δU δV Z X δR δU' δV' : Trunc m A)
    (hδU : δU = Matrix.diagonal C *ᵥ Z)
    (hδV : δV = -(Matrix.diagonal (fun i => 1 - C i) *ᵥ Z))
    (hX : tMul (tInv U 1) δU - tMul (tInv V 1) δV = X)
    (hδU' : δU' = tMul δR U + tMul R δU)
    (hδV' : δV' = tMul δR V + tMul R δV)
    (hmaskU' : Matrix.diagonal (fun i => 1 - C i) *ᵥ δU' = 0)
    (hmaskV' : Matrix.diagonal C *ᵥ δV' = 0) :
    δR = matT U V R C *ᵥ X := by
  set Dc := Matrix.diagonal C
  set Dc' := Matrix.diagonal (fun i => 1 - C i)
  have heqU : (Dc' * mulMat U) *ᵥ δR = -(Dc' * mulMat R * Dc) *ᵥ Z := by
    have h0 := hmaskU'
    rw [hδU', tMul_comm δR U, ← mulMat_mulVec, ← mulMat_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hδU, Matrix.mulVec_mulVec] at h0
    exact (eq_neg_of_add_eq_zero_left h0).trans (Matrix.neg_mulVec _ _).symm
  have heqV : (Dc * mulMat V) *ᵥ δR = (Dc * mulMat R * Dc') *ᵥ Z := by
    have h0 := hmaskV'
    rw [hδV', tMul_comm δR V, ← mulMat_mulVec, ← mulMat_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hδV, Matrix.mulVec_neg,
      Matrix.mulVec_mulVec, ← sub_eq_add_neg] at h0
    exact eq_of_sub_eq_zero h0
  have hL : matL U V C *ᵥ δR = comm Dc (mulMat R) *ᵥ Z := by
    have hDc' : Dc' = 1 - Dc := eq_sub_of_add_eq' (diag_add_one_sub C)
    calc matL U V C *ᵥ δR
        = (Dc * mulMat V) *ᵥ δR + (Dc' * mulMat U) *ᵥ δR := by
          rw [matL, Matrix.add_mulVec]
      _ = (Dc * mulMat R * Dc') *ᵥ Z + (-(Dc' * mulMat R * Dc)) *ᵥ Z := by
          rw [heqV, heqU]
      _ = (Dc * mulMat R * Dc' - Dc' * mulMat R * Dc) *ᵥ Z := by
          rw [← Matrix.add_mulVec, ← sub_eq_add_neg]
      _ = (Dc * mulMat R * (1 - Dc) - (1 - Dc) * mulMat R * Dc) *ᵥ Z := by
          rw [hDc']
      _ = comm Dc (mulMat R) *ᵥ Z := by
          congr 1
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
            sub_sub_sub_cancel_right]
          rfl
  have ⟨_, hZ, _⟩ := linearized_boundary_solve U V C δU δV Z X hδU hδV hX
  calc δR = (invUnitri (matL U V C) * matL U V C) *ᵥ δR := by
        rw [invUnitri_mul (isUnitri_matL U V C hU0 hV0), Matrix.one_mulVec]
    _ = invUnitri (matL U V C) *ᵥ (matL U V C *ᵥ δR) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = invUnitri (matL U V C) *ᵥ (comm Dc (mulMat R) *ᵥ (invUnitri (coordN U V C) *ᵥ X)) := by
        rw [hL, ← hZ]
    _ = (invUnitri (matL U V C) * comm Dc (mulMat R) * invUnitri (coordN U V C)) *ᵥ X := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = matT U V R C *ᵥ X := by
        rw [← matT_eq_invUnitri_mul_comm_mul_invUnitri U V R C hU0 hV0 hC]

/-- Masked-target form of `linearized_quotient_variation`, when `δU' = C *ᵥ Z'` and
`δV' = -(1 - C) *ᵥ Z'`. -/
theorem linearized_quotient_variation_of_masked (U V R : Trunc m A) (C : Fin m → A)
    (hU0 : ∀ hm : 0 < m, U ⟨0, hm⟩ = 1) (hV0 : ∀ hm : 0 < m, V ⟨0, hm⟩ = 1)
    (hC : ∀ i, C i * C i = C i)
    (δU δV Z X δR δU' δV' Z' : Trunc m A)
    (hδU : δU = Matrix.diagonal C *ᵥ Z)
    (hδV : δV = -(Matrix.diagonal (fun i => 1 - C i) *ᵥ Z))
    (hX : tMul (tInv U 1) δU - tMul (tInv V 1) δV = X)
    (hδU' : δU' = tMul δR U + tMul R δU)
    (hδV' : δV' = tMul δR V + tMul R δV)
    (hδU'_mask : δU' = Matrix.diagonal C *ᵥ Z')
    (hδV'_mask : δV' = -(Matrix.diagonal (fun i => 1 - C i) *ᵥ Z')) :
    δR = matT U V R C *ᵥ X := by
  refine linearized_quotient_variation U V R C hU0 hV0 hC δU δV Z X δR δU' δV'
    hδU hδV hX hδU' hδV' ?_ ?_
  · rw [hδU'_mask, Matrix.mulVec_mulVec, one_sub_mul_diag C hC, Matrix.zero_mulVec]
  · rw [hδV'_mask, Matrix.mulVec_neg, Matrix.mulVec_mulVec, diag_mul_one_sub C hC,
      Matrix.zero_mulVec, neg_zero]

end MaskAlgebra

end SkewRibbonTensor
