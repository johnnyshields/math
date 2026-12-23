/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonTensor.BoundaryVariation
import SkewRibbonTensor.ColumnRank
import SkewRibbonTensor.PairedInventory
import SkewRibbonTensor.PinnedTensor
import SkewRibbonTensor.Repetition

/-!
# End blocks of one column and the one-target local test

Formalizes `shields-2026-skew-ribbon-tensor.tex`, section `sec:local` (`lem:responses`,
`eq:response`, `prop:pinned`, `eq:pinned`, `eq:division`, `eq:slice`, `lem:rank-windows`,
`thm:local`).

Paired inventories determine the first-order response (`lem_responses`). The resulting pinned
tensor formula (`prop_pinned`) gives both the full-vanishing criterion and, by testing only
extreme starts, the leading-diagonal criterion needed for `lem_rank_windows` and `thm_local`.
The finite test `localTestedEntries` is assembled with the matrix-rank conclusions in
`thm_local_tested_entries`.
-/

open scoped Matrix

namespace SkewRibbonTensor

open SkewRibbonCoarsenings SkewRibbonAYB SkewRibbonClock Finset MvPolynomial Matrix

/-! ### Preliminary helpers -/

/-- `PairedEq` is invariant under replacing `G` with `revCuts N G`. -/
theorem pairedEq_iff_of_eq_or_rev {N d m : ℕ} (hN : 0 < N) {F G G' : Finset ℕ}
    (hG : IsCutSet N G) (hG' : G' = G ∨ G' = revCuts N G) :
    PairedEq N d m F G ↔ PairedEq N d m F G' := by
  constructor <;> intro h lam hpos hsum hcard hnc
  · rw [mult_eq_of_eq_or_rev hN hG hG' lam]; exact h lam hpos hsum hcard hnc
  · rw [← mult_eq_of_eq_or_rev hN hG hG' lam]; exact h lam hpos hsum hcard hnc

private theorem rev_grid_sub {N d m i j : ℕ} (hN : N = d * m) (hi : i < d) (hj : j < m) :
    i + d * j < N ∧ N - (i + d * j) = (d - i) + d * (m - 1 - j) := by
  have hm1 : 1 ≤ m := by omega
  have hlt : i + d * j < N := by
    rw [hN]; have h1 : d * (j + 1) ≤ d * m := Nat.mul_le_mul_left d hj
    have h2 : d * (j + 1) = d * j + d := by ring
    omega
  have hdm : d * m = d + d * (m - 1) := by
    calc d * m = d * (1 + (m - 1)) := by congr 1; omega
      _ = d + d * (m - 1) := by ring
  have hdl : d * (m - 1 - j) + d * j = d * (m - 1) := by
    rw [← Nat.mul_add]; congr 1; omega
  exact ⟨hlt, by rw [hN]; omega⟩

private theorem mem_revCuts_grid_iff {N d m i j : ℕ} (hN : N = d * m) (hi : i < d) (hj : j < m)
    {S : Finset ℕ} (hS : IsCutSet N S) :
    i + d * j ∈ revCuts N S ↔ (d - i) + d * (m - 1 - j) ∈ S := by
  obtain ⟨hlt, hsub⟩ := rev_grid_sub hN hi hj
  simp only [revCuts, Finset.mem_image]
  constructor
  · rintro ⟨x, hxS, hxi⟩
    have hxN := Finset.mem_Ioo.mp (hS hxS)
    have : x = (d - i) + d * (m - 1 - j) := by omega
    rwa [← this]
  · intro hxS; have hxN := Finset.mem_Ioo.mp (hS hxS); exact ⟨_, hxS, by omega⟩

private theorem colMask_eq_of_offGrid {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) {i : ℕ} (hi0 : 0 < i) (hid : i < d) :
    colMask d m F i = colMask d m G' i := by
  funext ℓ
  have h := hprof.colBit_eq hi0 hid ℓ.isLt
  simp only [colMask, colBit, cutBit] at h ⊢
  by_cases h1 : i + d * ℓ.val ∈ F <;> by_cases h2 : i + d * ℓ.val ∈ G' <;> simp_all

private theorem colMask_rev_eq_of_offGrid {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) {i : ℕ} (hi0 : 0 < i) (hid : i < d) :
    colMask d m (revCuts N G') i = colMask d m (revCuts N F) i := by
  funext ℓ
  have heq := hprof.colBit_eq (by omega : 0 < d - i) (by omega : d - i < d)
    (by omega : m - 1 - ℓ.val < m)
  simp only [colMask, mem_revCuts_grid_iff hprof.N_eq hid ℓ.isLt hprof.hG',
    mem_revCuts_grid_iff hprof.N_eq hid ℓ.isLt hprof.hF, colBit, cutBit] at heq ⊢
  by_cases h1 : (d - i) + d * (m - 1 - ℓ.val) ∈ F <;>
    by_cases h2 : (d - i) + d * (m - 1 - ℓ.val) ∈ G' <;> simp_all

private theorem colMask_neutral_eq_rev {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) {i : ℕ} (hi0 : 0 < i) (hid : i < d)
    (hγi : γ (i : ZMod d) = 0) : colMask d m F i = colMask d m (revCuts N G') i := by
  funext ℓ
  have hrev := hprof.colBit_rev hi0 hid ℓ.isLt
  rw [hγi, sub_eq_zero, hprof.colBit_eq (by omega : 0 < d - i) (by omega : d - i < d)
    (by omega : m - 1 - ℓ.val < m)] at hrev
  simp only [colMask, mem_revCuts_grid_iff hprof.N_eq hid ℓ.isLt hprof.hG', colBit,
    cutBit] at hrev ⊢
  by_cases h1 : i + d * ℓ.val ∈ F <;>
    by_cases h2 : (d - i) + d * (m - 1 - ℓ.val) ∈ G' <;> simp_all

private theorem colMask_active_orient_eq {N d m p u v r : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (hchoice : IsTripleChoice d γ u v r)
    (huv_act : γ (u : ZMod d) = γ (v : ZMod d)) :
    colMask d m (orientFirst N d v γ F G').1 u = (fun _ => 1) ∧
    colMask d m (orientSecond N d v γ F G').1 u = (fun _ => 0) := by
  have hu0 := hchoice.1; have hud : u < d := by have := hchoice.2; omega
  rcases hprof.γ_vals (v : ZMod d) with h1 | h1 | h1
  · have hne : γ (v : ZMod d) ≠ 1 := by rw [h1]; norm_num
    have hu1 : γ (u : ZMod d) = -1 := huv_act.trans h1
    simp only [orientFirst, orientSecond, hne, ite_false]; constructor <;> funext ℓ
    · have hr := hprof.colBit_rev hu0 hud ℓ.isLt
      rw [hu1, (hprof.active_colBit hu0 hud ℓ.isLt).2 hu1,
        hprof.colBit_eq (by omega : 0 < d - u) (by omega : d - u < d)
          (by omega : m - 1 - ℓ.val < m)] at hr
      simp only [colMask, mem_revCuts_grid_iff hprof.N_eq hud ℓ.isLt hprof.hG', colBit, cutBit]
        at hr ⊢
      by_cases h : (d - u) + d * (m - 1 - ℓ.val) ∈ G' <;> simp_all
    · have ha := (hprof.active_colBit hu0 hud ℓ.isLt).2 hu1; simp only [colBit, cutBit] at ha
      by_cases h : u + d * ℓ.val ∈ F <;> simp_all [colMask]
  · exact absurd h1 hchoice.2.2.2.2.1
  · have hu1 : γ (u : ZMod d) = 1 := huv_act.trans h1
    simp only [orientFirst, orientSecond, h1, ite_true]; constructor <;> funext ℓ
    · have ha := (hprof.active_colBit hu0 hud ℓ.isLt).1 hu1; simp only [colBit, cutBit] at ha
      by_cases h : u + d * ℓ.val ∈ F <;> simp_all [colMask]
    · have hr := hprof.colBit_rev hu0 hud ℓ.isLt
      rw [hu1, (hprof.active_colBit hu0 hud ℓ.isLt).1 hu1,
        hprof.colBit_eq (by omega : 0 < d - u) (by omega : d - u < d)
          (by omega : m - 1 - ℓ.val < m)] at hr
      simp only [colMask, mem_revCuts_grid_iff hprof.N_eq hud ℓ.isLt hprof.hG', colBit, cutBit]
        at hr ⊢
      by_cases h : (d - u) + d * (m - 1 - ℓ.val) ∈ G' <;> simp_all

private theorem gamma_eq_zero_of_not_isColConst {N d m p : ℕ} {F G' : Finset ℕ}
    {γ : ZMod d → ℤ} (hprof : ProfileData N d m p F G' γ) {i : ℕ} (hi0 : 0 < i) (hid : i < d)
    (hnc : ¬ IsColConst d m F i) : γ (i : ZMod d) = 0 := by
  rcases hprof.γ_vals (i : ZMod d) with h | h | h
  · exfalso; exact hnc fun j₁ hj₁ j₂ hj₂ =>
      by rw [(hprof.active_colBit hi0 hid hj₁).2 h, (hprof.active_colBit hi0 hid hj₂).2 h]
  · exact h
  · exfalso; exact hnc fun j₁ hj₁ j₂ hj₂ =>
      by rw [(hprof.active_colBit hi0 hid hj₁).1 h, (hprof.active_colBit hi0 hid hj₂).1 h]

private theorem not_isColConst_mirror {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) {i : ℕ} (hi0 : 0 < i) (hid : i < d)
    (hγi : γ (i : ZMod d) = 0) (hnc : ¬ IsColConst d m F i) : ¬ IsColConst d m F (d - i) := by
  intro hc; apply hnc; intro j₁ hj₁ j₂ hj₂
  have h1 := hprof.colBit_rev hi0 hid hj₁; have h2 := hprof.colBit_rev hi0 hid hj₂
  rw [hγi, sub_eq_zero] at h1 h2; rw [h1, h2]; exact hc _ (by omega) _ (by omega)

private theorem colMask_const_rev_of_const {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) {i : ℕ} (hi0 : 0 < i) (hid : i < d)
    (hc : IsColConst d m F i) :
    (∀ a b : Fin m, colMask d m F i a = colMask d m F i b) ∧
    (∀ a b : Fin m, colMask d m (revCuts N G') i a = colMask d m (revCuts N G') i b) := by
  constructor
  · intro a b; have hbit := hc a.val a.isLt b.val b.isLt
    simp only [colMask]; simp only [colBit, cutBit] at hbit
    by_cases ha : i + d * a.val ∈ F <;> by_cases hb : i + d * b.val ∈ F <;> simp_all
  · intro a b
    have ha_rev := hprof.colBit_rev hi0 hid a.isLt; have hb_rev := hprof.colBit_rev hi0 hid b.isLt
    have ha_G := hprof.colBit_eq (by omega : 0 < d - i) (by omega : d - i < d)
      (by omega : m - 1 - a.val < m)
    have hb_G := hprof.colBit_eq (by omega : 0 < d - i) (by omega : d - i < d)
      (by omega : m - 1 - b.val < m)
    have hbit := hc a.val a.isLt b.val b.isLt
    rw [ha_G] at ha_rev; rw [hb_G] at hb_rev
    have heq_G : colBit d G' (d - i) (m - 1 - a.val) =
        colBit d G' (d - i) (m - 1 - b.val) := by omega
    simp only [colMask, mem_revCuts_grid_iff hprof.N_eq hid a.isLt hprof.hG',
      mem_revCuts_grid_iff hprof.N_eq hid b.isLt hprof.hG']
    simp only [colBit, cutBit] at heq_G
    by_cases ha : (d - i) + d * (m - 1 - a.val) ∈ G' <;>
      by_cases hb : (d - i) + d * (m - 1 - b.val) ∈ G' <;> simp_all

private theorem tShift_eq_mulMat_single {m : ℕ} {A : Type*} [CommRing A]
    (j : Fin m) (f : Trunc m A) : tShift j.val f = mulMat f *ᵥ (Pi.single j 1) := by
  funext ℓ
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, mul_one, mulMat_apply, tShift]
  · intro a _ ha; rw [Pi.single_eq_of_ne ha, mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

private theorem matrix_eq_of_mulVec_single {m : ℕ} {A : Type*} [CommRing A]
    {M₁ M₂ : Matrix (Fin m) (Fin m) A}
    (h : ∀ j : Fin m, M₁ *ᵥ Pi.single j 1 = M₂ *ᵥ Pi.single j 1) : M₁ = M₂ := by
  ext ℓ j : 1
  have hℓ := congrFun (h j) ℓ
  have hsum : ∀ M : Matrix (Fin m) (Fin m) A, (M *ᵥ Pi.single j (1 : A)) ℓ = M ℓ j := fun M => by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
    · rw [Pi.single_eq_same, mul_one]
    · intro a _ ha; rw [Pi.single_eq_of_ne ha, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  rwa [hsum M₁, hsum M₂] at hℓ

private theorem comm_sub_left {m : ℕ} {A : Type*} [CommRing A]
    (P Q M : Matrix (Fin m) (Fin m) A) : comm (P - Q) M = comm P M - comm Q M := by
  simp only [comm, Matrix.sub_mul, Matrix.mul_sub]; abel

private theorem comm_neg_left {m : ℕ} {A : Type*} [CommRing A]
    (P M : Matrix (Fin m) (Fin m) A) : comm (-P) M = -comm P M := by
  simp only [comm, Matrix.neg_mul, Matrix.mul_neg]; abel

private theorem isLowerTri_projPi {m : ℕ} {A : Type*} [CommRing A]
    (U V : Trunc m A) (C : Fin m → A) : IsLowerTri (projPi U V C) :=
  isLowerTri_mul (isLowerTri_mul (isLowerTri_mulMat _) (isLowerTri_diagonal _))
    (isUnitri_invUnitri _).1

/-! ### First-order dual numbers and `lem:responses` (`eq:response`) -/

private theorem vVar_eq {d m i j : ℕ} (hd : 0 < d) (hi0 : 0 < i) (hid : i < d) (S : Finset ℕ) :
    boundaryVVariation (d := d) i j S =
      tMul (sampleH m) (boundaryUVariation (d := d) i j S) -
        tShift j (sampleU m (sampleCuts d m S)) :=
  boundaryVVariation_eq hd hi0 hid S

private theorem uVar_pair {d m i : ℕ} {j : Fin m} (hd : 0 < d)
    (hi0 : 0 < i) (hid : i < d) {S₁ S₂ : Finset ℕ}
    (hmask : colMask d m S₁ i = colMask d m S₂ i)
    (hU_eq : sampleU m (sampleCuts d m S₂) =
      tMul (sampleR m (sampleCuts d m S₁) (sampleCuts d m S₂))
        (sampleU m (sampleCuts d m S₁))) :
    let P := sampleCuts d m S₁; let Q := sampleCuts d m S₂
    let U := sampleU m P; let V := sampleV m P; let R := sampleR m P Q
    let Ci := colMask d m S₁ i
    boundaryUVariation (d := d) i j.val S₂ =
      tMul (matT U V R Ci *ᵥ tShift j.val (sampleX m)) U +
        tMul R (boundaryUVariation (d := d) i j.val S₁) := by
  intro P Q U V R Ci
  set δU := boundaryUVariation (d := d) i j.val S₁; set δV := boundaryVVariation (d := d) i j.val S₁
  set δU' := boundaryUVariation (d := d) i j.val S₂
  set δV' := boundaryVVariation (d := d) i j.val S₂
  set Z := δU - δV; set Z' := δU' - δV'; set δR := tMul (δU' - tMul R δU) (tInv U 1)
  have hU0 : ∀ hm' : 0 < m, U ⟨0, hm'⟩ = 1 := fun hm' => sampleU_zero P hm'
  have hV0 : ∀ hm' : 0 < m, V ⟨0, hm'⟩ = 1 := fun hm' => sampleV_zero P hm'
  have hC : ∀ ℓ : Fin m, Ci ℓ * Ci ℓ = Ci ℓ := fun ℓ => by unfold Ci colMask; split_ifs <;> simp
  have hmk : ∀ (S : Finset ℕ) (δU₀ δV₀ : Trunc m GridRing),
      δU₀ = boundaryUVariation (d := d) i j.val S → δV₀ = boundaryVVariation (d := d) i j.val S →
      δU₀ = Matrix.diagonal (colMask d m S i) *ᵥ (δU₀ - δV₀) ∧
      δV₀ = -(Matrix.diagonal (fun ℓ => 1 - colMask d m S i ℓ) *ᵥ (δU₀ - δV₀)) := by
    intro S δU₀ δV₀ rfl rfl
    have h0 : ∀ ℓ : Fin m, (colMask d m S i ℓ = 0 → boundaryUVariation (d := d) i j.val S ℓ = 0) ∧
        (colMask d m S i ℓ = 1 → boundaryVVariation (d := d) i j.val S ℓ = 0) := fun ℓ =>
      ⟨fun hc0 => by
        have hnot : i + d * ℓ.val ∉ S := fun hmem => by simp [colMask, hmem] at hc0
        simp [boundaryUVariation, uSeries_of_notMem _ (by omega : 0 < i + d * ℓ.val) hnot],
       fun hc1 => by
        have hmem : i + d * ℓ.val ∈ S := by by_contra hnot; simp [colMask, hnot] at hc1
        simp [boundaryVVariation, vSeries_of_mem _ (by omega : 0 < i + d * ℓ.val) hmem]⟩
    constructor <;> funext ℓ <;>
      simp only [Matrix.mulVec, diagonal_dotProduct, Pi.sub_apply, Pi.neg_apply] <;>
      by_cases hmem : i + d * ℓ.val ∈ S
    · have h1 : colMask d m S i ℓ = 1 := by simp [colMask, hmem]
      simp [h1, (h0 ℓ).2 h1]
    · have h0' : colMask d m S i ℓ = 0 := by simp [colMask, hmem]
      simp [h0', (h0 ℓ).1 h0']
    · have h1 : colMask d m S i ℓ = 1 := by simp [colMask, hmem]
      simp [h1, (h0 ℓ).2 h1]
    · have h0' : colMask d m S i ℓ = 0 := by simp [colMask, hmem]
      simp [h0', (h0 ℓ).1 h0']
  have ⟨hδU, hδV⟩ := hmk S₁ δU δV rfl rfl
  have ⟨hδU'_0, hδV'_0⟩ := hmk S₂ δU' δV' rfl rfl
  have hδU'_mask : δU' = Matrix.diagonal Ci *ᵥ Z' := by rwa [← hmask] at hδU'_0
  have hδV'_mask : δV' = -(Matrix.diagonal (fun ℓ => 1 - Ci ℓ) *ᵥ Z') := by
    rwa [← hmask] at hδV'_0
  have hshift (f g : Trunc m GridRing) : tMul f (tShift j.val g) = tShift j.val (tMul f g) := by
    rw [tShift_eq_mulMat_single, tShift_eq_mulMat_single, ← mulMat_mulVec,
      Matrix.mulVec_mulVec, mulMat_mul]
  have hUinv : tMul (tInv U 1) U = tOne :=
    tInv_tMul U 1 (fun hm' => by rw [hU0 hm', mul_one])
  have hVinv : tInv V 1 = tMul (tInv U 1) (sampleX m) := by
    symm
    refine tInv_unique V _ 1 (fun hm' => by rw [hV0 hm', mul_one]) ?_
    change tMul (tMul (sampleH m) U) (tMul (tInv U 1) (sampleX m)) = tOne
    rw [tMul_assoc, ← tMul_assoc U,
      tMul_tInv U 1 (fun hm' => by rw [hU0 hm', mul_one]), one_tMul, sampleH_mul_sampleX]
  have hX : tMul (tInv U 1) δU - tMul (tInv V 1) δV = tShift j.val (sampleX m) := by
    change tMul (tInv U 1) δU - tMul (tInv V 1) (boundaryVVariation (d := d) i j.val S₁) = _
    rw [hVinv, vVar_eq hd hi0 hid S₁, tMul_sub,
      tMul_assoc (tInv U 1) (sampleX m) (tMul (sampleH m) δU),
      ← tMul_assoc (sampleX m) (sampleH m), sampleX_mul_sampleH, one_tMul,
      tMul_assoc (tInv U 1) (sampleX m) (tShift j.val U),
      hshift (sampleX m) U, tMul_comm (sampleX m) U, ← hshift U (sampleX m),
      ← tMul_assoc (tInv U 1) U, hUinv, one_tMul]
    abel
  have hδU' : δU' = tMul δR U + tMul R δU := by
    change δU' = tMul (tMul (δU' - tMul R δU) (tInv U 1)) U + tMul R δU
    rw [tMul_assoc, hUinv, tMul_one, sub_add_cancel]
  have hδV' : δV' = tMul δR V + tMul R δV := by
    have hH (f g : Trunc m GridRing) :
        tMul (sampleH m) (tMul f g) = tMul f (tMul (sampleH m) g) := by
      rw [← tMul_assoc, tMul_comm (sampleH m) f, tMul_assoc]
    have hshiftQ : tShift j.val (sampleU m Q) = tMul R (tShift j.val U) := by
      rw [hU_eq, hshift]
    change boundaryVVariation (d := d) i j.val S₂ =
      tMul δR V + tMul R (boundaryVVariation (d := d) i j.val S₁)
    rw [vVar_eq hd hi0 hid S₂, vVar_eq hd hi0 hid S₁]
    change tMul (sampleH m) δU' - tShift j.val (sampleU m Q) =
      tMul δR V + tMul R (tMul (sampleH m) δU - tShift j.val U)
    rw [hδU', hshiftQ, tMul_add, hH δR U, hH R δU, tMul_sub]
    change tMul δR V + tMul R (tMul (sampleH m) δU) - tMul R (tShift j.val U) =
      tMul δR V + (tMul R (tMul (sampleH m) δU) - tMul R (tShift j.val U))
    abel
  rw [hδU', linearized_quotient_variation_of_masked U V R Ci hU0 hV0 hC δU δV Z
    (tShift j.val (sampleX m)) δR δU' δV' Z' hδU hδV hX hδU' hδV' hδU'_mask hδV'_mask]

private theorem evalGrid_two_pderiv_eq_zero_of_paired {N d m p i : ℕ}
    {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (hpaired : PairedEq N d m F G')
    (hi0 : 0 < i) (hid : i < d) (hnc : ¬ IsColConst d m F i) (ℓ j : Fin m) :
    let hrem : 0 < N - i - d * ℓ.val := by
      rw [hprof.N_eq]; have := Nat.mul_le_mul_left d ℓ.isLt; rw [Nat.mul_succ] at this; omega
    evalGrid d m (MvPolynomial.pderiv (Nat.toPNat (i + d * j.val) (by omega))
      (MvPolynomial.pderiv (Nat.toPNat (N - i - d * ℓ.val) hrem)
        (signedChi N F - signedChi N G'))) = 0 := by
  intro hrem
  have hd : 0 < d := by have := hprof.three_d; omega
  have hm : 0 < m := by have := hprof.three_m; omega
  have hN : N = d * m := hprof.N_eq; have hNpos : 0 < N := by rw [hN]; exact Nat.mul_pos hd hm
  have hnc_mir := not_isColConst_mirror hprof hi0 hid
    (gamma_eq_zero_of_not_isColConst hprof hi0 hid hnc) hnc
  set a := Nat.toPNat (N - i - d * ℓ.val) hrem
  set b := Nat.toPNat (i + d * j.val) (by omega)
  have hnd_a : ¬ d ∣ (a : ℕ) := fun hdvd => by
    change d ∣ N - i - d * ℓ.val at hdvd
    have := (rev_grid_sub hN hid ℓ.isLt).1
    have hdr := Nat.dvd_sub (hN ▸ dvd_mul_right d m) (Nat.dvd_add hdvd (dvd_mul_right d ℓ.val))
    rw [show N - (N - i - d * ℓ.val + d * ℓ.val) = i by omega] at hdr
    have := Nat.le_of_dvd hi0 hdr; omega
  have hnd_b : ¬ d ∣ (b : ℕ) := fun hdvd => by
    change d ∣ i + d * j.val at hdvd
    have := Nat.le_of_dvd hi0 ((Nat.dvd_add_left (dvd_mul_right d j.val)).mp hdvd); omega
  have hmod_a : (a : ℕ) % d = d - i := by
    have hsub := (rev_grid_sub hN hid ℓ.isLt).2
    have hs : N - i - d * ℓ.val = (d - i) + d * (m - 1 - ℓ.val) := by omega
    rw [show (a : ℕ) = N - i - d * ℓ.val from rfl, hs, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  have hmod_b : (b : ℕ) % d = i := by
    change (i + d * j.val) % d = i; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hid]
  exact paired_pderiv_pderiv_eq_zero hNpos hprof.hF hprof.hG' hpaired (evalGrid d m)
    (fun _ => evalGrid_hgen_of_not_dvd) a b hnd_a hnd_b
    (by simpa only [hmod_a] using hnc_mir) (by simpa only [hmod_b] using hnc)

/-- `lem:responses`, `eq:response`: under `AllGridEq` and `PairedEq`, for every residue
`1 ≤ i < d`, the first- and second-comparison response operators `T_i, \bar T_i` and `D_i, \bar D_i`
agree, and `[Π_i - \bar Π_i, M_R] = 0`. -/
theorem lem_responses {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (hall : AllGridEq N d F G')
    (hpaired : PairedEq N d m F G') {i : ℕ} (hi0 : 0 < i) (hid : i < d) :
    let P := sampleCuts d m F; let Q := sampleCuts d m G'
    let Pb := sampleCuts d m (revCuts N G')
    let U := sampleU m P; let V := sampleV m P; let Ub := sampleU m Pb; let Vb := sampleV m Pb
    let R := sampleR m P Q; let Ci := colMask d m F i; let Cbi := colMask d m (revCuts N G') i
    matT U V R Ci = matT Ub Vb R Cbi ∧
      matD U V R Ci = matD Ub Vb R Cbi ∧
      comm (projPi U V Ci - projPi Ub Vb Cbi) (mulMat R) = 0 := by
  intro P Q Pb U V Ub Vb R Ci Cbi
  have hN : N = d * m := hprof.N_eq
  have hd : 0 < d := by have := hprof.three_d; omega
  have hm : 0 < m := by have := hprof.three_m; omega
  have hNpos : 0 < N := by rw [hN]; exact Nat.mul_pos hd hm
  have hR0 : ∀ hm' : 0 < m, R ⟨0, hm'⟩ = 1 := fun hm' => sampleR_zero P Q hm'
  have hT_eq : matT U V R Ci = matT Ub Vb R Cbi := by
    by_cases hconst : IsColConst d m F i
    · have ⟨hc1, hc2⟩ := colMask_const_rev_of_const hprof hi0 hid hconst
      have hIdem : ∀ S (ℓ : Fin m), colMask d m S i ℓ * colMask d m S i ℓ = colMask d m S i ℓ :=
        fun S ℓ => by unfold colMask; split_ifs <;> simp
      rw [matT_eq_zero_of_const U V R Ci (hIdem F) hc1,
        matT_eq_zero_of_const Ub Vb R Cbi (hIdem (revCuts N G')) hc2]
    · have hCi_G := colMask_eq_of_offGrid hprof hi0 hid
      have hCbi_F := colMask_rev_eq_of_offGrid hprof hi0 hid
      have hR_rev : sampleR m Pb (sampleCuts d m (revCuts N F)) = R := by
        simp only [Pb, R, P, Q]
        rw [sampleCuts_revCuts hN hprof.hG', sampleCuts_revCuts hN hprof.hF]
        exact (sampleR_eq_rev hd hm hN hprof.hF hprof.hG' hall).symm
      have hUQ : sampleU m Q = tMul R U := (sampleR_mul_sampleU P Q).symm
      have hUbQb : sampleU m (sampleCuts d m (revCuts N F)) = tMul R Ub := by
        rw [← hR_rev]; exact (sampleR_mul_sampleU Pb (sampleCuts d m (revCuts N F))).symm
      have hUUb0 (hm' : 0 < m) : tMul U Ub ⟨0, hm'⟩ = 1 := by
        rw [tMul_zero_apply]
        change sampleU m P ⟨0, hm'⟩ * sampleU m Pb ⟨0, hm'⟩ = 1
        rw [sampleU_zero P hm', sampleU_zero Pb hm', mul_one]
      have hvec : ∀ j : Fin m, matT U V R Ci *ᵥ tShift j.val (sampleX m) =
          matT Ub Vb R Cbi *ᵥ tShift j.val (sampleX m) := by
        intro j
        have hF_G := uVar_pair (j := j) hd hi0 hid hCi_G hUQ
        have hGb_Fb := uVar_pair (j := j) hd hi0 hid hCbi_F (by rw [hR_rev]; exact hUbQb)
        dsimp only at hGb_Fb
        rw [hR_rev] at hGb_Fb
        change boundaryUVariation (d := d) i j.val G' =
          tMul (matT U V R Ci *ᵥ tShift j.val (sampleX m)) U +
            tMul R (boundaryUVariation (d := d) i j.val F) at hF_G
        change boundaryUVariation (d := d) i j.val (revCuts N F) =
          tMul (matT Ub Vb R Cbi *ᵥ tShift j.val (sampleX m)) Ub +
            tMul R (boundaryUVariation (d := d) i j.val (revCuts N G')) at hGb_Fb
        have hmul0 :
            tMul (tMul U Ub) (matT Ub Vb R Cbi *ᵥ tShift j.val (sampleX m)) -
              tMul (tMul U Ub) (matT U V R Ci *ᵥ tShift j.val (sampleX m)) = 0 := by
          funext ℓ
          have hrem : 0 < N - i - d * ℓ.val := by
            have h := (rev_grid_sub hN hid ℓ.isLt).1
            omega
          have hgrad (S : Finset ℕ) (hS : IsCutSet N S) :
              pderiv (Nat.toPNat (N - i - d * ℓ.val) hrem) (signedChi N S) =
                ∑ a ∈ Finset.range (i + d * ℓ.val + 1),
                  uSeries hgen S a * uSeries hgen (revCuts N S) (i + d * ℓ.val - a) := by
            have h := pderiv_signedChi_eq_uSeries_mul hNpos hS hrem (by omega)
            rw [show N - (N - i - d * ℓ.val) = i + d * ℓ.val by omega] at h
            exact h
          have hp0 := evalGrid_two_pderiv_eq_zero_of_paired hprof hpaired hi0 hid hconst ℓ j
          have hp0' := congrArg (fun q : GridRing => -q) hp0
          rw [map_sub, hgrad F hprof.hF, hgrad G' hprof.hG',
            map_sub, map_sub, show ∀ a b : GridRing, -(a - b) = -a - -b from fun _ _ => by abel,
            neg_evalGrid_pderiv_uSeries_convolution hd hi0 hid F (revCuts N F) ℓ j,
            neg_evalGrid_pderiv_uSeries_convolution hd hi0 hid G' (revCuts N G') ℓ j,
            neg_zero] at hp0'
          change (tMul U (boundaryUVariation (d := d) i j.val (revCuts N F)) +
              tMul (boundaryUVariation (d := d) i j.val F)
                (sampleU m (sampleCuts d m (revCuts N F)))) ℓ -
            (tMul (sampleU m Q) (boundaryUVariation (d := d) i j.val (revCuts N G')) +
              tMul (boundaryUVariation (d := d) i j.val G') Ub) ℓ = 0 at hp0'
          rw [hF_G, hGb_Fb, hUQ, hUbQb, tMul_add U, add_tMul _ _ Ub,
            show tMul U (tMul R (boundaryUVariation (d := d) i j.val (revCuts N G'))) =
              tMul (tMul R U) (boundaryUVariation (d := d) i j.val (revCuts N G')) from by
              rw [← tMul_assoc, tMul_comm U R],
            show tMul (boundaryUVariation (d := d) i j.val F) (tMul R Ub) =
              tMul (tMul R (boundaryUVariation (d := d) i j.val F)) Ub from by
              rw [← tMul_assoc, tMul_comm (boundaryUVariation (d := d) i j.val F) R],
            show tMul U (tMul (matT Ub Vb R Cbi *ᵥ tShift j.val (sampleX m)) Ub) =
              tMul (tMul U Ub) (matT Ub Vb R Cbi *ᵥ tShift j.val (sampleX m)) from by
              rw [← tMul_assoc, tMul_comm U _, tMul_assoc]
              exact tMul_comm _ _,
            show tMul (tMul (matT U V R Ci *ᵥ tShift j.val (sampleX m)) U) Ub =
              tMul (tMul U Ub) (matT U V R Ci *ᵥ tShift j.val (sampleX m)) from by
              rw [tMul_assoc, tMul_comm _ (tMul U Ub)]] at hp0'
          convert hp0' using 1
          simp only [Pi.sub_apply, Pi.add_apply]
          abel
        have htInv := tInv_tMul (tMul U Ub) 1 (fun hm' => by rw [hUUb0 hm', mul_one])
        have hh := congrArg (tMul (tInv (tMul U Ub) 1)) (sub_eq_zero.mp hmul0)
        simpa only [← tMul_assoc (tInv (tMul U Ub) 1) (tMul U Ub), htInv, one_tMul] using hh.symm
      have hbasis : matT U V R Ci * mulMat (sampleX m) =
          matT Ub Vb R Cbi * mulMat (sampleX m) := by
        apply matrix_eq_of_mulVec_single
        intro j
        simpa only [← Matrix.mulVec_mulVec, ← tShift_eq_mulMat_single] using hvec j
      have hmulH := congrArg (fun A => A * mulMat (sampleH m)) hbasis
      simpa only [Matrix.mul_assoc, mulMat_mul, sampleX_mul_sampleH,
        mulMat_one, Matrix.mul_one] using hmulH
  refine ⟨hT_eq, ?_, ?_⟩
  · have hinvR := mulMat_tInv_mul R 1 (fun hm' => by rw [hR0 hm', mul_one])
    calc matD U V R Ci = mulMat (tInv R 1) * (mulMat R * matD U V R Ci) := by
          rw [← Matrix.mul_assoc, hinvR, Matrix.one_mul]
      _ = mulMat (tInv R 1) * (mulMat R * matD Ub Vb R Cbi) := by
          rw [← matT_eq_mul_matD U V R Ci hR0, hT_eq, matT_eq_mul_matD Ub Vb R Cbi hR0]
      _ = matD Ub Vb R Cbi := by rw [← Matrix.mul_assoc, hinvR, Matrix.one_mul]
  · rw [comm_sub_left]; change matT U V R Ci - matT Ub Vb R Cbi = 0; rw [hT_eq, sub_self]

private theorem sampleR_orientFirst {N d m p v : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (hall : AllGridEq N d F G') (hγv : γ (v : ZMod d) ≠ 0) :
    sampleR m (sampleCuts d m (orientFirst N d v γ F G').1)
      (sampleCuts d m (orientFirst N d v γ F G').2) =
      sampleR m (sampleCuts d m F) (sampleCuts d m G') := by
  have hd : 0 < d := by have := hprof.three_d; omega
  have hm : 0 < m := by have := hprof.three_m; omega
  rcases hprof.γ_vals (v : ZMod d) with hv | hv | hv
  · have hne : γ (v : ZMod d) ≠ 1 := by rw [hv]; norm_num
    simp only [orientFirst, hne, ite_false]
    rw [sampleCuts_revCuts hprof.N_eq hprof.hG', sampleCuts_revCuts hprof.N_eq hprof.hF]
    exact (sampleR_eq_rev hd hm hprof.N_eq hprof.hF hprof.hG' hall).symm
  · exact absurd hv hγv
  · simp [orientFirst, hv]

private theorem lem_responses_oriented {N d m p v : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (hall : AllGridEq N d F G')
    (hpaired : PairedEq N d m F G') (hγv : γ (v : ZMod d) ≠ 0)
    {i : ℕ} (hi0 : 0 < i) (hid : i < d) :
    let P := sampleCuts d m (orientFirst N d v γ F G').1
    let Q := sampleCuts d m (orientFirst N d v γ F G').2
    let Pb := sampleCuts d m (orientSecond N d v γ F G').1
    let U := sampleU m P; let V := sampleV m P; let Ub := sampleU m Pb; let Vb := sampleV m Pb
    let R := sampleR m P Q; let Ci := colMask d m (orientFirst N d v γ F G').1 i
    let Cbi := colMask d m (orientSecond N d v γ F G').1 i
    matT U V R Ci = matT Ub Vb R Cbi ∧ matD U V R Ci = matD Ub Vb R Cbi ∧
      comm (projPi U V Ci - projPi Ub Vb Cbi) (mulMat R) = 0 := by
  have hR_eq := sampleR_orientFirst hprof hall hγv
  rcases hprof.γ_vals (v : ZMod d) with hv | hv | hv
  · have hne : γ (v : ZMod d) ≠ 1 := by rw [hv]; norm_num
    have hres := lem_responses hprof hall hpaired hi0 hid
    dsimp only at hres hR_eq ⊢; simp only [orientFirst, orientSecond, hne, ite_false] at hR_eq ⊢
    rw [hR_eq]; refine ⟨hres.1.symm, hres.2.1.symm, ?_⟩
    rw [show ∀ A B : Matrix (Fin m) (Fin m) GridRing, B - A = -(A - B) from fun _ _ => by abel,
      comm_neg_left, hres.2.2, neg_zero]
  · exact absurd hv hγv
  · simp only [orientFirst, orientSecond, hv, ite_true]
    exact lem_responses hprof hall hpaired hi0 hid

private theorem colMask_orient_neutral {N d m p v i : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (hγv : γ (v : ZMod d) ≠ 0) (hi0 : 0 < i) (hid : i < d)
    (hγi : γ (i : ZMod d) = 0) :
    colMask d m (orientFirst N d v γ F G').1 i = colMask d m F i ∧
      colMask d m (orientSecond N d v γ F G').1 i = colMask d m F i := by
  have hnr := colMask_neutral_eq_rev hprof hi0 hid hγi
  rcases hprof.γ_vals (v : ZMod d) with hv | hv | hv
  · have hne : γ (v : ZMod d) ≠ 1 := by rw [hv]; norm_num
    simpa only [orientFirst, orientSecond, hne, ite_false] using And.intro hnr.symm
      (rfl : colMask d m F i = colMask d m F i)
  · exact absurd hv hγv
  · simpa only [orientFirst, orientSecond, hv, ite_true] using
      And.intro (rfl : colMask d m F i = colMask d m F i) hnr.symm

/-! ### `prop:pinned` (`eq:pinned`, `eq:division`, `eq:slice`) -/

/-- `prop:pinned`, `eq:pinned`, `eq:division`, `eq:slice`: expresses `J^{(r)}` via the oriented
response operators, proves equivalence with `EntryEq` and the division formula `eq:division`,
and deduces commutation with `M` and `D_r^2 = T_r^2 = 0` via the three-conjugate idempotent
argument. -/
theorem prop_pinned {N d m p u v r : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (hall : AllGridEq N d F G')
    (hchoice : IsTripleChoice d γ u v r) (_hγr : γ (r : ZMod d) = 0)
    (hpaired : γ (u : ZMod d) = 0 → PairedEq N d m F G') :
    let P := sampleCuts d m (orientFirst N d v γ F G').1
    let Q := sampleCuts d m (orientFirst N d v γ F G').2
    let Pb := sampleCuts d m (orientSecond N d v γ F G').1
    let U := sampleU m P; let V := sampleV m P; let Ub := sampleU m Pb; let Vb := sampleV m Pb
    let R := sampleR m P Q; let M := mulMat R; let X := sampleX m
    let Cu := colMask d m (orientFirst N d v γ F G').1 u
    let Cbu := colMask d m (orientSecond N d v γ F G').1 u
    let Cr := colMask d m (orientFirst N d v γ F G').1 r
    let Cbr := colMask d m (orientSecond N d v γ F G').1 r
    let Tu := matT U V R Cu; let Tbu := matT Ub Vb R Cbu
    let Tr := matT U V R Cr; let Tbr := matT Ub Vb R Cbr; let Dr := matD U V R Cr
    let Piu := projPi U V Cu; let Pibu := projPi Ub Vb Cbu
    let Pir := projPi U V Cr; let Pibr := projPi Ub Vb Cbr
    let Eu := Piu - Pibu; let Er := Pir - Pibr
    let Zstar := (1 + Eu) *ᵥ X; let Ystar := Tu *ᵥ X
    let invZ0 : GridRing := MvPolynomial.C ((1 + |γ (u : ZMod d)| : ℚ)⁻¹)
    (γ (u : ZMod d) = 0 → ∀ w : Trunc m GridRing,
      (Tr *ᵥ tMul w ((1 + Piu) *ᵥ X) - (1 - Pir) *ᵥ tMul w (Tu *ᵥ X)) -
        (Tbr *ᵥ tMul w (Pibu *ᵥ X) + Pibr *ᵥ tMul w (Tbu *ᵥ X)) =
      Tr *ᵥ tMul w Zstar - (1 - Er) *ᵥ tMul w Ystar) ∧
    pinnedMatrix N d m u v r γ F G' =
      -(mulMat (tMul U Ub) * (Tr * mulMat Zstar - (1 - Er) * mulMat Ystar) * mulMat X) ∧
    (∀ hm : 0 < m, Zstar ⟨0, hm⟩ = ((1 + |γ (u : ZMod d)| : ℤ) : GridRing) ∧
      invZ0 * Zstar ⟨0, hm⟩ = 1) ∧
    ((∀ ℓ j : Fin m, pinnedMatrix N d m u v r γ F G' ℓ j = 0) ↔
      Tr = (1 - Er) * mulMat (tMul Ystar (tInv Zstar invZ0))) ∧
    ((∀ k j, j + k < m → EntryEq N d u v r k j F G') ↔
      pinnedMatrix N d m u v r γ F G' = 0) ∧
    (pinnedMatrix N d m u v r γ F G' = 0 →
      comm Tr M = 0 ∧ comm Dr M = 0 ∧ Dr * Dr = 0 ∧ Tr * Tr = 0) := by
  intro P Q Pb U V Ub Vb R M X Cu Cbu Cr Cbr Tu Tbu Tr Tbr Dr Piu Pibu Pir Pibr
    Eu Er Zstar Ystar invZ0
  have hu0 : 0 < u := hchoice.1
  have hv0 : 0 < v := hchoice.2.1
  have huv : u + v = r := hchoice.2.2.1
  have hrd : r < d := hchoice.2.2.2.1
  have hud : u < d := by omega
  have hr0 : 0 < r := by omega
  have hT_u (hn : γ (u : ZMod d) = 0) : Tu = Tbu :=
    (lem_responses_oriented hprof hall (hpaired hn) hchoice.2.2.2.2.1 hu0 hud).1
  have hT_r (hn : γ (u : ZMod d) = 0) : Tr = Tbr :=
    (lem_responses_oriented hprof hall (hpaired hn) hchoice.2.2.2.2.1 hr0 hrd).1
  have hMask_a (ha : γ (u : ZMod d) = γ (v : ZMod d)) :
      Cu = (fun _ => 1) ∧ Cbu = (fun _ => 0) :=
    colMask_active_orient_eq hprof hchoice ha
  have htMul0 (f : Trunc m GridRing) : tMul f 0 = 0 := by
    funext i
    simp [tMul]
  have hslice : γ (u : ZMod d) = 0 → ∀ w : Trunc m GridRing,
      (Tr *ᵥ tMul w ((1 + Piu) *ᵥ X) - (1 - Pir) *ᵥ tMul w (Tu *ᵥ X)) -
        (Tbr *ᵥ tMul w (Pibu *ᵥ X) + Pibr *ᵥ tMul w (Tbu *ᵥ X)) =
      Tr *ᵥ tMul w Zstar - (1 - Er) *ᵥ tMul w Ystar := fun hu_neut w => by
    rw [← hT_u hu_neut, ← hT_r hu_neut]
    calc (Tr *ᵥ tMul w ((1 + Piu) *ᵥ X) - (1 - Pir) *ᵥ tMul w Ystar) -
            (Tr *ᵥ tMul w (Pibu *ᵥ X) + Pibr *ᵥ tMul w Ystar)
        = Tr *ᵥ (tMul w ((1 + Piu) *ᵥ X) - tMul w (Pibu *ᵥ X)) -
            ((1 - Pir) *ᵥ tMul w Ystar + Pibr *ᵥ tMul w Ystar) := by
          rw [Matrix.mulVec_sub]; abel
      _ = Tr *ᵥ tMul w Zstar - (1 - Er) *ᵥ tMul w Ystar := by
          rw [← tMul_sub, show (1 + Piu) *ᵥ X - Pibu *ᵥ X = Zstar by
              change (1 + Piu) *ᵥ X - Pibu *ᵥ X = (1 + (Piu - Pibu)) *ᵥ X
              simp only [Matrix.add_mulVec, Matrix.sub_mulVec]; abel,
            show (1 - Pir) *ᵥ tMul w Ystar + Pibr *ᵥ tMul w Ystar = (1 - Er) *ᵥ tMul w Ystar by
              change (1 - Pir) *ᵥ tMul w Ystar + Pibr *ᵥ tMul w Ystar =
                (1 - (Pir - Pibr)) *ᵥ tMul w Ystar
              simp only [Matrix.sub_mulVec, Matrix.one_mulVec]; abel]
  have hpinned : pinnedMatrix N d m u v r γ F G' =
      -(mulMat (tMul U Ub) * (Tr * mulMat Zstar - (1 - Er) * mulMat Ystar) * mulMat X) := by
    refine matrix_eq_of_mulVec_single fun j => ?_
    rw [show (pinnedMatrix N d m u v r γ F G' *ᵥ Pi.single j 1) =
        (fun ℓ : Fin m => pinnedMatrix N d m u v r γ F G' ℓ j) from by
      funext ℓ
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
      · rw [Pi.single_eq_same, mul_one]
      · intro a _ ha; rw [Pi.single_eq_of_ne ha, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ j) hmem, lem_mixed hprof hall hchoice j]
    change -tMul (tMul U Ub)
      ((Tr *ᵥ tMul (tShift j.val X) ((1 + Piu) *ᵥ X) -
          (1 - Pir) *ᵥ tMul (tShift j.val X) Ystar) -
        (Tbr *ᵥ tMul (tShift j.val X) (Pibu *ᵥ X) +
          Pibr *ᵥ tMul (tShift j.val X) (Tbu *ᵥ X)) +
        tMul (tShift j.val X) ((Tu - Tbu) *ᵥ X)) = _
    rw [show (Tr *ᵥ tMul (tShift j.val X) ((1 + Piu) *ᵥ X) -
            (1 - Pir) *ᵥ tMul (tShift j.val X) Ystar) -
          (Tbr *ᵥ tMul (tShift j.val X) (Pibu *ᵥ X) +
            Pibr *ᵥ tMul (tShift j.val X) (Tbu *ᵥ X)) +
          tMul (tShift j.val X) ((Tu - Tbu) *ᵥ X) =
        Tr *ᵥ tMul (tShift j.val X) Zstar - (1 - Er) *ᵥ tMul (tShift j.val X) Ystar from by
      rcases hchoice.2.2.2.2.2 with hu_neut | hu_act
      · have hh : tMul (tShift j.val X) ((Tu - Tbu) *ᵥ X) = 0 := by
          rw [hT_u hu_neut, sub_self, Matrix.zero_mulVec, htMul0]
        rw [hh, add_zero]
        exact hslice hu_neut (tShift j.val X)
      · obtain ⟨hCu1, hCbu0⟩ := hMask_a hu_act
        have hIdem : ∀ C : Fin m → GridRing,
            (C = (fun _ => 1) ∨ C = (fun _ => 0)) → ∀ ℓ, C ℓ * C ℓ = C ℓ := fun C hC ℓ => by
          rcases hC with rfl | rfl <;> simp
        have hPibu0 : Pibu = 0 := by
          change projPi Ub Vb Cbu = 0
          rw [projPi_eq_diagonal_of_const Ub Vb Cbu (hIdem Cbu (Or.inr hCbu0))
            (fun _ _ => by rw [hCbu0]), hCbu0, Matrix.diagonal_zero]
        have hTu0 : Tu = 0 :=
          matT_eq_zero_of_const U V R Cu (hIdem Cu (Or.inl hCu1)) (fun _ _ => by rw [hCu1])
        have hTbu0 : Tbu = 0 :=
          matT_eq_zero_of_const Ub Vb R Cbu (hIdem Cbu (Or.inr hCbu0)) (fun _ _ => by rw [hCbu0])
        have hY0 : Ystar = 0 := by
          change Tu *ᵥ X = 0
          rw [hTu0, Matrix.zero_mulVec]
        have hZ : (1 + Piu) *ᵥ X = Zstar := by
          change _ = (1 + (Piu - Pibu)) *ᵥ X
          rw [hPibu0, sub_zero]
        simp only [hTu0, hTbu0, hY0, Matrix.zero_mulVec, sub_self, htMul0, Matrix.mulVec_zero,
          sub_zero, hPibu0, add_zero, hZ],
      show tMul (tShift j.val X) Zstar = (mulMat Zstar * mulMat X) *ᵥ Pi.single j 1
        from by rw [tMul_comm, ← mulMat_mulVec, tShift_eq_mulMat_single, Matrix.mulVec_mulVec],
      show tMul (tShift j.val X) Ystar = (mulMat Ystar * mulMat X) *ᵥ Pi.single j 1 from by
        rw [tMul_comm, ← mulMat_mulVec, tShift_eq_mulMat_single, Matrix.mulVec_mulVec]]
    rw [← mulMat_mulVec (tMul U Ub)]
    simp only [Matrix.mulVec_mulVec, ← Matrix.sub_mulVec, Matrix.neg_mulVec,
      Matrix.mul_assoc, Matrix.sub_mul]
  have hZ0 : ∀ hm' : 0 < m, Zstar ⟨0, hm'⟩ = ((1 + |γ (u : ZMod d)| : ℤ) : GridRing) ∧
      invZ0 * Zstar ⟨0, hm'⟩ = 1 := fun hm' => by
    have hlow : IsLowerTri (1 + Eu) := isLowerTri_add isLowerTri_one
      (isLowerTri_sub (isLowerTri_projPi _ _ _) (isLowerTri_projPi _ _ _))
    let z : Fin m := ⟨0, hm'⟩
    have hX0 : X z = 1 := tInv_zero hm' (sampleH m) 1
    have hm_dot : Zstar z = (1 + Eu) z z * X z := by
      change ((1 + Eu) *ᵥ X) z = _
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single z]
      · intro a _ ha
        rw [hlow z a (Nat.pos_of_ne_zero fun h => ha (Fin.ext h)), zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hdiag (i : Fin m) : (1 + Eu) i i = 1 + Cu i - Cbu i := by
      change ((1 : Matrix (Fin m) (Fin m) GridRing) + (projPi U V Cu - projPi Ub Vb Cbu)) i i = _
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, ite_true, projPi_diag]
      abel
    have hz_int : Zstar z = ((1 + |γ (u : ZMod d)| : ℤ) : GridRing) := by
      rw [hm_dot, hdiag, hX0, mul_one]
      rcases hchoice.2.2.2.2.2 with hn | ha
      · have hc : Cbu = Cu := by
          obtain ⟨h₁, h₂⟩ := colMask_orient_neutral hprof hchoice.2.2.2.2.1 hu0 hud hn
          exact h₂.trans h₁.symm
        rw [hc, hn, abs_zero, add_zero, Int.cast_one, add_sub_cancel_right]
      · obtain ⟨hc, hcb⟩ := hMask_a ha
        have hγu_abs : |γ (u : ZMod d)| = 1 := by
          rw [ha]
          rcases hprof.γ_vals (v : ZMod d) with h | h | h
          · simp [h]
          · exact absurd h hchoice.2.2.2.2.1
          · simp [h]
        rw [hc, hcb, hγu_abs]
        norm_num
    refine ⟨hz_int, ?_⟩
    have hq : (1 + (↑|γ (u : ZMod d)| : ℚ)) ≠ 0 := by positivity
    change C ((1 + (↑|γ (u : ZMod d)| : ℚ))⁻¹) * Zstar z = 1
    rw [hz_int, ← map_intCast (MvPolynomial.C : ℚ →+* GridRing) (1 + |γ (u : ZMod d)|),
      Int.cast_add, Int.cast_one, ← map_mul, inv_mul_cancel₀ hq, map_one]
  have hinv_UUb_l := mulMat_tInv_mul (tMul U Ub) 1 (fun hm' => by
    rw [tMul_zero_apply hm']
    change 1 * (sampleU m P ⟨0, hm'⟩ * sampleU m Pb ⟨0, hm'⟩) = 1
    rw [sampleU_zero P hm', sampleU_zero Pb hm', mul_one, mul_one])
  have hinv_X_r : mulMat X * mulMat (sampleH m) = 1 := by
    rw [mulMat_mul, sampleX_mul_sampleH, mulMat_one]
  have hinv_Z_r := mulMat_mul_tInv Zstar invZ0 (fun hm' => (hZ0 hm').2)
  have hdiv : (∀ ℓ j : Fin m, pinnedMatrix N d m u v r γ F G' ℓ j = 0) ↔
      Tr = (1 - Er) * mulMat (tMul Ystar (tInv Zstar invZ0)) := by
    rw [show (∀ ℓ j : Fin m, pinnedMatrix N d m u v r γ F G' ℓ j = 0) ↔
        pinnedMatrix N d m u v r γ F G' = 0 from
      ⟨fun h => Matrix.ext h, fun h ℓ j => by rw [h]; rfl⟩, hpinned]
    refine ⟨fun h0 => ?_, fun hTr => by
      rw [hTr, Matrix.mul_assoc (1 - Er), mulMat_mul, tMul_assoc,
        tInv_tMul Zstar invZ0 (fun hm' => (hZ0 hm').2), tMul_one, sub_self,
        Matrix.mul_zero, Matrix.zero_mul, neg_zero]⟩
    have hmul := congrArg (fun A => mulMat (tInv (tMul U Ub) 1) * A * mulMat (sampleH m))
      (show mulMat (tMul U Ub) * (Tr * mulMat Zstar - (1 - Er) * mulMat Ystar) * mulMat X = 0
        from by simpa using congrArg Neg.neg h0)
    simp only [Matrix.mul_zero, Matrix.zero_mul] at hmul
    have hR := congrArg (· * mulMat (tInv Zstar invZ0)) (sub_eq_zero.mp (by
      calc Tr * mulMat Zstar - (1 - Er) * mulMat Ystar
          = (mulMat (tInv (tMul U Ub) 1) * mulMat (tMul U Ub)) *
              (Tr * mulMat Zstar - (1 - Er) * mulMat Ystar) * (mulMat X * mulMat (sampleH m)) := by
            rw [hinv_UUb_l, hinv_X_r, Matrix.one_mul, Matrix.mul_one]
        _ = _ := by simpa only [Matrix.mul_assoc] using hmul))
    rwa [Matrix.mul_assoc Tr, hinv_Z_r, Matrix.mul_one, Matrix.mul_assoc (1 - Er), mulMat_mul] at hR
  have hentry : (∀ k j, j + k < m → EntryEq N d u v r k j F G') ↔
      pinnedMatrix N d m u v r γ F G' = 0 := by
    constructor
    · intro h
      ext ℓ j : 1
      by_cases hle : j.val ≤ ℓ.val
      · have hjk : j.val + (ℓ.val - j.val) < m := by omega
        have hrow : (⟨j.val + (ℓ.val - j.val), hjk⟩ : Fin m) = ℓ :=
          Fin.ext (Nat.add_sub_of_le hle)
        have hz := (pinnedMatrix_eq_zero_iff hprof.N_eq hprof.hF hprof.hG' hchoice hjk).2
          (h (ℓ.val - j.val) j.val hjk)
        rwa [hrow] at hz
      · exact pinnedMatrix_isLowerTri hprof.N_eq hprof.hF hprof.hG' hchoice ℓ j (by omega)
    · intro h0 k j hjk
      apply (pinnedMatrix_eq_zero_iff hprof.N_eq hprof.hF hprof.hG' hchoice hjk).1
      rw [h0]
      rfl
  refine ⟨hslice, hpinned, hZ0, hdiv, hentry, fun h0 => ?_⟩
  have hTr_eq := hdiv.mp (fun ℓ j => by rw [h0]; rfl)
  have hR0 : ∀ hm' : 0 < m, R ⟨0, hm'⟩ = 1 := fun hm' => sampleR_zero P Q hm'
  have hMinv_M := mulMat_tInv_mul R 1 (fun hm' => by rw [hR0 hm', mul_one])
  have hM_Minv := mulMat_mul_tInv R 1 (fun hm' => by rw [hR0 hm', mul_one])
  have hTr_Dr : Tr = M * Dr := matT_eq_mul_matD U V R Cr hR0
  have hcomm_Tr : comm Tr M = 0 := by
    rcases hchoice.2.2.2.2.2 with hu_neut | hu_act
    · have hE : comm Er M = 0 :=
        (lem_responses_oriented hprof hall (hpaired hu_neut) hchoice.2.2.2.2.1 hr0 hrd).2.2
      have h1ErM : (1 - Er) * M = M * (1 - Er) := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, sub_eq_zero.mp hE]
      change Tr * M - M * Tr = 0
      rw [hTr_eq, Matrix.mul_assoc (1 - Er), mulMat_comm _ R, ← Matrix.mul_assoc (1 - Er),
        h1ErM, Matrix.mul_assoc, sub_self]
    · obtain ⟨hCu1, _⟩ := hMask_a hu_act
      have hTu0 : Tu = 0 := matT_eq_zero_of_const U V R Cu (fun _ => by rw [hCu1]; simp)
        (fun _ _ => by rw [hCu1])
      have hY0 : Ystar = 0 := by
        change Tu *ᵥ X = 0
        rw [hTu0, Matrix.zero_mulVec]
      have hzero : Tr = 0 := by
        rw [hTr_eq, hY0, tMul_comm, htMul0, mulMat_zero, Matrix.mul_zero]
      simp [comm, hzero]
  have hcomm_Dr : comm Dr M = 0 := by
    change Dr * M - M * Dr = 0
    have hDr : Dr = mulMat (tInv R 1) * Tr := by
      rw [hTr_Dr, ← Matrix.mul_assoc, hMinv_M, Matrix.one_mul]
    rw [hDr, Matrix.mul_assoc (mulMat (tInv R 1)) Tr M, sub_eq_zero.mp hcomm_Tr,
      ← Matrix.mul_assoc (mulMat (tInv R 1)) M Tr, hMinv_M, Matrix.one_mul,
      ← Matrix.mul_assoc M (mulMat (tInv R 1)) Tr, hM_Minv, Matrix.one_mul, sub_self]
  have hDr_sq : Dr * Dr = 0 := by
    set P₀ := Pir; set Minv := mulMat (tInv R 1)
    have hP2 : P₀ * P₀ = P₀ := projPi_mul_projPi U V Cr
      (fun ℓ => by unfold Cr colMask; split_ifs <;> simp)
    have hDM : Dr * M = M * Dr := sub_eq_zero.mp hcomm_Dr
    have hconj : ∀ A : Matrix (Fin m) (Fin m) GridRing, A * A = A →
        (Minv * A * M) * (Minv * A * M) = Minv * A * M := fun A hA => by
      calc (Minv * A * M) * (Minv * A * M) = Minv * A * (M * Minv) * A * M := by
            simp only [Matrix.mul_assoc]
        _ = Minv * (A * A) * M := by rw [hM_Minv, Matrix.mul_one, Matrix.mul_assoc Minv A A]
        _ = Minv * A * M := by rw [hA]
    have hconj1 : Minv * P₀ * M = P₀ + Dr := by
      have hdef : Dr = Minv * P₀ * M - P₀ := rfl; rw [hdef]; abel
    have hconjD : Minv * Dr * M = Dr := by
      rw [Matrix.mul_assoc Minv, hDM, ← Matrix.mul_assoc, hMinv_M, Matrix.one_mul]
    have hPD2 : (P₀ + Dr) * (P₀ + Dr) = P₀ + Dr := by rw [← hconj1]; exact hconj P₀ hP2
    have hP2D2 : (P₀ + (Dr + Dr)) * (P₀ + (Dr + Dr)) = P₀ + (Dr + Dr) := by
      rw [show P₀ + (Dr + Dr) = Minv * (P₀ + Dr) * M from by
        rw [Matrix.mul_add, Matrix.add_mul, hconj1, hconjD]; abel]; exact hconj (P₀ + Dr) hPD2
    have hlin : P₀ * Dr + Dr * P₀ + Dr * Dr = Dr := by
      apply add_left_cancel (a := P₀)
      calc
        _ = (P₀ + Dr) * (P₀ + Dr) := by
          simp only [Matrix.add_mul, Matrix.mul_add, hP2]
          abel
        _ = _ := hPD2
    have h2DD : Dr * Dr + Dr * Dr = 0 := by
      have hsecond : (P₀ * Dr + Dr * P₀ + Dr * Dr) + (P₀ * Dr + Dr * P₀ + Dr * Dr) +
          (Dr * Dr + Dr * Dr) = Dr + Dr := by
        apply add_left_cancel (a := P₀)
        calc
          _ = (P₀ + (Dr + Dr)) * (P₀ + (Dr + Dr)) := by
            simp only [Matrix.add_mul, Matrix.mul_add, hP2]
            abel
          _ = _ := hP2D2
      rw [hlin] at hsecond
      exact add_left_cancel (hsecond.trans (add_zero _).symm)
    ext ℓ j : 1
    have hentry : (2 : GridRing) * (Dr * Dr) ℓ j = 0 := by
      rw [two_mul]
      exact congrArg (fun A : Matrix (Fin m) (Fin m) GridRing => A ℓ j) h2DD
    exact (mul_eq_zero.mp hentry).resolve_left (by norm_num)
  exact ⟨hcomm_Tr, hcomm_Dr, hDr_sq, by
    calc Tr * Tr = (M * Dr) * (M * Dr) := by rw [hTr_Dr]
      _ = M * (Dr * M) * Dr := by simp only [Matrix.mul_assoc]
      _ = M * M * (Dr * Dr) := by
        rw [sub_eq_zero.mp hcomm_Dr]
        simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hDr_sq, Matrix.mul_zero]⟩

/-! ### `lem:rank-windows` and `thm:local` (One-target test) -/

/-- Reflection carries preservation on an overlap to the mirror of a neutral column. -/
theorem preservesCol_mirror_iff {N d m p r a : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (hr0 : 0 < r) (hrd : r < d)
    (hγr : γ (r : ZMod d) = 0) :
    PreservesCol d m F r a ↔ PreservesCol d m F (d - r) a := by
  have hbit (j : ℕ) (hj : j < m) :
      colBit d F r j = colBit d F (d - r) (m - 1 - j) := by
    have h := hprof.colBit_rev hr0 hrd hj
    rw [hγr, sub_eq_zero] at h
    exact h
  have hdelta (j : ℕ) (hj : j + a < m) :
      colDelta d F (d - r) j a = -colDelta d F r (m - 1 - (j + a)) a := by
    unfold colDelta
    rw [show m - 1 - (j + a) + a = m - 1 - j by omega,
      hbit (m - 1 - j) (by omega), hbit (m - 1 - (j + a)) (by omega),
      show m - 1 - (m - 1 - j) = j by omega,
      show m - 1 - (m - 1 - (j + a)) = j + a by omega]
    abel
  constructor
  · intro h j hj
    rw [hdelta j hj, h _ (by omega), neg_zero]
  · intro h j hj
    have h' := h (m - 1 - (j + a)) (by omega)
    rw [hdelta _ (by omega), show m - 1 - (m - 1 - (j + a) + a) = j by omega,
      neg_eq_zero] at h'
    exact h'

private theorem vanishesBelow_one_comm_diag_lt {m : ℕ} {A : Type*} [CommRing A]
    (C : Fin m → A) (R : Trunc m A) : VanishesBelow (comm (Matrix.diagonal C) (mulMat R)) 1 := by
  intro a b hab; rw [diag_comm_mulMat]; by_cases hba : b.val ≤ a.val
  · rw [dite_eq_left hba]; have : a = b := Fin.ext (by omega); subst this; simp
  · rw [dite_eq_right hba]

private theorem colDelta_eq_cast_colMask {d m : ℕ} (F : Finset ℕ) (r j k : ℕ) (hjk : j + k < m) :
    ((colDelta d F r j k : ℤ) : GridRing) =
      colMask d m F r ⟨j + k, hjk⟩ - colMask d m F r ⟨j, by omega⟩ := by
  unfold colDelta colBit cutBit colMask; push_cast; split_ifs <;> norm_num

private theorem comm_colMask_entry {d m : ℕ} (F : Finset ℕ) (r : ℕ) (R : Trunc m GridRing)
    (j a : ℕ) (hja : j + a < m) :
    comm (Matrix.diagonal (colMask d m F r)) (mulMat R) ⟨j + a, hja⟩ ⟨j, by omega⟩ =
      R ⟨a, by omega⟩ * (colDelta d F r j a : GridRing) := by
  rw [diag_comm_mulMat_diag _ R hja, colDelta_eq_cast_colMask F r j a hja]

/-- `lem:rank-windows`: if `T_r = 0` or its first nonzero subdiagonal `k` is constant, then
`D_r^2 = T_r^2 = 0`; for `s = lowerTriRank T_r` (with the first `s` columns of `T_r` linearly
independent and the remaining `m - s` columns zero), `2 * s ≤ m`, every supported displacement
`< m - s` preserves column `r`, and when `0 < s`, `m - s` is supported and both columns `r` and
`d - r` have opposite constant end blocks of length `s`. -/
theorem lem_rank_windows {N d m p r : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (_hall : AllGridEq N d F G')
    (hr0 : 0 < r) (hrd : r < d) (hγr : γ (r : ZMod d) = 0)
    (hdiag :
      let P := sampleCuts d m F; let Q := sampleCuts d m G'
      let U := sampleU m P; let V := sampleV m P; let R := sampleR m P Q
      let Cr := colMask d m F r; let Tr := matT U V R Cr
      Tr = 0 ∨ ∃ k : ℕ, VanishesBelow Tr k ∧
        (∃ j : ℕ, ∃ hjk : j + k < m, Tr ⟨j + k, hjk⟩ ⟨j, by omega⟩ ≠ 0) ∧
        (∀ j₁ j₂ : ℕ, ∀ h₁ : j₁ + k < m, ∀ h₂ : j₂ + k < m,
          Tr ⟨j₁ + k, h₁⟩ ⟨j₁, by omega⟩ = Tr ⟨j₂ + k, h₂⟩ ⟨j₂, by omega⟩)) :
    let P := sampleCuts d m F; let Q := sampleCuts d m G'
    let U := sampleU m P; let V := sampleV m P; let R := sampleR m P Q
    let Cr := colMask d m F r; let Tr := matT U V R Cr; let Dr := matD U V R Cr
    let s := lowerTriRank Tr
    Dr * Dr = 0 ∧ Tr * Tr = 0 ∧ s ≤ m ∧ (Tr = 0 → s = 0) ∧
      (∀ k, VanishesBelow Tr k →
        (∃ j : ℕ, ∃ hjk : j + k < m, Tr ⟨j + k, hjk⟩ ⟨j, by omega⟩ ≠ 0) → s = m - k) ∧
      LinearIndependent GridRing (fun j : Fin s => fun i : Fin m =>
        Tr i ⟨j.val, j.isLt.trans_le (lowerTriRank_le Tr)⟩) ∧
      (∀ j : Fin m, s ≤ j.val → ∀ i : Fin m, Tr i j = 0) ∧ 2 * s ≤ m ∧
      (∀ a, a < m - s → IsSupported m P Q a → PreservesCol d m F r a) ∧
      (0 < s → IsSupported m P Q (m - s) ∧
        (∃ c₀ : ℤ, (c₀ = 0 ∨ c₀ = 1) ∧ (∀ j < s, colBit d F r j = c₀) ∧
          (∀ j, m - s ≤ j → j < m → colBit d F r j = 1 - c₀)) ∧
        (∃ c₁ : ℤ, (c₁ = 0 ∨ c₁ = 1) ∧ (∀ j < s, colBit d F (d - r) j = c₁) ∧
          (∀ j, m - s ≤ j → j < m → colBit d F (d - r) j = 1 - c₁))) := by
  intro P Q U V R Cr Tr Dr s
  have hm : 0 < m := by have := hprof.three_m; omega
  have hU0 : ∀ hm' : 0 < m, U ⟨0, hm'⟩ = 1 := fun hm' => sampleU_zero P hm'
  have hV0 : ∀ hm' : 0 < m, V ⟨0, hm'⟩ = 1 := fun hm' => sampleV_zero P hm'
  have hR0 : ∀ hm' : 0 < m, R ⟨0, hm'⟩ = 1 := fun hm' => sampleR_zero P Q hm'
  have hIdem : ∀ ℓ : Fin m, Cr ℓ * Cr ℓ = Cr ℓ := fun ℓ => by unfold Cr colMask; split_ifs <;> simp
  set K := comm (Matrix.diagonal Cr) (mulMat R)
  have hK_eq : K = matL U V Cr * Tr * coordN U V Cr :=
    (matL_mul_matT_mul_coordN U V R Cr hU0 hV0 hIdem).symm
  have hDr_eq : Dr = mulMat (tInv R 1) * Tr := by
    have hTr : Tr = mulMat R * Dr := matT_eq_mul_matD U V R Cr hR0
    have hinvR := mulMat_tInv_mul R 1 (fun hm' => by rw [hR0 hm', mul_one])
    rw [hTr, ← Matrix.mul_assoc, hinvR, Matrix.one_mul]
  have hK_at (j a : ℕ) (hja : j + a < m) :
      K ⟨j + a, hja⟩ ⟨j, by omega⟩ = R ⟨a, by omega⟩ * (colDelta d F r j a : GridRing) :=
    comm_colMask_entry F r R j a hja
  have hpres (a : ℕ) (hzero : ∀ j, ∀ hja : j + a < m, K ⟨j + a, hja⟩ ⟨j, by omega⟩ = 0)
      (ha : IsSupported m P Q a) : PreservesCol d m F r a := by
    obtain ⟨_, _, hRa⟩ := ha
    intro j hja
    have h := (hK_at j a hja).symm.trans (hzero j hja)
    have hδ : (colDelta d F r j a : GridRing) = 0 := (mul_eq_zero.mp h).resolve_left hRa
    exact_mod_cast hδ
  change Tr = 0 ∨ ∃ k : ℕ, VanishesBelow Tr k ∧
    (∃ j : ℕ, ∃ hjk : j + k < m, Tr ⟨j + k, hjk⟩ ⟨j, by omega⟩ ≠ 0) ∧
    (∀ j₁ j₂ : ℕ, ∀ h₁ : j₁ + k < m, ∀ h₂ : j₂ + k < m,
      Tr ⟨j₁ + k, h₁⟩ ⟨j₁, by omega⟩ = Tr ⟨j₂ + k, h₂⟩ ⟨j₂, by omega⟩) at hdiag
  rcases hdiag with hTr0 | ⟨k, hVan, hne, hconst⟩
  · have hs0 : s = 0 := by change lowerTriRank Tr = 0; rw [hTr0]; exact lowerTriRank_zero
    have hDr0 : Dr = 0 := by rw [hDr_eq, hTr0, Matrix.mul_zero]
    have hK0 : K = 0 := by rw [hK_eq, hTr0, Matrix.mul_zero, Matrix.zero_mul]
    refine ⟨by rw [hDr0, Matrix.mul_zero], by rw [hTr0, Matrix.mul_zero], by omega,
      fun _ => hs0, fun _ _ ⟨_, _, hne'⟩ => absurd (by rw [hTr0]; rfl) hne', by
        rw [Fintype.linearIndependent_iff]; intro _ _ j
        exact Fin.elim0 (Fin.cast (by omega : s = 0) j),
      fun j _ i => by rw [hTr0]; rfl, by omega,
      fun a _ => hpres a (fun j hja => by rw [hK0]; rfl),
      fun hlt => absurd hlt (by omega)⟩
  · have hTr_ne0 : Tr ≠ 0 := by intro h0; obtain ⟨j, _, hne'⟩ := hne; apply hne'; rw [h0]; rfl
    have hs_eq : s = m - k := lowerTriRank_eq_sub hVan hne
    have hK_van : VanishesBelow K k := by
      rw [hK_eq]; exact vanishesBelow_mul_right_lower
        (vanishesBelow_mul_left_lower (isUnitri_matL U V Cr hU0 hV0).1 hVan)
        (isUnitri_coordN U V Cr).1
    have hTr_van1 : VanishesBelow Tr 1 :=
      matT_vanishesBelow_of_comm U V R Cr hU0 hV0 hIdem (vanishesBelow_one_comm_diag_lt Cr R)
    have hk_pos : 0 < k := by
      by_contra hk0; obtain ⟨j, hjk, hne'⟩ := hne
      exact hne' (hTr_van1 ⟨j + k, hjk⟩ ⟨j, by omega⟩ (by dsimp only; omega))
    have hk_lt : k < m := by obtain ⟨j, hjk, _⟩ := hne; omega
    set c : GridRing := Tr ⟨0 + k, by omega⟩ ⟨0, hm⟩
    have hc_eq : ∀ j : ℕ, ∀ hjk : j + k < m, Tr ⟨j + k, hjk⟩ ⟨j, by omega⟩ = c :=
      fun j hjk => hconst j 0 hjk (by omega)
    have hc_ne : c ≠ 0 := by obtain ⟨j, hjk, hne'⟩ := hne; rwa [hc_eq j hjk] at hne'
    have hdiag_K (j : ℕ) (hjk : j + k < m) : R ⟨k, hk_lt⟩ * (colDelta d F r j k : GridRing) = c :=
      calc
        _ = K ⟨j + k, hjk⟩ ⟨j, by omega⟩ := (hK_at j k hjk).symm
        _ = Tr ⟨j + k, hjk⟩ ⟨j, by omega⟩ :=
          (matT_leadingDiag_of_comm U V R Cr hU0 hV0 hIdem hK_van rfl).symm
        _ = c := hc_eq j hjk
    have hRk_ne : R ⟨k, hk_lt⟩ ≠ 0 := fun h0 => by
      have h := hdiag_K 0 (by omega); rw [h0, zero_mul] at h; exact hc_ne h.symm
    have hdel_const (j : ℕ) (hjk : j + k < m) : colDelta d F r j k = colDelta d F r 0 k := by
      have hδ : (colDelta d F r j k : GridRing) = (colDelta d F r 0 k : GridRing) :=
        mul_left_cancel₀ hRk_ne ((hdiag_K j hjk).trans (hdiag_K 0 (by omega)).symm)
      exact_mod_cast hδ
    have hdel0_ne : colDelta d F r 0 k ≠ 0 := fun h0 => by
      have h := hdiag_K 0 (by omega); rw [h0, Int.cast_zero, mul_zero] at h; exact hc_ne h.symm
    have hdiff (j : ℕ) (hj : j + k < m) :
        colBit d F r (j + k) - colBit d F r j = colBit d F r k - colBit d F r 0 := by
      simpa only [colDelta, Nat.zero_add] using hdel_const j hj
    have hd0 : colBit d F r k - colBit d F r 0 ≠ 0 := by
      simpa only [colDelta, Nat.zero_add] using hdel0_ne
    have hbit (j : ℕ) : colBit d F r j = 0 ∨ colBit d F r j = 1 :=
      cutBit_eq_zero_or_one F (r + d * j)
    have hm_le_2k : m ≤ 2 * k := by
      by_contra hlt
      have := hdiff k (by omega)
      have := hbit 0
      have := hbit k
      have := hbit (k + k)
      omega
    have hli : LinearIndependent GridRing
        (fun j : Fin s => fun i : Fin m => Tr i ⟨j.val, j.isLt.trans_le (lowerTriRank_le Tr)⟩) := by
      have hpivot (j : Fin (m - k)) : Tr ⟨j.val + k, by omega⟩ ⟨j.val, by omega⟩ ≠ 0 := by
        rw [hc_eq j.val (by omega)]
        exact hc_ne
      exact (linearIndependent_columns_of_leadingDiag hVan hpivot).comp
        (finCongr hs_eq) (finCongr hs_eq).injective
    refine ⟨mul_self_eq_zero_of_vanishesBelow
        (by rw [hDr_eq]; exact vanishesBelow_mul_left_lower (isLowerTri_mulMat _) hVan) hm_le_2k,
      mul_self_eq_zero_of_vanishesBelow hVan hm_le_2k, by omega, fun h0 => absurd h0 hTr_ne0,
      fun _ hVan' hne' => lowerTriRank_eq_sub hVan' hne', hli,
      fun j hj i => hVan i j (by omega), by omega,
      fun a ha => hpres a (fun j hja => hK_van ⟨j + a, hja⟩ ⟨j, by omega⟩
        (by dsimp only; omega)), fun _ => ?_⟩
    have hms_k : m - s = k := by omega
    let c₀ := colBit d F r 0
    have hbits_r_first (j : ℕ) (hj : j < s) : colBit d F r j = c₀ := by
      change colBit d F r j = colBit d F r 0
      have := hdiff j (by omega)
      have := hbit j
      have := hbit (j + k)
      have := hbit k
      have := hbit 0
      omega
    have hbits_r_last (j : ℕ) (hjs : m - s ≤ j) (hjm : j < m) :
        colBit d F r j = 1 - c₀ := by
      change colBit d F r j = 1 - colBit d F r 0
      have hdel := hdiff (j - k) (by omega)
      rw [Nat.sub_add_cancel (by omega : k ≤ j)] at hdel
      have := hbit (j - k)
      have := hbit j
      have := hbit k
      have := hbit 0
      omega
    have hmir : ∀ ℓ < m, colBit d F (d - r) (m - 1 - ℓ) = colBit d F r ℓ := fun ℓ hℓ => by
      have hr := hprof.colBit_rev hr0 hrd hℓ; rw [hγr, sub_eq_zero] at hr; exact hr.symm
    refine ⟨by rw [hms_k]; exact ⟨hk_lt, hk_pos, hRk_ne⟩,
      ⟨c₀, hbit 0, hbits_r_first, hbits_r_last⟩,
      ⟨1 - c₀, ?_, ?_, ?_⟩⟩
    · change 1 - colBit d F r 0 = 0 ∨ 1 - colBit d F r 0 = 1
      have := hbit 0
      omega
    · intro j hj
      have hℓ : m - 1 - j < m := by omega
      have hh := hmir (m - 1 - j) hℓ
      rw [show m - 1 - (m - 1 - j) = j by omega] at hh
      exact hh.trans (hbits_r_last _ (by omega) hℓ)
    · intro j hjs hjm
      have hℓ : m - 1 - j < m := by omega
      have hh := hmir (m - 1 - j) hℓ
      rw [show m - 1 - (m - 1 - j) = j by omega] at hh
      rw [hh, hbits_r_first _ (by omega)]
      abel

/-- For `m ≥ 3`, testing a minimizing and maximizing start for each `1 ≤ k ≤ m - 2` tests
at most `2 * m - 4` entries. -/
theorem testedEntries_card_le {m : ℕ} (hm : 3 ≤ m) (jMin jMax : ℕ → ℕ) :
    ((Finset.Icc 1 (m - 2)).biUnion fun k =>
      ({(k, jMin k), (k, jMax k)} : Finset (ℕ × ℕ))).card ≤ 2 * m - 4 := by
  calc
    _ ≤ ∑ k ∈ Finset.Icc 1 (m - 2), ({(k, jMin k), (k, jMax k)} : Finset (ℕ × ℕ)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ Finset.Icc 1 (m - 2), 2 := Finset.sum_le_sum fun k _ => by
      exact (Finset.card_insert_le (k, jMin k) {(k, jMax k)}).trans (by simp)
    _ = 2 * m - 4 := by
      rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
      omega

/-- `thm:local` (One-target test): under `ProfileData`, `AllGridEq`, `IsTripleChoice d γ u v r`
with neutral target `r`, and `PairedEq` when `u` is neutral, if `EntryEq` holds at a minimizing
and maximizing start `jMin k, jMax k < m - k` of `colDelta d F r · k` for each `1 ≤ k ≤ m - 2`,
then `D_r^2 = T_r^2 = 0` and all rank and end-block conclusions of `lem_rank_windows` hold for `r`
and its mirror `d - r`. -/
theorem thm_local {N d m p u v r : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (hall : AllGridEq N d F G')
    (hchoice : IsTripleChoice d γ u v r) (hγr : γ (r : ZMod d) = 0)
    (hpaired : γ (u : ZMod d) = 0 → PairedEq N d m F G') (jMin jMax : ℕ → ℕ)
    (_hjMin_lt : ∀ k, 1 ≤ k → k ≤ m - 2 → jMin k < m - k)
    (_hjMax_lt : ∀ k, 1 ≤ k → k ≤ m - 2 → jMax k < m - k)
    (hminmax : ∀ k, 1 ≤ k → k ≤ m - 2 → ∀ j, j < m - k →
      colDelta d F r (jMin k) k ≤ colDelta d F r j k ∧
      colDelta d F r j k ≤ colDelta d F r (jMax k) k)
    (hEntryMin : ∀ k, 1 ≤ k → k ≤ m - 2 → EntryEq N d u v r k (jMin k) F G')
    (hEntryMax : ∀ k, 1 ≤ k → k ≤ m - 2 → EntryEq N d u v r k (jMax k) F G') :
    let P := sampleCuts d m F; let Q := sampleCuts d m G'
    let U := sampleU m P; let V := sampleV m P; let R := sampleR m P Q
    let Cr := colMask d m F r; let Tr := matT U V R Cr; let Dr := matD U V R Cr
    let s := lowerTriRank Tr
    Dr * Dr = 0 ∧ Tr * Tr = 0 ∧ s ≤ m ∧ (Tr = 0 → s = 0) ∧
      (∀ k, VanishesBelow Tr k →
        (∃ j : ℕ, ∃ hjk : j + k < m, Tr ⟨j + k, hjk⟩ ⟨j, by omega⟩ ≠ 0) → s = m - k) ∧
      LinearIndependent GridRing (fun j : Fin s => fun i : Fin m =>
        Tr i ⟨j.val, j.isLt.trans_le (lowerTriRank_le Tr)⟩) ∧
      (∀ j : Fin m, s ≤ j.val → ∀ i : Fin m, Tr i j = 0) ∧ 2 * s ≤ m ∧
      (∀ a, a < m - s → IsSupported m P Q a → PreservesCol d m F r a) ∧
      (0 < s → IsSupported m P Q (m - s) ∧
        (∃ c₀ : ℤ, (c₀ = 0 ∨ c₀ = 1) ∧ (∀ j < s, colBit d F r j = c₀) ∧
          (∀ j, m - s ≤ j → j < m → colBit d F r j = 1 - c₀)) ∧
        (∃ c₁ : ℤ, (c₁ = 0 ∨ c₁ = 1) ∧ (∀ j < s, colBit d F (d - r) j = c₁) ∧
          (∀ j, m - s ≤ j → j < m → colBit d F (d - r) j = 1 - c₁))) := by
  intro P Q U V R Cr Tr Dr s
  have hm : 0 < m := by have := hprof.three_m; omega
  have hu0 : 0 < u := hchoice.1
  have hv0 : 0 < v := hchoice.2.1
  have huv : u + v = r := hchoice.2.2.1
  have hrd : r < d := hchoice.2.2.2.1
  have hr0 : 0 < r := by omega
  refine lem_rank_windows hprof hall hr0 hrd hγr ?_
  change Tr = 0 ∨ ∃ k : ℕ, VanishesBelow Tr k ∧
    (∃ j : ℕ, ∃ hjk : j + k < m, Tr ⟨j + k, hjk⟩ ⟨j, by omega⟩ ≠ 0) ∧
    (∀ j₁ j₂ : ℕ, ∀ h₁ : j₁ + k < m, ∀ h₂ : j₂ + k < m,
      Tr ⟨j₁ + k, h₁⟩ ⟨j₁, by omega⟩ = Tr ⟨j₂ + k, h₂⟩ ⟨j₂, by omega⟩)
  by_cases hTr0 : Tr = 0
  · exact Or.inl hTr0
  · right
    have hU0 : ∀ hm' : 0 < m, U ⟨0, hm'⟩ = 1 := fun hm' => sampleU_zero P hm'
    have hV0 : ∀ hm' : 0 < m, V ⟨0, hm'⟩ = 1 := fun hm' => sampleV_zero P hm'
    have hIdem : ∀ ℓ : Fin m, Cr ℓ * Cr ℓ = Cr ℓ := fun ℓ => by
      unfold Cr colMask; split_ifs <;> simp
    set K := comm (Matrix.diagonal Cr) (mulMat R)
    have hK_van1 : VanishesBelow K 1 := vanishesBelow_one_comm_diag_lt Cr R
    have hK_at (j a : ℕ) (hja : j + a < m) :
        K ⟨j + a, hja⟩ ⟨j, by omega⟩ = R ⟨a, by omega⟩ * (colDelta d F r j a : GridRing) :=
      comm_colMask_entry F r R j a hja
    have hex_k : ∃ k : ℕ, ∃ j : ℕ, ∃ hjk : j + k < m, K ⟨j + k, hjk⟩ ⟨j, by omega⟩ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have hK0 : K = 0 := by
        ext i j : 1
        by_cases hle : j.val ≤ i.val
        · have hij : j.val + (i.val - j.val) < m := by omega
          have hrow : (⟨j.val + (i.val - j.val), hij⟩ : Fin m) = i :=
            Fin.ext (Nat.add_sub_of_le hle)
          have hz := hnone (i.val - j.val) j.val hij
          rwa [hrow] at hz
        · exact hK_van1 i j (by omega)
      have hTrK : Tr = invUnitri (matL U V Cr) * K * invUnitri (coordN U V Cr) :=
        matT_eq_invUnitri_mul_comm_mul_invUnitri U V R Cr hU0 hV0 hIdem
      apply hTr0
      rw [hTrK, hK0, Matrix.mul_zero, Matrix.zero_mul]
    classical
    let k := Nat.find hex_k
    have hk_spec : ∃ j : ℕ, ∃ hjk : j + k < m, K ⟨j + k, hjk⟩ ⟨j, by omega⟩ ≠ 0 :=
      Nat.find_spec hex_k
    have hK_van : VanishesBelow K k := fun i j hij => by
      by_cases hle : j.val ≤ i.val
      · have hnone := Nat.find_min hex_k (by omega : i.val - j.val < k)
        push Not at hnone
        have hi : j.val + (i.val - j.val) < m := by omega
        have hrow : (⟨j.val + (i.val - j.val), hi⟩ : Fin m) = i :=
          Fin.ext (Nat.add_sub_of_le hle)
        have hz := hnone j.val hi
        rwa [hrow] at hz
      · exact hK_van1 i j (by omega)
    have hk_pos : 0 < k := by
      by_contra hk0; obtain ⟨j, hjk, hne'⟩ := hk_spec
      exact hne' (hK_van1 ⟨j + k, hjk⟩ ⟨j, by omega⟩ (by dsimp only; omega))
    have hk_lt : k < m := by obtain ⟨j, hjk, _⟩ := hk_spec; omega
    have hlead (j : ℕ) (hj : j + k < m) :
        Tr ⟨j + k, hj⟩ ⟨j, by omega⟩ = K ⟨j + k, hj⟩ ⟨j, by omega⟩ :=
      matT_leadingDiag_of_comm U V R Cr hU0 hV0 hIdem hK_van rfl
    have hneT : ∃ j : ℕ, ∃ hjk : j + k < m, Tr ⟨j + k, hjk⟩ ⟨j, by omega⟩ ≠ 0 := by
      obtain ⟨j, hjk, hne'⟩ := hk_spec
      exact ⟨j, hjk, (hlead j hjk).symm ▸ hne'⟩
    refine ⟨k, matT_vanishesBelow_of_comm U V R Cr hU0 hV0 hIdem hK_van, hneT, ?_⟩
    set P₁ := sampleCuts d m (orientFirst N d v γ F G').1
    set Pb₁ := sampleCuts d m (orientSecond N d v γ F G').1
    let U₁ := sampleU m P₁
    let V₁ := sampleV m P₁
    let Ub₁ := sampleU m Pb₁
    let Vb₁ := sampleV m Pb₁
    let R₁ := sampleR m P₁ (sampleCuts d m (orientFirst N d v γ F G').2)
    let X := sampleX m
    set Cu₁ := colMask d m (orientFirst N d v γ F G').1 u
    set Cr₁ := colMask d m (orientFirst N d v γ F G').1 r
    let Cbr₁ := colMask d m (orientSecond N d v γ F G').1 r
    let Tu₁ := matT U₁ V₁ R₁ Cu₁
    let Tr₁ := matT U₁ V₁ R₁ Cr₁
    let Er := projPi U₁ V₁ Cr₁ - projPi Ub₁ Vb₁ Cbr₁
    set Zstar := (1 + (projPi U₁ V₁ Cu₁ -
      projPi Ub₁ (sampleV m Pb₁) (colMask d m (orientSecond N d v γ F G').1 u))) *ᵥ X
    set Ystar := Tu₁ *ᵥ X
    obtain ⟨_, hpinned', hZ0', _, _, _⟩ := prop_pinned hprof hall hchoice hγr hpaired
    have hpinned : pinnedMatrix N d m u v r γ F G' =
        -(mulMat (tMul U₁ Ub₁) * (Tr₁ * mulMat Zstar - (1 - Er) * mulMat Ystar) * mulMat X) :=
      hpinned'
    have hZ0 : Zstar ⟨0, hm⟩ ≠ 0 := by
      intro hz
      have hi : MvPolynomial.C ((1 + |γ (u : ZMod d)| : ℚ)⁻¹) * Zstar ⟨0, hm⟩ = 1 :=
        (hZ0' hm).2
      rw [hz, mul_zero] at hi
      exact zero_ne_one hi
    have hR₁_eq : R₁ = R := sampleR_orientFirst hprof hall hchoice.2.2.2.2.1
    have hCr₁_eq : Cr₁ = Cr :=
      (colMask_orient_neutral hprof hchoice.2.2.2.2.1 hr0 hrd hγr).1
    have hCbr₁_eq : Cbr₁ = Cr :=
      (colMask_orient_neutral hprof hchoice.2.2.2.2.1 hr0 hrd hγr).2
    have hU₁0 : ∀ hm' : 0 < m, U₁ ⟨0, hm'⟩ = 1 := fun hm' => sampleU_zero P₁ hm'
    have hV₁0 : ∀ hm' : 0 < m, V₁ ⟨0, hm'⟩ = 1 := fun hm' => sampleV_zero P₁ hm'
    have hIdem₁ : ∀ ℓ : Fin m, Cr₁ ℓ * Cr₁ ℓ = Cr₁ ℓ := by rw [hCr₁_eq]; exact hIdem
    have hK₁ : comm (Matrix.diagonal Cr₁) (mulMat R₁) = K := by
      rw [hCr₁_eq, hR₁_eq]
    have hK₁_van : VanishesBelow (comm (Matrix.diagonal Cr₁) (mulMat R₁)) k := by
      rw [hK₁]; exact hK_van
    have hTr₁_van : VanishesBelow Tr₁ k :=
      matT_vanishesBelow_of_comm U₁ V₁ R₁ Cr₁ hU₁0 hV₁0 hIdem₁ hK₁_van
    have hEr_diag (i : Fin m) : Er i i = 0 := by
      change projPi U₁ V₁ Cr₁ i i - projPi Ub₁ Vb₁ Cbr₁ i i = 0
      rw [projPi_diag, projPi_diag, hCr₁_eq, hCbr₁_eq, sub_self]
    have hEr_unitri : IsUnitri (1 - Er) := ⟨isLowerTri_sub isLowerTri_one
      (isLowerTri_sub (isLowerTri_projPi _ _ _) (isLowerTri_projPi _ _ _)), fun i => by
        rw [Matrix.sub_apply, hEr_diag, sub_zero, Matrix.one_apply_eq]⟩
    have hUUb_unitri : IsUnitri (mulMat (tMul U₁ Ub₁)) := isUnitri_mulMat _ (fun hm' => by
      rw [tMul_zero_apply hm', hU₁0 hm']
      change 1 * sampleU m Pb₁ ⟨0, hm'⟩ = 1
      rw [sampleU_zero Pb₁ hm', one_mul])
    have hX_unitri : IsUnitri (mulMat X) :=
      isUnitri_mulMat X (fun hm' => tInv_zero hm' (sampleH m) 1)
    have hZ_lower : IsLowerTri (mulMat Zstar) := isLowerTri_mulMat Zstar
    have hpinDiag {a : ℕ} (hTr_van : VanishesBelow Tr₁ a)
        (hY_van : VanishesBelow (mulMat Ystar) a) (j : ℕ) (hj : j + a < m) :
        pinnedMatrix N d m u v r γ F G' ⟨j + a, hj⟩ ⟨j, by omega⟩ =
          Ystar ⟨a, by omega⟩ - Tr₁ ⟨j + a, hj⟩ ⟨j, by omega⟩ * Zstar ⟨0, hm⟩ := by
      have hTZ := vanishesBelow_mul_right_lower hTr_van hZ_lower
      have hEY := vanishesBelow_mul_left_lower hEr_unitri.1 hY_van
      have hmid : VanishesBelow (Tr₁ * mulMat Zstar - (1 - Er) * mulMat Ystar) a :=
        fun i j hij => by rw [Matrix.sub_apply, hTZ i j hij, hEY i j hij, sub_self]
      let x : Fin m := ⟨j + a, hj⟩
      let y : Fin m := ⟨j, by omega⟩
      have hxy : x.val = y.val + a := rfl
      have hle : y.val ≤ x.val := Nat.le_add_right j a
      have hYx : mulMat Ystar x y = Ystar ⟨a, by omega⟩ := by
        rw [mulMat_apply_of_le Ystar hle]
        refine congrArg Ystar (Fin.ext ?_)
        change j + a - j = a
        omega
      change pinnedMatrix N d m u v r γ F G' x y =
        Ystar ⟨a, by omega⟩ - Tr₁ x y * Zstar ⟨0, hm⟩
      rw [hpinned, Matrix.neg_apply,
        mul_right_unitri_leadingDiag (vanishesBelow_mul_left_lower hUUb_unitri.1 hmid)
          hX_unitri hxy, mul_left_unitri_leadingDiag hUUb_unitri hmid hxy,
        Matrix.sub_apply, mul_right_lower_leadingDiag hTr_van hZ_lower hxy,
        mulMat_diag Zstar y hm, mul_left_unitri_leadingDiag hEr_unitri hY_van hxy, hYx]
      abel
    have hTu₁_van1 : VanishesBelow Tu₁ 1 := matT_vanishesBelow_of_comm U₁ V₁ R₁ Cu₁ hU₁0 hV₁0
      (fun ℓ => by unfold Cu₁ colMask; split_ifs <;> simp) (vanishesBelow_one_comm_diag_lt _ _)
    have hY_van_k : ∀ b : ℕ, ∀ hb : b < m, b < k → Ystar ⟨b, hb⟩ = 0 := by
      by_contra hnot
      push Not at hnot
      let b := Nat.find hnot
      have hb_spec : ∃ hb : b < m, b < k ∧ Ystar ⟨b, hb⟩ ≠ 0 := Nat.find_spec hnot
      obtain ⟨hb_lt, hb_k, hb_ne⟩ := hb_spec
      have hb_pos : 1 ≤ b := by
        by_contra hb0
        have hbzero : b = 0 := by omega
        have hne0 : Ystar ⟨0, hm⟩ ≠ 0 := by simpa only [hbzero] using hb_ne
        apply hne0
        rw [show Ystar = Tu₁ *ᵥ X from rfl, Matrix.mulVec, dotProduct]
        exact Finset.sum_eq_zero fun a _ => by rw [hTu₁_van1 ⟨0, hm⟩ a (by simp), zero_mul]
      have hY_van_b : VanishesBelow (mulMat Ystar) b := fun i j hij => by
        rw [mulMat_apply]; by_cases hji : j.val ≤ i.val
        · rw [dite_eq_left hji]; have hmin := Nat.find_min hnot (by omega : i.val - j.val < b)
          push Not at hmin; exact hmin (by omega) (by omega)
        · rw [dite_eq_right hji]
      have hj_b := _hjMin_lt b hb_pos (by omega)
      have hj : jMin b + b < m := by omega
      have hent := (pinnedMatrix_eq_zero_iff hprof.N_eq hprof.hF hprof.hG' hchoice hj).2
        (hEntryMin b hb_pos (by omega))
      have hTr_van_b := vanishesBelow_mono hTr₁_van (show b ≤ k by omega)
      have hzero : Tr₁ ⟨jMin b + b, hj⟩ ⟨jMin b, by omega⟩ = 0 :=
        hTr₁_van ⟨jMin b + b, hj⟩ ⟨jMin b, by omega⟩ (by dsimp only; omega)
      rw [hpinDiag hTr_van_b hY_van_b _ hj, hzero, zero_mul, sub_zero] at hent
      exact hb_ne hent
    by_cases hk_last : k = m - 1
    · intro j₁ j₂ h₁ h₂
      have heq : j₁ = j₂ := by omega
      subst j₂
      rfl
    · have hk_m2 : k ≤ m - 2 := by omega
      have hY_van_k' : VanishesBelow (mulMat Ystar) k := fun i j hij => by
        rw [mulMat_apply]; by_cases hji : j.val ≤ i.val
        · rw [dite_eq_left hji]; exact hY_van_k (i.val - j.val) (by omega) (by omega)
        · rw [dite_eq_right hji]
      have hp_diag := hpinDiag hTr₁_van hY_van_k'
      have hmin_lt := _hjMin_lt k hk_pos hk_m2
      have hmax_lt := _hjMax_lt k hk_pos hk_m2
      have hmin0 := hEntryMin k hk_pos hk_m2
      have hmax0 := hEntryMax k hk_pos hk_m2
      rw [← pinnedMatrix_eq_zero_iff hprof.N_eq hprof.hF hprof.hG' hchoice
        (by omega : jMin k + k < m), hp_diag (jMin k) (by omega)] at hmin0
      rw [← pinnedMatrix_eq_zero_iff hprof.N_eq hprof.hF hprof.hG' hchoice
        (by omega : jMax k + k < m), hp_diag (jMax k) (by omega)] at hmax0
      have hTr_eq_mm := mul_right_cancel₀ hZ0
        ((sub_eq_zero.mp hmin0).symm.trans (sub_eq_zero.mp hmax0))
      have hTr₁_diag : ∀ j : ℕ, ∀ hjk : j + k < m,
          Tr₁ ⟨j + k, hjk⟩ ⟨j, by omega⟩ = R ⟨k, hk_lt⟩ * ((colDelta d F r j k : ℤ) : GridRing) :=
        fun j hjk => by
          have hlead₁ : Tr₁ ⟨j + k, hjk⟩ ⟨j, by omega⟩ =
              comm (Matrix.diagonal Cr₁) (mulMat R₁) ⟨j + k, hjk⟩ ⟨j, by omega⟩ :=
            matT_leadingDiag_of_comm U₁ V₁ R₁ Cr₁ hU₁0 hV₁0 hIdem₁ hK₁_van rfl
          rw [hlead₁, hK₁, hK_at j k hjk]
      rw [hTr₁_diag (jMin k) (by omega), hTr₁_diag (jMax k) (by omega)] at hTr_eq_mm
      have hRk_ne : R ⟨k, hk_lt⟩ ≠ 0 := fun h0 => by
        obtain ⟨j, hjk, hne'⟩ := hk_spec
        exact hne' (by rw [hK_at j k hjk, h0, zero_mul])
      have hdel_eq : colDelta d F r (jMin k) k = colDelta d F r (jMax k) k := by
        have hδ := mul_left_cancel₀ hRk_ne hTr_eq_mm
        exact_mod_cast hδ
      intro j₁ j₂ h₁ h₂
      have := hminmax k hk_pos hk_m2 j₁ (by omega)
      have := hminmax k hk_pos hk_m2 j₂ (by omega)
      rw [hlead j₁ h₁, hlead j₂ h₂, hK_at j₁ k h₁, hK_at j₂ k h₂,
        show colDelta d F r j₁ k = colDelta d F r j₂ k by omega]


/-- The size `s` appearing in the local test and rank-window conclusions is the matrix rank. -/
theorem local_rank_eq {m : ℕ} (T : Matrix (Fin m) (Fin m) GridRing)
    (hLI : LinearIndependent GridRing (fun j : Fin (lowerTriRank T) => fun i : Fin m =>
      T i ⟨j.val, j.isLt.trans_le (lowerTriRank_le T)⟩))
    (hzero : ∀ j : Fin m, lowerTriRank T ≤ j.val → ∀ i : Fin m, T i j = 0) :
    T.rank = lowerTriRank T :=
  rank_eq_of_independent_initial_columns (lowerTriRank_le T) T hLI hzero

/-! ### The finite one-target test -/

/-- The first start in `S` that attains the given value. -/
private def firstStartAtValue (S : Finset ℕ) (δ : ℕ → ℤ) (x : {v // v ∈ S.image δ}) : ℕ :=
  (S.filter fun j => δ j = x.val).min' (by
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp x.property
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, heq⟩⟩)

private theorem firstStartAtValue_spec (S : Finset ℕ) (δ : ℕ → ℤ)
    (x : {v // v ∈ S.image δ}) :
    firstStartAtValue S δ x ∈ S ∧ δ (firstStartAtValue S δ x) = x.val := by
  unfold firstStartAtValue
  exact Finset.mem_filter.mp (Finset.min'_mem _ _)

/-- At displacement `k < m`, choose the least fitting start attaining each of the minimum and
maximum column differences. No start is used at `k ≥ m`. -/
def localExtremeStarts (d m : ℕ) (F : Finset ℕ) (r k : ℕ) : ℕ × ℕ :=
  let starts := Finset.range (m - k)
  let δ := fun j => colDelta d F r j k
  let values := starts.image δ
  if hk : k < m then
    have hv : values.Nonempty :=
      ⟨δ 0, Finset.mem_image_of_mem δ (Finset.mem_range.mpr (Nat.sub_pos_of_lt hk))⟩
    (firstStartAtValue starts δ ⟨values.min' hv, Finset.min'_mem _ hv⟩,
      firstStartAtValue starts δ ⟨values.max' hv, Finset.max'_mem _ hv⟩)
  else (0, 0)

/-- Both chosen starts fit and their differences bound those of every fitting start. -/
theorem local_extreme_starts_spec (d m : ℕ) (F : Finset ℕ) (r k : ℕ) (hk : k < m) :
    let j := localExtremeStarts d m F r k
    j.1 < m - k ∧ j.2 < m - k ∧
      ∀ a < m - k, colDelta d F r j.1 k ≤ colDelta d F r a k ∧
        colDelta d F r a k ≤ colDelta d F r j.2 k := by
  let starts := Finset.range (m - k)
  let δ := fun j => colDelta d F r j k
  let values := starts.image δ
  have hv : values.Nonempty :=
    ⟨δ 0, Finset.mem_image_of_mem δ (Finset.mem_range.mpr (Nat.sub_pos_of_lt hk))⟩
  let lo : {v // v ∈ values} := ⟨values.min' hv, Finset.min'_mem _ hv⟩
  let hi : {v // v ∈ values} := ⟨values.max' hv, Finset.max'_mem _ hv⟩
  have hmin := firstStartAtValue_spec starts δ lo
  have hmax := firstStartAtValue_spec starts δ hi
  dsimp only
  rw [localExtremeStarts, dite_eq_left hk]
  refine ⟨Finset.mem_range.mp hmin.1, Finset.mem_range.mp hmax.1, ?_⟩
  intro a ha
  change δ (firstStartAtValue starts δ lo) ≤ δ a ∧ δ a ≤ δ (firstStartAtValue starts δ hi)
  rw [hmin.2, hmax.2]
  have hav : δ a ∈ values := Finset.mem_image_of_mem δ (Finset.mem_range.mpr ha)
  exact ⟨Finset.min'_le values _ hav, Finset.le_max' values _ hav⟩

/-- Equal extreme values use exactly the same start, so they require just one tested entry. -/
theorem local_extreme_starts_eq_of_tie (d m : ℕ) (F : Finset ℕ) (r k : ℕ)
    (h : colDelta d F r (localExtremeStarts d m F r k).1 k =
      colDelta d F r (localExtremeStarts d m F r k).2 k) :
    (localExtremeStarts d m F r k).1 = (localExtremeStarts d m F r k).2 := by
  by_cases hk : k < m
  · let starts := Finset.range (m - k)
    let δ := fun j => colDelta d F r j k
    let values := starts.image δ
    have hv : values.Nonempty :=
      ⟨δ 0, Finset.mem_image_of_mem δ (Finset.mem_range.mpr (Nat.sub_pos_of_lt hk))⟩
    let lo : {v // v ∈ values} := ⟨values.min' hv, Finset.min'_mem _ hv⟩
    let hi : {v // v ∈ values} := ⟨values.max' hv, Finset.max'_mem _ hv⟩
    rw [localExtremeStarts, dite_eq_left hk] at h ⊢
    change δ (firstStartAtValue starts δ lo) = δ (firstStartAtValue starts δ hi) at h
    rw [(firstStartAtValue_spec starts δ lo).2, (firstStartAtValue_spec starts δ hi).2] at h
    exact congrArg (firstStartAtValue starts δ) (Subtype.ext h : lo = hi)
  · rw [localExtremeStarts, dite_eq_right hk]

/-- Coordinates `(k, j)` tested by `thm:local`: the extreme starts at each displacement in
`1, …, m - 2`. A tied minimum and maximum contribute only one coordinate. -/
def localTestedEntries (d m : ℕ) (F : Finset ℕ) (r : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (m - 2)).biUnion fun k =>
    let j := localExtremeStarts d m F r k
    {(k, j.1), (k, j.2)}

/-- A tested coordinate is one of the selected starts on a tested displacement. -/
theorem mem_local_tested_entries_iff {d m r k j : ℕ} {F : Finset ℕ} :
    (k, j) ∈ localTestedEntries d m F r ↔
      (1 ≤ k ∧ k ≤ m - 2) ∧
        (j = (localExtremeStarts d m F r k).1 ∨ j = (localExtremeStarts d m F r k).2) := by
  rw [localTestedEntries, Finset.mem_biUnion]
  constructor
  · rintro ⟨a, ha, hj⟩
    have h : (k = a ∧ j = (localExtremeStarts d m F r a).1) ∨
        (k = a ∧ j = (localExtremeStarts d m F r a).2) := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] using hj
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact ⟨Finset.mem_Icc.mp ha, Or.inl h⟩
    · exact ⟨Finset.mem_Icc.mp ha, Or.inr h⟩
  · rintro ⟨hk, hj⟩
    refine ⟨k, Finset.mem_Icc.mpr hk, ?_⟩
    rcases hj with rfl | rfl <;> simp

/-- The finite one-target test uses at most `2 * m - 4` entries. -/
theorem local_tested_entries_card_le (d m : ℕ) (F : Finset ℕ) (r : ℕ) (hm : 3 ≤ m) :
    (localTestedEntries d m F r).card ≤ 2 * m - 4 :=
  testedEntries_card_le hm (fun k => (localExtremeStarts d m F r k).1)
    (fun k => (localExtremeStarts d m F r k).2)

/-- `thm:local` with the finite set of tested entries and the actual matrix rank. Below `m - s`,
supported displacements preserve the target column. If `s > 0`, `m - s` is supported and both
the target and its mirror have opposite constant end blocks of length `s`. -/
theorem thm_local_tested_entries {N d m p u v r : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (hall : AllGridEq N d F G')
    (hchoice : IsTripleChoice d γ u v r) (hγr : γ (r : ZMod d) = 0)
    (hpaired : γ (u : ZMod d) = 0 → PairedEq N d m F G')
    (hEntry : ∀ kj ∈ localTestedEntries d m F r, EntryEq N d u v r kj.1 kj.2 F G') :
    let P := sampleCuts d m F; let Q := sampleCuts d m G'
    let U := sampleU m P; let V := sampleV m P; let R := sampleR m P Q
    let Cr := colMask d m F r; let Tr := matT U V R Cr; let Dr := matD U V R Cr
    let s := Matrix.rank Tr
    Dr * Dr = 0 ∧ Tr * Tr = 0 ∧ 2 * s ≤ m ∧
      (∀ a, a < m - s → IsSupported m P Q a → PreservesCol d m F r a) ∧
      (0 < s → IsSupported m P Q (m - s) ∧
        (∃ c₀ : ℤ, (c₀ = 0 ∨ c₀ = 1) ∧ (∀ j < s, colBit d F r j = c₀) ∧
          (∀ j, m - s ≤ j → j < m → colBit d F r j = 1 - c₀)) ∧
        (∃ c₁ : ℤ, (c₁ = 0 ∨ c₁ = 1) ∧ (∀ j < s, colBit d F (d - r) j = c₁) ∧
          (∀ j, m - s ≤ j → j < m → colBit d F (d - r) j = 1 - c₁))) := by
  intro P Q U V R Cr Tr Dr s
  let jMin := fun k => (localExtremeStarts d m F r k).1
  let jMax := fun k => (localExtremeStarts d m F r k).2
  have hstarts (k : ℕ) (hk : k ≤ m - 2) :
      jMin k < m - k ∧ jMax k < m - k ∧
        ∀ j < m - k, colDelta d F r (jMin k) k ≤ colDelta d F r j k ∧
          colDelta d F r j k ≤ colDelta d F r (jMax k) k := by
    have hm := hprof.three_m
    exact local_extreme_starts_spec d m F r k (by omega)
  have hentry (k j : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ m - 2) (hj : j = jMin k ∨ j = jMax k) :
      EntryEq N d u v r k j F G' :=
    hEntry (k, j) (mem_local_tested_entries_iff.mpr ⟨⟨hk1, hk2⟩, hj⟩)
  obtain ⟨hD, hT, _, _, _, hLI, hzero, hbound, hpres, hends⟩ :=
    thm_local hprof hall hchoice hγr hpaired jMin jMax
      (fun k _ hk => (hstarts k hk).1) (fun k _ hk => (hstarts k hk).2.1)
      (fun k _ hk => (hstarts k hk).2.2)
      (fun k hk1 hk2 => hentry k (jMin k) hk1 hk2 (Or.inl rfl))
      (fun k hk1 hk2 => hentry k (jMax k) hk1 hk2 (Or.inr rfl))
  have hrank : s = lowerTriRank Tr := local_rank_eq Tr hLI hzero
  rw [hrank]
  exact ⟨hD, hT, hbound, hpres, hends⟩

end SkewRibbonTensor
