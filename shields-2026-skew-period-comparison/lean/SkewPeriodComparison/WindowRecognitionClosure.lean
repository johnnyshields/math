/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
import SkewPeriodComparison.ProbeHighRayRealization
import SkewPeriodComparison.ProbeLongRayCollars

/-!
# Recognition of the actual short rays

`lem:two-window-recognition` and `lem:ribbon-end-recognition`. The signed quotient and its
positive top come from the actual outside determinant. An integral real normalized ray has
the same projective value at a positive rational phase, so the rational actual-board
recognition theorem applies without restricting the phase in either statement.
-/

noncomputable section

namespace SkewPeriodComparison.WindowRecognitionClosure

open Finset MvPolynomial SkewGluing SkewMarkedFactor SkewRibbonPeriod
open OutsideHighRay ProbeHighRayRealization
open SkewGluing.Plan (pDeriv)

private abbrev realMap : ℚ →+* ℝ := Rat.castHom ℝ

/-- Normalize at the coefficient of the indicated complete homogeneous generator. -/
def normalizeAt {K : Type*} [Field K] (j : ℕ+) (F : MvPolynomial ℕ+ K) : MvPolynomial ℕ+ K :=
  (F.coeff (Finsupp.single j 1))⁻¹ • F

/-- Real polynomials with integer coefficients, expressed by extension of scalars. -/
def RealIntegral (F : MvPolynomial ℕ+ ℝ) : Prop :=
  ∃ Z : MvPolynomial ℕ+ ℤ, map (Int.castRingHom ℝ) Z = F

private theorem normalizeAt_smul {K : Type*} [Field K] (j : ℕ+)
    {F : MvPolynomial ℕ+ K} {c : K} (hc : c ≠ 0) :
    normalizeAt j (c • F) = normalizeAt j F := by
  unfold normalizeAt
  rw [coeff_smul, smul_eq_mul, mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]

private theorem normalizeAt_map (j : ℕ+) (F : Lambda) :
    map realMap (normalizeAt j F) = normalizeAt j (map realMap F) := by
  simp only [normalizeAt, MvPolynomial.smul_eq_C_mul, map_mul, map_C, coeff_map, map_inv₀]

private theorem normalizeAt_eq_iff {K : Type*} [Field K] {j : ℕ+}
    {F T : MvPolynomial ℕ+ K} (h : F.coeff (Finsupp.single j 1) ≠ 0) :
    normalizeAt j F = T ↔ F = F.coeff (Finsupp.single j 1) • T := by
  constructor
  · intro he
    rw [← he, normalizeAt, smul_smul, mul_inv_cancel₀ h, one_smul]
  · intro he
    calc
      normalizeAt j F = (F.coeff (Finsupp.single j 1))⁻¹ •
          (F.coeff (Finsupp.single j 1) • T) :=
        congrArg ((F.coeff (Finsupp.single j 1))⁻¹ • ·) he
      _ = T := by rw [smul_smul, inv_mul_cancel₀ h, one_smul]

private def unrename : MvPolynomial ℕ ℚ →ₐ[ℚ] Lambda :=
  aeval fun j : ℕ => if h : 0 < j then X ⟨j, h⟩ else 0

private theorem unrename_rename (F : Lambda) : unrename (windowRename F) = F := by
  have he : unrename.comp windowRename = AlgHom.id ℚ Lambda := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, AlgHom.id_apply, windowRename, rename_X, unrename, aeval_X,
      j.pos, dite_true]
    rfl
  exact DFunLike.congr_fun he F

private def signedQuotient {D : Diagram} (B : BandLattice)
    (P : ProbeOutsideBoard D (B.t + 1)) (Q θ : ℚ) : Lambda :=
  unrename (B.correctedWindow (stripCuts P) Q θ)

private theorem signed_quotient_spec {D : Diagram} (B : BandLattice)
    (P : ProbeOutsideBoard D (B.t + 1)) (hH : OutsideDeterminant.HeightTwo P.profile)
    (hG : SectionGrid B P) {g : Lambda} (hg0 : g ≠ 0)
    (hg : ∀ i : Fin B.t, P.entry i.succ i.castSucc = g) (hEnds : EndWords B (stripCuts P))
    (Q θ : ℚ) :
    (-1 : Lambda) ^ P.rows * mixedOp Q θ B.shift (cellSchur D) =
      g ^ B.t * signedQuotient B P Q θ ∧
    windowRename (signedQuotient B P Q θ) = B.correctedWindow (stripCuts P) Q θ := by
  obtain ⟨hFirst, hLast⟩ := hEnds.complements Q θ
  have h := corrected_pencil_of_actual_board B P hH hG g hg Q θ hFirst hLast
  have he := congrArg unrename h
  have hf : (-1 : Lambda) ^ P.rows * mixedOp Q θ B.shift (cellSchur D) =
      g ^ B.t * signedQuotient B P Q θ := by
    simpa only [map_mul, map_pow, map_neg, map_one, unrename_rename, signedQuotient] using he
  refine ⟨hf, ?_⟩
  have hg' : windowRename g ≠ 0 := fun hz => hg0
    (rename_injective _ PNat.coe_injective (hz.trans (map_zero _).symm))
  apply mul_left_cancel₀ (pow_ne_zero B.t hg')
  have hF := congrArg windowRename hf
  simp only [map_mul, map_pow, map_neg, map_one] at hF
  exact hF.symm.trans h

private theorem corrected_top_bound (B : BandLattice) (S : Finset ℕ)
    (hEnds : EndWords B S) {θ : ℚ} (hθ : 0 ≤ θ) :
    (B.a : ℚ) - B.m - θ ≤ (B.correctedWindow S 1 θ).coeff (Finsupp.single (B.a + B.m) 1) := by
  let N := B.a + B.m
  let A := firstCuts S N
  let Cw := lastCuts S B.shift N
  let U := decide (N ∈ S)
  let V := decide (B.shift ∈ S)
  let e := decide (B.a ∈ Cw)
  let u := decide (B.m ∈ A)
  let W := windowSum (1 : ℚ) θ N A Cw U V
  let i := Finsupp.single N (1 : ℕ)
  have hm := B.m_pos
  have hN : 0 < N := by dsimp [N]; omega
  have hm' : (0 : ℚ) ≤ B.m := by positivity
  have hA : A ⊆ Ioo 0 N := inter_subset_right
  have hC : Cw ⊆ Ioo 0 N := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨h₁, h₂⟩ := mem_Ioo.mp (mem_inter.mp hy).2
    exact mem_Ioo.mpr ⟨by omega, by omega⟩
  have hRtop (T : Finset ℕ) (hT : T ⊆ Ioo 0 N) :
      (ribbonPoly (R := ℚ) N T).coeff i = 1 := by
    let j : ℕ+ := ⟨N, hN⟩
    rw [ribbonPoly_eq_rename_probeMonicRibbon hN hT]
    change (rename (fun k : ℕ+ => (k : ℕ)) (probeMonicRibbon N T)).coeff
      (Finsupp.single (j : ℕ) 1) = 1
    rw [← Finsupp.mapDomain_single (f := fun k : ℕ+ => (k : ℕ)),
      coeff_rename_mapDomain _ PNat.coe_injective]
    exact probe_monic_ribbon_top j hT
  have hTop : W.coeff i = (N : ℚ) * 1 + (1 - (U.toNat : ℚ) - V.toNat) * θ :=
    window_top 1 θ hN hA hC U V
  have hTA := hRtop A hA
  have hTC := hRtop Cw hC
  have hNc : (N : ℚ) = (B.a : ℚ) + B.m := by norm_cast
  change _ ≤ (W -
    (if B.k 0 = 1 then ((B.m : ℚ) * 1 + (1 - (e.toNat : ℚ)) * θ) • ribbonPoly N A else 0) -
    (if B.k B.t = 1 then ((B.m : ℚ) * 1 + (1 - (u.toNat : ℚ)) * θ) •
      ribbonPoly N Cw else 0)).coeff i
  by_cases hf : B.k 0 = 1 <;> by_cases hl : B.k B.t = 1
  · have hU : U = false := by simp [U, N, (hEnds.first hf).1]
    have hV : V = false := by simp [V, (hEnds.last hl).1]
    simp only [hf, hl, ite_true, coeff_sub, coeff_smul, smul_eq_mul, hTop, hTA, hTC,
      hU, hV, mul_one, hNc]
    cases e <;> cases u <;> norm_num <;> linarith
  · have hU : U = false := by simp [U, N, (hEnds.first hf).1]
    simp only [hf, hl, ite_true, ite_false, sub_zero, coeff_sub, coeff_smul, smul_eq_mul,
      hTop, hTA, hU, mul_one, hNc]
    cases e <;> cases V <;> norm_num <;> linarith
  · have hV : V = false := by simp [V, (hEnds.last hl).1]
    simp only [hf, hl, ite_true, ite_false, sub_zero, coeff_sub, coeff_smul, smul_eq_mul,
      hTop, hTC, hV, mul_one, hNc]
    cases u <;> cases U <;> norm_num <;> linarith
  · simp only [hf, hl, ite_false, sub_zero, hTop]
    rw [hNc]
    cases U <;> cases V <;> norm_num <;> linarith

private theorem signed_basis_tops {D : Diagram} (B : BandLattice)
    (P : ProbeOutsideBoard D (B.t + 1)) (hH : OutsideDeterminant.HeightTwo P.profile)
    (hG : SectionGrid B P) {g : Lambda} (hg0 : g ≠ 0)
    (hg : ∀ i : Fin B.t, P.entry i.succ i.castSucc = g) (hEnds : EndWords B (stripCuts P))
    (j : ℕ+) (hj : (j : ℕ) = B.a + B.m) :
    0 < (signedQuotient B P 1 0).coeff (Finsupp.single j 1) ∧
      0 ≤ (signedQuotient B P 1 1).coeff (Finsupp.single j 1) := by
  have hgap : (B.m : ℚ) + 1 ≤ B.a := by
    exact_mod_cast (show B.m + 1 ≤ B.a from B.spacing)
  have hcoeff (θ : ℚ) (hθ : 0 ≤ θ) :
      (B.a : ℚ) - B.m - θ ≤ (signedQuotient B P 1 θ).coeff (Finsupp.single j 1) := by
    have h := corrected_top_bound B (stripCuts P) hEnds hθ
    rw [← (signed_quotient_spec B P hH hG hg0 hg hEnds 1 θ).2, ← hj, windowRename,
      ← Finsupp.mapDomain_single (f := fun k : ℕ+ => (k : ℕ)),
      coeff_rename_mapDomain _ PNat.coe_injective] at h
    exact h
  exact ⟨by linarith [hcoeff 0 le_rfl], by linarith [hcoeff 1 zero_le_one]⟩

private theorem interpolate_product {R : Type*} [CommRing R] (e g X Y A B Q θ : R)
    (h₀ : e * X = g * A) (h₁ : e * (X + Y) = g * B) :
    e * (Q * X + θ * Y) = g * ((Q - θ) * A + θ * B) := by
  linear_combination (Q - θ) * h₀ + θ * h₁

private theorem signed_quotient_interp {D : Diagram} (B : BandLattice)
    (P : ProbeOutsideBoard D (B.t + 1)) (hH : OutsideDeterminant.HeightTwo P.profile)
    (hG : SectionGrid B P) {g : Lambda} (hg0 : g ≠ 0)
    (hg : ∀ i : Fin B.t, P.entry i.succ i.castSucc = g) (hEnds : EndWords B (stripCuts P))
    (Q θ : ℚ) :
    signedQuotient B P Q θ = (Q - θ) • signedQuotient B P 1 0 + θ • signedQuotient B P 1 1 := by
  have h₀ := (signed_quotient_spec B P hH hG hg0 hg hEnds 1 0).1
  have h₁ := (signed_quotient_spec B P hH hG hg0 hg hEnds 1 1).1
  have h := (signed_quotient_spec B P hH hG hg0 hg hEnds Q θ).1
  simp only [mixedOp_apply, C_1, C_0, one_mul, zero_mul, add_zero] at h₀ h₁
  rw [mixedOp_apply] at h
  apply mul_left_cancel₀ (pow_ne_zero B.t hg0)
  rw [← h, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
  simpa only [map_sub] using interpolate_product _ _ _ _ _ _ (C Q) (C θ) h₀ h₁

/-- The actual sign-corrected real ray, expressed in its two rational boundary phases. -/
def signedProbeRay {D : Diagram} (B : BandLattice) (P : ProbeOutsideBoard D (B.t + 1))
    (Q θ : ℝ) : MvPolynomial ℕ+ ℝ :=
  (Q - θ) • map realMap (signedQuotient B P 1 0) + θ • map realMap (signedQuotient B P 1 1)

private theorem board_row_count {D : Diagram} {n : ℕ} (P : ProbeOutsideBoard D n) :
    (D.image Prod.fst).card = P.rows + 1 := by
  have he := congrArg (fun A : Diagram => (A.image Prod.fst).card) P.diagram_eq
  change (D.image Prod.fst).card =
    ((CornerGluing.translate P.translation P.profile.cells).image Prod.fst).card at he
  rwa [CornerGluing.rowCount_translate, P.profile.rowCount_cells] at he

/-- The signed real ray is the quotient of the actual derivative by the component power.
The displayed identity is cross-multiplied, so no inverse of a polynomial is needed. -/
theorem signed_probe_ray_spec {D : Diagram} (B : BandLattice)
    (P : ProbeOutsideBoard D (B.t + 1)) (hH : OutsideDeterminant.HeightTwo P.profile)
    (hG : SectionGrid B P) {g : Lambda} (hg0 : g ≠ 0)
    (hg : ∀ i : Fin B.t, P.entry i.succ i.castSucc = g) (hEnds : EndWords B (stripCuts P))
    (Q θ : ℝ) :
    (-1 : MvPolynomial ℕ+ ℝ) ^ ((D.image Prod.fst).card - 1) *
      (Q • map realMap (wDeriv B.shift (cellSchur D)) +
        θ • map realMap (pDeriv B.shift (cellSchur D))) =
      (map realMap g) ^ B.t * signedProbeRay B P Q θ := by
  have h₀ := congrArg (map realMap) (signed_quotient_spec B P hH hG hg0 hg hEnds 1 0).1
  have h₁ := congrArg (map realMap) (signed_quotient_spec B P hH hG hg0 hg hEnds 1 1).1
  simp only [mixedOp_apply, C_0, one_mul, zero_mul, add_zero, map_mul, map_pow,
    map_neg, map_one, map_add] at h₀ h₁
  rw [board_row_count P, Nat.add_sub_cancel, signedProbeRay, MvPolynomial.smul_eq_C_mul,
    MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
  simpa only [map_sub] using interpolate_product _ _ _ _ _ _ (C Q) (C θ) h₀ h₁

private theorem coeff_blend_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (j : ℕ+) {A B : MvPolynomial ℕ+ K} {p θ : K}
    (hA : 0 < A.coeff (Finsupp.single j 1)) (hB : 0 ≤ B.coeff (Finsupp.single j 1))
    (hθ : 0 ≤ θ) (hp : θ < p) :
    0 < ((p - θ) • A + θ • B).coeff (Finsupp.single j 1) := by
  simp only [AddMonoidAlgebra.coeff_add]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hp) hA) (mul_nonneg hθ hB)

private theorem integral_witness {T : Lambda} (hT : IntegralPolynomial T) :
    ∃ Z : MvPolynomial ℕ+ ℤ, map (Int.castRingHom ℚ) Z = T := by
  classical
  apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
  intro a ha
  obtain ⟨m, _, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp (Finset.mem_coe.mp ha)
  obtain ⟨z, hz⟩ := hT m
  exact ⟨z, hz.symm⟩

private theorem rational_phase_of_constraints (U V : Lambda) {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1)
    (h : ∀ m, (1 - s) * (U.coeff m : ℝ) + s * (V.coeff m : ℝ) = 0) :
    ∃ r : ℚ, 0 < r ∧ r < 1 ∧
      ∀ m, (1 - r) * U.coeff m + r * V.coeff m = 0 := by
  classical
  by_cases he : U = V
  · refine ⟨1 / 2, by norm_num, by norm_num, fun m => ?_⟩
    have h₀ := h m
    rw [← he] at h₀
    have hR : (U.coeff m : ℝ) = 0 := by nlinarith only [h₀]
    have hQ : U.coeff m = 0 := by exact_mod_cast hR
    rw [← he, hQ, mul_zero, mul_zero, add_zero]
  · obtain ⟨m, hm⟩ : ∃ m, U.coeff m ≠ V.coeff m := by
      by_contra! hAll
      exact he (MvPolynomial.ext U V hAll)
    let r := -U.coeff m / (V.coeff m - U.coeff m)
    have hden : V.coeff m - U.coeff m ≠ 0 := sub_ne_zero.mpr hm.symm
    have hden' : (V.coeff m : ℝ) - (U.coeff m : ℝ) ≠ 0 := by exact_mod_cast hden
    have hr : (r : ℝ) = s := by
      dsimp only [r]
      push_cast
      apply (div_eq_iff hden').mpr
      nlinarith only [h m]
    refine ⟨r, by exact_mod_cast (show (0 : ℝ) < (r : ℝ) by rwa [hr]),
      by exact_mod_cast (show (r : ℝ) < 1 by rwa [hr]), fun m' => ?_⟩
    have h' : (1 - (r : ℝ)) * (U.coeff m' : ℝ) + (r : ℝ) * (V.coeff m' : ℝ) = 0 :=
      hr.symm ▸ h m'
    exact_mod_cast h'

private theorem integral_real_blend {A B : Lambda} {j : ℕ+} {s : ℝ}
    (hA : 0 < A.coeff (Finsupp.single j 1)) (hB : 0 ≤ B.coeff (Finsupp.single j 1))
    (hs₀ : 0 < s) (hs₁ : s < 1)
    (hI : RealIntegral (normalizeAt j ((1 - s) • map realMap A + s • map realMap B))) :
    ∃ r : ℚ, 0 < r ∧ r < 1 ∧
      IntegralPolynomial (normalizeAt j ((1 - r) • A + r • B)) ∧
      normalizeAt j ((1 - s) • map realMap A + s • map realMap B) =
        map realMap (normalizeAt j ((1 - r) • A + r • B)) := by
  let F := (1 - s) • map realMap A + s • map realMap B
  let j₀ := Finsupp.single j (1 : ℕ)
  obtain ⟨Z, hZ⟩ := hI
  let T := map (Int.castRingHom ℚ) Z
  have ht : map realMap T = normalizeAt j F := by
    change map realMap (map (Int.castRingHom ℚ) Z) = _
    rw [MvPolynomial.map_map, show realMap.comp (Int.castRingHom ℚ) = Int.castRingHom ℝ from
      Subsingleton.elim _ _]
    exact hZ
  have hA' : 0 < (map realMap A).coeff j₀ := by
    rw [coeff_map]
    change (0 : ℝ) < (A.coeff j₀ : ℝ)
    exact_mod_cast hA
  have hB' : 0 ≤ (map realMap B).coeff j₀ := by
    rw [coeff_map]
    change (0 : ℝ) ≤ (B.coeff j₀ : ℝ)
    exact_mod_cast hB
  have hTop : 0 < F.coeff j₀ := coeff_blend_pos j hA' hB' hs₀.le hs₁
  have he := (normalizeAt_eq_iff hTop.ne').mp ht.symm
  let U := A - A.coeff j₀ • T
  let V := B - B.coeff j₀ • T
  have hC (m : MonomialIndex) :
      (1 - s) * (U.coeff m : ℝ) + s * (V.coeff m : ℝ) = 0 := by
    have h := congrArg (fun P : MvPolynomial ℕ+ ℝ => P.coeff m) he
    simp only [F, AddMonoidAlgebra.coeff_add, coeff_smul, smul_eq_mul, coeff_map] at h
    change (1 - s) * (A.coeff m : ℝ) + s * (B.coeff m : ℝ) =
      ((1 - s) * (A.coeff j₀ : ℝ) + s * (B.coeff j₀ : ℝ)) * (T.coeff m : ℝ) at h
    simp only [U, V, coeff_sub, coeff_smul, smul_eq_mul, Rat.cast_sub, Rat.cast_mul]
    linear_combination h
  obtain ⟨r, hr₀, hr₁, hR⟩ := rational_phase_of_constraints U V hs₀ hs₁ hC
  let G := (1 - r) • A + r • B
  have hGtop : 0 < G.coeff j₀ := coeff_blend_pos j hA hB hr₀.le hr₁
  have hGT : normalizeAt j G = T := by
    apply (normalizeAt_eq_iff hGtop.ne').mpr
    ext m
    have h := hR m
    simp only [U, V, coeff_sub, coeff_smul, smul_eq_mul] at h
    simp only [G, AddMonoidAlgebra.coeff_add, coeff_smul, smul_eq_mul]
    change (1 - r) * A.coeff m + r * B.coeff m =
      ((1 - r) * A.coeff j₀ + r * B.coeff j₀) * T.coeff m
    linear_combination h
  refine ⟨r, hr₀, hr₁, ?_, ?_⟩
  · change IntegralPolynomial (normalizeAt j G)
    rw [hGT]
    exact fun m => ⟨Z.coeff m, coeff_map _ _ _⟩
  · change normalizeAt j F = map realMap (normalizeAt j G)
    exact ht.symm.trans (congrArg (map realMap) hGT).symm

private theorem rational_signed_recognition {D : Diagram}
    (B : BandLattice) (P : ProbeOutsideBoard D (B.t + 1))
    (hH : OutsideDeterminant.HeightTwo P.profile) (hG : SectionGrid B P)
    {g : Lambda} (hg0 : g ≠ 0) (hg : ∀ i : Fin B.t, P.entry i.succ i.castSucc = g)
    (hEnds : EndWords B (stripCuts P)) (j : ℕ+) (hj : (j : ℕ) = B.a + B.m)
    {r : ℚ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (hTop : (signedQuotient B P 1 r).coeff (Finsupp.single j 1) ≠ 0)
    (hI : IntegralPolynomial (normalizeAt j (signedQuotient B P 1 r))) :
    ∃ J : Diagram, Plan.IsRibbon J ∧ J.card = B.a + B.m ∧
      normalizeAt j (signedQuotient B P 1 r) = normalizeAt j (cellSchur J) := by
  let e : ℚ := (-1) ^ P.rows
  let T := e • signedQuotient B P 1 r
  have he : e ≠ 0 := pow_ne_zero _ (by norm_num)
  have hsign : (-1 : Lambda) ^ P.rows = C e := by simp [e]
  have hee : e * e = 1 := by
    dsimp only [e]
    rw [← mul_pow]
    norm_num
  have hRaw := (signed_quotient_spec B P hH hG hg0 hg hEnds 1 r).1
  have hQuot : mixedOp 1 r B.shift (cellSchur D) = g ^ B.t * T := by
    have h := congrArg (C e * ·) hRaw
    rw [hsign, ← mul_assoc, ← C_mul, hee, C_1, one_mul] at h
    change _ = g ^ B.t * (e • signedQuotient B P 1 r)
    rw [MvPolynomial.smul_eq_C_mul]
    exact h.trans (mul_left_comm _ _ _)
  have hT : T.coeff (Finsupp.single j 1) ≠ 0 := by
    change (e • signedQuotient B P 1 r).coeff _ ≠ 0
    rw [coeff_smul, smul_eq_mul]
    exact mul_ne_zero he hTop
  have hNorm : normalizeAt j T = normalizeAt j (signedQuotient B P 1 r) :=
    normalizeAt_smul j he
  have hIT : IntegralPolynomial (normalizeAt j T) := hNorm.symm ▸ hI
  obtain ⟨hFirst, hLast⟩ := hEnds.complements 1 r
  obtain ⟨J, hJ, hCard, c, hc, hJR⟩ := probe_realize_of_actual_pencil B P hH hG hg0 hg
    1 r hr₀ hr₁ hEnds hFirst hLast hj hQuot hT hIT
  have h := congrArg (normalizeAt j) hJR
  rw [normalizeAt_smul j hc] at h
  exact ⟨J, hJ, hCard, hNorm.symm.trans h⟩

private theorem integral_top_normalized_ribbon {J : Diagram} (hJ : Plan.IsRibbon J)
    {j : ℕ+} (hj : span J = (j : ℕ)) :
    RealIntegral (normalizeAt j (map realMap (cellSchur J))) := by
  obtain ⟨Z, hZ⟩ := integral_witness (integral_polynomial_cell_schur hJ.1.1)
  have hZ' : map realMap (cellSchur J) = map (Int.castRingHom ℝ) Z := by
    rw [← hZ, MvPolynomial.map_map,
      show realMap.comp (Int.castRingHom ℚ) = Int.castRingHom ℝ from Subsingleton.elim _ _]
  have hTop := actual_ribbon_window_top_sign hJ hj j.pos
  rw [windowRename, ← Finsupp.mapDomain_single (f := fun k : ℕ+ => (k : ℕ)),
    coeff_rename_mapDomain _ PNat.coe_injective] at hTop
  rw [← normalizeAt_map]
  rcases hTop with h | h
  · rw [normalizeAt, h, inv_one, one_smul, hZ']
    exact ⟨Z, rfl⟩
  · rw [normalizeAt, h, inv_neg, inv_one, neg_one_smul, map_neg, hZ']
    exact ⟨-Z, map_neg _ _⟩

private theorem actual_real_recognition {D : Diagram}
    (B : BandLattice) (P : ProbeOutsideBoard D (B.t + 1))
    (hH : OutsideDeterminant.HeightTwo P.profile) (hG : SectionGrid B P)
    {g : Lambda} (hg0 : g ≠ 0) (hg : ∀ i : Fin B.t, P.entry i.succ i.castSucc = g)
    (hEnds : EndWords B (stripCuts P)) (j : ℕ+) (hj : (j : ℕ) = B.a + B.m)
    {Q θ : ℝ} (hθ : 0 < θ) (hθQ : θ < Q) :
    0 < (signedProbeRay B P Q θ).coeff (Finsupp.single j 1) ∧
      (RealIntegral (normalizeAt j (signedProbeRay B P Q θ)) ↔
        ∃ J : Diagram, Plan.IsRibbon J ∧ J.card = B.a + B.m ∧
          normalizeAt j (signedProbeRay B P Q θ) =
            normalizeAt j (map realMap (cellSchur J))) := by
  let A := signedQuotient B P 1 0
  let F := signedQuotient B P 1 1
  obtain ⟨hA, hF⟩ := signed_basis_tops B P hH hG hg0 hg hEnds j hj
  have hA' : 0 < (map realMap A).coeff (Finsupp.single j 1) := by
    rw [coeff_map]
    change (0 : ℝ) < (A.coeff (Finsupp.single j 1) : ℝ)
    exact_mod_cast hA
  have hF' : 0 ≤ (map realMap F).coeff (Finsupp.single j 1) := by
    rw [coeff_map]
    change (0 : ℝ) ≤ (F.coeff (Finsupp.single j 1) : ℝ)
    exact_mod_cast hF
  exact ⟨coeff_blend_pos j hA' hF' hθ.le hθQ, by
    constructor
    · intro hi
      have hQ := hθ.trans hθQ
      let s := θ / Q
      have hs₀ : 0 < s := div_pos hθ hQ
      have hs₁ : s < 1 := (div_lt_iff₀ hQ).mpr (by simpa only [one_mul] using hθQ)
      have hQθ : Q * s = θ := by
        dsimp [s]
        field_simp
      have hBlend : signedProbeRay B P Q θ =
          Q • ((1 - s) • map realMap A + s • map realMap F) := by
        rw [smul_add, smul_smul, smul_smul, mul_sub, mul_one, hQθ, signedProbeRay]
      have hNorm : normalizeAt j (signedProbeRay B P Q θ) =
          normalizeAt j ((1 - s) • map realMap A + s • map realMap F) := by
        rw [hBlend, normalizeAt_smul j hQ.ne']
      rw [hNorm] at hi
      obtain ⟨r, hr₀, hr₁, hrI, hMatch⟩ := integral_real_blend hA hF hs₀ hs₁ hi
      have hrat := signed_quotient_interp B P hH hG hg0 hg hEnds 1 r
      change signedQuotient B P 1 r = (1 - r) • A + r • F at hrat
      have hrtop : 0 < (signedQuotient B P 1 r).coeff (Finsupp.single j 1) := by
        rw [hrat]
        exact coeff_blend_pos j hA hF hr₀.le hr₁
      rw [← hrat] at hrI hMatch
      obtain ⟨J, hJ, hCard, hJR⟩ := rational_signed_recognition B P hH hG hg0 hg hEnds j hj
        hr₀ hr₁ hrtop.ne' hrI
      refine ⟨J, hJ, hCard, hNorm.trans (hMatch.trans ?_)⟩
      rw [hJR, normalizeAt_map]
    · rintro ⟨J, hJ, hCard, hEq⟩
      rw [hEq]
      exact integral_top_normalized_ribbon hJ (hJ.2.symm.trans (hCard.trans hj.symm))⟩

/-- `lem:two-window-recognition` on the actual discrete-source section grid.
The short quotient has positive signed top. Its normalized real polynomial is integral
exactly when it is the normalized Schur function of a ribbon of size `b + 1`. No chart
or endpoint-word hypothesis on the source is needed. -/
theorem two_window_recognition {D : Diagram}
    (B : BandLattice) (P : ProbeOutsideBoard D (B.t + 1))
    (hdis : CornerGluing.HasDiscreteInterior D) (hG : SectionGrid B P)
    (hm : B.m = 1)
    {p ρ : ℝ} (hρ : 0 < ρ) (hρp : ρ < p) :
    let j : ℕ+ := ⟨B.a + 1, Nat.succ_pos _⟩
    let F := signedProbeRay B P p ρ
    let K := ∑ i ∈ range (B.t + 1), B.k i
    let L := B.a * (K - 1)
    (-1 : MvPolynomial ℕ+ ℝ) ^ ((D.image Prod.fst).card - 1) *
      (p • map realMap (wDeriv L (cellSchur D)) + ρ • map realMap (pDeriv L (cellSchur D))) =
        (X 1 : MvPolynomial ℕ+ ℝ) ^ B.t * F ∧
    0 < F.coeff (Finsupp.single j 1) ∧
      (RealIntegral (normalizeAt j F) ↔
        ∃ J : Diagram, Plan.IsRibbon J ∧ J.card = B.a + 1 ∧
          normalizeAt j F = normalizeAt j (map realMap (cellSchur J))) := by
  have hH := OutsideDeterminant.heightTwo_of_discrete P.translation P.diagram_eq hdis
  have hg (i : Fin B.t) : P.entry i.succ i.castSucc = X 1 := by
    apply P.singleton_entry i.succ i.castSucc
    change outsideSink P i.castSucc = outsideSource P i.succ + 1
    have h := hG.band i
    rw [hm, Nat.cast_one] at h
    omega
  have hEnds := sourceEndWords hH hG hm
  have hSpec := signed_probe_ray_spec B P hH hG (X_ne_zero 1) hg hEnds p ρ
  have hL := shift_eq_of_total B (K := ∑ i ∈ range (B.t + 1), B.k i) rfl
  let j : ℕ+ := ⟨B.a + 1, Nat.succ_pos _⟩
  have hj : (j : ℕ) = B.a + B.m := by
    change B.a + 1 = B.a + B.m
    rw [hm]
  refine ⟨?_, ?_⟩
  · simpa only [hL, map_X] using hSpec
  · simpa only [hm] using actual_real_recognition B P hH hG (X_ne_zero 1) hg hEnds j hj hρ hρp

/-- `lem:ribbon-end-recognition` on the actual uniform ribbon board. The literal endpoint
conditions supply the complementary pencils through `EndWords.complements`.
Top normalization is defined by the positive signed coefficient. -/
theorem ribbon_end_recognition {D V : Diagram}
    (B : BandLattice) (P : ProbeOutsideBoard D (B.t + 1))
    (hV : Plan.IsRibbon V) (hG : SectionGrid B P)
    (hComp : ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior D),
      cellSchur A = cellSchur V)
    (hBand : ∀ i : Fin B.t, P.entry i.succ i.castSucc = cellSchur V)
    (hEnd : EndWords B (stripCuts P)) {Q θ : ℝ} (hθ : 0 < θ) (hθQ : θ < Q) :
    let j : ℕ+ := ⟨B.a + B.m, by have := B.m_pos; omega⟩
    let F := signedProbeRay B P Q θ
    (-1 : MvPolynomial ℕ+ ℝ) ^ ((D.image Prod.fst).card - 1) *
      (Q • map realMap (wDeriv B.shift (cellSchur D)) +
        θ • map realMap (pDeriv B.shift (cellSchur D))) =
        (map realMap (cellSchur V)) ^ B.t * F ∧
    0 < F.coeff (Finsupp.single j 1) ∧
      (RealIntegral (normalizeAt j F) ↔
        ∃ J : Diagram, Plan.IsRibbon J ∧ J.card = B.a + B.m ∧
          normalizeAt j F = normalizeAt j (map realMap (cellSchur J))) := by
  have hCompRibbon (A : Diagram) (hA : A ∈ CornerGluing.edgeComponents
      (CornerGluing.diagramInterior D)) : Plan.IsRibbon A := by
    have hAc := CornerGluing.isConnectedSkew_component
      (CornerGluing.IsSkew.interior P.connected.1) hA
    have hs := hComp A hA
    exact ⟨hAc, (SkewGluing.card_eq_of_cellSchur_eq hV.1 hAc.1 hs).trans
      (hV.2.trans (span_eq_of_cellSchur_eq hAc hV.1 hs).symm)⟩
  have hH := heightTwo_of_board_components P hCompRibbon
  have hg := (irreducible_cellSchur_connected hV.1).ne_zero
  exact ⟨signed_probe_ray_spec B P hH hG hg hBand hEnd Q θ,
    actual_real_recognition B P hH hG hg hBand hEnd _ rfl hθ hθQ⟩

end SkewPeriodComparison.WindowRecognitionClosure
