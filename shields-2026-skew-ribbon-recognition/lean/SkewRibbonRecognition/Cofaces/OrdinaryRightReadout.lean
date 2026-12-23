/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.ZRightEmpty
import SkewRibbonRecognition.Cofaces.ThetaPointCofaceP

/-!
# Full right-coframe evaluation in the ordinary and empty amplified charts.

Formalizes `ph:ordinary-two-copy` in `shields-2026-skew-ribbon-recognition.tex`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison SkewCofactorIndependence
  SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap Matrix

private theorem ordinary_gfull_eq_mixedGt {D : Diagram} {y : ℤ} (hy : y ∈ betaY D) :
    gfullK hΛ (cellProfile D).2 y = mixedGt D y := by
  by_cases h0 : y = 0
  · rw [h0, gfullK_zero, mixedGt_eq_P]
    unfold mixedGtP
    rw [dite_eq_right]
    rintro ⟨j, hj⟩
    exact (properCols_pos _ j).ne' hj
  · obtain ⟨j, hj⟩ := (properCols_ex_iff (cellProfile D).2 y).mpr
      ⟨Endpoints.mem_betaY_iff.mp hy, h0⟩
    rw [mixedGt_eq_P, ← hj, mixedGtP_castSucc]
    exact (gfullK_castSucc hΛ _ j).trans (cofaceGK_hΛ_eq _ _)

set_option maxHeartbeats 800000 in
/-- The right adjugate compensator vanishes at every column below the final mark. -/
theorem ordinary_marked_gfull_below {μ : MarkedInner} (hl : μ.IsLegal) (hW : μ.W.Nonempty)
    (hca : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
    (g : ℤ → FractionRing Lambda) (hg0 : ∀ y, y ∉ ampCols μ t t → g y = 0)
    (hgeq : ∀ x ∈ ampRows μ s, letterOf Endpoints.fracLetters (x - t) +
      ∑ y ∈ ampCols μ t t, g y * letterOf Endpoints.fracLetters (x - y) = 0) :
    ∀ y ∈ betaY (twoCopy μ), y < 2 * μ.period →
      gfullK hΛ (cellProfile (twoCopy μ)).2 y =
        (g y + if y = t then 1 else 0) * mixedGt (twoCopy μ) t := by
  classical
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, hts, hv1, hvr, hsp, -⟩ := ordWords hl hW hca hph
  obtain ⟨er, ec, her, hec, hsub, uA, uB, uK, o, τ, ho0, hτN, ho', hτ', hvo, hwτ, hR, hL, hprodR, -⟩ :=
    ordinary_twoCopy_coframes_norm hl hW hca hph
  set ρ := tcRow μ s with hρ
  set κ := tcCol μ t with hκ
  set P := (cellProfile (twoCopy μ)).2 with hP
  set Dm := twoCopyBlocks (fromBlocks (valA Endpoints.fracLetters ρ κ) 0
      (valX Endpoints.fracLetters ρ κ) (valB Endpoints.fracLetters ρ κ))
      (valD₁ Endpoints.fracLetters ρ κ) (valE₂ Endpoints.fracLetters ρ κ)
      (valE₁ Endpoints.fracLetters ρ κ) (valK₀ Endpoints.fracLetters ρ κ) with hDm
  set bb := valb Endpoints.fracLetters ρ κ with hbb
  have hunit : IsUnit Dm.det := by
    rw [hDm, det_two_copy_blocks, det_fromBlocks_zero₁₂]
    exact ((uA.mul uB).pow 2).mul uK
  -- entries of `Dm`
  have hentry : ∀ x y, Dm x y = letterOf Endpoints.fracLetters (ρ (Sum.inl x) - κ (Sum.inl y)) := by
    intro x y
    have := congrFun (congrFun hsub (Sum.inl x)) (Sum.inl y)
    simp only [Matrix.submatrix_apply, fullMatrixOf, Matrix.of_apply, betaDiagramOf, her, hec,
      bordered, fromBlocks_apply₁₁] at this
    exact this.symm
  -- the vector
  set vg : (((Fin (ordBp μ).card ⊕ Fin (ordBm μ).card) ⊕ (Fin (ordBp μ).card ⊕ Fin (ordBm μ).card))
      ⊕ Fin (ordBp μ).card) → FractionRing Lambda := fun x => g (κ (Sum.inl x)) with hvg
  have hsol : Dm *ᵥ vg = -bb := by
    ext x
    have hrow : ρ (Sum.inl x) ∈ ampRows μ s := by
      rw [ampRows_eq_betaX_twoCopy hl hW hca hph, ← tcRow_range hl hW hca hph]
      refine ⟨⟨_, rfl⟩, fun he => ?_⟩
      have : ρ (Sum.inl x) = ρ (Sum.inr ()) := by rw [he]; rfl
      exact Sum.inl_ne_inr (tcRow_injective hl hW hca hph this)
    have := hgeq _ hrow
    have himg : (Finset.univ.image fun y => κ (Sum.inl y)) = ampCols μ t t := by
      ext e
      rw [ampCols_eq_betaY_twoCopy hl hW hca hph, ← tcCol_range hl hW hca hph]
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨y, rfl⟩
        refine ⟨⟨_, rfl⟩, fun he => ?_⟩
        have : κ (Sum.inl y) = κ (Sum.inr ()) := by rw [he]; rfl
        exact Sum.inl_ne_inr (tcCol_injective hl hW hca hph this)
      · rintro ⟨⟨(y | u), rfl⟩, hne⟩
        · exact ⟨y, rfl⟩
        · exact absurd rfl hne
    rw [← himg, Finset.sum_image (fun a _ b _ hab =>
      Sum.inl_injective (tcCol_injective hl hW hca hph hab))] at this
    simp only [Matrix.mulVec, dotProduct, hentry, hvg, Pi.neg_apply, hbb, valb]
    have e : ρ (Sum.inl x) - κ portIdx = ρ (Sum.inl x) - t := rfl
    rw [e]
    rw [eq_neg_iff_add_eq_zero, add_comm]
    convert this using 2
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  have hv0 : ∀ x, borderRight Dm bb (Sum.inl x) = vg x := by
    intro x
    have h1 : Dm⁻¹ *ᵥ (Dm *ᵥ vg) = vg := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
    rw [hsol, Matrix.mulVec_neg] at h1
    simp only [borderRight, Sum.elim_inl, Pi.neg_apply]
    rw [← h1]; simp
  have hno : borderRight Dm bb o = g 0 + (if t = 0 then 1 else 0) := by
    rcases ho' with rfl | ⟨a, rfl⟩
    · have ht' : t = 0 := by
        have := ho0; simp only [hκ, tcCol, portIdx, Sum.elim_inr] at this; omega
      rw [ite_eq_left ht']
      have : g 0 = 0 := hg0 0 (fun hm => by
        have := (ampCols_eq_betaY_twoCopy hl hW hca hph 0).mp hm; omega)
      rw [this, zero_add]; rfl
    · have ht' : t ≠ 0 := by
        intro h
        have : κ (firstIdx (Sum.inl a)) = κ portIdx := by
          rw [ho0]; simp only [hκ, tcCol, portIdx, Sum.elim_inr]; omega
        exact absurd (tcCol_injective hl hW hca hph this) (by simp [firstIdx, portIdx])
      rw [ite_eq_right ht', add_zero]
      have := hv0 (Sum.inl (Sum.inl (Sum.inl a)))
      rw [show (firstIdx (Sum.inl a) : OrdIdx μ) = Sum.inl (Sum.inl (Sum.inl (Sum.inl a))) from rfl,
        this]
      simp only [hvg]
      rw [show κ (Sum.inl (Sum.inl (Sum.inl (Sum.inl a)))) = 0 from ho0]
  intro y hy hyr
  by_cases hyt : y = t
  · subst y
    rw [ordinary_gfull_eq_mixedGt hy, ite_eq_left rfl, hg0 t (fun h =>
      ((ampCols_eq_betaY_twoCopy hl hW hca hph _).mp h).2 rfl), zero_add, one_mul]
  rw [ite_eq_right hyt, add_zero]
  by_cases hy0 : y = 0
  · subst y
    rw [gfullK_zero]
    simpa only [hno, ite_eq_right (Ne.symm hyt), add_zero] using hprodR.symm
  obtain ⟨j, hj⟩ := (properCols_ex_iff P y).mpr ⟨Endpoints.mem_betaY_iff.mp hy, hy0⟩
  obtain ⟨z, hz⟩ := (tcCol_range hl hW hca hph y).mpr hy
  obtain ⟨x, rfl⟩ : ∃ x, z = Sum.inl (Sum.inl x) := by
    rcases z with (z | z) | z
    · exact ⟨z, rfl⟩
    · have hlow : 0 ≤ decList (ordCp μ t) (ordBp μ).card z :=
        (ordLists_bounds hl hW hca hph).2.2.1 z |>.1
      change 2 * μ.period + decList (ordCp μ t) (ordBp μ).card z = y at hz
      omega
    · change t = y at hz
      exact absurd hz.symm hyt
  have hecj : ec (Sum.inl (Sum.inl x)) = j.castSucc := P.zeta_strictAnti.injective (by
    rw [hec, hκ, hz]; exact hj.symm)
  have hvr := hR j x hecj
  rw [coframeVec_frac_eq P j, hno, hv0 (Sum.inl x)] at hvr
  change cofaceG P j = g (tcCol μ t (Sum.inl (Sum.inl x))) / _ at hvr
  rw [hz] at hvr
  have h0 : g 0 + (if t = 0 then 1 else 0) ≠ 0 := fun h => by
    have e := hprodR
    rw [hno, h, zero_mul] at e
    exact zero_ne_one e
  have hmul : (g 0 + (if t = 0 then 1 else 0)) * mixedGt (twoCopy μ) t = 1 := hno ▸ hprodR
  have hval : gfullK hΛ P y = cofaceG P j := by
    have hj' : P.zeta j.castSucc = y := hj
    rw [← hj', gfullK_castSucc, cofaceGK_hΛ_eq]
  rw [hval, hvr]
  apply (div_eq_iff h0).mpr
  calc
    g y = g y * ((g 0 + (if t = 0 then 1 else 0)) * mixedGt (twoCopy μ) t) := by rw [hmul, mul_one]
    _ = _ := by ring

/-- With an empty finer the true zero column is returned, so there is no right correction. -/
theorem ordinary_empty_gfull {μ : MarkedInner} (hl : μ.IsLegal) (hW : μ.W = ∅)
    (g : ℤ → FractionRing Lambda) (hg0 : ∀ y, y ∉ ampCols μ 0 0 → g y = 0)
    (hgeq : ∀ x ∈ ampRows μ 0, hΛ (x - 0) +
      ∑ y ∈ ampCols μ 0 0, g y * hΛ (x - y) = 0) :
    ∀ y ∈ betaY (twoCopy μ),
      gfullK hΛ (cellProfile (twoCopy μ)).2 y = g y + if y = 0 then 1 else 0 := by
  classical
  obtain ⟨hc, hv0, -, -, -⟩ := empty_words hl hW
  have hp : μ.HasPhases 0 0 := Or.inl ⟨hW, rfl, rfl⟩
  have hZ := isConnectedSkew_twoCopy hl
  let P := (cellProfile (twoCopy μ)).2
  intro y hy
  by_cases hy0 : y = 0
  · subst y
    rw [gfullK_zero, ite_eq_left rfl, hg0 0 (fun hm =>
      ((ampCols_eq_betaY_twoCopyH hl hc hp 0).mp hm).2 rfl), zero_add]
  obtain ⟨j, hj⟩ := (properCols_ex_iff P y).mpr ⟨Endpoints.mem_betaY_iff.mp hy, hy0⟩
  have he := cofaceG_of_ext_solution P g (ampCols μ 0 0) (ampRows μ 0)
    (fun x => by rw [ampCols_eq_betaY_twoCopyH hl hc hp, Endpoints.mem_betaY_iff]) hg0
    (fun i => by
      rw [ampRows_eq_betaX_twoCopyH hl hc hp]
      refine ⟨Endpoints.mem_betaX_iff.mpr ⟨i.succ, rfl⟩, ?_⟩
      have := P.xi_strictAnti (Fin.succ_pos i)
      have hN := span_eq_xi_zero hZ
      have hsp := span_twoCopy hl
      change _ = P.xi 0 at hN
      omega) hgeq j
  have hj' : P.zeta j.castSucc = y := hj
  change gfullK hΛ P y = _
  rw [ite_eq_right hy0, add_zero, ← hj', gfullK_castSucc, cofaceGK_hΛ_eq]
  exact he

/-- A two-copy numerator coefficient is the convolution of the full right chart up to that
coefficient. Factors on the final mark contribute zero at degrees below the final period. -/
theorem ordinary_numerator_of_gfull {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a)
    {s t a : ℤ} (hp : μ.HasPhases s t) (ha : a < 2 * μ.period)
    (g : ℤ → FractionRing Lambda) (hgt : g t = 0) {N : FractionRing Lambda}
    (hg : ∀ y ∈ betaY (twoCopy μ), y < 2 * μ.period →
      gfullK hΛ (cellProfile (twoCopy μ)).2 y = (g y + if y = t then 1 else 0) * N)
    (ht : t ∈ betaY (twoCopy μ)) :
    cofaceP (cellProfile (twoCopy μ)).2 a =
      (hΛ (a - t) + ∑ y ∈ ampCols μ t t, g y * hΛ (a - y)) * N := by
  classical
  have hA : betaY (twoCopy μ) = insert t (ampCols μ t t) := by
    ext y
    rw [Finset.mem_insert, ampCols_eq_betaY_twoCopyH hl hc hp]
    by_cases h : y = t
    · subst y; simp [ht]
    · simp [h]
  have htA : t ∉ ampCols μ t t := fun h => ((ampCols_eq_betaY_twoCopyH hl hc hp _).mp h).2 rfl
  rw [cofaceP_eq_gfull_sum, show Finset.univ.image (cellProfile (twoCopy μ)).2.zeta =
    betaY (twoCopy μ) from rfl]
  have hsum : ∑ y ∈ betaY (twoCopy μ), gfullK hΛ (cellProfile (twoCopy μ)).2 y * hΛ (a - y) =
      ∑ y ∈ betaY (twoCopy μ), (g y + if y = t then 1 else 0) * hΛ (a - y) * N := by
    refine Finset.sum_congr rfl fun y hy => ?_
    by_cases h : y < 2 * μ.period
    · rw [hg y hy h]; ring
    · rw [hΛ_of_neg (show a - y < 0 by omega), mul_zero, mul_zero, zero_mul]
  rw [hsum, ← Finset.sum_mul, hA, Finset.sum_insert htA, hgt, ite_eq_left rfl, zero_add, one_mul]
  congr 2
  exact Finset.sum_congr rfl fun y hy => by
    rw [ite_eq_right ((ampCols_eq_betaY_twoCopyH hl hc hp _).mp hy).2, add_zero]

end SkewRibbonRecognition
