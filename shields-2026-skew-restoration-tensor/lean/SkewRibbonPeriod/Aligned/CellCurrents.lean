-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/CellCurrents.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/CellCurrents.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/CellCurrents.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.FineCurrent

/-!
# `CellOnlyCurrents`

Formalizes the two current identities of `shields-2026-skew-ribbon-period.tex`, section "Integral
cuts with a cell-only proper interior", "Application to the original aligned comparison"
(`app:cell-cut`): `V_L Q_C = m h_1^{c-a} P` and `δ_L Q_C = α h_1^{c-a} P` with integers `m ≠ 0`
and `α`.  The route is summarized in `SkewRibbonPeriod.Aligned.FineCurrent`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.Plan SkewMarkedFactor MvPolynomial

/-- The common core: from a source current `𝓝_ω(D) X_s = C a (ABC)^{M-1} s_E` and a fine current
`𝓝_η(C) X_s = C e ξ^j Φ_η(Y)`, the coarse output `Y` is `C r h_1^{c-a} P`. -/
theorem current_ratio {η : MarkedInner} (hηl : η.IsLegal) (ho : η.IsOrdinary)
    {Nω Nη ABCM sE sEm κF T sU L σ cR s1 s2 Xs Y P : Lambda} {a e : ℚ} {j c a' : ℕ}
    (hNω : Nω ≠ 0) (hsU : sU ≠ 0) (hcR : cR ≠ 0) (hs2 : s2 = 1 ∨ s2 = -1) (he : e ≠ 0)
    (hcRl : cR ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η.period.toNat})
    (hNηl : Nη ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η.period.toNat})
    (hTl : T ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η.period.toNat})
    (hs1l : s1 ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η.period.toNat})
    (hσl : σ ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η.period.toNat})
    (hsU1 : compositionMap η (X 1) = sU) (hP0 : P ≠ 0) (hac : a' ≤ c)
    (hsrc : Nω * Xs = C a * ABCM * sE)
    (hfine : Nη * Xs = C e * xi η ^ j * compositionMap η Y)
    (hcorner : sEm * ABCM = s1 * Nω * κF)
    (hκ : κF = T * sU ^ c)
    (hder : L * (σ * sEm) = s2 * sU ^ a' * cR)
    (hΦP : compositionMap η P = L * sE) :
    ∃ r : ℚ, Y = C r * ((X 1 : Lambda) ^ (c - a') * P) := by
  have hW0 : (X 1 : Lambda) ^ (c - a') * P ≠ 0 := mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) hP0
  have hξl := Subalgebra.pow_mem _ (xi_mem_supported hηl ho) j
  have hs2l : s2 ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η.period.toNat} := by
    rcases hs2 with rfl | rfl
    · exact Subalgebra.one_mem _
    · exact Subalgebra.neg_mem _ (Subalgebra.one_mem _)
  have hs20 : s2 ≠ 0 := by rcases hs2 with rfl | rfl <;> simp
  refine eq_C_mul_of_image_ratio hηl hW0
    (ℓ₁ := s2 * cR * C e * xi η ^ j) (ℓ₂ := s1 * C a * σ * Nη * T)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hs20 hcR) (by simpa using he))
      (pow_ne_zero _ (xi_ne_zero hηl.readoutLegal ho)))
    (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hs2l hcRl)
      (C_mem_supported' _ _)) hξl)
    (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _
      (Subalgebra.mul_mem _ hs1l (C_mem_supported' _ _)) hσl) hNηl) hTl) ?_
  have hsplit : sU ^ c = sU ^ a' * sU ^ (c - a') := by rw [← pow_add]; congr 1; omega
  have hW : compositionMap η ((X 1 : Lambda) ^ (c - a') * P) = sU ^ (c - a') * (L * sE) := by
    rw [map_mul, map_pow, hsU1, hΦP]
  rw [hW]
  have hEQA : Nω * (C e * xi η ^ j * compositionMap η Y) = Nη * (C a * ABCM * sE) := by
    rw [← hfine, ← hsrc]; ring
  have hcan : Nω * sU ^ a' ≠ 0 := mul_ne_zero hNω (pow_ne_zero _ hsU)
  apply mul_left_cancel₀ hcan
  rw [hκ, hsplit] at hcorner
  linear_combination (-(Nω * C e * xi η ^ j * compositionMap η Y)) * hder +
    (L * σ * sEm) * hEQA + (Nη * C a * sE * L * σ) * hcorner

theorem boardQ_eq_cellSchur {n' : ℕ} (Pc : Profile n') {Cd : Diagram} {v : ℤ × ℤ}
    (hv : Cd = translate v Pc.cells) :
    boardQ Pc.xi Pc.zeta = (-1) ^ n' * cellSchur Cd := by
  unfold boardQ
  rw [boardDet_profile, hv, cellSchur_translate, cellSchur_cells]
  simp

/-- **`CellOnlyCurrents`.** -/
theorem cellOnly_currents : CellOnlyCurrents := by
  intro n F H χ χ' k b u P L R hset hyp hRk hdata hdist hnc a hderP n' Pc v hv
  have hyp' := hyp
  obtain ⟨hχ, hχ', ⟨t, ht⟩, ⟨t', ht'⟩, hFH, hrib, hD2, hk, hp, hw, hu, hbk, huq⟩ := hyp'
  have hχ0 := hχ
  obtain ⟨hDc, -, hE2, hωl⟩ := hχ0
  obtain ⟨hCc, hCc2, hU2, hηl⟩ := hχ'
  have hdata' := hdata
  obtain ⟨hPprim, hPirr, hPspan, hPdeg, -, hL0, hLprim, hLlow, hΦP⟩ := hdata'
  set ω := χ.ω with hωdef
  set η := χ'.ω with hηdef
  set Cd := χ'.D with hCddef
  set M := χ.D.card with hM
  have hs : cellSchur (ω.compose χ.D) = cellSchur (η.compose Cd) := by
    have := hFH
    rw [ht, ht', cellSchur_translate, cellSchur_translate] at this
    exact this
  have ho : η.IsOrdinary := isOrdinary_of_not_distinct hηl hdist
  have hθ : readoutOffset η = 0 := readoutOffset_eq_zero hηl hdist
  have hq0 : 0 < η.period := hηl.period_pos
  have hper : ω.period.toNat = k * η.period.toNat := by
    have e : ω.period = (k : ℤ) * η.period := hp
    rw [e, Int.toNat_mul (by positivity) hq0.le]; simp
  have hspan : span ω.E = R * η.period.toNat + η.width := by
    have h1 := hωl.1.span_eq
    have h2 : (ω.period : ℤ) = (ω.period.toNat : ℤ) := (Int.toNat_of_nonneg hωl.period_pos.le).symm
    have e : ((span ω.E : ℕ) : ℤ) = (R * η.period.toNat + η.width : ℕ) := by
      rw [h1, h2, hper, hRk, hu]
      rw [hw, show χ'.period = η.period from rfl]; push_cast; ring
    exact_mod_cast e
  have hE : IsConnectedSkew ω.E := hωl.1.1
  have hcell : ∀ Z ∈ edgeComponents (interior Cd), Z.card < 2 := fun Z hZ => by
    by_contra h2; exact hnc ⟨Z, hZ, by omega⟩
  set c := (edgeComponents (interior Cd)).card with hc
  -- `a ≤ c`, from the derivative stock
  obtain ⟨ε, Z, hε, hZ, -, hεP⟩ := derivative_stock F H χ χ' k b u P L R hyp hRk hdata
  have hZcell : (Z.map cellSchur).prod = (X 1 : Lambda) ^ Multiset.card Z := by
    rw [← Multiset.prod_replicate]
    congr 1
    rw [Multiset.eq_replicate]
    refine ⟨by simp, fun y hy => ?_⟩
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
    have hzI : z ∈ edgeComponents (interior Cd) := Multiset.mem_of_le hZ hz
    obtain ⟨x, hx⟩ := component_nonempty hzI
    have h1 : z.card = 1 := by have := hcell z hzI; have := Finset.card_pos.2 ⟨x, hx⟩; omega
    obtain ⟨y, hy⟩ := Finset.card_eq_one.1 h1
    rw [hy, cellSchur_singleton]
  have haZ : a = Multiset.card Z := by
    apply pow_eq_of_X_one
    rw [hZcell] at hεP
    rcases hε with rfl | rfl <;> rcases hderP with h | h
    · left; rw [← h]; simpa using hεP
    · right; rw [← neg_neg ((X 1 : Lambda) ^ a), ← h]; simpa using hεP
    · right; rw [← h, ← hεP]; simp
    · left; rw [← neg_neg ((X 1 : Lambda) ^ a), ← h, ← hεP]; simp
  have hac : a ≤ c := by
    rw [haZ]; have := Multiset.card_le_card hZ; simpa [hc, interior] using this
  -- the top-pivot derivative
  obtain ⟨cf, d, hc0, hcf, hd, -, -, hform⟩ := compositionMap_primitive_form hηl
  set x := pv (periodPNat η hηl) η.width R with hxdef
  have hxspan : (x : ℕ) = span ω.E := by rw [hspan, hxdef, pv_coe, periodPNat_coe]
  have hPs : P ∈ supported ℚ {k : ℕ+ | k ≤ R} := by
    rw [mem_supported]
    intro j hj
    have := le_genSpan (Finset.mem_coe.1 hj)
    rw [hPspan] at this
    exact_mod_cast this
  have hLs : L ∈ supported ℚ {k : ℕ+ | (k : ℕ) < periodPNat η hηl} := by
    refine supported_mono (fun j hj => ?_) hLlow
    simp only [Set.mem_ofPred_eq, periodPNat_coe] at hj ⊢
    exact hj
  have hdv := pderiv_aeval_top hcf hd R hPs
  rw [← hform, ← hform, hΦP, Derivation.leibniz, pderiv_pv_low hLs] at hdv
  simp only [smul_eq_mul, mul_zero, add_zero] at hdv
  have hcorner := CornerGluing.pderiv_cellSchur_corner (D := ω.E) hE x hxspan
  rw [← cellSchur_eq_corner hE, cornerCellSchur_eq] at hcorner
  rw [hcorner] at hdv
  have hsU1 : compositionMap η (X 1) = cellSchur η.E := by
    have := compositionMap_h_one η; rwa [hPos_one] at this
  obtain ⟨s2, hs2, hQ⟩ : ∃ s2 : Lambda, (s2 = 1 ∨ s2 = -1) ∧
      compositionMap η (pderiv R P) = s2 * cellSchur η.E ^ a := by
    rcases hderP with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, map_pow, hsU1, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h, map_neg, map_pow, hsU1]; ring⟩
  rw [hQ] at hdv
  -- low factors
  have hlow : ∀ f : Lambda, f ∈ supported ℚ {k : ℕ+ | (k : ℕ) < periodPNat η hηl} →
      f ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η.period.toNat} := fun f hf => hf
  set T := (toCornerMark η).transportScalar (toCornerMark_isLegal hηl) Cd with hT
  have hTlow : T ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η.period.toNat} := by
    have h1 : (SkewCornerDescent.Matrix.polynomialSpan T : ℤ) < η.period := by
      have := (toCornerMark_isLegal hηl).transportScalar_span_lt Cd
      rwa [toCornerMark_period] at this
    apply isBelow_of_polynomialSpan_lt
    have : (η.period : ℤ) = (η.period.toNat : ℤ) := (Int.toNat_of_nonneg hq0.le).symm
    omega
  -- the corner relation, read on `H`
  have hcr := corner_relation hωl hDc hD2 hrib
  have hFH' : cellSchur (CornerGluing.diagramInterior (ω.compose χ.D)) =
      cellSchur (CornerGluing.diagramInterior (η.compose Cd)) := by
    have := interiorSchur_eq_of_cellSchur_eq (hωl.isConnectedSkew_compose hDc)
      (hηl.isConnectedSkew_compose hCc) hs
    rw [cornerCellSchur_eq, cornerCellSchur_eq] at this
    exact this
  rw [hFH', fine_corner_cells hηl hCc hCc2 hcell] at hcr
  -- the two currents, through `current_ratio`
  have hM1 : 1 ≤ M - 1 := by omega
  have hj1 : 1 ≤ (M - 1) * k := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hidx : (M - 1) * ω.period.toNat = ((M - 1) * k) * η.period.toNat := by
    rw [hper]; ring
  obtain ⟨aw, ah, haw, hsw, hsh⟩ := source_currents hχ hrib
  have hparent : cellSchur χ.parent = cellSchur (η.compose Cd) := hs
  rw [hidx, hparent] at hsw hsh
  obtain ⟨ew, hew, hfw⟩ := fine_weighted hηl ho hθ hCc hj1
  obtain ⟨eh, heh, hfh⟩ := fine_hall hηl ho hCc hj1
  have hNω := fullNormalizer_ne_zero hωl χ.D
  have hsU : cellSchur η.E ≠ 0 := (irreducible_cellSchur_connected hηl.1.1).ne_zero
  have hcR : cf R ≠ 0 := hc0 R
  have hcRl := hlow _ (hcf R)
  have hNηl := fullNormalizer_mem_supported hηl Cd
  have hs1l := neg_one_pow_mem_supported (signExponent ω χ.D)
    {k : ℕ+ | (k : ℕ) < η.period.toNat}
  have hσl := neg_one_pow_mem_supported ((ω.E.image Prod.fst).card - 1)
    {k : ℕ+ | (k : ℕ) < η.period.toNat}
  have hP0 : P ≠ 0 := hPirr.ne_zero
  have hqe : (η.period : ℚ) * ew ≠ 0 := by
    refine mul_ne_zero (by exact_mod_cast hq0.ne') ?_
    rcases hew with rfl | rfl <;> norm_num
  have heh0 : eh ≠ 0 := by rcases heh with rfl | rfl <;> norm_num
  obtain ⟨rw', hrw⟩ := current_ratio hηl ho hNω hsU hcR hs2 hqe hcRl hNηl hTlow hs1l hσl hsU1
    hP0 hac hsw hfw hcr rfl hdv hΦP
  obtain ⟨rh, hrh⟩ := current_ratio hηl ho hNω hsU hcR hs2 heh0 hcRl hNηl hTlow hs1l hσl hsU1
    hP0 hac hsh hfh hcr rfl hdv hΦP
  -- back to the board
  have hQC := boardQ_eq_cellSchur Pc hv
  have hW := wDeriv_eq_weightDer hj1
  have hH := pDeriv_eq_hallDer ((M - 1) * k)
  set W := (X 1 : Lambda) ^ (c - a) * P with hWdef
  have hsgn : ∀ (Dv : Derivation ℚ Lambda Lambda) (r : ℚ), Dv (cellSchur Cd) = C r * W →
      Dv (boardQ Pc.xi Pc.zeta) = C ((-1) ^ n' * r) * W := by
    intro Dv r h
    rw [hQC, Derivation.leibniz, derivation_eq_zero_pow (by simp) _, h]
    simp only [smul_eq_mul, mul_zero, add_zero, map_mul, map_pow, map_neg, map_one]
    ring
  have hVQ := hsgn _ rw' hrw
  have hδQ := hsgn _ rh hrh
  rw [hW] at hVQ
  rw [hH] at hδQ
  have hR1 : R ≠ 1 := by
    have h2 : 2 ≤ (R : ℕ) := by omega
    intro h; rw [h] at h2; simp at h2
  have hWder : pderiv R W = (X 1 : Lambda) ^ c ∨ pderiv R W = -(X 1 : Lambda) ^ c := by
    rw [hWdef, pderiv_X_one_pow_mul hR1]
    have hpow : (X 1 : Lambda) ^ (c - a) * (X 1) ^ a = (X 1) ^ c := by
      rw [← pow_add]; congr 1; omega
    rcases hderP with h | h
    · left; rw [h, hpow]
    · right; rw [h, mul_neg, hpow]
  have hQint : IsInt (boardQ Pc.xi Pc.zeta) := by
    rw [hQC]
    exact IsInt.mul ⟨(-1) ^ n', by simp⟩ (isInt_of_integral (integral_polynomial_cell_schur hCc.1))
  obtain ⟨m, hm⟩ := int_of_smul (by rw [← hVQ]; exact isInt_weightDer hQint) hWder
  obtain ⟨α, hα⟩ := int_of_smul (by rw [← hδQ]; exact isInt_hallDer hQint) hWder
  refine ⟨m, α, ?_, ?_, ?_⟩
  · intro hm0
    rw [hm0, Int.cast_zero] at hm
    have hr0 : rw' = 0 := by
      rcases neg_one_pow_eq_or ℚ n' with h | h <;> rw [h] at hm <;> linarith
    rw [hr0, C_0, zero_mul] at hrw
    rw [hrw, map_zero, mul_zero] at hfw
    have hX0 := (mul_eq_zero.1 hfw).resolve_left (fullNormalizer_ne_zero hηl Cd)
    rw [hX0, mul_zero] at hsw
    obtain ⟨hA, hB, hC'⟩ := normalizers_ne_zero hωl.readoutLegal
    exact mul_ne_zero (mul_ne_zero (by simpa using haw)
      (pow_ne_zero _ (mul_ne_zero (mul_ne_zero hA hB) hC')))
      (irreducible_cellSchur_connected hE).ne_zero hsw.symm
  · rw [hVQ, ← hm, smul_eq_C_mul]; rfl
  · rw [hδQ, ← hα, smul_eq_C_mul]; rfl

end SkewRibbonPeriod
