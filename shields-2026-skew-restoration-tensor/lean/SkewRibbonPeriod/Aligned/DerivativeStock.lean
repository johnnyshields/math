-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/DerivativeStock.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/DerivativeStock.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/DerivativeStock.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.FullImage
import CornerGluing.CornerTransport
import CornerGluing.TransportFactors

/-!
# The derivative stock of the full image

Formalizes `shields-2026-skew-ribbon-period.tex`, "Aligned reconstruction before minimality"
(`app:aligned`), `lem:derivative-stock`.

Differentiate `Φ_η(P) = L s_E` at the top pivot `h_{N_E}`: `Φ_η(∂_{h_R} P) c_R = ± L s_{E^-}`.
The proper corner `s_{E^-} = Θ_s C_s` divides the corner `s_{F^-}` of the ribbon source, which is
the transport scalar of `ω` alone; that corner equals `s_{H^-}`, which corner transport writes as a
transport scalar below `q` times the functions `s_{Z ∘_η U}` of the components `Z` of `C^-`.  Since
`Φ_η(s_Z) = N_Z s_{Z ∘_η U}` with `N_Z` below `q`, `Φ_η(∂P)` divides a low multiple of
`Φ_η(∏ s_Z)`, and triangularity of `Φ_η` gives `∂P ∣ ∏ s_Z`.  Each `s_Z` is prime, so `∂P` is a
unit times a sub-product, and primitivity of both images fixes the unit as a sign.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial

/-- The fine row map is injective. -/
theorem compositionMap_injective {η : MarkedInner} (hη : η.IsLegal) :
    Function.Injective (compositionMap η) := by
  obtain ⟨hdiag, hoff⟩ := freshPivotCoefficient hη
  have hform : compositionMap η = aeval (fun j => compositionMap η (X j)) :=
    MvPolynomial.aeval_unique (compositionMap η)
  rw [hform, ← pivotSub_comp_pivotEmb (p := periodPNat η hη) (w := η.width)]
  exact (pivotSub_injective hdiag hoff).comp pivotEmb_injective

/-- **Triangular cancellation.**  If `Φ_η(A)` divides a pivot-free multiple of `Φ_η(B)`, then
`A ∣ B`. -/
theorem dvd_of_image_dvd {η : MarkedInner} (hη : η.IsLegal) {A B ℓ : Lambda} (hB : B ≠ 0)
    (hℓ0 : ℓ ≠ 0) (hℓ : ∀ j, ℓ.degreeOf (pv (periodPNat η hη) η.width j) = 0)
    (h : compositionMap η A ∣ ℓ * compositionMap η B) : A ∣ B := by
  have hinj := compositionMap_injective hη
  have hΦB : compositionMap η B ≠ 0 := fun h0 => hB (hinj (h0.trans (map_zero _).symm))
  have hA : A ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_dvd_iff] at h
    exact mul_ne_zero hℓ0 hΦB h
  obtain ⟨A', B', g, hrel, hgA, hgB⟩ := UniqueFactorizationMonoid.exists_reduced_factors' A B hB
  have hg0 : g ≠ 0 := left_ne_zero_of_mul (hgB ▸ hB)
  have hA'0 : A' ≠ 0 := right_ne_zero_of_mul (hgA ▸ hA)
  have hΦg : compositionMap η g ≠ 0 := fun h0 => hg0 (hinj (h0.trans (map_zero _).symm))
  have hB'0 : compositionMap η B' ≠ 0 := by
    intro h0
    apply hΦB
    rw [← hgB, map_mul, h0, mul_zero]
  have h' : compositionMap η A' ∣ ℓ * compositionMap η B' := by
    rw [← hgA, ← hgB, map_mul, map_mul, mul_left_comm] at h
    exact (mul_dvd_mul_iff_left hΦg).1 h
  obtain ⟨a, b, c, hrel2, h1, h2⟩ := UniqueFactorizationMonoid.exists_reduced_factors'
    (compositionMap η A') (compositionMap η B') hB'0
  have hc0 : c ≠ 0 := left_ne_zero_of_mul (h2 ▸ hB'0)
  have hΦA' : compositionMap η A' ≠ 0 := fun h0 => hA'0 (hinj (h0.trans (map_zero _).symm))
  have ha0 : a ≠ 0 := right_ne_zero_of_mul (h1 ▸ hΦA')
  have hcfree : ∀ j, c.degreeOf (pv (periodPNat η hη) η.width j) = 0 := fun j =>
    image_common_divisor_pivot_free hη hrel ⟨a, h1.symm⟩ ⟨b, h2.symm⟩ j
  have ha : a ∣ ℓ := by
    rw [← h1, ← h2, mul_left_comm] at h'
    exact hrel2.dvd_of_dvd_mul_right ((mul_dvd_mul_iff_left hc0).1 h')
  have hafree : ∀ j, a.degreeOf (pv (periodPNat η hη) η.width j) = 0 := by
    intro j
    obtain ⟨m, hm⟩ := ha
    have hm0 : m ≠ 0 := right_ne_zero_of_mul (hm ▸ hℓ0)
    have := hℓ j
    rw [hm, degreeOf_mul_eq ha0 hm0] at this
    omega
  -- `A'` is constant
  have hvars : ¬ A'.vars.Nonempty := by
    intro hv
    obtain ⟨R', hd1, hab⟩ := exists_top_index hv
    obtain ⟨hdiag, hoff⟩ := freshPivotCoefficient hη
    have hform : compositionMap η = aeval (fun j => compositionMap η (X j)) :=
      MvPolynomial.aeval_unique (compositionMap η)
    obtain ⟨htop, -⟩ := degreeOf_aeval_top hdiag hoff hA'0 hd1 hab
    rw [← hform, ← h1, degreeOf_mul_eq hc0 ha0, hcfree, hafree] at htop
    omega
  rw [Finset.not_nonempty_iff_eq_empty, vars_eq_empty_iff_eq_C] at hvars
  obtain ⟨a0, ha0'⟩ : ∃ a0, A' = C a0 := ⟨_, hvars⟩
  have hco : a0 ≠ 0 := fun h0 => hA'0 (by rw [ha0', h0, C_0])
  refine ⟨C a0⁻¹ * B', ?_⟩
  rw [← hgA, ← hgB, ha0', mul_assoc, ← mul_assoc (C _), ← C_mul, mul_inv_cancel₀ hco, C_1,
    one_mul]

/-- **Divisors of a product of primes** are associated to sub-products. -/
theorem exists_sub_of_dvd_prod {ι : Type*} (f : ι → Lambda) :
    ∀ (s : Multiset ι), (∀ x ∈ s, Prime (f x)) → ∀ {a : Lambda}, a ∣ (s.map f).prod →
      ∃ t ≤ s, Associated a (t.map f).prod := by
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    intro _ a ha
    refine ⟨0, le_rfl, ?_⟩
    simpa [associated_one_iff_isUnit] using isUnit_of_dvd_one (by simpa using ha)
  | cons x s ih =>
    intro hp a ha
    have hpx : Prime (f x) := hp x (Multiset.mem_cons_self _ _)
    have hps : ∀ y ∈ s, Prime (f y) := fun y hy => hp y (Multiset.mem_cons_of_mem hy)
    rw [Multiset.map_cons, Multiset.prod_cons] at ha
    by_cases hx : f x ∣ a
    · obtain ⟨a', rfl⟩ := hx
      obtain ⟨t, ht, hass⟩ := ih hps ((mul_dvd_mul_iff_left hpx.ne_zero).1 ha)
      refine ⟨x ::ₘ t, Multiset.cons_le_cons _ ht, ?_⟩
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact (Associated.refl _).mul_mul hass
    · have hrel : IsRelPrime a (f x) := (hpx.irreducible.isRelPrime_iff_not_dvd.2 hx).symm
      obtain ⟨t, ht, hass⟩ := ih hps (hrel.dvd_of_dvd_mul_left ha)
      exact ⟨t, ht.trans (Multiset.le_cons_self _ _), hass⟩

theorem isPrimitiveIntegral_multiset_prod {ι : Type*} (f : ι → Lambda) :
    ∀ (s : Multiset ι), (∀ x ∈ s, IsPrimitiveIntegral (f x)) →
      IsPrimitiveIntegral (s.map f).prod := by
  intro s
  induction s using Multiset.induction_on with
  | empty => intro _; simpa using isPrimitiveIntegral_one
  | cons x s ih =>
    intro h
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact (h x (Multiset.mem_cons_self _ _)).mul (ih fun y hy => h y (Multiset.mem_cons_of_mem hy))

/-- A polynomial below the period is free of every pivot. -/
theorem degreeOf_pv_eq_zero_of_low {η : MarkedInner} (hη : η.IsLegal) {f : Lambda}
    (hf : f ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η.period.toNat}) (j : ℕ+) :
    f.degreeOf (pv (periodPNat η hη) η.width j) = 0 := by
  apply degreeOf_eq_zero_of_notMem_supported hf
  have := le_pv (periodPNat η hη) η.width j
  simp only [Set.mem_ofPred_eq, not_lt, periodPNat_coe] at this ⊢
  omega

/-- The corner-library function of a skew diagram is its skew Schur function. -/
theorem cornerCellSchur_eq {D : Diagram} (hD : CornerGluing.IsSkew D) :
    CornerGluing.cellSchur D hD = cellSchur D :=
  (skewCellSchur_eq_corner hD).symm

/-- The child product of corner transport, read with the skew Schur functions. -/
theorem childProduct_eq {η : MarkedInner} (hη : (toCornerMark η).IsLegal) {C : Diagram}
    (hC : IsSkew C) :
    (toCornerMark η).childProduct hη C hC =
      ∏ Z ∈ edgeComponents (interior C), cellSchur (η.compose Z) := by
  unfold CornerGluing.MarkedInner.childProduct
  rw [← Finset.prod_attach (edgeComponents (interior C))]
  refine Finset.prod_congr rfl fun Z _ => ?_
  rw [cornerCellSchur_eq, toCornerMark_compose]

/-- **`lem:derivative-stock`.** -/
theorem derivative_stock : DerivativeStock := by
  intro F H χ χ' k b u P L R hyp hRk hdata
  obtain ⟨hχ, hχ', ⟨t, ht⟩, ⟨t', ht'⟩, hFH, hrib, hD2, hk, hp, hw, hu, hbk, huq⟩ := hyp
  obtain ⟨hDc, hDc2, hE2, hωl⟩ := hχ
  obtain ⟨hCc, hCc2, hU2, hηl⟩ := hχ'
  obtain ⟨hPprim, hPirr, hPspan, hPdeg, -, hL0, hLprim, hLlow, hΦP⟩ := hdata
  set ω := χ.ω with hωdef
  set η := χ'.ω with hηdef
  have hs : cellSchur (ω.compose χ.D) = cellSchur (η.compose χ'.D) := by
    have := hFH
    rw [ht, ht', cellSchur_translate, cellSchur_translate] at this
    exact this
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
  -- the pivot form of the fine row map
  obtain ⟨c, d, hc0, hc, hd, hcp, -, hform⟩ := compositionMap_primitive_form hηl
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
  -- differentiate at the top pivot
  have hder := pderiv_aeval_top hc hd R hPs
  rw [← hform, ← hform, hΦP, Derivation.leibniz, pderiv_pv_low hLs] at hder
  simp only [smul_eq_mul, mul_zero, add_zero] at hder
  have hcorner := CornerGluing.pderiv_cellSchur_corner (D := ω.E) hE x hxspan
  rw [← cellSchur_eq_corner hE, cornerCellSchur_eq] at hcorner
  rw [hcorner] at hder
  set sEm := cellSchur (CornerGluing.diagramInterior ω.E) with hsEm
  set σ : Lambda := (-1) ^ ((ω.E.image Prod.fst).card - 1) with hσ
  set Q := pderiv R P with hQ
  -- `hder : L * (σ * sEm) = Φ(Q) * c R`
  -- corner transport on both sides
  have hωC := toCornerMark_isLegal hωl
  have hηC := toCornerMark_isLegal hηl
  have hEm : sEm = (toCornerMark ω).normalTheta hωC * (toCornerMark ω).normalC hωC := by
    have := hωC.interiorSchur_single_normalization
    rw [cornerCellSchur_eq] at this
    exact this
  have hFm := hωC.corner_transport (D := χ.D) hDc hD2
  rw [cornerCellSchur_eq, toCornerMark_compose] at hFm
  have hchildF : (toCornerMark ω).childProduct hωC χ.D hDc.1 = 1 := by
    rw [childProduct_eq hωC hDc.1]
    have : interior χ.D = ∅ := hrib
    rw [this]
    simp [edgeComponents]
  rw [hchildF, mul_one] at hFm
  have hHm := hηC.corner_transport (D := χ'.D) hCc hCc2
  rw [cornerCellSchur_eq, toCornerMark_compose, childProduct_eq hηC hCc.1] at hHm
  have hFH' : cellSchur (CornerGluing.diagramInterior (ω.compose χ.D)) =
      cellSchur (CornerGluing.diagramInterior (η.compose χ'.D)) := by
    have := interiorSchur_eq_of_cellSchur_eq (hωl.isConnectedSkew_compose hDc)
      (hηl.isConnectedSkew_compose hCc) hs
    rw [cornerCellSchur_eq, cornerCellSchur_eq] at this
    exact this
  -- `s_{E^-}` divides the transport scalar of the ribbon source
  have hEdvd : sEm ∣ cellSchur (CornerGluing.diagramInterior (η.compose χ'.D)) := by
    rw [← hFH', hFm, hEm]
    unfold CornerGluing.MarkedInner.transportScalar
    have hint : CornerGluing.diagramInterior χ.D = ∅ := hrib
    have hspD :
        1 ≤ CornerGluing.span χ.D - CornerGluing.span (CornerGluing.diagramInterior χ.D) := by
      have : 0 < CornerGluing.span χ.D :=
        Finset.card_pos.2 (hDc.2.1.image CornerGluing.content)
      rw [hint]
      have h0 : CornerGluing.span (∅ : Diagram) = 0 := rfl
      omega
    obtain ⟨m, hm⟩ : ∃ m,
        CornerGluing.span χ.D - CornerGluing.span (CornerGluing.diagramInterior χ.D) = m + 1 :=
      ⟨_, (Nat.sub_add_cancel hspD).symm⟩
    rw [hm, pow_succ]
    exact ⟨(toCornerMark ω).normalA hωC ^ ((χ.D.image Prod.fst).card - 1 -
        ((CornerGluing.diagramInterior χ.D).image Prod.fst).card) *
      (toCornerMark ω).normalB hωC ^ ((χ.D.image Prod.snd).card - 1 -
        ((CornerGluing.diagramInterior χ.D).image Prod.snd).card) *
      (toCornerMark ω).normalC hωC ^ m, by ring⟩
  obtain ⟨Xc, hXc⟩ := hEdvd
  -- the low factors
  set T := (toCornerMark η).transportScalar hηC χ'.D with hT
  have hTlow : T ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η.period.toNat} := by
    have h1 : (SkewCornerDescent.Matrix.polynomialSpan T : ℤ) < η.period := by
      have := hηC.transportScalar_span_lt χ'.D
      rwa [toCornerMark_period] at this
    apply isBelow_of_polynomialSpan_lt
    have : (η.period : ℤ) = (η.period.toNat : ℤ) := (Int.toNat_of_nonneg hq0.le).symm
    omega
  have hT0 : T ≠ 0 := hηC.transportScalar_ne_zero χ'.D
  set S := edgeComponents (interior χ'.D) with hS
  have hSconn : ∀ Z ∈ S, IsConnectedSkew Z := fun Z hZ =>
    isConnectedSkew_component (CornerGluing.IsSkew.interior hCc.1) hZ
  set G := ∏ Z ∈ S, cellSchur Z with hG
  have hΦG : compositionMap η G =
      (∏ Z ∈ S, fullNormalizer η Z) * ∏ Z ∈ S, cellSchur (η.compose Z) := by
    rw [hG, map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun Z hZ => compositionMap_cellSchur hηl (hSconn Z hZ)
  have hN0 : (∏ Z ∈ S, fullNormalizer η Z) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun Z _ => fullNormalizer_ne_zero hηl Z
  have hG0 : G ≠ 0 := Finset.prod_ne_zero_iff.2 fun Z hZ =>
    (irreducible_cellSchur_connected (hSconn Z hZ)).ne_zero
  have hσ0 : σ ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  -- `Φ(Q)` divides a low multiple of `Φ(G)`
  have hkey : compositionMap η Q ∣ (L * σ * T) * compositionMap η G := by
    refine ⟨c R * Xc * ∏ Z ∈ S, fullNormalizer η Z, ?_⟩
    have e1 : compositionMap η Q * c R = L * (σ * sEm) := hder.symm
    calc L * σ * T * compositionMap η G
        = L * σ * (∏ Z ∈ S, fullNormalizer η Z) *
            (T * ∏ Z ∈ S, cellSchur (η.compose Z)) := by rw [hΦG]; ring
      _ = L * σ * (∏ Z ∈ S, fullNormalizer η Z) * (sEm * Xc) := by rw [← hHm, hXc]
      _ = compositionMap η Q * c R * Xc * ∏ Z ∈ S, fullNormalizer η Z := by
          rw [e1]; ring
      _ = _ := by ring
  have hℓlow : L * σ * T ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η.period.toNat} :=
    Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hLlow
      (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _)) hTlow
  have hQG : Q ∣ G := dvd_of_image_dvd hηl hG0 (mul_ne_zero (mul_ne_zero hL0 hσ0) hT0)
    (degreeOf_pv_eq_zero_of_low hηl hℓlow) hkey
  -- `Q` is a unit times a sub-product
  have hGm : G = (S.val.map cellSchur).prod := rfl
  obtain ⟨Z, hZS, hass⟩ := exists_sub_of_dvd_prod cellSchur S.val
    (fun Z hZ => (irreducible_cellSchur_connected (hSconn Z hZ)).prime) (hGm ▸ hQG)
  obtain ⟨v, hv⟩ := hass
  obtain ⟨r, hr⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 v.isUnit
  have hr0 : r ≠ 0 := by
    intro h0
    have := v.isUnit
    rw [hr.2, h0, C_0] at this
    exact not_isUnit_zero this
  -- primitivity fixes the unit
  have hΦQ : IsPrimitiveIntegral (compositionMap η Q) := by
    refine isPrimitiveIntegral_of_mul (hcp R) ?_ hder.symm
    exact hLprim.mul ((isPrimitiveIntegral_neg_one_pow _).mul
      (isPrimitiveIntegral_cellSchur (CornerGluing.IsSkew.interior hE.1)))
  have hΦZ : IsPrimitiveIntegral (compositionMap η (Z.map cellSchur).prod) :=
    compositionMap_isPrimitiveIntegral hηl (isPrimitiveIntegral_multiset_prod _ _ fun z hz =>
      isPrimitiveIntegral_cellSchur (hSconn z (Multiset.mem_of_le hZS hz)).1)
  have hsm : r • compositionMap η Q = compositionMap η (Z.map cellSchur).prod := by
    rw [← hv, hr.2, map_mul, algHom_C, algebraMap_eq, mul_comm, smul_eq_C_mul]
  have hpm := eq_one_or_neg_one_of_smul hΦZ hΦQ hsm
  refine ⟨if r = 1 then 1 else -1, Z, by split_ifs <;> simp, ?_, fun z hz hz2 => ?_, ?_⟩
  · exact hZS
  · exact ⟨hSconn z (Multiset.mem_of_le hZS hz), hz2, hU2, hηl⟩
  · rw [← hv, hr.2]
    rcases hpm with h1 | h1
    · subst h1; simp
    · subst h1; norm_num

end SkewRibbonPeriod
