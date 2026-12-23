-- TODO-COPIED: skew-area-induction/lean/SkewAreaInduction/SingleAnchorRestorationCaps.lean (imported by the absorbed window-exit modules)
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewAreaInduction/SingleAnchorRestorationCaps.lean (dependency closure of the cell admission)
import SkewCornerDescent.Matrix.OriginalPolynomialFamilies
import SkewCornerDescent.Matrix.OriginalSelectedInventory
import SkewCornerDescent.Matrix.OriginalHorizontalSplice
import SkewCornerDescent.Matrix.OriginalResidueEndpointProfiles
import SkewCornerDescent.Matrix.PolynomialLowerField
import SkewCoframeRigidity.Stationary.NeitherCase
import SkewCornerDescent.Matrix.OriginalResidueLowStrips
import SkewAreaInduction.AnchorEndpointFields
import SkewCornerDescent.Matrix.ResidueProfileReindex
import SkewCornerDescent.Matrix.OriginalSelectedCoreProfiles

/-!
# The two monic residues of a single actual anchor

The cap tops are retained with their response values. The presentation is polynomial over the
lower residue field, not factorization in the fraction field of the whole physical alphabet.
-/

namespace SkewAreaInduction

open SkewCornerDescent SkewCornerDescent.Matrix CornerGluing MvPolynomial
open SkewCornerDescent.Matrix.SelectedCoordinate
open scoped Matrix

private theorem one_anchor_cap_product {n : ℕ} (hn : n = 1) {R : Type*} [CommMonoid R]
    (f : Fin (n + 1) → R) : ∏ i, f i = f 0 * f (Fin.last n) := by
  subst n
  rw [Fin.prod_univ_succ, Fin.prod_univ_one]
  rfl

private theorem monic_cap_dvd_eq {N : ℕ+} {J K : ResidueHigherIndex N}
    {A B : ResidueHigherPolynomial N} (hA : ∀ j ∈ A.vars, j < J)
    (hB : ∀ j ∈ B.vars, j < K) (h : X J + A ∣ X K + B) : J = K ∧ A = B :=
  (monicTriangularPolynomial_associated_iff hA hB).mp
    ((monicTriangularPolynomial_prime hA).irreducible.associated_of_dvd
      (monicTriangularPolynomial_prime hB).irreducible h)

private theorem monic_cap_pair {N : ℕ+}
    {I J K L : ResidueHigherIndex N} {A B C D : ResidueHigherPolynomial N}
    (hA : ∀ j ∈ A.vars, j < I) (hB : ∀ j ∈ B.vars, j < J)
    (hC : ∀ j ∈ C.vars, j < K) (hD : ∀ j ∈ D.vars, j < L)
    {x y : residueLowerField N N} (hy : y ≠ 0)
    (h : MvPolynomial.C x * ((X I + A) * (X J + B)) =
      MvPolynomial.C y * ((X K + C) * (X L + D))) :
    ((I = K ∧ A = C) ∧ (J = L ∧ B = D)) ∨
      ((I = L ∧ A = D) ∧ (J = K ∧ B = C)) := by
  have huy : IsUnit (MvPolynomial.C y : ResidueHigherPolynomial N) := (isUnit_iff_ne_zero.mpr hy).map _
  have hp := monicTriangularPolynomial_prime hA
  have hd : X I + A ∣ MvPolynomial.C y * ((X K + C) * (X L + D)) := by
    rw [← h]
    exact ⟨MvPolynomial.C x * (X J + B), by ring⟩
  have hd' := (hp.dvd_or_dvd hd).resolve_left (fun he => hp.not_isUnit (isUnit_of_dvd_unit he huy))
  have other {i j : ResidueHigherIndex N} {U V : ResidueHigherPolynomial N}
      (hU : ∀ k ∈ U.vars, k < i) (hV : ∀ k ∈ V.vars, k < j)
      (he : MvPolynomial.C x * (X i + U) = MvPolynomial.C y * (X j + V)) : i = j ∧ U = V := by
    have hd : X i + U ∣ MvPolynomial.C y * (X j + V) :=
      ⟨MvPolynomial.C x, by rw [← he, mul_comm]⟩
    have hpr := monicTriangularPolynomial_prime hU
    exact monic_cap_dvd_eq hU hV ((hpr.dvd_or_dvd hd).resolve_left
      (fun e => hpr.not_isUnit (isUnit_of_dvd_unit e huy)))
  rcases hp.dvd_or_dvd hd' with ha | ha
  · obtain ⟨rfl, rfl⟩ := monic_cap_dvd_eq hA hC ha
    have hh : (X I + A) * (MvPolynomial.C x * (X J + B)) =
        (X I + A) * (MvPolynomial.C y * (X L + D)) := by linear_combination h
    exact Or.inl ⟨⟨rfl, rfl⟩, other hB hD (mul_left_cancel₀ hp.ne_zero hh)⟩
  · obtain ⟨rfl, rfl⟩ := monic_cap_dvd_eq hA hD ha
    have hh : (X I + A) * (MvPolynomial.C x * (X J + B)) =
        (X I + A) * (MvPolynomial.C y * (X K + C)) := by linear_combination h
    exact Or.inr ⟨⟨rfl, rfl⟩, other hB hC (mul_left_cancel₀ hp.ne_zero hh)⟩

/-- If the selected proper prime occurs once in each actual parent, their common whole
identifies the two exterior residue responses together with their physical top indices,
including coincident caps (`hi:cap-separation`). -/
theorem one_anchor_cap_residue_pair {Y : Diagram}
    {hY : IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    {n m : ℕ} (P : Profile n) (Q : Profile m)
    (hP : originalSelectedCount (hD := hY) P = 1)
    (hQ : originalSelectedCount (hD := hY) Q = 1)
    (hPmax : ∀ C ∈ edgeComponents (diagramInterior P.cells), span C ≤ (c.top : ℕ))
    (hQmax : ∀ C ∈ edgeComponents (diagramInterior Q.cells), span C ≤ (c.top : ℕ))
    (hwhole : P.schur = Q.schur) :
    let p := fun i => (originalHessenbergDistance (hD := hY) P i i,
      c.regularResidue (c.originalHessenbergResponse P i i))
    let q := fun i => (originalHessenbergDistance (hD := hY) Q i i,
      c.regularResidue (c.originalHessenbergResponse Q i i))
    (p 0 = q 0 ∧ p (Fin.last _) = q (Fin.last _)) ∨
      (p 0 = q (Fin.last _) ∧ p (Fin.last _) = q 0) := by
  dsimp only
  obtain ⟨J, A, x, _, hJ, hPfac⟩ :=
    c.originalHessenberg_polynomial_factorization P (by omega) hPmax
  obtain ⟨K, B, y, hy, hK, hQfac⟩ :=
    c.originalHessenberg_polynomial_factorization Q (by omega) hQmax
  rw [one_anchor_cap_product hP] at hPfac
  rw [one_anchor_cap_product hQ] at hQfac
  have hm : MvPolynomial.C x * ((X (J 0) + A 0) * (X (J (Fin.last _)) + A (Fin.last _))) =
      MvPolynomial.C y * ((X (K 0) + B 0) * (X (K (Fin.last _)) + B (Fin.last _))) := by
    apply residueHigherEval_injective c.top
    have hc (v : residueLowerField c.top c.top) :
        residueHigherEval c.top (MvPolynomial.C v) = (v : OtherField c.top) := by
      rw [residueHigherEval, MvPolynomial.aeval_C]
      rfl
    simp only [map_mul, hc]
    simpa only [map_mul] using hPfac.symm.trans ((congrArg c.residueMap hwhole).trans hQfac)
  have hmatch (i j) (he : J i = K j) (hf : A i = B j) :
      (originalHessenbergDistance (hD := hY) P i i,
        c.regularResidue (c.originalHessenbergResponse P i i)) =
      (originalHessenbergDistance (hD := hY) Q j j,
        c.regularResidue (c.originalHessenbergResponse Q j j)) := by
    apply Prod.ext
    · rw [← (hJ i).2.2, ← (hK j).2.2, he]
    · rw [← (hJ i).2.1, ← (hK j).2.1, he, hf]
  rcases monic_cap_pair (hJ 0).1 (hJ (Fin.last _)).1
    (hK 0).1 (hK (Fin.last _)).1 hy hm with h | h
  · exact Or.inl ⟨hmatch _ _ h.1.1 h.1.2, hmatch _ _ h.2.1 h.2.2⟩
  · exact Or.inr ⟨hmatch _ _ h.1.1 h.1.2, hmatch _ _ h.2.1 h.2.2⟩

/-- The two actual original cap tops encode the closed placement of the unique selected
component, with no choice of a translated replacement for that component. -/
theorem one_anchor_cap_distances {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n : ℕ} (P : Profile n)
    (hcount : originalSelectedCount (hD := hY) P = 1) {A : Diagram}
    (hA : A ∈ edgeComponents (diagramInterior P.cells))
    (hAwhole : ∃ hAs : IsSkew A, cellSchur Y hY.1 = cellSchur A hAs) :
    originalHessenbergDistance (hD := hY) P 0 0 = P.xi 0 - minContent A ∧
      originalHessenbergDistance (hD := hY) P (Fin.last _) (Fin.last _) =
        minContent A + (c.top : ℤ) := by
  obtain ⟨hAs, hAsch⟩ := hAwhole
  obtain ⟨b, hb⟩ := exists_originalSelectedBlock_of_component (hD := hY) P A hA hAsch
  have hbne := originalBlockSelected_nonempty P b.val b.property
  have hamin : minContent A = P.zeta (interiorBlockLast P b.val.val).castSucc := by
    rw [← hb]
    exact interiorBlockCells_minContent P b.val.val hbne
  have hidx (i : Fin (originalSelectedCount (hD := hY) P)) :
      originalSelectedEnumeration (hD := hY) P i = b := by
    obtain ⟨j, hj⟩ := (originalSelectedEnumeration (hD := hY) P).surjective b
    have he : j = i := by
      apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      omega
    exact he ▸ hj
  have htop := c.originalSelected_endpoint_distance P b
  constructor
  · rw [originalHessenbergDistance_first P (by omega), hidx]
    rw [originalFirstCapDistance, hamin]
  · rw [originalHessenbergDistance_last P (by omega), hidx]
    rw [originalLastCapDistance, P.zeta_last, sub_zero, hamin]
    omega

/-- Uniqueness of the actual whole-matching interior component gives the exact selected
block count, so the single-anchor cap factorization can be applied at an original. -/
theorem originalSelectedCount_eq_one_of_unique_component {Y : Diagram} {hY : IsConnectedSkew Y}
    {n : ℕ} (P : Profile n) {A : Diagram} (hA : A ∈ edgeComponents (diagramInterior P.cells))
    (hAwhole : ∃ hAs : IsSkew A, cellSchur Y hY.1 = cellSchur A hAs)
    (huniq : ∀ B ∈ edgeComponents (diagramInterior P.cells),
      (∃ hBs : IsSkew B, cellSchur Y hY.1 = cellSchur B hBs) → B = A) :
    originalSelectedCount (hD := hY) P = 1 := by
  classical
  have he : selectedComponentInventory (hD := hY) P.cells = {A} := by
    ext B
    rw [mem_selectedComponentInventory, Finset.mem_singleton]
    exact ⟨fun h => huniq B h.1 h.2, fun h => h.symm ▸ ⟨hA, hAwhole⟩⟩
  rw [← selectedComponentInventory_card (hD := hY) P, he, Finset.card_singleton]

private theorem endpoint_product_laurent_coeff {K : Type*} [CommRing K]
    (P : Polynomial K) (j : ℕ) :
    P.toLaurent.coeff (j : ℤ) = P.coeff j := by
  change (Finsupp.mapDomain (fun z : ℕ => (z : ℤ)) P.toFinsupp.coeff) (j : ℤ) = _
  exact Finsupp.mapDomain_apply_of_injective Nat.cast_injective _ j

/-- Equal cap residues at equal physical top give equal products of the two actual
endpoint profiles throughout the safe higher-raw band. Here the endpoint profiles
use the complete pruned original interval, not only its diagonal blocks. -/
theorem residue_endpoint_band_of_eq {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n m : ℕ} (P : Profile n) (Q : Profile m)
    (b d : Option (OriginalSelectedBlocks (hD := hY) P))
    (b' d' : Option (OriginalSelectedBlocks (hD := hY) Q))
    (h : c.regularResidue (c.originalLocalResponse P b d) =
      c.regularResidue (c.originalLocalResponse Q b' d'))
    {j : ℕ+} (hj : c.top < j) {k : ℕ}
    (hP : P.xi (originalRowSplitEquiv (hD := hY) P (.inl b)) -
      P.zeta (originalColSplitEquiv (hD := hY) P (.inl d)) - (j : ℤ) = (k : ℤ))
    (hQ : Q.xi (originalRowSplitEquiv (hD := hY) Q (.inl b')) -
      Q.zeta (originalColSplitEquiv (hD := hY) Q (.inl d')) - (j : ℤ) = (k : ℤ)) :
    (c.originalResidueLeftEndpointPolynomial P b d *
      c.originalResidueRightEndpointPolynomial P b d).coeff k =
    (c.originalResidueLeftEndpointPolynomial Q b' d' *
      c.originalResidueRightEndpointPolynomial Q b' d').coeff k := by
  have hP' := c.originalLocalResponse_residue_profile_gradient P b d j hj
  have hQ' := c.originalLocalResponse_residue_profile_gradient Q b' d' j hj
  rw [hP, endpoint_product_laurent_coeff] at hP'
  rw [hQ, endpoint_product_laurent_coeff] at hQ'
  rw [← hP', ← hQ', h]

/-- Regular residue is injective on fractions in the physical generators strictly below
the selected prime's geometric top. The conclusion is equality in the original local ring. -/
theorem eq_of_regularResidue_eq_of_lower {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {x y : c.RegularRing}
    (hx : c.regularEmbedding x ∈ lowerGeneratorField c.top)
    (hy : c.regularEmbedding y ∈ lowerGeneratorField c.top)
    (h : c.regularResidue x = c.regularResidue y) : x = y := by
  obtain ⟨a, ha, b, hb, hb₀, hab⟩ := lowerGeneratorField_fraction hx
  obtain ⟨d, hd, e, he, he₀, hde⟩ := lowerGeneratorField_fraction hy
  let b' : c.selectedIdeal.primeCompl :=
    ⟨b, fun hm => c.not_dvd_lower hb₀ hb ((c.mem_selectedIdeal b).mp hm)⟩
  let e' : c.selectedIdeal.primeCompl :=
    ⟨e, fun hm => c.not_dvd_lower he₀ he ((c.mem_selectedIdeal e).mp hm)⟩
  have hxb : x = IsLocalization.mk' c.RegularRing a b' := by
    apply c.regularEmbedding_injective
    rw [c.regularEmbedding_fraction]
    exact hab
  have hye : y = IsLocalization.mk' c.RegularRing d e' := by
    apply c.regularEmbedding_injective
    rw [c.regularEmbedding_fraction]
    exact hde
  have hbr := c.regularDenominator_residue_ne_zero b'
  have her := c.regularDenominator_residue_ne_zero e'
  change c.residueMap b ≠ 0 at hbr
  change c.residueMap e ≠ 0 at her
  rw [hxb, hye, c.regularResidue_fraction, c.regularResidue_fraction] at h
  change c.residueMap a / c.residueMap b = c.residueMap d / c.residueMap e at h
  have hcross := (div_eq_div_iff hbr her).mp h
  have hzero : c.residueMap (a * e - d * b) = 0 := by
    rw [map_sub, map_mul, map_mul, hcross, sub_self]
  let S := supported ℚ {j : ℕ+ | j < c.top}
  have hmem : a * e - d * b ∈ S :=
    S.sub_mem (S.mul_mem ha he) (S.mul_mem hd hb)
  have hpoly : a * e = d * b := by
    apply sub_eq_zero.mp
    by_contra hne
    exact c.not_dvd_lower hne hmem ((c.residueMap_eq_zero_iff _).mp hzero)
  apply c.regularEmbedding_injective
  rw [hab, hde]
  apply (div_eq_div_iff ((originalMap_eq_zero b).not.mpr hb₀)
    ((originalMap_eq_zero e).not.mpr he₀)).mpr
  simpa only [map_mul] using congrArg originalMap hpoly

/-- A true short cap supplies the product of its two regular coframes. The source factors
may occur in either order, but the appropriate mate anchor coframe is the same on both sides
of the canceled comparison. Low-field lifting is applied only after the residue cancellation. -/
theorem short_end_band_of_residue_product {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {p : ℕ}
    (R R' L : Polynomial c.RegularRing)
    (hL : L.coeff 0 = 1)
    (hR : ∀ j < p, c.regularEmbedding (R.coeff j) ∈ lowerGeneratorField c.top)
    (hR' : ∀ j < p, c.regularEmbedding (R'.coeff j) ∈ lowerGeneratorField c.top)
    (hprod : ∀ j < p,
      ((R * L).map c.regularResidue).coeff j = ((R' * L).map c.regularResidue).coeff j) :
    ∀ j < p, R.coeff j = R'.coeff j := by
  have h0 : (L.map c.regularResidue).coeff 0 = 1 := by
    rw [Polynomial.coeff_map, hL, map_one]
  have hb := SkewCoframeRigidity.Coframe.series_eq_of_mul_eq_trunc p
    (L.map c.regularResidue) h0
    ((R.map c.regularResidue : Polynomial (OtherField c.top)) : PowerSeries (OtherField c.top))
    (R'.map c.regularResidue) (fun j hj => by
      rw [← Polynomial.coe_mul, Polynomial.coeff_coe, Polynomial.coeff_coe,
        ← Polynomial.map_mul, ← Polynomial.map_mul]
      exact hprod j hj)
  intro j hj
  apply eq_of_regularResidue_eq_of_lower c (hR j hj) (hR' j hj)
  simpa only [Polynomial.coeff_coe, Polynomial.coeff_map] using hb j hj

private theorem normalize_cap_inventory {H Y A : Diagram}
    (hH : IsConnectedSkew H) {hY : IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    (hA : A ∈ edgeComponents (diagramInterior H))
    (hAf : cellSchur Y hY.1 = cellSchur A (isSkew_component hH.1.interior hA))
    (hlo : ∀ B ∈ edgeComponents (diagramInterior H), B ≠ A → span B < (c.top : ℕ))
    {n : ℕ} (P : Profile n) {v : ℤ × ℤ} (hv : H = translate v P.cells) :
    ∃ A₀ : Diagram, A = translate v A₀ ∧
      A₀ ∈ edgeComponents (diagramInterior P.cells) ∧
      (∃ hAs : IsSkew A₀, cellSchur Y hY.1 = cellSchur A₀ hAs) ∧
      originalSelectedCount (hD := hY) P = 1 ∧
      (∀ C ∈ edgeComponents (diagramInterior P.cells), span C ≤ (c.top : ℕ)) ∧
      minContent A₀ = minContent A - minContent H ∧ P.xi 0 = (span H : ℤ) := by
  classical
  have himage : edgeComponents (diagramInterior H) =
      (edgeComponents (diagramInterior P.cells)).image (CornerGluing.translate v) := by
    rw [hv, interior_translate, edgeComponents_translate]
  have hm := hA
  rw [himage] at hm
  obtain ⟨A₀, hA₀, he⟩ := Finset.mem_image.mp hm
  have hPc := P.isConnectedSkew_cells
  have hA₀c := isConnectedSkew_component hPc.1.interior hA₀
  have hA₀f : cellSchur Y hY.1 = cellSchur A₀ hA₀c.1 := by
    exact hAf.trans ((cellSchur_congr he.symm _ _).trans
      (cellSchur_translate A₀ hA₀c.1 v))
  have hA₀span : span A₀ = (c.top : ℕ) := by
    rw [c.span_eq, ← polynomialSpan_cellSchur hA₀c, ← hA₀f, polynomialSpan_cellSchur hY]
  have others (C : Diagram) (hC : C ∈ edgeComponents (diagramInterior P.cells)) (hn : C ≠ A₀) :
      span C < (c.top : ℕ) := by
    have hCt : translate v C ∈ edgeComponents (diagramInterior H) := by
      rw [himage]
      exact Finset.mem_image_of_mem _ hC
    have hnt : translate v C ≠ A := by
      intro he'
      apply hn
      have hh := congrArg (CornerGluing.translate (-v)) (he'.trans he.symm)
      simpa only [CornerGluing.translate_translate, neg_add_cancel, CornerGluing.translate_zero] using hh
    simpa only [span_translate] using hlo (translate v C) hCt hnt
  refine ⟨A₀, he.symm, hA₀, ⟨hA₀c.1, hA₀f⟩, ?_, ?_, ?_, ?_⟩
  · apply originalSelectedCount_eq_one_of_unique_component P hA₀ ⟨_, hA₀f⟩
    intro B hB hBf
    by_contra hne
    have hBc := isConnectedSkew_component hPc.1.interior hB
    obtain ⟨_, hBf⟩ := hBf
    have hBs : span B = (c.top : ℕ) := by
      rw [c.span_eq, ← polynomialSpan_cellSchur hBc, ← hBf, polynomialSpan_cellSchur hY]
    have := others B hB hne
    omega
  · intro C hC
    by_cases h : C = A₀
    · rw [h, hA₀span]
    · exact (others C hC h).le
  · rw [← he, minContent_translate hA₀c.2.1, hv, minContent_translate hPc.2.1,
      P.minContent_cells]
    omega
  · rw [hv, span_translate, P.span_cells_eq_topVar, P.topVar_coe]

/-- The actual parent and selected component determine normalized original profiles
and both physical margins. No chart on the parent is needed for these coordinates. -/
theorem normalized_single_anchor_frame {F Y A : Diagram} (hF : IsConnectedSkew F)
    {hY : IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    (hA : A ∈ edgeComponents (diagramInterior F))
    (hAf : cellSchur Y hY.1 = cellSchur A (isSkew_component hF.1.interior hA))
    (hlo : ∀ C ∈ edgeComponents (diagramInterior F), C ≠ A → span C < (c.top : ℕ)) :
    ∃ n : ℕ, ∃ P : Profile n, ∃ b : OriginalSelectedBlocks (hD := hY) P,
      ∃ v w : ℤ × ℤ,
      F = CornerGluing.translate v P.cells ∧
      A = CornerGluing.translate w
        (interiorBlockProfile P b.val.val (originalBlockSelected_nonempty P b.val b.property)).cells ∧
      originalSelectedCount (hD := hY) P = 1 ∧
      (∀ C ∈ edgeComponents (diagramInterior P.cells), span C ≤ (c.top : ℕ)) ∧
      P.zeta (interiorBlockLast P b.val.val).castSucc = minContent A - minContent F ∧
      P.xi 0 - P.xi b.val.val.succ = (span F : ℤ) -
        (minContent A - minContent F) - (c.top : ℤ) := by
  obtain ⟨n, P, v, hv⟩ := hF.exists_profile_cells
  obtain ⟨A₀, hAt, hA₀, ⟨hAs, hAsch⟩, hcount, hmax, hamin, htop⟩ :=
    normalize_cap_inventory hF c hA hAf hlo P hv
  obtain ⟨b, hb⟩ := exists_originalSelectedBlock_of_component (hD := hY) P A₀ hA₀ hAsch
  have hbn := originalBlockSelected_nonempty P b.val b.property
  have hh := interiorBlockCells_minContent P b.val.val hbn
  have hd := c.originalSelected_endpoint_distance P b
  have ha := hh.symm.trans ((congrArg minContent hb).trans hamin)
  have htr : ∃ w, interiorBlockCells P b.val.val = CornerGluing.translate w
      (interiorBlockProfile P b.val.val hbn).cells := by
    unfold interiorBlockCells
    exact ⟨_, interiorSliceCells_eq_translate P _ _ _ (interiorBlock_slice_same P b.val.val)
      (interiorBlock_first_nonempty P b.val.val hbn)⟩
  obtain ⟨w, hw⟩ := htr
  refine ⟨n, P, b, v, v + w, hv, ?_, hcount, hmax, ha, ?_⟩
  · rw [hAt, ← hb, hw, CornerGluing.translate_translate]
  · omega

/-- A matched full original pair with one selected high component against strictly smaller
components determines the component's normalized placement up to reflecting the whole
parent. No cap or window correspondence is supplied by the caller. -/
theorem anchor_position_eq_or_reflected {F H Y A B : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hY : IsConnectedSkew Y)
    (hFA : A ∈ edgeComponents (diagramInterior F))
    (hHB : B ∈ edgeComponents (diagramInterior H))
    (hAf : cellSchur Y hY.1 = cellSchur A (isSkew_component hF.1.interior hFA))
    (hBf : cellSchur Y hY.1 = cellSchur B (isSkew_component hH.1.interior hHB))
    (hloF : ∀ C ∈ edgeComponents (diagramInterior F), C ≠ A → span C < span Y)
    (hloH : ∀ C ∈ edgeComponents (diagramInterior H), C ≠ B → span C < span Y)
    (hwhole : cellSchur F hF.1 = cellSchur H hH.1) :
    minContent B - minContent H = minContent A - minContent F ∨
      minContent B - minContent H = (span F : ℤ) -
        (minContent A - minContent F) - span Y := by
  obtain ⟨c⟩ := exists_selectedCoordinate hY
  obtain ⟨n, P, v, hv⟩ := hF.exists_profile_cells
  obtain ⟨m, Q, w, hw⟩ := hH.exists_profile_cells
  obtain ⟨A₀, _, hA₀, hA₀f, hPC, hPmax, hamin, hPtop⟩ :=
    normalize_cap_inventory hF c hFA hAf (by simpa only [c.span_eq] using hloF) P hv
  obtain ⟨B₀, _, hB₀, hB₀f, hQC, hQmax, hbmin, hQtop⟩ :=
    normalize_cap_inventory hH c hHB hBf (by simpa only [c.span_eq] using hloH) Q hw
  have hPQ := (cellSchur_eq_profile hF P v hv).symm.trans
    (hwhole.trans (cellSchur_eq_profile hH Q w hw))
  have hP := one_anchor_cap_distances c P hPC hA₀ hA₀f
  have hQ := one_anchor_cap_distances c Q hQC hB₀ hB₀f
  have htop : (c.top : ℤ) = (span Y : ℤ) := by exact_mod_cast c.span_eq
  rcases one_anchor_cap_residue_pair c P Q hPC hQC hPmax hQmax hPQ with h | h
  · left
    have he := congrArg Prod.fst h.2
    change originalHessenbergDistance (hD := hY) P (Fin.last _) (Fin.last _) =
      originalHessenbergDistance (hD := hY) Q (Fin.last _) (Fin.last _) at he
    rw [hP.2, hQ.2, hamin, hbmin] at he
    omega
  · right
    have he := congrArg Prod.fst h.1
    change originalHessenbergDistance (hD := hY) P 0 0 =
      originalHessenbergDistance (hD := hY) Q (Fin.last _) (Fin.last _) at he
    rw [hP.1, hQ.2, hPtop, hamin, hbmin, htop] at he
    omega

private theorem right_endpoint_coeff_suffix {ν α K : Type*} [Fintype ν] [DecidableEq ν]
    [LinearOrder α] [CommRing K] (M : Matrix ν ν K) [Invertible M]
    (label : ν → α) (hM : M.BlockTriangular label) (cut : α)
    (exp : ν → ℕ) (v : ν → K) (k : ℕ) (hsmall : ∀ i, exp i = k → cut < label i) :
    (ordinaryEndpointProfile exp (fun i => ∑ j, M⁻¹ i j * v j)).coeff k =
      (ordinaryEndpointProfile (fun i : {i // cut < label i} => exp i.1)
        (fun i => ∑ j : {i // cut < label i},
          (M.toBlock (fun i => cut < label i) (fun i => cut < label i))⁻¹ i j * v j.1)).coeff k := by
  classical
  simp only [ordinaryEndpointProfile, Polynomial.coeff_sub, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial]
  congr 1
  apply Finset.sum_congr_set {i | cut < label i}
  · intro i hi
    by_cases he : exp i = k
    · rw [ite_eq_left he, ite_eq_left he, outgoing_inverse_suffix v M label hM cut i hi]
    · rw [ite_eq_right he, ite_eq_right he]
  · intro i hi
    exact ite_eq_right (fun he => hi (hsmall i he))

set_option maxHeartbeats 1200000 in
/-- Below the actual initial column of the selected anchor, the lower cap's outgoing
profile uses exactly the complete original exterior blocks. In particular no inverse
on the anchor proper block appears in this part of the cap gradient. -/
theorem lower_cap_outgoing_coeff_of_lt_anchor {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hY) P) {k : ℕ}
    (hk : (k : ℤ) < P.zeta (interiorBlockLast P b.val.val).castSucc) :
    let ν := OriginalResponseInterval (hD := hY) P (some b) none
    let label := fun i : ν => interiorBlock P i.1.1.1.val
    let cut := interiorBlock P b.val.val
    let row := fun i : ν => originalResponseRows P i.1.1
    let col := fun i : ν => originalResponseCols P i.1.1
    let I := {i : ν // cut < label i}
    (c.originalResidueRightEndpointPolynomial P (some b) none).coeff k =
      (betaEndpointRightPolynomial c.residueMap (fun i : I => row i.1)
        (fun i : I => col i.1) 0).coeff k := by
  classical
  intro ν label cut row col I
  let M := vertexBetaMatrix c.residueMap row col
  let := c.originalResponseResidueIntervalInverse P (some b) none
  have hM : M.BlockTriangular label := by
    intro i j h
    change interiorBlock P j.1.1.1.val < interiorBlock P i.1.1.1.val at h
    have he : (interiorBlock P j.1.1.1.val : ℤ) < interiorBlock P i.1.1.1.val := by exact_mod_cast h
    exact c.originalResponseInterval_residue_blockTriangular P (some b) none he
  have hexp (i : ν) (he : (col i).toNat = k) : cut < label i := by
    by_contra! h
    have hcl := originalRemovedCol_lt_selected P b i.1.1 h
    have hn := P.zeta_strictAnti (show
        (originalRemovedCol (hD := hY) P i.1.1.1 i.1.1.2).castSucc <
          (interiorBlockLast P b.val.val).castSucc from hcl)
    change P.zeta (interiorBlockLast P b.val.val).castSucc < col i at hn
    omega
  have he := right_endpoint_coeff_suffix M label hM cut
    (fun i => (col i).toNat) (fun i => c.residueMap (hh (row i))) k hexp
  have hm : M.toBlock (fun i => cut < label i) (fun i => cut < label i) =
      vertexBetaMatrix c.residueMap (fun i : I => row i.1) (fun i : I => col i.1) := rfl
  rw [hm] at he
  simpa only [SelectedCoordinate.originalResidueRightEndpointPolynomial,
    SelectedCoordinate.residueIntervalRightPolynomial, originalColSplitEquiv_corner,
    betaEndpointRightPolynomial, P.zeta_last, sub_zero, Matrix.invOf_eq_nonsing_inv,
    Matrix.mul_apply, vertexIncoming, Matrix.of_apply, ν, label, cut, row, col, M, I] using he

/-- Absolute small-end indices of the full original proper matrix, including every scalar slot. -/
abbrev AnchorLowerExteriorIndices {n : ℕ} (P : Profile n) (a : ℤ) :=
  {i : Fin n // P.zeta i.castSucc < a}

private theorem lower_exterior_col_iff {Y : Diagram} {hY : IsConnectedSkew Y}
    {n : ℕ} (P : Profile n) (b : OriginalSelectedBlocks (hD := hY) P) (i : Fin n) :
    P.zeta i.castSucc < P.zeta (interiorBlockLast P b.val.val).castSucc ↔
      interiorBlock P b.val.val < interiorBlock P i := by
  constructor
  · intro h
    have hidx : interiorBlockLast P b.val.val < i := by
      by_contra! h'
      exact (not_le_of_gt h) (P.zeta_strictAnti.antitone
        (show i.castSucc ≤ (interiorBlockLast P b.val.val).castSucc from h'))
    have hmono := interiorBlock_mono P hidx.le
    rw [interiorBlockLast_label] at hmono
    refine lt_of_le_of_ne hmono ?_
    intro he
    have hm := (mem_interiorBlockFiber_iff P b.val.val i).mp
      ((mem_interiorBlockFiber P b.val.val i).mpr he.symm)
    exact hidx.not_ge hm.2
  · intro h
    have hidx := interiorBlock_index_lt P (i := interiorBlockLast P b.val.val) (j := i)
      (by rwa [interiorBlockLast_label])
    exact P.zeta_strictAnti (show (interiorBlockLast P b.val.val).castSucc < i.castSucc from hidx)

/-- A nonselected block retains the same original paired row and column indices. -/
theorem originalRemovedRow_eq_col_of_unselected {Y : Diagram} {hY : IsConnectedSkew Y}
    {n : ℕ} (P : Profile n) (b : OriginalBlocks P)
    (hb : ¬ originalBlockSelected (hD := hY) P b)
    (i : Fin (originalRemovedSize (hD := hY) P b)) :
    originalRemovedRow (hD := hY) P b i = originalRemovedCol (hD := hY) P b i := by
  unfold originalRemovedRow originalRemovedCol
  congr 1
  apply Fin.ext
  simp [originalRemovedRowPosition, originalRemovedColPosition, hb]

/-- The complete outgoing exterior strip in the residue response is in bijection with
the original literal proper indices strictly below the anchor's initial column. -/
theorem exists_lower_exterior_indices_equiv {Y : Diagram} {hY : IsConnectedSkew Y}
    {n : ℕ} (P : Profile n) (b : OriginalSelectedBlocks (hD := hY) P)
    (hcount : originalSelectedCount (hD := hY) P = 1) :
    let ν := OriginalResponseInterval (hD := hY) P (some b) none
    let I := {i : ν // interiorBlock P b.val.val < interiorBlock P i.1.1.1.val}
    let a := P.zeta (interiorBlockLast P b.val.val).castSucc
    ∃ e : I ≃ AnchorLowerExteriorIndices P a,
      (∀ i, originalResponseRows P i.1.1.1 = P.xi (e i).1.succ) ∧
      (∀ i, originalResponseCols P i.1.1.1 = P.zeta (e i).1.castSucc) := by
  classical
  intro ν I a
  have hsub : Subsingleton (OriginalSelectedBlocks (hD := hY) P) := by
    apply Fintype.card_le_one_iff_subsingleton.mp
    change originalSelectedCount (hD := hY) P ≤ 1
    omega
  let col := fun i : I =>
    originalRemovedCol (hD := hY) P i.1.1.1.1 i.1.1.1.2
  have hl (i : I) : P.zeta (col i).castSucc < a := by
    apply (lower_exterior_col_iff P b (col i)).mpr
    change interiorBlock P b.val.val < interiorBlock P
      (originalRemovedCol (hD := hY) P i.1.1.1.1 i.1.1.1.2)
    rw [originalRemovedCol_block]
    exact i.2
  let f : I → AnchorLowerExteriorIndices P a := fun i => ⟨col i, hl i⟩
  have hinj : Function.Injective f := by
    intro i j he
    have hc : col i = col j := congrArg Subtype.val he
    have hh : originalColSplitEquiv (hD := hY) P (.inr i.1.1.1) =
        originalColSplitEquiv (hD := hY) P (.inr j.1.1.1) := by
      rw [originalColSplitEquiv_removed, originalColSplitEquiv_removed]
      exact congrArg Fin.castSucc hc
    exact Subtype.ext (Subtype.ext (Subtype.ext (Sum.inr_injective
      ((originalColSplitEquiv (hD := hY) P).injective hh))))
  have hsurj : Function.Surjective f := by
    intro i
    obtain ⟨j, hj⟩ := (originalColSplitEquiv (hD := hY) P).surjective i.1.castSucc
    rcases j with (j | j)
    · cases j with
      | none =>
        rw [originalColSplitEquiv_corner] at hj
        exact ((Fin.castSucc_lt_last i.1).ne hj.symm).elim
      | some d =>
        have : d = b := hsub.allEq d b
        subst d
        rw [originalColSplitEquiv_selected] at hj
        exact ((lt_irrefl a) (by have := i.2; rw [← hj] at this; exact this)).elim
    · rw [originalColSplitEquiv_removed] at hj
      have he : originalRemovedCol (hD := hY) P j.1 j.2 = i.1 :=
        Fin.ext (congrArg (fun k : Fin (n + 1) => k.val) hj)
      have hlabel : interiorBlock P b.val.val < interiorBlock P j.1.val := by
        have h := (lower_exterior_col_iff P b i.1).mp i.2
        rwa [← he, originalRemovedCol_block] at h
      let l : {i : OriginalRemainingIndices (hD := hY) P //
          (interiorBlock P i.1.val : ℤ) < originalResponseUpperCut (hD := hY) P none} :=
        ⟨j, by
          change (interiorBlock P j.1.val : ℤ) < (n : ℤ) + 1
          have := interiorBlock_le_size P j.1.val
          omega⟩
      let m : ν := ⟨l, by
        change (interiorBlock P b.val.val : ℤ) - 1 < (interiorBlock P j.1.val : ℤ)
        omega⟩
      exact ⟨⟨m, hlabel⟩, Subtype.ext he⟩
  let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  refine ⟨e, ?_, fun i => rfl⟩
  intro i
  have hs : ¬ originalBlockSelected (hD := hY) P i.1.1.1.1 := by
    intro h
    have he := congrArg Subtype.val (hsub.allEq ⟨i.1.1.1.1, h⟩ b)
    exact (ne_of_gt i.2) (congrArg (fun k : OriginalBlocks P => interiorBlock P k.val) he)
  change P.xi (originalRemovedRow (hD := hY) P i.1.1.1.1 i.1.1.1.2).succ =
    P.xi (col i).succ
  rw [originalRemovedRow_eq_col_of_unselected P _ hs]

set_option maxHeartbeats 1200000 in
/-- The lower cap's outgoing coefficients before the selected cut are obtained from
the full square restriction of the original proper matrix at the literal exterior. -/
theorem lower_cap_outgoing_coeff_eq_exterior {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hY) P)
    (hcount : originalSelectedCount (hD := hY) P = 1) {k : ℕ}
    (hk : (k : ℤ) < P.zeta (interiorBlockLast P b.val.val).castSucc) :
    let a := P.zeta (interiorBlockLast P b.val.val).castSucc
    let row := fun i : AnchorLowerExteriorIndices P a => P.xi i.1.succ
    let col := fun i : AnchorLowerExteriorIndices P a => P.zeta i.1.castSucc
    (c.originalResidueRightEndpointPolynomial P (some b) none).coeff k =
      (betaEndpointRightPolynomial c.residueMap row col 0).coeff k := by
  classical
  intro a row col
  rw [lower_cap_outgoing_coeff_of_lt_anchor c P b hk]
  obtain ⟨e, heR, heC⟩ := exists_lower_exterior_indices_equiv P b hcount
  let I := {i : OriginalResponseInterval (hD := hY) P (some b) none //
    interiorBlock P b.val.val < interiorBlock P i.1.1.1.val}
  let row₀ := fun i : I => originalResponseRows P i.1.1.1
  let col₀ := fun i : I => originalResponseCols P i.1.1.1
  have hr : row₀ = row ∘ e := funext heR
  have hc : col₀ = col ∘ e := funext heC
  change (betaEndpointRightPolynomial c.residueMap row₀ col₀ 0).coeff k = _
  rw [hr, hc, betaEndpointRightPolynomial_equiv]

/-- In the original physical field, the parent right coframe below the cut is computed
using that same complete exterior square. This is a generic-field projection, not
specialization of the full parent determinant at the selected prime. -/
theorem original_outgoing_coeff_eq_lower_exterior {Y : Diagram} {hY : IsConnectedSkew Y}
    {n : ℕ} (P : Profile n) (b : OriginalSelectedBlocks (hD := hY) P) {k : ℕ}
    (hk : (k : ℤ) < P.zeta (interiorBlockLast P b.val.val).castSucc) :
    let a := P.zeta (interiorBlockLast P b.val.val).castSucc
    let row := fun i : AnchorLowerExteriorIndices P a => P.xi i.1.succ
    let col := fun i : AnchorLowerExteriorIndices P a => P.zeta i.1.castSucc
    (betaEndpointRightPolynomial originalMap (fun i : Fin n => P.xi i.succ)
      (fun i : Fin n => P.zeta i.castSucc) 0).coeff k =
      (betaEndpointRightPolynomial originalMap row col 0).coeff k := by
  classical
  intro a row col
  let r := fun i : Fin n => P.xi i.succ
  let s := fun i : Fin n => P.zeta i.castSucc
  let M := vertexBetaMatrix originalMap r s
  let label := interiorBlock P
  let cut := interiorBlock P b.val.val
  have hm : M = (jtMatrix r s).map originalMap := rfl
  have hdet : M.det ≠ 0 := by
    rw [hm]
    change (originalMap.mapMatrix (jtMatrix r s)).det ≠ 0
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff _ originalMap_injective).mpr P.minor_ne_zero
  let _ : Invertible M := Matrix.invertibleOfIsUnitDet _ hdet.isUnit
  have hM : M.BlockTriangular label :=
    (interior_polynomial_blockTriangular P).map originalMap
  have he (i : Fin n) (hi : (s i).toNat = k) : cut < label i := by
    apply (lower_exterior_col_iff P b i).mp
    change s i < a
    omega
  have hcoeff := right_endpoint_coeff_suffix M label hM cut (fun i => (s i).toNat)
    (fun i => originalMap (hh (r i))) k he
  have eqCut (i : Fin n) : cut < label i ↔ s i < a := (lower_exterior_col_iff P b i).symm
  let e : {i // cut < label i} ≃ AnchorLowerExteriorIndices P a :=
    Equiv.subtypeEquivRight eqCut
  let M' := M.toBlock (fun i => cut < label i) (fun i => cut < label i)
  let N := vertexBetaMatrix originalMap row col
  have heM : M' = N.submatrix e e := rfl
  change (ordinaryEndpointProfile (fun i => (s i).toNat)
      (fun i => ∑ j, M⁻¹ i j * originalMap (hh (r j)))).coeff k =
    (ordinaryEndpointProfile (fun i : {i // cut < label i} => (s i.1).toNat)
      (fun i => ∑ j : {i // cut < label i},
        M'⁻¹ i j * originalMap (hh (r j.1)))).coeff k at hcoeff
  rw [heM, Matrix.inv_submatrix_equiv] at hcoeff
  change (betaEndpointRightPolynomial originalMap r s 0).coeff k = _
  rw [show (betaEndpointRightPolynomial originalMap r s 0).coeff k =
    (ordinaryEndpointProfile (fun i => (s i).toNat)
      (fun i => ∑ j, M⁻¹ i j * originalMap (hh (r j)))).coeff k by
        simp only [betaEndpointRightPolynomial, sub_zero, Matrix.mul_apply, vertexIncoming,
          Matrix.of_apply, M], hcoeff]
  apply congrArg (fun z : Polynomial actualField => z.coeff k)
  unfold betaEndpointRightPolynomial ordinaryEndpointProfile
  simp only [sub_zero, Matrix.mul_apply, vertexIncoming, Matrix.of_apply]
  apply congrArg (fun z : Polynomial actualField => 1 - z)
  apply Fintype.sum_equiv e
  intro i
  rw [← e.sum_comp (fun j => N⁻¹ (e i) j * originalMap (hh (row j)))]
  rfl

/-- The complete weak exterior proper determinant is regular even for an arbitrarily
long exterior. This does not say that its border entries are all lower raw variables. -/
theorem lower_exterior_det_regular {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hY) P)
    (hcount : originalSelectedCount (hD := hY) P = 1) :
    let a := P.zeta (interiorBlockLast P b.val.val).castSucc
    let row := fun i : AnchorLowerExteriorIndices P a => P.xi i.1.succ
    let col := fun i : AnchorLowerExteriorIndices P a => P.zeta i.1.castSucc
    ¬ cellSchur Y hY.1 ∣ (vertexBetaMatrix (RingHom.id Lambda) row col).det := by
  classical
  intro a row col
  obtain ⟨e, hr, hc⟩ := exists_lower_exterior_indices_equiv P b hcount
  let ν := OriginalResponseInterval (hD := hY) P (some b) none
  let label := fun i : ν => interiorBlock P i.1.1.1.val
  let cut := interiorBlock P b.val.val
  let row₀ := fun i : ν => originalResponseRows P i.1.1
  let col₀ := fun i : ν => originalResponseCols P i.1.1
  let M := vertexBetaMatrix c.residueMap row₀ col₀
  let W := M.toBlock (fun i => cut < label i) (fun i => cut < label i)
  let Q := vertexBetaMatrix c.residueMap row col
  let _ : Invertible M := c.originalResponseResidueIntervalInverse P (some b) none
  have htri : M.BlockTriangular label := by
    intro i j h
    change interiorBlock P j.1.1.1.val < interiorBlock P i.1.1.1.val at h
    have he : (interiorBlock P j.1.1.1.val : ℤ) < interiorBlock P i.1.1.1.val := by exact_mod_cast h
    exact c.originalResponseInterval_residue_blockTriangular P (some b) none he
  let inv := htri.transpose.invertibleToBlock (OrderDual.toDual cut)
  change Invertible W.transpose at inv
  let _ : Invertible W.transpose := inv
  let _ : Invertible W := Matrix.invertibleOfInvertibleTranspose _
  have he : W = Q.submatrix e e := by
    ext i j
    change c.residueMap (hh (row₀ i.1 - col₀ j.1)) =
      c.residueMap (hh (row (e i) - col (e j)))
    have h' : row₀ i.1 = row (e i) := hr i
    have h'' : col₀ j.1 = col (e j) := hc j
    rw [h', h'']
  have hq : Q.det ≠ 0 := by
    rw [← Matrix.det_submatrix_equiv_self e Q, ← he]
    exact (Matrix.isUnit_det_of_invertible W).ne_zero
  apply (c.residueMap_ne_zero_iff _).mp
  rw [RingHom.map_det]
  exact hq

/-- The whole localized weak exterior coframe specializes to the original cap's outgoing
profile and embeds to the unchanged original coframe, for every degree below the cut. -/
theorem lower_cap_exterior_regular_lift {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hY) P)
    (hcount : originalSelectedCount (hD := hY) P = 1) :
    let a := P.zeta (interiorBlockLast P b.val.val).castSucc
    ∃ R : Polynomial c.RegularRing,
      (∀ k : ℕ, (k : ℤ) < a →
        (R.map c.regularResidue).coeff k =
          (c.originalResidueRightEndpointPolynomial P (some b) none).coeff k) ∧
      (∀ k : ℕ, (k : ℤ) < a →
        (R.map c.regularEmbedding).coeff k =
          (betaEndpointRightPolynomial originalMap (fun i : Fin n => P.xi i.succ)
            (fun i : Fin n => P.zeta i.castSucc) 0).coeff k) ∧
      (a ≤ (c.top : ℤ) → ∀ k, c.regularEmbedding (R.coeff k) ∈ lowerGeneratorField c.top) := by
  intro a
  classical
  let row := fun i : AnchorLowerExteriorIndices P a => P.xi i.1.succ
  let col := fun i : AnchorLowerExteriorIndices P a => P.zeta i.1.castSucc
  let M := vertexBetaMatrix (RingHom.id Lambda) row col
  have hr : ¬ cellSchur Y hY.1 ∣ M.det := lower_exterior_det_regular c P b hcount
  let _ : Invertible (vertexBetaMatrix (algebraMap Lambda c.RegularRing) row col) :=
    c.regularMatrixInverse M hr
  have hspec := low_endpoint_polynomials_specialize c row col a 0
  refine ⟨betaEndpointRightPolynomial (algebraMap Lambda c.RegularRing) row col 0, ?_, ?_, ?_⟩
  · intro k hk
    rw [hspec.2.2]
    exact (lower_cap_outgoing_coeff_eq_exterior c P b hcount hk).symm
  · intro k hk
    rw [hspec.1.2]
    exact (original_outgoing_coeff_eq_lower_exterior P b hk).symm
  · intro ha k
    rw [← Polynomial.coeff_map, hspec.1.2]
    let N := vertexBetaMatrix originalMap row col
    have hm : N = c.regularEmbedding.mapMatrix
        (vertexBetaMatrix (algebraMap Lambda c.RegularRing) row col) := by
      ext i j
      exact (c.regularEmbedding_polynomial (hh (row i - col j))).symm
    let _ : Invertible N := hm ▸ (Invertible.map c.regularEmbedding.mapMatrix
      (vertexBetaMatrix (algebraMap Lambda c.RegularRing) row col))
    have hcol (i : AnchorLowerExteriorIndices P a) : 0 < col i :=
      P.zeta_last ▸ P.zeta_strictAnti (Fin.castSucc_lt_last i.1)
    have hrow (i : AnchorLowerExteriorIndices P a) : row i < a := by
      change P.xi i.1.succ < P.zeta (interiorBlockLast P b.val.val).castSucc
      have hb := (lower_exterior_col_iff P b i.1).mp i.2
      apply interior_block_endpoint_separation P
      rwa [interiorBlockLast_label]
    exact (native_endpoint_coeffs_mem_lower c.top row col a 0
      (fun i j => by have := hrow i; have := hcol j; omega)
      (fun i => by have := hcol i; omega)
      (fun i => by have := hrow i; omega) k).2

/-- The local response at the lower cap of a single selected occurrence. -/
theorem one_anchor_lower_cap_response {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hY) P)
    (hn : originalSelectedCount (hD := hY) P = 1) :
    c.originalHessenbergResponse P (Fin.last _) (Fin.last _) =
      c.originalLocalResponse P (some b) none := by
  classical
  have hpos : 0 < originalSelectedCount (hD := hY) P := by omega
  let i : Fin (originalSelectedCount (hD := hY) P) := ⟨0, hpos⟩
  have he : i.succ = Fin.last (originalSelectedCount (hD := hY) P) :=
    Fin.ext (by simp [i, hn])
  have hsub : Subsingleton (OriginalSelectedBlocks (hD := hY) P) := by
    apply Fintype.card_le_one_iff_subsingleton.mp
    change originalSelectedCount (hD := hY) P ≤ 1
    omega
  change c.originalLocalResponse P (originalHessenbergRows P (Fin.last _))
    (originalHessenbergCols P (Fin.last _)) = _
  rw [originalHessenbergCols_last, ← he, originalHessenbergRows_succ,
    hsub.allEq (originalSelectedEnumeration P i) b]

/-- The local response at the opposite cap retains the actual selected last column. -/
theorem one_anchor_upper_cap_response {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hY) P)
    (hn : originalSelectedCount (hD := hY) P = 1) :
    c.originalHessenbergResponse P 0 0 = c.originalLocalResponse P none (some b) := by
  classical
  have hpos : 0 < originalSelectedCount (hD := hY) P := by omega
  let i : Fin (originalSelectedCount (hD := hY) P) := ⟨0, hpos⟩
  have he : i.castSucc = 0 := rfl
  have hsub : Subsingleton (OriginalSelectedBlocks (hD := hY) P) := by
    apply Fintype.card_le_one_iff_subsingleton.mp
    change originalSelectedCount (hD := hY) P ≤ 1
    omega
  change c.originalLocalResponse P (originalHessenbergRows P 0) (originalHessenbergCols P 0) = _
  rw [originalHessenbergRows_zero, ← he, originalHessenbergCols_castSucc,
    hsub.allEq (originalSelectedEnumeration P i) b]

/-- A low physical derivative of the matched lower cap isolates the actual exterior
coframe with the selected anchor's own normalized incoming coframe. -/
theorem one_anchor_lower_cap_gradient {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hY) P)
    (hn : originalSelectedCount (hD := hY) P = 1)
    (R : Polynomial c.RegularRing)
    (hR : ∀ k : ℕ, (k : ℤ) < P.zeta (interiorBlockLast P b.val.val).castSucc →
      (R.map c.regularResidue).coeff k =
        (c.originalResidueRightEndpointPolynomial P (some b) none).coeff k)
    {j : ℕ+} (hj : c.top < j) {k : ℕ}
    (hk : (k : ℤ) < P.zeta (interiorBlockLast P b.val.val).castSucc)
    (hkS : k ≤ (c.top : ℕ))
    (hjpos : (j : ℤ) = P.zeta (interiorBlockLast P b.val.val).castSucc + (c.top : ℤ) - k) :
    let A := interiorBlockProfile P b.val.val (originalBlockSelected_nonempty P b.val b.property)
    let hA : cellSchur Y hY.1 = A.schur := (originalSelectedProfile_schur P b).symm
    residueGeneratorDeriv c.top ⟨j, ne_of_gt hj⟩
      (c.regularResidue (c.originalHessenbergResponse P (Fin.last _) (Fin.last _))) =
      (c.selectedCoreLeftPolynomial A hA * R.map c.regularResidue).coeff k := by
  intro A hA
  rw [one_anchor_lower_cap_response c P b hn]
  have hg := c.originalLocalResponse_residue_profile_gradient P (some b) none j hj
  have htop := c.originalSelected_endpoint_distance P b
  rw [originalRowSplitEquiv_selected, originalColSplitEquiv_corner, P.zeta_last, sub_zero,
    show P.xi b.val.val.succ - (j : ℤ) = k by omega,
    endpoint_product_laurent_coeff] at hg
  rw [hg, Polynomial.coeff_mul, Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hsum : i.1 + i.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
  rw [hR i.2 (by omega), c.original_left_profile_low_strip P b none i.1 (by omega)]
  have hupper : (interiorBlock P b.val.val : ℤ) < originalResponseUpperCut (hD := hY) P none := by
    change (interiorBlock P b.val.val : ℤ) < (n : ℤ) + 1
    have := interiorBlock_le_size P b.val.val
    omega
  rw [c.original_left_strip_eq_selected_core P b none hupper]

/-- Ordered matching at a lower end no wider than the selected anchor returns its
literal native coframe band, once the two anchor-side native bands agree. It does
not require a bound on the opposite exterior. -/
theorem lower_cap_outgoing_coframe_eq_of_same_native {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n m : ℕ} (P : Profile n) (Q : Profile m)
    (b : OriginalSelectedBlocks (hD := hY) P) (d : OriginalSelectedBlocks (hD := hY) Q)
    (hP : originalSelectedCount (hD := hY) P = 1)
    (hQ : originalSelectedCount (hD := hY) Q = 1)
    (hcap : c.regularResidue (c.originalHessenbergResponse P (Fin.last _) (Fin.last _)) =
      c.regularResidue (c.originalHessenbergResponse Q (Fin.last _) (Fin.last _)))
    {p : ℕ} (ha : P.zeta (interiorBlockLast P b.val.val).castSucc = (p : ℤ))
    (hb : Q.zeta (interiorBlockLast Q d.val.val).castSucc = (p : ℤ)) (hp : p ≤ (c.top : ℕ))
    (hcore : ∀ k < p,
      (c.selectedCoreLeftPolynomial
        (interiorBlockProfile P b.val.val (originalBlockSelected_nonempty P b.val b.property))
        (originalSelectedProfile_schur P b).symm).coeff k =
      (c.selectedCoreLeftPolynomial
        (interiorBlockProfile Q d.val.val (originalBlockSelected_nonempty Q d.val d.property))
        (originalSelectedProfile_schur Q d).symm).coeff k) :
    ∀ k < p,
      (betaEndpointRightPolynomial originalMap (fun i : Fin n => P.xi i.succ)
        (fun i : Fin n => P.zeta i.castSucc) 0).coeff k =
      (betaEndpointRightPolynomial originalMap (fun i : Fin m => Q.xi i.succ)
        (fun i : Fin m => Q.zeta i.castSucc) 0).coeff k := by
  obtain ⟨R, hRres, hRphys, hRlo⟩ := lower_cap_exterior_regular_lift c P b hP
  obtain ⟨S, hSres, hSphys, hSlo⟩ := lower_cap_exterior_regular_lift c Q d hQ
  let L := c.selectedCoreLeftPolynomial
    (interiorBlockProfile P b.val.val (originalBlockSelected_nonempty P b.val b.property))
    (originalSelectedProfile_schur P b).symm
  let L' := c.selectedCoreLeftPolynomial
    (interiorBlockProfile Q d.val.val (originalBlockSelected_nonempty Q d.val d.property))
    (originalSelectedProfile_schur Q d).symm
  have hL : L.coeff 0 = 1 := c.selected_core_left_constant _ _
  have hprod : ∀ k < p, ((R.map c.regularResidue) * L).coeff k =
      ((S.map c.regularResidue) * L).coeff k := by
    intro k hk
    let j : ℕ+ := ⟨p + (c.top : ℕ) - k, by omega⟩
    have hj : c.top < j := by change (c.top : ℕ) < p + (c.top : ℕ) - k; omega
    have hjz : (j : ℤ) = (p : ℤ) + (c.top : ℤ) - k := by
      change ((p + (c.top : ℕ) - k : ℕ) : ℤ) = _
      omega
    have hgr := one_anchor_lower_cap_gradient c P b hP R hRres hj (by omega)
      (show k ≤ (c.top : ℕ) by omega) (by rwa [ha])
    have hgs := one_anchor_lower_cap_gradient c Q d hQ S hSres hj (by omega)
      (show k ≤ (c.top : ℕ) by omega) (by rwa [hb])
    change _ = (L * R.map c.regularResidue).coeff k at hgr
    change _ = (L' * S.map c.regularResidue).coeff k at hgs
    rw [mul_comm (_ : Polynomial (OtherField c.top)) L, ← hgr, hcap, hgs, mul_comm L']
    rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
    have h := hcore i.2 (by omega)
    change L.coeff i.2 = L'.coeff i.2 at h
    rw [← h]
  have hband := SkewCoframeRigidity.Coframe.series_eq_of_mul_eq_trunc p L hL
    ((R.map c.regularResidue : Polynomial (OtherField c.top)) : PowerSeries (OtherField c.top))
    (S.map c.regularResidue) (fun k hk => by
      rw [← Polynomial.coe_mul, Polynomial.coeff_coe, Polynomial.coeff_coe]
      exact hprod k hk)
  intro k hk
  have hr : c.regularResidue (R.coeff k) = c.regularResidue (S.coeff k) := by
    simpa only [Polynomial.coeff_map, Polynomial.coeff_coe] using hband k hk
  have he := eq_of_regularResidue_eq_of_lower c (hRlo (by omega) k) (hSlo (by omega) k) hr
  rw [← hRphys k (by omega), ← hSphys k (by omega), Polynomial.coeff_map,
    Polynomial.coeff_map, he]

end SkewAreaInduction
