/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCornerDescent.Matrix.ResidueEndpointGradient
import SkewCornerDescent.Matrix.ResidueLowerBounds
import Mathlib.RingTheory.PowerSeries.Basic
import SkewCoframeRigidity.Stationary.NeitherCase
import SkewCornerDescent.Matrix.OriginalResiduePolynomialChain
import SkewAreaInduction.HalfBand
import SkewAreaInduction.ModularCaps
import SkewAreaInduction.AnchorEndpointFields
import SkewAreaInduction.SingleAnchorRestorationCaps
import SkewAreaInduction.AnchorCondensation
import SkewRibbonPeriod.CellCut.BoardMatrix

/-!
# Higher raw readout at the selected anchor

The letter at the selected top is substituted by the actual affine relation.
Differentiation uses the independent surviving raw above that top and does not
freeze any coefficient unless its strict lower-field support is proved.
-/

namespace SkewAreaInduction

open CornerGluing SkewCornerDescent.Matrix
open SkewCornerDescent.Matrix.SelectedCoordinate
open scoped BigOperators

private theorem coefficient_convolution_readout {K : Type*} [CommRing K]
    (d : K →+ K) (H : ℕ → K) (P : Polynomial K) (j r : ℕ)
    (hmul : ∀ x y, d (x * y) = x * d y + y * d x)
    (hH : ∀ i, d (H i) = if i = j then 1 else 0) (hP : ∀ i, d (P.coeff i) = 0) :
    d (PowerSeries.coeff (j + r) (PowerSeries.mk H * (P : PowerSeries K))) = P.coeff r := by
  classical
  rw [PowerSeries.coeff_mul, map_sum]
  have hterm (i k : ℕ) : d (H i * P.coeff k) = if i = j then P.coeff k else 0 := by
    rw [hmul, hH, hP, mul_zero, zero_add]
    split_ifs <;> simp
  simp only [PowerSeries.coeff_mk, Polynomial.coeff_coe, hterm]
  rw [Finset.sum_eq_single (j, r)]
  · simp
  · intro u hu huv
    apply ite_eq_right
    intro he
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hu
    apply huv
    exact Prod.ext he (by omega)
  · intro h
    exact (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim

/-- A convolution against the physical residue alphabet returns the indicated
coefficient when the complete input polynomial omits the differentiated raw. -/
theorem residue_coeff_readout {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) (j : ℕ+) (hj : c.top < j)
    (P : Polynomial (OtherField c.top))
    (hP : ∀ k, P.coeff k ∈ residueLowerField c.top j) (r : ℕ) :
    residueGeneratorDeriv c.top ⟨j, ne_of_gt hj⟩
      (PowerSeries.coeff ((j : ℕ) + r)
        (PowerSeries.mk (fun n => c.residueMap (hh (n : ℤ))) *
          (P : PowerSeries (OtherField c.top)))) = P.coeff r := by
  let d := residueGeneratorDeriv c.top ⟨j, ne_of_gt hj⟩
  let D : OtherField c.top →+ OtherField c.top :=
    { toFun := d, map_zero' := d.map_zero, map_add' := d.map_add }
  refine coefficient_convolution_readout D
    (fun i => c.residueMap (hh (i : ℤ))) P (j : ℕ) r ?_ ?_ ?_
  · intro x y
    change d (x * y) = x * d y + y * d x
    exact (by simpa only [smul_eq_mul] using d.leibniz x y)
  · intro i
    change d (c.residueMap (hh (i : ℤ))) = _
    unfold d
    rw [c.residue_hh_higher_derivative j hj]
    have he : (i : ℤ) = (j : ℤ) ↔ i = (j : ℕ) := by exact_mod_cast Iff.rfl
    simp only [he]
  · exact fun i => residueGeneratorDeriv_lower _ _ (hP i)

/-- A single complete convolution observation in the physical residue alphabet supplies
the whole requested short jet by differentiating at the distinct surviving generators. -/
theorem residue_jet_of_convolution_eq {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) (A B : Polynomial (OtherField c.top)) {N w : ℕ}
    (hw : (c.top : ℕ) + w ≤ N)
    (hlo : ∀ j : ℕ+, c.top < j → (j : ℕ) + w > N →
      ∀ k, A.coeff k ∈ residueLowerField c.top j ∧ B.coeff k ∈ residueLowerField c.top j)
    (h : PowerSeries.coeff N (PowerSeries.mk (fun n => c.residueMap (hh (n : ℤ))) *
        (A : PowerSeries (OtherField c.top))) =
      PowerSeries.coeff N (PowerSeries.mk (fun n => c.residueMap (hh (n : ℤ))) *
        (B : PowerSeries (OtherField c.top)))) :
    ∀ r < w, A.coeff r = B.coeff r := by
  intro r hr
  let j : ℕ+ := ⟨N - r, by have := c.top.pos; omega⟩
  have hj : c.top < j := by change (c.top : ℕ) < N - r; omega
  have hN : (j : ℕ) + r = N := by change N - r + r = N; omega
  have hlo' := hlo j hj (by change N - r + w > N; omega)
  have ha := residue_coeff_readout c j hj A (fun k => (hlo' k).1) r
  have hb := residue_coeff_readout c j hj B (fun k => (hlo' k).2) r
  rw [hN, h] at ha
  rw [hN] at hb
  exact ha.symm.trans hb

/-- The common unit-constant context may be canceled in the recovered residue jet. -/
theorem residue_jet_cancel_context {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) (U A B : Polynomial (OtherField c.top)) {w : ℕ}
    (hu : U.coeff 0 = 1)
    (h : ∀ k < w, (U * A).coeff k = (U * B).coeff k) :
    ∀ k < w, A.coeff k = B.coeff k := by
  have he := SkewCoframeRigidity.Coframe.series_eq_of_mul_eq_trunc w U hu
    (A : PowerSeries (OtherField c.top)) B (fun k hk => by
      simpa only [← Polynomial.coe_mul, Polynomial.coeff_coe, mul_comm A U, mul_comm B U] using h k hk)
  intro k hk
  simpa only [Polynomial.coeff_coe] using he k hk

/-- The surviving high raw can be differentiated in the original polynomial before
passing to the residue. The correction is zero exactly because the selected prime
does not involve that high raw. -/
theorem residue_high_raw_deriv_eq {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) (j : ℕ+) (hj : c.top < j) (P : Lambda) :
    residueGeneratorDeriv c.top ⟨j, ne_of_gt hj⟩ (c.residueMap P) =
      c.residueMap (MvPolynomial.pderiv j P) := by
  have hnot : j ∉ (cellSchur Y hY.1).vars := by
    intro hvar
    have hs : (j : ℕ) ≤ polynomialSpan (cellSchur Y hY.1) := Finset.le_sup hvar
    rw [polynomialSpan_cellSchur hY, ← c.span_eq] at hs
    exact (not_le_of_gt hj) hs
  rw [c.original_residue_polynomial_chain j (ne_of_gt hj) P,
    MvPolynomial.pderiv_eq_zero_of_notMem_vars hnot, map_zero, mul_zero, sub_zero]

/-- The highest protected derivative of a residue ratio recovers the derivative of
its numerator divided by the same denominator. All letters in the denominator
must actually precede that raw. -/
theorem residue_deriv_ratio_eq {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) (j : ℕ+) (hj : c.top < j) (P B : Lambda)
    (hB : c.residueMap B ≠ 0)
    (hlo : c.residueMap B ∈ residueLowerField c.top j) :
    residueGeneratorDeriv c.top ⟨j, ne_of_gt hj⟩ (c.residueMap P / c.residueMap B) =
      c.residueMap (MvPolynomial.pderiv j P) / c.residueMap B := by
  let d := residueGeneratorDeriv c.top ⟨j, ne_of_gt hj⟩
  have hb : d (c.residueMap B) = 0 := residueGeneratorDeriv_lower _ _ hlo
  have hh := d.leibniz (c.residueMap P / c.residueMap B) (c.residueMap B)
  change d (c.residueMap P / c.residueMap B * c.residueMap B) =
    c.residueMap P / c.residueMap B * d (c.residueMap B) +
      c.residueMap B * d (c.residueMap P / c.residueMap B) at hh
  rw [div_mul_cancel₀ _ hB, hb, mul_zero, zero_add] at hh
  change d (c.residueMap P / c.residueMap B) = _
  apply (eq_div_iff hB).mpr
  rw [mul_comm, ← hh]
  exact residue_high_raw_deriv_eq c j hj P

section OriginalFirstHead

open SkewCofactorIndependence SkewCoframeRigidity.Coframe SkewCoframeRigidity

private theorem physical_coeff_embed_eq {n : ℕ} (D : BetaDiagram (n + 1)) (i : ℕ) :
    physicalEmbed ((physicalCoframe D).coeff i) = (coframe D).coeff i := by
  rw [← Polynomial.coeff_map, physicalCoframe_map]

/-- A first discrepancy of the original terminal response picks an actual common
completed prefix and the actual next events, in the original row order. -/
theorem incoming_cap_of_physical_first_head {n : ℕ} {F H : BetaDiagram (n + 1)}
    (hFn : IsNorm F) (hHn : IsNorm H) (hF : F.Connected) (hH : H.Connected)
    (hs : span F = span H) {k : ℕ}
    (hbefore : ∀ j < k, (physicalCoframe F.rotation).coeff j =
      (physicalCoframe H.rotation).coeff j)
    (hfirst : (physicalCoframe F.rotation).coeff k ≠ (physicalCoframe H.rotation).coeff k) :
    ∃ R : IncomingCapAt F H, span R.cap = k ∧
      SkewCoframeRigidity.FixedCap.betaOf R.cap F R.t -
          SkewCoframeRigidity.FixedCap.betaOf R.cap H R.t =
        physicalEmbed ((physicalCoframe F.rotation).coeff k - (physicalCoframe H.rotation).coeff k) := by
  refine first_incoming_cap_of_left_band hFn hHn hF hH hs
    (map_ne_zero_iff _ physicalEmbed.injective |>.mpr (sub_ne_zero.mpr hfirst)) ?_ ?_
  · intro j hj
    rw [fixed_leftCoframe_eq_rotated_coframe F hF,
      fixed_leftCoframe_eq_rotated_coframe H hH,
      ← physical_coeff_embed_eq, ← physical_coeff_embed_eq, hbefore j hj]
  · rw [Polynomial.coeff_sub, fixed_leftCoframe_eq_rotated_coframe F hF,
      fixed_leftCoframe_eq_rotated_coframe H hH, map_sub,
      physical_coeff_embed_eq, physical_coeff_embed_eq]

set_option maxHeartbeats 1200000 in
/-- A reflected first discrepancy on two actual equal-whole cell diagrams selects
the next events on their canonical original boards. Neither cell diagram is charted. -/
theorem incoming_cap_of_cell_first_head {F H : SkewGluing.Diagram}
    (hF : SkewGluing.IsConnectedSkew F) (hH : SkewGluing.IsConnectedSkew H)
    (hfull : SkewGluing.cellSchur F = SkewGluing.cellSchur H) {k : ℕ}
    (hbefore : ∀ j < k, (cellPhysicalCoframe (SkewGluing.rotate F)).coeff j =
      (cellPhysicalCoframe (SkewGluing.rotate H)).coeff j)
    (hfirst : (cellPhysicalCoframe (SkewGluing.rotate F)).coeff k ≠
      (cellPhysicalCoframe (SkewGluing.rotate H)).coeff k) :
    ∃ (n : ℕ) (P Q : SkewGluing.Profile n),
      SkewGluing.cellProfile F = ⟨n, P⟩ ∧ SkewGluing.cellProfile H = ⟨n, Q⟩ ∧
      ∃ R : IncomingCapAt (profileBetaDiagram P) (profileBetaDiagram Q), span R.cap = k ∧
        SkewCoframeRigidity.FixedCap.betaOf R.cap (profileBetaDiagram P) R.t -
            SkewCoframeRigidity.FixedCap.betaOf R.cap (profileBetaDiagram Q) R.t =
          physicalEmbed ((cellPhysicalCoframe (SkewGluing.rotate F)).coeff k -
            (cellPhysicalCoframe (SkewGluing.rotate H)).coeff k) := by
  have hr := SkewGluing.cellProfile_fst_eq_of_cellSchur_eq hF hH hfull
  have hs := (native_profile_span hF).trans
    ((SkewGluing.span_eq_of_cellSchur_eq hF hH hfull).trans (native_profile_span hH).symm)
  unfold cellPhysicalCoframe at hbefore hfirst ⊢
  rw [SkewGluing.cellProfile_rotate hF, SkewGluing.cellProfile_rotate hH] at hbefore hfirst ⊢
  change (∀ j < k,
    (physicalCoframe (profileBetaDiagram (SkewGluing.cellProfile F).2.rotate)).coeff j =
    (physicalCoframe (profileBetaDiagram (SkewGluing.cellProfile H).2.rotate)).coeff j) at hbefore
  change (physicalCoframe (profileBetaDiagram (SkewGluing.cellProfile F).2.rotate)).coeff k ≠
    (physicalCoframe (profileBetaDiagram (SkewGluing.cellProfile H).2.rotate)).coeff k at hfirst
  rw [profileBetaDiagram_rotate, profileBetaDiagram_rotate] at hbefore hfirst
  generalize hP : SkewGluing.cellProfile F = P at hr hs hbefore hfirst ⊢
  generalize hQ : SkewGluing.cellProfile H = Q at hr hs hbefore hfirst ⊢
  obtain ⟨p, P⟩ := P
  obtain ⟨q, Q⟩ := Q
  change p = q at hr
  subst q
  have h := incoming_cap_of_physical_first_head (F := profileBetaDiagram P)
    (H := profileBetaDiagram Q) P.zeta_last Q.zeta_last
    (profileBetaDiagram_connected P) (profileBetaDiagram_connected Q) hs hbefore hfirst
  refine ⟨p, P, Q, rfl, rfl, ?_⟩
  simpa only [profileBetaDiagram_rotate] using h

private theorem residue_injective_on_lower_polynomial {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {P Q : Lambda}
    (hP : P ∈ MvPolynomial.supported ℚ {j : ℕ+ | j < c.top})
    (hQ : Q ∈ MvPolynomial.supported ℚ {j : ℕ+ | j < c.top})
    (he : c.residueMap P = c.residueMap Q) : P = Q := by
  apply sub_eq_zero.mp
  by_contra hn
  have hd : cellSchur Y hY.1 ∣ P - Q := by
    apply (c.residueMap_eq_zero_iff _).mp
    rw [map_sub, he, sub_self]
  exact c.not_dvd_lower hn (Subalgebra.sub_mem _ hP hQ) hd

private theorem corner_mem_supported_of_top_le {n : ℕ} (A : BetaDiagram (n + 1))
    (z : ℕ+) (hz : A.largestLabel ≤ (z : ℤ)) :
    A.cornerCoefficient ∈ MvPolynomial.supported ℚ {j : ℕ+ | j < z} := by
  apply MvPolynomial.mem_supported.mpr
  intro j hj
  have h := vars_cornerCoefficient_le A hj
  change (j : ℤ) ≤ A.largestLabel - 2 at h
  change (j : ℕ) < (z : ℕ)
  omega

private theorem whole_mem_supported_of_top_lt {n : ℕ} (A : BetaDiagram (n + 1))
    (z : ℕ+) (hz : A.largestLabel < (z : ℤ)) :
    A.schur ∈ MvPolynomial.supported ℚ {j : ℕ+ | j < z} := by
  apply MvPolynomial.mem_supported.mpr
  intro j hj
  have h := A.vars_le_largestLabel j hj
  change (j : ℕ) < (z : ℕ)
  omega

/-- A positive head strictly below the selected span loses no information in its
signed leading-cofactor ratio at residue. The numerator is the entire head, not
its leading part, and the proof lifts the complete cross product. -/
theorem head_whole_eq_of_lower_residue_ratio {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n m : ℕ} (A : BetaDiagram (n + 1)) (B : BetaDiagram (m + 1))
    (hA : A.Connected) (hB : B.Connected)
    (ha : A.largestLabel < (c.top : ℤ)) (hb : B.largestLabel < (c.top : ℤ))
    (he : c.residueMap A.cornerCoefficient / c.residueMap A.schur =
      c.residueMap B.cornerCoefficient / c.residueMap B.schur) : A.schur = B.schur := by
  let S := MvPolynomial.supported ℚ {j : ℕ+ | j < c.top}
  have hAS : A.schur ∈ S := whole_mem_supported_of_top_lt A c.top ha
  have hBS : B.schur ∈ S := whole_mem_supported_of_top_lt B c.top hb
  have hAc : A.cornerCoefficient ∈ S := corner_mem_supported_of_top_le A c.top ha.le
  have hBc : B.cornerCoefficient ∈ S := corner_mem_supported_of_top_le B c.top hb.le
  have hnA := (c.residueMap_ne_zero_iff A.schur).mpr (c.not_dvd_lower A.schur_ne_zero hAS)
  have hnB := (c.residueMap_ne_zero_iff B.schur).mpr (c.not_dvd_lower B.schur_ne_zero hBS)
  have e := (div_eq_div_iff hnA hnB).mp he
  rw [← map_mul, ← map_mul] at e
  have eq := residue_injective_on_lower_polynomial c (S.mul_mem hAc hBS) (S.mul_mem hBc hAS) e
  apply schur_eq_of_corner_ratio_eq A B hA hB
  rw [mul_comm A.schur B.cornerCoefficient, mul_comm B.schur A.cornerCoefficient]
  exact eq.symm

/-- Above the genuine next-event cut, the completed common prefix contains exactly
the parent's original row and column labels, shifted by the cut. In particular,
the closing column introduced at the cut does not occur in the open comparison. -/
theorem incoming_cap_flags_above_cut {n : ℕ} {F H : BetaDiagram (n + 1)}
    (hF : F.Connected) (R : IncomingCapAt F H) {z : ℤ} (hz : (R.t : ℤ) < z) :
    (z ∈ Set.range F.row ↔ z - R.t ∈ Set.range R.cap.row) ∧
      (z ∈ Set.range F.col ↔ z - R.t ∈ Set.range R.cap.col) := by
  classical
  have hlate (i : Fin (n + 1)) (hi : R.q < i.val) : F.row i ≤ (R.t : ℤ) :=
    (F.row_strictAnti.antitone (show (⟨R.q + 1, by have := R.proper; omega⟩ :
      Fin (n + 1)) ≤ i by
        change R.q + 1 ≤ i.val
        omega)).trans R.boundD
  have hcol (i : Fin (n + 1)) (hi : R.q ≤ i.val) : F.col i ≤ (R.t : ℤ) := by
    by_cases he : i = Fin.last n
    · have hm := F.col_strictAnti.antitone (show (⟨R.q, by have := R.proper; omega⟩ :
          Fin (n + 1)) ≤ i by
        rw [he]
        exact Fin.le_last _)
      have ht := hF.2 (⟨R.q, by have := R.proper; omega⟩ : Fin (n + 1))
        (by have := R.proper; exact Nat.succ_lt_succ this)
      exact hm.trans (ht.trans R.boundD)
    · have hin : i.val + 1 < n + 1 := by
        have h := Fin.val_lt_last he
        omega
      exact (hF.2 i hin).trans (hlate ⟨i.val + 1, hin⟩ (by simp; omega))
  constructor
  · constructor
    · rintro ⟨i, hi⟩
      have hl : i.val ≤ R.q := by
        by_contra! h
        exact (not_lt_of_ge ((hlate i h).trans_eq rfl)) (hi.symm ▸ hz)
      let j : Fin (R.q + 1) := ⟨i.val, by omega⟩
      have h := R.matchD.1 j
      have he : Fin.castLE (by have := R.proper; omega : R.q + 1 ≤ n + 1) j = i :=
        Fin.ext rfl
      rw [he, hi] at h
      exact ⟨j, h.symm⟩
    · rintro ⟨i, he⟩
      refine ⟨Fin.castLE (by have := R.proper; omega) i, ?_⟩
      have h := R.matchD.1 i
      rw [he] at h
      omega
  · constructor
    · rintro ⟨i, hi⟩
      have hl : i.val < R.q := by
        by_contra! h
        have he := hcol i h
        omega
      let j : Fin R.q := ⟨i.val, hl⟩
      have h := R.matchD.2 j
      have he : Fin.castLE (by have := R.proper; omega : R.q + 1 ≤ n + 1) j.castSucc = i :=
        Fin.ext rfl
      rw [he, hi] at h
      exact ⟨j.castSucc, h.symm⟩
    · rintro ⟨i, hi⟩
      have hn : i ≠ Fin.last R.q := by
        intro h
        rw [h, R.norm] at hi
        omega
      let j := i.castPred hn
      have h := R.matchD.2 j
      rw [Fin.castSucc_castPred, hi] at h
      exact ⟨Fin.castLE (by have := R.proper; omega) i, by omega⟩

/-- Two exact condensation identities and a nonzero difference of their normalized
cap residues give the regular nonzero residue of the prime-cleared first response.
The cofactor is supplied in factored form with one actual occurrence of the anchor. -/
theorem first_head_pole_of_condensation {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {K b₀ b₁ L E₀ E₁ Z₀ Z₁ P₀ P₁ : Lambda}
    (hK : ¬ cellSchur Y hY.1 ∣ K) (hb₀ : ¬ cellSchur Y hY.1 ∣ b₀)
    (hb₁ : ¬ cellSchur Y hY.1 ∣ b₁) (hL : ¬ cellSchur Y hY.1 ∣ L)
    (hE₀ : L * P₀ = K * E₀ + cellSchur Y hY.1 * Z₀)
    (hE₁ : L * P₁ = K * E₁ + cellSchur Y hY.1 * Z₁)
    (hne : c.residueMap P₀ / c.residueMap b₀ ≠ c.residueMap P₁ / c.residueMap b₁) :
    ∃ x : c.RegularRing, c.regularResidue x ≠ 0 ∧
      c.regularEmbedding x = originalMap E₀ / originalMap (K * b₀) -
        originalMap E₁ / originalMap (K * b₁) := by
  have hK₀ := (c.residueMap_ne_zero_iff K).2 hK
  have hB₀ := (c.residueMap_ne_zero_iff b₀).2 hb₀
  have hB₁ := (c.residueMap_ne_zero_iff b₁).2 hb₁
  have hL₀ := (c.residueMap_ne_zero_iff L).2 hL
  have hz : c.residueMap (cellSchur Y hY.1) = 0 := (c.residueMap_eq_zero_iff _).2 dvd_rfl
  let d₀ : c.selectedIdeal.primeCompl :=
    ⟨K * b₀, fun h => (mul_ne_zero hK₀ hB₀) (by
      rw [← map_mul]
      exact RingHom.mem_ker.mp h)⟩
  let d₁ : c.selectedIdeal.primeCompl :=
    ⟨K * b₁, fun h => (mul_ne_zero hK₀ hB₁) (by
      rw [← map_mul]
      exact RingHom.mem_ker.mp h)⟩
  refine ⟨IsLocalization.mk' c.RegularRing E₀ d₀ - IsLocalization.mk' c.RegularRing E₁ d₁, ?_, ?_⟩
  · intro hh
    rw [map_sub, c.regularResidue_fraction, c.regularResidue_fraction, sub_eq_zero] at hh
    change c.residueMap E₀ / c.residueMap (K * b₀) =
      c.residueMap E₁ / c.residueMap (K * b₁) at hh
    rw [map_mul, map_mul] at hh
    have h0 := congrArg c.residueMap hE₀
    have h1 := congrArg c.residueMap hE₁
    simp only [map_mul, map_add, hz, zero_mul, add_zero] at h0 h1
    have e := (div_eq_div_iff (mul_ne_zero hK₀ hB₀) (mul_ne_zero hK₀ hB₁)).mp hh
    apply hne
    apply (div_eq_div_iff hB₀ hB₁).mpr
    apply mul_left_cancel₀ hL₀
    rw [← mul_assoc, ← mul_assoc, h0, h1]
    linear_combination e
  · rw [map_sub, c.regularEmbedding_fraction, c.regularEmbedding_fraction]

/-- For two positive candidate heads of the same span below the selected anchor,
the highest protected raw of their capped residue ratios identifies their whole.
Only the head ratios are compared; the common literal cap stays fixed. -/
theorem head_whole_eq_of_capped_residue_ratio {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {u n m : ℕ} (K : BetaDiagram (u + 1))
    (A : BetaDiagram (n + 1)) (B : BetaDiagram (m + 1))
    (hK : IsNorm K) (hA : IsNorm A) (hB : IsNorm B)
    (hAc : A.Connected) (hBc : B.Connected)
    (ha : A.largestLabel < (c.top : ℤ)) (hb : B.largestLabel < (c.top : ℤ))
    (hcap : (c.top : ℤ) < K.largestLabel) (hs : A.largestLabel = B.largestLabel)
    (hKreg : ¬ cellSchur Y hY.1 ∣ K.cornerCoefficient)
    (he : c.residueMap (splice K A hK hA).schur / c.residueMap A.schur =
      c.residueMap (splice K B hK hB).schur / c.residueMap B.schur) :
    A.schur = B.schur := by
  let W := splice K A hK hA
  let V := splice K B hK hB
  let j : ℕ+ := ⟨W.largestLabel.toNat, by have := W.largestLabel_pos; omega⟩
  have hjW : (j : ℤ) = W.largestLabel := Int.toNat_of_nonneg W.largestLabel_pos.le
  have hjV : (j : ℤ) = V.largestLabel := by
    rw [hjW, largestLabel_splice, largestLabel_splice, hs]
  have hj : c.top < j := by
    have h := A.largestLabel_pos
    rw [largestLabel_splice] at hjW
    change (c.top : ℕ) < (j : ℕ)
    omega
  have hAS := whole_mem_supported_of_top_lt A c.top ha
  have hBS := whole_mem_supported_of_top_lt B c.top hb
  have hnA := (c.residueMap_ne_zero_iff A.schur).2 (c.not_dvd_lower A.schur_ne_zero hAS)
  have hnB := (c.residueMap_ne_zero_iff B.schur).2 (c.not_dvd_lower B.schur_ne_zero hBS)
  have hlA := residueLowerField_mono hj.le (c.residue_lower_polynomial hAS)
  have hlB := residueLowerField_mono hj.le (c.residue_lower_polynomial hBS)
  have hd := congrArg (residueGeneratorDeriv c.top ⟨j, ne_of_gt hj⟩) he
  rw [residue_deriv_ratio_eq c j hj _ _ hnA hlA, residue_deriv_ratio_eq c j hj _ _ hnB hlB] at hd
  have hj' : j = ⟨V.largestLabel.toNat, by have := V.largestLabel_pos; omega⟩ := by
    apply Subtype.ext
    change W.largestLabel.toNat = V.largestLabel.toNat
    exact congrArg Int.toNat (hjW.symm.trans hjV)
  rw [show MvPolynomial.pderiv j W.schur = W.cornerCoefficient from W.pderiv_schur_largest,
    show MvPolynomial.pderiv j V.schur = V.cornerCoefficient from
      hj'.symm ▸ V.pderiv_schur_largest] at hd
  rw [cornerCoefficient_splice, cornerCoefficient_splice, map_mul, map_mul,
    mul_div_assoc, mul_div_assoc] at hd
  have hnK := (c.residueMap_ne_zero_iff K.cornerCoefficient).2 hKreg
  exact head_whole_eq_of_lower_residue_ratio c A B hAc hBc ha hb (mul_left_cancel₀ hnK hd)

open SkewCoframeRigidity.FixedCap in
private theorem right_cap_poly_eq {K : Type*} [Field K] {r : ℕ}
    (h : ℕ → K) (D : BetaDiagram (r + 1)) :
    capPoly (coframeVecOf h D) (colPos D) = coframeOf h D := rfl

open SkewCoframeRigidity.FixedCap in
private theorem normalized_splice_series {K : Type*} [Field K] {r s : ℕ}
    (h : ℕ → K) (D : BetaDiagram (r + 1)) (E : BetaDiagram (s + 1))
    (hD : IsNorm D) (hE : IsNorm E)
    (hd : (properMatrixOf h D).det ≠ 0) (he : (properMatrixOf h E).det ≠ 0) :
    schurOf h (splice D E hD hE) = cornerOf h D * cornerOf h E *
      PowerSeries.coeff ((E.row 0 + D.row 0).toNat) (PowerSeries.mk h *
        ((leftCoframeOf h D * coframeOf h E : Polynomial K) : PowerSeries K)) := by
  rw [← right_cap_poly_eq h E]
  exact schurOf_splice (h := h) (hK := hD) (hB := hE)
    (leftVecOf h D) (coframeVecOf h E) (leftVecOf_vecMul h D hd.isUnit)
    (properMatrix_mulVec_coframeVecOf h E he) hd.isUnit

private theorem residue_letter_eq {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) (z : ℤ) :
    letterOf (fun n => c.residueMap (hh (n : ℤ))) z = c.residueMap (complete z) := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [letterOf, ite_eq_left hz, complete_of_neg hz, map_zero]
  · rw [letterOf, ite_eq_right (by omega), Int.toNat_zero, Nat.cast_zero, hh_zero, complete_zero]
  · let k : ℕ+ := ⟨z.toNat, by omega⟩
    have hk : ((k : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz.le
    rw [letterOf, ite_eq_right (not_lt_of_ge hz.le)]
    change c.residueMap (hh ((k : ℕ) : ℤ)) = c.residueMap (complete z)
    rw [← hk, hh_pnat, complete_nat]

private theorem residue_schur_beta {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {r : ℕ} (D : BetaDiagram r) :
    schurOf (fun n => c.residueMap (hh (n : ℤ))) D = c.residueMap D.schur := by
  have h : fullMatrixOf (fun n => c.residueMap (hh (n : ℤ))) D = c.residueMap.mapMatrix D.matrix := by
    ext i j : 1
    exact residue_letter_eq c _
  rw [schurOf, h, ← RingHom.map_det]
  rfl

private theorem residue_corner_beta {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {r : ℕ} (D : BetaDiagram (r + 1)) :
    cornerOf (fun n => c.residueMap (hh (n : ℤ))) D = c.residueMap D.cornerCoefficient := by
  have h : properMatrixOf (fun n => c.residueMap (hh (n : ℤ))) D =
      c.residueMap.mapMatrix D.cornerBoard := by
    ext i j : 1
    exact residue_letter_eq c _
  rw [cornerOf, h, ← RingHom.map_det]
  simp only [BetaDiagram.cornerCoefficient, BetaDiagram.cornerPolynomial, map_mul, map_pow,
    map_neg, map_one]

open SkewCoframeRigidity.FixedCap in
/-- The actual residue of the spliced whole keeps both complete coframes. Both
proper inverse determinants are required to survive the selected specialization. -/
theorem residue_splice_convolution {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {r s : ℕ}
    (D : BetaDiagram (r + 1)) (E : BetaDiagram (s + 1))
    (hD : IsNorm D) (hE : IsNorm E)
    (hd : c.residueMap D.cornerCoefficient ≠ 0)
    (he : c.residueMap E.cornerCoefficient ≠ 0) :
    let h := fun n : ℕ => c.residueMap (hh (n : ℤ))
    c.residueMap (splice D E hD hE).schur =
      c.residueMap D.cornerCoefficient * c.residueMap E.cornerCoefficient *
      PowerSeries.coeff ((E.row 0 + D.row 0).toNat) (PowerSeries.mk h *
        ((leftCoframeOf h D * coframeOf h E : Polynomial (OtherField c.top)) :
            PowerSeries (OtherField c.top))) := by
  intro h
  have hd' : (properMatrixOf h D).det ≠ 0 := by
    intro hz
    apply hd
    rw [← residue_corner_beta c D, cornerOf, hz, mul_zero]
  have he' : (properMatrixOf h E).det ≠ 0 := by
    intro hz
    apply he
    rw [← residue_corner_beta c E, cornerOf, hz, mul_zero]
  have hsplice := normalized_splice_series h D E hD hE hd' he'
  rw [residue_schur_beta, residue_corner_beta, residue_corner_beta] at hsplice
  exact hsplice

open SkewCoframeRigidity.FixedCap in
/-- Both directed residue coframes use only the surviving generators below any
protecting raw at or above the whole's span. The proper inverse and both borders
are controlled over the same strict coefficient field. -/
theorem residue_beta_coframes_mem_lower {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {r : ℕ} (D : BetaDiagram (r + 1))
    (j : ℕ+) (hj : c.top < j) (hspan : D.largestLabel ≤ (j : ℤ))
    (hd : c.residueMap D.cornerCoefficient ≠ 0) (k : ℕ) :
    let h := fun n : ℕ => c.residueMap (hh (n : ℤ))
    (leftCoframeOf h D).coeff k ∈ residueLowerField c.top j ∧
      (coframeOf h D).coeff k ∈ residueLowerField c.top j := by
  classical
  intro h
  let M := properMatrixOf h D
  let S := residueLowerField c.top j
  have ht : M.det ≠ 0 := by
    intro hz
    apply hd
    rw [← residue_corner_beta c D, cornerOf]
    change (-1 : OtherField c.top) ^ r * M.det = 0
    rw [hz, mul_zero]
  let : Invertible M := Matrix.invertibleOfIsUnitDet M ht.isUnit
  have hentry (z : ℤ) (hz : z < (j : ℤ)) : letterOf h z ∈ S := by
    by_cases hneg : z < 0
    · rw [letterOf, ite_eq_left hneg]
      exact S.zero_mem
    · rw [letterOf, ite_eq_right hneg]
      change c.residueMap (hh (z.toNat : ℤ)) ∈ S
      rw [Int.toNat_of_nonneg (by omega)]
      exact c.residue_hh_mem_lower j hj z hz
  have hm (i l : Fin r) : M i l ∈ S := by
    change letterOf h (D.row i.succ - D.col l.castSucc) ∈ S
    apply hentry
    have := D.index_lt_largestLabel i.succ l.castSucc (Or.inl (Fin.succ_ne_zero i))
    omega
  have hI (i l : Fin r) : M⁻¹ i l ∈ S := by
    rw [← Matrix.invOf_eq_nonsing_inv]
    exact inverse_entries_mem_subfield S M hm i l
  have hp (g : Fin r → OtherField c.top) (d : Fin r → ℕ) (hg : ∀ i, g i ∈ S) :
      (capPoly g d).coeff k ∈ S := by
    unfold capPoly
    rw [Polynomial.coeff_add]
    apply S.add_mem
    · rw [Polynomial.coeff_one]
      split_ifs <;> first | exact S.zero_mem | exact S.one_mem
    · rw [Polynomial.finsetSum_coeff]
      apply S.sum_mem
      intro i _
      rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
      split_ifs <;> first | exact S.zero_mem | exact hg i
  constructor
  · apply hp
    intro i
    unfold leftVecOf
    rw [Pi.neg_apply, Matrix.vecMul, dotProduct]
    apply S.neg_mem
    apply S.sum_mem
    intro l _
    apply S.mul_mem _ (hI l i)
    apply hentry
    have := D.index_lt_largestLabel 0 l.castSucc (Or.inr (Fin.castSucc_lt_last l).ne)
    omega
  · rw [← right_cap_poly_eq h D]
    apply hp
    intro i
    unfold coframeVecOf
    rw [Pi.neg_apply, Matrix.mulVec, dotProduct]
    apply S.neg_mem
    apply S.sum_mem
    intro l _
    apply S.mul_mem (hI i l)
    apply hentry
    have := D.index_lt_largestLabel l.succ (Fin.last r) (Or.inl (Fin.succ_ne_zero l))
    omega

/-- At or below the selected span the nonzero proper corner uses only lower raws. -/
theorem residue_corner_ne_of_short {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {r : ℕ} (D : BetaDiagram (r + 1))
    (hD : D.Connected) (hs : D.largestLabel ≤ (c.top : ℤ)) :
    c.residueMap D.cornerCoefficient ≠ 0 := by
  apply (c.residueMap_ne_zero_iff _).2
  apply c.not_dvd_lower
  · exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (D.cornerPolynomial_ne_zero hD)
  · exact corner_mem_supported_of_top_le D c.top hs

/-- A surviving signed corner gives a nonsingular proper residue matrix. -/
theorem proper_residue_det_ne {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {r : ℕ} (B : BetaDiagram (r + 1))
    (hB : c.residueMap B.cornerCoefficient ≠ 0) :
    (properMatrixOf (fun i : ℕ => c.residueMap (hh (i : ℤ))) B).det ≠ 0 := by
  intro he
  apply hB
  rw [← residue_corner_beta c B, cornerOf, he, mul_zero]

open SkewCoframeRigidity.FixedCap in
/-- At a single fixed regular cap above the anchor span, equal capped residue ratios
of two positive heads of the same shorter span give the entire short head jet. -/
theorem capped_residue_head_jet {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {u n m : ℕ} (K : BetaDiagram (u + 1))
    (A : BetaDiagram (n + 1)) (B : BetaDiagram (m + 1))
    (hK : IsNorm K) (hA : IsNorm A) (hB : IsNorm B)
    (hAc : A.Connected) (hBc : B.Connected)
    (ha : A.largestLabel < (c.top : ℤ)) (hb : B.largestLabel < (c.top : ℤ))
    (hcap : (c.top : ℤ) < K.largestLabel) (hs : A.largestLabel = B.largestLabel)
    (hKreg : ¬ cellSchur Y hY.1 ∣ K.cornerCoefficient)
    (he : c.residueMap (splice K A hK hA).schur / c.residueMap A.schur =
      c.residueMap (splice K B hK hB).schur / c.residueMap B.schur) :
    let h := fun n : ℕ => c.residueMap (hh (n : ℤ))
    ∀ k < span A, (coframeOf h A).coeff k = (coframeOf h B).coeff k := by
  intro h
  have hwhole := head_whole_eq_of_capped_residue_ratio c K A B hK hA hB hAc hBc ha hb
    hcap hs hKreg he
  have hcorner := cornerCoefficient_eq_of_whole_eq hAc hBc hwhole
  have hAS := whole_mem_supported_of_top_lt A c.top ha
  have ha' := (c.residueMap_ne_zero_iff A.schur).2 (c.not_dvd_lower A.schur_ne_zero hAS)
  have hEq : c.residueMap (splice K A hK hA).schur =
      c.residueMap (splice K B hK hB).schur := by
    rw [← hwhole] at he
    exact (div_left_inj' ha').mp he
  have hnK := (c.residueMap_ne_zero_iff K.cornerCoefficient).2 hKreg
  have hnA := residue_corner_ne_of_short c A hAc ha.le
  have hnB := residue_corner_ne_of_short c B hBc hb.le
  have a₀ := residue_splice_convolution c K A hK hA hnK hnA
  have b₀ := residue_splice_convolution c K B hK hB hnK hnB
  let w := span A
  let N := (A.row 0 + K.row 0).toNat
  have hA0 : A.row 0 = A.largestLabel := by unfold BetaDiagram.largestLabel; rw [hA, sub_zero]
  have hB0 : B.row 0 = B.largestLabel := by unfold BetaDiagram.largestLabel; rw [hB, sub_zero]
  have hK0 : K.row 0 = K.largestLabel := by unfold BetaDiagram.largestLabel; rw [hK, sub_zero]
  have hrows : A.row 0 = B.row 0 := hA0.trans (hs.trans hB0.symm)
  have hN : (N : ℤ) = A.largestLabel + K.largestLabel := by
    have hpa := A.largestLabel_pos
    change ((A.row 0 + K.row 0).toNat : ℤ) = _
    rw [hA0, hK0, Int.toNat_of_nonneg (by omega)]
  have hw : (w : ℤ) = A.largestLabel := span_cast A
  rw [← hrows, ← hcorner] at b₀
  rw [a₀, b₀] at hEq
  have hobs := mul_left_cancel₀ (mul_ne_zero hnK hnA) hEq
  let U := leftCoframeOf h K
  let C := coframeOf h A
  let E := coframeOf h B
  have prod_lower (j : ℕ+) (hj : c.top < j) (hprop : (j : ℕ) + w > N) (k : ℕ) :
      (U * C).coeff k ∈ residueLowerField c.top j ∧
        (U * E).coeff k ∈ residueLowerField c.top j := by
    have htop : K.largestLabel < (j : ℤ) := by omega
    have hS := residue_beta_coframes_mem_lower c K j hj htop.le hnK
    have hT := residue_beta_coframes_mem_lower c A j hj (by omega) hnA
    have hV := residue_beta_coframes_mem_lower c B j hj (by omega) hnB
    rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
    constructor <;> apply Subfield.sum_mem _ <;> intro i _
    · exact Subfield.mul_mem _ (hS i.1).1 (hT i.2).2
    · exact Subfield.mul_mem _ (hS i.1).1 (hV i.2).2
  have hjet := residue_jet_of_convolution_eq c (U * C) (U * E)
    (by omega : (c.top : ℕ) + w ≤ N) prod_lower hobs
  have hU : U.coeff 0 = 1 := by
    change (capPoly (leftVecOf h K) (leftExp K)).coeff 0 = 1
    change (uniPoly (leftVecOf h K) (leftExp K)).coeff 0 = 1
    apply uniPoly_coeff_zero_of_pos
    intro i
    unfold leftExp
    have h := K.row_strictAnti (Fin.succ_pos i)
    omega
  exact residue_jet_cancel_context c U C E hU hjet

private theorem beta_coframe_eq_endpoint {K : Type*} [Field K] {r : ℕ}
    (f : Lambda →+* K) (h : ℕ → K)
    (hletter : ∀ z : ℤ, letterOf h z = f (hh z))
    (B : BetaDiagram (r + 1)) (hB : IsNorm B) :
    coframeOf h B = betaEndpointRightPolynomial f
      (fun i : Fin r => B.row i.succ) (fun i => B.col i.castSucc) 0 := by
  let row := fun i : Fin r => B.row i.succ
  let col := fun i : Fin r => B.col i.castSucc
  let M := vertexBetaMatrix f row col
  have he (i : Fin r) : colPos B i = (col i - 0).toNat := by
    unfold colPos
    rw [hB]
  have hm : properMatrixOf h B = M := by
    ext i j : 1
    exact hletter _
  have ht (i : Fin r) : topVecOf h B i = f (hh (row i - 0)) := by
    change letterOf h (row i - B.col (Fin.last r)) = _
    rw [hB, hletter]
  unfold coframeOf betaEndpointRightPolynomial ordinaryEndpointProfile
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [he, Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.monomial_neg]
  change Polynomial.monomial (col i - 0).toNat (coframeVecOf h B i) =
    Polynomial.monomial (col i - 0).toNat (-((M⁻¹ * vertexIncoming f row 0) i ()))
  congr 1
  simp only [coframeVecOf, Pi.neg_apply, hm, Matrix.mulVec, dotProduct, Matrix.mul_apply, ht]
  rfl

private theorem residue_letter_eq_hh {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) (z : ℤ) :
    letterOf (fun n => c.residueMap (hh (n : ℤ))) z = c.residueMap (hh z) := by
  by_cases hz : z < 0
  · rw [letterOf, ite_eq_left hz, hh_of_neg hz, map_zero]
  · rw [letterOf, ite_eq_right hz]
    rw [Int.toNat_of_nonneg (by omega)]

/-- A native coframe of span at most the selected span has an exact regular
lift whose coefficients are over strictly lower physical generators. -/
theorem low_coframe_lifts {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {r : ℕ} (B : BetaDiagram (r + 1))
    (hB : IsNorm B) (hBc : B.Connected) (hs : B.largestLabel ≤ (c.top : ℤ)) :
    let h := fun n : ℕ => c.residueMap (hh (n : ℤ))
    ∃ P : Polynomial c.RegularRing,
      P.map c.regularEmbedding = physicalCoframe B ∧
      P.map c.regularResidue = coframeOf h B ∧
      ∀ i, c.regularEmbedding (P.coeff i) ∈ lowerGeneratorField c.top := by
  classical
  intro h
  let r₀ := fun i : Fin r => B.row i.succ
  let s₀ := fun i : Fin r => B.col i.castSucc
  let φ := algebraMap Lambda c.RegularRing
  let M := vertexBetaMatrix (RingHom.id Lambda) r₀ s₀
  have hm : M = B.cornerBoard := by
    ext i j : 1
    change hh (r₀ i - s₀ j) = complete (r₀ i - s₀ j)
    rcases lt_trichotomy (r₀ i - s₀ j) 0 with hz | hz | hz
    · rw [hh_of_neg hz, complete_of_neg hz]
    · rw [hz, hh_zero, complete_zero]
    · let k : ℕ+ := ⟨(r₀ i - s₀ j).toNat, by omega⟩
      have hk : ((k : ℕ) : ℤ) = r₀ i - s₀ j := Int.toNat_of_nonneg hz.le
      rw [← hk, hh_pnat, complete_nat]
  have hreg : ¬ cellSchur Y hY.1 ∣ M.det := by
    intro hd
    have he : cellSchur Y hY.1 ∣ B.cornerCoefficient := by
      rw [hm] at hd
      exact dvd_mul_of_dvd_right hd _
    exact (residue_corner_ne_of_short c B hBc hs) ((c.residueMap_eq_zero_iff _).2 he)
  let : Invertible (vertexBetaMatrix φ r₀ s₀) := c.regularMatrixInverse M hreg
  let : Invertible (vertexBetaMatrix originalMap r₀ s₀) := c.regularEmbeddedMatrixInverse M hreg
  let P := betaEndpointRightPolynomial φ r₀ s₀ 0
  have ht (i j : Fin (r + 1)) (hij : i ≠ 0 ∨ j ≠ Fin.last r) :
      B.row i - B.col j < (c.top : ℤ) :=
    (B.index_lt_largestLabel i j hij).trans_le hs
  have hmapped := low_endpoint_polynomials_specialize c r₀ s₀ (B.row 0) 0
  have hphys : physicalCoframe B = betaEndpointRightPolynomial originalMap r₀ s₀ 0 := by
    apply beta_coframe_eq_endpoint originalMap physicalCoframeLetters
    · exact letterOf_physical
    · exact hB
  have hres : coframeOf h B = betaEndpointRightPolynomial c.residueMap r₀ s₀ 0 :=
    beta_coframe_eq_endpoint c.residueMap h (residue_letter_eq_hh c) B hB
  refine ⟨P, hmapped.1.2.trans hphys.symm, hmapped.2.2.trans hres.symm, ?_⟩
  intro k
  have hb := native_endpoint_coeffs_mem_lower c.top r₀ s₀ (B.row 0) 0
    (fun i j => ht i.succ j.castSucc (Or.inl (Fin.succ_ne_zero i)))
    (fun i => ht 0 i.castSucc (Or.inr (Fin.castSucc_lt_last i).ne))
    (fun i => by rw [← hB]; exact ht i.succ (Fin.last r) (Or.inl (Fin.succ_ne_zero i))) k
  rw [← Polynomial.coeff_map]
  change (P.map c.regularEmbedding).coeff k ∈ _
  rw [hmapped.1.2]
  exact hb.2

/-- Equality of the complete residue band below the common span recovers the
literal native diagrams when all proper entries are below the selected raw. -/
theorem literal_of_low_coframe_residue_band {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n m : ℕ}
    (A : BetaDiagram (n + 1)) (B : BetaDiagram (m + 1))
    (hA : IsNorm A) (hB : IsNorm B) (hAc : A.Connected) (hBc : B.Connected)
    (ha : A.largestLabel ≤ (c.top : ℤ)) (hb : B.largestLabel ≤ (c.top : ℤ))
    (hs : A.largestLabel = B.largestLabel)
    (hjet : ∀ k < span A,
      (coframeOf (fun i : ℕ => c.residueMap (hh (i : ℤ))) A).coeff k =
      (coframeOf (fun i : ℕ => c.residueMap (hh (i : ℤ))) B).coeff k) :
    n = m ∧ HEq A B := by
  have hspan : span A = span B := congrArg Int.toNat hs
  obtain ⟨U, hUp, hUr, hUlo⟩ := low_coframe_lifts c A hA hAc ha
  obtain ⟨V, hVp, hVr, hVlo⟩ := low_coframe_lifts c B hB hBc hb
  have hcoeff (k : ℕ) (hk : k < span A) : (coframe A).coeff k = (coframe B).coeff k := by
    have hjet := hjet k hk
    rw [← hUr, ← hVr, Polynomial.coeff_map, Polynomial.coeff_map] at hjet
    have h := eq_of_regularResidue_eq_of_lower c (hUlo k) (hVlo k) hjet
    rw [← physical_coeff_embed_eq, ← physical_coeff_embed_eq, ← hUp, ← hVp,
      Polynomial.coeff_map, Polynomial.coeff_map, h]
  apply eq_of_coframe_eq hA hB hAc hBc hspan
  ext k
  by_cases hk : k < span A
  · exact hcoeff k hk
  · have hAdeg := natDegree_coframe_le A
    have hBdeg := natDegree_coframe_le B
    have hAs := span_pos A
    have hBs := span_pos B
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (coframe A).natDegree < k),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (coframe B).natDegree < k)]

open SkewCoframeRigidity.FixedCap in
/-- Equal capped residue ratios for positive heads below the selected span identify
the literal heads, not just their Schur functions. The regularity condition is
on the fixed context's own proper determinant. -/
theorem literal_head_of_capped_residue_ratio {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {u n m : ℕ} (K : BetaDiagram (u + 1))
    (A : BetaDiagram (n + 1)) (B : BetaDiagram (m + 1))
    (hK : IsNorm K) (hA : IsNorm A) (hB : IsNorm B)
    (hAc : A.Connected) (hBc : B.Connected)
    (ha : A.largestLabel < (c.top : ℤ)) (hb : B.largestLabel < (c.top : ℤ))
    (hcap : (c.top : ℤ) < K.largestLabel) (hs : A.largestLabel = B.largestLabel)
    (hKreg : ¬ cellSchur Y hY.1 ∣ K.cornerCoefficient)
    (he : c.residueMap (splice K A hK hA).schur / c.residueMap A.schur =
      c.residueMap (splice K B hK hB).schur / c.residueMap B.schur) :
    n = m ∧ HEq A B :=
  literal_of_low_coframe_residue_band c A B hA hB hAc hBc ha.le hb.le hs
    (capped_residue_head_jet c K A B hK hA hB hAc hBc ha hb hcap hs hKreg he)

open SkewCoframeRigidity.FixedCap in
/-- At a positive head below the selected span, its capped ratio detects the
fresh generator at the combined span. Absence, a unit, and every smaller
positive head have residue ratios in the field strictly below that generator. -/
theorem capped_residue_ratio_not_lower {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {u n : ℕ} (K : BetaDiagram (u + 1))
    (A : BetaDiagram (n + 1)) (hK : IsNorm K) (hA : IsNorm A)
    (hAc : A.Connected) (ha : A.largestLabel < (c.top : ℤ))
    (hcap : (c.top : ℤ) < K.largestLabel)
    (hKreg : ¬ cellSchur Y hY.1 ∣ K.cornerCoefficient) :
    let W := splice K A hK hA
    let j : ℕ+ := ⟨W.largestLabel.toNat, by have := W.largestLabel_pos; omega⟩
    c.residueMap W.schur / c.residueMap A.schur ∉ residueLowerField c.top j := by
  intro W j hlo
  have hjW : (j : ℤ) = W.largestLabel := Int.toNat_of_nonneg W.largestLabel_pos.le
  have hj : c.top < j := by
    have h := A.largestLabel_pos
    rw [show W.largestLabel = K.largestLabel + A.largestLabel from largestLabel_splice _ _ _ _]
      at hjW
    change (j : ℤ) = K.largestLabel + A.largestLabel at hjW
    change (c.top : ℕ) < (j : ℕ)
    omega
  have hAS := whole_mem_supported_of_top_lt A c.top ha
  have hnA := (c.residueMap_ne_zero_iff A.schur).2 (c.not_dvd_lower A.schur_ne_zero hAS)
  have hAl := residueLowerField_mono hj.le (c.residue_lower_polynomial hAS)
  have hd := residueGeneratorDeriv_lower c.top ⟨j, ne_of_gt hj⟩ hlo
  rw [residue_deriv_ratio_eq c j hj _ _ hnA hAl,
    show MvPolynomial.pderiv j W.schur = W.cornerCoefficient from W.pderiv_schur_largest,
    show W.cornerCoefficient = K.cornerCoefficient * A.cornerCoefficient from
      cornerCoefficient_splice _ _ _ _, map_mul] at hd
  exact (div_ne_zero
    (mul_ne_zero ((c.residueMap_ne_zero_iff K.cornerCoefficient).2 hKreg)
      (residue_corner_ne_of_short c A hAc ha.le)) hnA) hd

open SkewCoframeRigidity.FixedCap in
/-- Two short positive heads of different spans cannot give equal capped residues. -/
theorem capped_residue_ratio_ne_of_span_lt {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {u n m : ℕ} (K : BetaDiagram (u + 1))
    (A : BetaDiagram (n + 1)) (B : BetaDiagram (m + 1))
    (hK : IsNorm K) (hA : IsNorm A) (hB : IsNorm B)
    (hBc : B.Connected) (hab : A.largestLabel < B.largestLabel)
    (hb : B.largestLabel < (c.top : ℤ)) (hcap : (c.top : ℤ) < K.largestLabel)
    (hKreg : ¬ cellSchur Y hY.1 ∣ K.cornerCoefficient) :
    c.residueMap (splice K A hK hA).schur / c.residueMap A.schur ≠
      c.residueMap (splice K B hK hB).schur / c.residueMap B.schur := by
  intro he
  let W := splice K B hK hB
  let j : ℕ+ := ⟨W.largestLabel.toNat, by have := W.largestLabel_pos; omega⟩
  have hj : (j : ℤ) = W.largestLabel := Int.toNat_of_nonneg W.largestLabel_pos.le
  have hl : (splice K A hK hA).largestLabel < (j : ℤ) := by
    rw [hj, show W.largestLabel = _ from largestLabel_splice K B hK hB,
      largestLabel_splice]
    omega
  have hA' : A.largestLabel < (j : ℤ) := by
    rw [hj, show W.largestLabel = _ from largestLabel_splice K B hK hB]
    have := K.largestLabel_pos
    omega
  have hj' : c.top < j := by
    have h := B.largestLabel_pos
    rw [show W.largestLabel = _ from largestLabel_splice K B hK hB] at hj
    change (c.top : ℕ) < (j : ℕ)
    omega
  refine capped_residue_ratio_not_lower c K B hK hB hBc hb hcap hKreg ?_
  change c.residueMap W.schur / c.residueMap B.schur ∈ residueLowerField c.top j
  rw [← he]
  exact (residueLowerField c.top j).div_mem
    (c.residue_supported_below j hj' (whole_mem_supported_of_top_lt _ j hl))
    (c.residue_supported_below j hj' (whole_mem_supported_of_top_lt A j hA'))

/-- A completed context above the selected span cannot have zero whole residue
if its proper determinant is regular at the selected prime. -/
theorem cap_whole_residue_ne_zero {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {u : ℕ} (K : BetaDiagram (u + 1))
    (hcap : (c.top : ℤ) < K.largestLabel)
    (hKreg : ¬ cellSchur Y hY.1 ∣ K.cornerCoefficient) :
    c.residueMap K.schur ≠ 0 := by
  intro he
  let j : ℕ+ := ⟨K.largestLabel.toNat, by have := K.largestLabel_pos; omega⟩
  have hjz : (j : ℤ) = K.largestLabel := Int.toNat_of_nonneg K.largestLabel_pos.le
  have hj : c.top < j := by change (c.top : ℕ) < (j : ℕ); omega
  have hd := congrArg (residueGeneratorDeriv c.top ⟨j, ne_of_gt hj⟩) he
  rw [map_zero, residue_high_raw_deriv_eq c j hj,
    show MvPolynomial.pderiv j K.schur = K.cornerCoefficient from K.pderiv_schur_largest] at hd
  exact ((c.residueMap_ne_zero_iff K.cornerCoefficient).2 hKreg) hd

open SkewCoframeRigidity.FixedCap in
/-- A positive short head's residue ratio differs from either an absent event
or a scalar event at the same fixed context. -/
theorem capped_residue_ratio_ne_zero_and_whole {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {u n : ℕ} (K : BetaDiagram (u + 1))
    (A : BetaDiagram (n + 1)) (hK : IsNorm K) (hA : IsNorm A)
    (hAc : A.Connected) (ha : A.largestLabel < (c.top : ℤ))
    (hcap : (c.top : ℤ) < K.largestLabel)
    (hKreg : ¬ cellSchur Y hY.1 ∣ K.cornerCoefficient) :
    let R := c.residueMap (splice K A hK hA).schur / c.residueMap A.schur
    R ≠ 0 ∧ R ≠ c.residueMap K.schur := by
  intro R
  let W := splice K A hK hA
  let j : ℕ+ := ⟨W.largestLabel.toNat, by have := W.largestLabel_pos; omega⟩
  have hNj : (j : ℤ) = K.largestLabel + A.largestLabel :=
    (Int.toNat_of_nonneg W.largestLabel_pos.le).trans (largestLabel_splice K A hK hA)
  have hpos := A.largestLabel_pos
  have hj : c.top < j := by change (c.top : ℕ) < (j : ℕ); omega
  have hlo := capped_residue_ratio_not_lower c K A hK hA hAc ha hcap hKreg
  change R ∉ residueLowerField c.top j at hlo
  constructor
  · intro he
    exact hlo (he.symm ▸ (residueLowerField c.top j).zero_mem)
  · intro he
    exact hlo (he.symm ▸ c.residue_supported_below j hj
      (whole_mem_supported_of_top_lt K j (by omega)))

open SkewCoframeRigidity.FixedCap in
/-- A common nonzero condensation factor transfers a singular-cap comparison
to the regular lower cap. Unequal head spans and equal head spans use the
protected top and the full recovered short coframe, respectively. -/
theorem literal_head_of_condensed_residue_ratio {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {u v n m : ℕ}
    (K : BetaDiagram (u + 1)) (Q : BetaDiagram (v + 1))
    (A : BetaDiagram (n + 1)) (B : BetaDiagram (m + 1))
    (hK : IsNorm K) (hQ : IsNorm Q) (hA : IsNorm A) (hB : IsNorm B)
    (hAc : A.Connected) (hBc : B.Connected)
    (ha : A.largestLabel < (c.top : ℤ)) (hb : B.largestLabel < (c.top : ℤ))
    (hcap : (c.top : ℤ) < Q.largestLabel)
    (hQreg : ¬ cellSchur Y hY.1 ∣ Q.cornerCoefficient)
    {γ : OtherField c.top} (hγ : γ ≠ 0)
    (hcondA : c.residueMap (splice K A hK hA).schur =
      γ * c.residueMap (splice Q A hQ hA).schur)
    (hcondB : c.residueMap (splice K B hK hB).schur =
      γ * c.residueMap (splice Q B hQ hB).schur)
    (he : c.residueMap (splice K A hK hA).schur / c.residueMap A.schur =
      c.residueMap (splice K B hK hB).schur / c.residueMap B.schur) :
    n = m ∧ HEq A B := by
  rw [hcondA, hcondB, mul_div_assoc, mul_div_assoc] at he
  have hr := mul_left_cancel₀ hγ he
  rcases lt_trichotomy A.largestLabel B.largestLabel with h | h | h
  · exact (capped_residue_ratio_ne_of_span_lt c Q A B hQ hA hB hBc h hb hcap hQreg hr).elim
  · exact literal_head_of_capped_residue_ratio c Q A B hQ hA hB hAc hBc ha hb hcap h hQreg hr
  · exact (capped_residue_ratio_ne_of_span_lt c Q B A hQ hB hA hAc h ha hcap hQreg hr.symm).elim


open SkewCoframeRigidity.FixedCap in
/-- A complete proper block strictly above the actual next-head cut is retained
in the common completed cap, together with both of its original Hall cuts. -/
theorem incoming_cap_retains_block {n a s : ℕ} {F H : BetaDiagram (n + 1)}
    (R : IncomingCapAt F H) {A : BetaDiagram (a + 1)} {b : ℤ}
    (hA : IsNorm A) (hrel : BlockRel F s a A b) (hb : (R.t : ℤ) < b)
    (hstart : CutAt F s) (hend : CutAt F (s + a + 1)) :
    BlockRel R.cap s a A (b - R.t) ∧ CutAt R.cap s ∧ CutAt R.cap (s + a + 1) := by
  have hr : s + a + 1 ≤ R.q := by
    by_contra! h
    let i := Fin.last a
    let I : Fin (n + 1) := ⟨s + 1 + i.val, by have := hrel.hr; simp [i]; omega⟩
    have hv : A.row i + b = F.row I := hrel.row i
    have hpos : 0 < A.row i := by simpa only [i, hA] using A.row_nonempty i
    have hle : F.row I ≤ F.row ⟨R.q + 1, by have := R.proper; omega⟩ :=
      F.row_strictAnti.antitone (by change R.q + 1 ≤ s + 1 + i.val; simp [i]; omega)
    exact (not_lt_of_ge (hle.trans R.boundD)) (by omega)
  have hrw (i : Fin (a + 1)) :
      A.row i + (b - R.t) = R.cap.row ⟨s + 1 + i.val, by omega⟩ := by
    let j : Fin (R.q + 1) := ⟨s + 1 + i.val, by omega⟩
    have hm := R.matchD.1 j
    have hp := hrel.row i
    change F.row ⟨s + 1 + i.val, by have := hrel.hr; omega⟩ - (R.t : ℤ) =
      R.cap.row j at hm
    dsimp only [j] at hm
    omega
  have hcl (i : Fin (a + 1)) :
      A.col i + (b - R.t) = R.cap.col ⟨s + i.val, by omega⟩ := by
    let j : Fin R.q := ⟨s + i.val, by omega⟩
    have hm := R.matchD.2 j
    have hp := hrel.col i
    change F.col ⟨s + i.val, by have := hrel.hr; omega⟩ - (R.t : ℤ) =
      R.cap.col ⟨s + i.val, by omega⟩ at hm
    omega
  have cut (j : ℕ) (h : CutAt F j) : CutAt R.cap j := by
    intro i k hi hk
    let I : Fin n := ⟨i.val, by have := R.proper; omega⟩
    let K : Fin n := ⟨k.val, by have := R.proper; omega⟩
    have hv := h I K hi hk
    have hri := R.matchD.1 i.succ
    have hck := R.matchD.2 k
    change F.row I.succ - (R.t : ℤ) = R.cap.row i.succ at hri
    change F.col K.castSucc - (R.t : ℤ) = R.cap.col k.castSucc at hck
    omega
  exact ⟨⟨hr, hrw, hcl⟩, cut _ hstart, cut _ hend⟩

open SkewCoframeRigidity.FixedCap in
/-- Appending an actual lower head by the genuine splice retains every
upper proper block and its two Hall cuts. Only the absolute content changes. -/
theorem splice_retains_upper_block {q m a s : ℕ}
    {K : BetaDiagram (q + 1)} {B : BetaDiagram (m + 1)} {A : BetaDiagram (a + 1)}
    (hK : IsNorm K) (hB : IsNorm B) {z : ℤ} (hA : BlockRel K s a A z)
    (hs : CutAt K s) (he : CutAt K (s + a + 1)) :
    BlockRel (splice K B hK hB) s a A (z + B.row 0) ∧
      CutAt (splice K B hK hB) s ∧ CutAt (splice K B hK hB) (s + a + 1) := by
  have hq := hA.hr
  let T := splice K B hK hB
  have hrow (i : Fin (q + m + 1)) (hi : i.val < q + 1) :
      T.row i = B.row 0 + K.row ⟨i.val, hi⟩ := spliceRow_top K B i hi
  have hcol (i : Fin (q + m + 1)) (hi : i.val < q) :
      T.col i = B.row 0 + K.col ⟨i.val, by omega⟩ := spliceCol_top K B i hi
  have hrel : BlockRel T s a A (z + B.row 0) := by
    refine ⟨by omega, ?_, ?_⟩
    · intro i
      have hp := hA.row i
      have hi := i.isLt
      rw [hrow _ (by change s + 1 + i.val < q + 1; omega)]
      change A.row i + (z + B.row 0) = B.row 0 + K.row ⟨s + 1 + i.val, _⟩
      omega
    · intro i
      have hp := hA.col i
      have hi := i.isLt
      rw [hcol _ (by change s + i.val < q; omega)]
      change A.col i + (z + B.row 0) = B.row 0 + K.col ⟨s + i.val, _⟩
      omega
  have cut (j : ℕ) (hj : j ≤ q) (hc : CutAt K j) : CutAt T j := by
    intro i l hi hl
    let L : Fin q := ⟨l.val, by omega⟩
    have hc' : T.col l.castSucc = B.row 0 + K.col L.castSucc :=
      hcol _ (by change l.val < q; omega)
    rw [hc']
    by_cases hi' : i.val < q
    · let I : Fin q := ⟨i.val, hi'⟩
      have hr : T.row i.succ = B.row 0 + K.row I.succ :=
        hrow _ (by change i.val + 1 < q + 1; omega)
      rw [hr]
      exact add_lt_add_right (hc I L hi hl) _
    · have hbot : ¬ i.succ.val < q + 1 := by change ¬ i.val + 1 < q + 1; omega
      change spliceRow K B i.succ < _
      rw [spliceRow_bot K B _ hbot]
      have hiB : i.succ.val - q < m + 1 := by
        have hh := i.isLt
        change i.val + 1 - q < m + 1
        omega
      have hB' := B.row_strictAnti.antitone
        (Fin.zero_le (⟨i.succ.val - q, hiB⟩ : Fin (m + 1)))
      have hK' := col_pos_of_ne_last K hK L.castSucc (Fin.castSucc_lt_last L).ne
      omega
  exact ⟨hrel, cut s (by omega) hs, cut _ hq he⟩

open SkewCoframeRigidity.FixedCap in
/-- The completed first-event cap's proper determinant divides the
original proper determinant. Completion inserts no proper row or column. -/
theorem incoming_cap_det_dvd_parent {n : ℕ} {F H : BetaDiagram (n + 1)}
    (R : IncomingCapAt F H) : R.cap.cornerBoard.det ∣ F.cornerBoard.det := by
  classical
  let p (i : Fin n) : Prop := i.val < R.q
  have hz (i j : Fin n) (hi : ¬ p i) (hj : p j) : F.cornerBoard i j = 0 := by
    change complete (F.row i.succ - F.col j.castSucc) = 0
    exact complete_of_neg (sub_neg.mpr (R.commonCut.1 i j (by exact Nat.le_of_not_gt hi) hj))
  let e : Fin R.q ≃ {i : Fin n // p i} :=
    { toFun := fun i => ⟨⟨i.val, i.isLt.trans R.proper⟩, i.isLt⟩
      invFun := fun i => ⟨i.val.val, i.property⟩
      left_inv := fun i => Fin.ext rfl
      right_inv := fun i => Subtype.ext (Fin.ext rfl) }
  have hm : (F.cornerBoard.toSquareBlockProp p).submatrix e e = R.cap.cornerBoard := by
    ext i j : 1
    have hr := R.matchD.1 i.succ
    have hc := R.matchD.2 j
    change F.row (e i).val.succ - (R.t : ℤ) = R.cap.row i.succ at hr
    change F.col (e j).val.castSucc - (R.t : ℤ) = R.cap.col j.castSucc at hc
    change complete (F.row (e i).val.succ - F.col (e j).val.castSucc) =
      complete (R.cap.row i.succ - R.cap.col j.castSucc)
    congr 1
    omega
  have hd := Matrix.det_submatrix_equiv_self e (F.cornerBoard.toSquareBlockProp p)
  rw [hm] at hd
  rw [Matrix.twoBlockTriangular_det F.cornerBoard p (fun i hi j hj => hz i j hi hj), ← hd]
  exact dvd_mul_right _ _

open SkewCoframeRigidity.FixedCap in
/-- The whole of a proper block bounded by genuine cuts divides the signed
proper corner of the entire native cap. -/
theorem whole_dvd_corner_of_cut_block {n s a : ℕ}
    {D : BetaDiagram (n + 1)} {A : BetaDiagram (a + 1)} {b : ℤ}
    (hA : BlockRel D s a A b) (hs : CutAt D s) (he : CutAt D (s + a + 1)) :
    A.schur ∣ D.cornerCoefficient := by
  classical
  let f (i : Fin n) : ℕ := if i.val < s then 0 else if i.val < s + a + 1 then 1 else 2
  have htri : D.cornerBoard.BlockTriangular f := by
    intro i j hij
    unfold f at hij
    have hz : D.row i.succ < D.col j.castSucc := by
      by_cases hj : j.val < s
      · apply hs i j _ hj
        by_contra h
        have hi : i.val < s := by omega
        simp only [hi, hj, ite_true, lt_self_iff_false] at hij
      · have hj' : j.val < s + a + 1 := by
          by_contra h
          rw [ite_eq_right hj, ite_eq_right h] at hij
          split_ifs at hij <;> omega
        apply he i j _ hj'
        by_contra h
        have hi : i.val < s + a + 1 := by omega
        rw [ite_eq_right hj, ite_eq_left hj'] at hij
        by_cases hs' : i.val < s
        · rw [ite_eq_left hs'] at hij
          omega
        · rw [ite_eq_right hs', ite_eq_left hi] at hij
          omega
    exact complete_of_neg (sub_neg.mpr hz)
  have hf (i : Fin n) : f i = 1 ↔ s ≤ i.val ∧ i.val < s + (a + 1) := by
    unfold f
    by_cases hi : i.val < s
    · rw [ite_eq_left hi]
      omega
    · rw [ite_eq_right hi]
      split_ifs <;> omega
  have hmem : 1 ∈ Finset.univ.image f := by
    refine Finset.mem_image.2 ⟨⟨s, by have := hA.hr; omega⟩, Finset.mem_univ _, ?_⟩
    apply (hf _).2
    change s ≤ s ∧ s < s + (a + 1)
    omega
  have hM : (D.cornerBoard.toSquareBlock f 1).det = A.schur := by
    rw [det_toSquareBlock_eq D.cornerBoard f 1 s (a + 1) (by have := hA.hr; omega) hf]
    congr 1
    ext i j : 1
    change complete (D.row _ - D.col _) = complete (A.row i - A.col j)
    have hir := hA.row i
    have hjc := hA.col j
    have hi : (D.row (blockEmb s (a + 1) (by have := hA.hr; omega) i).succ) =
        A.row i + b := by
      convert hir.symm using 2
      apply Fin.ext
      simp only [blockEmb, Fin.val_succ]
      omega
    have hj : (D.col (blockEmb s (a + 1) (by have := hA.hr; omega) j).castSucc) =
        A.col j + b := hjc.symm
    rw [hi, hj]
    congr 1
    ring
  unfold BetaDiagram.cornerCoefficient BetaDiagram.cornerPolynomial
  rw [htri.det]
  exact dvd_mul_of_dvd_right (hM ▸ Finset.dvd_prod_of_mem _ hmem) _

open SkewCoframeRigidity.FixedCap in
/-- The actual first-event cap has zero signed-corner residue when it retains
the positioned anchor strictly above its next-event cut. -/
theorem incoming_cap_corner_residue_zero {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n a s : ℕ} {F H : BetaDiagram (n + 1)}
    (R : IncomingCapAt F H) {A : BetaDiagram (a + 1)} {b : ℤ}
    (hA : IsNorm A) (hrel : BlockRel F s a A b)
    (hown : A.schur = cellSchur Y hY.1) (hb : (R.t : ℤ) < b)
    (hs : CutAt F s) (he : CutAt F (s + a + 1)) :
    c.residueMap R.cap.cornerCoefficient = 0 := by
  obtain ⟨h, hl, hr⟩ := incoming_cap_retains_block R hA hrel hb hs he
  apply (c.residueMap_eq_zero_iff _).2
  rw [← hown]
  exact whole_dvd_corner_of_cut_block h hl hr

open SkewCoframeRigidity.FixedCap in
/-- The selected block's complete native profile survives in the first-event
cap above its genuine cut. Its starting and ending Hall cuts are inherited
from the original block partition, not assumed for the capped board. -/
theorem selected_native_block_in_incoming_cap {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hY) P)
    {H : BetaDiagram (n + 1)}
    (R : IncomingCapAt
      (profileBetaDiagram (⟨P.r, P.g, P.r_pos, P.g_lt_castSucc, P.g_lt_succ⟩ :
        SkewGluing.Profile n)) H)
    (hcut : (R.t : ℤ) < P.zeta (interiorBlockLast P b.val.val).castSucc) :
    ∃ (s a : ℕ) (A : BetaDiagram (a + 1)) (z : ℤ),
      IsNorm A ∧ A.Connected ∧ A.schur = cellSchur Y hY.1 ∧
      A.largestLabel = (c.top : ℤ) ∧ 0 < z ∧
      BlockRel R.cap s a A z ∧ CutAt R.cap s ∧ CutAt R.cap (s + a + 1) := by
  let i := b.val.val
  let s := interiorBlockFirst P i
  let t := interiorBlockLast P i
  let a := interiorBlockLength P i
  let j := interiorSliceIndex s.val a (interiorBlock_interval_bound P i)
  let Q := interiorBlockProfile P i (originalBlockSelected_nonempty P b.val b.property)
  let A := profileBetaDiagram
    (⟨Q.r, Q.g, Q.r_pos, Q.g_lt_castSucc, Q.g_lt_succ⟩ : SkewGluing.Profile a)
  let B := profileBetaDiagram
    (⟨P.r, P.g, P.r_pos, P.g_lt_castSucc, P.g_lt_succ⟩ : SkewGluing.Profile n)
  have hsz : s.val + a = t.val := by
    have h := interiorBlockFirst_le_last P i
    change s.val ≤ t.val at h
    change s.val + (t.val - s.val) = t.val
    omega
  obtain ⟨hx, hy⟩ := interiorSliceProfile_beta P s.val a (interiorBlock_interval_bound P i)
    (interiorBlock_slice_same P i)
    (interiorBlock_first_nonempty P i (originalBlockSelected_nonempty P b.val b.property))
  have hjt : j (Fin.last a) = t := originalBlockInterval_last P i
  have hrel : BlockRel B s.val a A (P.zeta t.castSucc) := by
    refine ⟨by have := t.isLt; omega, ?_, ?_⟩
    · intro k
      have h := congrFun hx k
      change Q.xi k = P.xi (j k).succ - P.zeta (j (Fin.last a)).castSucc at h
      rw [hjt] at h
      change Q.xi k + P.zeta t.castSucc = P.xi _
      have he : (j k).succ = (⟨s.val + 1 + k.val, by have := t.isLt; have := k.isLt; omega⟩ :
          Fin (n + 1)) := Fin.ext (by
            change s.val + k.val + 1 = s.val + 1 + k.val
            omega)
      rw [he] at h
      omega
    · intro k
      have h := congrFun hy k
      change Q.zeta k = P.zeta (j k).castSucc - P.zeta (j (Fin.last a)).castSucc at h
      rw [hjt] at h
      change Q.zeta k + P.zeta t.castSucc = P.zeta _
      have he : (j k).castSucc =
          (⟨s.val + k.val, by have := t.isLt; have := k.isLt; omega⟩ : Fin (n + 1)) :=
        Fin.ext rfl
      rw [he] at h
      omega
  have hf (k : Fin n) (hk : k < s) : interiorBlock P k < interiorBlock P s := by
    refine lt_of_le_of_ne (interiorBlock_mono P hk.le) fun he => ?_
    have hs := (mem_interiorBlockFiber P i s).1 (interiorBlockFirst_mem P i)
    have hm := (mem_interiorBlockFiber P i k).2 (he.trans hs)
    exact (not_le_of_gt hk) ((mem_interiorBlockFiber_iff P i k).1 hm).1
  have hl (k : Fin n) (hk : t < k) : interiorBlock P t < interiorBlock P k := by
    refine lt_of_le_of_ne (interiorBlock_mono P hk.le) fun he => ?_
    have ht := (mem_interiorBlockFiber P i t).1 (interiorBlockLast_mem P i)
    have hm := (mem_interiorBlockFiber P i k).2 (he.symm.trans ht)
    exact (not_le_of_gt hk) ((mem_interiorBlockFiber_iff P i k).1 hm).2
  have hs : CutAt B s.val := by
    intro x y hx hy
    exact block_row_lt_earlier_col P ((hf y hy).trans_le (interiorBlock_mono P hx))
  have he : CutAt B (s.val + a + 1) := by
    intro x y hx hy
    have htx : t < x := by exact Fin.lt_def.mpr (by omega)
    have hyt : y ≤ t := by exact Fin.le_def.mpr (by omega)
    exact block_row_lt_earlier_col P ((interiorBlock_mono P hyt).trans_lt (hl x htx))
  have hwhole : A.schur = Q.schur := by
    unfold BetaDiagram.schur Profile.schur
    congr 1
    ext i j : 1
    change complete (Q.xi i - Q.zeta j) = SkewGluing.hh (Q.xi i - Q.zeta j)
    exact (SkewRibbonPeriod.hh_eq_complete _).symm
  have hA : A.schur = cellSchur Y hY.1 := hwhole.trans (originalSelectedProfile_schur P b)
  have hAc : A.Connected := profileBetaDiagram_connected _
  have hz : 0 < P.zeta t.castSucc - (R.t : ℤ) := sub_pos.mpr hcut
  have htop : A.largestLabel = (c.top : ℤ) := by
    change Q.xi 0 - Q.zeta (Fin.last a) = _
    rw [Q.zeta_last, sub_zero]
    have ht := Q.topVar_coe
    rw [originalSelectedProfile_top P b c] at ht
    exact ht.symm
  obtain ⟨hr, hleft, hright⟩ := incoming_cap_retains_block R Q.zeta_last hrel hcut hs he
  exact ⟨s.val, a, A, _, Q.zeta_last, hAc, hA, htop, hz, hr, hleft, hright⟩

open SkewCoframeRigidity.FixedCap in
/-- The retained selected block forces the actual incoming cap corner to
vanish at the selected prime. -/
theorem selected_anchor_divides_incoming_cap {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hY) P)
    {H : BetaDiagram (n + 1)}
    (R : IncomingCapAt
      (profileBetaDiagram (⟨P.r, P.g, P.r_pos, P.g_lt_castSucc, P.g_lt_succ⟩ :
        SkewGluing.Profile n)) H)
    (hcut : (R.t : ℤ) < P.zeta (interiorBlockLast P b.val.val).castSucc) :
    c.residueMap R.cap.cornerCoefficient = 0 := by
  obtain ⟨s, a, A, z, _, _, hown, _, _, hrel, hl, hr⟩ :=
    selected_native_block_in_incoming_cap c P b R hcut
  refine (c.residueMap_eq_zero_iff _).2 ?_
  rw [← hown]
  exact whole_dvd_corner_of_cut_block hrel hl hr

open SkewCoframeRigidity.FixedCap in
/-- At a first reflected discrepancy beyond the positioned anchor's horizon,
the exact common cap returned by the native first-event decoder contains the
selected anchor prime in its signed denominator. -/
theorem selected_incoming_cap_of_first_head {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hY) P) (Q : SkewGluing.Profile n) {k : ℕ} :
    let B := profileBetaDiagram
      (⟨P.r, P.g, P.r_pos, P.g_lt_castSucc, P.g_lt_succ⟩ : SkewGluing.Profile n)
    let D := profileBetaDiagram Q
    span B = span D →
    span B - (P.zeta (interiorBlockLast P b.val.val).castSucc).toNat < k →
    (∀ j < k, (physicalCoframe B.rotation).coeff j = (physicalCoframe D.rotation).coeff j) →
    (physicalCoframe B.rotation).coeff k ≠ (physicalCoframe D.rotation).coeff k →
    ∃ R : IncomingCapAt B D, span R.cap = k ∧
      betaOf R.cap B R.t - betaOf R.cap D R.t =
        physicalEmbed ((physicalCoframe B.rotation).coeff k - (physicalCoframe D.rotation).coeff k) ∧
      c.residueMap R.cap.cornerCoefficient = 0 := by
  intro B D hspan hnext hbefore hfirst
  have hB : IsNorm B := P.zeta_last
  have hBc : B.Connected := profileBetaDiagram_connected _
  obtain ⟨R, hR, hd⟩ := incoming_cap_of_physical_first_head hB Q.zeta_last hBc
    (profileBetaDiagram_connected Q) hspan hbefore hfirst
  have hb : (R.t : ℤ) < P.zeta (interiorBlockLast P b.val.val).castSucc := by
    have h := R.span_eq
    have ht := R.below
    omega
  exact ⟨R, hR, hd, selected_anchor_divides_incoming_cap c P b R hb⟩

end OriginalFirstHead

end SkewAreaInduction
