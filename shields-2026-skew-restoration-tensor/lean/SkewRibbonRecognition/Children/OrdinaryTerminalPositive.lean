-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/OrdinaryTerminalPositive.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/OrdinaryTerminalPositive.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/OrdinaryTerminalPositive.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.OrdinaryWrappedTargets
import SkewRibbonRecognition.Completion.OrdPinInputsJ
import SkewRibbonRecognition.Completion.DualCfChart
import SkewRibbonRecognition.Comparison.OrdPinThetaGen
import SkewRibbonRecognition.Cofaces.FinePointExistsHPt
import SkewRibbonRecognition.Cofaces.ChartTransferOrdH
import SkewRibbonRecognition.Children.OrdinaryShiftFree
import SkewRibbonRecognition.Comparison.OrdinaryBorderAlgebra

/-!
# The positive ordinary terminal pair

Formalizes `ph:coface-data` and `ph:ordinary-pair`. The physical point
reads the two neutral cofaces with their separate normalizers, also
when a shifted target is at or below the mark width.
-/

namespace SkewRibbonRecognition
open SkewGluing Comparison Endpoints Matrix Polynomial

variable {L : LandingData} {s t : ℕ}

/-- At the physical fine point the numerator has no positive returned letters.  The
localized coordinate ring evaluates the *neutral* letters to the independent letters below
`N`, not at the top.  The outside coordinates and every scalar nonzero at the point are retained. -/
theorem ordinary_neutral_point_ring (hc : L.μ.case = .a) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) :
    ∃ (R : Type) (_ : CommRing R) (f : R →+* CoordField (LandingCoords L))
      (φ : R →+* FractionRing Lambda) (ι : CoordPoly L →+* R) (h : ℤ → R)
      (c : LandingCoords L → FractionRing Lambda),
      Function.Injective f ∧ f.comp ι = algebraMap (CoordPoly L) (CoordField (LandingCoords L)) ∧
      φ.comp ι = (MvPolynomial.aeval c).toRingHom ∧ (∀ x : R, φ x ≠ 0 → IsUnit x) ∧
      c = finePoint L hΛ (fun y => gfullK hΛ (cellProfile L.μ.E).2 y /
        gfullK hΛ (cellProfile L.μ.E).2 t) ∧ gfullK hΛ (cellProfile L.μ.E).2 t ≠ 0 ∧
      (∀ m, f (h m) = neutralAlphabet L s t m) ∧ ∀ m < (span L.μ.E : ℤ), φ (h m) = hΛ m := by
  classical
  obtain ⟨c, hcdef, _, hgt, hret, hG, hcpt⟩ := fine_point_ordinaryH' (L := L) hc hph
  simp only [Int.toNat_natCast] at hG hcpt
  let ev : CoordPoly L →+* FractionRing Lambda := (MvPolynomial.aeval c).toRingHom
  have hev : (fun i => ev (MvPolynomial.X i)) = c := by funext i; exact MvPolynomial.aeval_X c i
  obtain ⟨R, _, f, φ, ι, _, hf, hfι, hφι, _, _, hunit, _⟩ := letter_localization s t ev (by rw [hev]; exact hG)
  let Xc : LandingCoords L → CoordPoly L := fun i => MvPolynomial.X i
  let P := neutralPoly L Xc
  let G := chartBaseG L Xc s t
  have hGu : IsUnit ((G.map ι).coeff 0) := by
    apply hunit
    rw [← Polynomial.coeff_map, Polynomial.map_map, hφι]
    change ((chartBaseG L Xc s t).map ev).coeff 0 ≠ 0
    rw [map_chartBaseG]; change (chartBaseG L (fun i => ev (MvPolynomial.X i)) s t).coeff 0 ≠ 0
    rw [hev]; exact hG
  let h := polyLetter (P.map ι) (G.map ι) hGu.unit
  have hmap (k : ℤ) {K : Type} [Field K] (m : R →+* K) :
      m (h k) = if k < 0 then 0 else PowerSeries.coeff k.toNat
        ((neutralPoly L ((m.comp ι) ∘ Xc) : PowerSeries K) *
          (chartBaseG L ((m.comp ι) ∘ Xc) s t : PowerSeries K)⁻¹) := by
    unfold h
    rw [map_polyLetter _ _ _ _ hGu.unit_spec.symm, Polynomial.map_map, Polynomial.map_map,
      map_neutralPoly, map_chartBaseG]
  refine ⟨R, inferInstance, f, φ, ι, h, c, hf, hfι, hφι, hunit, hcdef, hgt, ?_, ?_⟩
  · intro k
    rw [hmap k f, hfι]; rfl
  · intro k hk
    have hp : chartBaseP L c s = neutralPoly L c := by
      simp [chartBaseP, neutralPoly, hc, AttachCase.IsMixed, returnedShift, hret]
    have e : (ev ∘ Xc) = c := hev
    rw [hmap k φ, hφι, e, ← hp]
    change pointAlphabet c s t k = hΛ k
    by_cases h0 : 0 ≤ k
    · exact hcpt k h0 hk
    · simp [pointAlphabet, hΛ, hh_of_neg (by omega : k < 0), show k < 0 by omega]

/-- Both native denominators survive at the generic neutral point.  Normalizing the
alphabet by its constant coefficient does not change a denominator coframe. -/
theorem ordinary_neutral_entry_inputs (hW : L.μ.W.Nonempty) (hc : L.μ.case = .a)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) : NeutralEntryInputsJ hW s t := by
  classical
  haveI : CharZero (CoordField (LandingCoords L)) := charZero_coordField _
  obtain ⟨R, _, f, φ, _, h, _, hf, _, _, hunit, _, _, hfR, hφ⟩ :=
    ordinary_neutral_point_ring (L := L) hc (Or.inr ⟨hW, hph⟩)
  let P := (cellProfile L.μ.E).2
  let N : ℤ := span L.μ.E
  let a : ℤ := ((L.μ.width - t : ℕ) : ℤ)
  have hN : P.xi 0 = N := (span_eq_xi_zero L.legal.1.1).symm
  have htop : P.rotate.xi 0 = N := by rw [Profile.xi_rotate, Fin.rev_zero, Profile.zeta_last]; simpa using hN
  have hsp : N = L.μ.period + L.μ.width := (period_span L.legal).2
  have hr := L.legal.period_pos
  obtain ⟨_, _, _, htv⟩ := ordinary_phases L.legal hc hph hW
  have ha : a = (L.μ.width : ℤ) - t := by dsimp [a]; omega
  have hrow : ∀ i, properRows P.rotate i < N := fun i => by
    have := P.rotate.xi_strictAnti (Fin.succ_pos i); change P.rotate.xi i.succ < N; omega
  have hcol : ∀ j, 0 ≤ properCols P.rotate j := fun j => P.rotate.zeta_nonneg j.castSucc
  have hb : ∀ i j, properRows P.rotate i - properCols P.rotate j < N := fun i j => by
    have := hrow i; have := hcol j; omega
  have h0 := hφ 0 (show 0 < (span L.μ.E : ℤ) by change 0 < N; omega)
  simp only [hΛ, hh_zero, map_one] at h0
  have hu := hunit (h 0) (by rw [h0]; exact one_ne_zero)
  let hn (m : ℤ) := h m * (↑(hu.unit⁻¹) : R)
  have hzero : neutralAlphabet L s t 0 ≠ 0 := by rw [← hfR]; exact (hu.map f).ne_zero
  have unit_inv {K : Type} [Field K] (m : R →+* K) :
      m (↑(hu.unit⁻¹) : R) = (m (h 0))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul]
    calc m (↑hu.unit⁻¹ * h 0) = m (↑hu.unit⁻¹ * ↑hu.unit) :=
           congrArg (fun z : R => m (↑hu.unit⁻¹ * z)) hu.unit_spec.symm
      _ = 1 := by simp
  have hfN (m : ℤ) : f (hn m) = neutralPsi L s t (hh m) := by
    change f (h m * (↑(hu.unit⁻¹) : R)) = alphaPsi (neutralAlphabet L s t) (hh m)
    rw [alphaPsi_hh _ (fun _ hm => neutralAlphabet_neg _ _ hm) hzero, map_mul,
      unit_inv, hfR, hfR, div_eq_mul_inv]
  have hφN (m : ℤ) (hm : m < N) : φ (hn m) = hΛ m := by
    dsimp only [hn]; rw [map_mul, unit_inv, h0, hφ _ hm, inv_one, mul_one]
  have hT := det_jtF_ne_zero (properRows_strictAnti P.rotate) (properCols_strictAnti _) (properCols_le_rows _)
  have hr' := jtK_det_ne_zero_of_specH f hf φ hn N hφN _ _ hb hT
  have hfNe : (fun m => f (hn m)) = fun m => neutralPsi L s t (hh m) := funext hfN
  have hfE : (fun m => f (h m)) = neutralAlphabet L s t := funext hfR
  have hrot := cellProfile_rotate L.legal.1.1
  constructor
  · rw [hrot, RingHom.map_det]
    rw [hfNe] at hr'
    exact hr'
  · obtain ⟨i, hi⟩ := Endpoints.mem_betaX_iff.mp (rowSucc_mem_betaX (L := L) hc hph hW)
    rw [← hi]
    induction i using Fin.cases with
    | zero => rw [cfK_xi_zero]; exact one_ne_zero
    | succ j =>
      rw [cfK_xi_succ, ← hfE]
      unfold cofaceGK
      rw [neg_ne_zero]
      apply inv_mulVec_ne_zero_of_specH f hf φ h N hφ _ _ hb hrow
      have hne := cofaceG_ne_zero P.rotate j.rev
      simpa only [cofaceG, neg_ne_zero] using hne
  · have hP : cofacePKl hΛK (properRows P.rotate) (properCols P.rotate) a ≠ 0 := by
      rw [cofacePKl_hΛK_eq]
      refine (cofaceP_ne_zero_iff P.rotate a (by omega) (by omega)).2 fun i hi => ?_
      rw [Profile.xi_rotate] at hi
      have hy := Endpoints.mem_betaY_iff.mpr (show ∃ j, (cellProfile L.μ.E).2.zeta j = L.μ.period + t from
        ⟨i.rev, by change P.zeta i.rev = _; omega⟩)
      have := ((mem_betaY_iff_Yw L.legal.1.1 _).mp hy).2.2
      have := (ordinary_slots L.legal hc hph hW).2.2.2
      omega
    rw [hrot, cofacePK_eq_cofacePKl, ← hfNe]
    apply cofacePKl_ne_zero_of_spec f hf φ hn hΛK N hφN _ _ a hb hrow (fun j => by have := hcol j; omega) (by omega) _ hP
    simpa only [show hΛK = hΛ from rfl, jtK_hΛ_eq_jtF] using hT

/-- At any positive target, orders zero and one are two different contractions of the same
left coframe, each divided by its actual returned row. No availability assumption on `d`. -/
theorem ordinary_neutral_theta_borders (hW : L.μ.W.Nonempty) (hc : L.μ.case = .a)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (d : ℤ) (hd : 0 < d) :
    let h := neutralAlphabet L s t
    let P := (cellProfile L.μ.E).2
    let η := cfK h P (L.μ.period + s)
    let Θ := thetaSeries h L.μ.period.toNat s
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) d
    η * PowerSeries.coeff 0 Θ = ordThetaPoint h P (L.μ.period + d) ∧
      η * PowerSeries.coeff 1 Θ = ordThetaPoint h P d := by
  classical
  intro h P η Θ
  let B := listOf (landingRows L) (landingRows L).card
  let C := listOf (landingColsOrd L t) (landingRows L).card
  let A := Finset.univ.image B
  let D := (A.filter fun w => w ≤ (L.μ.width : ℤ)).image fun w => L.μ.period + w
  have hin := (ordinary_neutral_entry_inputs hW hc hph).toInputs hc hph
  have hT := hdetTJ_of_hR hW hc hph hin.toDualDetInputs
  obtain ⟨hBi, hCi, hB, hC⟩ := landing_listingsH hc (Or.inr ⟨hW, hph⟩)
  simp only [Int.toNat_natCast] at hCi hC
  obtain ⟨hxpos, hxr, hxs, hxhigh, hxmark⟩ := ordinary_row_flag L.legal hW hc hph
  obtain ⟨hs, _, _, _, _, hvr, _⟩ := ordWords L.legal hW hc hph
  have hD (x : ℤ) : x ∈ D ↔ ∃ w, (w ∈ A ∧ w ≤ (L.μ.width : ℤ)) ∧ L.μ.period + w = x := by
    simp only [D, Finset.mem_image, Finset.mem_filter]
  have hd1 : Disjoint A D := Finset.disjoint_left.mpr fun x hx h => by
    obtain ⟨w, ⟨hw, _⟩, he⟩ := (hD _).mp h
    have := ((hB x).mp hx).2.2
    have := ((hB w).mp hw).2.1
    omega
  have hd2 : Disjoint (A ∪ D) {L.μ.period + (s : ℤ)} := Finset.disjoint_left.mpr fun x hx h => by
    obtain rfl := Finset.mem_singleton.mp h
    rcases Finset.mem_union.mp hx with h | h
    · have := ((hB _).mp h).2.2; omega
    · obtain ⟨w, ⟨hw, _⟩, he⟩ := (hD _).mp h
      have e : w = s := by omega
      exact hxs (e ▸ ((hB _).mp hw).1)
  have hX : betaX L.μ.E = A ∪ D ∪ {L.μ.period + (s : ℤ)} := by
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton]
    constructor
    · intro hx
      by_cases hlt : x < L.μ.period
      · exact Or.inl (Or.inl ((hB _).mpr ⟨hx, hxpos _ hx, hlt⟩))
      have hn : x ≠ L.μ.period := fun e => hxr (e ▸ hx)
      obtain ⟨w, hw, rfl⟩ := hxhigh x hx (by omega)
      rcases mem_ordMarkRows.mp hw with rfl | ⟨hwX, hwv⟩
      · exact Or.inr rfl
      · exact Or.inl (Or.inr ((hD _).mpr ⟨w, ⟨(hB _).mpr ⟨hwX, hxpos _ hwX, by omega⟩, hwv⟩, rfl⟩))
    · rintro ((hx | hx) | rfl)
      · exact ((hB _).mp hx).1
      · obtain ⟨w, ⟨hw, hwv⟩, rfl⟩ := (hD _).mp hx
        exact hxmark w (mem_ordMarkRows.mpr (Or.inr ⟨((hB _).mp hw).1, hwv⟩))
      · exact hxmark _ (mem_ordMarkRows.mpr (Or.inl rfl))
  have hrz : (L.μ.period.toNat : ℤ) = L.μ.period := Int.toNat_of_nonneg L.legal.period_pos.le
  have hL₀ := J_neutral_left_record_zero hc hW hph B C hBi hCi hB hC hT hin.hcf
  have hL₁ := J_neutral_left_record_one hc hW hph B C hBi hCi hB hC hT hin.hcf
  constructor
  · change η * PowerSeries.coeff 0 Θ = ∑ x ∈ betaX L.μ.E, cfK h P x * h (x - (L.μ.period + d))
    have hz : ∑ x ∈ A, cfK h P x * h (x - (L.μ.period + d)) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [show h (x - (L.μ.period + d)) = 0 from neutralAlphabet_neg s t (by
        have := ((hB x).mp hx).2.2; omega), mul_zero]
    rw [hX, Finset.sum_union hd2, Finset.sum_union hd1, hz, zero_add, Finset.sum_singleton]
    have hDsum : (∑ x ∈ D, cfK h P x * h (x - (L.μ.period + d))) =
        ∑ b, if B b ≤ (L.μ.width : ℤ) then cfK h P (L.μ.period + B b) * h (B b - d) else 0 := by
      unfold D A
      rw [Finset.sum_image (fun a _ b _ e => by omega), Finset.sum_filter,
        Finset.sum_image (fun a _ b _ e => hBi e)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [show L.μ.period + B b - (L.μ.period + d) = B b - d by ring]
    rw [hDsum, show L.μ.period + (s : ℤ) - (L.μ.period + d) = (s : ℤ) - d by ring]
    change η * PowerSeries.coeff 0 (thetaSeries h L.μ.period.toNat s B C d) = _
    rw [coeff_zero_thetaSeries, mul_sub, Finset.mul_sum]
    have ht (b : Fin (landingRows L).card) :
        η * (PowerSeries.coeff 0 (Comparison.leftRecord h L.μ.period.toNat s B C b) * h (B b - d)) =
          -(if B b ≤ (L.μ.width : ℤ) then cfK h P (L.μ.period + B b) * h (B b - d) else 0) := by
      rw [hL₀ b]
      split_ifs
      · field_simp [hin.hcf]
        dsimp [η, h, P]
        ring
      · simp
    rw [Finset.sum_congr rfl (fun b _ => ht b), Finset.sum_neg_distrib]
    change _ - -_ = _ + η * h ((s : ℤ) - d)
    ring
  · change η * PowerSeries.coeff 1 (thetaSeries h L.μ.period.toNat s B C d) =
      ∑ x ∈ betaX L.μ.E, cfK h P x * h (x - d)
    have key := coeff_one_thetaSeries_eq_coframe_sum_gen h L.μ.period.toNat s
      B C hBi (cfK h P) (by rw [hrz]; exact hin.hcf)
      (fun w => w ≤ (L.μ.width : ℤ)) (by intro b; rw [hrz]; exact hL₁ b)
      (by intro b; rw [hrz]; exact hL₀ b)
      A D (betaX L.μ.E) rfl (by rw [hrz]) hd1 (by rw [hrz]; exact hd2)
      (by rw [hrz]; exact hX) d
    rw [hrz] at key
    exact key

/-- The complete neutral theta response, with the native low rows retained. -/
theorem ordinary_neutral_theta (hW : L.μ.W.Nonempty) (hc : L.μ.case = .a)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (g : OutsideG L.μ.E L.μ.width) :
    cfK (neutralAlphabet L s t) (cellProfile L.μ.E).2 (L.μ.period + s) *
      landingF₁N L s t σ (.inr g) =
      ordThetaPoint (neutralAlphabet L s t) (cellProfile L.μ.E).2 (g.val - L.δ) := by
  have hg := (Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1).1
  have hd : 0 < g.val - L.δ := by
    change 0 < g.val - ((L.μ.width : ℤ) - (L.w : ℤ))
    omega
  rw [landingF₁N_inr]
  exact (ordinary_neutral_theta_borders hW hc hph _ hd).2

/-- At an active entry, *neutral* order one has no intercept at either input.  In
particular the denominator input need not have a clock-free order-zero value. -/
theorem ordinary_neutral_active_values {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L) (hW : L.μ.W.Nonempty)
    (hc : L.μ.case = .a) (hph : L.μ.IsPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card) (hsh : OrdinaryShape L s t σ)
    (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width)
    (hne : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g) ≠ 0) :
    ∃ q : ℚ, q ≠ 0 ∧ landingF₁N L s t σ (.inl p) = (q : CoordField _) * coordElt (landingGC L g) ∧
      landingF₁N L s t σ (.inr g) = -(q : CoordField _) * coordElt (landingPC L p) := by
  classical
  let B := listOf (landingRows L) (landingRows L).card
  let C := listOf (landingColsOrd L t) (landingRows L).card
  let mat := firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ)
  have hph' : L.μ.HasPhases (s : ℤ) (t : ℤ) := Or.inr ⟨hW, hph⟩
  have Hb := emptyBaselineHyp_of_current (originalMark_of_branch hb) hcur hc hph'
  obtain ⟨m, hm, hf⟩ := exists_first_grade L
  have hw := landingWaveCurrents_of_first Hb m hf
  have d := wholeData_ordinary_landing Hb.o hc hph' m hm hf hw
  obtain ⟨hA1, hrat⟩ := ordinary_landing_facts Hb.o hc hph' m hm hf hw
  obtain ⟨q, hq⟩ := hrat p g σ
  have hq0 : q ≠ 0 := by rintro rfl; exact hne (hq.trans (by simp))
  have hline := active_line_branchH hb hcur hc hph' σ p g hne
  have hg1 := firstMatrix_unique_branchH hb hcur hc hph' σ p g hline
  have hpm := Finset.mem_Ioo.mp (Finset.mem_filter.mp p.2).1
  have hgm := Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1
  have hpz : (p.val.toNat : ℤ) = p.val := Int.toNat_of_nonneg (by omega)
  have hgz : (g.val.toNat : ℤ) = g.val := Int.toNat_of_nonneg (by omega)
  have hs := (ordinary_phases L.legal hc hph hW).2.1
  have hm2 : 2 ≤ L.M := by have h3 : 3 ≤ L.M := L.span_ge; omega
  have hmid := d.hmid 2 le_rfl hm2
  have hm := fineMates_of_hasPhases hc hph'
  have bp := fineB_inl_eq_zero d.lists d.hD d.hin hm d.hs hmid hA1 d.hb p
    (ordinary_active_ne_protected hc hW hph σ p g hne)
  have bg := fineB_inr_eq_zero d.lists d.hD d.hin hm d.hs hmid hA1 d.hb g (by omega)
  have value (o : OutIn L) (hz : fineB t L.μ.period.toNat s L.δ B C o = 0) :
      landingF₁N L s t σ o = ∑ j, mat o j * coordElt (inCoord L j) := by
    rw [neutralResponse_eq_fineMap σ d o, sub_eq_zero.mp hz, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ← firstMatrix_eq_fineMap (Nat.zero_le _) σ d, fineMap_coordElt, fineEmb_inFine]
  refine ⟨q, hq0, ?_, ?_⟩
  · rw [value (.inl p) bp, Fintype.sum_sum_type]
    simp only [mat, hsh.1, zero_mul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single g, hq]; rfl
    · intro g' _ hg'; rw [hg1 g' hg', zero_mul]
    · simp
  · rw [value (.inr g) bg, Fintype.sum_sum_type]
    simp only [mat, hsh.2.1, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single p, hsh.2.2.1 (.inr g) (.inl p), hq]; rfl
    · intro p' _ hp'
      have h0 : mat (.inl p') (.inr g) = 0 := by
        by_contra hn
        have hl := active_line_branchH hb hcur hc hph' σ p' g hn
        have hp'z : (p'.val.toNat : ℤ) = p'.val := Int.toNat_of_nonneg (by
          have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp p'.2).1).1; omega)
        exact hp' (Subtype.ext (by omega))
      change firstMatrix _ _ _ (.inl p') (.inr g) = 0 at h0
      rw [hsh.2.2.1 (.inr g) (.inl p'), h0, neg_zero, zero_mul]
    · simp

/-- Specialize the two cleared neutral equations together, with the two normalizers
still distinguished.  No value of the top physical letter enters the two cofaces. -/
theorem ordinary_physical_active_cofaces {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L) (hW : L.μ.W.Nonempty)
    (hc : L.μ.case = .a) (hph : L.μ.IsPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card) (hsh : OrdinaryShape L s t σ)
    (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width)
    (hne : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g) ≠ 0) :
    ∃ q : ℚ, q ≠ 0 ∧
      cfK hΛ (cellProfile L.μ.E).2 (p.val - L.δ) =
        -(q : FractionRing Lambda) * (cfK hΛ (cellProfile L.μ.E).2 (L.μ.period + s) /
        gfullK hΛ (cellProfile L.μ.E).2 t) * gfullK hΛ (cellProfile L.μ.E).2 g.val ∧
      ordThetaPoint hΛ (cellProfile L.μ.E).2 (g.val - L.δ) =
        -(q : FractionRing Lambda) * (cfK hΛ (cellProfile L.μ.E).2 (L.μ.period + s) /
        gfullK hΛ (cellProfile L.μ.E).2 t) * cofaceP (cellProfile L.μ.E).2 p.val := by
  classical
  let P := (cellProfile L.μ.E).2
  let h := neutralAlphabet L s t
  let rs : ℤ := L.μ.period + s
  have hN : P.xi 0 = (span L.μ.E : ℤ) := (span_eq_xi_zero L.legal.1.1).symm
  have hN' : P.rotate.xi 0 = P.xi 0 := by rw [Profile.xi_rotate, Fin.rev_zero, Profile.zeta_last, sub_zero]
  have hd : 0 < g.val - L.δ := by have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1).1; unfold LandingData.δ; omega
  obtain ⟨q, hq, hp1, hg1⟩ := ordinary_neutral_active_values hb hcur hW hc hph σ hsh p g hne
  obtain ⟨R, _, f, φ, ι, hR, c, hf, hfι, hφι, hunit, hcp, hgt, hfR, hφR⟩ :=
    ordinary_neutral_point_ring (L := L) hc (Or.inr ⟨hW, hph⟩)
  have ef : (fun k => f (hR k)) = h := funext hfR
  have eφ := fun k (hk : k < P.xi 0) => hφR k (hN ▸ hk)
  let T := jtK hR (properRows P.rotate) (properCols P.rotate)
  have hTφ : φ.mapMatrix T = jtK hΛ (properRows P.rotate) (properCols P.rotate) := by
    ext i j
    change φ (hR (properRows P.rotate i - properCols P.rotate j)) = _
    apply eφ
    have := P.rotate.xi_strictAnti (Fin.succ_pos i)
    have := P.rotate.zeta_nonneg j.castSucc
    change P.rotate.xi i.succ - P.rotate.zeta j.castSucc < _
    omega
  have huT : IsUnit T.det := hunit _ (by
    rw [RingHom.map_det, hTφ, jtK_hΛ_eq_jtF]
    exact det_jtF_ne_zero (properRows_strictAnti _) (properCols_strictAnti _) (properCols_le_rows _))
  have cf (x : ℤ) : f (cfR hR P x) = cfK h P x := by rw [cfR_map f hR P huT, ef]
  have cφ (x : ℤ) : φ (cfR hR P x) = cfK hΛ P x := by
    rw [cfR_map φ hR P huT]; exact cfK_congr_lt _ _ P eφ x
  let S : R := ∑ x ∈ Finset.univ.image P.xi, cfR hR P x * hR (x - (g.val - L.δ))
  have Sf : f S = ordThetaPoint h P (g.val - L.δ) := by
    simp only [S, ordThetaPoint, map_sum, map_mul, cf, hfR, h]
  have Sφ : φ S = ordThetaPoint hΛ P (g.val - L.δ) := by
    rw [show φ S = ordThetaPoint (fun z => φ (hR z)) P (g.val - L.δ) by
      simp only [S, ordThetaPoint, map_sum, map_mul, cfR_map φ hR P huT]]
    exact ordThetaPoint_congr _ _ P _ hd eφ
  let cq : R := ι (algebraMap ℚ (CoordPoly L) q)
  have qf : f cq = (q : CoordField (LandingCoords L)) := by
    change (f.comp ι) _ = _; rw [hfι]; exact eq_ratCast ((algebraMap (CoordPoly L) _).comp (algebraMap ℚ _)) q
  have qφ : φ cq = (q : FractionRing Lambda) := by
    change (φ.comp ι) _ = _; rw [hφι]; simp
  let xc (a : LandingCoords L) := ι (MvPolynomial.X a)
  have xf (a : LandingCoords L) : f (xc a) = coordElt a := by change (f.comp ι) _ = _; rw [hfι]; rfl
  have xφ (a : LandingCoords L) : φ (xc a) = c a := by change (φ.comp ι) _ = _; rw [hφι]; exact MvPolynomial.aeval_X c a
  have hin := (ordinary_neutral_entry_inputs hW hc hph).toInputs hc hph
  have hcp1 := landingF₁N_inl_general hW hc hph hin.toDualDetInputs hin.hcf σ p
  rw [hp1, eq_div_iff hin.hcf] at hcp1
  have hcg1 := ordinary_neutral_theta hW hc hph σ g
  rw [hg1] at hcg1
  have eqP : cfR hR P (p.val - L.δ) = -cq * xc (landingGC L g) * cfR hR P rs := by
    apply hf; rw [cf, map_mul, map_mul, map_neg, qf, xf, cf]; dsimp [h, P, rs]; linear_combination hcp1
  have eqG : S = -cq * xc (landingPC L p) * cfR hR P rs := by
    apply hf; rw [Sf, map_mul, map_mul, map_neg, qf, xf, cf]; dsimp [h, P, rs]; linear_combination -hcg1
  have cp : c (landingPC L p) = cofaceP P p.val / gfullK hΛ P t := by
    rw [hcp, cofaceP_eq_gfull_sum]
    change finePco L hΛ _ p.val = _
    unfold finePco
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have cg : c (landingGC L g) = gfullK hΛ P g.val / gfullK hΛ P t := by rw [hcp]; rfl
  have hp := congrArg φ eqP
  have hg := congrArg φ eqG
  simp only [map_mul, map_neg, qφ, xφ, cφ, Sφ, cp, cg] at hp hg
  exact ⟨q, hq, hp.trans (by ring), hg.trans (by ring)⟩

/-- The physical first-period equations give the marked pair at all positive terminal
shifts; low native targets use the same coframe primes as the private targets. -/
theorem ordinaryTerminalPairMarkedPos_proved : OrdinaryTerminalPairMarkedPos := by
  classical
  intro n F H χ ψ L hb hcur hW hc s t hph hsh σ p g hne _ hδ
  let P := (cellProfile L.μ.E).2
  let ε : ℤ := (L.μ.width : ℤ) - s - t
  have hN : P.xi 0 = L.μ.period + L.μ.width :=
    (span_eq_xi_zero L.legal.1.1).symm.trans (period_span L.legal).2
  have hp := Finset.mem_Ioo.mp (Finset.mem_filter.mp p.2).1
  have hg := Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1
  have hr := L.legal.period_pos
  have hline := active_line_branchH hb hcur hc (Or.inr ⟨hW,hph⟩) σ p g hne
  have hl' := hline
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ p.val), Int.toNat_of_nonneg (by omega : 0 ≤ g.val),
    Int.toNat_of_nonneg hr.le] at hl'
  obtain ⟨hpR, hgR⟩ := ordinary_active_targets_lt hb hcur hW hc hph σ (hsh σ) p g hne
  obtain ⟨q, hq, hG, hP⟩ := ordinary_physical_active_cofaces hb hcur hW hc hph σ (hsh σ) p g hne
  obtain ⟨_, _, _, _, jk, hjk, _⟩ := ordinary_active_index L hW p g
  have gj : gfullK hΛ P g.val = cofaceG P jk := by
    rw [← hjk]; change gfullK hΛ P (P.zeta jk.castSucc) = _; rw [gfullK_castSucc, cofaceGK_hΛ_eq]
  obtain ⟨Em, hm, _, _⟩ := markCofactor_data L.legal hc hph hW
  have hlo := (ordinary_mark_solve L.legal hc hph hW).2.1
  have hhi := (ordinary_mark_solve_star L.legal hc hph hW).2
  obtain ⟨_, _, _, hgt, _⟩ := fine_point_ordinaryH' (L := L) hc (Or.inr ⟨hW, hph⟩)
  have hlow := gfullK_eq_mixedGt (L := L) hc hW hph
  have hhigh := cfK_rs_eq_mixedGt_rotate (L := L) hc hW hph
  have h1 := (map_ne_zero_iff _ (IsFractionRing.injective Lambda (FractionRing Lambda))).2 Em
  have h2 := (map_ne_zero_iff _ (IsFractionRing.injective Lambda (FractionRing Lambda))).2 hm
  rw [hlow, hlo] at hgt
  unfold lowerNormalizer at hgt
  have hΓ := (div_ne_zero_iff.mp hgt).1
  have hρ : cfK hΛ P (L.μ.period + s) / gfullK hΛ P t =
      algebraMap Lambda (FractionRing Lambda) (markCofactor L.μ.W s 0) /
      algebraMap Lambda (FractionRing Lambda) (markCofactor L.μ.W L.μ.width t) := by
    rw [hhigh, hlow, hhi, hlo]; unfold upperNormalizer lowerNormalizer; field_simp
  have hρnz := div_ne_zero h1 h2
  have hqn : -(q : FractionRing Lambda) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast hq)
  rw [hρ, gj] at hG
  rw [hρ] at hP
  have hcfN : cfK hΛ P (p.val - L.δ) ≠ 0 := by rw [hG]; exact mul_ne_zero (mul_ne_zero hqn hρnz) (cofaceG_ne_zero P jk)
  have hx : p.val - L.δ ∈ betaX L.μ.E := by
    by_contra hn; apply hcfN; exact cfK_eq_zero_of_not_mem _ _ _ fun i hi => hn (Endpoints.mem_betaX_iff.mpr ⟨i, hi⟩)
  obtain ⟨hp0, hpX, hpN, _⟩ := ordinary_active_index L hW p g
  have hθ : ordThetaPoint hΛ P (g.val - L.δ) ≠ 0 := by
    rw [hP]; exact mul_ne_zero (mul_ne_zero hqn hρnz) (cofaceP_ne_zero P p.val hp0 hpX hpN)
  have hy : g.val - L.δ ∉ betaY L.μ.E := by
    intro hy; obtain ⟨i, hi⟩ := Endpoints.mem_betaY_iff.mp hy
    have hd : 0 < g.val - L.δ := by unfold LandingData.δ; omega
    have hlast : i ≠ Fin.last _ := by rintro rfl; rw [Profile.zeta_last] at hi; omega
    obtain ⟨b, rfl⟩ := Fin.exists_castSucc_eq.2 hlast
    apply hθ; rw [← hi]
    exact ordThetaPoint_eq_zero_of_column hΛ P (by
      rw [jtK_hΛ_eq_jtF]
      exact det_jtF_ne_zero (properRows_strictAnti _) (properCols_strictAnti _) (properCols_le_rows _)) b
  obtain ⟨i, hi⟩ := Endpoints.mem_betaX_iff.mp hx
  have hine : i ≠ 0 := by rintro rfl; change P.xi 0 = _ at hi; omega
  obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.2 hine
  have hcb : cfK hΛ P (p.val - L.δ) = cofaceG P.rotate b.rev := by rw [← hi, cfK_xi_succ, cofaceGK_hΛ_eq]
  obtain ⟨jkr, hjr, hGr⟩ := rot_col_bwd L.legal.1.1 b.rev
  have hjr' : properCols (cellProfile L.μ.rotate.E).2 jkr = g.val + ε := by
    change properCols (cellProfile (SkewGluing.rotate L.μ.E)).2 jkr = _
    rw [hjr, properCols_rotate, Fin.rev_rev]; change P.xi 0 - P.xi b.succ = _
    change P.xi b.succ = p.val - L.δ at hi
    dsimp [ε]
    omega
  obtain ⟨jk1,jk2,hpair⟩ := ordinaryPairMarked_of_active hW p g hpR hline hx hy hgR (by
    intro j j' hj hj'
    have e : j = jk := (properCols_strictAnti _).injective (hj.trans hjk.symm)
    have e' : j' = jkr := (properCols_strictAnti _).injective (hj'.trans hjr'.symm)
    subst j; subst j'
    refine ⟨-q, ?_, ?_⟩
    · change cofaceG (cellProfile (SkewGluing.rotate L.μ.E)).2 jkr = _
      rw [hGr, ← hcb, hG]
      push_cast
      rfl
    · rw [MarkedInner.rotate_E, (rotate_profile_facts L.legal.1.1 _).2]
      rw [ordThetaPoint_hΛ_eq_cofaceP_rotate] at hP
      have eq : P.xi 0 - (g.val - L.δ) = p.val + ((L.μ.width : ℤ) - s - t) := by omega
      rw [eq] at hP
      simpa using hP)
  exact ⟨jk1, jk2, p.val, hpair, fun _ => hδ⟩

end SkewRibbonRecognition
