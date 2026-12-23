/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.PackedInstance
import SkewRestorationBash.Exit.MultipleGapWindow
import SkewRestorationBash.Exit.MultipleSpectatorPivot
import SkewRestorationBash.RegularNativeStencil
import SkewRestorationBash.NativeProbeWords
import SkewRestorationBash.Exit.MultipleReferenceBack
import SkewRestorationBash.Exit.MultipleLeftEnd
import SkewRestorationBash.Exit.MultipleStepData

/-!
# A concrete gap step on the packed chart

`packed_step : Nonempty (GapStepData packedMark packedD packedH 3)`.  At the one gap of the packed
chart where the sweep asks for position sets (`j = 3`, after the first child), the data of the step
exist on real objects: the parent profile of `H` (explicit, with its flags and physical square cuts
at `11` and `12`), the window of its gap at grid `3` through `exists_gap_window`, the native row
probe of `3` periods with its profile, receipt and reference window at grid `0`, the equality of the
two windows' normalized blocks by `numerator_left_end_blocks`, and the zero-defect run.

The numerator profile is the parent profile itself, so the window-position hypotheses are trivial;
the cap and link numerators are not used, and the run is the constant run (the actual window equals
its reference).  This shows that the fields of `GapStepData`, and in particular the three
"same flags" inputs (equal labels at the reference and the numerator window, the square cuts, the
gauge), are jointly satisfiable on a real chart; it is not an instance of the cap or link
construction, and it does not test the open items inside the run (`hNode` at unknown windows,
`h₀` at window 0).
-/

namespace SkewRestorationBash

open SkewGluing
open SkewCoframeRigidity.Coframe (rowPos colPos rowPos_cast colPos_cast)
open SkewCoframeRigidity.Coframe (rowPos colPos rowPos_cast colPos_cast)
def packedHProfile : Profile 8 where
  r := ![2, 3, 4, 3, 3, 5, 5, 3, 2]
  g := ![0, 2, 2, 0, 2, 3, 2, 0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem packedH_translate : packedH = translate (-8, -8) packedHProfile.cells := by
  rw [packedH_eq]; decide +kernel

theorem packedH_profile : cellProfile packedH = ⟨8, packedHProfile⟩ :=
  cellProfile_of_eq_translate packedH_translate

theorem packedH_xi : ∀ i : Fin 9, packedHProfile.xi i = ![19, 17, 16, 14, 11, 10, 8, 5, 2] i := by decide
theorem packedH_zeta : ∀ i : Fin 9, packedHProfile.zeta i = ![17, 14, 12, 11, 8, 5, 3, 2, 0] i := by decide

theorem packedH_cut (L : ℕ) (hL : L = 11 ∨ L = 12) : HasPhysicalSquareCutBefore packedH L := by
  unfold HasPhysicalSquareCutBefore
  rw [packedH_profile]
  show HasSquareCutBefore (rowPos (SkewAreaInduction.profileBetaDiagram packedHProfile))
    (colPos (SkewAreaInduction.profileBetaDiagram packedHProfile)) L
  intro i
  have h1 := rowPos_cast (SkewAreaInduction.profileBetaDiagram packedHProfile) i
  have h2 := colPos_cast (SkewAreaInduction.profileBetaDiagram packedHProfile) i
  have e1 : (SkewAreaInduction.profileBetaDiagram packedHProfile).row = packedHProfile.xi := rfl
  have e2 : (SkewAreaInduction.profileBetaDiagram packedHProfile).col = packedHProfile.zeta := rfl
  rw [e1, e2] at h1
  rw [e2] at h2
  have z : packedHProfile.zeta (Fin.last 8) = 0 := packedHProfile.zeta_last
  rw [z, sub_zero] at h1 h2
  have hx := packedH_xi i.succ
  have hz := packedH_zeta i.castSucc
  rw [hx] at h1
  rw [hz] at h2
  have key : ∀ i : Fin 8, ((![19, 17, 16, 14, 11, 10, 8, 5, 2] i.succ : ℤ) < (L : ℤ) ↔
      (![17, 14, 12, 11, 8, 5, 3, 2, 0] i.castSucc : ℤ) < (L : ℤ)) := by
    rcases hL with rfl | rfl <;> decide
  have hk := key i
  rw [← h1, ← h2] at hk
  exact_mod_cast hk

section
open SkewCornerDescent.Matrix SkewRibbonPeriod
def packedX : CornerGluing.Diagram := CornerGluing.horizontalRow 20
theorem packedX_conn : CornerGluing.IsConnectedSkew packedX := by
  unfold packedX; exact CornerGluing.isConnectedSkew_horizontalRow (by norm_num)
noncomputable def packedC : SelectedCoordinate packedX packedX_conn :=
  (exists_selectedCoordinate packedX_conn).some
theorem packedC_top : (packedC.top : ℕ) = 20 := by
  rw [packedC.span_eq]; exact CornerGluing.span_horizontalRow 20

theorem packedC_reg {n : ℕ} (Q : SkewGluing.Profile n) (h : ((toCornerProfile Q).topVar : ℕ) ≤ 20) :
    packedC.residueMap (MvPolynomial.pderiv (toCornerProfile Q).topVar (toCornerProfile Q).schur) ≠ 0 := by
  rw [(toCornerProfile Q).pderiv_schur_top]
  simp only [map_mul, map_pow, map_neg, map_one]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
  have hdet := SkewRibbonPeriod.kappa_ne_zero_profile (P := Q)
  have hspan := profile_proper_minor_span_lt (toCornerProfile Q)
  have hlt : ((toCornerProfile Q).topVar : ℕ) ≤ (packedC.top : ℕ) := by
    have := packedC_top
    omega
  exact residue_ne_zero_of_span packedC (p := packedC.top) le_rfl hdet (lt_of_lt_of_le hspan hlt)

theorem packedH_reg : packedC.residueMap (MvPolynomial.pderiv (toCornerProfile packedHProfile).topVar
    (toCornerProfile packedHProfile).schur) ≠ 0 := by
  rw [(toCornerProfile packedHProfile).pderiv_schur_top]
  simp only [map_mul, map_pow, map_neg, map_one]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
  have hdet := SkewRibbonPeriod.kappa_ne_zero_profile (P := packedHProfile)
  have hspan := profile_proper_minor_span_lt (toCornerProfile packedHProfile)
  have htop : ((toCornerProfile packedHProfile).topVar : ℕ) = 19 := by
    have h1 := (toCornerProfile packedHProfile).topVar_coe
    have h2 : (toCornerProfile packedHProfile).xi 0 = 19 := packedH_xi 0
    omega
  have hlt : ((toCornerProfile packedHProfile).topVar : ℕ) ≤ (packedC.top : ℕ) := by
    have := packedC_top
    omega
  exact residue_ne_zero_of_span packedC (p := packedC.top) le_rfl hdet (lt_of_lt_of_le hspan hlt)
end

section
open SkewCornerDescent.Matrix SkewRibbonPeriod
theorem packedH_window3 :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (R S : J ↪ Fin 1)
      (W : ResidueChildWindow packedC (((toCornerProfile packedHProfile).topVar : ℕ) + 1) 1
        (Fin 8) J R S),
      W.start = 11 ∧ W.rows = (Fin.succEmb 8).trans (residueProbeRows (toCornerProfile packedHProfile)) ∧
        W.cols = Fin.castSuccEmb.trans (residueProbeCols (toCornerProfile packedHProfile)) := by
  have htop : ((toCornerProfile packedHProfile).topVar : ℕ) = 19 := by
    have h1 := (toCornerProfile packedHProfile).topVar_coe
    have h2 : (toCornerProfile packedHProfile).xi 0 = 19 := packedH_xi 0
    omega
  exact exists_gap_window packedC (toCornerProfile packedHProfile) (-8, -8) packedH_translate 11 1
    (by omega) (packedH_cut 11 (Or.inl rfl)) (packedH_cut 12 (Or.inr rfl)) packedH_reg

end

section Probe
open SkewGluing SkewCornerDescent.Matrix SkewRibbonPeriod

theorem Xw_translate' {D : Diagram} (hD : IsConnectedSkew D) (t : ℤ × ℤ) {k : ℤ} (hk0 : 0 ≤ k)
    (hk1 : k ≤ (span D : ℤ)) : Xw (translate t D) k = Xw D k := by
  unfold Xw
  rw [span_translate]
  by_cases h0 : k = 0
  · simp [h0]
  by_cases hN : k = (span D : ℤ)
  · simp [hN]
  simp only [h0, hN, if_false]
  exact wordB_translate hD t (by omega) (by omega)

theorem Yw_translate' {D : Diagram} (hD : IsConnectedSkew D) (t : ℤ × ℤ) {k : ℤ} (hk0 : 0 ≤ k)
    (hk1 : k ≤ (span D : ℤ)) : Yw (translate t D) k = Yw D k := by
  unfold Yw
  rw [span_translate]
  by_cases h0 : k = 0
  · simp [h0]
  by_cases hN : k = (span D : ℤ)
  · simp [hN]
  simp only [h0, hN, if_false]
  exact wordA_translate hD t (by omega) (by omega)

theorem receipt_translate {η : MarkedInner} {D : Diagram} (hD : IsConnectedSkew D) (t : ℤ × ℤ)
    {m : ℕ} {s t' : ℤ} (h : NativeForwardWordReceipt η D m s t') :
    NativeForwardWordReceipt η (translate t D) m s t' := by
  refine ⟨by rw [span_translate]; exact h.1, fun k hk0 hk1 => ?_⟩
  rw [span_translate] at hk1
  obtain ⟨h2, h3⟩ := h.2 k hk0 hk1
  exact ⟨fun hh => by rw [Xw_translate' hD t hk0 hk1]; exact h2 hh,
    fun hh => by rw [Yw_translate' hD t hk0 hk1]; exact h3 hh⟩

end Probe

section Generic
open SkewGluing SkewCornerDescent.Matrix SkewRibbonPeriod

variable {η : MarkedInner} (hη : η.IsLegal) (hper : η.period.toNat = 3) (hwid : η.width = 1)
  (hX : Xw η.E 2 = 1) (hY : Yw η.E 2 = 1)

include hper in
theorem generic_period2 : (2 : ℤ) ≤ η.period := by
  have h0 : 0 ≤ η.period := by
    by_contra h
    push_neg at h
    simp [Int.toNat_of_nonpos h.le] at hper
  have := Int.toNat_of_nonneg h0
  omega

include hη in
theorem generic_probe_conn : IsConnectedSkew (nativeRowProbe η 3) :=
  hη.isConnectedSkew_compose (isConnectedSkew_rowCells (by norm_num))


include hη hper hwid in
theorem generic_reference :
    ∃ (s₀ t₀ : ℤ) (nx : ℕ) (Paux : CornerGluing.Profile nx), η.HasPhases s₀ t₀ ∧
      NativeForwardWordReceipt η Paux.cells 3 s₀ t₀ ∧
      ∃ (J' : Type) (_ : Fintype J') (_ : DecidableEq J') (r' s' : J' ↪ Fin 1)
        (U : ResidueChildWindow packedC ((Paux.topVar : ℕ) + 1) 1 (Fin nx) J' r' s'),
        U.start = 2 ∧ U.rows = (Fin.succEmb nx).trans (residueProbeRows Paux) ∧
          U.cols = Fin.castSuccEmb.trans (residueProbeCols Paux) ∧
          ∀ i : Fin 1, 0 < U.start + i.val ∧ U.start + i.val < span Paux.cells := by
  obtain ⟨s₀, t₀, hph⟩ := hη.exists_hasPhases
  obtain ⟨hspan, hcuts⟩ := native_row_probe_physical_cuts hη (generic_period2 hper)
    (m := 3) (by norm_num)
  obtain ⟨nx, P', v', hP'⟩ := CornerGluing.IsConnectedSkew.exists_profile_cells (generic_probe_conn hη)
  have hP'c : P'.cells = CornerGluing.translate (-v') (nativeRowProbe η 3) := by
    rw [hP', CornerGluing.translate_translate, neg_add_cancel, CornerGluing.translate_zero]
  have hsp : span P'.cells = 10 := by
    rw [hP'c]
    show span (SkewGluing.translate (-v') (nativeRowProbe η 3)) = 10
    rw [span_translate]
    have h := hspan
    rw [hper] at h
    have hw : η.width = 1 := hwid
    omega
  have htopV : ((P').topVar : ℕ) = 10 := by
    have h1 := P'.span_cells_eq_topVar
    have hsp' : CornerGluing.span P'.cells = 10 := hsp
    omega
  let Q : SkewGluing.Profile nx := ⟨P'.r, P'.g, P'.r_pos, P'.g_lt_castSucc, P'.g_lt_succ⟩
  have hQ : toCornerProfile Q = P' := rfl
  have hreg : packedC.residueMap (MvPolynomial.pderiv P'.topVar P'.schur) ≠ 0 := by
    have := packedC_reg Q (by rw [hQ]; omega)
    rwa [hQ] at this
  have hw1 : η.width = 1 := hwid
  have hb : HasPhysicalSquareCutBefore (nativeRowProbe η 3) 2 := by
    have := hcuts.2 0 (by norm_num)
    rw [hper, hw1] at this
    simpa using this
  have ha : HasPhysicalSquareCutBefore (nativeRowProbe η 3) (2 + 1) := by
    have := hcuts.1 1 (by norm_num) (by norm_num)
    rw [hper] at this
    simpa using this
  obtain ⟨J', fJ, dJ, R, S, U, hUs, hUr, hUc⟩ := exists_gap_window packedC P' v' hP' 2 1
    (by omega) hb ha hreg
  refine ⟨s₀, t₀, nx, P', hph, ?_, J', fJ, dJ, R, S, U, hUs, hUr, hUc, ?_⟩
  · have hbase : NativeForwardWordReceipt η (nativeRowProbe η 3) 3 s₀ t₀ := by
      refine ⟨?_, fun k hk0 hk1 => ?_⟩
      · have : (span (nativeRowProbe η 3) : ℤ) = ((3 * η.period.toNat + η.width : ℕ) : ℤ) := by
          rw [hspan]
        rw [this]; push_cast
        rw [Int.toNat_of_nonneg hη.period_pos.le]; rfl
      · exact (native_row_probe_words hη hph (generic_period2 hper) (m := 3)
          (by norm_num)).1 k hk0 hk1
    rw [hP'c]
    exact receipt_translate (generic_probe_conn hη) _ hbase
  · intro i
    rw [hUs, hsp]
    have := i.isLt
    omega




theorem packedH_range_xi : Set.range (fun x : Fin (cellProfile packedH).1 =>
    (cellProfile packedH).2.xi x.succ) = Set.range (fun x : Fin 8 => packedHProfile.xi x.succ) := by
  rw [packedH_profile]

theorem packedH_range_zeta : Set.range (fun x : Fin (cellProfile packedH).1 =>
    (cellProfile packedH).2.zeta x.castSucc) =
      Set.range (fun x : Fin 8 => packedHProfile.zeta x.castSucc) := by
  rw [packedH_profile]

include hη hper hwid hX hY in
theorem generic_step : Nonempty (GapStepData η packedD packedH 3) := by
  obtain ⟨J, fJ, dJ, R, S, W, hWs, hWr, hWc⟩ := packedH_window3
  obtain ⟨s₀, t₀, nx, Paux, hph, hrec, J', fJ', dJ', r', s', U, hUs, hUr, hUc, hpU⟩ :=
    generic_reference hη hper hwid
  let g : ℕ → OtherField packedC.top := fun n => if n = 0 then 1 else 0
  have g0 : g 0 = 1 := by simp [g]
  have hw1 : η.width = 1 := hwid
  have hdp : η.width + 1 + (0 + 1) = η.period.toNat := by
    rw [hper, hw1]
  have hx11 : ((11 : ℕ) : ℤ) ∈ Set.range (fun x : Fin 8 => packedHProfile.xi x.succ) :=
    ⟨3, by have := packedH_xi 4; simpa using this⟩
  have hz11 : ((11 : ℕ) : ℤ) ∈ Set.range (fun x : Fin 8 => packedHProfile.zeta x.castSucc) :=
    ⟨3, by have := packedH_zeta 3; simpa using this⟩
  have hw : ∀ r₀ : ℕ, η.width < r₀ → r₀ < η.period.toNat →
      ((((3 * η.period.toNat + r₀ : ℕ) : ℤ) ∈
          Set.range (fun x : Fin (cellProfile packedH).1 => (cellProfile packedH).2.xi x.succ)) ↔
          Xw Paux.cells ((0 * η.period.toNat + r₀ : ℕ) : ℤ) = 1) ∧
        ((((3 * η.period.toNat + r₀ : ℕ) : ℤ) ∈
          Set.range (fun x : Fin (cellProfile packedH).1 => (cellProfile packedH).2.zeta x.castSucc)) ↔
          Yw Paux.cells ((0 * η.period.toNat + r₀ : ℕ) : ℤ) = 1) := by
    intro r₀ h1 h2
    rw [hper] at h2
    rw [hw1] at h1
    have hr : r₀ = 2 := by omega
    subst hr
    have nrw := native_reference_words hη hph hrec (k := 0) (by norm_num) 2
      (by rw [hw1]; norm_num) (by rw [hper]; norm_num)
    rw [hper] at nrw
    rw [packedH_range_xi, packedH_range_zeta, hper]
    refine ⟨⟨fun _ => ?_, fun _ => ?_⟩, ⟨fun _ => ?_, fun _ => ?_⟩⟩
    · rw [nrw.1]; simpa using hX
    · simpa using hx11
    · rw [nrw.2]; simpa using hY
    · simpa using hz11
  have hUs' : U.start = 0 * η.period.toNat + (η.width + 1) := by rw [hUs, hwid]; ring
  have hZR : ∀ i : Fin (0 + 1), (((W.start + i.val : ℕ) : ℤ) ∈
        Set.range (fun x : Fin 8 => (toCornerProfile packedHProfile).xi x.succ) ↔
      ((3 * η.period.toNat + (η.width + 1) + i.val : ℕ) : ℤ) ∈
        Set.range (fun x : Fin (cellProfile packedH).1 => (cellProfile packedH).2.xi x.succ)) := by
    intro i
    have hi : i.val = 0 := by have := i.isLt; omega
    rw [packedH_range_xi, hWs, hper, hw1, hi]
    exact Iff.rfl
  have hZC : ∀ i : Fin (0 + 1), (((W.start + i.val : ℕ) : ℤ) ∈
        Set.range (fun x : Fin 8 => (toCornerProfile packedHProfile).zeta x.castSucc) ↔
      ((3 * η.period.toNat + (η.width + 1) + i.val : ℕ) : ℤ) ∈
        Set.range (fun x : Fin (cellProfile packedH).1 =>
          (cellProfile packedH).2.zeta x.castSucc)) := by
    intro i
    have hi : i.val = 0 := by have := i.isLt; omega
    rw [packedH_range_zeta, hWs, hper, hw1, hi]
    exact Iff.rfl
  have hUpos : ∀ i : Fin (0 + 1), 0 < U.start + i.val ∧ U.start + i.val < span Paux.cells := hpU
  have hblock := numerator_left_end_blocks (c := packedC) (η := η) (H := packedH)
    (toCornerProfile packedHProfile) Paux W U hWr hWc hUr hUc (k := 0) (j := 3) hdp hw hUs'
    hZR hZC hUpos g g0
  refine ⟨{
    X := packedX, hX := packedX_conn, c := packedC, n1 := 8, nx := nx, d := 0,
    J := J, J' := J', r := R, s := S, r' := r', s' := s',
    Qc := toCornerProfile packedHProfile, Paux := Paux, W := W, U := U,
    hWr := hWr, hWc := hWc, hUr := hUr, hUc := hUc,
    G := toeplitzGaugeUnit (((toCornerProfile packedHProfile).topVar : ℕ) + 1) g0,
    Gref := toeplitzGaugeUnit ((Paux.topVar : ℕ) + 1) g0,
    hG := toeplitzGaugeUnit_lower g0, hR := toeplitzGaugeUnit_lower g0,
    run := RunNodeData.const packedC
      ((normalizedInverse (toeplitzGaugeUnit ((Paux.topVar : ℕ) + 1) g0) U.negative).submatrix
        (strideWindow U.fits) (strideWindow U.fits)) 0 0,
    node := 0, hnode := Nat.le_refl 0,
    hA := hblock.symm, hF := rfl,
    s₀ := s₀, t₀ := t₀, m := 3, k := 0, hph := hph, hrec := hrec, hk := by norm_num,
    hdp := hdp, hUs := hUs', hZR := ?_, hZC := ?_, hpU := hUpos }⟩
  · intro i
    have := hZR i
    rw [hWs] at this ⊢
    simpa using this
  · intro i
    have := hZC i
    rw [hWs] at this ⊢
    simpa using this


end Generic

section Specific
open SkewGluing

theorem packedMark_period_toNat : packedMark.period.toNat = 3 := by decide +kernel
theorem packedMark_width_eq : packedMark.width = 1 := by decide +kernel
theorem XwE2 : Xw packedMark.E 2 = 1 := by decide +kernel
theorem YwE2 : Yw packedMark.E 2 = 1 := by decide +kernel

/-- The step data at the gap `j = 3` of the packed chart, for the mark. -/
theorem packed_step : Nonempty (GapStepData packedMark packedD packedH 3) :=
  generic_step packedMark_legal packedMark_period_toNat packedMark_width_eq XwE2 YwE2

/-- The step data at the gap `j = 3`, for the half-turn of the mark. -/
theorem packed_step_rotate : Nonempty (GapStepData packedMark.rotate packedD packedH 3) :=
  generic_step (η := packedMark.rotate) (MarkedInner.isLegal_rotate packedMark_legal)
    (by rw [MarkedInner.period_rotate]; exact packedMark_period_toNat)
    (by rw [MarkedInner.width_rotate]; exact packedMark_width_eq)
    (by decide +kernel) (by decide +kernel)

theorem generic_gapPositions {η : MarkedInner} (hη : η.IsLegal) (hper : η.period.toNat = 3)
    (hwid : η.width = 1) (hX : Xw η.E 2 = 1) (hY : Yw η.E 2 = 1) :
    GapPositions η packedD packedH 3 := by
  obtain ⟨S⟩ := generic_step hη hper hwid hX hY
  have hq : 2 ≤ η.period := generic_period2 hper
  have hspanH : span packedH = span packedD * η.period.toNat + η.width := by
    rw [packedH_span, packedD_span, hper, hwid]
  refine S.positions hη hq packedD_connected packedH_connected hspanH ?_
  rw [packedD_span]; norm_num

/-- **The position sets at the gap `j = 3` of the packed chart**, for the mark. -/
theorem packed_gapPositions : GapPositions packedMark packedD packedH 3 :=
  generic_gapPositions packedMark_legal packedMark_period_toNat packedMark_width_eq XwE2 YwE2

/-- The same for the half-turn of the mark. -/
theorem packed_gapPositions_rotate : GapPositions packedMark.rotate packedD packedH 3 :=
  generic_gapPositions (MarkedInner.isLegal_rotate packedMark_legal)
    (by rw [MarkedInner.period_rotate]; exact packedMark_period_toNat)
    (by rw [MarkedInner.width_rotate]; exact packedMark_width_eq) (by decide +kernel)
    (by decide +kernel)

end Specific

end SkewRestorationBash
