/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.CommonCut
import SkewRestorationBash.InteriorTopology
import CornerGluing.TransportFactors
import SkewAreaInduction.SingleAnchorRestoration
import SkewRibbonPeriod.Aligned.Lift.NoncellEndWindows
import SkewCornerDescent.Matrix.InteriorBlockComponents
import SkewAreaInduction.AnchorCondensation

/-!
# Pure-cell cap synchronization

The intrinsic product comes from the connected whole, including every proper
crossing. The ordered residue chain supplies the endpoint and consecutive-link
products; no coframe equality is an input to the synchronization.
-/

open scoped Matrix Polynomial BigOperators

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewRibbonPeriod.Response
open SkewCoframeRigidity.Coframe (coframeOf coframeVecOf properMatrixOf topVecOf colPos)

private theorem lowC_eq_physical {n : ℕ} (P : Profile n) :
    lowC P = physicalCoframe (profileBetaDiagram P) := by
  have hm : srcMat (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) =
      properMatrixOf physicalCoframeLetters (profileBetaDiagram P) := by
    ext i j
    simpa only [srcMat, Matrix.map_apply, jtMatrix, Matrix.of_apply, Function.comp_apply,
      properMatrixOf, profileBetaDiagram] using
      (letterOf_physical (P.xi i.succ - P.zeta j.castSucc)).symm
  have hv : srcB (P.xi ∘ Fin.succ) =
      topVecOf physicalCoframeLetters (profileBetaDiagram P) := by
    funext i
    simpa only [srcB, Function.comp_apply, topVecOf, profileBetaDiagram, P.zeta_last, sub_zero]
      using (letterOf_physical (P.xi i.succ)).symm
  have hc (i : Fin n) : colPos (profileBetaDiagram P) i = (P.zeta i.castSucc).toNat := by
    simp only [colPos, profileBetaDiagram, P.zeta_last, sub_zero]
  simp only [lowC, srcR, srcU, physicalCoframe, coframeOf, coframeVecOf, hm, hv, hc,
    Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg, Function.comp_apply]

private theorem lowC_eq_cell {D : Diagram} :
    lowC (cellProfile D).2 = cellPhysicalCoframe D :=
  lowC_eq_physical _

private theorem upC_eq_cell {D : Diagram} (hD : IsConnectedSkew D) :
    upC (cellProfile D).2 = cellPhysicalCoframe (rotate D) := by
  rw [upC_eq_lowC_rotate, ← lowC_eq_cell]
  exact (congrArg (fun P : AnyProfile => lowC P.2) (cellProfile_rotate hD)).symm

private theorem lowC_eq_profile_cells {n : ℕ} (P : Profile n) :
    lowC P = cellPhysicalCoframe P.cells := by
  rw [← lowC_eq_cell, cellProfile_cells]

private theorem upC_eq_profile_cells {n : ℕ} (P : Profile n) :
    upC P = cellPhysicalCoframe (rotate P.cells) := by
  rw [← upC_eq_cell P.isConnectedSkew_cells, cellProfile_cells]

private theorem one_row_probe_cell (η : MarkedInner) : markedRowCells η 1 = η.E := by
  change η.compose (rowCells 0 1) = η.E
  rw [show rowCells 0 1 = ({(0, 0)} : Diagram) by decide]
  exact compose_zero_cell η

private theorem cell_source_whole {η : MarkedInner} {Z : Diagram}
    (hZ : IsConnectedSkew Z) (hspan : span Z = 1) : cellSchur (η.compose Z) = cellSchur η.E := by
  obtain ⟨z, rfl⟩ := MarkedInner.eq_singleton_of_span_one hZ hspan
  rw [η.compose_singleton', cellSchur_translate]

private theorem intrinsic_cell_product {η : MarkedInner} (hη : η.IsLegal)
    {n : ℕ} (G : Profile n) (hG : G.schur = cellSchur η.E) :
    TruncEq η.period.toNat (lowC G * upC G) (rowCapProd η 1) := by
  have hp := Int.toNat_of_nonneg hη.period_pos.le
  have hE := hη.1.1
  have hpE : η.period.toNat ≤ span η.E := by
    have h := hη.1.span_eq
    have hw : (0 : ℤ) ≤ η.width := by positivity
    omega
  have hs : cellSchur G.cells = cellSchur η.E := by rwa [cellSchur_cells]
  intro k hk
  change (lowC G * upC G).coeff k = (rowCapProd η 1).coeff k
  have hrow : rowCapProd η 1 = cellPhysicalCoframe η.E * cellPhysicalCoframe (rotate η.E) := by
    change lowC (cellProfile (markedRowCells η 1)).2 * upC (cellProfile (markedRowCells η 1)).2 = _
    rw [one_row_probe_cell, lowC_eq_cell, upC_eq_cell hE]
  rw [lowC_eq_profile_cells, upC_eq_profile_cells, hrow, mul_comm (cellPhysicalCoframe G.cells),
    mul_comm (cellPhysicalCoframe η.E)]
  exact (cell_coframe_product_band_of_cellSchur_eq hE G.isConnectedSkew_cells hs.symm
    (hk.trans_le hpE)).symm

private theorem row_cell_probe_product_low {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) (m : ℕ+) (hm : η.period ≤ (m : ℤ)) (k : ℕ)
    (hk : k < η.period.toNat) : gradK m ((rowCapProd η 1).coeff k) = 0 := by
  have hperiod : (η.period.toNat : ℤ) = η.period :=
    Int.toNat_of_nonneg hη.period_pos.le
  have hk' : (k : ℤ) < η.period := by omega
  have hcoeff : (rowCapProd η 1).coeff k = (rowCapProd η 2).coeff k :=
    rowProbeCapIndep hη hq 1 2 (by decide) (by decide) k hk
  have hlow : gradK m ((rowCapProd η 2).coeff k) = 0 :=
    row_probe_cap_low hη hq (K := 2) (m := m) (t := k) (by decide) hm hk'
  exact (congrArg (gradK m) hcoeff).trans hlow

private theorem profile_cell_cuts {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {n : ℕ} (G : Profile n) (hs : G.schur = cellSchur η.E) :
    SkewRibbonPeriod.height (Finset.univ.image G.xi) (Finset.univ.image G.zeta)
        (η.period - 1) = 1 ∧
      SkewRibbonPeriod.height (Finset.univ.image G.xi) (Finset.univ.image G.zeta)
        (G.xi 0 - η.period) = 1 := by
  have hperiod : (η.period.toNat : ℤ) = η.period :=
    Int.toNat_of_nonneg hη.period_pos.le
  have hw : (0 : ℤ) ≤ η.width := Int.natCast_nonneg _
  have hwhole : cellSchur G.cells = cellSchur η.E := (cellSchur_cells G).trans hs
  have hspan := span_eq_of_cellSchur_eq G.isConnectedSkew_cells hη.1.1 hwhole
  have hN : G.xi 0 = η.period + η.width :=
    G.span_cells.symm.trans
      ((congrArg (fun s : ℕ => (s : ℤ)) hspan).trans hη.1.span_eq)
  let I : Fin n → ℤ := G.xi ∘ Fin.succ
  let C : Fin n → ℤ := G.zeta ∘ Fin.castSucc
  have hprod : TruncEq η.period.toNat (srcR I C * srcL I C (G.xi 0)) (rowCapProd η 1) :=
    intrinsic_cell_product hη G hs
  have hflat (m : ℕ+) (hm : η.period - 1 < (m : ℤ)) (k : ℕ)
      (hk : (k : ℤ) ≤ η.period - 1) :
      gradK m ((srcR I C * srcL I C (G.xi 0)).coeff k) = 0 := by
    have hk' : k < η.period.toNat := by omega
    exact (congrArg (gradK m) (hprod k hk')).trans
      (row_cell_probe_product_low hη hq m (by omega) k hk')
  obtain ⟨hlo, hhi⟩ := cap_low_cuts_lists (I := I) (C := C) (N := G.xi 0)
    (c := η.period - 1) (properI_anti G) (properC_anti G)
    (fun i => G.zeta_le_xi_succ i) (proper_zeta_pos G)
    (fun i => G.xi_strictAnti (Fin.succ_pos i)) hflat
  refine ⟨height_one_of_cut G (by omega) (by omega) hlo,
    height_one_of_cut G (by omega) (by omega) ?_⟩
  intro i
  have e := hhi i
  change G.xi 0 - (η.period - 1) ≤ G.xi i.succ ↔
    G.xi 0 - (η.period - 1) ≤ G.zeta i.castSucc at e
  omega

/-- The cell version of `OccurrenceData`. The low derivative is transferred
from the two-row probe before applying list boundedness at the overlapping cut. -/
theorem cell_occurrence_data {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {Z : Diagram} (hZ : IsConnectedSkew Z) (hZspan : span Z = 1) : OccurrenceData η Z := by
  have hsZ : cellSchur (η.compose Z) = cellSchur η.E := cell_source_whole hZ hZspan
  have hcuts : CutsOf η Z := fun _ G hs => profile_cell_cuts hη hq G (hs.trans hsZ)
  refine ⟨hcuts, ?_⟩
  intro n G hs _
  rw [hZspan]
  exact intrinsic_cell_product hη G (hs.trans hsZ)

private theorem labels_eq_word_height {D : Diagram} (hD : IsConnectedSkew D)
    {k : ℤ} (hk0 : 0 ≤ k) (hkN : k < (span D : ℤ)) :
    SkewRibbonPeriod.height (Finset.univ.image (cellProfile D).2.xi)
      (Finset.univ.image (cellProfile D).2.zeta) k = hwd D k := by
  have h := height_eq_labels hD (k := k.toNat) (by omega)
  rw [Int.toNat_of_nonneg hk0, ← hwd_eq_height hD hk0 hkN] at h
  exact h.symm

/-- The two true bounded ends of the actual unchanged mate, from the original legal
chart and whole equality (`a22frame:bounded-ends`). -/
theorem pure_cell_original_end_heights {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C H : Diagram} (hC : IsConnectedSkew C) (hC2 : 2 ≤ span C)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C)) :
    η.period.toNat ≤ span H ∧
    hwd H ((η.period.toNat : ℤ) - 1) = 1 ∧ hwd (rotate H) ((η.period.toNat : ℤ) - 1) = 1 := by
  have hspan := span_eq_of_cellSchur_eq hH (hη.isConnectedSkew_compose hC) hwhole
  have hn : (span H : ℤ) = (span C : ℤ) * η.period + η.width := by
    rw [hspan, MarkedInner.span_compose hC hη]
  have hw : (0 : ℤ) ≤ η.width := by positivity
  have hp := Int.toNat_of_nonneg hη.period_pos.le
  have hm := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ span C by exact span_pos hC)
    hη.period_pos.le
  rw [one_mul] at hm
  obtain ⟨hl, hr⟩ := whole_parent_cuts' hη hq hC hC2 hH hwhole
  rw [← span_eq_xi_zero hH] at hr
  refine ⟨by omega, ?_, ?_⟩
  · rw [hp, ← labels_eq_word_height hH (by omega) (by omega)]
    exact hl
  · rw [hp, hwd_eq_height (isConnectedSkew_rotate hH) (by omega) (by rw [span_rotate]; omega),
      SkewRibbonPeriod.height_rotate_at hH,
      show (span H : ℤ) - 1 - (η.period - 1) = (span H : ℤ) - η.period by omega,
      ← hwd_eq_height hH (by omega) (by omega),
      ← labels_eq_word_height hH (by omega) (by omega)]
    exact hr

set_option maxHeartbeats 1200000 in
-- The two directed native windows and both retained-square comparisons elaborate here.
/-- Original whole equality gives the paired product on the two complete retained
squares. The source native coframes are read from the actual one-row probe. -/
theorem pure_cell_original_retained_product {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC2 : 2 ≤ span C)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C)) :
    TruncEq η.period.toNat
      (cellCoframeBeforeCut H η.period.toNat * cellCoframeBeforeCut (rotate H) η.period.toNat)
      (cellPhysicalCoframe η.E * cellPhysicalCoframe (rotate η.E)) := by
  let p := η.period.toNat
  have hp : 0 < p := by dsimp [p]; omega
  obtain ⟨hpH, hl, hr⟩ := pure_cell_original_end_heights hη hq hC hC2 hH hwhole
  have hcH : HasPhysicalSquareCutBefore H p := nativeCut_of_hwd_pred hH hp hpH hl
  have hcHr : HasPhysicalSquareCutBefore (rotate H) p :=
    nativeCut_of_hwd_pred (isConnectedSkew_rotate hH) hp (by rwa [span_rotate]) hr
  have hF := hη.isConnectedSkew_compose hC
  have hspan := span_eq_of_cellSchur_eq hH hF hwhole
  have hrowE : η.compose (rowCells 0 (1 : ℤ)) = η.E := one_row_probe_cell η
  have hRow : IsConnectedSkew (rowCells 0 (1 : ℤ)) := isConnectedSkew_rowCells (by norm_num)
  have hfirst : ∀ i < p, (cellPhysicalCoframe (η.compose C)).coeff i =
      (cellPhysicalCoframe η.E).coeff i := by
    intro i hi
    exact (marked_compose_first_coframe_window hη hq hC hRow hi).trans
      (congrArg (fun D => (cellPhysicalCoframe D).coeff i) hrowE)
  have hlast : ∀ i < p, (cellPhysicalCoframe (rotate (η.compose C))).coeff i =
      (cellPhysicalCoframe (rotate η.E)).coeff i := by
    intro i hi
    exact (marked_compose_last_coframe_window hη hq hC hRow hi).trans
      (congrArg (fun D => (cellPhysicalCoframe (rotate D)).coeff i) hrowE)
  have hrH : TruncEq p (cellPhysicalCoframe H) (cellCoframeBeforeCut H p) :=
    fun i hi => physical_coframe_coeff_eq_before_cut (profileBetaDiagram_connected _) hcH hi
  have hlH : TruncEq p (cellPhysicalCoframe (rotate H)) (cellCoframeBeforeCut (rotate H) p) :=
    fun i hi => physical_coframe_coeff_eq_before_cut (profileBetaDiagram_connected _) hcHr hi
  refine (TruncEq.mul hrH hlH).symm.trans ?_
  refine TruncEq.trans ?_ (TruncEq.mul hfirst hlast)
  intro i hi
  simpa only [mul_comm] using original_paired_coframe_product_before_cut hF hH hwhole.symm
    (L := p) (by omega) i hi

/-- The nonempty ordered list contains all selected actual determinants, with no
noncell premise. Its diagonal bordered responses are flat by the exact chain. -/
theorem pure_cell_chain_context {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C H Z : Diagram} (hC : IsConnectedSkew C) (hC2 : 2 ≤ C.card)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    (hZ : Z ∈ edgeComponents (interior C)) (hZcard : Z.card = 1) :
    ∃ L : List (ℕ × ℕ), L ≠ [] ∧ ChainCtx η Z (cellProfile H).2 (span C + 1) (span C) L := by
  have hZc := isConnectedSkew_component (CornerGluing.IsSkew.interior hC.1) hZ
  have hZspan : span Z = 1 := by
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hZcard
    simp [span, contents]
  have hCspan := two_le_span_of_two_le_card hC hC2
  obtain ⟨L, hb, hd, ho, hn, hz, hc, hf⟩ :=
    chain_links_flat_all hη hC hC2 hH hwhole hZ (J := span C + 1) le_rfl
  obtain ⟨hl, hr⟩ := whole_parent_cuts' hη hq hC hCspan hH hwhole
  have htop : (cellProfile H).2.xi 0 = ((span C * η.period.toNat + η.width : ℕ) : ℤ) := by
    rw [← span_eq_xi_zero hH, span_eq_of_cellSchur_eq hH (hη.isConnectedSkew_compose hC) hwhole,
      MarkedInner.span_compose hC hη]
    push_cast
    rw [Int.toNat_of_nonneg hη.period_pos.le]
  refine ⟨L, hn, ?_⟩
  exact {
    legal := hη
    period2 := hq
    conn := hZc
    occ := cell_occurrence_data hη hq hZc hZspan
    cut1 := hl
    cut2 := hr
    top := htop
    topJ := by omega
    topK := by omega
    blocks := hb
    disj := hd
    ord := ho
    div := hz
    comp := hc
    flat := hf }

private theorem chain_common_windows {η : MarkedInner} {Z : Diagram} {n : ℕ}
    {P : Profile n} {J K : ℕ} {L : List (ℕ × ℕ)}
    (c : ChainCtx η Z P J K L) (hne : L ≠ []) :
    ∀ x ∈ L, occLow P x η.period.toNat = lowW P η.period.toNat ∧
      occUp P x η.period.toNat = upW P η.period.toNat := by
  let p := η.period.toNat
  let d : ℕ × ℕ := (0, 0)
  let e := L.length
  let Vp := fun i : ℕ => occUp P (L.getD i d) p
  let Vm := fun i : ℕ => occLow P (L.getD i d) p
  have he : 0 < e := List.length_pos_iff.mpr hne
  have hmem (i : ℕ) (hi : i < e) : L.getD i d ∈ L := List.getD_mem_of_lt L d hi
  have hRow := rowProbeCapIndep c.legal c.period2
  obtain ⟨_, _, hLd, hUd, hL0, hU0⟩ := parent_win c
  have hprops i hi := occ_props c (hmem i hi)
  have hfirst : TruncEq p (upW P p * Vm 0) (rowCapProd η (span Z)) := by
    obtain ⟨y, tail, hy⟩ := List.exists_cons_of_ne_nil hne
    have h0 : L.getD 0 d = y := by rw [hy]; rfl
    simpa only [Vm, h0] using first_link c hRow hy
  have hinterior (i : ℕ) (hi : i + 1 < e) :
      TruncEq p (Vp i * Vm (i + 1)) (rowCapProd η (span Z)) :=
    mid_link c hRow (split_mid L hi d)
  have hlast : TruncEq p (Vp (e - 1) * lowW P p) (rowCapProd η (span Z)) := by
    obtain ⟨pre, y, hy⟩ := (List.eq_nil_or_concat' L).resolve_left hne
    have hy' : L.getD (e - 1) d = y := by
      have hlen : e = pre.length + 1 := by simp [e, hy]
      have hi : e - 1 < (pre ++ [y]).length := by
        rw [hlen, List.length_append, List.length_singleton]
        omega
      rw [hy, List.getD_eq_getElem _ _ hi]
      simp [hlen]
    simpa only [Vp, hy'] using last_link c hRow hy
  obtain ⟨hup, hlo, hall⟩ :=
    window_chain c.q_pos he (Vp := Vp) (Vm := Vm) hU0 hL0
      (fun i hi => (hprops i hi).1) (fun i hi => (hprops i hi).2.1) hUd hLd
      (fun i hi => (hprops i hi).2.2.1) (fun i hi => (hprops i hi).2.2.2.1)
      (fun i hi => (hprops i hi).2.2.2.2) hfirst hinterior hlast
  intro x hx
  obtain ⟨i, hi, hix⟩ := List.exists_getD_eq L d hx
  obtain ⟨hu, hl⟩ := hall i hi
  exact ⟨by simpa only [Vm, hix] using hl.trans hlo.symm,
    by simpa only [Vp, hix] using hu.trans hup.symm⟩

/-- A strict first difference for coequal diagrams is strictly below the midpoint.
Since the cell span is less than two periods, the synchronized first period
therefore fixes the entire normalized profile. -/
theorem pure_cell_profile_eq_of_directed_prefix {Y Y' : Diagram}
    (hY : IsConnectedSkew Y) (hY' : IsConnectedSkew Y') (hwhole : cellSchur Y = cellSchur Y')
    {p : ℕ} (hspan : span Y < 2 * p)
    (h : TruncEq p (cellPhysicalCoframe Y) (cellPhysicalCoframe Y')) :
    cellProfile Y = cellProfile Y' := by
  by_contra hn
  obtain ⟨i, _, hi, _, hne, _⟩ := cell_strict_half_of_cellSchur_eq hY hY' hwhole hn
  exact hne (h i (by omega))

section ActualOccurrences

open SkewCornerDescent.Matrix

private theorem selected_block_fiber {n : ℕ} (P : Profile n) {s e : Fin n}
    (hb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e) (j : Fin n) :
    let Q := toCornerProfile P
    interiorBlock Q j = interiorBlock Q s ↔ s ≤ j ∧ j ≤ e := by
  let Q := toCornerProfile P
  have mkCut (k : Fin n) (hk : 0 < k.val)
      (hs : SeparatedAt (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) k.val) :
      k ∈ interiorCuts Q := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, ?_⟩
    exact hs k (previousIndex k) (by change k.val - 1 < k.val; omega) le_rfl
  change interiorBlock Q j = interiorBlock Q s ↔ _
  constructor
  · intro heq
    constructor
    · by_contra! h
      have hh := mkCut s (by have := Fin.lt_def.mp h; omega) hb.top
      exact (interiorBlock_lt_of_cut Q hh h le_rfl).ne heq
    · by_contra! h
      let k : Fin n := ⟨e.val + 1, by have := Fin.lt_def.mp h; omega⟩
      have hk : k ∈ interiorCuts Q := mkCut k (by simp [k]) hb.bot
      have hs : s < k := by have := hb.le; change s.val < e.val + 1; omega
      have hj : k ≤ j := by have := Fin.lt_def.mp h; change e.val + 1 ≤ j.val; omega
      exact (interiorBlock_lt_of_cut Q hk hs hj).ne heq.symm
  · rintro ⟨hs, he⟩
    by_contra hne
    have hlt : interiorBlock Q s < interiorBlock Q j :=
      lt_of_le_of_ne (interiorBlock_mono Q hs) (Ne.symm hne)
    obtain ⟨k, hk, hsk, hkj⟩ := exists_interiorCut_of_block_lt Q j s hlt
    have hsk' := Fin.lt_def.mp hsk
    have hke : k.val ≤ e.val := Fin.le_def.mp (hkj.trans he)
    have hi := k.isLt
    have hL := hb.linked (k.val - 1) (by omega) (by omega) (by omega)
    have hidx : (⟨k.val - 1 + 1, by omega⟩ : Fin n) = k := Fin.ext (by simp; omega)
    have hn := (Finset.mem_filter.mp hk).2.2
    change P.xi k.succ < P.zeta (previousIndex k).castSucc at hn
    change P.zeta (previousIndex k).castSucc ≤
      P.xi (⟨k.val - 1 + 1, by omega⟩ : Fin n).succ at hL
    rw [hidx] at hL
    exact hn.not_ge hL

private theorem actual_selected_profile {H : Diagram} (hH : IsConnectedSkew H)
    {s e : Fin (cellProfile H).1}
    (hb : IsBlock ((cellProfile H).2.xi ∘ Fin.succ) ((cellProfile H).2.zeta ∘ Fin.castSucc) s e)
    {A : Lambda} (hA : Prime A)
    (hdiv : A ∣ Chain.win (jtFun (cellProfile H).2) (s + 1) s (e - s + 1))
    (G : Profile (e.val - s.val))
    (hx : ∀ i : Fin (e.val - s.val + 1),
      G.xi i = xN (cellProfile H).2 (s.val + 1 + i.val) - zN (cellProfile H).2 e)
    (hy : ∀ i : Fin (e.val - s.val + 1),
      G.zeta i = zN (cellProfile H).2 (s.val + i.val) - zN (cellProfile H).2 e) :
    ∃ Y ∈ edgeComponents (interior H), ∃ v : ℤ × ℤ,
      Y = translate v G.cells ∧ minContent Y - minContent H = zN (cellProfile H).2 e := by
  classical
  let P := (cellProfile H).2
  let Q := toCornerProfile P
  have hfiber (j : Fin (cellProfile H).1) :
      interiorBlock Q j = interiorBlock Q s ↔ s ≤ j ∧ j ≤ e :=
    selected_block_fiber P hb j
  have hse := hb.le
  have hz := block_last_lt P hb hA hdiv
  have he : P.zeta e.castSucc < P.xi e.succ := by
    rw [zN_eq_zeta P (a := e.val) (by omega), xN_eq_xi P (a := e.val + 1) (by omega)] at hz
    exact hz
  have hs : Q.zeta s.castSucc < Q.xi s.succ :=
    interior_block_row_nonempty Q (show Q.zeta e.castSucc < Q.xi e.succ from he)
      ((hfiber e).mpr ⟨by exact hse, le_rfl⟩).symm
  let b : ℤ := P.zeta e.castSucc
  let t : ℤ × ℤ := (s.val, b + s.val)
  have hflags (i : Fin (e.val - s.val + 1)) (j : Fin (cellProfile H).1)
      (hij : j.val = s.val + i.val) :
      G.xi i = Q.xi j.succ - b ∧ G.zeta i = Q.zeta j.castSucc - b := by
    have hxj : (⟨s.val + 1 + i.val, by omega⟩ : Fin ((cellProfile H).1 + 1)) = j.succ :=
      Fin.ext (by simp; omega)
    have hyj : (⟨s.val + i.val, by omega⟩ : Fin ((cellProfile H).1 + 1)) = j.castSucc :=
      Fin.ext (by simp; omega)
    have hze : zN P e = b := zN_eq_zeta P (by omega)
    constructor
    · rw [hx i, xN_eq_xi P (a := s.val + 1 + i.val) (by omega), hxj, hze]
      rfl
    · rw [hy i, zN_eq_zeta P (a := s.val + i.val) (by omega), hyj, hze]
      rfl
  have hgeom : translate t G.cells = interiorBlockCells Q s := by
    ext ⟨a, c⟩
    rw [mem_translate, show (a, c) - t = (a - s.val, c - (b + s.val)) by rfl,
      Profile.mem_cells, mem_interiorBlockCells Q s]
    constructor
    · rintro ⟨i, hi, hl, hu⟩
      let j : Fin (cellProfile H).1 := ⟨s.val + i.val, by have := i.isLt; omega⟩
      obtain ⟨hxi, hizi⟩ := hflags i j rfl
      rw [hxi] at hu
      rw [hizi] at hl
      refine ⟨j, (hfiber j).mpr ⟨by change s.val ≤ s.val + i.val; omega,
        by change s.val + i.val ≤ e.val; have := i.isLt; omega⟩, ?_, ?_, ?_⟩
      · change (i.val : ℤ) = a - s.val at hi
        change ((s.val + i.val : ℕ) : ℤ) = a
        omega
      · change Q.zeta j.castSucc - b + (i.val : ℤ) ≤ c - (b + s.val) at hl
        change Q.zeta j.castSucc + ((s.val + i.val : ℕ) : ℤ) ≤ c
        omega
      · change c - (b + s.val) < Q.xi j.succ - b + (i.val : ℤ) at hu
        change c < Q.xi j.succ + ((s.val + i.val : ℕ) : ℤ)
        omega
    · rintro ⟨j, hj, hra, hl, hu⟩
      obtain ⟨hjs, hje⟩ := (hfiber j).mp hj
      have hjs' := Fin.le_def.mp hjs
      have hje' := Fin.le_def.mp hje
      let i : Fin (e.val - s.val + 1) := ⟨j.val - s.val, by omega⟩
      have hij : j.val = s.val + i.val := by simp [i]; omega
      obtain ⟨hxi, hizi⟩ := hflags i j hij
      refine ⟨i, ?_, ?_, ?_⟩
      · change (j.val : ℤ) = a at hra
        omega
      · rw [hizi]
        change Q.zeta j.castSucc + (j.val : ℤ) ≤ c at hl
        omega
      · rw [hxi]
        change c < Q.xi j.succ + (j.val : ℤ) at hu
        omega
  obtain ⟨v, hv⟩ := hH.exists_translate_cells
  let Y := translate v (interiorBlockCells Q s)
  have hY : Y = translate (v + t) G.cells := by
    change translate v (interiorBlockCells Q s) = _
    rw [← hgeom, SkewGluing.translate_translate]
  refine ⟨Y, ?_, v + t, hY, ?_⟩
  · have hIH : interior H = translate v (CornerGluing.diagramInterior Q.cells) :=
      (congrArg SkewRibbonPeriod.interior hv).trans (CornerGluing.interior_translate P.cells v)
    rw [hIH, SkewGluing.edgeComponents_translate]
    exact Finset.mem_image_of_mem _ (interiorBlockCells_mem_components Q s hs)
  · have hHmin : minContent H = content v := by
      rw [hv, minContent_translate P.cells_nonempty, SkewRibbonPeriod.minContent_cells, zero_add]
    have hbc : content t = b := by
      change b + (s.val : ℤ) - s.val = b
      ring
    rw [hY, minContent_translate G.cells_nonempty, SkewRibbonPeriod.minContent_cells, zero_add,
      hHmin, content_add, hbc]
    have hb' : zN P e = b := zN_eq_zeta P (by omega)
    change content v + b - content v = zN P e
    omega

end ActualOccurrences

/-- The actual block at the given ordered index. Its normalized flags are the
parent's original proper flags translated by the original least column. -/
def ActualCellRecord (H : Diagram) (x : ℕ × ℕ) (Y : Diagram) : Prop :=
  let P := (cellProfile H).2
  Y ∈ edgeComponents (interior H) ∧
    ∃ (s e : Fin (cellProfile H).1) (G : Profile (e.val - s.val)) (v : ℤ × ℤ),
      IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e ∧
      x = (s.val + 1, e.val - s.val + 1) ∧ Y = translate v G.cells ∧
      minContent Y - minContent H = zN P e ∧
      (∀ i : Fin (e.val - s.val + 1),
        G.xi i = xN P (s.val + 1 + i.val) - zN P e) ∧
      (∀ i : Fin (e.val - s.val + 1),
        G.zeta i = zN P (s.val + i.val) - zN P e)

private theorem realized_cell_record {η : MarkedInner} {H Z : Diagram}
    (hH : IsConnectedSkew H) {J K : ℕ} {L : List (ℕ × ℕ)}
    (c : ChainCtx η Z (cellProfile H).2 J K L) {x : ℕ × ℕ} (hx : x ∈ L) :
    ∃ Y : Diagram, ActualCellRecord H x Y ∧ cellSchur Y = cellSchur (η.compose Z) ∧
      TruncEq η.period.toNat (cellPhysicalCoframe Y) (occLow (cellProfile H).2 x η.period.toNat) ∧
      TruncEq η.period.toNat (cellPhysicalCoframe (rotate Y))
        (occUp (cellProfile H).2 x η.period.toNat) := by
  let P := (cellProfile H).2
  obtain ⟨s, e, hb, G, he, hgX, hgY, hd, hgl, hgu, _, _⟩ := occ_profile c hx
  obtain ⟨G', hGs, hx', hy'⟩ := block_data P hb
    (c.legal.isConnectedSkew_compose c.conn) hd
  have hG : G = G' := Profile.eq_of_beta_eq
    (funext fun i => (hgX i).trans (hx' i).symm)
    (funext fun i => (hgY i).trans (hy' i).symm)
  obtain ⟨Y, hYm, v, hYv, hYlo⟩ := actual_selected_profile hH hb c.prime hd G hgX hgY
  have hYc := isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hYm
  have hYp : cellProfile Y = ⟨e.val - s.val, G⟩ := by
    rw [hYv, cellProfile_translate_cells]
  refine ⟨Y, ⟨hYm, s, e, G, v, hb, he, hYv, hYlo, hgX, hgY⟩, ?_, ?_, ?_⟩
  · rwa [hYv, cellSchur_translate, cellSchur_cells, hG]
  · rwa [← lowC_eq_cell, hYp]
  · rwa [← upC_eq_cell hYc, hYp]

set_option maxHeartbeats 1600000 in
-- Both normalized component coframes use dependent original profile indices.
/-- The actual selected occurrences have one literal normalized profile and agree
with both of the unchanged original mate's retained square coframes through one
period (`a22half:pure-synchronization`). The only seed is a source interior cell. -/
theorem pure_cell_synchronization {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C H Z : Diagram} (hC : IsConnectedSkew C) (hC2 : 2 ≤ C.card)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    (hZ : Z ∈ edgeComponents (interior C)) (hZcard : Z.card = 1) :
    let p := η.period.toNat
    ∃ (L : List (ℕ × ℕ)) (Y : Diagram),
      L ≠ [] ∧ ChainCtx η Z (cellProfile H).2 (span C + 1) (span C) L ∧
      Y ∈ edgeComponents (interior H) ∧ cellSchur Y = cellSchur η.E ∧
      span Y = p + η.width ∧
      TruncEq p (cellPhysicalCoframe Y) (cellCoframeBeforeCut H p) ∧
      TruncEq p (cellPhysicalCoframe (rotate Y)) (cellCoframeBeforeCut (rotate H) p) ∧
      (∀ x ∈ L, ∃ W : Diagram, ActualCellRecord H x W ∧ cellProfile W = cellProfile Y) ∧
      TruncEq p (cellCoframeBeforeCut H p * cellCoframeBeforeCut (rotate H) p)
        (cellPhysicalCoframe η.E * cellPhysicalCoframe (rotate η.E)) := by
  intro p
  obtain ⟨L, hn, c⟩ := pure_cell_chain_context hη hq hC hC2 hH hwhole hZ hZcard
  have hZspan : span Z = 1 := by
    obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hZcard
    simp [span, contents]
  have hsZ := cell_source_whole (η := η) c.conn hZspan
  have ⟨hPlo, hPup, _, _, _, _⟩ := parent_win c
  have hpHc := two_le_span_of_two_le_card hC hC2
  obtain ⟨hpH, hl, hr⟩ := pure_cell_original_end_heights hη hq hC hpHc hH hwhole
  have hlcut : HasPhysicalSquareCutBefore H p := nativeCut_of_hwd_pred hH c.q_pos hpH hl
  have hrcut : HasPhysicalSquareCutBefore (rotate H) p :=
    nativeCut_of_hwd_pred (isConnectedSkew_rotate hH) c.q_pos (by rwa [span_rotate]) hr
  have hPl : TruncEq p (cellPhysicalCoframe H) (lowW (cellProfile H).2 p) := by
    rwa [lowC_eq_cell] at hPlo
  have hPr : TruncEq p (cellPhysicalCoframe (rotate H)) (upW (cellProfile H).2 p) := by
    rwa [upC_eq_cell hH] at hPup
  have hRl : TruncEq p (cellPhysicalCoframe H) (cellCoframeBeforeCut H p) :=
    fun k hk => physical_coframe_coeff_eq_before_cut (profileBetaDiagram_connected _) hlcut hk
  have hRr : TruncEq p (cellPhysicalCoframe (rotate H)) (cellCoframeBeforeCut (rotate H) p) :=
    fun k hk => physical_coframe_coeff_eq_before_cut (profileBetaDiagram_connected _) hrcut hk
  have witness (x : ℕ × ℕ) (hx : x ∈ L) :
      ∃ W : Diagram, ActualCellRecord H x W ∧ cellSchur W = cellSchur η.E ∧
        TruncEq p (cellPhysicalCoframe W) (cellCoframeBeforeCut H p) ∧
        TruncEq p (cellPhysicalCoframe (rotate W)) (cellCoframeBeforeCut (rotate H) p) := by
    obtain ⟨W, hW, hWs, hWl, hWr⟩ := realized_cell_record hH c hx
    have ⟨hxl, hxr⟩ := chain_common_windows c hn x hx
    rw [hxl] at hWl
    rw [hxr] at hWr
    exact ⟨W, hW, hWs.trans hsZ, hWl.trans (hPl.symm.trans hRl), hWr.trans (hPr.symm.trans hRr)⟩
  obtain ⟨x, l, hList⟩ := List.exists_cons_of_ne_nil hn
  have hx : x ∈ L := by rw [hList]; exact List.mem_cons_self
  obtain ⟨Y, hY, hYs, hYl, hYr⟩ := witness x hx
  have hYc := isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hY.1
  have hYsp := span_eq_of_cellSchur_eq hYc hη.1.1 hYs
  have hEspan := hη.1.span_eq
  have hp := c.period_cast
  have hw := hη.2.2.1.2
  have hYspan : span Y = p + η.width := by omega
  have hhalf : span Y < 2 * p := by
    change (η.width : ℤ) < η.period at hw
    omega
  refine ⟨L, Y, hn, c, hY.1, hYs, hYspan, hYl, hYr, ?_,
    pure_cell_original_retained_product hη hq hC hpHc hH hwhole⟩
  intro i hi
  obtain ⟨W, hW, hWs, hWl, _⟩ := witness i hi
  have hWc := isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hW.1
  exact ⟨W, hW, (pure_cell_profile_eq_of_directed_prefix hYc hWc
    (hYs.trans hWs.symm) hhalf (hYl.trans hWl.symm)).symm⟩

/-- In the discrete source, the selected whole is exactly the entire high
inventory of the unchanged mate, not just one factor supported by the product. -/
theorem pure_cell_high_whole_iff {η : MarkedInner} (hη : η.IsLegal)
    {C H Y : Diagram} (hC : IsConnectedSkew C) (hC2 : 2 ≤ C.card)
    (hd : SkewAreaInduction.HasDiscreteInterior C)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    (hY : Y ∈ edgeComponents (interior H)) :
    η.period.toNat ≤ span Y ↔ cellSchur Y = cellSchur η.E := by
  have hI := CornerGluing.IsSkew.interior hH.1
  have hcY := isConnectedSkew_component hI hY
  have hcF := hη.isConnectedSkew_compose hC
  have hper := Int.toNat_of_nonneg hη.period_pos.le
  constructor
  · intro hh
    let hη' := toCornerMark_isLegal hη
    have hspan : (toCornerMark η).period ≤
        (SkewCornerDescent.Matrix.polynomialSpan (CornerGluing.cellSchur Y hcY.1) : ℤ) := by
      rw [CornerGluing.polynomialSpan_cellSchur hcY, toCornerMark_period, ← hper]
      exact_mod_cast hh
    have hdiv := component_dvd_cellSchur hI hY
    rw [cellSchur_eq_corner hcY, cellSchur_eq_corner_skew hI,
      interiorSchur_eq_of_cellSchur_eq hH hcF hwhole] at hdiv
    have hdiv' : CornerGluing.cellSchur Y hcY.1 ∣
        CornerGluing.cellSchur (CornerGluing.diagramInterior ((toCornerMark η).compose C))
          (hη'.connected_compose hC).1.interior := by
      simpa only [toCornerMark_compose] using hdiv
    have hprime : Irreducible (CornerGluing.cellSchur Y hcY.1) := by
      rw [← cellSchur_eq_corner hcY]
      exact irreducible_cellSchur_connected hcY
    obtain ⟨Z, hZ⟩ := (hη'.highSpan_factor_iff hC hC2 hprime hspan).mp hdiv'
    have hZmem : Z.val ∈ edgeComponents (interior C) := Z.property
    have hZc := isConnectedSkew_component (CornerGluing.IsSkew.interior hC.1) hZmem
    have hZcard := (hasDiscreteInterior_iff_singleton_components C).mp hd Z.val hZmem
    have hZspan : span Z.val = 1 := by
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hZcard
      simp [hz, span, contents]
    have hass : Associated (CornerGluing.cellSchur Y hcY.1)
        (CornerGluing.cellSchur (η.compose Z.val) (hη.isConnectedSkew_compose hZc).1) := by
      simpa only [toCornerMark_compose] using hZ
    calc
      cellSchur Y = cellSchur (η.compose Z.val) := by
        rw [cellSchur_eq_corner hcY, cellSchur_eq_corner (hη.isConnectedSkew_compose hZc)]
        exact CornerGluing.cellSchur_eq_of_associated _ _ hass
      _ = cellSchur η.E := cell_source_whole hZc hZspan
  · intro he
    have hspan := span_eq_of_cellSchur_eq hcY hη.1.1 he
    have hE := hη.1.span_eq
    have hw : (0 : ℤ) ≤ η.width := by positivity
    omega

section CompleteInventory

open SkewCornerDescent.Matrix

private theorem geom_block_isBlock {n : ℕ} (P : Profile n) (i : Fin n) :
    let Q := toCornerProfile P
    IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)
      (interiorBlockFirst Q i) (interiorBlockLast Q i) := by
  let Q := toCornerProfile P
  let s := interiorBlockFirst Q i
  let e := interiorBlockLast Q i
  have hs := (mem_interiorBlockFiber Q i s).mp (interiorBlockFirst_mem Q i)
  have he := (mem_interiorBlockFiber Q i e).mp (interiorBlockLast_mem Q i)
  refine ⟨Fin.le_def.mp (interiorBlockFirst_le_last Q i), ?_, ?_, ?_⟩
  · intro k j hj hk
    have h1 : interiorBlock Q j < interiorBlock Q i := by
      have hjs : j < s := Fin.lt_def.mpr hj
      apply lt_of_le_of_ne (by simpa only [hs] using interiorBlock_mono Q hjs.le)
      intro hh
      exact (not_le_of_gt hjs)
        ((mem_interiorBlockFiber_iff Q i j).mp ((mem_interiorBlockFiber Q i j).mpr hh)).1
    have h2 : interiorBlock Q i ≤ interiorBlock Q k := by
      simpa only [hs] using interiorBlock_mono Q (Fin.le_def.mpr hk : s ≤ k)
    exact block_row_lt_earlier_col Q (h1.trans_le h2)
  · intro k j hj hk
    change j.val < e.val + 1 at hj
    change e.val + 1 ≤ k.val at hk
    have hj' : j ≤ e := Fin.le_def.mpr (by omega)
    have h1 : interiorBlock Q j ≤ interiorBlock Q i := by
      simpa only [he] using interiorBlock_mono Q hj'
    have h2 : interiorBlock Q i < interiorBlock Q k := by
      have hek : e < k := Fin.lt_def.mpr (by omega)
      apply lt_of_le_of_ne (by simpa only [he] using interiorBlock_mono Q hek.le)
      intro hh
      exact (not_le_of_gt hek)
        ((mem_interiorBlockFiber_iff Q i k).mp ((mem_interiorBlockFiber Q i k).mpr hh.symm)).2
    exact block_row_lt_earlier_col Q (h1.trans_lt h2)
  · intro k hk hsk hke
    change s.val ≤ k at hsk
    change k < e.val at hke
    let j₀ : Fin n := ⟨k, by omega⟩
    let j₁ : Fin n := ⟨k + 1, hk⟩
    have hj₀ : interiorBlock Q j₀ = interiorBlock Q i :=
      (mem_interiorBlockFiber Q i j₀).mp
        ((mem_interiorBlockFiber_iff Q i j₀).mpr
          ⟨Fin.le_def.mpr hsk, Fin.le_def.mpr hke.le⟩)
    have hj₁ : interiorBlock Q j₁ = interiorBlock Q i :=
      (mem_interiorBlockFiber Q i j₁).mp
        ((mem_interiorBlockFiber_iff Q i j₁).mpr
          ⟨Fin.le_def.mpr (show s.val ≤ k + 1 by omega),
           Fin.le_def.mpr (show k + 1 ≤ e.val by omega)⟩)
    exact interior_block_adjacent_overlap Q rfl (hj₁.trans hj₀.symm)

private theorem geom_block_whole {n : ℕ} (P : Profile n) (i : Fin n)
    (hi : P.zeta i.castSucc < P.xi i.succ) :
    let Q := toCornerProfile P
    let s := interiorBlockFirst Q i
    let e := interiorBlockLast Q i
    Chain.win (jtFun P) (s.val + 1) s.val (e.val - s.val + 1) =
      cellSchur (interiorBlockCells Q i) := by
  let Q := toCornerProfile P
  let s := interiorBlockFirst Q i
  let e := interiorBlockLast Q i
  have hQc := interiorBlockCells_connected Q i hi
  change Chain.win (jtFun P) (s.val + 1) s.val (e.val - s.val + 1) =
    cellSchur (interiorBlockCells Q i)
  rw [cellSchur_eq_corner hQc, interiorBlockCells_schur Q i hi]
  unfold Chain.win CornerGluing.jtMatrix
  apply congrArg Matrix.det
  apply Matrix.ext
  intro a b
  change Fin (interiorBlockLength Q i + 1) at a b
  let u := interiorSliceIndex s.val (interiorBlockLength Q i) (interiorBlock_interval_bound Q i)
  change jtFun P (s.val + 1 + a.val) (s.val + b.val) =
    CornerGluing.hh (Q.xi (u a).succ - Q.zeta (u b).castSucc)
  have hae : a.val < e.val - s.val + 1 := a.isLt
  have hbe : b.val < e.val - s.val + 1 := b.isLt
  have hse := Fin.le_def.mp (interiorBlockFirst_le_last Q i)
  have he := e.isLt
  rw [jtFun_eq_xN P (by omega) (by omega),
    xN_eq_xi P (a := s.val + 1 + a.val) (by omega),
    zN_eq_zeta P (a := s.val + b.val) (by omega)]
  have xa : (⟨s.val + 1 + a.val, by omega⟩ : Fin (n + 1)) = (u a).succ :=
    Fin.ext (by simp only [u, interiorSliceIndex, Fin.val_succ]; omega)
  have zb : (⟨s.val + b.val, by omega⟩ : Fin (n + 1)) = (u b).castSucc :=
    Fin.ext rfl
  rw [xa, zb] <;> rfl

private theorem actual_component_eq_of_min {H Y W : Diagram} (hH : IsConnectedSkew H)
    (hY : Y ∈ edgeComponents (interior H)) (hW : W ∈ edgeComponents (interior H))
    (heq : minContent Y = minContent W) : Y = W := by
  by_contra hn
  have hI := CornerGluing.IsSkew.interior hH.1
  have hconnY := isConnectedSkew_component hI hY
  have hconnW := isConnectedSkew_component hI hW
  obtain ⟨y, hy, hyc⟩ := Finset.mem_image.mp (minContent_mem hconnY.2.1)
  obtain ⟨w, hw, hwc⟩ := Finset.mem_image.mp (minContent_mem hconnW.2.1)
  rcases Plan.two_le_content_of_components hI hY hW hn hy hw with hh | hh <;> omega

private theorem actual_cell_record_unique {H Y W : Diagram} {x : ℕ × ℕ}
    (hH : IsConnectedSkew H) (hY : ActualCellRecord H x Y) (hW : ActualCellRecord H x W) :
    Y = W := by
  obtain ⟨hYm, s, e, _, _, hb, hs, _, hYm', _, _⟩ := hY
  obtain ⟨hWm, s', e', _, _, hb', hs', _, hWm', _, _⟩ := hW
  have hss : s.val = s'.val := by
    have h := congrArg Prod.fst (hs.symm.trans hs')
    simp only at h
    omega
  have hee : e = e' := Fin.ext (by
    have h := congrArg Prod.snd (hs.symm.trans hs')
    have hle := hb.le
    have hle' := hb'.le
    simp only at h
    omega)
  subst e'
  exact actual_component_eq_of_min hH hYm hWm (by omega)

/-- Each coequal actual interior child has its own record in the complete selected chain. -/
theorem selected_record_complete {η : MarkedInner} {H Z W : Diagram}
    (hH : IsConnectedSkew H) {J K : ℕ} {L : List (ℕ × ℕ)}
    (c : ChainCtx η Z (cellProfile H).2 J K L) (hW : W ∈ edgeComponents (interior H))
    (hWh : cellSchur W = cellSchur (η.compose Z)) :
    ∃ x ∈ L, ActualCellRecord H x W := by
  classical
  let P := (cellProfile H).2
  let Q := toCornerProfile P
  obtain ⟨v, hv⟩ := hH.exists_translate_cells
  have hI : interior H = translate v (CornerGluing.diagramInterior Q.cells) :=
    (congrArg SkewRibbonPeriod.interior hv).trans (CornerGluing.interior_translate P.cells v)
  have hWt := hW
  rw [hI, SkewGluing.edgeComponents_translate] at hWt
  obtain ⟨V, hV, hWv⟩ := Finset.mem_image.mp hWt
  obtain ⟨i, hi, rfl⟩ := (interior_components_eq_blocks Q V).mp hV
  let s := interiorBlockFirst Q i
  let e := interiorBlockLast Q i
  let x := (s.val + 1, e.val - s.val + 1)
  have hb := geom_block_isBlock P i
  have hsW := geom_block_whole P i hi
  change Chain.win (jtFun P) (s.val + 1) s.val (e.val - s.val + 1) =
    cellSchur (interiorBlockCells Q i) at hsW
  rw [← cellSchur_translate v (interiorBlockCells Q i), hWv, hWh] at hsW
  have hd : cellSchur (η.compose Z) ∣ Chain.win (jtFun P) (s.val + 1) s.val (e.val - s.val + 1) :=
    by rw [hsW]
  have hx : x ∈ L := c.comp s e hb hd
  obtain ⟨G, _, hGx, hGy⟩ := block_data P hb (c.legal.isConnectedSkew_compose c.conn) hd
  obtain ⟨U, hU, u, hUv, hUmin⟩ := actual_selected_profile hH hb c.prime hd G hGx hGy
  have hEnd : minContent (interiorBlockCells Q i) = Q.zeta e.castSucc := by
    have he := (mem_interiorBlockFiber Q i e).mp (interiorBlockLast_mem Q i)
    have hne := interior_block_row_nonempty Q hi he
    let z : ℤ × ℤ := (e.val, Q.zeta e.castSucc + e.val)
    have hz : z ∈ interiorBlockCells Q i :=
      (mem_interiorBlockCells Q i _ _).mpr ⟨e, he, rfl, le_rfl, add_lt_add_left hne _⟩
    apply minContent_eq_of
    · have hc := content_mem_contents hz
      change (Q.zeta e.castSucc + (e.val : ℤ) - e.val) ∈ _ at hc
      simpa only [add_sub_cancel_right] using hc
    · intro k hk
      obtain ⟨⟨a, b⟩, hab, hkc⟩ := Finset.mem_image.mp hk
      obtain ⟨j, hj, hra, hlow, _⟩ := (mem_interiorBlockCells Q i a b).mp hab
      have hje := ((mem_interiorBlockFiber_iff Q i j).mp
        ((mem_interiorBlockFiber Q i j).mpr hj)).2
      have hzeta := Q.zeta_strictAnti.antitone (show j.castSucc ≤ e.castSucc from hje)
      change b - a = k at hkc
      omega
  have hWmin : minContent W - minContent H = zN P e := by
    have hVne := (interiorBlockCells_connected Q i hi).2.1
    have hHmin : minContent H = content v := by
      rw [hv, minContent_translate P.cells_nonempty, SkewRibbonPeriod.minContent_cells, zero_add]
    rw [← hWv, minContent_translate hVne, hEnd, hHmin]
    have he' : zN P e = Q.zeta e.castSucc := zN_eq_zeta P (by omega)
    change Q.zeta e.castSucc + content v - content v = zN P e
    omega
  change minContent U - minContent H = zN P e at hUmin
  have hWU := actual_component_eq_of_min hH hW hU (by omega)
  exact ⟨x, hx, hW, s, e, G, u, hb, rfl, hWU.trans hUv, hWmin, hGx, hGy⟩

end CompleteInventory

/-- The nonempty, discrete source supplies a single actual mate child and the two
complete retained cap measurements for every high component of the unchanged mate. -/
theorem pure_cell_synchronization_of_discrete {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC2 : 2 ≤ C.card)
    (hd : SkewAreaInduction.HasDiscreteInterior C) (hne : (interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C)) :
    let p := η.period.toNat
    ∃ Y ∈ edgeComponents (interior H), cellSchur Y = cellSchur η.E ∧ span Y = p + η.width ∧
      hwd H ((p : ℤ) - 1) = 1 ∧ hwd (rotate H) ((p : ℤ) - 1) = 1 ∧
      TruncEq p (cellPhysicalCoframe Y) (cellCoframeBeforeCut H p) ∧
      TruncEq p (cellPhysicalCoframe (rotate Y)) (cellCoframeBeforeCut (rotate H) p) ∧
      (∀ W ∈ edgeComponents (interior H), p ≤ span W → cellProfile W = cellProfile Y) ∧
      TruncEq p (cellCoframeBeforeCut H p * cellCoframeBeforeCut (rotate H) p)
        (cellPhysicalCoframe η.E * cellPhysicalCoframe (rotate η.E)) := by
  classical
  intro p
  obtain ⟨z, hz⟩ := hne
  have hm : z ∈ (edgeComponents (interior C)).biUnion id := by
    rw [biUnion_edgeComponents]
    exact hz
  obtain ⟨Z, hZ, _⟩ := Finset.mem_biUnion.mp hm
  have hZn := (hasDiscreteInterior_iff_singleton_components C).mp hd Z hZ
  obtain ⟨L, Y, _, ctx, hY, hYs, hYspan, hyL, hyR, hall, hprod⟩ :=
    pure_cell_synchronization hη hq hC hC2 hH hwhole hZ hZn
  obtain ⟨_, hcutL, hcutR⟩ :=
    pure_cell_original_end_heights hη hq hC (two_le_span_of_two_le_card hC hC2) hH hwhole
  refine ⟨Y, hY, hYs, hYspan, hcutL, hcutR, hyL, hyR, ?_, hprod⟩
  intro W hW hspan
  have hWs := (pure_cell_high_whole_iff hη hC hC2 hd hH hwhole hW).mp hspan
  have hZspan : span Z = 1 := by
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hZn
    simp [span, contents]
  have hZs := cell_source_whole (η := η) ctx.conn hZspan
  obtain ⟨x, hx, hrecord⟩ := selected_record_complete hH ctx hW (hWs.trans hZs.symm)
  obtain ⟨W', hrecord', hprofile⟩ := hall x hx
  exact (congrArg cellProfile (actual_cell_record_unique hH hrecord hrecord')).trans hprofile

end SkewRestorationBash
