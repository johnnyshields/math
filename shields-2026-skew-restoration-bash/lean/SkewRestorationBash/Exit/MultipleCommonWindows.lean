/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED from SkewRestorationBash/PureCellSynchronization.lean (private
-- `chain_common_windows` and `realized_cell_record`, both general in the child `Z`).
import SkewRestorationBash.Exit.MultipleCellChild
import SkewRestorationBash.Exit.MultiplePhase
import SkewRestorationBash.PureCellSynchronization

/-!
# The common windows of the occurrences of one high prime

For the ordered chain of the occurrences of the prime `s_{η∘Z}` in the mate, every occurrence has
the same first and last `p`-windows as the mate (`a22frame:common-windows`, the cancellation
`g_i = g_H`, `c_i = c_H`), and each occurrence is an actual interior component whose normalized
`p`-caps are those windows.  Nothing here reads the span of `Z`.
-/

open scoped Matrix Polynomial BigOperators

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewRibbonPeriod.Response
open SkewCoframeRigidity.Coframe (coframeOf coframeVecOf properMatrixOf topVecOf colPos)

theorem chain_common_windows' {η : MarkedInner} {Z : Diagram} {n : ℕ}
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


/-- **Cancellation `g_i = g_H`, `c_i = c_H` for the occurrences of any high prime.**  For every
component `Z` of the outer's interior, the ordered chain of the occurrences of `s_{η∘Z}` in the
mate has every occurrence's lower and upper `p`-windows equal to the mate's. -/
theorem prime_chain_common_windows {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C H Z : Diagram} (hC : IsConnectedSkew C) (hC2 : 2 ≤ C.card) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur (η.compose C)) (hZ : Z ∈ edgeComponents (interior C)) :
    ∃ (L : List (ℕ × ℕ)), L ≠ [] ∧
      ChainCtx η Z (cellProfile H).2 (span C + 1) (span C) L ∧
      ∀ x ∈ L, occLow (cellProfile H).2 x η.period.toNat = lowW (cellProfile H).2 η.period.toNat ∧
        occUp (cellProfile H).2 x η.period.toNat = upW (cellProfile H).2 η.period.toNat := by
  obtain ⟨L, hn, ctx⟩ := chain_context_of_component hη hq hC hC2 hH hwhole hZ
  exact ⟨L, hn, ctx, chain_common_windows' ctx hn⟩

theorem lowC_eq_physical' {n : ℕ} (P : Profile n) :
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

theorem lowC_eq_cell' {D : Diagram} :
    lowC (cellProfile D).2 = cellPhysicalCoframe D :=
  lowC_eq_physical' _

theorem upC_eq_cell' {D : Diagram} (hD : IsConnectedSkew D) :
    upC (cellProfile D).2 = cellPhysicalCoframe (rotate D) := by
  rw [upC_eq_lowC_rotate, ← lowC_eq_cell']
  exact (congrArg (fun P : AnyProfile => lowC P.2) (cellProfile_rotate hD)).symm

/-- The normalized `p`-caps of an actual selected child are the occurrence's windows. -/
theorem record_windows {η : MarkedInner} {H Z : Diagram} {J K : ℕ} {L : List (ℕ × ℕ)}
    (hH : IsConnectedSkew H) (c : ChainCtx η Z (cellProfile H).2 J K L) {x : ℕ × ℕ}
    (hx : x ∈ L) {Y : Diagram} (hrec : ActualCellRecord H x Y)
    (hYs : cellSchur Y = cellSchur (η.compose Z)) :
    TruncEq η.period.toNat (cellPhysicalCoframe Y) (occLow (cellProfile H).2 x η.period.toNat) ∧
    TruncEq η.period.toNat (cellPhysicalCoframe (rotate Y))
      (occUp (cellProfile H).2 x η.period.toNat) := by
  obtain ⟨hYm, s, e, G, v, hb, he, hYv, -, hgX, hgY⟩ := hrec
  subst he
  have hYc := isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hYm
  have hGs : G.schur = cellSchur (η.compose Z) := by
    rw [hYv, cellSchur_translate, cellSchur_cells] at hYs
    exact hYs
  have hZc := c.legal.isConnectedSkew_compose c.conn
  have hper := c.period_cast
  have hN : G.xi 0 = ((span Z * η.period.toNat + η.width : ℕ) : ℤ) := by
    have h1 : span G.cells = span (η.compose Z) :=
      span_eq_of_cellSchur_eq G.isConnectedSkew_cells hZc (by rw [cellSchur_cells]; exact hGs)
    have h2 : (span (η.compose Z) : ℤ) = (span Z : ℤ) * η.period + η.widthZ :=
      MarkedInner.span_compose_Z c.legal c.conn
    have h3 : (span G.cells : ℤ) = G.xi 0 := G.span_cells
    push_cast
    rw [← h3, h1, h2, hper]
    rfl
  obtain ⟨hlo, hup⟩ := c.occ.1 _ G hGs
  have hsp := c.span_pos'
  have hq1 : η.period.toNat ≤ span Z * η.period.toNat := Nat.le_mul_of_pos_left _ hsp
  obtain ⟨⟨hl1, -, -⟩, ⟨hu1, -, -⟩⟩ := profile_win_facts G (q := η.period.toNat) c.q_pos
    (by rw [hN]; push_cast; omega) (by rw [hper]; exact hlo) (by rw [hper]; exact hup)
  have hle := hb.le
  have hYp : cellProfile Y = ⟨e.val - s.val, G⟩ := by
    rw [hYv, cellProfile_translate_cells]
  have eL : occLow (cellProfile H).2 ((s : ℕ) + 1, (e : ℕ) - s + 1) η.period.toNat =
      lowW G η.period.toNat := by
    rw [occLow_eq _ hle, blockLowW_eq _ G hgX hgY]
  have eU : occUp (cellProfile H).2 ((s : ℕ) + 1, (e : ℕ) - s + 1) η.period.toNat =
      upW G η.period.toNat := by
    rw [occUp_eq _ hle, blockUpW_eq _ G hgX hgY]
  rw [eL, eU]
  refine ⟨?_, ?_⟩
  · have : cellPhysicalCoframe Y = lowC G := by
      rw [← lowC_eq_cell', hYp]
    rw [this]; exact hl1
  · have hr := upC_eq_cell' hYc
    have : cellPhysicalCoframe (rotate Y) = upC G := by
      rw [← hr, hYp]
    rw [this]; exact hu1

/-- **Step 4 of `a22frame:common-windows`.**  Every high interior component of the mate has its two
normalized `p`-caps equal, modulo `z^p`, to the mate's lower and upper windows: `g_Y = g_H`,
`c_Y = c_H`.  This holds for every span and every repeated occurrence. -/
theorem high_component_caps_eq_mate {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {D H Y : Diagram} (hD : IsConnectedSkew D) (hD2 : 2 ≤ D.card) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur (η.compose D))
    (hY : Y ∈ edgeComponents (interior H)) (hh : η.period.toNat ≤ span Y) :
    TruncEq η.period.toNat (cellPhysicalCoframe Y) (lowW (cellProfile H).2 η.period.toNat) ∧
    TruncEq η.period.toNat (cellPhysicalCoframe (rotate Y))
      (upW (cellProfile H).2 η.period.toNat) := by
  obtain ⟨Z, hZ, hsch, -⟩ := mate_high_component hη hD hD2 hH hwhole hY hh
  obtain ⟨L, -, ctx, hall⟩ := prime_chain_common_windows hη hq hD hD2 hH hwhole hZ
  obtain ⟨x, hx, hrec⟩ := selected_record_complete hH ctx hY hsch
  obtain ⟨h1, h2⟩ := record_windows hH ctx hx hrec hsch
  obtain ⟨e1, e2⟩ := hall x hx
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨h1, h2⟩

end SkewRestorationBash
