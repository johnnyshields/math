/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryBalancedProjection
import SkewRestorationBash.OrdinaryBalancedEnergy

/-!
# The paired adjacent edge of the padded whole at a general stride

The paired padded edge identity between the windows at `j * p` and `j * p + t * p`, with the
driver raw `u = t * p + q`, from the grid cuts of the original chart.  The stride is any `t ≥ 1`
with `j + t ≤ span D`; the terminal window is the padded window ending at the true padded seat.
-/

-- TODO-COPIED: `padded_profile_cut_from_diagram` and the proof of `padded_actual_grid_edge_cuts`
-- in `OrdinaryBalancedProjection.lean`, where they are private and fixed at stride one.

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Polynomial SkewGluing SkewRibbonPeriod.Response
open SkewCoframeRigidity.Coframe (CohField letterOf)

section Padded

variable {n r s : ℕ}
local notation "Top" => ((n + 1 : ℕ) : ℤ)
local notation "Idx" => Fin (n + 1)
local notation "Idx₊" => Fin (n + 1 + 1)
local notation "Mat" => Matrix Idx Idx CohField
local notation "Mat₊" => Matrix Idx₊ Idx₊ CohField

private theorem pse_profile_cut_from_diagram {D : Diagram} (L : ℕ)
    (hD : (cellProfile D).2.xi 0 = Top) (h : HasPhysicalSquareCutBefore D L) :
    HasSquareCutBefore (fun i => (wholeProperRows (cellProfile D).2 hD i).val)
      (fun j => (wholeProperCols (cellProfile D).2 hD j).val) L := by
  let S := (cellProfile D).2
  let B := SkewAreaInduction.profileBetaDiagram S
  have hc : HasSquareCutBefore (SkewCoframeRigidity.Coframe.rowPos B)
      (SkewCoframeRigidity.Coframe.colPos B) L := h
  intro i
  have hr := SkewCoframeRigidity.Coframe.rowPos_cast B i
  have hk := SkewCoframeRigidity.Coframe.colPos_cast B i
  change (SkewCoframeRigidity.Coframe.rowPos B i : ℤ) =
    wholeProperRowFlags S i - S.zeta (Fin.last _) at hr
  change (SkewCoframeRigidity.Coframe.colPos B i : ℤ) =
    wholeProperColFlags S i - S.zeta (Fin.last _) at hk
  rw [S.zeta_last, sub_zero] at hr hk
  have hri : (wholeProperRows S hD i).val = SkewCoframeRigidity.Coframe.rowPos B i := by
    exact_mod_cast (whole_proper_row_int S hD i).trans hr.symm
  have hci : (wholeProperCols S hD i).val = SkewCoframeRigidity.Coframe.colPos B i := by
    exact_mod_cast (whole_proper_col_int S hD i).trans hk.symm
  change (wholeProperRows S hD i).val < L ↔ (wholeProperCols S hD i).val < L
  rw [hri, hci]
  exact hc i

theorem padded_actual_grid_edge_cuts_stride {D : Diagram} (hD : IsConnectedSkew D)
    {M p w j t : ℕ} (hSpan : n + 1 = M * p + w) (ht : 1 ≤ t) (hjt : j + t ≤ M)
    (q : (cellProfile D).2.xi 0 = Top)
    (g : OrdinaryRibbonGridCuts D M p w) (g' : OrdinaryRibbonGridCuts (rotate D) M p w) :
    PaddedEdgeFlagCuts (cellProfile D).2 q (j * p) (j * p + t * p + (w + 1)) (t * p) ∧
    PaddedEdgeFlagCuts (cellProfile D).2.rotate ((profile_rotate_top (cellProfile D).2).trans q)
      (j * p) (j * p + t * p + (w + 1)) (t * p) := by
  let A := (cellProfile D).2
  let q' := (profile_rotate_top A).trans q
  have hcut {k : ℕ} (S : Profile k) (hS : S.xi 0 = Top) :
      HasSquareCutBefore (fun i => (wholeProperRows S hS i).val)
        (fun i => (wholeProperCols S hS i).val) 0 ∧
      HasSquareCutBefore (fun i => (wholeProperRows S hS i).val)
        (fun i => (wholeProperCols S hS i).val) (n + 1 + 1) := by
    constructor
    · intro i
      simp
    · intro i
      exact iff_of_true ((wholeProperRows S hS i).isLt.trans (Nat.lt_succ_self _))
        ((wholeProperCols S hS i).isLt.trans (Nat.lt_succ_self _))
  have hforward (L : ℕ) (h : HasPhysicalSquareCutBefore D L) :=
    pse_profile_cut_from_diagram L q h
  have hback (L : ℕ) (h : HasPhysicalSquareCutBefore (rotate D) L) :
      HasSquareCutBefore (fun i => (wholeProperRows A.rotate q' i).val)
        (fun i => (wholeProperCols A.rotate q' i).val) L := by
    have e := cellProfile_rotate hD
    let B := SkewAreaInduction.profileBetaDiagram A.rotate
    have hB : HasSquareCutBefore (SkewCoframeRigidity.Coframe.rowPos B)
        (SkewCoframeRigidity.Coframe.colPos B) L := by
      let cut (P : Σ k, Profile k) :=
        HasSquareCutBefore (SkewCoframeRigidity.Coframe.rowPos
          (SkewAreaInduction.profileBetaDiagram P.2))
          (SkewCoframeRigidity.Coframe.colPos (SkewAreaInduction.profileBetaDiagram P.2)) L
      change cut (cellProfile (rotate D)) at h
      rw [e] at h
      exact h
    have hr (i : Fin (cellProfile D).1) :
        (wholeProperRows A.rotate q' i).val = SkewCoframeRigidity.Coframe.rowPos B i := by
      have h := SkewCoframeRigidity.Coframe.rowPos_cast B i
      change (SkewCoframeRigidity.Coframe.rowPos B i : ℤ) =
        wholeProperRowFlags A.rotate i - A.rotate.zeta (Fin.last _) at h
      rw [A.rotate.zeta_last, sub_zero] at h
      exact_mod_cast (whole_proper_row_int A.rotate q' i).trans h.symm
    have hc (i : Fin (cellProfile D).1) :
        (wholeProperCols A.rotate q' i).val = SkewCoframeRigidity.Coframe.colPos B i := by
      have h := SkewCoframeRigidity.Coframe.colPos_cast B i
      change (SkewCoframeRigidity.Coframe.colPos B i : ℤ) =
        wholeProperColFlags A.rotate i - A.rotate.zeta (Fin.last _) at h
      rw [A.rotate.zeta_last, sub_zero] at h
      exact_mod_cast (whole_proper_col_int A.rotate q' i).trans h.symm
    intro i
    change (wholeProperRows A.rotate q' i).val < L ↔ (wholeProperCols A.rotate q' i).val < L
    rw [hr, hc]
    exact hB i
  refine ⟨⟨?_, ?_, hforward (t * p) (g.1 t ht (by omega))⟩,
    ⟨?_, ?_, hback (t * p) (g'.1 t ht (by omega))⟩⟩
  · by_cases h : j = 0
    · simpa [h] using (hcut A q).1
    · exact hforward _ (g.1 j (Nat.pos_of_ne_zero h) (by omega))
  · by_cases h : j + t = M
    · have he : j * p + t * p + (w + 1) = n + 1 + 1 := by
        have hmul : j * p + t * p = M * p := by
          simpa only [Nat.add_mul] using congrArg (· * p) h
        rw [hmul, hSpan]
        omega
      rw [he]
      exact (hcut A q).2
    · have hnext := hforward _ (g.2 (j + t) (by omega))
      simpa only [Nat.add_mul, Nat.add_assoc] using hnext
  · by_cases h : j = 0
    · simpa [h] using (hcut A.rotate q').1
    · exact hback _ (g'.1 j (Nat.pos_of_ne_zero h) (by omega))
  · by_cases h : j + t = M
    · have he : j * p + t * p + (w + 1) = n + 1 + 1 := by
        have hmul : j * p + t * p = M * p := by
          simpa only [Nat.add_mul] using congrArg (· * p) h
        rw [hmul, hSpan]
        omega
      rw [he]
      exact (hcut A.rotate q').2
    · have hnext := hback _ (g'.2 (j + t) (by omega))
      simpa only [Nat.add_mul, Nat.add_assoc] using hnext

/-- The paired adjacent edge of the original legal ordinary compiler and its actual connected
mate, at stride `t`. -/
theorem padded_balanced_adjacent_of_ordinary_chart_stride {ω : MarkedInner} {D H : Diagram}
    (hω : ω.IsLegal) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅) (hH : IsConnectedSkew H)
    (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hFTop : (cellProfile (ω.compose D)).2.xi 0 = Top)
    (hHTop : (cellProfile H).2.xi 0 = Top)
    (j t : ℕ) (ht : 1 ≤ t) (hjt : j + t ≤ span D) (u : Idx₊) (q : ℕ)
    (hraw : u.val = t * ω.period.toNat + q)
    (ha : j * ω.period.toNat + (ω.width + 1) ≤ n + 1 + 1)
    (hb : j * ω.period.toNat + t * ω.period.toNat + (ω.width + 1) ≤ n + 1 + 1) :
    let F := (cellProfile (ω.compose D)).2
    let G := (cellProfile H).2
    let edge (Q : Mat₊) :=
      pathEdge (ordinaryStrideShift CohField (ω.width + 1) q)
        (Shields.toeplitzLower
          (fun k => columnCoefficients (Q *ᵥ Pi.single u 1) (t * ω.period.toNat + k)) (ω.width + 1))
        (Q.submatrix (strideWindow ha) (strideWindow ha))
        (Q.submatrix (strideWindow hb) (strideWindow hb))
    edge (paddedWholeCoframeCap G hHTop).normalized +
      edge (paddedWholeCoframeCap G.rotate ((profile_rotate_top G).trans hHTop)).normalized =
    edge (paddedWholeCoframeCap F hFTop).normalized +
      edge (paddedWholeCoframeCap F.rotate ((profile_rotate_top F).trans hFTop)).normalized := by
  let p := ω.period.toNat
  let w := ω.width
  have hFc : IsConnectedSkew (ω.compose D) := hω.isConnectedSkew_compose hD
  obtain ⟨hSpan, cF, cFr⟩ := ordinary_ribbon_source_grid_cuts hω hp hD hI
  have hpZ : (p : ℤ) = ω.period := hω.period_toNat_cast
  have hw : w < p := by
    have h := hω.2.2.1.2
    change (w : ℤ) < ω.period at h
    rw [← hpZ] at h
    exact_mod_cast h
  obtain ⟨cH, cHr⟩ := ordinary_ribbon_mate_grid_cuts hFc hH hWhole hSpan hw cF cFr
  have htop : n + 1 = span D * p + w := by
    have h := (SkewRibbonPeriod.span_eq_xi_zero hFc).trans hFTop
    have h' : span (ω.compose D) = n + 1 := by exact_mod_cast h
    exact h'.symm.trans hSpan
  have hSchur : (cellProfile (ω.compose D)).2.schur = (cellProfile H).2.schur :=
    (cellSchur_of_isConnectedSkew hFc).symm.trans (hWhole.trans (cellSchur_of_isConnectedSkew hH))
  have hu : 0 < u.val := by
    change u.val = t * p + q at hraw
    have : 0 < t * p := Nat.mul_pos ht (by omega)
    omega
  obtain ⟨f, fr⟩ := padded_actual_grid_edge_cuts_stride hFc htop ht hjt hFTop cF cFr
  obtain ⟨h, hr⟩ := padded_actual_grid_edge_cuts_stride hH htop ht hjt hHTop cH cHr
  exact padded_balanced_adjacent_of_original _ _ hFTop hHTop hSchur u hu q hraw ha hb f fr h hr

theorem padded_actual_grid_window_cuts {D : Diagram} (hD : IsConnectedSkew D)
    {M p w j : ℕ} (hSpan : n + 1 = M * p + w) (hj : j ≤ M)
    (q : (cellProfile D).2.xi 0 = Top)
    (g : OrdinaryRibbonGridCuts D M p w) (g' : OrdinaryRibbonGridCuts (rotate D) M p w) :
    (HasSquareCutBefore (fun i => (wholeProperRows (cellProfile D).2 q i).val)
        (fun i => (wholeProperCols (cellProfile D).2 q i).val) (j * p) ∧
      HasSquareCutBefore (fun i => (wholeProperRows (cellProfile D).2 q i).val)
        (fun i => (wholeProperCols (cellProfile D).2 q i).val) (j * p + (w + 1))) ∧
    (HasSquareCutBefore
        (fun i => (wholeProperRows (cellProfile D).2.rotate
          ((profile_rotate_top (cellProfile D).2).trans q) i).val)
        (fun i => (wholeProperCols (cellProfile D).2.rotate
          ((profile_rotate_top (cellProfile D).2).trans q) i).val) (j * p) ∧
      HasSquareCutBefore
        (fun i => (wholeProperRows (cellProfile D).2.rotate
          ((profile_rotate_top (cellProfile D).2).trans q) i).val)
        (fun i => (wholeProperCols (cellProfile D).2.rotate
          ((profile_rotate_top (cellProfile D).2).trans q) i).val) (j * p + (w + 1))) := by
  let A := (cellProfile D).2
  let q' := (profile_rotate_top A).trans q
  have hcut {k : ℕ} (S : Profile k) (hS : S.xi 0 = Top) :
      HasSquareCutBefore (fun i => (wholeProperRows S hS i).val)
        (fun i => (wholeProperCols S hS i).val) 0 ∧
      HasSquareCutBefore (fun i => (wholeProperRows S hS i).val)
        (fun i => (wholeProperCols S hS i).val) (n + 1 + 1) := by
    constructor
    · intro i
      simp
    · intro i
      exact iff_of_true ((wholeProperRows S hS i).isLt.trans (Nat.lt_succ_self _))
        ((wholeProperCols S hS i).isLt.trans (Nat.lt_succ_self _))
  have hforward (L : ℕ) (h : HasPhysicalSquareCutBefore D L) :=
    pse_profile_cut_from_diagram L q h
  have hback (L : ℕ) (h : HasPhysicalSquareCutBefore (rotate D) L) :
      HasSquareCutBefore (fun i => (wholeProperRows A.rotate q' i).val)
        (fun i => (wholeProperCols A.rotate q' i).val) L := by
    have e := cellProfile_rotate hD
    let B := SkewAreaInduction.profileBetaDiagram A.rotate
    have hB : HasSquareCutBefore (SkewCoframeRigidity.Coframe.rowPos B)
        (SkewCoframeRigidity.Coframe.colPos B) L := by
      let cut (P : Σ k, Profile k) :=
        HasSquareCutBefore (SkewCoframeRigidity.Coframe.rowPos
          (SkewAreaInduction.profileBetaDiagram P.2))
          (SkewCoframeRigidity.Coframe.colPos (SkewAreaInduction.profileBetaDiagram P.2)) L
      change cut (cellProfile (rotate D)) at h
      rw [e] at h
      exact h
    have hr (i : Fin (cellProfile D).1) :
        (wholeProperRows A.rotate q' i).val = SkewCoframeRigidity.Coframe.rowPos B i := by
      have h := SkewCoframeRigidity.Coframe.rowPos_cast B i
      change (SkewCoframeRigidity.Coframe.rowPos B i : ℤ) =
        wholeProperRowFlags A.rotate i - A.rotate.zeta (Fin.last _) at h
      rw [A.rotate.zeta_last, sub_zero] at h
      exact_mod_cast (whole_proper_row_int A.rotate q' i).trans h.symm
    have hc (i : Fin (cellProfile D).1) :
        (wholeProperCols A.rotate q' i).val = SkewCoframeRigidity.Coframe.colPos B i := by
      have h := SkewCoframeRigidity.Coframe.colPos_cast B i
      change (SkewCoframeRigidity.Coframe.colPos B i : ℤ) =
        wholeProperColFlags A.rotate i - A.rotate.zeta (Fin.last _) at h
      rw [A.rotate.zeta_last, sub_zero] at h
      exact_mod_cast (whole_proper_col_int A.rotate q' i).trans h.symm
    intro i
    change (wholeProperRows A.rotate q' i).val < L ↔ (wholeProperCols A.rotate q' i).val < L
    rw [hr, hc]
    exact hB i
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · by_cases h : j = 0
    · simpa [h] using (hcut A q).1
    · exact hforward _ (g.1 j (Nat.pos_of_ne_zero h) hj)
  · by_cases h : j = M
    · have he : j * p + (w + 1) = n + 1 + 1 := by
        rw [h, hSpan]; omega
      rw [he]
      exact (hcut A q).2
    · have hnext := hforward _ (g.2 j (by omega))
      simpa only [Nat.add_assoc] using hnext
  · by_cases h : j = 0
    · simpa [h] using (hcut A.rotate q').1
    · exact hback _ (g'.1 j (Nat.pos_of_ne_zero h) hj)
  · by_cases h : j = M
    · have he : j * p + (w + 1) = n + 1 + 1 := by
        rw [h, hSpan]; omega
      rw [he]
      exact (hcut A.rotate q').2
    · have hnext := hback _ (g'.2 j (by omega))
      simpa only [Nat.add_assoc] using hnext

/-- **The same-index square trace of the four padded wholes at a window of the ordinary grid.**
At the window starting at `j * p`, `0 ≤ j ≤ span D` (the terminal padded window included), the
paired same-index self traces at the shift `q ≤ w` of the padded normalized wholes of the mate and
its rotation agree with those of the composed source and its rotation. -/
theorem padded_ordinary_window_self_trace {ω : MarkedInner} {D H : Diagram}
    (hω : ω.IsLegal) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅) (hH : IsConnectedSkew H)
    (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hFTop : (cellProfile (ω.compose D)).2.xi 0 = Top)
    (hHTop : (cellProfile H).2.xi 0 = Top)
    (j : ℕ) (hj : j ≤ span D) (q : ℕ) (hq : q ≤ ω.width)
    (ha : j * ω.period.toNat + (ω.width + 1) ≤ n + 1 + 1) :
    let F := (cellProfile (ω.compose D)).2
    let G := (cellProfile H).2
    let read (Q : Mat₊) := Q.submatrix (strideWindow ha) (strideWindow ha)
    let T := ordinaryStrideShift CohField (ω.width + 1) q
    tracePair T T (read (paddedWholeCoframeCap G hHTop).normalized)
        (read (paddedWholeCoframeCap G hHTop).normalized) +
      tracePair T T (read (paddedWholeCoframeCap G.rotate ((profile_rotate_top G).trans hHTop)).normalized)
        (read (paddedWholeCoframeCap G.rotate ((profile_rotate_top G).trans hHTop)).normalized) =
    tracePair T T (read (paddedWholeCoframeCap F hFTop).normalized)
        (read (paddedWholeCoframeCap F hFTop).normalized) +
      tracePair T T (read (paddedWholeCoframeCap F.rotate ((profile_rotate_top F).trans hFTop)).normalized)
        (read (paddedWholeCoframeCap F.rotate ((profile_rotate_top F).trans hFTop)).normalized) := by
  let p := ω.period.toNat
  let w := ω.width
  have hFc : IsConnectedSkew (ω.compose D) := hω.isConnectedSkew_compose hD
  obtain ⟨hSpan, cF, cFr⟩ := ordinary_ribbon_source_grid_cuts hω hp hD hI
  have hpZ : (p : ℤ) = ω.period := hω.period_toNat_cast
  have hw : w < p := by
    have h := hω.2.2.1.2
    change (w : ℤ) < ω.period at h
    rw [← hpZ] at h
    exact_mod_cast h
  obtain ⟨cH, cHr⟩ := ordinary_ribbon_mate_grid_cuts hFc hH hWhole hSpan hw cF cFr
  have htop : n + 1 = span D * p + w := by
    have h := (SkewRibbonPeriod.span_eq_xi_zero hFc).trans hFTop
    have h' : span (ω.compose D) = n + 1 := by exact_mod_cast h
    exact h'.symm.trans hSpan
  have hSchur : (cellProfile (ω.compose D)).2.schur = (cellProfile H).2.schur :=
    (cellSchur_of_isConnectedSkew hFc).symm.trans (hWhole.trans (cellSchur_of_isConnectedSkew hH))
  obtain ⟨⟨fl, fr'⟩, ⟨rl, rr⟩⟩ := padded_actual_grid_window_cuts hFc htop hj hFTop cF cFr
  obtain ⟨⟨hl, hr'⟩, ⟨hrl, hrr⟩⟩ := padded_actual_grid_window_cuts hH htop hj hHTop cH cHr
  have hs := padded_whole_normalized_pair (cellProfile (ω.compose D)).2 (cellProfile H).2 hFTop
    hHTop hSchur
  have hc : ∀ X ∈ ({paddedWholeCoframeCap (cellProfile H).2 hHTop,
      paddedWholeCoframeCap (cellProfile H).2.rotate
        ((profile_rotate_top (cellProfile H).2).trans hHTop),
      paddedWholeCoframeCap (cellProfile (ω.compose D)).2 hFTop,
      paddedWholeCoframeCap (cellProfile (ω.compose D)).2.rotate
        ((profile_rotate_top (cellProfile (ω.compose D)).2).trans hFTop)} :
        Set (PhysicalCoframeCap (n + 1))),
      ordinarySeatCut X.normalized (j * p) ∧ ordinarySeatCut X.normalized (j * p + (w + 1)) := by
    intro X hX
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · exact ⟨padded_whole_cut _ _ _ hl, padded_whole_cut _ _ _ hr'⟩
    · exact ⟨padded_whole_cut _ _ _ hrl, padded_whole_cut _ _ _ hrr⟩
    · exact ⟨padded_whole_cut _ _ _ fl, padded_whole_cut _ _ _ fr'⟩
    · exact ⟨padded_whole_cut _ _ _ rl, padded_whole_cut _ _ _ rr⟩
  have h := balanced_physical_window_self_trace (w := ω.width)
    (paddedWholeCoframeCap (cellProfile H).2 hHTop)
    (paddedWholeCoframeCap (cellProfile H).2.rotate
      ((profile_rotate_top (cellProfile H).2).trans hHTop))
    (paddedWholeCoframeCap (cellProfile (ω.compose D)).2 hFTop)
    (paddedWholeCoframeCap (cellProfile (ω.compose D)).2.rotate
      ((profile_rotate_top (cellProfile (ω.compose D)).2).trans hFTop)) hs ha hc q hq 0
  simpa only [zero_smul, sub_zero] using h

/-- **The seat cuts of the padded normalized wholes at a window of the grid.**  The window starts at
`j * p` and ends at `j * p + (w + 1)`; `j = M` gives the terminal padded window. -/
theorem padded_whole_window_seat_cuts {D : Diagram} (hD : IsConnectedSkew D)
    {M p w j : ℕ} (hSpan : n + 1 = M * p + w) (hj : j ≤ M)
    (q : (cellProfile D).2.xi 0 = Top)
    (g : OrdinaryRibbonGridCuts D M p w) (g' : OrdinaryRibbonGridCuts (rotate D) M p w) :
    (ordinarySeatCut (paddedWholeCoframeCap (cellProfile D).2 q).normalized (j * p) ∧
      ordinarySeatCut (paddedWholeCoframeCap (cellProfile D).2 q).normalized (j * p + (w + 1))) ∧
    (ordinarySeatCut (paddedWholeCoframeCap (cellProfile D).2.rotate
        ((profile_rotate_top (cellProfile D).2).trans q)).normalized (j * p) ∧
      ordinarySeatCut (paddedWholeCoframeCap (cellProfile D).2.rotate
        ((profile_rotate_top (cellProfile D).2).trans q)).normalized (j * p + (w + 1))) := by
  obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ := padded_actual_grid_window_cuts hD hSpan hj q g g'
  exact ⟨⟨padded_whole_cut _ _ _ a₁, padded_whole_cut _ _ _ a₂⟩,
    ⟨padded_whole_cut _ _ _ b₁, padded_whole_cut _ _ _ b₂⟩⟩

end Padded

end SkewRestorationBash
