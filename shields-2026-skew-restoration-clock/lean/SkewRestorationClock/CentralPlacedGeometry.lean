/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.CentralGridProducers
import SkewRestorationClock.PureCellSynchronization

/-!
# Original index order of a full placed cell

The selected interval contains a consecutive list of the original indices.
This assertion is about the complete physical placement, not reconstruction
from a coframe or from an unpositioned invariant.
-/

namespace SkewRestorationClock

open SkewGluing
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity (IsNorm)
open SkewCoframeRigidity.Coframe (rowPos rowPos_cast colPos_cast row_zero_eq)
open SkewAreaInduction (connectedBetaProfile connectedBetaProfile_schur)
open SkewRibbonPeriod (toCornerProfile)
open SkewCoframeRigidity.Coframe (colPos colPos_strictAnti)
open SkewCoframeRigidity.Coframe (topQuotient)
open SkewAreaInduction (profileBetaDiagram)
open SkewRibbonPeriod

/-- A placed full cell has consecutive original row/column index seats.
The proof uses surjectivity onto the actual interval of columns, so a hidden
unit or an omitted matched flag cannot lie between two selected indices. -/
theorem central_placed_original_indices {n m c S : ℕ}
    (D : BetaDiagram (n + 1)) (E : BetaDiagram (m + 1))
    (e : Fin (m + 1) ≃ {j : Fin n // c ≤ colPos D j ∧ colPos D j ≤ c + S})
    (hcol : ∀ i, (colPos D (e i).val : ℤ) = c + E.col i) :
    ∀ i, (e i).val.val = (e 0).val.val + i.val := by
  let f : Fin (m + 1) → Fin n := fun i => (e i).val
  have hmono : StrictMono f := by
    intro i j hij
    have hc : colPos D (f j) < colPos D (f i) := by
      refine Int.ofNat_lt.mp ?_
      change (colPos D (e j).val : ℤ) < (colPos D (e i).val : ℤ)
      rw [hcol j, hcol i]
      have he := E.col_strictAnti hij
      omega
    by_contra! hn
    exact (not_le_of_gt hc) ((colPos_strictAnti D).antitone hn)
  have hsucc (i : Fin m) : (f i.succ).val = (f i.castSucc).val + 1 := by
    have hl : i.castSucc < i.succ := by change i.val < i.val + 1; omega
    have hlt : (f i.castSucc).val < (f i.succ).val := hmono hl
    by_contra hne
    have hgap : (f i.castSucc).val + 1 < (f i.succ).val := by omega
    let b : Fin n := ⟨(f i.castSucc).val + 1, hgap.trans (f i.succ).isLt⟩
    have hbₗ : f i.castSucc < b := by
      change (f i.castSucc).val < (f i.castSucc).val + 1
      omega
    have hbᵣ : b < f i.succ := hgap
    have hlc := (e i.succ).property.1
    have hhc := (e i.castSucc).property.2
    have ht : c ≤ colPos D b ∧ colPos D b ≤ c + S := by
      exact ⟨hlc.trans ((colPos_strictAnti D).antitone hbᵣ.le),
        ((colPos_strictAnti D).antitone hbₗ.le).trans hhc⟩
    let z := e.symm ⟨b, ht⟩
    have hval : f z = b := congrArg Subtype.val (e.apply_symm_apply ⟨b, ht⟩)
    have hz₁ : i.castSucc < z := by
      by_contra! hn
      have h := hmono.monotone hn
      rw [hval] at h
      exact (not_le_of_gt hbₗ) h
    have hz₂ : z < i.succ := by
      by_contra! hn
      have h := hmono.monotone hn
      rw [hval] at h
      exact (not_le_of_gt hbᵣ) h
    have h₁ : i.val < z.val := hz₁
    have h₂ : z.val < i.val + 1 := hz₂
    omega
  intro i
  induction i using Fin.induction with
  | zero => simp
  | succ i hi =>
      change (f i.succ).val = (f 0).val + i.succ.val
      rw [hsucc i]
      change (f i.castSucc).val + 1 = (f 0).val + (i.val + 1)
      rw [show (f i.castSucc).val = (f 0).val + i.val from hi, Nat.add_assoc]

private theorem placed_beta_rows {m : ℕ} (E : BetaDiagram (m + 1)) (en : IsNorm E)
    (he : E.Connected) (i : Fin (m + 1)) : (connectedBetaProfile E en he).xi i = E.row i := by
  change (Profile.equivBetaPair (n := m) ((Profile.equivBetaPair (n := m)).symm _)).xi i = _
  rw [Equiv.apply_symm_apply]
  rfl

private theorem placed_beta_cols {m : ℕ} (E : BetaDiagram (m + 1)) (en : IsNorm E)
    (he : E.Connected) (i : Fin (m + 1)) : (connectedBetaProfile E en he).zeta i = E.col i := by
  change (Profile.equivBetaPair (n := m) ((Profile.equivBetaPair (n := m)).symm _)).zeta i = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- The cells selected by a full physical placement are an entire actual
interior component. The earlier square cut and the complete column interval
give missing content on both sides, without identifying adjacent components. -/
theorem central_actual_component_of_full_placement {D : Diagram} (hD : IsConnectedSkew D)
    {m c S : ℕ} (E : BetaDiagram (m + 1)) (he : E.Connected) (en : IsNorm E)
    (hS : SkewCoframeRigidity.Coframe.span E = S)
    (ha : HasPhysicalSquareCutBefore D c) (_hb : HasPhysicalSquareCutBefore D (c + (S + 1)))
    (e : Fin (m + 1) ≃ {j : Fin (cellProfile D).1 //
      c ≤ colPos (chartBeta D) j ∧ colPos (chartBeta D) j ≤ c + S})
    (hr : ∀ i, (rowPos (chartBeta D) (e i).val : ℤ) = c + E.row i)
    (hc : ∀ i, (colPos (chartBeta D) (e i).val : ℤ) = c + E.col i) :
    ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior D),
      cellProfile Y = ⟨m, connectedBetaProfile E en he⟩ ∧
      span Y = S ∧ cellSchur Y = E.schur ∧ minContent Y - minContent D = (c : ℤ) := by
  classical
  let P := (cellProfile D).2
  let B := chartBeta D
  let Pc := toCornerProfile P
  let Q := connectedBetaProfile E en he
  let I := CornerGluing.diagramInterior Pc.cells
  let a := (e 0).val.val
  let w : ℤ × ℤ := (a, (a : ℤ) + c)
  let V := translate w Q.cells
  have hidx := central_placed_original_indices B E e hc
  have hrow (j : Fin (cellProfile D).1) : (rowPos B j : ℤ) = Pc.xi j.succ := by
    have h := rowPos_cast B j
    change _ = P.xi j.succ - P.zeta (Fin.last _) at h
    rw [P.zeta_last, sub_zero] at h
    exact h
  have hcol (j : Fin (cellProfile D).1) : (colPos B j : ℤ) = Pc.zeta j.castSucc := by
    have h := colPos_cast B j
    change _ = P.zeta j.castSucc - P.zeta (Fin.last _) at h
    rw [P.zeta_last, sub_zero] at h
    exact h
  have hxi (i : Fin (m + 1)) : Pc.xi (e i).val.succ = c + Q.xi i :=
    (hrow (e i).val).symm.trans
      ((hr i).trans (congrArg ((c : ℤ) + ·) (placed_beta_rows E en he i).symm))
  have hzeta (i : Fin (m + 1)) : Pc.zeta (e i).val.castSucc = c + Q.zeta i :=
    (hcol (e i).val).symm.trans
      ((hc i).trans (congrArg ((c : ℤ) + ·) (placed_beta_cols E en he i).symm))
  have hQS : Q.xi 0 = (S : ℤ) := by
    change (connectedBetaProfile E en he).xi 0 = _
    rw [placed_beta_rows, row_zero_eq E en, hS]
  have hQle (i : Fin (m + 1)) : Q.xi i ≤ (S : ℤ) := hQS ▸ Q.xi_strictAnti.antitone (Fin.zero_le i)
  have hVeq : V = I.filter (fun x => (c : ℤ) ≤ content x ∧ content x < c + S) := by
    ext x
    obtain ⟨u, b⟩ := x
    rw [Finset.mem_filter]
    change (u, b) ∈ translate w Q.cells ↔ (u, b) ∈ CornerGluing.diagramInterior Pc.cells ∧
      (c : ℤ) ≤ b - u ∧ b - u < c + S
    rw [mem_translate]
    change (u - (a : ℤ), b - ((a : ℤ) + c)) ∈ Q.cells ↔ _
    rw [SkewGluing.Profile.mem_cells, Pc.mem_interior_cells]
    constructor
    · rintro ⟨i, hi, hlo, hhi⟩
      have hval := congrArg (fun n : ℕ => (n : ℤ)) (hidx i)
      push_cast at hval
      have hQlo := Q.zeta_nonneg i
      have hQhi := hQle i
      have hx := hxi i
      have hz := hzeta i
      refine ⟨⟨(e i).val, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> omega
    · rintro ⟨⟨j, hj, hlo, hhi⟩, hb₀, hb₁⟩
      have hcl := hcol j
      have hrl := hrow j
      have hl : c ≤ colPos B j := by
        by_contra! hbad
        have hbad' := (ha j).mpr hbad
        change rowPos B j < c at hbad'
        omega
      have hh : colPos B j ≤ c + S := by omega
      let i := e.symm ⟨j, hl, hh⟩
      have hid : (e i).val = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hl, hh⟩)
      have hval := congrArg (fun n : ℕ => (n : ℤ)) (hidx i)
      push_cast at hval
      have hx := hxi i
      have hz := hzeta i
      rw [hid] at hx hz hval
      exact ⟨i, by omega, by omega, by omega⟩
  have hgap (x : ℤ × ℤ) (hx : x ∈ I) :
      content x < (c : ℤ) - 1 ∨
        ((c : ℤ) ≤ content x ∧ content x < c + S) ∨ (c : ℤ) + S < content x := by
    obtain ⟨u, b⟩ := x
    obtain ⟨j, hj, hlo, hhi⟩ := (Pc.mem_interior_cells u b).mp hx
    have hcl := hcol j
    have hrl := hrow j
    change b - u < (c : ℤ) - 1 ∨ ((c : ℤ) ≤ b - u ∧ b - u < c + S) ∨
      (c : ℤ) + S < b - u
    by_cases hl : colPos B j < c
    · have hl' := (ha j).mpr hl
      change rowPos B j < c at hl'
      exact Or.inl (by omega)
    · by_cases hh : colPos B j ≤ c + S
      · let i := e.symm ⟨j, Nat.le_of_not_gt hl, hh⟩
        have hid : (e i).val = j := congrArg Subtype.val
          (e.apply_symm_apply ⟨j, Nat.le_of_not_gt hl, hh⟩)
        have hQhi := hQle i
        have hx := hxi i
        rw [hid] at hx
        exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr (by omega))
  have hVsub : V ⊆ I := fun x hx => (Finset.mem_filter.mp (hVeq ▸ hx)).1
  have hConn : IsConnectedSkew V := isConnectedSkew_translate w Q.isConnectedSkew_cells
  have hstay {x y : ℤ × ℤ} (hx : x ∈ V) (hy : y ∈ I) (hadj : CellAdj x y) : y ∈ V := by
    have hband := (Finset.mem_filter.mp (hVeq ▸ hx)).2
    have hadd := SkewGluing.content_adj hadj
    have hsep := hgap y hy
    rw [hVeq, Finset.mem_filter]
    exact ⟨hy, by omega⟩
  have hV : V ∈ edgeComponents I := by
    obtain ⟨x, hx⟩ := hConn.2.1
    apply mem_edgeComponents.mpr
    refine ⟨x, hVsub hx, ?_⟩
    ext y
    rw [Finset.mem_filter]
    constructor
    · intro hy
      exact ⟨hVsub hy, Relation.ReflTransGen.mono
        (fun _ _ hab => ⟨hVsub hab.1, hVsub hab.2.1, hab.2.2⟩) x y (hConn.2.2 x hx y hy)⟩
    · rintro ⟨_, hreach⟩
      induction hreach with
      | refl => exact hx
      | tail _ hab ih => exact hstay (ih hab.1) hab.2.1 hab.2.2
  obtain ⟨t, ht⟩ := hD.exists_translate_cells
  have hI : SkewRibbonPeriod.interior D = translate t I :=
    (congrArg SkewRibbonPeriod.interior ht).trans (CornerGluing.interior_translate P.cells t)
  let Y := translate t V
  have hY : Y ∈ edgeComponents (SkewRibbonPeriod.interior D) := by
    rw [hI, edgeComponents_translate]
    exact Finset.mem_image.mpr ⟨V, hV, rfl⟩
  have hYeq : Y = translate (t + w) Q.cells := by
    change translate t (translate w Q.cells) = _
    rw [SkewGluing.translate_translate]
  refine ⟨Y, hY, ?_, ?_, ?_, ?_⟩
  · rw [hYeq, cellProfile_translate_cells]
  · have h := Q.span_cells
    rw [hYeq, span_translate]
    exact Int.ofNat_injective (h.trans hQS)
  · rw [hYeq, cellSchur_translate, cellSchur_cells]
    exact connectedBetaProfile_schur E en he
  · have hDmin : minContent D = content t := by
      calc
        _ = minContent (translate t P.cells) := congrArg minContent ht
        _ = _ := by
          rw [minContent_translate P.cells_nonempty, SkewRibbonPeriod.minContent_cells, zero_add]
    rw [hYeq, minContent_translate Q.cells_nonempty, SkewRibbonPeriod.minContent_cells,
      zero_add, content_add, hDmin]
    have hw : content w = (c : ℤ) := by
      change ((a : ℤ) + c) - a = _
      omega
    rw [hw]
    omega

/-- Returning a normalized connected beta diagram through its profile
preserves the complete literal row and column flags. -/
theorem placed_profile_beta_eq {m : ℕ} (E : BetaDiagram (m + 1)) (en : IsNorm E)
    (he : E.Connected) : profileBetaDiagram (connectedBetaProfile E en he) = E := by
  have hEq (A B : BetaDiagram (m + 1)) (h₁ : A.row = B.row) (h₂ : A.col = B.col) : A = B := by
    cases A
    cases B
    cases h₁
    cases h₂
    rfl
  apply hEq
  · funext i
    exact placed_beta_rows E en he i
  · funext i
    exact placed_beta_cols E en he i

private theorem connected_selected_flags_cross {n m q L : ℕ} (D : BetaDiagram (n + 1))
    (E : BetaDiagram (m + 1)) (he : E.Connected) (en : IsNorm E)
    (e : Fin (m + 1) → Fin n)
    (hr : ∀ i, (rowPos D (e i) : ℤ) = q + E.row i)
    (hc : ∀ i, (colPos D (e i) : ℤ) = q + E.col i)
    (hql : q < L) (hls : L ≤ q + SkewCoframeRigidity.Coframe.span E) :
    ¬ HasSquareCutBefore (rowPos D) (colPos D) L := by
  intro hcut
  let t : ℤ := (L : ℤ) - q
  have htest (i : Fin (m + 1)) : E.col i < t → E.row i < t := by
    intro hi
    have hci : colPos D (e i) < L := by
      have h := hc i
      dsimp [t] at hi
      omega
    have hri := (hcut (e i)).mpr hci
    have h := hr i
    dsimp [t]
    omega
  have hall (i : Fin (m + 1)) : E.row i < t := by
    induction i using Fin.reverseInduction with
    | last =>
        apply htest
        rw [show E.col (Fin.last m) = 0 from en]
        dsimp [t]
        omega
    | cast i ih =>
        apply htest
        have h := he.2 i.castSucc (by simp)
        change E.col i.castSucc ≤ E.row i.succ at h
        exact h.trans_lt ih
  have htop := hall 0
  rw [row_zero_eq E en] at htop
  dsimp [t] at htop
  omega

/-- The span ceiling and the selected monic corner in one original directed
read follow from its actual placed children. The coequal step is applied
to the connected component just recovered, not to a presumed native copy. -/
theorem original_pure_cell_placed_stock {η : MarkedInner} (hη : η.IsLegal)
    {C D : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hdis : SkewAreaInduction.HasDiscreteInterior C)
    (hD : IsConnectedSkew D) (hwhole : cellSchur D = cellSchur (η.compose C)) :
    let p := η.period.toNat
    let S := p + η.width
    (∀ a b, PlacedPositiveComponent (chartBeta D) a b → b ≤ a + S) ∧
      (∀ q, CellSlotCorner (chartBeta D) q S (-(topQuotient (chartBeta η.E))⁻¹)) := by
  let p := η.period.toNat
  let S := p + η.width
  have hSη : span η.E = S := by
    have hcast : (p : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
    have hh := hη.1.span_eq
    change (span η.E : ℤ) = η.period + η.width at hh
    dsimp only [S]
    omega
  have hBound (a b : ℕ) (hP : PlacedPositiveComponent (chartBeta D) a b) : b ≤ a + S := by
    obtain ⟨m, E, he, en, hlen, ha, hb, e, hr, hc⟩ := hP
    by_cases hp : p ≤ SkewCoframeRigidity.Coframe.span E
    · have hsCut : HasPhysicalSquareCutBefore D (a + (SkewCoframeRigidity.Coframe.span E + 1)) := by
        change HasPhysicalSquareCutBefore D (b + 1) at hb
        have hLast : b + 1 = a + (SkewCoframeRigidity.Coframe.span E + 1) := by omega
        rwa [← hLast]
      obtain ⟨Y, hY, _, hSpan, _, _⟩ := central_actual_component_of_full_placement hD E he en rfl
        ha hsCut e hr hc
      have hpY : p ≤ span Y := by rw [hSpan]; exact hp
      have hco := (pure_cell_high_whole_iff hη hC hC₂ hdis hD hwhole hY).mp hpY
      have hYc := isConnectedSkew_component (CornerGluing.IsSkew.interior hD.1) hY
      have hspanEq := (span_eq_of_cellSchur_eq hYc hη.1.1 hco).trans hSη
      omega
    · dsimp only [S]
      omega
  refine ⟨hBound, ?_⟩
  intro q m E he en hlen e hr hc
  let T := SkewCoframeRigidity.Coframe.span E
  let B := chartBeta D
  have hT : T = S := by omega
  have hHi : rowPos B (e 0).val = q + T := by
    have h := hr 0
    rw [row_zero_eq E en] at h
    change rowPos (chartBeta D) (e 0).val = q + SkewCoframeRigidity.Coframe.span E
    omega
  have hPositive : colPos B (e 0).val < rowPos B (e 0).val := by
    have h := E.row_nonempty 0
    have hx := hr 0
    have hy := hc 0
    change colPos (chartBeta D) (e 0).val < rowPos (chartBeta D) (e 0).val
    omega
  have hcanon : ∃ a b, PlacedPositiveComponent B a b ∧ a ≤ colPos B (e 0).val ∧
      rowPos B (e 0).val ≤ b := by
    rcases proper_flag_in_canonical_block
      (SkewAreaInduction.profileBetaDiagram_connected (cellProfile D).2)
      (cellProfile D).2.zeta_last (e 0).val with hunit | hPlaced
    · exact ((ne_of_lt hPositive) hunit.1.symm).elim
    · exact hPlaced
  obtain ⟨a, b, hPlaced, hA, hB⟩ := hcanon
  have hmax := hBound a b hPlaced
  obtain ⟨_, _, _, _, _, ha₀, hb₀, _⟩ := hPlaced
  have haq : a ≤ q := by
    by_contra! hbad
    apply (connected_selected_flags_cross B E he en (fun i => (e i).val)
      hr hc hbad (by omega))
    exact ha₀
  have hAq : a = q := by omega
  have hBq : b = q + T := by omega
  have ha : HasPhysicalSquareCutBefore D q := by
    change HasSquareCutBefore (rowPos B) (colPos B) a at ha₀
    rwa [hAq] at ha₀
  have hb : HasPhysicalSquareCutBefore D (q + (T + 1)) := by
    change HasSquareCutBefore (rowPos B) (colPos B) (b + 1) at hb₀
    rwa [hBq, Nat.add_assoc] at hb₀
  obtain ⟨Y, hY, hProf, hspan, _, _⟩ := central_actual_component_of_full_placement hD E he en rfl
    ha hb e hr hc
  have hpY : p ≤ span Y := by omega
  have hco := (pure_cell_high_whole_iff hη hC hC₂ hdis hD hwhole hY).mp hpY
  have hYc := isConnectedSkew_component (CornerGluing.IsSkew.interior hD.1) hY
  have hquot := actual_cell_top_quotient_of_whole hYc hη.1.1 hco
  have hBeta : topQuotient (chartBeta Y) = topQuotient E := by
    change topQuotient (profileBetaDiagram (cellProfile Y).2) = _
    rw [hProf, placed_profile_beta_eq]
  change -(topQuotient E)⁻¹ = -(topQuotient (chartBeta η.E))⁻¹
  rw [← hBeta, hquot]

/-- Original mirror count at every eligible absolute start. The four stock
conditions are derived from actual connected interior components, rather
than imposed on the normalized whole. No directional allocation is inferred. -/
theorem original_pure_cell_mirror_count {η : MarkedInner} (hη : η.IsLegal)
    {C F H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hdis : SkewAreaInduction.HasDiscreteInterior C)
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hsource : cellSchur F = cellSchur (η.compose C)) (hwhole : cellSchur F = cellSchur H)
    {q : ℕ} (hq : q < SkewGluing.span F) :
    let S := η.period.toNat + η.width
    cellStart (chartBeta H) S q + cellStart (chartBeta (rotate H)) S q =
      cellStart (chartBeta F) S q + cellStart (chartBeta (rotate F)) S q := by
  let S := η.period.toNat + η.width
  have hSp : 0 < S := by
    have hcast : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
    have hpos := hη.period_pos
    dsimp only [S]
    omega
  by_cases hq₀ : q = 0
  · subst q
    change cellStart (chartBeta H) S 0 + cellStart (chartBeta (rotate H)) S 0 =
      cellStart (chartBeta F) S 0 + cellStart (chartBeta (rotate F)) S 0
    simp only [cell_start_zero_outside _ (Or.inl rfl)]
  have hh : cellSchur H = cellSchur (η.compose C) := hwhole.symm.trans hsource
  let W := -(topQuotient (chartBeta η.E))⁻¹
  have hTop : topQuotient (chartBeta η.E) ≠ 0 := by
    intro hz
    have h := connected_top_quotient_fresh_derivative
      (SkewAreaInduction.profileBetaDiagram_connected (cellProfile η.E).2)
    change _ = 1 at h
    rw [show topQuotient (profileBetaDiagram (cellProfile η.E).2) = 0 from hz, map_zero] at h
    exact zero_ne_one h
  have hW : W ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hTop)
  have hstock (D : Diagram) (hD : D = F ∨ D = rotate F ∨ D = H ∨ D = rotate H) :
      (∀ a b, PlacedPositiveComponent (chartBeta D) a b → b ≤ a + S) ∧
        (∀ i, CellSlotCorner (chartBeta D) i S W) := by
    rcases hD with rfl | rfl | rfl | rfl
    · exact original_pure_cell_placed_stock hη hC hC₂ hdis hF hsource
    · exact original_pure_cell_placed_stock hη hC hC₂ hdis (isConnectedSkew_rotate hF)
        ((SkewGluing.cellSchur_rotate F).trans hsource)
    · exact original_pure_cell_placed_stock hη hC hC₂ hdis hH hh
    · exact original_pure_cell_placed_stock hη hC hC₂ hdis (isConnectedSkew_rotate hH)
        ((SkewGluing.cellSchur_rotate H).trans hh)
  exact actual_cell_mirror_count hF hH hwhole (Nat.pos_of_ne_zero hq₀) hSp hq W hW
    (fun D hD => (hstock D hD).1) (fun D hD => (hstock D hD).2 q)
end SkewRestorationClock
