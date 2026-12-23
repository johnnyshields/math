/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsZeroRunEntering
import SkewRestorationBash.Exit.CellsZeroRunBoards

/-!
# The exit equation of a zero-bad run, from the reflection of the half-turned reads

`noBadZeroGrids_of_frame_runs_all` is `noBadZeroGrids_of_frame_runs` with the exit equation of every
run with `e + 2 ≤ M` derived, so the run-level inputs that remain are `hFHH`, `h1free`,
`ZeroRunBoardFacts` and the terminal kill of the first node of the half-turned run (`hkillM`).

* **Reflection of placed components** (`placed_rotate`).  A placed positive component of a connected
  diagram on `[q, t]` is a placed positive component of its half-turn on `[span - t, span - q]`
  (`placedPositiveComponent_rotation` for beta diagrams, through `BetaDiagram.rotation`,
  `hasSquareCutBefore_rotation`, `rowPos_rotation_add` and `colPos_rotation_add`).
  `witD_rotate_placed` is the smallest instance: the half-turn of the two-row witness carries a
  placed component on `[1, 2]`.
* **Reflection of free grids** (`freeAt_iff`, `freeAt_rotate`).  A free grid is two empty slots and
  two cuts; with `span X = M p + w` a read free at `g` has its half-turn free at `M - g`.
* **Reflected non-badness** (`notBad_reflected`).  A bad grid `M - e` with both source bits zero is
  the half-turn of a zero-bad grid `e`: the four reads are free at `e`, the half-turned windows at
  `M - e` are the frame turns of the windows at `e`, and the pair sum equates the two window
  differences.
* **The exit equation** (`exit_far_of_facts`).  No child of any of the four reads starts at `t p`
  (`noStart_mirror`), the four half-turned reads carry the cut and window row of the mirror frame at
  the bounding grid (`readExc_mirror`), the tangent identities at `t` are those of the frame at its
  own bounding grid, and the windows at `1 + t` are the frame turns of the windows at the node `r`.
* **The tail without the exit field** (`ZeroRunTailKill`, `noBadZeroGrids_of_frame_zero_runs_all`).
  `ZeroRunTail` less its `exit` field, with the direction of the zero boards chosen as in
  `noBadZeroGrids_of_frame_zero_runs`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity (IsNorm)
open SkewCoframeRigidity.Coframe

/-- Square cuts of the half-turn of a beta diagram. -/
theorem hasSquareCutBefore_rotation {n : ℕ} (B : BetaDiagram (n + 1)) (hB : B.Connected)
    {L : ℕ} (hL : L ≤ span B) :
    HasSquareCutBefore (rowPos B.rotation) (colPos B.rotation) L ↔
      HasSquareCutBefore (rowPos B) (colPos B) (span B - L + 1) := by
  have hr : ∀ i, rowPos B.rotation i + colPos B i.rev = span B := fun i =>
    rowPos_rotation_add B i
  have hc : ∀ i, colPos B.rotation i + rowPos B i.rev = span B := fun i =>
    colPos_rotation_add B i
  have hrl : ∀ i, rowPos B i < span B := fun i => rowPos_lt_span B i
  have hcl : ∀ i, colPos B i ≤ rowPos B i := fun i => colPos_le_rowPos B hB i
  constructor
  · intro h i
    have h1 := h i.rev
    have e1 := hr i.rev
    have e2 := hc i.rev
    rw [Fin.rev_rev] at e1 e2
    have := hcl i
    have := hrl i
    constructor <;> intro hh <;> omega
  · intro h i
    have h1 := h i.rev
    have e1 := hr i
    have e2 := hc i
    have := hcl i.rev
    have := hrl i.rev
    constructor <;> intro hh <;> omega


/-- **Reflection of a placed positive component under the half-turn.**  A placed component of
`D` on `[q, t]` is a placed component of the half-turn on `[span D - t, span D - q]`. -/
theorem placedPositiveComponent_rotation {n : ℕ} (D : BetaDiagram (n + 1)) (hD : D.Connected)
    {q t : ℕ} (hq : 1 ≤ q) (h : PlacedPositiveComponent D q t) :
    PlacedPositiveComponent D.rotation (span D - t) (span D - q) := by
  obtain ⟨m, E, hE, hEn, ht, c1, c2, e, he1, he2⟩ := h
  have hE0 : E.row 0 = (span E : ℤ) := row_zero_eq E hEn
  have hts : t < span D := by
    have h1 := rowPos_lt_span D (e 0).val
    have h2 := he1 0
    rw [hE0] at h2
    omega
  have hcl : ∀ i, colPos D i ≤ rowPos D i := fun i => colPos_le_rowPos D hD i
  -- the two cuts of the half-turn
  have k1 : HasSquareCutBefore (rowPos D.rotation) (colPos D.rotation) (span D - t) := by
    rw [hasSquareCutBefore_rotation D hD (by omega)]
    have : span D - (span D - t) + 1 = t + 1 := by omega
    rw [this]; exact c2
  have k2 : HasSquareCutBefore (rowPos D.rotation) (colPos D.rotation) (span D - q + 1) := by
    rw [hasSquareCutBefore_rotation D hD (by omega)]
    have : span D - (span D - q + 1) + 1 = q := by omega
    rw [this]; exact c1
  -- the index range is the same read through rows or columns
  have hset : ∀ k : Fin n, (q ≤ colPos D k ∧ colPos D k ≤ q + span E) ↔
      (q ≤ rowPos D k ∧ rowPos D k ≤ q + span E) := by
    intro k
    have a1 := c1 k
    have a2 := c2 k
    have : t + 1 = q + span E + 1 := by omega
    rw [this] at a2
    constructor <;> rintro ⟨x, y⟩ <;> constructor <;> omega
  have hS : ∀ i : Fin n, rowPos D.rotation i + colPos D i.rev = span D := fun i =>
    rowPos_rotation_add D i
  have hS' : ∀ i : Fin n, colPos D.rotation i + rowPos D i.rev = span D := fun i =>
    colPos_rotation_add D i
  have hspanr : span E.rotation = span E := span_rotation E
  have hEr0 : E.rotation.col (Fin.last m) = 0 := BetaDiagram.rotation_col_last E hEn
  refine ⟨m, E.rotation, hE.rotation, hEr0, ?_, k1, ?_, ?_⟩
  · rw [hspanr]; omega
  · have : span D - q + 1 = (span D - q) + 1 := rfl
    exact k2
  · let f : Fin (m + 1) ≃ {j : Fin n // span D - t ≤ colPos D.rotation j ∧
        colPos D.rotation j ≤ span D - t + span E.rotation} :=
      Fin.revPerm.trans (e.trans (Equiv.subtypeEquiv Fin.revPerm (fun k => by
        rw [hset k]
        have a1 := hS' k.rev
        rw [Fin.rev_rev] at a1
        simp only [Fin.revPerm_apply, hspanr]
        constructor <;> rintro ⟨x, y⟩ <;> constructor <;> omega)))
    refine ⟨f, fun i => ?_, fun i => ?_⟩
    · have hv : (f i).val = ((e i.rev).val).rev := rfl
      have a1 := hS ((e i.rev).val).rev
      rw [Fin.rev_rev] at a1
      have a2 := he2 i.rev
      have hll : E.largestLabel = (span E : ℤ) := by
        unfold BetaDiagram.largestLabel; rw [hEn, ← hE0]; ring
      have : (span D - t : ℕ) = (span D : ℤ) - q - span E := by omega
      rw [hv, BetaDiagram.rotation_row, hll]
      omega
    · have hv : (f i).val = ((e i.rev).val).rev := rfl
      have a1 := hS' ((e i.rev).val).rev
      rw [Fin.rev_rev] at a1
      have a2 := he1 i.rev
      have hll : E.largestLabel = (span E : ℤ) := by
        unfold BetaDiagram.largestLabel; rw [hEn, ← hE0]; ring
      rw [hv, BetaDiagram.rotation_col, hll]
      omega


/-- **A placed component of a connected diagram is a placed component of its half-turn.** -/
theorem placed_rotate {X : Diagram} (hX : IsConnectedSkew X) {q t : ℕ} (hq : 1 ≤ q)
    (h : PlacedPositiveComponent (chartBeta X) q t) :
    PlacedPositiveComponent (chartBeta (rotate X)) (span X - t) (span X - q) := by
  have := placedPositiveComponent_rotation (chartBeta X) (profileBetaDiagram_connected _) hq h
  have hs : SkewCoframeRigidity.Coframe.span (chartBeta X) = SkewGluing.span X := beta_span_eq hX
  rw [hs] at this
  unfold chartBeta
  rw [cellProfile_rotate hX, profileBetaDiagram_rotate]
  exact this

/-- **No placed component at the reflected slot of the half-turn.**  If the diagram has no placed
component on `[span X - b, span X - a]`, its half-turn has none on `[a, b]`. -/
theorem not_placed_rotate {X : Diagram} (hX : IsConnectedSkew X) {a b : ℕ} (ha : 1 ≤ a)
    (h : ¬ PlacedPositiveComponent (chartBeta X) (span X - b) (span X - a)) :
    ¬ PlacedPositiveComponent (chartBeta (rotate X)) a b := by
  intro hp
  have := placed_rotate (isConnectedSkew_rotate hX) ha hp
  rw [SkewGluing.rotate_rotate, span_rotate] at this
  exact h this


/-- A slot with no placed component and a cut at its return is a boundary return. -/
theorem gridBoundaryReturn_of_cut {D : Diagram} {q S l : ℕ}
    (hv : ¬ PlacedPositiveComponent (chartBeta D) q (q + S))
    (hc : HasPhysicalSquareCutBefore D (q + l)) : GridBoundaryReturn D q S l := by
  classical
  change (if decide (PlacedPositiveComponent (chartBeta D) q (q + S)) then
    CellSlotPrivateCut (chartBeta D) q S l else HasPhysicalSquareCutBefore D (q + l))
  simpa [hv] using hc

/-- **A free grid is two empty slots and two cuts.** -/
theorem freeAt_iff {D : Diagram} {p w g : ℕ} (hg : 1 ≤ g) :
    FreeAt D p w g ↔
      (¬ PlacedPositiveComponent (chartBeta D) ((g - 1) * p) ((g - 1) * p + (p + w)) ∧
        ¬ PlacedPositiveComponent (chartBeta D) (g * p) (g * p + (p + w))) ∧
      HasPhysicalSquareCutBefore D (g * p) ∧ HasPhysicalSquareCutBefore D (g * p + w + 1) := by
  have e : (g - 1) * p + p = g * p := pred_mul_add_self (p := p) hg
  constructor
  · intro h
    obtain ⟨c1, c2⟩ := freeAt_cuts hg h
    refine ⟨⟨h.1.1, ?_⟩, c1, c2⟩
    have := h.1.2
    rwa [e] at this
  · rintro ⟨⟨n1, n2⟩, c1, c2⟩
    refine ⟨⟨n1, ?_⟩, gridBoundaryReturn_of_cut n1 ?_, gridBoundaryReturn_of_cut ?_ ?_⟩
    · rw [e]; exact n2
    · rw [e]; exact c1
    · rw [e]; exact n2
    · rw [e]
      have : g * p + (w + 1) = g * p + w + 1 := by omega
      rw [this]; exact c2

/-- **A free grid of a read is a free grid of its half-turn at the reflected grid.**  With
`span X = M p + w`, a read free at the grid `g` with `g + 2 ≤ M` has its half-turn free at
`M - g`. -/
theorem freeAt_rotate {X : Diagram} (hX : IsConnectedSkew X) {M p w g : ℕ}
    (hSpan : span X = M * p + w) (hp : 0 < p) (hg1 : 1 ≤ g) (hgM : g + 2 ≤ M)
    (h : FreeAt X p w g) : FreeAt (rotate X) p w (M - g) := by
  obtain ⟨k, rfl⟩ : ∃ k, M = g + 2 + k := ⟨M - g - 2, by omega⟩
  have hk : g + 2 + k - g = k + 2 := by omega
  rw [hk]
  obtain ⟨⟨n1, n2⟩, c1, c2⟩ := (freeAt_iff hg1).mp h
  have e1 : (k + 2 - 1) = k + 1 := by omega
  rw [freeAt_iff (by omega), e1]
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at n1 n2 c1 c2 ⊢
  have hsp : span X = (g' + 1 + 2 + k) * p + w := hSpan
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · refine not_placed_rotate hX (Nat.mul_pos (by omega) hp) ?_
    have a1 : span X - ((k + 1) * p + (p + w)) = (g' + 1) * p := by
      rw [hsp]; simp only [Nat.add_mul, Nat.one_mul] ; omega
    have a2 : span X - (k + 1) * p = (g' + 1) * p + (p + w) := by
      rw [hsp]; simp only [Nat.add_mul, Nat.one_mul] ; omega
    rw [a1, a2]; exact n2
  · refine not_placed_rotate hX (Nat.mul_pos (by omega) hp) ?_
    have a1 : span X - ((k + 2) * p + (p + w)) = g' * p := by
      rw [hsp]; simp only [Nat.add_mul, Nat.one_mul] ; omega
    have a2 : span X - (k + 2) * p = g' * p + (p + w) := by
      rw [hsp]; simp only [Nat.add_mul, Nat.one_mul] ; omega
    rw [a1, a2]; exact n1
  · have := (cut_rotate_mirror hX (r := g' + 1) hSpan (by omega) (Nat.mul_pos (by omega) hp)).1 c2
    have e2 : g' + 1 + 2 + k - (g' + 1) = k + 2 := by omega
    rwa [e2] at this
  · have := (cut_rotate_mirror hX (r := g' + 1) hSpan (by omega) (Nat.mul_pos (by omega) hp)).2 c1
    have e2 : g' + 1 + 2 + k - (g' + 1) = k + 2 := by omega
    rw [e2] at this
    exact this


/-- **The grid `M - e` is not zero-bad when the grid `e` is not.**  A bad grid `u = M - e` with both
source bits zero in the four reads is the half-turn of a zero-bad grid `e`: the freeness of the
four reads reflects (`freeAt_rotate`), the half-turned windows at `u` are the frame turns of the
windows at `e` (`head_window_turn`), and the window difference at `u` is nonzero because the pair
sum equates the two differences; the source bits at `e` are the reflected bits at `u`, and the
source reads are free there so each bit equals its twin. -/
theorem notBad_reflected {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C)
    (hH : IsConnectedSkew H) (hwhole : cellSchur (η.compose C) = cellSchur H)
    (D : CellsFrameData η s t C H) {n e : ℕ} (he2 : 2 ≤ e) (heM : e < span C)
    (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate (η.compose C))).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hne : ¬ ZeroBadRange C hFT hHT η.period.toNat η.width (span C) e) :
    IsBadGrid hFT hHT η.period.toNat η.width (span C - e) →
      Xw C ((span C - e : ℕ) : ℤ) = 0 → Xw (rotate C) ((span C - e : ℕ) : ℤ) = 0 → False := by
  rintro ⟨fH, fHr, fF, fFr, hwin⟩ hx hxr
  have hF : IsConnectedSkew (η.compose C) := hη.1.isConnectedSkew_compose hC
  have hFr' : IsConnectedSkew (rotate (η.compose C)) := isConnectedSkew_rotate hF
  have hHr' : IsConnectedSkew (rotate H) := isConnectedSkew_rotate hH
  have hp0 : 0 < η.period.toNat := by have := hη.1.period_pos; omega
  have hSpan := frame_span_eq hη.1 hC hFT
  have hs1 : 1 * η.period.toNat + 0 + (η.width + 1) ≤ n + 1 := grid_fit hη.1 hC hFT 1 (by omega)
  have hwn : η.width ≤ n := by omega
  have hu1 : 1 ≤ span C - e := by omega
  have hup : span C - e + 2 ≤ span C := by omega
  have hMu : span C - (span C - e) = e := by omega
  have spF : span (η.compose C) = n + 1 := by
    have := (SkewRibbonPeriod.span_eq_xi_zero hF).trans hFT; exact_mod_cast this
  have spH : span H = n + 1 := by
    have := (SkewRibbonPeriod.span_eq_xi_zero hH).trans hHT; exact_mod_cast this
  have sF : span (η.compose C) = span C * η.period.toNat + η.width := by omega
  have sH : span H = span C * η.period.toNat + η.width := by omega
  have sFr : span (rotate (η.compose C)) = span C * η.period.toNat + η.width := by
    rw [span_rotate]; exact sF
  have sHr : span (rotate H) = span C * η.period.toNat + η.width := by
    rw [span_rotate]; exact sH
  -- the four reads are free at `e`
  have rf : ∀ X : Diagram, IsConnectedSkew X → span X = span C * η.period.toNat + η.width →
      FreeAt X η.period.toNat η.width (span C - e) →
      FreeAt (rotate X) η.period.toNat η.width e := by
    intro X hX hsX hfX
    have := freeAt_rotate hX hsX hp0 hu1 hup hfX
    rwa [hMu] at this
  have eH : FreeAt H η.period.toNat η.width e := by
    have := rf _ hHr' sHr fHr
    rwa [SkewGluing.rotate_rotate] at this
  have eHr : FreeAt (rotate H) η.period.toNat η.width e := rf _ hH sH fH
  have eF : FreeAt (η.compose C) η.period.toNat η.width e := by
    have := rf _ hFr' sFr fFr
    rwa [SkewGluing.rotate_rotate] at this
  have eFr : FreeAt (rotate (η.compose C)) η.period.toNat η.width e := rf _ hF sF fF
  -- the windows at the reflected grids differ
  have hgH := padded_gauge_of_whole hHT hwn D.N.gauge (D.readH.gauge hHT).1
  have hhH := padded_gauge_rotate hH hHT hHrT hwn D.O.gauge (D.readHr.gauge hHrT).1
  have hgF := padded_gauge_of_whole hFT hwn D.N.gauge (D.readF.gauge hFT).1
  have hhF := padded_gauge_rotate hF hFT hFrT hwn D.O.gauge (D.readFr.gauge hFrT).1
  have cutsOf : ∀ X : Diagram, FreeAt X η.period.toNat η.width e →
      HasPhysicalSquareCutBefore X (e * η.period.toNat) ∧
        HasPhysicalSquareCutBefore X (e * η.period.toNat + (η.width + 1)) :=
    fun X h => freeAt_cuts (by omega) h
  have cutsRot : ∀ X : Diagram, FreeAt X η.period.toNat η.width (span C - e) →
      HasPhysicalSquareCutBefore X ((span C - e) * η.period.toNat) ∧
        HasPhysicalSquareCutBefore X ((span C - e) * η.period.toNat + (η.width + 1)) :=
    fun X h => freeAt_cuts hu1 h
  have tH := head_window_turn hH hSpan hp0 (by omega) heM hHT hHrT (cutsOf H eH).1 (cutsOf H eH).2
    (cutsRot (rotate H) fHr).1 (cutsRot (rotate H) fHr).2 D.N.gauge D.O.gauge hgH hhH
  have tF := head_window_turn hF hSpan hp0 (by omega) heM hFT hFrT (cutsOf _ eF).1 (cutsOf _ eF).2
    (cutsRot _ fFr).1 (cutsRot _ fFr).2 D.N.gauge D.O.gauge hgF hhF
  have hk : (span C - e) * η.period.toNat + 0 + (η.width + 1) ≤ n + 1 :=
    grid_fit hη.1 hC hFT _ (by omega)
  have hsum := cells_head_pair_sum hF hH hwhole hFT hFrT hHT hHrT hk
  have hwe : headWin hHT η.period.toNat η.width e ≠ headWin hFT η.period.toNat η.width e := by
    intro h
    have h2 : headWin hHrT η.period.toNat η.width (span C - e) =
        headWin hFrT η.period.toNat η.width (span C - e) := by
      rw [← tH, ← tF, h]
    rw [h2] at hsum
    exact hwin (add_right_cancel hsum)
  -- the source bits at `e`
  have b1 := source_bit_of_free hη hph hq hC hu1 (by omega) hF fF
  have b2 := source_bit_of_free_rotate hη hph hq hC hu1 (by omega) fFr
  have hcast : (((span C - e : ℕ) : ℤ)) = (span C : ℤ) - (e : ℤ) := by
    push_cast [Nat.cast_sub heM.le]; ring
  have r1 := Xw_rotate_eq hC (k := ((e : ℕ) : ℤ)) (by omega) (by exact_mod_cast heM.le)
  have r2 := Yw_rotate_eq hC (k := (((span C - e : ℕ) : ℤ))) (by omega)
    (by rw [hcast]; omega)
  have hxe : Xw C (e : ℤ) = 0 := by
    have : (span C : ℤ) - (((span C - e : ℕ) : ℤ)) = (e : ℤ) := by rw [hcast]; ring
    rw [this] at r2
    rw [← r2, ← b2, hxr]
  have hxre : Xw (rotate C) (e : ℤ) = 0 := by
    rw [r1, ← hcast, ← b1, hx]
  exact hne ⟨by omega, heM, ⟨eH, eHr, eF, eFr, hwe⟩, hxe, hxre⟩


/-- A `ReadExc` is carried along equalities of the cell product and the width. -/
theorem readExc_cast {D : Diagram} {n : ℕ} (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    {T T' : PowerSeries CohField} (hTT : T = T') {p w w' t : ℕ} (hw : w' = w)
    {htw : t * p + 0 + (w' + 1) ≤ n + 1} {hq : (t - 1) * p < n + 1}
    {htw' : t * p + 0 + (w + 1) ≤ n + 1} {hq' : (t - 1) * p < n + 1}
    (h : ReadExc T hT p w' t htw hq) : ReadExc T' hT p w t htw' hq' := by
  subst hTT hw
  exact h

/-- **The cut and the window row of one of the four half-turned reads at a bounding grid.**  The
reads `rotate F`, `rotate (rotate F)`, `rotate H` and `rotate (rotate H)` are the four reads of the
mirror frame `η.rotate`, `rotate C`, `rotate H`, so `readExc_at_bounding` for the mirror frame gives
each its `ReadExc` at the bounding grid `t`. -/
theorem readExc_mirror {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C H X : Diagram} (hC : IsConnectedSkew C) (hC₂' : 2 ≤ (rotate C).card)
    (hdis' : HasDiscreteInterior (rotate C))
    (hne' : (SkewRibbonPeriod.interior (rotate C)).Nonempty) (hH : IsConnectedSkew H)
    (hwhole' : cellSchur (η.rotate.compose (rotate C)) = cellSchur (rotate H)) {t : ℕ}
    (ht1 : 1 ≤ t) (htC : t < span C)
    (hXcase : X = rotate (η.compose C) ∨ X = rotate (rotate (η.compose C)) ∨ X = rotate H ∨
      X = rotate (rotate H))
    (hX : IsConnectedSkew X) (hXw : cellSchur X = cellSchur (rotate (η.compose C))) {n : ℕ}
    (hT : (cellProfile X).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hnt : ¬ PlacedPositiveComponent (chartBeta X) (t * η.period.toNat)
      (t * η.period.toNat + (η.period.toNat + η.width)))
    (htw : t * η.period.toNat + 0 + (η.width + 1) ≤ n + 1)
    (hqt : (t - 1) * η.period.toNat < n + 1)
    (c1 : HasPhysicalSquareCutBefore X (1 * η.period.toNat))
    (c3 : HasPhysicalSquareCutBefore X ((1 + t) * η.period.toNat + η.width + 1)) :
    ReadExc (centralNativeCellProduct η) hT η.period.toNat η.width t htw hqt := by
  have e1 : η.rotate.compose (rotate C) = rotate (η.compose C) := rotate_compose_eq hC
  have hCr : IsConnectedSkew (rotate C) := isConnectedSkew_rotate hC
  have hHr : IsConnectedSkew (rotate H) := isConnectedSkew_rotate hH
  have hqm : 2 ≤ η.rotate.period := by rwa [MarkedInner.period_rotate]
  have hX' : X = η.rotate.compose (rotate C) ∨ X = rotate (η.rotate.compose (rotate C)) ∨
      X = rotate H ∨ X = rotate (rotate H) := by
    rw [e1]; exact hXcase
  have hXw' : cellSchur X = cellSchur (η.rotate.compose (rotate C)) := by rw [e1]; exact hXw
  have h := readExc_at_bounding (MarkedInner.isLegal_rotate hη) hqm hCr hC₂' hdis' hne' hHr
    hwhole' ht1
    (by rw [span_rotate]; exact htC) hX' hX hXw' hT
    (by simpa only [MarkedInner.period_rotate, MarkedInner.width_rotate] using hnt)
    (by rw [MarkedInner.width_rotate]; exact htw) hqt
    (by simpa only [MarkedInner.period_rotate] using c1)
    (by simpa only [MarkedInner.period_rotate, MarkedInner.width_rotate] using c3)
  exact readExc_cast hT (centralNativeCellProduct_rotate η) (MarkedInner.width_rotate η) h

/-- **No child of a read starts at the first bounding slot of its half-turn, from freeness of the
node before the run's exit.**  With `1 + t + r = M`, a read free at the grid `r` has its half-turn
free of a child on `[t p, t p + p + w]`. -/
theorem noStart_mirror {X : Diagram} (hX : IsConnectedSkew X) {M p w t r : ℕ}
    (hSpan : span X = M * p + w) (hp : 0 < p) (ht1 : 1 ≤ t) (hr : 1 ≤ r) (hM : 1 + t + r = M)
    (h : FreeAt X p w r) :
    ¬ PlacedPositiveComponent (chartBeta (rotate X)) (t * p) (t * p + (p + w)) := by
  refine not_placed_rotate hX (Nat.mul_pos (by omega) hp) ?_
  have e := (freeAt_iff hr).mp h
  have a1 : span X - (t * p + (p + w)) = r * p := by
    obtain ⟨k, rfl⟩ : ∃ k, M = 1 + t + k := ⟨r, by omega⟩
    have : r = k := by omega
    subst this
    rw [hSpan]; simp only [Nat.add_mul, Nat.one_mul]; omega
  have a2 : span X - t * p = r * p + (p + w) := by
    have : r = M - t - 1 := by omega
    obtain ⟨k, rfl⟩ : ∃ k, M = 1 + t + k := ⟨r, by omega⟩
    have : r = k := by omega
    subst this
    rw [hSpan]; simp only [Nat.add_mul, Nat.one_mul]; omega
  rw [a1, a2]
  exact e.1.2


/-- **The exit matrix equation of a run whose last node is `r` and whose half-turned entering grid
is `t ≥ 2`.**  The reflection of `entering_far_of_facts`: no child of any of the four reads
starts at `t p` (`noStart_mirror`, from the freeness of the four reads at the node `r`), so the four
half-turned reads have their cuts and window rows at the bounding grid (`readExc_mirror`); the
tangent identities at the grid `t` are those of the frame at its own bounding grid
(`bounding_tangent_sources_data`, `bounding_tangents_mate`), and the windows at the grid `1 + t` of
the half-turned reads are the frame turns of the windows at the node `r`. -/
theorem exit_far_of_facts {η : MarkedInner} (hη : η.IsLegalNonempty) {s t0 : ℤ}
    (hph : η.IsPhases s t0) (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C)
    (hC₂ : 2 ≤ C.card) (hdis : HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (η.compose C) = cellSchur H)
    (hC₂' : 2 ≤ (rotate C).card) (hdis' : HasDiscreteInterior (rotate C))
    (hne' : (SkewRibbonPeriod.interior (rotate C)).Nonempty)
    (hwhole' : cellSchur (η.rotate.compose (rotate C)) = cellSchur (rotate H))
    (D : CellsFrameData η s t0 C H)
    (Dm : CellsFrameData η.rotate (η.widthZ - t0) (η.widthZ - s) (rotate C) (rotate H))
    (hOne : NoBadOneAt' η s t0 C H)
    (hOneM : NoBadOneAt' η.rotate (η.widthZ - t0) (η.widthZ - s) (rotate C) (rotate H))
    {n t r : ℕ} (hr : 1 ≤ r) (ht2 : 2 ≤ t) (hM : 1 + t + r = span C)
    (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate (η.compose C))).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (f1 : FourFreeAt (η.compose C) H η.period.toNat η.width 1)
    (fr : FourFreeAt (η.compose C) H η.period.toNat η.width r)
    (hbz : IsBadGrid hFT hHT η.period.toNat η.width t → Xw C (t : ℤ) = 0 →
      Xw (rotate C) (t : ℤ) = 0 → False)
    (hdef : ∃ u, headWin hHT η.period.toNat η.width 1 - headWin hFT η.period.toNat η.width 1 =
      Matrix.vecMulVec u (gapRow η.width (centralNativeCellProduct η)))
    (hFr : headWin hFT η.period.toNat η.width r = D.N.zeroModel)
    (hFrr : headWin hFrT η.period.toNat η.width r = D.O.zeroModel)
    (hXr : ∀ i j, (headWin hHT η.period.toNat η.width r - headWin hFT η.period.toNat η.width r) i
      j ∈ centralOtherRaws (η.period.toNat + η.width))
    (d : ℕ) (hd : d < η.width + 1)
    (hcal : ∀ i, centralInfinity (η.period.toNat + η.width) ((((D.N.zeroModel - D.O.zeroModel) -
      (headWin hFT η.period.toNat η.width 1 - headWin hFrT η.period.toNat η.width 1)) *ᵥ
        tdVec η.width d hd (gapRow η.width (centralNativeCellProduct η))) i) < 1)
    (hlast : (headWin hHrT η.period.toNat η.width (1 + t) -
        headWin hFrT η.period.toNat η.width (1 + t)) *ᵥ
        (((ordinaryStrideShift CohField (η.width + 1) d -
            gapRow η.width (centralNativeCellProduct η) ⟨d, hd⟩ •
              ordinaryStrideShift CohField (η.width + 1) η.width) *
            (D.O.zeroModel - D.N.zeroModel) +
          connMat ((D.O.zeroModel - D.N.zeroModel) *ᵥ
            tdVec η.width d hd (gapRow η.width (centralNativeCellProduct η)))) *ᵥ
          (Pi.single (Fin.last η.width) 1 : Fin (η.width + 1) → CohField)) = 0) :
    ((D.N.zeroModel - D.O.zeroModel) *
          (ordinaryStrideShift CohField (η.width + 1) d -
            gapRow η.width (centralNativeCellProduct η) ⟨d, hd⟩ •
              ordinaryStrideShift CohField (η.width + 1) η.width) -
        connMat ((D.N.zeroModel - D.O.zeroModel) *ᵥ
          tdVec η.width d hd (gapRow η.width (centralNativeCellProduct η)))) *
      (headWin hHT η.period.toNat η.width r - headWin hFT η.period.toNat η.width r) = 0 := by
  have hF : IsConnectedSkew (η.compose C) := hη.1.isConnectedSkew_compose hC
  have hFr' : IsConnectedSkew (rotate (η.compose C)) := isConnectedSkew_rotate hF
  have hHr' : IsConnectedSkew (rotate H) := isConnectedSkew_rotate hH
  have hp0 : 0 < η.period.toNat := by have := hη.1.period_pos; omega
  have hT0 : PowerSeries.coeff 0 (centralNativeCellProduct η) = 1 := by
    have h := D.pd.hT
    rw [← h, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, D.pd.hg0, D.pd.hh0, mul_one]
  have hρw := gapRow_last (w := η.width) (centralNativeCellProduct η) hT0
  have hSpan := frame_span_eq hη.1 hC hFT
  have hs : 1 * η.period.toNat + 0 + (η.width + 1) ≤ n + 1 := grid_fit hη.1 hC hFT 1 (by omega)
  have htC : t < span C := by omega
  have htw : t * η.period.toNat + 0 + (η.width + 1) ≤ n + 1 := grid_fit hη.1 hC hFT t htC
  have hm : (1 + t) * η.period.toNat + 0 + (η.width + 1) ≤ n + 1 :=
    grid_fit hη.1 hC hFT (1 + t) (by omega)
  have hqt : (t - 1) * η.period.toNat < n + 1 := by
    have : (t - 1) * η.period.toNat ≤ t * η.period.toNat := Nat.mul_le_mul_right _ (by omega)
    omega
  have hwn : η.width ≤ n := by omega
  have hFrrT : (cellProfile (rotate (rotate (η.compose C)))).2.xi 0 = ((n + 1 : ℕ) : ℤ) := by
    rw [SkewGluing.rotate_rotate]; exact hFT
  have hHrrT : (cellProfile (rotate (rotate H))).2.xi 0 = ((n + 1 : ℕ) : ℤ) := by
    rw [SkewGluing.rotate_rotate]; exact hHT
  obtain ⟨fH, fHr, fF, fFr⟩ := f1
  obtain ⟨rH, rHr, rF, rFr⟩ := fr
  obtain ⟨u, hu⟩ := hdef
  obtain ⟨u', hu'⟩ := first_defect_rotate hF hH hwhole hFT hFrT hHT hHrT hs _ ⟨u, hu⟩
  have hrM : r < span C := by omega
  have hMr : span C - r = 1 + t := by omega
  have hrp : 0 < r * η.period.toNat := Nat.mul_pos (by omega) hp0
  have spF : span (η.compose C) = n + 1 := by
    have := (SkewRibbonPeriod.span_eq_xi_zero hF).trans hFT; exact_mod_cast this
  have spH : span H = n + 1 := by
    have := (SkewRibbonPeriod.span_eq_xi_zero hH).trans hHT; exact_mod_cast this
  have sF : span (η.compose C) = span C * η.period.toNat + η.width := by omega
  have sH : span H = span C * η.period.toNat + η.width := by omega
  have sFr : span (rotate (η.compose C)) = span C * η.period.toNat + η.width := by
    rw [span_rotate]; exact sF
  have sHr : span (rotate H) = span C * η.period.toNat + η.width := by
    rw [span_rotate]; exact sH
  -- the mirrored cuts of the node `r`
  have mir : ∀ X : Diagram, IsConnectedSkew X → span X = span C * η.period.toNat + η.width →
      FreeAt X η.period.toNat η.width r →
      HasPhysicalSquareCutBefore (rotate X) ((span C - r) * η.period.toNat) ∧
        HasPhysicalSquareCutBefore (rotate X) ((span C - r) * η.period.toNat + (η.width + 1)) := by
    intro X hX hsX hfX
    obtain ⟨c1, c2⟩ := freeAt_cuts hr hfX
    obtain ⟨m1, m2⟩ := cut_rotate_mirror hX hsX hrM.le hrp
    exact ⟨m1 c2, m2 c1⟩
  have cutsOf : ∀ X : Diagram, FreeAt X η.period.toNat η.width r →
      HasPhysicalSquareCutBefore X (r * η.period.toNat) ∧
        HasPhysicalSquareCutBefore X (r * η.period.toNat + (η.width + 1)) :=
    fun X h => freeAt_cuts hr h
  have hgH := padded_gauge_of_whole hHT hwn D.N.gauge (D.readH.gauge hHT).1
  have hhH := padded_gauge_rotate hH hHT hHrT hwn D.O.gauge (D.readHr.gauge hHrT).1
  have hgF := padded_gauge_of_whole hFT hwn D.N.gauge (D.readF.gauge hFT).1
  have hhF := padded_gauge_rotate hF hFT hFrT hwn D.O.gauge (D.readFr.gauge hFrT).1
  have tH := head_window_turn hH hSpan hp0 hr hrM hHT hHrT (cutsOf H rH).1 (cutsOf H rH).2
    (mir H hH sH rH).1 (mir H hH sH rH).2 D.N.gauge D.O.gauge hgH hhH
  have tF := head_window_turn hF hSpan hp0 hr hrM hFT hFrT (cutsOf _ rF).1 (cutsOf _ rF).2
    (mir _ hF sF rF).1 (mir _ hF sF rF).2 D.N.gauge D.O.gauge hgF hhF
  rw [hMr] at tH tF
  have hFrcoef : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile (rotate (rotate (η.compose
    C)))).2
      hFrrT).coefficients k = PowerSeries.coeff k (D.N.gauge : PowerSeries CohField) := by
    intro k hk
    rw [congrFun (wholeCap_coeff_congr SkewGluing.rotate_rotate hFrrT hFT) k]
    exact (D.readF.gauge hFT).1 k hk
  have hgFr := padded_gauge_of_whole hFrT hwn D.O.gauge (D.readFr.gauge hFrT).1
  have hhFr := padded_gauge_rotate hFr' hFrT hFrrT hwn D.N.gauge hFrcoef
  have tFr := head_window_turn hFr' (n := n) (M := span C) (w := η.width) hSpan hp0 hr hrM hFrT
    hFrrT
    (cutsOf _ rFr).1 (cutsOf _ rFr).2 (mir _ hFr' sFr rFr).1 (mir _ hFr' sFr rFr).2
    D.O.gauge D.N.gauge hgFr hhFr
  rw [hMr] at tFr
  have hD0 := D0_facts_of_turn D.N D.O D.pd.hg0 D.pdR.hg0 D.pd.hturnZ
  -- the windows of the half-turned reads at the grid `1 + t`
  have hFm : headWin hFrT η.period.toNat η.width (1 + t) = D.O.zeroModel := by
    rw [← tF, hFr]; exact frame_turn_zeroModel D.N D.O D.pd.hturnZ
  have hFrm : headWin hFrrT η.period.toNat η.width (1 + t) = D.N.zeroModel := by
    rw [← tFr, hFrr]; exact frame_turn_zeroModel_swap D.N D.O D.pd.hturnZ
  have hXK : ∀ i j, (headWin hHrT η.period.toNat η.width (1 + t) -
      headWin hFrT η.period.toNat η.width (1 + t)) i j ∈
        centralOtherRaws (η.period.toNat + η.width) := by
    rw [← tH, ← tF, ← ordinaryCapFrameTurn_sub]
    exact frameTurn_mem _ D.O.gauge D.N.gauge D.pdR.hgL' D.pd.hgL' _ hXr
  -- the first-grid statements of the half-turned reads
  have hwin1 : headWin hFrrT η.period.toNat η.width 1 = headWin hFT η.period.toNat η.width 1 :=
    headWin_congr SkewGluing.rotate_rotate hFrrT hFT _ _ _
  have hcal' : ∀ i, centralInfinity (η.period.toNat + η.width) ((((D.O.zeroModel - D.N.zeroModel) -
      (headWin hFrT η.period.toNat η.width 1 - headWin hFrrT η.period.toNat η.width 1)) *ᵥ
        tdVec η.width d hd (gapRow η.width (centralNativeCellProduct η))) i) < 1 := by
    intro i
    have e : (D.O.zeroModel - D.N.zeroModel) -
        (headWin hFrT η.period.toNat η.width 1 - headWin hFrrT η.period.toNat η.width 1) =
        -((D.N.zeroModel - D.O.zeroModel) -
          (headWin hFT η.period.toNat η.width 1 - headWin hFrT η.period.toNat η.width 1)) := by
      rw [hwin1]; abel
    rw [e, Matrix.neg_mulVec, Pi.neg_apply, Valuation.map_neg]
    exact hcal i
  have hΔ' : ∀ i, centralInfinity (η.period.toNat + η.width)
      (((headWin hHrT η.period.toNat η.width 1 - headWin hFrT η.period.toNat η.width 1) *ᵥ
        tdVec η.width d hd (gapRow η.width (centralNativeCellProduct η))) i) < 1 := by
    intro i
    rw [hu', vecMulVec_mulVec_td u' _ hρw, Pi.zero_apply]
    exact centralInfinity_zero_lt_one _
  -- no child of any of the four reads starts at `t p`
  have nH : ¬ PlacedPositiveComponent (chartBeta H) (t * η.period.toNat)
      (t * η.period.toNat + (η.period.toNat + η.width)) := by
    have := noStart_mirror hHr' sHr hp0 (by omega) hr hM rHr
    rwa [SkewGluing.rotate_rotate] at this
  have nHr : ¬ PlacedPositiveComponent (chartBeta (rotate H)) (t * η.period.toNat)
      (t * η.period.toNat + (η.period.toNat + η.width)) :=
    noStart_mirror hH sH hp0 (by omega) hr hM rH
  have nF : ¬ PlacedPositiveComponent (chartBeta (η.compose C)) (t * η.period.toNat)
      (t * η.period.toNat + (η.period.toNat + η.width)) := by
    have := noStart_mirror hFr' sFr hp0 (by omega) hr hM rFr
    rwa [SkewGluing.rotate_rotate] at this
  have nFr : ¬ PlacedPositiveComponent (chartBeta (rotate (η.compose C))) (t * η.period.toNat)
      (t * η.period.toNat + (η.period.toNat + η.width)) :=
    noStart_mirror hF sF hp0 (by omega) hr hM rF
  have nHrr : ¬ PlacedPositiveComponent (chartBeta (rotate (rotate H))) (t * η.period.toNat)
      (t * η.period.toNat + (η.period.toNat + η.width)) := by
    rw [SkewGluing.rotate_rotate]; exact nH
  have nFrr : ¬ PlacedPositiveComponent (chartBeta (rotate (rotate (η.compose C))))
      (t * η.period.toNat) (t * η.period.toNat + (η.period.toNat + η.width)) := by
    rw [SkewGluing.rotate_rotate]; exact nF
  -- the tangent identities of the frame at the grid `t`
  obtain ⟨hFt, hFrt⟩ := bounding_tangent_sources_data hη hph hq hC hC₂ hdis hne hH hwhole D hT0
    (t' := t) (by omega) htC htw hFT hFrT nF nFr
  obtain ⟨hHt, hHrt⟩ := bounding_tangents_mate hη hph hq hC hC₂ hdis hne hH hwhole hC₂' hdis' hne'
    hwhole' D Dm hOne hOneM hT0 (t' := t) (by omega) htC htw hFT hFrT hHT hHrT nH nHr hbz
  have hwinT : headWin hFrrT η.period.toNat η.width t = headWin hFT η.period.toNat η.width t :=
    headWin_congr SkewGluing.rotate_rotate hFrrT hFT _ _ _
  have hwinTH : headWin hHrrT η.period.toNat η.width t = headWin hHT η.period.toNat η.width t :=
    headWin_congr SkewGluing.rotate_rotate hHrrT hHT _ _ _
  have hpredN : ∀ d' (hd' : d' < η.width + 1), d' < η.width →
      headWin hHrT η.period.toNat η.width t *ᵥ
          tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) =
        headWin hFrT η.period.toNat η.width t *ᵥ
          tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) :=
    fun d' hd' hlt => (hHrt d' hd' hlt).trans (hFrt d' hd' hlt).symm
  have hpredO : ∀ d' (hd' : d' < η.width + 1), d' < η.width →
      headWin hHrrT η.period.toNat η.width t *ᵥ
          tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) =
        headWin hFrrT η.period.toNat η.width t *ᵥ
          tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) := by
    intro d' hd' hlt
    rw [hwinT, hwinTH]
    exact (hHt d' hd' hlt).trans (hFt d' hd' hlt).symm
  have hFrt' : ∀ d' (hd' : d' < η.width + 1), d' < η.width →
      headWin hFrrT η.period.toNat η.width t *ᵥ
          tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) =
        D.N.zeroModel *ᵥ tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) := by
    intro d' hd' hlt
    rw [hwinT]; exact hFt d' hd' hlt
  -- the cuts of the four half-turned reads at the grid `1` and at `(1 + t) p + w + 1`
  have c1 : ∀ X : Diagram, FreeAt X η.period.toNat η.width 1 →
      HasPhysicalSquareCutBefore X (1 * η.period.toNat) := fun X h => (freeAt_cuts le_rfl h).1
  have c2 : ∀ X : Diagram, IsConnectedSkew X → span X = span C * η.period.toNat + η.width →
      FreeAt X η.period.toNat η.width r →
      HasPhysicalSquareCutBefore (rotate X) ((1 + t) * η.period.toNat + η.width + 1) := by
    intro X hX hsX hfX
    have := (mir X hX hsX hfX).2
    rw [hMr] at this
    exact this
  have hc1rr : ∀ X : Diagram, FreeAt X η.period.toNat η.width 1 →
      HasPhysicalSquareCutBefore (rotate (rotate X)) (1 * η.period.toNat) := by
    intro X h
    rw [SkewGluing.rotate_rotate]; exact c1 X h
  have hwF : cellSchur (rotate (η.compose C)) = cellSchur (rotate (η.compose C)) := rfl
  have hwH : cellSchur (rotate H) = cellSchur (rotate (η.compose C)) := by
    rw [cellSchur_rotate, cellSchur_rotate]; exact hwhole.symm
  have eHx := readExc_mirror hη.1 hq hC hC₂' hdis' hne' hH hwhole' (t := t) (by omega) htC
    (Or.inr (Or.inr (Or.inl rfl))) hHr' hwH hHrT nHr htw hqt (c1 _ fHr) (c2 H hH sH rH)
  have eHrx := readExc_mirror hη.1 hq hC hC₂' hdis' hne' hH hwhole' (t := t) (by omega) htC
    (Or.inr (Or.inr (Or.inr rfl))) (isConnectedSkew_rotate hHr')
    (by rw [cellSchur_rotate]; exact hwH) hHrrT nHrr htw hqt (hc1rr _ fH) (c2 _ hHr' sHr rHr)
  have eFx := readExc_mirror hη.1 hq hC hC₂' hdis' hne' hH hwhole' (t := t) (by omega) htC
    (Or.inl rfl) hFr' hwF hFrT nFr htw hqt (c1 _ fFr) (c2 _ hF sF rF)
  have eFrx := readExc_mirror hη.1 hq hC hC₂' hdis' hne' hH hwhole' (t := t) (by omega) htC
    (Or.inr (Or.inl rfl)) (isConnectedSkew_rotate hFr')
    (by rw [cellSchur_rotate]) hFrrT nFrr htw hqt (hc1rr _ fF) (c2 _ hFr' sFr rFr)
  obtain ⟨cH, κH, rHx⟩ := eHx
  obtain ⟨cHr, κHr, rHrx⟩ := eHrx
  obtain ⟨cF, κF, rFx⟩ := eFx
  obtain ⟨cFr, κFr, rFrx⟩ := eFrx
  exact cells_exit_matrix (F := η.compose C) (H := H) (F' := rotate (η.compose C))
    (H' := rotate H) (M := span C) hF hH rfl rfl
    (by rw [cellSchur_rotate, cellSchur_rotate]; exact hwhole) hSpan hr hM hFT hFrT hHT hHrT hFrT
      hFrrT hHrT hHrrT hFr' hHr' hp0 ht2 (pred_mul_lt (by omega) hp0) hs htw hm
    cH cHr cF cFr (gapRow η.width (centralNativeCellProduct η)) hρw κH κHr κF κFr rHx rHrx rFx rFrx
    hpredN hpredO d hd (η.period.toNat + η.width) D.N D.O D.O D.N (gapRow_omits_of_pair D.pd) hXK
    (zero_diff_omits_of_pair D.pdR) hFrt hFrt' hFm hFrm hcal' hΔ' hlast (cutsOf H rH).1
    (cutsOf H rH).2 (mir H hH sH rH).1 (mir H hH sH rH).2 (cutsOf _ rF).1 (cutsOf _ rF).2
    (mir _ hF sF rF).1 (mir _ hF sF rF).2 D.N.gauge D.O.gauge hgH hhH hgF hhF hD0.2.2
    (neg_sub _ _).symm

theorem noBadZeroGrids_of_frame_runs_all {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C)
    (hH : IsConnectedSkew H) (hwhole : cellSchur (η.compose C) = cellSchur H)
    (hw : 0 < η.width) (D : CellsFrameData η s t C H)
    (hC2 : 2 ≤ C.card) (hdisc : HasDiscreteInterior C)
    (hintne : (SkewRibbonPeriod.interior C).Nonempty)
    (hC2' : 2 ≤ (rotate C).card) (hdisc' : HasDiscreteInterior (rotate C))
    (hintne' : (SkewRibbonPeriod.interior (rotate C)).Nonempty)
    (hwhole' : cellSchur (η.rotate.compose (rotate C)) = cellSchur (rotate H))
    (Dm : CellsFrameData η.rotate (η.widthZ - t) (η.widthZ - s) (rotate C) (rotate H))
    (hOne : NoBadOneAt' η s t C H)
    (hOneM : NoBadOneAt' η.rotate (η.widthZ - t) (η.widthZ - s) (rotate C) (rotate H))
    (hFHH : ∀ {n : ℕ} (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)),
      FourFreeAt (η.compose C) H η.period.toNat η.width 1 → 1 < span C →
      FreeHeadTangentNative (η.period.toNat + η.width) hHT D.N (centralNativeCellProduct η)
        η.period.toNat)
    (h1free : ∀ {n : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
      (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (b e : ℕ),
      IsMaximalZeroRun (hη.1.isConnectedSkew_compose hC) hFT hHT b e → 1 ≤ b →
      FourFreeAt (η.compose C) H η.period.toNat η.width 1)
    {L : ℕ} (hboards : ZeroRunBoardFacts D.N D.O L)
    (hkillM : ∀ {n : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
      (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (b e : ℕ),
      IsMaximalZeroRun (hη.1.isConnectedSkew_compose hC) hFT hHT b e → e < span C →
      TerminalKill L
        (headWin (rotate_top hH hHT) η.period.toNat η.width (1 + (span C - e)) -
          headWin (rotate_top (hη.1.isConnectedSkew_compose hC) hFT) η.period.toNat η.width
            (1 + (span C - e)))) :
    NoBadZeroGrids η C H := by
  classical
  have hF : IsConnectedSkew (η.compose C) := hη.1.isConnectedSkew_compose hC
  have hT0 := centralNativeCellProduct_coeff_zero D
  have hp0 : 0 < η.period.toNat := by have := hη.1.period_pos; omega
  apply noBadZeroGrids_of_zero_run_ingredients hη.1 hC hH hwhole D.N
    (fun hHT => (D.readH.gauge hHT).1) (fun hFT => (D.readF.gauge hFT).1)
  intro n hFT hHT b e hbe heM hbad hnb hne hnfree
  have hmax : IsMaximalZeroRun hF hFT hHT b e := ⟨hbe, heM, hbad, hnb, hne, hnfree⟩
  have hFrT := rotate_top hF hFT
  have hHrT := rotate_top hH hHT
  have hR : 1 ≤ e - b - 1 := by omega
  have hfit : ∀ g, 1 ≤ g → g ≤ b + (e - b - 1) → g * η.period.toNat + 0 + (η.width + 1) ≤ n + 1 :=
    fun g _ h => grid_fit hη.1 hC hFT g (by omega)
  have hfit' : ∀ g, 1 ≤ g → g < span C → g * η.period.toNat + 0 + (η.width + 1) ≤ n + 1 :=
    fun g _ h => grid_fit hη.1 hC hFT g h
  have hnode : ∀ g, b < g → g ≤ b + (e - b - 1) → FourFreeAt (η.compose C) H η.period.toNat
      η.width g := fun g h1 h2 => (isBadGrid_iff.mp (hbad g h1 (by omega)).1).1
  have h1C : 1 < span C := by omega
  have h1f : FourFreeAt (η.compose C) H η.period.toNat η.width 1 := by
    by_cases hb0 : b = 0
    · subst hb0
      exact hnode 1 (by omega) (by omega)
    · exact h1free hFT hHT b e hmax (by omega)
  have hzz : ∀ g, b < g → g ≤ b + (e - b - 1) → Xw C (g : ℤ) = 0 ∧ Yw C (g : ℤ) = 0 ∧
      Xw (rotate C) (g : ℤ) = 0 ∧ Yw (rotate C) (g : ℤ) = 0 := by
    intro g h1 h2
    have hz := hbad g h1 (by omega)
    have hn := hnode g h1 h2
    have hgC : g < span C := by omega
    have e1 := source_bit_of_free hη hph hq hC (by omega) hgC hF hn.2.2.1
    have e2 := source_bit_of_free_rotate hη hph hq hC (by omega) hgC hn.2.2.2
    exact ⟨hz.2.1, by rw [← e1]; exact hz.2.1, hz.2.2, by rw [← e2]; exact hz.2.2⟩
  obtain ⟨hzF, hzFr⟩ := source_zero_nodes hη hph hq hC hFT hFrT hfit (by omega) D.N D.O
    D.tableZ D.tableZR (D.readF.gauge hFT).1 (D.readFr.gauge hFrT).1 hzz
    (fun g h1 h2 => (hnode g h1 h2).2.2.1) (fun g h1 h2 => (hnode g h1 h2).2.2.2)
  obtain ⟨hXK, hD0K⟩ := run_membership_of_free_nodes hF hH hFT hFrT hHT hp0 hR hfit hnode D.N D.O
    D.pd.hw (D.readH.gauge hHT).1 (D.readF.gauge hFT).1 (D.readFr.gauge hFrT).1
    D.pd.hgL' D.pdR.hgL' hzF hzFr
  have hρK := gapRow_omits_of_pair D.pd
  have hwn : η.width + 1 ≤ n + 1 := by
    have := grid_fit hη.1 hC hFT 0 (by omega)
    simpa using this
  have hL0 : headWin hHT η.period.toNat η.width 0 = headWin hFT η.period.toNat η.width 0 :=
    (grid0_windows_of_frame hη hq hC hH hwhole D hFT hFrT hHT hHrT hwn).1
  have hR0 : headWin hHrT η.period.toNat η.width 0 = headWin hFrT η.period.toNat η.width 0 :=
    (grid0_windows_of_frame hη hq hC hH hwhole D hFT hFrT hHT hHrT hwn).2
  have hnc : NativeContactAt hFT hFrT η.period.toNat η.width (b + 1) :=
    nativeContactAt_of_grid0Rows hFT hFrT D.N D.O (hzF (b + 1) (by omega) (by omega))
      (hzFr (b + 1) (by omega) (by omega))
      (grid0Rows_of_frame hη hph hq hC hC.2.1 D hFT hFrT hwn)
  have tF := freeHeadTangent_source hη hph hq hC D hFT h1C h1f.2.2.1
  have tFr := freeHeadTangent_source_rotate hη hph hq hC D hFT hFrT h1C h1f.2.2.2
  have hcal := fun (d : ℕ) (hd : d < η.width + 1) =>
    first_grid_cal_lt_one_of_tangent hFT hFrT D.N D.O _ hT0 tF tFr d hd
  have hΔ := fun (d : ℕ) (hd : d < η.width + 1) =>
    first_grid_diff_lt_one_of_tangent hFT hHT D.N _ hT0 (hFHH hHT h1f h1C) tF d hd
  -- the first-grid defect is exact
  have hX1 : ∀ i j, (headWin hHT η.period.toNat η.width 1 -
      headWin hFT η.period.toNat η.width 1) i j ∈ centralOtherRaws (η.period.toNat + η.width) := by
    intro i j
    rw [Matrix.sub_apply]
    exact (centralOtherRaws _).sub_mem
      (free_head_window_omits (by omega) hp0 hH hHT (hfit' 1 le_rfl h1C) D.pd.hw D.N.gauge
        (D.readH.gauge hHT).1 D.pd.hgL' h1f.1 i j)
      (free_head_window_omits (by omega) hp0 hF hFT (hfit' 1 le_rfl h1C) D.pd.hw D.N.gauge
        (D.readF.gauge hFT).1 D.pd.hgL' h1f.2.2.1 i j)
  have hdef := first_defect_of_tangent hFT hHT _ hT0 hρK hX1 hΔ
  have hD0 := D0_facts_of_turn D.N D.O D.pd.hg0 D.pdR.hg0 D.pd.hturnZ
  have hgT : (↑(D.N.gauge * D.O.gauge) : PowerSeries CohField) =
      centralNativeCellProduct η := by rw [Units.val_mul]; exact D.pd.hT
  have hgT' : (↑(D.O.gauge * D.N.gauge) : PowerSeries CohField) =
      centralNativeCellProduct η := by rw [Units.val_mul, mul_comm]; exact D.pd.hT
  set ρ0 := gapRow η.width (centralNativeCellProduct η) with hρ0
  have hrint := run_hint_of_free_nodes hF hH hwhole hFT hFrT hHT hHrT hp0 hfit hnode h1f D.N D.O
    ρ0 hρK
    hD0K hXK hzF hzFr hcal hΔ
  have hrsame := run_hsame_of_free_nodes hF hH hwhole hFT hFrT hHT hHrT hp0 hR hfit hnode D.N D.O ρ0
    hzF hzFr hL0 hR0 hnc
  have hrcorner := run_hcorner_of_free_nodes_turn hF hH hwhole hFT hFrT hHT hHrT hw hfit hnode D.N
    D.O D.pd.hg0 D.pdR.hg0 D.pd.hturnZ hzF hzFr
  have hFt1 := source_tangent_first hη hph hq hC D hFT h1C h1f.2.2.1
  have hFrt1 := source_tangent_first_rotate hη hph hq hC D hFT hFrT h1C h1f.2.2.2
  -- the run ending at the last grid
  have hexitLast : e = span C → RunExitEq hFT hHT η.period.toNat η.width b (e - b - 1) D.N D.O ρ0
    := by
    intro hes d _ _ hR'
    have hrdef := first_defect_rotate hF hH hwhole hFT hFrT hHT hHrT (hfit' 1 le_rfl h1C) _ hdef
    have hSpan := frame_span_eq hη.1 hC hFT
    have hcuts : ∀ D' : Diagram, ∀ g, 1 ≤ g → FreeAt D' η.period.toNat η.width g →
        HasPhysicalSquareCutBefore D' (g * η.period.toNat + 0) ∧
          HasPhysicalSquareCutBefore D' (g * η.period.toNat + 0 + (η.width + 1)) := by
      intro D' g hg hD'
      obtain ⟨c1, c2⟩ := freeAt_cuts hg hD'
      exact ⟨by simpa only [Nat.add_zero] using c1,
        by simpa only [Nat.add_zero, Nat.add_assoc] using c2⟩
    have hl := hnode (b + (e - b - 1)) (by omega) le_rfl
    have hMr : span C - (b + (e - b - 1)) = 1 := by omega
    have c1 := hcuts H (b + (e - b - 1)) (by omega) hl.1
    have c2 := hcuts (η.compose C) (b + (e - b - 1)) (by omega) hl.2.2.1
    have c3 := hcuts (rotate H) 1 le_rfl h1f.2.1
    have c4 := hcuts (rotate (η.compose C)) 1 le_rfl h1f.2.2.2
    simp only [Nat.add_zero] at c1 c2 c3 c4
    have hwn' : η.width ≤ n := by omega
    exact last_defect_exit (M := span C) hR' hF hH hSpan hp0 (by omega) hFT hFrT hHT hHrT
      c1.1 c1.2 (by rw [hMr]; exact c3.1) (by rw [hMr]; exact c3.2) c2.1 c2.2
      (by rw [hMr]; exact c4.1) (by rw [hMr]; exact c4.2) D.N.gauge D.O.gauge
      (padded_gauge_of_whole hHT hwn' D.N.gauge (D.readH.gauge hHT).1)
      (padded_gauge_rotate hH hHT hHrT hwn' D.O.gauge (D.readHr.gauge hHrT).1)
      (padded_gauge_of_whole hFT hwn' D.N.gauge (D.readF.gauge hFT).1)
      (padded_gauge_rotate hF hFT hFrT hwn' D.O.gauge (D.readFr.gauge hFrT).1)
      D.N D.O _ hgT hD0.2.2 hrdef d
  -- the last-column input for the shifts `d ≥ L`
  have hLw := hboards.le
  have hsupp := hboards.supp
  have hturn' : ordinaryCapTurn D.N.zero.physicalInverse = D.O.zero.physicalInverse := by
    rw [← D.pd.hturnZ, cap_turn_turn']
  have hsupp' : ∀ a : Fin (η.width + 1), a.val + L < η.width →
      (D.O.zeroModel - D.N.zeroModel) a (Fin.last η.width) = 0 := by
    intro a ha
    have := hsupp a ha
    rw [Matrix.sub_apply] at this ⊢
    linear_combination -this
  have hlastE : ∀ d (hd : d < η.width + 1), L ≤ d → runK D.N D.O ρ0 d *ᵥ
      (Pi.single (Fin.last η.width) 1 : Fin (η.width + 1) → CohField) = 0 := by
    intro d hd hLd
    rw [runK_of_lt _ _ _ hd]
    exact Kd_last_col_zero_at D.N D.O D.pd.hg0 D.pdR.hg0 D.pd.hturnZ hLw hsupp d hd hLd ρ0
  have hlastX : ∀ d (hd : d < η.width + 1), L ≤ d →
      ((ordinaryStrideShift CohField (η.width + 1) d - ρ0 ⟨d, hd⟩ •
          ordinaryStrideShift CohField (η.width + 1) η.width) * (D.O.zeroModel - D.N.zeroModel) +
        connMat ((D.O.zeroModel - D.N.zeroModel) *ᵥ tdVec η.width d hd ρ0)) *ᵥ
        (Pi.single (Fin.last η.width) 1 : Fin (η.width + 1) → CohField) = 0 := by
    intro d hd hLd
    exact Kd_last_col_zero_at D.O D.N D.pdR.hg0 D.pd.hg0 hturn' hLw hsupp' d hd hLd ρ0
  -- the entering equation of a run with `1 ≤ b`, from its last-column input
  have hentG : 1 ≤ b → ∀ d (hd : d < η.width + 1),
      RunDiff hFT hHT η.period.toNat η.width b (e - b - 1) 1 *ᵥ
        (runK D.N D.O ρ0 d *ᵥ (Pi.single (Fin.last η.width) 1 : Fin (η.width + 1) → CohField)) = 0 →
      RunDiff hFT hHT η.period.toNat η.width b (e - b - 1) 1 * runK D.N D.O ρ0 d = 0 := by
    intro hb1 d hd hl
    rw [runDiff_one hFT hHT hR] at hl ⊢
    rw [runK_of_lt _ _ _ hd] at hl ⊢
    by_cases hb : b = 1
    · subst hb
      exact entering_one_of_free hF hH hwhole hFT hFrT hHT hHrT hp0 (hfit' 1 le_rfl h1C)
        (hfit' (1 + 1) (by omega) (by omega)) h1f (hnode (1 + 1) (by omega) (by omega))
        (centralNativeCellProduct η) hT0 hdef d hd (η.period.toNat + η.width) D.N D.O hρK
        (hXK (1 + 1) (by omega) (by omega)) hD0K hFt1 hFrt1 (hzF (1 + 1) (by omega) (by omega))
        (hzFr (1 + 1) (by omega) (by omega)) (hcal d hd) (hΔ d hd) hl
    · exact entering_far_of_facts hη hph hq hC hC2 hdisc hintne hH hwhole hC2' hdisc' hintne'
        hwhole' D Dm hOne hOneM (b := b) (by omega) (by omega) hFT hFrT hHT hHrT h1f
        (hnode (1 + b) (by omega) (by omega))
        (fun hb' hx hxr => hnb ⟨hb1, by omega, hb', hx, hxr⟩)
        (hzF (1 + b) (by omega) (by omega)) (hzFr (1 + b) (by omega) (by omega)) d hd
        (hXK (1 + b) (by omega) (by omega)) (hcal d hd) (hΔ d hd) hl
  -- the exit equation of a run with `e + 1 = M`, from the last-column input of the turned node
  have hexitG : e + 1 = span C → ∀ d (hd : d < η.width + 1),
      (headWin hHrT η.period.toNat η.width (1 + 1) - headWin hFrT η.period.toNat η.width (1 + 1)) *ᵥ
        (((ordinaryStrideShift CohField (η.width + 1) d - ρ0 ⟨d, hd⟩ •
            ordinaryStrideShift CohField (η.width + 1) η.width) *
            (D.O.zeroModel - D.N.zeroModel) +
          connMat ((D.O.zeroModel - D.N.zeroModel) *ᵥ tdVec η.width d hd ρ0)) *ᵥ
          (Pi.single (Fin.last η.width) 1 : Fin (η.width + 1) → CohField)) = 0 →
      runK' D.N D.O ρ0 d * RunDiff hFT hHT η.period.toNat η.width b (e - b - 1) (e - b - 1) = 0 :=
        by
    intro hel1 d hd hl
    have hr1 : 1 ≤ e - 1 := by omega
    have hRD : b + (e - b - 1) = e - 1 := by omega
    rw [runDiff_last hFT hHT hR, hRD, runK'_of_lt _ _ _ hd]
    exact exit_one_of_facts hη hq hC hH hwhole D hr1 (by omega) (frame_span_eq hη.1 hC hFT)
      hFT hFrT hHT hHrT h1f (hnode (e - 1) (by omega) (by omega)) hdef hFt1 hFrt1
      (hzF (e - 1) (by omega) (by omega)) (hzFr (e - 1) (by omega) (by omega))
      (hXK (e - 1) (by omega) (by omega)) d hd (hcal d hd) hl
  -- the exit equation of a run with `e + 2 ≤ M`, from the last-column input of the turned node
  have hexitFar : e + 2 ≤ span C → ∀ d (hd : d < η.width + 1),
      (headWin hHrT η.period.toNat η.width (1 + (span C - e)) -
          headWin hFrT η.period.toNat η.width (1 + (span C - e))) *ᵥ
        (((ordinaryStrideShift CohField (η.width + 1) d - ρ0 ⟨d, hd⟩ •
            ordinaryStrideShift CohField (η.width + 1) η.width) *
            (D.O.zeroModel - D.N.zeroModel) +
          connMat ((D.O.zeroModel - D.N.zeroModel) *ᵥ tdVec η.width d hd ρ0)) *ᵥ
          (Pi.single (Fin.last η.width) 1 : Fin (η.width + 1) → CohField)) = 0 →
      runK' D.N D.O ρ0 d * RunDiff hFT hHT η.period.toNat η.width b (e - b - 1) (e - b - 1) = 0 :=
        by
    intro hel2 d hd hl
    have hr1 : 1 ≤ e - 1 := by omega
    have hRD : b + (e - b - 1) = e - 1 := by omega
    rw [runDiff_last hFT hHT hR, hRD, runK'_of_lt _ _ _ hd]
    exact exit_far_of_facts hη hph hq hC hC2 hdisc hintne hH hwhole hC2' hdisc' hintne' hwhole'
      D Dm hOne hOneM (t := span C - e) (r := e - 1) hr1 (by omega) (by omega) hFT hFrT hHT hHrT h1f
      (hnode (e - 1) (by omega) (by omega))
      (notBad_reflected hη hph hq hC hH hwhole D (by omega) (by omega) hFT hFrT hHT hHrT hne)
      hdef (hzF (e - 1) (by omega) (by omega)) (hzFr (e - 1) (by omega) (by omega))
      (hXK (e - 1) (by omega) (by omega)) d hd (hcal d hd) hl
  -- the exit equation at the shifts `d ≥ L`
  have hexitGe : e < span C → ∀ d, L ≤ d → d < η.width →
      (∀ j ≤ (e - b - 1) + 1, ∀ a c : Fin (η.width + 1), a.val + (d + 1) ≤ c.val →
        RunDiff hFT hHT η.period.toNat η.width b (e - b - 1) j a c = 0) → 1 ≤ e - b - 1 →
      runK' D.N D.O ρ0 d * RunDiff hFT hHT η.period.toNat η.width b (e - b - 1) (e - b - 1) = 0 :=
        by
    intro hel d hLd hdw hceil hR'
    by_cases hel1 : e + 1 = span C
    · exact hexitG hel1 d (by omega) (by
        have := hlastX d (by omega) hLd
        rw [this, Matrix.mulVec_zero])
    · exact hexitFar (by omega) d (by omega) (by
        have := hlastX d (by omega) hLd
        rw [this, Matrix.mulVec_zero])
  have h0w' : (D.O.zeroModel - D.N.zeroModel) 0 (Fin.last η.width) = 0 := by
    have := hD0.1
    rw [Matrix.sub_apply] at this ⊢
    linear_combination -this
  -- the terminal kill of the first node of a run with `1 ≤ b`
  have hkillX1 : 1 ≤ b → 0 < L →
      TerminalKill L (headWin hHT η.period.toNat η.width (1 + b) -
        headWin hFT η.period.toNat η.width (1 + b)) := by
    intro hb1 hL0'
    obtain hL | ⟨s, hsw, hs1, hlr, hz, hne, hLs⟩ := hboards.cases'
    · omega
    · have hk := terminal_kill_of_run_equations (F := η.compose C) (H := H) (n := n)
        (p := η.period.toNat) (w := η.width) (L := L) (s := s) (r := e - b - 1)
        (fun j => b + j) (runRho ρ0) (runK D.N D.O ρ0) (runK' D.N D.O ρ0)
        (by omega) hL0' (by omega) hs1 hp0 hH hF hHT hFT
        (fun k hk => by
          rw [← congrFun (whole_cap_coefficients_eq hHT) k,
            ← congrFun (whole_cap_coefficients_eq hFT) k, (D.readH.gauge hHT).1 k (by omega),
            (D.readF.gauge hFT).1 k (by omega)])
        (by
          rw [← congrFun (whole_cap_coefficients_eq hHT) 0, (D.readH.gauge hHT).1 0 (Nat.zero_le _),
            PowerSeries.coeff_zero_eq_constantCoeff_apply, D.pd.hg0])
        D.N hlr hz hne D.pd.hg0 (D.readH.gauge hHT).1 (D.readF.gauge hFT).1
        (RunDiff hFT hHT η.period.toNat η.width b (e - b - 1))
        (by simp [RunDiff]) (by simp [RunDiff])
        (fun j h1 h2 => by
          simp [RunDiff, h1, h2])
        (fun d hLd hdw hceil hR' => by
          have hd : d < η.width + 1 := by omega
          refine hentG hb1 d hd ?_
          have := hlastE d hd hLd
          rw [this, Matrix.mulVec_zero])
        (fun d hLd hdw hceil hR' => by
          by_cases hel : e < span C
          · exact hexitGe hel d hLd hdw hceil hR'
          · exact hexitLast (by omega) d hdw hceil hR')
        (fun d hLd hdw j h1 h2 => hrint d hdw j h1 h2)
        (fun d hLd hdw j h1 => hrsame d hdw j h1)
        hrcorner
        (fun j h1 h2 => hfit _ (by omega) (by omega))
        (fun j h1 h2 => by omega)
        (fun j h1 h2 => (hnode (b + j) (by omega) (by omega)).1)
        (fun j h1 h2 => (hnode (b + j) (by omega) (by omega)).2.2.1)
        (fun j h1 h2 => hzF (b + j) (by omega) (by omega))
        (fun j h1 h2 i => source_zero_words hη hph hq hC (by omega) (by omega) D.N D.tableZ
          (hzz (b + j) (by omega) (by omega)).1 (hzz (b + j) (by omega) (by omega)).2.1 i)
      have := hk 1 le_rfl hR
      rwa [runDiff_one hFT hHT hR] at this
  have hent' : RunEnteringEq hFT hHT η.period.toNat η.width b (e - b - 1) D.N D.O ρ0 := by
    by_cases hb0 : b = 0
    · intro d _ _ hR'
      subst hb0
      exact first_defect_entering hR' hFT hHT D.N D.O D.O.gauge D.N.gauge _ hgT hD0.2.2 hdef d
    · intro d hdw hceil hR'
      have hd : d < η.width + 1 := by omega
      have hb1 : 1 ≤ b := by omega
      refine hentG hb1 d hd ?_
      by_cases hLd : L ≤ d
      · rw [hlastE d hd hLd, Matrix.mulVec_zero]
      · rw [runDiff_one hFT hHT hR, runK_of_lt _ _ _ hd]
        exact kill_Kd_last_col _ _ (hkillX1 hb1 (by omega)) hD0.1 hsupp ρ0 d hd
  have hexit' : RunExitEq hFT hHT η.period.toNat η.width b (e - b - 1) D.N D.O ρ0 := by
    by_cases hel : e < span C
    · intro d hdw hceil hR'
      by_cases hel1 : e + 1 = span C
      · have hd : d < η.width + 1 := by omega
        refine hexitG hel1 d hd ?_
        by_cases hLd : L ≤ d
        · rw [hlastX d hd hLd, Matrix.mulVec_zero]
        · have hkM := hkillM hFT hHT b e hmax hel
          rw [show span C - e = 1 by omega] at hkM
          exact kill_Kd_last_col _ _ hkM h0w' hsupp' ρ0 d hd
      · refine hexitFar (by omega) d (by omega) ?_
        by_cases hLd : L ≤ d
        · rw [hlastX d (by omega) hLd, Matrix.mulVec_zero]
        · exact kill_Kd_last_col _ _ (hkillM hFT hHT b e hmax hel) h0w' hsupp' ρ0 d (by omega)
    · exact hexitLast (by omega)
  exact ⟨runRho ρ0, runK D.N D.O ρ0, runK' D.N D.O ρ0, hent', hexit', hrint, hrsame, hrcorner⟩

/-- The one-entry beta diagram on `[0, 1]`. -/
def witE : BetaDiagram 1 where
  row _ := 1
  col _ := 0
  row_strictAnti := fun i j hij => by
    exact absurd hij (by have := Subsingleton.elim i j; subst this; exact lt_irrefl _)
  col_strictAnti := fun i j hij => by
    exact absurd hij (by have := Subsingleton.elim i j; subst this; exact lt_irrefl _)
  row_nonempty := fun _ => by norm_num

theorem witD_placed_two_three : PlacedPositiveComponent (chartBeta witD) 2 3 := by
  have hcard : Subsingleton (Fin (cellProfile witD).1) := by rw [witD_card]; infer_instance
  have hne : Nonempty (Fin (cellProfile witD).1) := ⟨⟨0, by rw [witD_card]; omega⟩⟩
  have hs : SkewCoframeRigidity.Coframe.span witE = 1 := by
    simp [SkewCoframeRigidity.Coframe.span, SkewCofactorIndependence.BetaDiagram.largestLabel, witE]
  refine ⟨0, witE, ⟨by norm_num, fun i hi => by omega⟩, rfl, by rw [hs], witD_cut 2 (Or.inl le_rfl),
    witD_cut 4 (Or.inr le_rfl), ?_⟩
  have : Unique {j : Fin (cellProfile witD).1 // 2 ≤ colPos (chartBeta witD) j ∧
      colPos (chartBeta witD) j ≤ 2 + SkewCoframeRigidity.Coframe.span witE} :=
    ⟨⟨hne.some, by rw [witD_colPos, hs]; omega⟩, fun a => Subtype.ext (Subsingleton.elim _ _)⟩
  refine ⟨⟨fun _ => default, fun _ => 0,
    fun i => Fin.eq_of_val_eq (by have := i.isLt; omega), fun a => Subsingleton.elim _ _⟩,
    fun i => ?_, fun i => ?_⟩
  · rw [witD_rowPos]; simp [witE]
  · rw [witD_colPos]; simp [witE]

/-- The smallest instance of the reflection: the half-turn of the witness carries a placed
component on `[1, 2]`. -/
theorem witD_rotate_placed : PlacedPositiveComponent (chartBeta (rotate witD)) 1 2 := by
  have h := placed_rotate witD_conn (by omega) witD_placed_two_three
  have hsp : span witD = 4 := by
    have := (SkewRibbonPeriod.span_eq_xi_zero witD_conn).trans witD_top
    exact_mod_cast this
  rw [hsp] at h
  exact h

/-- **The inputs of the zero-run theorem that are not derived from the frame, for the native
direction `N` of width `L`.**  `ZeroRunTail` without its `exit` field, which
`noBadZeroGrids_of_frame_runs_all` derives. -/
structure ZeroRunTailKill {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ} {C H : Diagram}
    (hC : IsConnectedSkew C) (hH : IsConnectedSkew H) (D : CellsFrameData η s t C H) (L : ℕ) :
    Prop where
  firstHead : ∀ {n : ℕ} (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)),
    FourFreeAt (η.compose C) H η.period.toNat η.width 1 → 1 < span C →
    FreeHeadTangentNative (η.period.toNat + η.width) hHT D.N (centralNativeCellProduct η)
      η.period.toNat
  firstFree : ∀ {n : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (b e : ℕ),
    IsMaximalZeroRun (hη.1.isConnectedSkew_compose hC) hFT hHT b e → 1 ≤ b →
    FourFreeAt (η.compose C) H η.period.toNat η.width 1
  killMirror : ∀ {n : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (b e : ℕ),
    IsMaximalZeroRun (hη.1.isConnectedSkew_compose hC) hFT hHT b e → e < span C →
    TerminalKill L
      (headWin (rotate_top hH hHT) η.period.toNat η.width (1 + (span C - e)) -
        headWin (rotate_top (hη.1.isConnectedSkew_compose hC) hFT) η.period.toNat η.width
          (1 + (span C - e)))

/-- A `ZeroRunTail` is a `ZeroRunTailKill`. -/
theorem ZeroRunTail.toKill {η : MarkedInner} {hη : η.IsLegalNonempty} {s t : ℤ} {C H : Diagram}
    {hC : IsConnectedSkew C} {hH : IsConnectedSkew H} {D : CellsFrameData η s t C H} {L : ℕ}
    (T : ZeroRunTail hη hC hH D L) : ZeroRunTailKill hη hC hH D L :=
  ⟨T.firstHead, T.firstFree, T.killMirror⟩

/-- **The zero-bit grid statement of a frame, with the terminal data of the native zero boards and
the exit equations derived.**  `noBadZeroGrids_of_frame_zero_runs` with `ZeroRunTail` replaced by
`ZeroRunTailKill`. -/
theorem noBadZeroGrids_of_frame_zero_runs_all {η : MarkedInner} (hη : η.IsLegalNonempty)
    {s t : ℤ} (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C H : Diagram}
    (hC : IsConnectedSkew C) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (η.compose C) = cellSchur H) (hw : 0 < η.width)
    (D : CellsFrameData η s t C H) (hC2 : 2 ≤ C.card) (hdisc : HasDiscreteInterior C)
    (hintne : (SkewRibbonPeriod.interior C).Nonempty)
    (hC2' : 2 ≤ (rotate C).card) (hdisc' : HasDiscreteInterior (rotate C))
    (hintne' : (SkewRibbonPeriod.interior (rotate C)).Nonempty)
    (hwhole' : cellSchur (η.rotate.compose (rotate C)) = cellSchur (rotate H))
    (Dm : CellsFrameData η.rotate (η.widthZ - t) (η.widthZ - s) (rotate C) (rotate H))
    (hOne : NoBadOneAt' η s t C H)
    (hOneM : NoBadOneAt' η.rotate (η.widthZ - t) (η.widthZ - s) (rotate C) (rotate H))
    (hspan : SpanningZeroWindows D)
    (T : ∀ {L : ℕ}, ZeroRunBoardFacts D.N D.O L → ZeroRunTailKill hη hC hH D L)
    (Tm : ∀ {L : ℕ}, ZeroRunBoardFacts Dm.N Dm.O L →
      ZeroRunTailKill hη.rotate (isConnectedSkew_rotate hC) (isConnectedSkew_rotate hH) Dm L) :
    NoBadZeroGrids η C H := by
  by_cases hc : D.N.zero.physicalInverse 0 (Fin.last η.width) = 0
  swap
  · exact hspan hc
  have hc' : D.O.zero.physicalInverse 0 (Fin.last η.width) = 0 := by
    rw [← zero_corner_eq_of_frame D]; exact hc
  rcases zeroRunBoardFacts_dichotomy D.N D.O hc hc' with ⟨L, hL⟩ | ⟨L, hL⟩
  · have tl := T hL
    exact noBadZeroGrids_of_frame_runs_all hη hph hq hC hH hwhole hw D hC2 hdisc hintne hC2' hdisc'
      hintne' hwhole' Dm hOne hOneM tl.firstHead tl.firstFree hL tl.killMirror
  · have hLm := ZeroRunBoardFacts.mirror D Dm hL
    have tl := Tm hLm
    have e1 : η.rotate.widthZ - (η.widthZ - s) = s := by rw [MarkedInner.widthZ_rotate]; ring
    have e2 : η.rotate.widthZ - (η.widthZ - t) = t := by rw [MarkedInner.widthZ_rotate]; ring
    have hwhole'' : cellSchur (η.rotate.rotate.compose (rotate (rotate C))) =
        cellSchur (rotate (rotate H)) := by
      rw [MarkedInner.rotate_rotate, SkewGluing.rotate_rotate, SkewGluing.rotate_rotate]
      exact hwhole
    have hOne'' : NoBadOneAt' η.rotate.rotate (η.rotate.widthZ - (η.widthZ - s))
        (η.rotate.widthZ - (η.widthZ - t)) (rotate (rotate C)) (rotate (rotate H)) := by
      rw [MarkedInner.rotate_rotate, e1, e2, SkewGluing.rotate_rotate, SkewGluing.rotate_rotate]
      exact hOne
    have key : NoBadZeroGrids η.rotate (rotate C) (rotate H) :=
      @noBadZeroGrids_of_frame_runs_all η.rotate hη.rotate _ _ (hη.isPhases_rotate hph)
      (by rwa [MarkedInner.period_rotate]) _ _ (isConnectedSkew_rotate hC)
      (isConnectedSkew_rotate hH)
      hwhole' (by rwa [MarkedInner.width_rotate]) Dm hC2' hdisc' hintne'
      (by rw [SkewGluing.rotate_rotate]; exact hC2)
      (by rw [SkewGluing.rotate_rotate]; exact hdisc)
      (by rw [SkewGluing.rotate_rotate]; exact hintne) hwhole'' D.mirrorMirror hOneM hOne''
      tl.firstHead tl.firstFree _ hLm tl.killMirror
    exact noBadZeroGrids_of_rotate hη hC hH hwhole key

end SkewRestorationBash
