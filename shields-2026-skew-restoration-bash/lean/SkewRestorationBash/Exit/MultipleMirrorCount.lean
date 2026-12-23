/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED from SkewRestorationBash/CentralPlacedGeometry.lean (private
-- `connected_selected_flags_cross`).
import SkewRestorationBash.Exit.MultipleChildStencil
import SkewRestorationBash.Exit.MultipleInventory
import SkewRestorationBash.CentralPlacedGeometry

/-!
# The position-wise mirror count at the maximal child length

The cell mirror count is a statement about the coefficient of `z^q` in the paired whole-gradient
identity.  It holds at a block length `S` when every placed block of every reading ends by `a + S`
and all blocks of length `S` starting at `q` have one top quotient.  Both hold at the length of the
children of a maximal-span prime class: a component of the mate of span at least `p` is a child of
a component of the outer (`mate_high_component`), and Schur-equal blocks have equal top quotients.
This is `a27position:mirror-count` for the maximal selected prime; at `span Z0 = 1` it is the cell
count.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod (interior)
open SkewCoframeRigidity.Coframe (rowPos colPos topQuotient row_zero_eq)
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity (IsNorm)

theorem connected_selected_flags_cross' {n m q L : ℕ} (D : BetaDiagram (n + 1))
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

/-- The span ceiling and the common corner of the placed blocks of the maximal prime class. -/
theorem placed_stock_general {η : MarkedInner} (hη : η.IsLegal) {D X Z0 : Diagram}
    (hD : IsConnectedSkew D) (hD2 : 2 ≤ D.card) (hX : IsConnectedSkew X)
    (hwhole : cellSchur X = cellSchur (η.compose D))
    (hZ0 : Z0 ∈ edgeComponents (interior D))
    (hmax : ∀ Z ∈ edgeComponents (interior D), span Z ≤ span Z0)
    (huniq : ∀ Z ∈ edgeComponents (interior D), span Z = span Z0 →
      cellSchur (η.compose Z) = cellSchur (η.compose Z0)) :
    let S := span Z0 * η.period.toNat + η.width
    (∀ a b, PlacedPositiveComponent (chartBeta X) a b → b ≤ a + S) ∧
      (∀ q, CellSlotCorner (chartBeta X) q S (-(topQuotient (chartBeta (η.compose Z0)))⁻¹)) := by
  intro S
  have hSdef : S = span Z0 * η.period.toNat + η.width := rfl
  have hI := CornerGluing.IsSkew.interior hD.1
  have hZ0c := isConnectedSkew_component hI hZ0
  have hcZ0 := hη.isConnectedSkew_compose hZ0c
  have hpz := Int.toNat_of_nonneg hη.period_pos.le
  have hsp1 : 1 ≤ span Z0 := by have := SkewGluing.span_pos hZ0c; omega
  have hpS : η.period.toNat ≤ S := by
    have : η.period.toNat ≤ span Z0 * η.period.toNat := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hBound (a b : ℕ) (hP : PlacedPositiveComponent (chartBeta X) a b) : b ≤ a + S := by
    obtain ⟨m, E, he, en, hlen, ha, hb, e, hr, hc⟩ := hP
    by_cases hp : η.period.toNat ≤ SkewCoframeRigidity.Coframe.span E
    · have hsCut : HasPhysicalSquareCutBefore X
          (a + (SkewCoframeRigidity.Coframe.span E + 1)) := by
        change HasPhysicalSquareCutBefore X (b + 1) at hb
        have hLast : b + 1 = a + (SkewCoframeRigidity.Coframe.span E + 1) := by omega
        rwa [← hLast]
      obtain ⟨Y, hY, _, hSpan, _, _⟩ := central_actual_component_of_full_placement hX E he en rfl
        ha hsCut e hr hc
      have hpY : η.period.toNat ≤ span Y := by rw [hSpan]; exact hp
      obtain ⟨Z, hZ, -, hsp⟩ := mate_high_component hη hD hD2 hX hwhole hY hpY
      have hz := hmax Z hZ
      have : span Z * η.period.toNat ≤ span Z0 * η.period.toNat := Nat.mul_le_mul_right _ hz
      omega
    · omega
  refine ⟨hBound, ?_⟩
  intro q m E he en hlen e hr hc
  let T := SkewCoframeRigidity.Coframe.span E
  let B := chartBeta X
  have hT : T = S := by omega
  have hHi : rowPos B (e 0).val = q + T := by
    have h := hr 0
    rw [row_zero_eq E en] at h
    change rowPos (chartBeta X) (e 0).val = q + SkewCoframeRigidity.Coframe.span E
    omega
  have hPositive : colPos B (e 0).val < rowPos B (e 0).val := by
    have h := E.row_nonempty 0
    have hx := hr 0
    have hy := hc 0
    change colPos (chartBeta X) (e 0).val < rowPos (chartBeta X) (e 0).val
    omega
  have hcanon : ∃ a b, PlacedPositiveComponent B a b ∧ a ≤ colPos B (e 0).val ∧
      rowPos B (e 0).val ≤ b := by
    rcases proper_flag_in_canonical_block
      (SkewAreaInduction.profileBetaDiagram_connected (cellProfile X).2)
      (cellProfile X).2.zeta_last (e 0).val with hunit | hPlaced
    · exact ((ne_of_lt hPositive) hunit.1.symm).elim
    · exact hPlaced
  obtain ⟨a, b, hPlaced, hA, hB⟩ := hcanon
  have hmaxb := hBound a b hPlaced
  obtain ⟨_, _, _, _, _, ha₀, hb₀, _⟩ := hPlaced
  have haq : a ≤ q := by
    by_contra! hbad
    apply (connected_selected_flags_cross' B E he en (fun i => (e i).val)
      hr hc hbad (by omega))
    exact ha₀
  have hAq : a = q := by omega
  have hBq : b = q + T := by omega
  have ha : HasPhysicalSquareCutBefore X q := by
    change HasSquareCutBefore (rowPos B) (colPos B) a at ha₀
    rwa [hAq] at ha₀
  have hb : HasPhysicalSquareCutBefore X (q + (T + 1)) := by
    change HasSquareCutBefore (rowPos B) (colPos B) (b + 1) at hb₀
    rwa [hBq, Nat.add_assoc] at hb₀
  obtain ⟨Y, hY, hProf, hspan, _, _⟩ := central_actual_component_of_full_placement hX E he en rfl
    ha hb e hr hc
  have hpY : η.period.toNat ≤ span Y := by omega
  obtain ⟨Z, hZ, hsch, hsp⟩ := mate_high_component hη hD hD2 hX hwhole hY hpY
  have hsZ : span Z = span Z0 := by
    have h1 : span Z * η.period.toNat + η.width = span Z0 * η.period.toNat + η.width := by omega
    have hp0 : 0 < η.period.toNat := by have := hη.period_pos; omega
    exact Nat.eq_of_mul_eq_mul_right hp0 (Nat.add_right_cancel h1)
  have hco : cellSchur Y = cellSchur (η.compose Z0) := by
    rw [hsch]; exact huniq Z hZ hsZ
  have hYc := isConnectedSkew_component (CornerGluing.IsSkew.interior hX.1) hY
  have hquot := actual_cell_top_quotient_of_whole hYc hcZ0 hco
  have hBeta : topQuotient (chartBeta Y) = topQuotient E := by
    change topQuotient (profileBetaDiagram (cellProfile Y).2) = _
    rw [hProf, placed_profile_beta_eq]
  change -(topQuotient E)⁻¹ = -(topQuotient (chartBeta (η.compose Z0)))⁻¹
  rw [← hBeta, hquot]

/-- **`a27position:mirror-count` at the length of a maximal prime class.**  For a source
`F = η ∘ D`, a mate `H` and a component `Z0` of the outer's interior of maximal span whose class
`η ∘ Z0` is the only one of that span, the starts of blocks of length `span Z0 · p + w` satisfy the
mirror identity at every position.  With `span Z0 = 1` this is the pure-cell mirror count. -/
theorem placed_mirror_count_maximal {η : MarkedInner} (hη : η.IsLegal) {D F H Z0 : Diagram}
    (hD : IsConnectedSkew D) (hD2 : 2 ≤ D.card) (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hsource : cellSchur F = cellSchur (η.compose D)) (hwhole : cellSchur F = cellSchur H)
    (hZ0 : Z0 ∈ edgeComponents (interior D))
    (hmax : ∀ Z ∈ edgeComponents (interior D), span Z ≤ span Z0)
    (huniq : ∀ Z ∈ edgeComponents (interior D), span Z = span Z0 →
      cellSchur (η.compose Z) = cellSchur (η.compose Z0))
    {q : ℕ} (hq : q < span F) :
    let S := span Z0 * η.period.toNat + η.width
    cellStart (chartBeta H) S q + cellStart (chartBeta (rotate H)) S q =
      cellStart (chartBeta F) S q + cellStart (chartBeta (rotate F)) S q := by
  intro S
  have hZ0c := isConnectedSkew_component (CornerGluing.IsSkew.interior hD.1) hZ0
  have hSp : 0 < S := by
    have hsp1 : 1 ≤ span Z0 := by have := SkewGluing.span_pos hZ0c; omega
    have := hη.period_pos
    have hpz := Int.toNat_of_nonneg hη.period_pos.le
    have : 1 ≤ span Z0 * η.period.toNat := Nat.mul_pos (by omega) (by omega)
    omega
  by_cases hq₀ : q = 0
  · subst q
    simp only [cell_start_zero_outside _ (Or.inl rfl)]
  have hh : cellSchur H = cellSchur (η.compose D) := hwhole.symm.trans hsource
  let W := -(topQuotient (chartBeta (η.compose Z0)))⁻¹
  have hcZ0 := hη.isConnectedSkew_compose hZ0c
  have hTop : topQuotient (chartBeta (η.compose Z0)) ≠ 0 := by
    intro hz
    have h := connected_top_quotient_fresh_derivative
      (SkewAreaInduction.profileBetaDiagram_connected (cellProfile (η.compose Z0)).2)
    change _ = 1 at h
    rw [show topQuotient (profileBetaDiagram (cellProfile (η.compose Z0)).2) = 0 from hz,
      map_zero] at h
    exact zero_ne_one h
  have hW : W ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hTop)
  have hstock (X : Diagram) (hX : IsConnectedSkew X) (hXs : cellSchur X = cellSchur (η.compose D)) :=
    placed_stock_general hη hD hD2 hX hXs hZ0 hmax huniq
  have hst (X : Diagram) (hXd : X = F ∨ X = rotate F ∨ X = H ∨ X = rotate H) :
      (∀ a b, PlacedPositiveComponent (chartBeta X) a b → b ≤ a + S) ∧
        (∀ i, CellSlotCorner (chartBeta X) i S W) := by
    rcases hXd with h | h | h | h <;> rw [h]
    · exact hstock F hF hsource
    · exact hstock _ (isConnectedSkew_rotate hF) ((SkewGluing.cellSchur_rotate F).trans hsource)
    · exact hstock H hH hh
    · exact hstock _ (isConnectedSkew_rotate hH) ((SkewGluing.cellSchur_rotate H).trans hh)
  exact actual_cell_mirror_count hF hH hwhole (Nat.pos_of_ne_zero hq₀) hSp hq W hW
    (fun D' hD' => (hst D' hD').1) (fun D' hD' => (hst D' hD').2 q)

end SkewRestorationBash
