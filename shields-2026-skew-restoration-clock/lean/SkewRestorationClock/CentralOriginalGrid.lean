/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.CentralSourceVacancy
import SkewRestorationClock.CentralOccupiedGrid

/-!
# Both original pure-cell grid-cut families

The sampled source geometry excludes all other positive crossings. The
occupied case uses its own actual bordered inverse and the common native
paired product. The count-one branch subtracts that full stencil before
returning the square cut on the other directed reading.
-/

namespace SkewRestorationClock

open SkewGluing SkewRibbonPeriod
open SkewAreaInduction (HasDiscreteInterior profileBetaDiagram_connected)
open SkewCoframeRigidity.Coframe (topQuotientOf rowPos colPos)

/-- Both real grid-boundary families at every original coarse sector. The
same absolute source offset is compared in the four actual directed reads.
An occupied reading returns its private square, not an ambient square cut. -/
theorem original_pure_cell_all_grid_boundaries {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur (η.compose C) = cellSchur H)
    {j l : ℕ} (hj : j < span C) (hl : l = η.width + 1 ∨ l = η.period.toNat) :
    let F := η.compose C
    let q := j * η.period.toNat
    let S := η.period.toNat + η.width
    (GridBoundaryReturn F q S l ∧ GridBoundaryReturn (rotate F) q S l) ∧
      GridBoundaryReturn H q S l ∧ GridBoundaryReturn (rotate H) q S l := by
  classical
  let F := η.compose C
  let p := η.period.toNat
  let w := η.width
  let q := j * p
  let S := p + w
  let n := span F - 1
  let T := centralNativeCellProduct η
  let χ := topQuotientOf physicalLetters (chartBeta η.E)
  have hpcast : (p : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  have hp : 0 < p := by omega
  have hw : w < p := by
    have h : (η.width : ℤ) < η.period := hη.2.2.1.2
    dsimp only [w]
    omega
  have hl' : l = w + 1 ∨ l = p := hl
  have hℓ₀ : 0 < l := by rcases hl' with h | h <;> omega
  have hℓ₁ : l ≤ p := by rcases hl' with h | h <;> omega
  have hℓ₂ : l ≤ S + 1 := by dsimp only [S]; omega
  have hℓ₃ : S - l < p := by dsimp only [S]; rcases hl' with h | h <;> omega
  have hF := hη.isConnectedSkew_compose hC
  have hFr := isConnectedSkew_rotate hF
  have hHr := isConnectedSkew_rotate hH
  have hFpos : 1 ≤ span F := by exact_mod_cast (SkewGluing.span_pos hF)
  have hn : n + 1 = span F := Nat.sub_add_cancel hFpos
  have hFSpan : span F = span C * p + w := by
    have h := MarkedInner.span_compose hC hη
    rw [← hpcast] at h
    exact_mod_cast h
  have hLast : q + l ≤ span F := by
    have h : (j + 1) * p ≤ span C * p := Nat.mul_le_mul_right p (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h
    change q + p ≤ span C * p at h
    rw [hFSpan]
    omega
  have hqF : q < span F := by omega
  have hFTop : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ) := by
    rw [← span_eq_xi_zero hF, hn]
  have hFrTop : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ) := by
    rw [← span_eq_xi_zero hFr, span_rotate, hn]
  have hHS := span_eq_of_cellSchur_eq hF hH hwhole
  have hHTop : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ) := by
    rw [← span_eq_xi_zero hH, hn, hHS]
  have hHrTop : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ) := by
    rw [← span_eq_xi_zero hHr, span_rotate, hn, hHS]
  have hcount := original_pure_cell_mirror_count hη hC hC₂ hd hF hH rfl hwhole hqF
  have source (D : Diagram) (hD : D = F ∨ D = rotate F) (a b : ℕ)
      (hB : PlacedPositiveComponent (chartBeta D) a b) (ha : a < q + l) (hb : q + l ≤ b) :
      a = q ∧ b = q + S :=
    original_pure_cell_source_crossing_pair hη hq hC hC₂ hd hne hj hl D hD hB ha hb
  have cell (D : Diagram) (hD : D = F ∨ D = rotate F ∨ D = H ∨ D = rotate H)
      (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
      (hP : PlacedPositiveComponent (chartBeta D) q (q + S)) :
      CellSlotPrivateCut (chartBeta D) q S l ∧
      ∃ hw : q + (S + 1) ≤ n + 1, Nonempty (ActualGridCell (l := l) (p := p) hw
        (wholePhysicalCoframeCap (cellProfile D).2 hTop) T χ) := by
    rcases hD with rfl | rfl | rfl | rfl
    · exact central_pure_cell_occupied_grid hη hq hC hC₂ hd hne hF rfl hTop hl hP
    · exact central_pure_cell_occupied_grid hη hq hC hC₂ hd hne hFr
        (cellSchur_rotate F) hTop hl hP
    · exact central_pure_cell_occupied_grid hη hq hC hC₂ hd hne hH hwhole.symm hTop hl hP
    · exact central_pure_cell_occupied_grid hη hq hC hC₂ hd hne hHr
        ((cellSchur_rotate H).trans hwhole.symm) hTop hl hP
  have sourceReturn (D : Diagram) (hD : D = F ∨ D = rotate F)
      (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
      GridBoundaryReturn D q S l := by
    change if decide (PlacedPositiveComponent (chartBeta D) q (q + S)) then
      CellSlotPrivateCut (chartBeta D) q S l else HasPhysicalSquareCutBefore D (q + l)
    by_cases he : PlacedPositiveComponent (chartBeta D) q (q + S)
    · have hD' : D = F ∨ D = rotate F ∨ D = H ∨ D = rotate H := by
        rcases hD with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      have he' : decide (PlacedPositiveComponent (chartBeta D) q (q + S)) = true :=
        decide_eq_true he
      rw [ite_eq_left he']
      intro m E hE eN hLen e her hec
      exact (cell D hD' hTop he).1 (m := m) E hE eN hLen e her hec
    · have hcut := vacant_grid_cut_of_crossing_geometry (profileBetaDiagram_connected _)
        (cellProfile D).2.zeta_last he (source D hD)
      change HasPhysicalSquareCutBefore D (q + l) at hcut
      simpa [he] using hcut
  exact ⟨⟨sourceReturn F (Or.inl rfl) hFTop, sourceReturn (rotate F) (Or.inr rfl) hFrTop⟩,
    pure_cell_grid_cut_from_original hF hH hwhole hFTop hHTop hFrTop hHrTop
      hℓ₁ hℓ₂ hℓ₃ hLast T χ hcount source cell⟩

end SkewRestorationClock
