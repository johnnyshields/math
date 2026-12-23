-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/SeamSplit.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/SeamSplit.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/SeamSplit.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.SeamRows
import SkewRibbonPeriod.Reduction.LineEntry

/-!
# The outer factors of `lem:empty-seams`

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, proof of `lem:empty-seams`): "Opposite orientations cannot occur … Reading the
original rows then gives `eq:empty-outer-factors` … For the column orientation transpose both
whole actual charts."

`seam_outers`: for an original comparison with two empty marks and nondividing periods
`p = A g`, `q = B g`, the outers satisfy `|D| = μ B`, `|C| = μ A`; if `μ ≥ 2` they factor
as `D = T ∘_∅ V_B`, `C = T' ∘_∅ V_A` (`OuterLineSplit`), and if `μ = 1` they are lines of
`B` and `A` cells in the orientation of the two samples `A_0`, `B_0`.  The orientation comes
from coprime charts on the seam ribbons (`coprime_charts_axis`), so it is conditional on the
cited ribbon classification.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- The antitranspose of an empty horizontal composite. -/
theorem antitranspose_compose_emptyMarkH {X D : Diagram} (hX : IsConnectedSkew X)
    (hD : IsConnectedSkew D) :
    antitranspose ((emptyMarkH X).compose D) =
      (emptyMarkH (antitranspose X)).compose (antitranspose D) := by
  rw [antitranspose_compose_of_isLegal (emptyMarkH_isLegal hX) hD, emptyMarkH_anti hX]
  have := compose_emptyMarks_antitranspose (D := antitranspose D)
    (isConnectedSkew_antitranspose hD).2.1 (antitranspose X)
  rw [antitranspose_antitranspose] at this
  rw [this]

theorem isColumnDiagram_antitranspose {E : Diagram} (hrow : IsRowDiagram E) :
    IsColumnDiagram (antitranspose E) := by
  obtain ⟨r, hr⟩ := hrow
  refine ⟨-r, fun x hx => ?_⟩
  have := hr _ (mem_antitranspose'.mp hx)
  simp only [atVec] at this
  omega

theorem seam_schur_anti {X Y D C : Diagram} (hX : IsConnectedSkew X) (hY : IsConnectedSkew Y)
    (hD : IsConnectedSkew D) (hC : IsConnectedSkew C)
    (hs : cellSchur ((emptyMarkH X).compose D) = cellSchur ((emptyMarkH Y).compose C)) :
    cellSchur ((emptyMarkH (antitranspose X)).compose (antitranspose D)) =
      cellSchur ((emptyMarkH (antitranspose Y)).compose (antitranspose C)) := by
  rw [← antitranspose_compose_emptyMarkH hX hD, ← antitranspose_compose_emptyMarkH hY hC,
    cellSchur_antitranspose, cellSchur_antitranspose, hs]

theorem OuterLineSplit.of_antitranspose {D : Diagram} {B : ℕ}
    (h : OuterLineSplit (antitranspose D) B) : OuterLineSplit D B := by
  obtain ⟨T, V, v, hT, hTI, hT2, hV, hVl, hVB, hv⟩ := h
  refine ⟨antitranspose T, antitranspose V, atVec v, isConnectedSkew_antitranspose hT,
    (interior_antitranspose_eq_empty hT.1).2 hTI, by rw [card_antitranspose]; exact hT2,
    isConnectedSkew_antitranspose hV, isLine_antitranspose hVl,
    by rw [card_antitranspose]; exact hVB, ?_⟩
  have h1 : D = antitranspose (antitranspose D) := antitranspose_antitranspose.symm
  rw [h1, hv, antitranspose_translate, antitranspose_compose_emptyMarkH hV hT]

theorem card_eq_sum_rows {D : Diagram} (hD : IsConnectedSkew D) :
    D.card = ∑ i, (cellProfile D).2.r i := by
  obtain ⟨v, hv⟩ := hD.exists_translate_cells
  conv_lhs => rw [hv]
  rw [translate_card', Profile.card_cells]

/-- **A ribbon whose rows are divisible by `B`, with at least `2 B` cells, splits.** -/
theorem outerLineSplit_of_dvd {D : Diagram} (hD : IsConnectedSkew D) (hI : interior D = ∅)
    {B : ℕ} (hB : 2 ≤ B) (hd : ∀ i, B ∣ (cellProfile D).2.r i) (h2 : 2 * B ≤ D.card) :
    OuterLineSplit D B := by
  by_cases hn : 1 ≤ (cellProfile D).1
  · exact outerLineSplit_of_rows hD hI hB (Or.inl ⟨_, _, rfl, hn, hd⟩)
  · have hn0 : (cellProfile D).1 = 0 := by omega
    have hrows : numRows D = 1 := by have := (cellProfile_spec hD).1; omega
    have hDr := isRowDiagram_of_numRows_eq_one hrows
    have hc := card_eq_sum_rows hD
    obtain ⟨k, hk⟩ : B ∣ D.card := by rw [hc]; exact Finset.dvd_sum fun i _ => hd i
    refine row_split hD hDr hB ?_ hk
    by_contra hk2
    have : k ≤ 1 := by omega
    have : B * k ≤ B * 1 := Nat.mul_le_mul_left _ this
    omega

/-- The rows of a ribbon divisible by `B`, with exactly `B` cells: a row. -/
theorem isRow_of_dvd_card {D : Diagram} (hD : IsConnectedSkew D) {B : ℕ} (hB : 1 ≤ B)
    (hd : ∀ i, B ∣ (cellProfile D).2.r i) (hc : D.card = B) : IsRowDiagram D := by
  apply isRowDiagram_of_numRows_eq_one
  have h1 := (cellProfile_spec hD).1
  have hs := card_eq_sum_rows hD
  have hge : ∀ i, B ≤ (cellProfile D).2.r i := fun i =>
    Nat.le_of_dvd ((cellProfile D).2.r_pos i) (hd i)
  have : ((cellProfile D).1 + 1) * B ≤ D.card := by
    rw [hs]
    calc ((cellProfile D).1 + 1) * B = ∑ _i : Fin ((cellProfile D).1 + 1), B := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => hge i
  rw [hc] at this
  have : (cellProfile D).1 = 0 := by
    by_contra h
    have : 2 * B ≤ ((cellProfile D).1 + 1) * B := Nat.mul_le_mul_right _ (by omega)
    omega
  omega

/-- The two outers in one orientation, with rows divisible as in `eq:empty-outer-factors`. -/
structure SeamOuters (D C : Diagram) (A B : ℕ) : Prop where
  dvdD : ∀ i, B ∣ (cellProfile D).2.r i
  dvdC : ∀ j, A ∣ (cellProfile C).2.r j

/-- **The outers of `lem:empty-seams`.**  `|D| = μ B`, `|C| = μ A`, and either `μ ≥ 2` with both
outers factored, or `μ = 1` with `D`, `C` lines of `B` and `A` cells in one orientation. -/
theorem seam_outers (hRC : RibbonClassification) {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (c : Comparison n F H χ χ') (hnd : ¬ c.q ∣ c.p) (h1 : markKind χ.ω = .empty)
    (h2 : markKind χ'.ω = .empty) {A B g : ℕ} (hg : 0 < g) (hpA : c.p = A * g)
    (hqB : c.q = B * g) (hAB : Nat.Coprime A B) (hB : 2 ≤ B) (hBA : B < A) :
    ∃ μ : ℕ, 1 ≤ μ ∧ χ.D.card = μ * B ∧ χ'.D.card = μ * A ∧
      ((2 ≤ μ ∧ OuterLineSplit χ.D B ∧ OuterLineSplit χ'.D A) ∨
        (μ = 1 ∧ ((IsRowDiagram χ.D ∧ IsRowDiagram χ'.D ∧ IsRowDiagram (sampleOf χ.ω.E g) ∧
            IsRowDiagram (sampleOf χ'.ω.E g)) ∨
          (IsColumnDiagram χ.D ∧ IsColumnDiagram χ'.D ∧ IsColumnDiagram (sampleOf χ.ω.E g) ∧
            IsColumnDiagram (sampleOf χ'.ω.E g))))) := by
  obtain ⟨hs, rA, sA, rB, sB⟩ := seam_schur_eq c hnd h1 h2 hg hpA hqB hAB
  obtain ⟨hPE, hPU⟩ := emptyNatives_hasPHeights c hnd h1 h2 hg hpA hqB hAB
  set A₀ := sampleOf χ.ω.E g
  set B₀ := sampleOf χ'.ω.E g
  have hAc : IsConnectedSkew A₀ := (samples_sampleOf hPE.1 (GridFlat.of_hasPHeights hPE hg)).conn
  have hBc : IsConnectedSkew B₀ := (samples_sampleOf hPU.1 (GridFlat.of_hasPHeights hPU hg)).conn
  have cA : A₀.card = A := by rw [(interior_eq_empty_iff_card_eq_span hAc.1).1 rA, sA]
  have cB : B₀.card = B := by rw [(interior_eq_empty_iff_card_eq_span hBc.1).1 rB, sB]
  have hD := c.minF.1.1
  have hC := c.minH.1.1
  have hDI := c.ribbon
  have hCI := competing_outer_ribbon c hnd h1 h2 hg hpA hqB hAB
  -- the seam ribbons
  have hKF : IsConnectedSkew ((emptyMarkH A₀).compose χ.D) :=
    (isLegalEmpty_emptyMarkH hAc).1.isConnectedSkew_compose hD
  have hKH : IsConnectedSkew ((emptyMarkH B₀).compose χ'.D) :=
    (isLegalEmpty_emptyMarkH hBc).1.isConnectedSkew_compose hC
  have hKFI := (interior_compose_ribbon_inner_iff hAc rA hD).2 hDI
  -- card relation `|D| A = |C| B`
  have hcard : χ.D.card * A = χ'.D.card * B := by
    have e1 := card_compose_empty_ribbon_inner (ω := emptyMarkH A₀)
      (isRibbon_of_interior hAc rA) ⟨rfl, rfl, rfl⟩ hD.2.1
    have e2 := card_compose_empty_ribbon_inner (ω := emptyMarkH B₀)
      (isRibbon_of_interior hBc rB) ⟨rfl, rfl, rfl⟩ hC.2.1
    have := card_eq_of_cellSchur_eq hKF hKH.1 hs.symm
    change ((emptyMarkH A₀).compose χ.D).card = χ.D.card * A₀.card at e1
    change ((emptyMarkH B₀).compose χ'.D).card = χ'.D.card * B₀.card at e2
    rw [e1, e2, cA, cB] at this
    exact this.symm
  -- the orientation
  let ρ₁ : Chart := ⟨χ.D, emptyMarkH A₀⟩
  let ρ₂ : Chart := ⟨χ'.D, emptyMarkH B₀⟩
  have hρ₁ : ρ₁.IsProperLegal := ⟨hD, c.minF.1.2.1, by
    change 2 ≤ A₀.card; omega, emptyMarkH_isLegal hAc⟩
  have hρ₂ : ρ₂.IsProperLegal := ⟨hC, c.minH.1.2.1, by
    change 2 ≤ B₀.card; omega, emptyMarkH_isLegal hBc⟩
  have pA : ρ₁.period.toNat = A := by
    change (emptyMarkH A₀).period.toNat = A; rw [period_toNat_emptyMarkH hAc, sA]
  have pB : ρ₂.period.toNat = B := by
    change (emptyMarkH B₀).period.toNat = B; rw [period_toNat_emptyMarkH hBc, sB]
  have hax : SameAxis A₀ B₀ := coprime_charts_axis hRC hKF hKFI hKH hs hρ₁ hρ₂
    ⟨0, (SkewGluing.translate_zero).symm⟩ ⟨0, (SkewGluing.translate_zero).symm⟩
    (by rw [pA, pB]; exact hAB)
  -- rows divisible, in either orientation
  have key : ∀ (D' C' : Diagram), IsConnectedSkew D' → IsConnectedSkew C' →
      interior D' = ∅ → interior C' = ∅ → D'.card = χ.D.card → C'.card = χ'.D.card →
      (∀ i, B ∣ (cellProfile D').2.r i) → (∀ j, A ∣ (cellProfile C').2.r j) →
      (OuterLineSplit D' B → OuterLineSplit χ.D B) →
      (OuterLineSplit C' A → OuterLineSplit χ'.D A) →
      (IsRowDiagram D' → IsRowDiagram C' →
        (IsRowDiagram χ.D ∧ IsRowDiagram χ'.D ∧ IsRowDiagram A₀ ∧ IsRowDiagram B₀) ∨
          (IsColumnDiagram χ.D ∧ IsColumnDiagram χ'.D ∧ IsColumnDiagram A₀ ∧
            IsColumnDiagram B₀)) →
      ∃ μ : ℕ, 1 ≤ μ ∧ χ.D.card = μ * B ∧ χ'.D.card = μ * A ∧
        ((2 ≤ μ ∧ OuterLineSplit χ.D B ∧ OuterLineSplit χ'.D A) ∨
          (μ = 1 ∧ ((IsRowDiagram χ.D ∧ IsRowDiagram χ'.D ∧ IsRowDiagram A₀ ∧
              IsRowDiagram B₀) ∨
            (IsColumnDiagram χ.D ∧ IsColumnDiagram χ'.D ∧ IsColumnDiagram A₀ ∧
              IsColumnDiagram B₀)))) := by
    intro D' C' hD' hC' hD'I hC'I eD eC dD dC tD tC tR
    obtain ⟨μ, hμ⟩ : B ∣ D'.card := by
      rw [card_eq_sum_rows hD']; exact Finset.dvd_sum fun i _ => dD i
    have hμC : χ'.D.card = μ * A := by
      rw [eD] at hμ
      have : χ'.D.card * B = (μ * A) * B := by rw [← hcard, hμ]; ring
      exact Nat.eq_of_mul_eq_mul_right (by omega) this
    have hμ1 : 1 ≤ μ := by
      rcases Nat.eq_zero_or_pos μ with h | h
      · have := c.minF.1.2.1; rw [eD, hμ, h] at *; omega
      · exact h
    refine ⟨μ, hμ1, by rw [← eD, hμ, mul_comm], hμC, ?_⟩
    rcases Nat.lt_or_ge μ 2 with hlt | hge
    · have hμ1' : μ = 1 := by omega
      subst hμ1'
      refine Or.inr ⟨rfl, tR (isRow_of_dvd_card hD' (by omega) dD (by rw [hμ]; ring))
        (isRow_of_dvd_card hC' (by omega) dC (by rw [eC, hμC]; ring))⟩
    · refine Or.inl ⟨hge, tD (outerLineSplit_of_dvd hD' hD'I hB dD ?_),
        tC (outerLineSplit_of_dvd hC' hC'I (by omega) dC ?_)⟩
      · rw [hμ]; nlinarith
      · rw [eC, hμC]; nlinarith
  rcases hax with ⟨hAr, hBr⟩ | ⟨hAcol, hBcol⟩
  · obtain ⟨-, dD, dC⟩ := rows_dvd_of_seam hAc hAr hBc hBr (by omega) (by omega)
      (by rw [cA, cB]; exact hAB) hD hC hs
    rw [cB] at dD
    rw [cA] at dC
    exact key χ.D χ'.D hD hC hDI hCI rfl rfl dD dC id id (fun a b => Or.inl ⟨a, b, hAr, hBr⟩)
  · have hs' := seam_schur_anti hAc hBc hD hC hs
    have hAr := isRowDiagram_antitranspose hAcol
    have hBr := isRowDiagram_antitranspose hBcol
    obtain ⟨-, dD, dC⟩ := rows_dvd_of_seam (isConnectedSkew_antitranspose hAc) hAr
      (isConnectedSkew_antitranspose hBc) hBr (by rw [card_antitranspose]; omega)
      (by rw [card_antitranspose]; omega)
      (by rw [card_antitranspose, card_antitranspose, cA, cB]; exact hAB)
      (isConnectedSkew_antitranspose hD) (isConnectedSkew_antitranspose hC) hs'
    rw [card_antitranspose, cB] at dD
    rw [card_antitranspose, cA] at dC
    refine key _ _ (isConnectedSkew_antitranspose hD) (isConnectedSkew_antitranspose hC)
      ((interior_antitranspose_eq_empty hD.1).2 hDI) ((interior_antitranspose_eq_empty hC.1).2 hCI)
      (card_antitranspose _) (card_antitranspose _) dD dC OuterLineSplit.of_antitranspose
      OuterLineSplit.of_antitranspose (fun a b => Or.inr ⟨?_, ?_, hAcol, hBcol⟩)
    · have := isColumnDiagram_antitranspose a
      rwa [antitranspose_antitranspose] at this
    · have := isColumnDiagram_antitranspose b
      rwa [antitranspose_antitranspose] at this

end SkewRibbonPeriod
