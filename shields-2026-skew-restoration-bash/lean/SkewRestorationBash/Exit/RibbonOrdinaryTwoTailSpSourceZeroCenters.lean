/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpLiveSum
import SkewRestorationBash.Exit.RibbonOrdinaryAsymOpposite
import SkewRestorationBash.OrdinaryOneTailPhysicalReference

/-!
# The source caps at the root of the spanning zero board

The actual caps of the source keep every full row of the spanning zero board \(Z\) and every
column of the board; so at the root of \(Z\) the cap gauge is the coframe of \(Z\) through the
width, and the turned cap gauge is the coframe of its half-turn.  The product of the two gauges is
the product of the two coframes through the width.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField rowSet colSet)
open SkewRibbonPeriod (betaX betaY)

section SourceZeroCenters

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "incl" => algebraMap Low PhysicalCoframeField

/-- Seats whose labels are full rows of a connected diagram of span `w` are proper rows or the
terminal row of its board. -/
theorem tts_rows_subset_of_full {U : Diagram} (hU : IsConnectedSkew U) (hUw : span U = w)
    (S : Finset Seat) (hS : ∀ x ∈ S, (x.val : ℤ) ∈ ordinaryFullRows U) :
    S.map Fin.valEmbedding ⊆ insert w (rowSet (profileBetaDiagram (cellProfile U).2)) := by
  rw [← (OneTailClosedFlags.ofSpan U hU hUw).full_row_labels hU hUw]
  intro k hk
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hk
  refine Finset.mem_map.mpr ⟨x, ?_, rfl⟩
  have h : (x.val : ℤ) ∈ betaX U := by
    rw [asym_betaX_eq_fullRows hU]; exact hS x hx
  have h' := (OneTailClosedFlags.ofSpan U hU hUw).row_labels
  rw [← h'] at h
  obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp h
  have : y = x := Fin.ext (by exact_mod_cast hxy)
  exact this ▸ hy

/-- Nonzero seats whose labels are full columns of a connected diagram of span `w` are proper
columns of its board. -/
theorem tts_colset_subset_of_full {U : Diagram} (hU : IsConnectedSkew U) (hUw : span U = w)
    (T : Finset Seat) (hT : ∀ x : Seat, x ≠ 0 → (x.val : ℤ) ∈ ordinaryFullCols U → x ∈ T) :
    colSet (profileBetaDiagram (cellProfile U).2) ⊆ T.map Fin.valEmbedding := by
  intro k hk
  have hk' := hk
  rw [← (OneTailClosedFlags.ofSpan U hU hUw).proper_column_labels] at hk'
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hk'
  obtain ⟨hx0, hxc⟩ := Finset.mem_erase.mp hx
  refine Finset.mem_map.mpr ⟨x, hT x hx0 ?_, rfl⟩
  have h : (x.val : ℤ) ∈ betaY U := by
    rw [← (OneTailClosedFlags.ofSpan U hU hUw).col_labels]
    exact Finset.mem_image.mpr ⟨x, hxc, rfl⟩
  rw [asym_betaY_eq_fullCols hU] at h
  exact h

/-- **The source caps at the root of the spanning zero board.**  The cap gauge of each reading of
the source, specialized at the root of the zero board, has the coefficients of the coframe of the
zero board, respectively of its half-turn, through the width; hence the product of the two gauges
has those of the product of the coframes. -/
theorem tts_source_zero_centers {χ : Chart} {s t : ℤ} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hc₀ : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hc₁ : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    (αZ : markedCapLowerField χ.ω.width)
    (hαZ : noTailTopEval χ.ω.width (X - C αZ) =
      noTailPanelMonic (cellProfile (spZ χ.ω s t hTT.2.2)).2) :
    let A := OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hc₀
    let B := OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hc₁
    (∀ i : Fin (χ.ω.width + 1),
      algebraMap (markedCapLowerField χ.ω.width) PhysicalCoframeField
        (PowerSeries.coeff i.val (liveCapGaugeResidue αZ A.lowerInverse A.no_zero :
          PowerSeries (markedCapLowerField χ.ω.width))) =
      (cellPhysicalCoframe (spZ χ.ω s t hTT.2.2)).coeff i.val) ∧
    (∀ i : Fin (χ.ω.width + 1),
      algebraMap (markedCapLowerField χ.ω.width) PhysicalCoframeField
        (PowerSeries.coeff i.val (liveCapGaugeResidue αZ B.lowerInverse B.no_zero :
          PowerSeries (markedCapLowerField χ.ω.width))) =
      (cellPhysicalCoframe (rotate (spZ χ.ω s t hTT.2.2))).coeff i.val) ∧
    (∀ k ≤ χ.ω.width,
      algebraMap (markedCapLowerField χ.ω.width) PhysicalCoframeField
        (PowerSeries.coeff k ((liveCapGaugeResidue αZ A.lowerInverse A.no_zero :
            PowerSeries (markedCapLowerField χ.ω.width)) *
          (liveCapGaugeResidue αZ B.lowerInverse B.no_zero :
            PowerSeries (markedCapLowerField χ.ω.width)))) =
      (cellPhysicalCoframe (spZ χ.ω s t hTT.2.2) *
        cellPhysicalCoframe (rotate (spZ χ.ω s t hTT.2.2))).coeff k) := by
  obtain ⟨hZc, hZs, hZr, hZcol⟩ := spZ_spec χ.ω s t hTT.2.2
  generalize spZ χ.ω s t hTT.2.2 = Z at hZc hZs hZr hZcol hαZ ⊢
  intro A B
  have hωL : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hωL.nonemptyMark.2.1
  have hWr : IsConnectedSkew (rotate χ.ω.W) := isConnectedSkew_rotate hWc
  have hp2 : 2 ≤ χ.ω.period := by
    have h := hχ.1.two_le_period
    have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := hχ.1.2.2.2.period_toNat_cast
    rw [← hpZ]; exact_mod_cast h
  have hZw : span Z = χ.ω.width := hZs
  have hZrc : IsConnectedSkew (rotate Z) := isConnectedSkew_rotate hZc
  have hZrw : span (rotate Z) = χ.ω.width := span_rotate.trans hZw
  obtain ⟨-, hw0, -⟩ := ordinary_one_tail_original_grid hχ hW hI
    (isConnectedSkew_of_isSourceMinimal hχ) rfl
  obtain ⟨a, b, ha, hb, hA, hB, hAc, hBc⟩ :=
    two_tail_source_cap_flags hωL hHH hp2 hχ.1.1 hph hTT.2.1 hNF A B
  have hα : SkewCoframeRigidity.Coframe.topQuotientOf physicalCoframeLetters
      (profileBetaDiagram (cellProfile Z).2) = physicalCoframeLetters χ.ω.width -
        algebraMap (markedCapLowerField χ.ω.width) PhysicalCoframeField αZ :=
    ordinary_one_tail_physical_root (cellProfile Z).2 αZ hαZ
  have hαZr : noTailTopEval χ.ω.width (X - C αZ) =
      noTailPanelMonic (cellProfile (rotate Z)).2 := by
    rw [hαZ]
    exact (ordinary_no_tail_monic_of_connected_whole_eq hZrc hZc span_rotate
      (cellSchur_rotate Z)).symm
  have hα' : SkewCoframeRigidity.Coframe.topQuotientOf physicalCoframeLetters
      (profileBetaDiagram (cellProfile (rotate Z)).2) = physicalCoframeLetters χ.ω.width -
        algebraMap (markedCapLowerField χ.ω.width) PhysicalCoframeField αZ :=
    ordinary_one_tail_physical_root (cellProfile (rotate Z)).2 αZ hαZr
  have hWspan : span χ.ω.W = χ.ω.width := rfl
  -- rows and columns of the forward cap
  have hr : A.rows.map Fin.valEmbedding ⊆ insert χ.ω.width
      (rowSet (profileBetaDiagram (cellProfile Z).2)) := by
    apply tts_rows_subset_of_full hZc hZw
    intro x hx
    have hxC : x ∈ (OneTailClosedFlags.ofSpan χ.ω.W hWc hWspan).rows.erase a := by
      have h := hA.2.1
      change A.rows = _ at h
      rw [h] at hx; exact hx
    obtain ⟨hxa, hxC⟩ := Finset.mem_erase.mp hxC
    have hlab : (x.val : ℤ) ∈ betaX χ.ω.W := by
      rw [← (OneTailClosedFlags.ofSpan χ.ω.W hWc hWspan).row_labels]
      exact Finset.mem_image.mpr ⟨x, hxC, rfl⟩
    rw [asym_betaX_eq_fullRows hWc] at hlab
    rw [hZr, Finset.mem_erase]
    refine ⟨?_, hlab⟩
    intro h
    apply hxa
    exact Fin.ext (by exact_mod_cast h.trans ha.symm)
  have hc : colSet (profileBetaDiagram (cellProfile Z).2) ⊆ A.cols.map Fin.valEmbedding := by
    apply tts_colset_subset_of_full hZc hZw
    intro x hx0 hx
    have hxW : (x.val : ℤ) ∈ ordinaryFullCols χ.ω.W := by
      rw [hZcol] at hx
      exact (Finset.mem_erase.mp hx).2
    have hxc : x ∈ (OneTailClosedFlags.ofSpan χ.ω.W hWc hWspan).cols := by
      have h : (x.val : ℤ) ∈ betaY χ.ω.W := by rw [asym_betaY_eq_fullCols hWc]; exact hxW
      rw [← (OneTailClosedFlags.ofSpan χ.ω.W hWc hWspan).col_labels] at h
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp h
      exact (Fin.ext (by exact_mod_cast hxy) : y = x) ▸ hy
    have := (OneTailClosedFlags.ofSpan χ.ω.W hWc hWspan).proper_column_labels
    have h1 : Fin.valEmbedding x ∈ A.cols.map Fin.valEmbedding := by
      rw [hAc, ← this]
      exact Finset.mem_map.mpr ⟨x, Finset.mem_erase.mpr ⟨hx0, hxc⟩, rfl⟩
    exact (Finset.mem_map' _).mp h1
  -- rows and columns of the turned cap
  have hrt : B.rows.map Fin.valEmbedding ⊆ insert χ.ω.width
      (rowSet (profileBetaDiagram (cellProfile (rotate Z)).2)) := by
    apply tts_rows_subset_of_full hZrc hZrw
    intro x hx
    have hxC : x ∈ (OneTailClosedFlags.ofSpan (rotate χ.ω.W) hWr
        (span_rotate (D := χ.ω.W))).rows.erase b := by
      have h := hB.2.1
      change B.rows = _ at h
      rw [h] at hx; exact hx
    obtain ⟨hxb, hxC⟩ := Finset.mem_erase.mp hxC
    have hlab : (x.val : ℤ) ∈ betaX (rotate χ.ω.W) := by
      rw [← (OneTailClosedFlags.ofSpan (rotate χ.ω.W) hWr (span_rotate (D := χ.ω.W))).row_labels]
      exact Finset.mem_image.mpr ⟨x, hxC, rfl⟩
    rw [asym_betaX_eq_fullRows hWr, fullRows_rotate_iff hWc] at hlab
    rw [fullRows_rotate_iff hZc, hZs, hZcol, Finset.mem_erase]
    refine ⟨?_, hlab⟩
    intro h
    apply hxb
    apply Fin.ext
    have : (x.val : ℤ) = b.val := by
      have h2 : (span χ.ω.W : ℤ) - x.val = t := h
      rw [hb]
      omega
    exact_mod_cast this
  have hct : colSet (profileBetaDiagram (cellProfile (rotate Z)).2) ⊆
      B.cols.map Fin.valEmbedding := by
    apply tts_colset_subset_of_full hZrc hZrw
    intro x hx0 hx
    have hxW : (x.val : ℤ) ∈ ordinaryFullCols (rotate χ.ω.W) := by
      rw [fullCols_rotate_iff hWc]
      rw [fullCols_rotate_iff hZc, hZs, hZr] at hx
      exact (Finset.mem_erase.mp hx).2
    have hxc : x ∈ (OneTailClosedFlags.ofSpan (rotate χ.ω.W) hWr
        (span_rotate (D := χ.ω.W))).cols := by
      have h : (x.val : ℤ) ∈ betaY (rotate χ.ω.W) := by
        rw [asym_betaY_eq_fullCols hWr]; exact hxW
      rw [← (OneTailClosedFlags.ofSpan (rotate χ.ω.W) hWr
        (span_rotate (D := χ.ω.W))).col_labels] at h
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp h
      exact (Fin.ext (by exact_mod_cast hxy) : y = x) ▸ hy
    have := (OneTailClosedFlags.ofSpan (rotate χ.ω.W) hWr
      (span_rotate (D := χ.ω.W))).proper_column_labels
    have h1 : Fin.valEmbedding x ∈ B.cols.map Fin.valEmbedding := by
      rw [hBc, ← this]
      exact Finset.mem_map.mpr ⟨x, Finset.mem_erase.mpr ⟨hx0, hxc⟩, rfl⟩
    exact (Finset.mem_map' _).mp h1
  have hAc' := ordinary_one_tail_source_center_at_live_root A hZc hZw αZ hα hr hc
  have hBc' := ordinary_one_tail_source_center_at_live_root B hZrc hZrw αZ hα' hrt hct
  refine ⟨hAc', hBc', fun k hk => ?_⟩
  rw [PowerSeries.coeff_mul, Polynomial.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
  rw [map_mul]
  exact congrArg₂ (· * ·) (hAc' (⟨q.1, by omega⟩ : Fin (χ.ω.width + 1))) (hBc' (⟨q.2, by omega⟩ : Fin (χ.ω.width + 1)))

end SourceZeroCenters

end SkewRestorationBash
