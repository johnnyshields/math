-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/EmptyParentSkewAssembly.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/EmptyParentSkewAssembly.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/EmptyParentSkewAssembly.lean (dependency closure of the cell admission)
import SkewPeriodComparison.CornerSpacingResponses
import SkewPeriodComparison.EmptyParentSkewQuotient

/-!
# The empty-ribbon parent branch

For an empty ribbon inner, the candidate corner has no scalar normalization factor.
The source mark prime has width not divisible by the candidate period, and hence cannot
occur among the candidate children. This gives the source row count in either width
ordering. The section grid then supplies the actual high current and the source-row
fraction, and the skew quotient gives two proper smaller charts in `prop:empty-parent-entry`.
-/

noncomputable section

namespace SkewPeriodComparison.EmptyParentSkewAssembly

section Corner

open CornerGluing CornerGluing.MarkedInner SkewCornerDescent.Matrix Finset

private theorem ribbon_profile_empty_corner {n : ℕ} (U : Profile n)
    (hU : SkewGluing.GaugeExample.IsRibbon U.cells) :
    cellSchur (diagramInterior U.cells) U.isSkew_cells.interior = 1 := by
  have hcard := card_eq_span_add_interior U.isSkew_cells
  have h := SkewRibbonPeriod.IsRibbon.card_eq_span hU
  change U.cells.card = span U.cells at h
  have hem : diagramInterior U.cells = ∅ := Finset.card_eq_zero.mp (by omega)
  have hE : IsSkew (∅ : Diagram) := by simp [IsSkew]
  exact (cellSchur_congr hem _ hE).trans (cellSchur_empty hE)

/-- In the ribbon-inner comparison the no-zero-join conclusion needs no width ordering
and no uniformity or ribbon hypothesis on the candidate's outer components. -/
private theorem source_rows_of_empty_ribbon {n : ℕ} (U : Profile n)
    (hU : SkewGluing.GaugeExample.IsRibbon U.cells) {ω : MarkedInner} (hω : ω.IsLegal)
    {D Y : Diagram} (hD : IsConnectedSkew D) (hY : IsConnectedSkew Y)
    (hD₂ : 2 ≤ D.card) (hY₂ : 2 ≤ Y.card) (hDis : HasDiscreteInterior D)
    (hW : 0 < ω.width) (hnd : ¬ span U.cells ∣ ω.width)
    (hPar : cellSchur (ω.compose D) (hω.connected_compose hD).1 =
      cellSchur ((emptyMarkH U.cells).compose Y)
        ((emptyMarkH_isLegal U.isConnectedSkew_cells).connected_compose hY).1) :
    (D.image Prod.fst).card = (diagramInterior D).card + 1 := by
  classical
  let η := emptyMarkH U.cells
  let hη := emptyMarkH_isLegal U.isConnectedSkew_cells
  let A := ω.normalA hω
  obtain ⟨hA, hsA⟩ := hω.normalA_irreducible_span hW
  have hEmpty : η.IsLegalEmpty := ⟨hη, rfl⟩
  have hScalar : η.transportScalar hη Y = 1 := by
    have hw : ¬ η.W.Nonempty := Finset.not_nonempty_empty
    have hE : η.E = U.cells := rfl
    simp only [transportScalar, normalTheta, normalA, normalB, normalC, dite_eq_right hw,
      hE, ribbon_profile_empty_corner U hU, one_pow, one_mul]
  have hNoChild : ¬ A ∣ η.childProduct hη Y hY.1 := by
    unfold childProduct
    apply hA.prime.not_dvd_finsetProd
    intro C _ hdvd
    have hC := isConnectedSkew_component hY.1.interior C.property
    have hir := hη.irreducible_child hY C.property
    have hass := hA.associated_of_dvd hir hdvd
    have hspan := polynomialSpan_eq_of_associated hir.ne_zero hass
    rw [hsA, polynomialSpan_cellSchur (hη.connected_compose hC)] at hspan
    have hspanZ := span_compose hC hη
    have hzero : (η.width : ℤ) = 0 := hEmpty.width_zero
    have hq : (span U.cells : ℤ) = η.period := hEmpty.span_eq
    rw [hzero, ← hq, add_zero] at hspanZ
    have hspanN : span (η.compose C.val) = span C.val * span U.cells := by
      exact_mod_cast hspanZ
    apply hnd
    rw [hspan, hspanN]
    exact dvd_mul_left _ _
  have hCorner := interiorSchur_eq_of_cellSchur_eq (hω.connected_compose hD)
    (hη.connected_compose hY) hPar
  rw [SkewPeriodComparison.corner_transport hω hD hD₂,
    SkewPeriodComparison.corner_transport hη hY hY₂, hScalar, one_mul] at hCorner
  let e := (D.image Prod.fst).card - 1 - ((diagramInterior D).image Prod.fst).card
  have he : e = 0 := by
    by_contra hne
    have hdvd : A ∣ ω.transportScalar hω D := by
      unfold transportScalar
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow_self A hne) _) _) _
    exact hNoChild (hCorner ▸ dvd_mul_of_dvd_left hdvd _)
  obtain ⟨hr, _, _⟩ := SkewPeriodComparison.discrete_interior_counts hD hDis
  have hb := (SkewPeriodComparison.corner_transport_exponents hD hD₂).1
  change (D.image Prod.fst).card - 1 - ((diagramInterior D).image Prod.fst).card = 0 at he
  omega

end Corner

open Finset SkewGluing SkewMarkedFactor SkewRibbonPeriod
open OutsideHighRay ProbeHighRayRealization

private abbrev corner (D : Diagram) : Lambda := cellSchur (CornerGluing.diagramInterior D)

private theorem period_nat_nondiv {a b p q : ℕ} (hb : 2 ≤ b) (hq : 0 < q)
    (hc : IsCoprime (a : ℤ) (b : ℤ)) (hClock : b * p = a * q) : ¬ q ∣ p := by
  rintro ⟨c, hc'⟩
  have he : b * c = a := by
    apply mul_right_cancel₀ hq.ne'
    calc
      _ = b * (q * c) := by ring
      _ = _ := by rwa [← hc']
  have hd : (b : ℤ) ∣ a := ⟨c, by exact_mod_cast he.symm⟩
  have hu := hc.symm.isUnit_of_dvd' (dvd_refl (b : ℤ)) hd
  rcases Int.isUnit_iff.mp hu with h | h <;> omega

private theorem span_compose_nat {ω : MarkedInner} (hω : ω.IsLegal) {D : Diagram}
    (hD : IsConnectedSkew D) : span (ω.compose D) = span D * ω.period.toNat + ω.width := by
  have h := MarkedInner.span_compose hD hω
  rw [← hω.period_toNat_cast] at h
  exact_mod_cast h

private theorem empty_period_span {n : ℕ} (U : CornerGluing.Profile n) :
    (emptyMarkH U.cells).period.toNat = span U.cells := by
  let η := emptyMarkH U.cells
  have hη : η.IsLegalEmpty := ⟨emptyMarkH_isLegal U.isConnectedSkew_cells, rfl⟩
  have h : (span U.cells : ℤ) = η.period := hη.span_eq
  rw [← hη.1.period_toNat_cast] at h
  exact_mod_cast h.symm

set_option maxHeartbeats 800000 in
-- The same span and section data are read in both chart representations.
/-- The empty-ribbon branch of `prop:empty-parent-entry` after inherited-child extraction.
The actual section grid, no-zero-join count, high current and quotient span are all derived.
The smaller mate has an actual proper empty chart; no literal chart on the source row
in the candidate gauge is asserted. -/
theorem empty_ribbon_skew_assembly {n a b : ℕ} {d : ℤ}
    (U : CornerGluing.Profile n) (hU : GaugeExample.IsRibbon U.cells)
    {ω : MarkedInner} {D Y V : Diagram}
    (hSource : (Chart.mk D ω).IsProperLegal) (hOrd : ω.IsOrdinary)
    (hCandidate : (Chart.mk Y (emptyMarkH U.cells)).IsProperLegal)
    (hPar : cellSchur (ω.compose D) = cellSchur ((emptyMarkH U.cells).compose Y))
    (hVmem : V ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior Y))
    (hIn : cellSchur ω.E = cellSchur ((emptyMarkH U.cells).compose V))
    (hDis : CornerGluing.HasDiscreteInterior D) (ht₀ : 0 < (CornerGluing.diagramInterior D).card)
    (hba : b < a) (hb : 2 ≤ b) (hd : 0 < d)
    (hcop : IsCoprime (a : ℤ) (b : ℤ))
    (hp : ω.period = a * d) (hq : (emptyMarkH U.cells).period = b * d) :
    let G := ω.compose (CornerGluing.horizontalRow (b + 1))
    ∃ B : Diagram, ∃ K : ℕ,
      (Chart.mk (CornerGluing.horizontalRow (b + 1)) ω).IsProperLegal ∧
      (Chart.mk B (emptyMarkH U.cells)).IsProperLegal ∧
      2 ≤ K ∧ span D = 1 + b * K ∧ span B = span V + a ∧
      cellSchur ((emptyMarkH U.cells).compose B) = cellSchur G ∧
      ((emptyMarkH U.cells).compose B).card = G.card ∧
      G.card ≤ (ω.compose D).card - ((b * ω.period.toNat) * (K - 1)) ∧
      G.card < (ω.compose D).card := by
  classical
  let η := emptyMarkH U.cells
  let q := span U.cells
  let p := ω.period.toNat
  let m := span V
  let G := ω.compose (CornerGluing.horizontalRow (b + 1))
  let hω : ω.IsLegal := hSource.2.2.2
  let hη : η.IsLegal := hCandidate.2.2.2
  have hηE : η.IsLegalEmpty := ⟨hη, rfl⟩
  have hηWidth : η.width = 0 := by
    have he : (η.width : ℤ) = 0 := hηE.width_zero
    exact_mod_cast he
  have hD : IsConnectedSkew D := hSource.1
  have hY : IsConnectedSkew Y := hCandidate.1
  have hV : IsConnectedSkew V :=
    CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hY.1) hVmem
  have ha : 0 < a := by omega
  have hqNat : η.period.toNat = q := empty_period_span U
  have hqPos : 0 < q := card_pos.mpr (U.isConnectedSkew_cells.2.1.image _)
  have hpPos : 0 < p := by
    have he : (0 : ℤ) < (p : ℤ) := by rw [hω.period_toNat_cast]; exact hω.period_pos
    exact_mod_cast he
  have hClockZ : (b : ℤ) * ω.period = (a : ℤ) * η.period := by rw [hp, hq]; ring
  have hClock : b * p = a * q := by
    rw [← hω.period_toNat_cast, ← hη.period_toNat_cast, hqNat] at hClockZ
    exact_mod_cast hClockZ
  have hClock' : b * ω.period.toNat = a * η.period.toNat := by rwa [hqNat]
  have hStrictZ : η.period < ω.period := by
    rw [hp, hq]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hba) hd
  have hStrict : q < p := by
    rw [← hω.period_toNat_cast, ← hη.period_toNat_cast, hqNat] at hStrictZ
    exact_mod_cast hStrictZ
  have hE : span ω.E = m * q := by
    calc
      _ = span (η.compose V) := span_eq_of_cellSchur_eq hω.1.1
        (hη.isConnectedSkew_compose hV) hIn
      _ = _ := by rw [span_compose_nat hη hV, hqNat, hηWidth, add_zero]
  have hL : p + ω.width = m * q := by
    have he := hω.1.span_eq
    rw [← hω.period_toNat_cast, hE] at he
    exact_mod_cast he.symm
  have hm₂ : 2 ≤ m := by
    by_contra! hn
    have he := Nat.mul_le_mul_right q (show m ≤ 1 by omega)
    rw [one_mul, ← hL] at he
    omega
  have hnd := period_nat_nondiv hb hqPos hcop hClock
  have hndW : ¬ q ∣ ω.width := by
    intro h
    have hm : q ∣ p + ω.width := by rw [hL]; exact dvd_mul_left _ _
    have he := Nat.dvd_sub hm h
    apply hnd
    rwa [Nat.add_sub_cancel] at he
  have hW : 0 < ω.width := Nat.pos_of_ne_zero fun h => hndW (h.symm ▸ dvd_zero q)
  obtain ⟨⟨W, P, hGrid, hB, hM, ht⟩, -⟩ :=
    CornerSpacingResponses.beta_grid_and_buffer hSource hCandidate hPar hIn.symm hDis
      ht₀ hVmem hb hd hcop hp hq
  let l (i : Fin (W.t + 1)) := W.k i
  let K : ℕ := ∑ i, l i
  have hK : 2 ≤ K := by
    have he := sum_le_sum (s := (univ : Finset (Fin (W.t + 1)))) (f := fun _ => 1)
      (g := l) (fun i _ => W.k_pos i)
    have he' : W.t + 1 ≤ K := by simpa [K] using he
    have := W.t_pos
    omega
  have hDspan : span D = 1 + b * K := by
    rw [OrdinaryNarrowFinish.source_span_on_grid W P
      (OutsideDeterminant.heightTwo_of_discrete P.translation P.diagram_eq hDis) hGrid]
    dsimp only [BandLattice.span, BandLattice.sink, BandLattice.source, K, l]
    rw [Fin.sum_univ_eq_sum_range, hB, hM]
  have hYspan : span Y = m + a * K := by
    apply mul_right_cancel₀ hqPos.ne'
    calc
      _ = span (η.compose Y) := by rw [span_compose_nat hη hY, hqNat, hηWidth, add_zero]
      _ = span (ω.compose D) :=
        (span_eq_of_cellSchur_eq (hω.isConnectedSkew_compose hD)
          (hη.isConnectedSkew_compose hY) hPar).symm
      _ = (m + a * K) * q := by
        rw [span_compose_nat hω hD, hDspan]
        change (1 + b * K) * p + ω.width = _
        calc
          _ = (p + ω.width) + (b * p) * K := by ring
          _ = _ := by rw [hL, hClock]; ring
  let ω' := toCornerMark ω
  let hω' := toCornerMark_isLegal hω
  let η' := CornerGluing.emptyMarkH U.cells
  let hη' := CornerGluing.emptyMarkH_isLegal U.isConnectedSkew_cells
  have hPar' : CornerGluing.cellSchur (ω'.compose D) (hω'.connected_compose hD).1 =
      CornerGluing.cellSchur (η'.compose Y) (hη'.connected_compose hY).1 := by
    rw [cornerCellSchur_eq, cornerCellSchur_eq, toCornerMark_compose]
    exact hPar
  have hRows := source_rows_of_empty_ribbon U hU hω' hD hY hSource.2.1 hCandidate.2.1
    hDis hW hndW hPar'
  have hl (i : Fin (W.t + 1)) : 0 < l i ∧ (P.length i : ℕ) = 1 + b * l i := by
    refine ⟨W.k_pos i, ?_⟩
    rw [hGrid.diagonal, hB, hM]
  obtain ⟨r, hr, hLen, hSum⟩ := EmptyParentCross.source_board_row_lengths P
    (hRows.trans (congrArg (· + 1) ht)) l hl (by rfl : ∑ i, l i = K)
  obtain ⟨R, hR, hRcard, hRrows, hRfun⟩ := EmptyParentCross.actual_source_regroup hDis
    (hRows.trans (congrArg (· + 1) ht)) ht hb P.profile P.translation P.diagram_eq r hr hLen hSum
  have hpQ : (0 : ℚ) < ω.period := by exact_mod_cast hω.period_pos
  obtain ⟨c, hc, hQuot⟩ := EmptyParentCross.regrouped_source_quotient hb hK hR hRcard hRrows
    hRfun hpQ (MixedLongIdentity.ordinary_long_phase_bound hω)
  obtain ⟨u, hu, hCurrent⟩ := EmptyParentCross.source_row_current hω hOrd hD hDis hb hK
    ht (ht ▸ ht₀) hDspan hc hQuot
  have hShiftBound : a * (K - 1) ≤ Y.card := by
    calc
      _ ≤ a * K := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ span Y := by rw [hYspan]; exact Nat.le_add_left _ _
      _ ≤ _ := Finset.card_image_le
  have hCross :
      let Q := (toCornerMark ω).compose (CornerGluing.horizontalRow (b + 1))
      let hQ := (toCornerMark_isLegal hω).isConnectedSkew_compose_horizontalRow_all
        (Nat.le_add_left 1 b)
      let β := (CornerGluing.emptyMarkH U.cells).rowSchur
        (CornerGluing.emptyMarkH_isLegal U.isConnectedSkew_cells)
      let K₀ := CornerGluing.cellSchur (CornerGluing.diagramInterior U.cells)
        U.isSkew_cells.interior
      ∃ F T : Lambda, T ≠ 0 ∧
        SquareCapRoot.normalizedRowEval β K₀ T *
            algebraMap Lambda (FractionRing Lambda) (CornerGluing.cellSchur Q hQ.1) =
          algebraMap Lambda (FractionRing Lambda)
            (CornerGluing.cellSchur (CornerGluing.diagramInterior Q) hQ.1.interior) *
            SquareCapRoot.normalizedRowEval β K₀ F := by
    by_cases hn : ω.width < span U.cells ∧ CornerGluing.diagramInterior V = ∅
    · exact EmptyParentCross.normalized_cross_of_sections U hω hOrd hW hn.1 hY
        hCandidate.2.1 hV hm₂ hn.2 hIn hDis hb ha hClock' W P hGrid hB hM ht hPar
    · exact EmptyParentCross.normalized_source_row_cross U hω hOrd hD hY hDis ht₀ hRows
        hb ha hK hClock' hDspan hShiftBound P.profile P.translation P.diagram_eq r hr hLen hSum hPar
  obtain ⟨F, T, hT, hFr⟩ := hCross
  have hLine : IsConnectedSkew (CornerGluing.horizontalRow (b + 1)) :=
    CornerGluing.isConnectedSkew_horizontalRow (Nat.le_add_left 1 b)
  have hG : IsConnectedSkew G := hω.isConnectedSkew_compose hLine
  let Q := ω'.compose (CornerGluing.horizontalRow (b + 1))
  have hQ : CornerGluing.IsConnectedSkew Q :=
    hω'.isConnectedSkew_compose_horizontalRow_all (Nat.le_add_left 1 b)
  have hQG : Q = G := toCornerMark_compose ω _
  have hS : CornerGluing.cellSchur Q hQ.1 = cellSchur G :=
    (CornerGluing.cellSchur_congr hQG hQ.1 hG.1).trans (skewCellSchur_eq_corner hG.1).symm
  have hI : CornerGluing.cellSchur (CornerGluing.diagramInterior Q) hQ.1.interior =
      corner G :=
    (CornerGluing.cellSchur_congr (congrArg CornerGluing.diagramInterior hQG)
      hQ.1.interior (CornerGluing.IsSkew.interior hG.1)).trans
        (skewCellSchur_eq_corner (CornerGluing.IsSkew.interior hG.1)).symm
  change _ * algebraMap Lambda (FractionRing Lambda) (CornerGluing.cellSchur Q hQ.1) =
    algebraMap Lambda (FractionRing Lambda)
      (CornerGluing.cellSchur (CornerGluing.diagramInterior Q) hQ.1.interior) * _ at hFr
  rw [hS, hI] at hFr
  have hGspan : span G = (m + a) * q := by
    rw [show G = ω.compose (CornerGluing.horizontalRow (b + 1)) from rfl,
      span_compose_nat hω hLine]
    change CornerGluing.span (CornerGluing.horizontalRow (b + 1)) * p + ω.width = _
    rw [CornerGluing.span_horizontalRow]
    calc
      _ = (p + ω.width) + b * p := by ring
      _ = _ := by rw [hL, hClock]; ring
  have hShift : 0 < (b * (K - 1)) * p := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hpPos
  obtain ⟨B, hB, hBspan, hB₂, hmEq, hCard, hArea, hStrictArea⟩ :=
    EmptyParentSkewQuotient.empty_ribbon_skew_quotient_entry U hU
      (hω.isConnectedSkew_compose hD) hG hY hCandidate.2.1 hShift (by omega : 2 ≤ m + a)
      hGspan hPar hu hCurrent F T hT hFr
  have hLine₂ : 2 ≤ (CornerGluing.horizontalRow (b + 1)).card := by
    rw [← rowCells_eq_horizontalRow, SkewGluing.card_rowCells]
    omega
  refine ⟨B, K, ⟨hLine, hLine₂, hSource.2.2.1, hω⟩,
    ⟨hB, hB₂, hCandidate.2.2.1, hη⟩, hK, hDspan, hBspan, hmEq, hCard, ?_, hStrictArea⟩
  rwa [show (b * ω.period.toNat) * (K - 1) = (b * (K - 1)) * p by dsimp [p]; ring]

end SkewPeriodComparison.EmptyParentSkewAssembly
