/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/P4Source.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Probes.P4Reading
import SkewRestorationClock.Probes.CompositeData
import SkewRestorationClock.Ribbon.BoardsEqual

/-!
# The source board of the `p = 4`, `w = 1` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`).

The source `p4Src` is the composite `p4Mark' ∘ p4OuterS`.  `composite_data_of_coframe` and `p4'_coframe`
give, for its proper board transported to the span of the mate, `StripHyp` of both readings, the
stationarity `stp`, `stm` on the private windows, and `SourceCrossZero` at the head starts.  The head ends of
the free heads come from the heights of `p4OuterS`.  The values `χ` of the source and the mate at the span
agree, since the two profiles have the same Schur function (`p4Schur`).

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid SkewRestorationClock.Cell PowerSeries

/-- The transport of a board along an equality of spans. -/
def bcast {m₀ m : ℕ} (h : m₀ = m) (L : Matrix (Fin (m₀ + 1)) (Fin (m₀ + 1)) LambdaField) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField := h ▸ L

theorem bcast_eq {m₀ m : ℕ} (h : m₀ = m) (L : Matrix (Fin (m₀ + 1)) (Fin (m₀ + 1)) LambdaField) :
    bcast h L = h ▸ L := rfl

/-- Properties of a board transport along an equality of spans. -/
theorem cast_family {m₀ m : ℕ} (h : m₀ = m) (L : Matrix (Fin (m₀ + 1)) (Fin (m₀ + 1)) LambdaField)
    (Q : (m : ℕ) → Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField → Prop) (hQ : Q m₀ L) :
    Q m (bcast h L) := by
  subst h; exact hQ

/-- A property of the proper board of a composite, read at the profile with the same cells. -/
theorem q_of_cellProfile (Q : (m : ℕ) → Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField → Prop)
    {B : Diagram} {n : ℕ} {P : Profile n} (h : cellProfile B = ⟨n, P⟩)
    (H : Q (Prof.span (cellProfile B).2) (bdL B)) : Q (Prof.span P) (Prof.properPaddedInverse P) := by
  unfold bdL at H
  generalize cellProfile B = c at H h
  subst h
  exact H

theorem p4_hm : Prof.span p4Src = Prof.span p4Mate := p4Src_span.trans p4Mate_span.symm

/-- The proper board of the source, transported to the span of the mate. -/
noncomputable abbrev p4LF : Matrix (Fin (Prof.span p4Mate + 1)) (Fin (Prof.span p4Mate + 1))
    LambdaField := bcast p4_hm (Prof.properPaddedInverse p4Src)

theorem p4_cellProfile_src : cellProfile (p4Mark'.compose p4OuterS) = ⟨11, p4Src⟩ :=
  by rw [← p4Src_cells]; exact cellProfile_cells p4Src

theorem p4_cellProfile_mate : cellProfile (p4Mark'.compose p4OuterM) = ⟨11, p4Mate⟩ :=
  by rw [← p4Mate_cells]; exact cellProfile_cells p4Mate

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem p4_outer_facts :
    IsConnectedSkew p4OuterS ∧ span p4OuterS = 4 ∧ heightB p4OuterS 0 = 1 ∧ heightB p4OuterS 3 = 1 := by
  decide +kernel

/-- The strip data of a board, as one property of the board. -/
def p4SrcQ (m : ℕ) (X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) : Prop :=
  StripHyp (projOp m X jtSeries) (compN X) 4 1 4 ∧
  StripHyp (projOp m (antiT X) jtSeries) (compN (antiT X)) 4 1 4 ∧
  (∀ i ≤ 4 - 1, blk (projOp m X jtSeries) ((1 + 1) + i * 4) ((1 + 1) + i * 4) (4 - 1 - 2 + 1) =
    blk (projOp m X jtSeries) (1 + 1) (1 + 1) (4 - 1 - 2 + 1)) ∧
  (∀ i ≤ 4 - 1, blk (projOp m (antiT X) jtSeries) ((1 + 1) + i * 4) ((1 + 1) + i * 4)
      (4 - 1 - 2 + 1) =
    blk (projOp m (antiT X) jtSeries) (1 + 1) (1 + 1) (4 - 1 - 2 + 1)) ∧
  (∀ i ≤ 4, SourceCrossZero (projOp m X jtSeries) (projOp m (antiT X) jtSeries) (i * 4) 4)

/-- **The source data on the mate's index set.** -/
theorem p4_source_data : p4SrcQ (Prof.span p4Mate) p4LF := by
  obtain ⟨hS, hs, -, -⟩ := p4_outer_facts
  have hcR : IsConnectedSkew (skewOf [5] []) := p4'_row_words.1
  have base : p4SrcQ (Prof.span (cellProfile (p4Mark'.compose p4OuterS)).2)
      (bdL (p4Mark'.compose p4OuterS)) :=
    composite_data_of_coframe (ω := p4Mark') (p := 4) (M := 4) (N := 5) (A := p4OuterS)
      (Rrow := skewOf [5] []) (w := 1) p4Mark'_legal p4Mark'_period (by norm_num)
      p4Mark'_width (by norm_num) hS hs (by omega) hcR (by decide) (by omega) (by decide)
      (p4'_coframe hS (by omega))
  exact cast_family p4_hm (Prof.properPaddedInverse p4Src) p4SrcQ (q_of_cellProfile p4SrcQ p4_cellProfile_src base)

/-- `board_of_profile` with the transport `bcast`. -/
theorem board_of_profile_bcast {r : ℕ} (P : SkewGluing.Profile (r + 1)) (L : ℕ+)
    (hL : (L : ℕ) = SkewGluing.span P.cells) (k : ℕ) (hk : Prof.span P = k) :
    ∃ C I : Finset (Fin (k + 1)),
      IsPaddedInverse (mulMat k jtSeries) (bcast hk (Prof.properPaddedInverse P)) C I ∧
      (0 : Fin (k + 1)) ∉ C ∧ Fin.last k ∉ I ∧
      coeff k (valueV k (bcast hk (Prof.properPaddedInverse P)) jtSeries) =
        algebraMap Lambda LambdaField P.schur /
          algebraMap Lambda LambdaField (MvPolynomial.pderiv L P.schur) :=
  board_of_profile P L hL k hk

/-- **The source board on the mate's index set**: a padded inverse with the same value `χ` at the span. -/
theorem p4_board : ∃ CF IF : Finset (Fin (Prof.span p4Mate + 1)),
    IsPaddedInverse (mulMat (Prof.span p4Mate) jtSeries) p4LF CF IF ∧
      (0 : Fin (Prof.span p4Mate + 1)) ∉ CF ∧ Fin.last (Prof.span p4Mate) ∉ IF ∧
      coeff (Prof.span p4Mate) (valueV (Prof.span p4Mate) p4LF jtSeries) =
        coeff (Prof.span p4Mate) (valueV (Prof.span p4Mate) (Prof.properPaddedInverse p4Mate)
          jtSeries) := by
  have hs1 : SkewGluing.span p4Src.cells = 17 := by
    have h := Prof.span_cells (P := p4Src)
    have h2 := p4Src_span
    unfold Prof.span at h2
    omega
  have hs2 : SkewGluing.span p4Mate.cells = 17 := by
    have h := Prof.span_cells (P := p4Mate)
    have h2 := p4Mate_span
    unfold Prof.span at h2
    omega
  have hpos : 0 < SkewGluing.span p4Src.cells := by omega
  obtain ⟨CF, IF, hF, h0, hl, hχF⟩ := board_of_profile_bcast p4Src
    (⟨SkewGluing.span p4Src.cells, hpos⟩ : ℕ+) rfl (Prof.span p4Mate) p4_hm
  obtain ⟨CH, IH, hH, h0H, hlH, hχH⟩ := board_of_profile p4Mate
    (⟨SkewGluing.span p4Src.cells, hpos⟩ : ℕ+) (hs1.trans hs2.symm) (Prof.span p4Mate) rfl
  refine ⟨CF, IF, hF, h0, hl, ?_⟩
  have hχH' : coeff (Prof.span p4Mate) (valueV (Prof.span p4Mate) (Prof.properPaddedInverse p4Mate)
      jtSeries) = algebraMap Lambda LambdaField p4Mate.schur /
        algebraMap Lambda LambdaField (MvPolynomial.pderiv (⟨SkewGluing.span p4Src.cells, hpos⟩ : ℕ+)
          p4Mate.schur) := hχH
  rw [hχH', ← p4Schur]
  exact hχF

end SkewRestorationClock.Probes
