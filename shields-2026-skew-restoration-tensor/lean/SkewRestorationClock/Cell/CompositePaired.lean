/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CompositePaired.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.SourceNeutralComposite
import SkewRestorationClock.Cell.SelectionsOfWords
import SkewRestorationClock.Cell.CopyStripHead

/-!
# The paired end equality of the heads of `K` for an arbitrary composite source

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy» (l. 586-589),
for a source that is any composite `ω ∘ A` with a connected outer `A`, ribbon or not:
`paired_cell_of_composite` is `paired_cell_of_words` with the source neutral heads supplied by
`sourceNeutral_of_legal` (the neutral step is a row strip through `ω`, `Cell/SourceNeutralComposite`),
so the cuts and the inclusions at an intermediate window of the source are not inputs.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words Matrix PowerSeries

/-- The series of the board of `ω ∘ A` is that of the proper board of a profile of its cells. -/
theorem boardW_cellProfile {ω : MarkedInner} {A : Diagram} {r : ℕ} (PF : Profile (r + 1))
    (hPF : PF.cells = ω.compose A) :
    boardW (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries =
      boardW (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries := by
  unfold bdL
  rw [cellProfile_of_cells PF hPF]

/-- **The paired end equality of the heads of `K`, for an arbitrary composite source** (tex l. 586-589).
`PF` is a profile of the source `ω ∘ A`, `PH` a mate of the same Schur function and span, `K` the cell
profile (span `p + w`).  The first and last windows of the mate are those of `K` (`hini`, `hterm`), the
series `W` of the source board agrees with that of `K` through degree `w`, and `K`, the mate have the
cuts of the windows. -/
theorem paired_cell_of_composite {p w : ℕ} {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : ω.period = p) (hwd : ω.width = w) (hf : 2 ≤ p) {A : Diagram} (hA : IsConnectedSkew A) {n n' k : ℕ} (PF : Profile n)
    (hn : 0 < n) (hPF : PF.cells = ω.compose A) (PH : Profile n') (K : Profile k)
    (hm : Prof.span PH = Prof.span PF) (hS : PF.schur = PH.schur)
    (hps : p + w = Prof.span K)
    {CH IH : Finset (Fin (Prof.span PF + 1))}
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH)
    (h0H : (0 : Fin (Prof.span PF + 1)) ∉ CH) (hlastH : Fin.last (Prof.span PF) ∉ IH)
    (c1 : IsCut (Prof.properPaddedInverse K) (w + 1))
    (c2 : IsCut (Prof.properPaddedInverse K) p)
    (cM : IsCut (hm ▸ Prof.properPaddedInverse PH) (w + 1))
    (cMT : IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (w + 1))
    (hini : ∀ j, j ≤ w → wordX PH.cells j = wordX K.cells j ∧
      wordY PH.cells j = wordY K.cells j)
    (hterm : ∀ j, j ≤ w → wordX PH.cells (span A * p + j) = wordX K.cells (p + j) ∧
      wordY PH.cells (span A * p + j) = wordY K.cells (p + j))
    (hW : ∀ i, i ≤ w →
      coeff i (boardW (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) =
        coeff i (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries)) :
    ∀ x, rhoRow w (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries) ⬝ᵥ x = 0 →
      InKe w (((headA (Prof.span K) w (Prof.properPaddedInverse K) jtSeries -
          headT (Prof.span K) w p (Prof.properPaddedInverse K) jtSeries) -
        adj (gram w (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries))
          (headA (Prof.span K) w (Prof.properPaddedInverse K) jtSeries -
            headT (Prof.span K) w p (Prof.properPaddedInverse K) jtSeries)) *ᵥ x) := by
  subst hwd
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  have hw := width_lt_of_legal hω hp
  have hspPF : Prof.span PF = span A * p + ω.width := by
    have := strip_span hω hp hA
    rwa [cellProfile_of_cells PF hPF] at this
  have hpos := Words.span_pos hA
  have hw0 : 0 < Prof.span PF := by rw [hspPF]; nlinarith
  have hbm : span A * p + ω.width = Prof.span PF := hspPF.symm
  have hpb : p ≤ span A * p := by nlinarith
  obtain ⟨hCF, hIF, hCT, hIT⟩ := selections_of_words PF PH K hm hw hpb hbm hps hH hlastH hini hterm
  obtain ⟨hnp, hnm⟩ := sourceNeutral_of_legal hω hp hf hA
  have hρ : rhoRow ω.width (boardW (Prof.span (cellProfile (ω.compose A)).2)
      (bdL (ω.compose A)) jtSeries) =
      rhoRow ω.width (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries) := by
    rw [boardW_cellProfile PF hPF]
    exact rhoRow_congr hW
  rw [hρ, neutralHead_eq_blk PF hPF, neutralHead_eq_blk PF hPF] at hnp
  rw [hρ, neutralHeadTurn_eq_blk PF hPF, neutralHeadTurn_eq_blk PF hPF] at hnm
  simp only [Nat.zero_mul] at hnp hnm
  exact paired_cell_of_windows PF PH K hm hS hw0 hbm hps hH h0H hlastH c1 c2 cM cMT hCF hIF hCT hIT
    hnp hnm

end SkewRestorationClock.Cell
