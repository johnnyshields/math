/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/PairedChartSource.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.CompositePaired
import SkewRestorationClock.Cell.TwoStartsChart

/-!
# The paired end equality of the heads of `K` for a chart source, up to translation

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy» (l.
586-589): "Apply the paired end equalities to obtain `π(Δ_+ + Δ_-)|_{R_0} = 0`", with the source
neutral head of a row strip through `ω` (`sourceNeutral_of_legal`), for any connected outer.

`paired_cell_of_composite` needs `PF.cells = ω.compose A` literally.  Here the source profile `PF`
may be any translate: `paired_cell_of_composite_translate` (`PF.cells = translate v (ω.compose
A)`), and `paired_cell_of_chart_source` for a proper legal chart `χ` of pitch `p` of a diagram `F`
that is a translate of `PF.cells`.  The proofs are those of `paired_cell_of_composite`, with the
identification `cellProfile (ω.compose A) = ⟨r + 1, PF⟩` taken from the translation
(`cellProfile_translate`).  The conclusion is \(\pi(\Delta-\Delta^*)|_{R_0}=0\), i.e.
\(\pi(\Delta_++\Delta_-)|_{R_0}=0\) for
\(\Delta_+=A-T\), \(\Delta_-=-\Delta_+^*\).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words Matrix PowerSeries

theorem cellProfile_of_translate {ω : MarkedInner} {A : Diagram} {r : ℕ} {PF : Profile (r + 1)}
    (hω : ω.IsLegal) (hA : IsConnectedSkew A) (v : ℤ × ℤ)
    (hPF : PF.cells = translate v (ω.compose A)) :
    cellProfile (ω.compose A) = ⟨r + 1, PF⟩ := by
  have hB : IsConnectedSkew (ω.compose A) := hω.isConnectedSkew_compose hA
  rw [← cellProfile_translate hB v, ← hPF]
  exact cellProfile_cells PF

theorem boardW_cellProfile_of_eq {ω : MarkedInner} {A : Diagram} {r : ℕ} {PF : Profile (r + 1)}
    (e : cellProfile (ω.compose A) = ⟨r + 1, PF⟩) :
    boardW (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries =
      boardW (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries := by
  unfold bdL
  rw [e]

theorem neutralHead_eq_blk_of_eq {ω : MarkedInner} {R : Diagram} {r : ℕ} {PF : Profile (r + 1)}
    (e : cellProfile (ω.compose R) = ⟨r + 1, PF⟩) (p a : ℕ) :
    neutralHead ω R p a = Operators.blk
      (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) (a * p) (a * p)
      (ω.width + 1) := by
  unfold neutralHead bdL
  rw [e]

theorem neutralHeadTurn_eq_blk_of_eq {ω : MarkedInner} {R : Diagram} {r : ℕ} {PF : Profile (r + 1)}
    (e : cellProfile (ω.compose R) = ⟨r + 1, PF⟩) (p a : ℕ) :
    neutralHeadTurn ω R p a = Operators.blk
      (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) (a * p) (a * p)
      (ω.width + 1) := by
  unfold neutralHeadTurn bdL
  rw [e]

/-- **The paired end equality of the heads of `K`, for a source that is a translate of an arbitrary
composite** (tex l. 586-589).  `PF` is a profile of a translate of the source `ω ∘ A`, `PH` a mate
of the same Schur function and span, `K` the cell profile (span `p + w`).  The first and last
windows of the mate are those of `K` (`hini`, `hterm`), the series `W` of the source board agrees
with that of `K` through degree `w`, and `K`, the mate have the cuts of the windows. -/
theorem paired_cell_of_composite_translate {p w : ℕ} {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : ω.period = p) (hwd : ω.width = w) (hf : 2 ≤ p) {A : Diagram}
    (hA : IsConnectedSkew A) {n n' k : ℕ} (PF : Profile n)
    (hn : 0 < n) (v : ℤ × ℤ) (hPF : PF.cells = translate v (ω.compose A))
    (PH : Profile n') (K : Profile k)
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
  have e : cellProfile (ω.compose A) = ⟨r + 1, PF⟩ := cellProfile_of_translate hω hA v hPF
  have hw := width_lt_of_legal hω hp
  have hspPF : Prof.span PF = span A * p + ω.width := by
    have := strip_span hω hp hA
    rwa [e] at this
  have hpos := Words.span_pos hA
  have hw0 : 0 < Prof.span PF := by rw [hspPF]; nlinarith
  have hbm : span A * p + ω.width = Prof.span PF := hspPF.symm
  have hpb : p ≤ span A * p := by nlinarith
  obtain ⟨hCF, hIF, hCT, hIT⟩ := selections_of_words PF PH K hm hw hpb hbm hps hH hlastH hini hterm
  obtain ⟨hnp, hnm⟩ := sourceNeutral_of_legal hω hp hf hA
  have hρ : rhoRow ω.width (boardW (Prof.span (cellProfile (ω.compose A)).2)
      (bdL (ω.compose A)) jtSeries) =
      rhoRow ω.width (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries) := by
    rw [boardW_cellProfile_of_eq e]
    exact rhoRow_congr hW
  rw [hρ, neutralHead_eq_blk_of_eq e, neutralHead_eq_blk_of_eq e] at hnp
  rw [hρ, neutralHeadTurn_eq_blk_of_eq e, neutralHeadTurn_eq_blk_of_eq e] at hnm
  simp only [Nat.zero_mul] at hnp hnm
  exact paired_cell_of_windows PF PH K hm hS hw0 hbm hps hH h0H hlastH c1 c2 cM cMT hCF hIF hCT hIT
    hnp hnm

/-- **The paired end equality of the heads of `K` for a proper legal chart source over any connected
outer.**  `χ` is a proper legal chart of pitch `p` and width `w` of a diagram `F` that is a
translate of `PF.cells`; the outer `χ.D` is any connected outer, ribbon or not. -/
theorem paired_cell_of_chart_source {F : Diagram} {χ : Chart} {p w : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hwd : χ.ω.width = w) {n n' k : ℕ}
    (PF : Profile n) (hn : 0 < n) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (PH : Profile n') (K : Profile k)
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
    (hterm : ∀ j, j ≤ w → wordX PH.cells (span χ.D * p + j) = wordX K.cells (p + j) ∧
      wordY PH.cells (span χ.D * p + j) = wordY K.cells (p + j))
    (hW : ∀ i, i ≤ w →
      coeff i (boardW (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) =
        coeff i (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries)) :
    ∀ x, rhoRow w (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries) ⬝ᵥ x = 0 →
      InKe w (((headA (Prof.span K) w (Prof.properPaddedInverse K) jtSeries -
          headT (Prof.span K) w p (Prof.properPaddedInverse K) jtSeries) -
        adj (gram w (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries))
          (headA (Prof.span K) w (Prof.properPaddedInverse K) jtSeries -
            headT (Prof.span K) w p (Prof.properPaddedInverse K) jtSeries)) *ᵥ x) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hχ.span_data hF
  obtain ⟨t, ht⟩ := isChartOf_cells hF PF v hFeq
  obtain ⟨⟨hD, hc, hcE, hω⟩, hper⟩ := hχ
  have hper' : χ.ω.period = p := by
    have : (χ.ω.period : ℤ) = p := hper
    exact_mod_cast this
  exact paired_cell_of_composite_translate hω hper' hwd hp hD PF hn t ht PH K hm hS hps hH h0H
    hlastH c1 c2 cM cMT hini hterm hW

end SkewRestorationClock.Cell
