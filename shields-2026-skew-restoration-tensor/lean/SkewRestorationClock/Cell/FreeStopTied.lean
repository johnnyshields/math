/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopTied.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopAdmit
import SkewRestorationClock.Cell.TiedStrip

/-!
# The tied case in the signature-case input of `admission_of_profiles_none`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`): "If both top signatures coincide at positive span, use the shorter pole argument of
`lem:tied` at just the initial, first internal, last internal and terminal sites. [...] Apply
`lem:stationary` on the single edge from 0 to 1 with the full driver at `p`. [...] The inclusion now
follows on the entire head."

* `TiedIncl D hw0`: the conclusion of the tied argument at the first head, the initial inclusion
  `Incl w s` of the mate's selection.  The tied argument is not a statement about the first rows of the
  source, so the datum is its conclusion, with a producer per source shape.
* `tiedIncl_of_strip`: the producer for a strip source `ω ∘ R` with a row outer `R`
  (`firstHeadBetween_tied_strip`: the tied signature at the first internal head, `hspanp`, `hspanm`, `hA1`;
  the cuts of the mate after the leading component in both readings, `c1`, `c2`; `2 d + 1 ≤ w`;
  `eq:free-first`, `hfree`).  A row outer is a ribbon.  The tree has no producer for a nonribbon outer:
  `lem_tied_chart_final` and the `Tied2*` chain take `hD : IsRibbon χ.D`.
* `admission_of_profiles_none'`: `admission_of_profiles_none` with the signature-case input extended by
  the tied alternative, `FirstRowZero D ∨ FirstRowUnit D ∨ FirstRowSingle D ∨ FirstRowStop D ∨
  TiedIncl D hw0`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Windows PowerSeries Matrix

variable {m w s : ℕ}

/-- **The tied alternative of the signature case**: the initial inclusion at the first head. -/
def TiedIncl (D : EnterBoardData m w s) (hw0 : 0 + (w + 1) ≤ m + 1) : Prop :=
  Incl w s hw0 D.hws D.CH D.IH

/-- **`TiedIncl` for a strip source.** -/
theorem tiedIncl_of_strip {r r' : ℕ} {PF : Profile (r + 1)} (PH : Profile (r' + 1))
    {ω : MarkedInner} {s₀ t p M d : ℕ} (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s₀ t) {R : Diagram} (hR : IsConnectedSkew R) (hspR : span R = M)
    (hRrow : ∀ i, 1 ≤ i → i ≤ M → wordY R i = 0) (hM : 2 ≤ M) (hsep : 2 * d + 1 ≤ ω.width)
    (hPF : PF.cells = ω.compose R) (hspan : Prof.span PF = M * p + ω.width)
    (hS : PF.schur = PH.schur) (hd0 : 0 < d) (hm : Prof.span PH = Prof.span PF)
    (c1 : IsCut (hm ▸ Prof.properPaddedInverse PH) (p + (d + 1)))
    (c2 : IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (p + (d + 1)))
    (hws : 1 * p + (d + 1) ≤ Prof.span PF + 1)
    (hspanp : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (d + 1)) ∈ winSel (1 * p) d hws CH ∧ Fin.last d ∈ winSel (1 * p) d hws IH ∧
        NoStart (winSel (1 * p) d hws CH) (winSel (1 * p) d hws IH))
    (hspanm : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' →
      (0 : Fin (d + 1)) ∈ winSel (1 * p) d hws CH' ∧ Fin.last d ∈ winSel (1 * p) d hws IH' ∧
        NoStart (winSel (1 * p) d hws CH') (winSel (1 * p) d hws IH'))
    (hA1 : ∀ {n n' : ℕ} (P : Profile n) (P' : Profile n') (hs : Prof.span P = d)
      (hs' : Prof.span P' = d),
      Operators.blk (hm ▸ Prof.properPaddedInverse PH) (1 * p) (1 * p) (d + 1) =
        hs ▸ Prof.fullPaddedInverse P →
      Operators.blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (1 * p) (1 * p) (d + 1) =
        hs' ▸ Prof.fullPaddedInverse P' → Associated P.schur P'.schur)
    (D : EnterBoardData (Prof.span PF) ω.width p) (hLH : D.LH = castBoard PH hm)
    (hfree : ∀ x, rhoRow ω.width (boardW (Prof.span PF) (castBoard PH hm) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span PF) (castBoard PH hm) jtSeries) p p (ω.width + 1) *ᵥ x =
        Operators.blk (projOp (Prof.span PF) (castBoard PH hm) jtSeries) (M * p) (M * p)
          (ω.width + 1) *ᵥ x)
    (hw0 : 0 + (ω.width + 1) ≤ Prof.span PF + 1) :
    TiedIncl D hw0 := by
  have hH' : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (castBoard PH hm) D.CH D.IH := by
    rw [← hLH]; exact D.hH
  have h0 : (0 : Fin (Prof.span PF + 1)) ∉ D.CH := D.h0H
  have hl : Fin.last (Prof.span PF) ∉ D.IH := D.hlastH
  exact (firstHeadBetween_tied_strip PH hω hp hf hph hR hspR hRrow hM hsep hPF hspan hS hd0 hm c1 c2
    hws hspanp hspanm hA1 hH' h0 hl hfree).1

/-- **`admission_of_profiles_none` with the tied alternative.** -/
theorem admission_of_profiles_none' {r r' k : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (Q : Profile k) (hk : 1 ≤ k) (hm : Prof.span PH = Prof.span PF) {w p b : ℕ} (hp : 2 ≤ p)
    (hw : w < p) (hb : p ≤ b) (hbm : b + w = Prof.span PF)
    (hw0 : 0 + (w + 1) ≤ Prof.span PF + 1) (D : EnterBoardData (Prof.span PF) w p)
    (hLH : D.LH = castBoard PH hm)
    (hcase : FirstRowZero D ∨ FirstRowUnit D ∨ FirstRowSingle D ∨ FirstRowStop D ∨
      TiedIncl D hw0)
    (cb : IsCut D.LH b)
    (hfree : ∀ x, rhoRow w (boardW (Prof.span PF) D.LH jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span PF) D.LH jtSeries) p p (w + 1) *ᵥ x =
        Operators.blk (projOp (Prof.span PF) D.LH jtSeries) b b (w + 1) *ᵥ x)
    (hconn : SkewGluing.IsConnectedSkew Q.cells) (hspan : Prof.span Q = p + w)
    (c0' : IsCut (Prof.properPaddedInverse Q) (w + 1))
    (cp : IsCut (Prof.properPaddedInverse Q) p)
    (hWA : Windows.WindowsAgree p Q.cells PH.cells) :
    AdmitsLegalMark p w Q.cells := by
  have hH' : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (castBoard PH hm) D.CH D.IH := by
    rw [← hLH]; exact D.hH
  obtain ⟨hC, hI⟩ := castBoard_sel PH hm hH'
  have hinc : Incl w p hw0 D.hws D.CH D.IH := by
    rcases hcase with h | h | h | h | h
    · exact incl_mate_of_cases D hw0 (Or.inl h)
    · exact incl_mate_of_cases D hw0 (Or.inr (Or.inl h))
    · exact incl_mate_of_cases D hw0 (Or.inr (Or.inr (Or.inl h)))
    · exact incl_mate_of_cases D hw0 (Or.inr (Or.inr (Or.inr h)))
    · exact h
  exact admission_of_enter_incl PH Q hk hm D hp hw hb hbm hw0 hLH.symm hC.symm hI.symm cb hinc
    hfree hconn hspan c0' cp hWA

end SkewRestorationClock.Cell
