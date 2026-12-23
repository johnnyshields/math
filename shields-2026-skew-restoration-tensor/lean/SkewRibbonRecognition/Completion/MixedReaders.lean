-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/MixedReaders.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/MixedReaders.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/MixedReaders.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.EmptyReaders
import SkewRibbonRecognition.Cofaces.NativeFold
import SkewGluing.FoldSupplied.MixedWords

/-!
# The mixed zero response through its readers

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Completion of marked-factor
recognition" (`sec:completion`, `ph:mixed-native`, `ph:zero-matrix`).

`MixedZeroReaders` states, at the landing, what the vanishing first response matrix supplies at a
case-(d) finer with `0 < w < r`: phases `s`, `t`, the mates of the parent at `w` and `N - w`, the
one-period numerator response `resp`, nonzero at every actual row and vanishing at every available
outside input, and the column equations `ZeroMatrixEquation`.  `mixedZeroResponse_of_readers`
derives `MixedZeroResponse landingAct` from it through `native_closures_of_row_reader`; the two
remaining clauses are arithmetic: `r ∤ δ` since `0 < |δ| < r`, and the returned row `v` is present
because `B_v = 1` on a case-(d) inner.

`recognition_of_readers_mixed` is `thm:recognition` with all three zero responses read through
their readers.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison

/-- **`ph:mixed-native`, `ph:zero-matrix`, at the landing.**  At a case-(d) finer with `0 < w < r`
whose first response matrix vanishes: phases `s`, `t`, the mates of `E` at `w` and `N - w`, a
one-period numerator response nonzero at every actual row and zero at every available outside
input, and the column equations of `ph:zero-matrix`. -/
def MixedZeroReaders : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    L.μ.case = .d → 0 < L.w → ¬ landingAct L →
    ∃ s t : ℤ, L.μ.IsPhases s t ∧ Mates L.E L.w ((span L.E : ℤ) - L.w) ∧
      (∃ (K : Type) (_ : Field K) (resp : ℤ → K),
        (∀ x ∈ betaX L.μ.E, x < (span L.μ.E : ℤ) → resp x ≠ 0) ∧
        ∀ i : ℤ, (L.μ.width : ℤ) < i → i < (span L.μ.E : ℤ) → i ∉ betaX L.μ.E →
          i - L.δ < (span L.μ.E : ℤ) → resp (i - L.δ) = 0) ∧
      ∀ i ∈ betaY L.μ.E, (L.μ.width : ℤ) < i → (L.μ.width : ℤ) < (span L.μ.E : ℤ) + L.δ - i →
        (span L.μ.E : ℤ) + L.δ - i < span L.μ.E →
        ZeroMatrixEquation (cellProfile L.μ.E).2 L.μ.width L.δ i

/-- `MixedZeroResponse`, from the readers at the landing. -/
theorem mixedZeroResponse_of_readers (h : MixedZeroReaders) : MixedZeroResponse landingAct := by
  intro n F H χ ψ L hctx hcd hw0
  by_cases hact : landingAct L
  · exact Or.inl hact
  right
  obtain ⟨s, t, hph, hM, ⟨K, _, resp, hsupp, hzero⟩, hcol⟩ := h n F H χ ψ L hctx hcd hw0 hact
  have hM2 : 2 ≤ span L.V := by have := L.span_ge; omega
  have hWne : L.μ.W.Nonempty := by
    by_contra hne
    have hW : L.μ.W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have h1 := MarkedInner.IsLegalEmpty.case_a ⟨L.legal, hW⟩
    rw [hcd] at h1; exact absurd h1 (by decide)
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, hWne⟩
  obtain ⟨cB, cC⟩ := native_closures_of_row_reader L.legal hWne hcd hph L.connV hM2 L.w_lt
    L.w_ne hM resp hsupp hzero hcol
  have hrc : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := L.legal.period_toNat_cast
  have hv := hl.width_lt_period
  have hv1 := hl.width_pos
  have hwz : L.μ.widthZ = (L.μ.width : ℤ) := rfl
  have hwl := L.w_lt
  have hwn := L.w_ne
  refine ⟨s, t, hph, ?_, ?_, cB, cC⟩
  · -- `0 < |δ| < r`
    rintro ⟨k, hk⟩
    have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
    rw [hrc] at hk
    have hne : L.δ ≠ 0 := by
      intro h0; apply hwn; rw [hδ] at h0; omega
    rcases lt_trichotomy k 0 with hk0 | rfl | hk0
    · have : L.μ.period * k ≤ -L.μ.period := by nlinarith
      omega
    · simp at hk; exact hne hk
    · have : L.μ.period ≤ L.μ.period * k := by nlinarith
      omega
  · -- the returned row `v` is present
    have hmw := SkewGluing.FoldSupplied.IsLegalNonempty.mixWords hl hcd hph
    unfold mixRowSet
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega, hmw.B_v⟩

/-- **`thm:recognition`**, at `act = landingAct`, with `ph:ordinary-zero` (ordinary and empty) and
`ph:mixed-native`/`ph:zero-matrix` read through their readers, the deck branch of `rt:line-finer`
reduced to its coarse statement, and `rt:mixed-empty` to its cofactor reading. -/
theorem recognition_of_readers_mixed (hp : PeriodRigidity) (hLC : LineFinerCoarse)
    (hOR : OrdinaryZeroReaders) (hER : EmptyZeroReaders) (hA : OrdinaryActiveExit landingAct)
    (hSC : SelfInnerCoarse) (hMER : MixedEmptyReader) (hMR : MixedZeroReaders)
    (hMA : MixedActiveExit landingAct) : Recognition :=
  recognition_of_readers_empty hp hLC hOR hER hA hSC hMER (mixedZeroResponse_of_readers hMR) hMA

end SkewRibbonRecognition
