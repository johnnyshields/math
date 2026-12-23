/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.PairedChartSource

/-!
# The operator condition for the cell `ω ∘ A` of a legal mark

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`): "On the source an intermediate neutral choice agrees with the initial head modulo the
first row and with the terminal on `R_0`."  For a legal mark `ω` and a connected outer `A` of span
`1`, the profile of `ω ∘ A` (a cell of span `p + w`) satisfies `π Δ_+|_{R_0} = 0`, where
`Δ_+ = A_+ - T_+` is the difference of the initial head and of the head at `p` of its proper board:
this is `sourceNeutral_of_legal` for the strip `ω ∘ A` read at `a = 0` and `a = span A = 1`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words Matrix PowerSeries

/-- **Mark implies the operator condition**: `π Δ_+|_{R_0} = 0` on the proper board of a profile
`PF` whose cells are a translate of `ω ∘ A`, `A` connected of span `1`. -/
theorem operator_of_legal_mark {p w : ℕ} {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : ω.period = p) (hwd : ω.width = w) (hf : 2 ≤ p) {A : Diagram} (hA : IsConnectedSkew A)
    (hA1 : span A = 1) {r : ℕ} (PF : Profile (r + 1)) (v : ℤ × ℤ)
    (hPF : PF.cells = translate v (ω.compose A)) :
    ∀ x, rhoRow w (boardW (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) ⬝ᵥ x = 0 →
      InKe w ((headA (Prof.span PF) w (Prof.properPaddedInverse PF) jtSeries -
        headT (Prof.span PF) w p (Prof.properPaddedInverse PF) jtSeries) *ᵥ x) := by
  subst hwd
  have e : cellProfile (ω.compose A) = ⟨r + 1, PF⟩ := cellProfile_of_translate hω hA v hPF
  obtain ⟨hnp, -⟩ := sourceNeutral_of_legal hω hp hf hA
  have h0 := neutralHead_eq_blk_of_eq e p 0
  have h1 := neutralHead_eq_blk_of_eq e p (span A)
  rw [hA1] at hnp h1
  rw [zero_mul] at h0
  rw [one_mul] at h1
  have hW := boardW_cellProfile_of_eq e
  rw [hW] at hnp
  intro x hx
  have := inKe_of_sourceNeutral hnp hx
  rw [h0, h1] at this
  exact this

end SkewRestorationClock.Cell
