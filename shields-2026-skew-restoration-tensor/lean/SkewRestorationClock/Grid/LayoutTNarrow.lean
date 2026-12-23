/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/LayoutTNarrow.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Probes.ThinRun

/-!
# The layout inputs are trivial when the private interval is empty

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`): every free head has both cuts and every private interval has its
prescribed bits from `K`.  The private interval of a block is the set of phases `w < r < p`.

* `privateWindowWords_of_width_eq_pred`: for `w + 1 = p` the private interval is empty, so
  `PrivateWindowWords B K p w i` holds for every `B`, `K`, `i`;
* `NonribbonLayoutTBody H χ p`: the statement of `NonribbonLayoutT` at one chart, one mate `H` and
  one pitch (a restatement of the body of the definition, `nonribbonLayoutT_iff_body`);
* `layoutTBody_of_width_eq_pred`: the body holds at every chart of width `p - 1`, with the empty
  family of large intervals and `K = H`: the first two conjuncts are the previous statement, and the
  third is stated under `width + 2 ≤ p`;
* `nonribbonLayoutT_of_wide`: `NonribbonLayoutT` follows from its body at the charts with
  `width + 1 ≠ p`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words PowerSeries
  SkewRestorationClock.Ribbon

/-- **The private words are vacuous when the private interval is empty.** -/
theorem privateWindowWords_of_width_eq_pred {B K : Diagram} {p w : ℕ} (hw : w + 1 = p) (i : ℕ) :
    PrivateWindowWords B K p w i := fun _ h1 h2 => by omega

/-- The body of `NonribbonLayoutT` at a chart `χ`, a mate `H` and a pitch `p`. -/
def NonribbonLayoutTBody (H : Diagram) (χ : Chart) (p : ℕ) : Prop :=
  ∃ (K : Diagram) (large : ℕ → ℕ → Prop),
    (∀ a l, large a l → ∀ i, a ≤ i → i < a + l →
      Grid.PrivateWindowWords H K p χ.ω.width i) ∧
    (∀ i < span χ.D, (∀ a l, large a l → ¬ (a ≤ i ∧ i < a + l)) →
      (i = 0 ∨ ¬ ∀ a l, large a l → ¬ (a ≤ i - 1 ∧ i - 1 < a + l)) →
      Grid.PrivateWindowWords H K p χ.ω.width i) ∧
    ∀ {m : ℕ} (PH : Profile (m + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
      ∀ i, i + 1 < span χ.D → (∀ a l, large a l → ¬ (a ≤ i ∧ i < a + l)) →
        (∀ a l, large a l → ¬ (a ≤ i + 1 ∧ i + 1 < a + l)) →
        χ.ω.width + 2 ≤ p →
        ∃ j₀ M : ℕ, j₀ ≤ i ∧ i < j₀ + M ∧ j₀ + M + 1 ≤ span χ.D ∧
          (∀ k, j₀ ≤ k → k ≤ j₀ + M →
            heightB χ.D k = 1 ∧ heightB χ.D (span χ.D - k - 1) = 1) ∧
          (∀ (PF : Profile (m + 1)) (hm : Prof.span PF = Prof.span PH),
            PF.schur = PH.schur → ∀ i ≤ M,
            blk (projOp (Prof.span PH) (hm ▸ Prof.properPaddedInverse PF) jtSeries)
              ((χ.ω.width + 1) + j₀ * p + i * p) ((χ.ω.width + 1) + j₀ * p + i * p)
              (p - χ.ω.width - 2 + 1) =
            blk (projOp (Prof.span PH) (hm ▸ Prof.properPaddedInverse PF) jtSeries)
              ((χ.ω.width + 1) + j₀ * p) ((χ.ω.width + 1) + j₀ * p)
              (p - χ.ω.width - 2 + 1)) ∧
          (∀ (PF : Profile (m + 1)) (hm : Prof.span PF = Prof.span PH),
            PF.schur = PH.schur → ∀ i ≤ M,
            blk (projOp (Prof.span PH) (antiT (hm ▸ Prof.properPaddedInverse PF)) jtSeries)
              ((χ.ω.width + 1) + j₀ * p + i * p) ((χ.ω.width + 1) + j₀ * p + i * p)
              (p - χ.ω.width - 2 + 1) =
            blk (projOp (Prof.span PH) (antiT (hm ▸ Prof.properPaddedInverse PF)) jtSeries)
              ((χ.ω.width + 1) + j₀ * p) ((χ.ω.width + 1) + j₀ * p)
              (p - χ.ω.width - 2 + 1)) ∧
          (∀ v', v' < p - χ.ω.width - 2 + 1 →
            Matrix.trace (shiftMat (p - χ.ω.width - 2 + 1) v' *
                blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
                  ((χ.ω.width + 1) + j₀ * p + M * p) ((χ.ω.width + 1) + j₀ * p + M * p)
                  (p - χ.ω.width - 2 + 1)) =
              Matrix.trace (shiftMat (p - χ.ω.width - 2 + 1) v' *
                blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
                  ((χ.ω.width + 1) + j₀ * p + 0 * p) ((χ.ω.width + 1) + j₀ * p + 0 * p)
                  (p - χ.ω.width - 2 + 1)))

/-- `NonribbonLayoutT` is its body at every chart. -/
theorem nonribbonLayoutT_iff_body : NonribbonLayoutT ↔
    ∀ n : ℕ, (∀ m < n, ThmPitchAt m) →
      ∀ (F : Diagram) (χ : Chart) (p : ℕ) (_ : IsProperLegalOfPitch χ p) (_ : χ.IsChartOf F),
        F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H →
          cellSchur H = cellSchur F → NonribbonLayoutTBody H χ p :=
  Iff.rfl

/-- **The body holds at every chart of width `p - 1`.** -/
theorem layoutTBody_of_width_eq_pred (H : Diagram) (χ : Chart) {p : ℕ} (hw : χ.ω.width + 1 = p) :
    NonribbonLayoutTBody H χ p := by
  refine ⟨H, fun _ _ => False, ?_, ?_, ?_⟩
  · intro a l hl
    exact hl.elim
  · intro i _ _ _
    exact privateWindowWords_of_width_eq_pred hw i
  · intro m PH v _ i _ _ _ h2
    omega

/-- **`NonribbonLayoutT` from the charts of width other than `p - 1`.** -/
theorem nonribbonLayoutT_of_wide
    (h : ∀ n : ℕ, (∀ m < n, ThmPitchAt m) →
      ∀ (F : Diagram) (χ : Chart) (p : ℕ) (_ : IsProperLegalOfPitch χ p) (_ : χ.IsChartOf F),
        F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H →
          cellSchur H = cellSchur F → χ.ω.width + 1 ≠ p → NonribbonLayoutTBody H χ p) :
    NonribbonLayoutT := by
  rw [nonribbonLayoutT_iff_body]
  intro n hn F χ p hχ hF hcard hnr H hH hcs
  by_cases hw : χ.ω.width + 1 = p
  · exact layoutTBody_of_width_eq_pred H χ hw
  · exact h n hn F χ p hχ hF hcard hnr H hH hcs hw

end SkewRestorationClock.Grid
