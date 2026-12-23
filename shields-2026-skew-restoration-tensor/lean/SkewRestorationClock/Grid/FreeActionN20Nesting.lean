/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionN20Nesting.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeActionNestWords
import SkewRestorationClock.Grid.N20Instance
import SkewRestorationClock.Grid.FreeActionDirComp

/-!
# The nesting of the selections at the `N = 20` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = t = 1`).

For the mark `pairMark'` of the `N = 20` pair, the cell `cellD` and the row outer `rowOuter 2`, and for
the half-turned data, the words of the strip `ω ∘ R` agree with those of `ω ∘ A` on `[1, S]`, `S = 5`,
except for one column (`4`, resp. `5`) and the top row `5`: the nesting of `cellChild`
(`n20_nesting`, `n20_nesting_rot`), checked on the words by `decide +kernel`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Strip SkewRestorationClock.Probes SkewRestorationClock.Cell
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon PowerSeries

/-- The row outer of span `2` of the pair. -/
abbrev n20Strip : Diagram := rowOuter 2 (by norm_num)

theorem n20_span_cell : Prof.span (cellProfile (pairMark'.compose cellD)).2 = 5 := by
  rw [span_bd (pairMark'_legal.isConnectedSkew_compose cellD_connected),
    span_compose_nat pairMark'_legal pairMark'_period cellD_connected, cellD_span, pairMark'_width]

theorem n20_span_strip :
    Prof.span (cellProfile (pairMark'.compose n20Strip)).2 = 8 := by
  rw [span_bd (pairMark'_legal.isConnectedSkew_compose (rowOuter_connected 2 (by norm_num))),
    span_compose_nat pairMark'_legal pairMark'_period (rowOuter_connected 2 (by norm_num)),
    span_rowOuter, pairMark'_width]

/-- **The nesting at the pair.** -/
theorem n20_nesting :
    ∃ (hSm : Prof.span (cellProfile (pairMark'.compose cellD)).2 ≤
        Prof.span (cellProfile (pairMark'.compose n20Strip)).2)
      (cs r : Fin (Prof.span (cellProfile (pairMark'.compose n20Strip)).2 + 1)),
      r.val = Prof.span (cellProfile (pairMark'.compose cellD)).2 ∧
      cs ∉ (Finset.univ.image (Prof.properCol (cellProfile (pairMark'.compose cellD)).2)).map
        (castE hSm) ∧
      r ∉ (Finset.univ.image (Prof.properRow (cellProfile (pairMark'.compose cellD)).2)).map
        (castE hSm) ∧
      (Finset.univ.image
          (Prof.properCol (cellProfile (pairMark'.compose n20Strip)).2)).filter
        (fun c => c.val ≤ Prof.span (cellProfile (pairMark'.compose cellD)).2) =
      insert cs ((Finset.univ.image
        (Prof.properCol (cellProfile (pairMark'.compose cellD)).2)).map (castE hSm)) ∧
      (Finset.univ.image
          (Prof.properRow (cellProfile (pairMark'.compose n20Strip)).2)).filter
        (fun i => i.val ≤ Prof.span (cellProfile (pairMark'.compose cellD)).2) =
      insert r ((Finset.univ.image
        (Prof.properRow (cellProfile (pairMark'.compose cellD)).2)).map (castE hSm)) := by
  have hCA := pairMark'_legal.isConnectedSkew_compose cellD_connected
  have hCR := pairMark'_legal.isConnectedSkew_compose (rowOuter_connected 2 (by norm_num))
  have h5 := n20_span_cell
  have h8 := n20_span_strip
  have hSm : Prof.span (cellProfile (pairMark'.compose cellD)).2 ≤
      Prof.span (cellProfile (pairMark'.compose n20Strip)).2 := by omega
  have hY : ∀ k, 1 ≤ k → k ≤ 5 →
      (wordY (pairMark'.compose n20Strip) k = 1 ↔
        (k = 4 ∨ wordY (pairMark'.compose cellD) k = 1)) := by
    have : ∀ k < 6, 1 ≤ k → (wordY (pairMark'.compose n20Strip) k = 1 ↔
        (k = 4 ∨ wordY (pairMark'.compose cellD) k = 1)) := by decide +kernel
    intro k h1 h2; exact this k (by omega) h1
  have hX : ∀ k, 1 ≤ k → k ≤ 5 →
      ((k < 8 ∧ wordX (pairMark'.compose n20Strip) k = 1) ↔
        (k = 5 ∨ (k < 5 ∧ wordX (pairMark'.compose cellD) k = 1))) := by
    have : ∀ k < 6, 1 ≤ k → ((k < 8 ∧ wordX (pairMark'.compose n20Strip) k = 1) ↔
        (k = 5 ∨ (k < 5 ∧ wordX (pairMark'.compose cellD) k = 1))) := by decide +kernel
    intro k h1 h2; exact this k (by omega) h1
  have hcsA : wordY (pairMark'.compose cellD) 4 ≠ 1 := by decide +kernel
  refine ⟨hSm, ⟨4, by omega⟩, ⟨5, by omega⟩, by simpa using h5.symm, ?_⟩
  have := nesting_of_words (BA := pairMark'.compose cellD)
    (BR := pairMark'.compose n20Strip) hCA hCR hSm ⟨4, by omega⟩ ⟨5, by omega⟩
    (by simp) (by simp; omega) (by simpa using h5.symm) (by simpa using hcsA)
    (by rw [h5]; exact hY) (by rw [h5, h8]; exact hX)
  exact this

theorem n20_span_cell_rot :
    Prof.span (cellProfile (pairMark'.rotate.compose (rotate cellD))).2 = 5 := by
  rw [span_bd ((MarkedInner.isLegal_rotate pairMark'_legal).isConnectedSkew_compose
      (isConnectedSkew_rotate cellD_connected)),
    span_compose_nat (MarkedInner.isLegal_rotate pairMark'_legal)
      ((MarkedInner.period_rotate _).trans pairMark'_period) (isConnectedSkew_rotate cellD_connected),
    SkewGluing.span_rotate, cellD_span, MarkedInner.width_rotate, pairMark'_width]

theorem n20_span_strip_rot :
    Prof.span (cellProfile (pairMark'.rotate.compose n20Strip)).2 = 8 := by
  rw [span_bd ((MarkedInner.isLegal_rotate pairMark'_legal).isConnectedSkew_compose
      (rowOuter_connected 2 (by norm_num))),
    span_compose_nat (MarkedInner.isLegal_rotate pairMark'_legal)
      ((MarkedInner.period_rotate _).trans pairMark'_period) (rowOuter_connected 2 (by norm_num)),
    span_rowOuter, MarkedInner.width_rotate, pairMark'_width]

/-- **The nesting at the pair for the half-turned data.** -/
theorem n20_nesting_rot :
    ∃ (hSm : Prof.span (cellProfile (pairMark'.rotate.compose (rotate cellD))).2 ≤
        Prof.span (cellProfile (pairMark'.rotate.compose n20Strip)).2)
      (cs r : Fin (Prof.span (cellProfile (pairMark'.rotate.compose n20Strip)).2 + 1)),
      r.val = Prof.span (cellProfile (pairMark'.rotate.compose (rotate cellD))).2 ∧
      cs ∉ (Finset.univ.image (Prof.properCol (cellProfile (pairMark'.rotate.compose (rotate cellD))).2)).map
        (castE hSm) ∧
      r ∉ (Finset.univ.image (Prof.properRow (cellProfile (pairMark'.rotate.compose (rotate cellD))).2)).map
        (castE hSm) ∧
      (Finset.univ.image
          (Prof.properCol (cellProfile (pairMark'.rotate.compose n20Strip)).2)).filter
        (fun c => c.val ≤ Prof.span (cellProfile (pairMark'.rotate.compose (rotate cellD))).2) =
      insert cs ((Finset.univ.image
        (Prof.properCol (cellProfile (pairMark'.rotate.compose (rotate cellD))).2)).map (castE hSm)) ∧
      (Finset.univ.image
          (Prof.properRow (cellProfile (pairMark'.rotate.compose n20Strip)).2)).filter
        (fun i => i.val ≤ Prof.span (cellProfile (pairMark'.rotate.compose (rotate cellD))).2) =
      insert r ((Finset.univ.image
        (Prof.properRow (cellProfile (pairMark'.rotate.compose (rotate cellD))).2)).map (castE hSm)) := by
  have hCA := (MarkedInner.isLegal_rotate pairMark'_legal).isConnectedSkew_compose (isConnectedSkew_rotate cellD_connected)
  have hCR := (MarkedInner.isLegal_rotate pairMark'_legal).isConnectedSkew_compose (rowOuter_connected 2 (by norm_num))
  have h5 := n20_span_cell_rot
  have h8 := n20_span_strip_rot
  have hSm : Prof.span (cellProfile (pairMark'.rotate.compose (rotate cellD))).2 ≤
      Prof.span (cellProfile (pairMark'.rotate.compose n20Strip)).2 := by omega
  have hY : ∀ k, 1 ≤ k → k ≤ 5 →
      (wordY (pairMark'.rotate.compose n20Strip) k = 1 ↔
        (k = 5 ∨ wordY (pairMark'.rotate.compose (rotate cellD)) k = 1)) := by
    have : ∀ k < 6, 1 ≤ k → (wordY (pairMark'.rotate.compose n20Strip) k = 1 ↔
        (k = 5 ∨ wordY (pairMark'.rotate.compose (rotate cellD)) k = 1)) := by decide +kernel
    intro k h1 h2; exact this k (by omega) h1
  have hX : ∀ k, 1 ≤ k → k ≤ 5 →
      ((k < 8 ∧ wordX (pairMark'.rotate.compose n20Strip) k = 1) ↔
        (k = 5 ∨ (k < 5 ∧ wordX (pairMark'.rotate.compose (rotate cellD)) k = 1))) := by
    have : ∀ k < 6, 1 ≤ k → ((k < 8 ∧ wordX (pairMark'.rotate.compose n20Strip) k = 1) ↔
        (k = 5 ∨ (k < 5 ∧ wordX (pairMark'.rotate.compose (rotate cellD)) k = 1))) := by decide +kernel
    intro k h1 h2; exact this k (by omega) h1
  have hcsA : wordY (pairMark'.rotate.compose (rotate cellD)) 5 ≠ 1 := by decide +kernel
  refine ⟨hSm, ⟨5, by omega⟩, ⟨5, by omega⟩, by simpa using h5.symm, ?_⟩
  have := nesting_of_words (BA := pairMark'.rotate.compose (rotate cellD))
    (BR := pairMark'.rotate.compose n20Strip) hCA hCR hSm ⟨5, by omega⟩ ⟨5, by omega⟩
    (by simp) (by simp; omega) (by simpa using h5.symm) (by simpa using hcsA)
    (by rw [h5]; exact hY) (by rw [h5, h8]; exact hX)
  exact this


/-- **`hφ` of `cellChild` for a component board.**  If `Q` is a profile with `n ≥ 1` rows and Schur
function `f = c h_S + r` whose cells are a translate of `B` and `S = span B`, the terminal value of the
board of `B` is small at `f`. -/
theorem hφ_of_component {n : ℕ} (hn : 0 < n) (Q : Profile n) {B : Diagram} {v : ℤ × ℤ}
    (hcells : Q.cells = translate v B) {fpr c r : Lambda} {Sp : ℕ+}
    (hfe : fpr = c * MvPolynomial.X Sp + r) (hc : c ≠ 0) (hcS : Sp ∉ c.vars) (hr : Sp ∉ r.vars)
    (hQ : Q.schur = fpr) (hS : (Sp : ℕ) = SkewGluing.span Q.cells) (hSf : Sp ∈ fpr.vars) :
    FSmall fpr (coeff (Prof.span (cellProfile B).2)
      (valueV (Prof.span (cellProfile B).2) (bdL B) jtSeries)) := by
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
  have hcp : cellProfile B = ⟨q + 1, Q⟩ := cellProfile_of_eq_translate (eq_translate_symm hcells)
  have key := chi_properPadded_eq Q hfe hcS hr hQ hS
  have e : coeff (Prof.span (cellProfile B).2)
      (valueV (Prof.span (cellProfile B).2) (bdL B) jtSeries) =
      coeff (Prof.span Q) (valueV (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) := by
    unfold bdL
    rw [hcp]
  rw [e, key]
  exact fsmall_chidef hSf hcS hc

end SkewRestorationClock.Grid
