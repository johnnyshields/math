-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ActiveDichotomy.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ActiveDichotomy.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ActiveDichotomy.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ActiveSplit
import SkewRibbonRecognition.Cofaces.ChildEquality

/-!
# The terminal-or-private dichotomy of an active ordinary pair

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:active-dichotomy`), the case split closing the proof.

An active ordinary pair `(i, j)` of `ph:ordinary-pair` compares the coface `G_j` of one own field
with `G*_{j+ε}` of the other, and `P_i` with `P*_{i+ε}`; the two whole child equalities make the
heads of each comparison equal.  In each field the head of a coface is at least `r` exactly when
its input is (`ordinary_G_head_band`, `ordinary_P_head_band`).  So either a pair is terminal (both
of its inputs at least `r`), or all four inputs lie in `(v, r)`, and then the weight
`i + j = N + δ - ε` puts both targets `i - δ`, `j - δ` in `(v, r)` (`active_dichotomy`).  On two
actual ordinary case-(a) finers of the same period, the two coface relations of
`ph:ordinary-pair` supply the equal heads through the whole child equalities, so the split holds
on the actual inputs (`ordinary_active_dichotomy`).  A terminal pair with `ε < 0` keeps both
inputs terminal after the two fields are swapped (`terminal_swap`).  At an empty finer, where `ε = 0` and the weight is `i + j = r - w < r`, every
active pair is private (`active_private_empty`).

Sorry-free.
-/

namespace SkewRibbonRecognition

/-- **`ph:active-dichotomy`, the terminal-or-private split.** -/
theorem active_dichotomy {r v δ ε i j hGj hGk hPi hPk : ℤ}
    (bGj : r ≤ hGj ↔ r ≤ j) (bGk : r ≤ hGk ↔ r ≤ j + ε)
    (bPi : r ≤ hPi ↔ r ≤ i) (bPk : r ≤ hPk ↔ r ≤ i + ε)
    (eG : hGj = hGk) (eP : hPi = hPk)
    (hiε : v < i + ε) (hjε : v < j + ε)
    (hw : i + j = (r + v) + δ - ε) :
    (r ≤ j ∧ r ≤ j + ε) ∨ (r ≤ i ∧ r ≤ i + ε) ∨
      ((i < r ∧ j < r ∧ i + ε < r ∧ j + ε < r) ∧
        (v < i - δ ∧ i - δ < r) ∧ (v < j - δ ∧ j - δ < r)) := by
  by_cases hG : r ≤ j
  · exact Or.inl ⟨hG, bGk.mp (eG ▸ bGj.mpr hG)⟩
  by_cases hP : r ≤ i
  · exact Or.inr (Or.inl ⟨hP, bPk.mp (eP ▸ bPi.mpr hP)⟩)
  have hG' : ¬ r ≤ j + ε := fun h => hG (bGj.mp (eG ▸ bGk.mpr h))
  have hP' : ¬ r ≤ i + ε := fun h => hP (bPi.mp (eP ▸ bPk.mpr h))
  obtain ⟨-, -, h1, h2⟩ := private_targets (r := r) (v := v) (i := i) (j := j) (ε := ε) (δ := δ)
    ⟨hiε, by omega⟩ ⟨hjε, by omega⟩ hw
  exact Or.inr (Or.inr ⟨⟨by omega, by omega, by omega, by omega⟩, h1, h2⟩)

/-- **The terminal orientation.**  Swapping the two own fields replaces `ε` by `-ε` and the first
input `j` by `j + ε`; a terminal pair stays terminal, now with first input `j + ε`. -/
theorem terminal_swap {r ε j : ℤ} (h : r ≤ j ∧ r ≤ j + ε) :
    r ≤ j + ε ∧ r ≤ (j + ε) + -ε := ⟨h.2, by omega⟩

/-- **`ph:active-dichotomy`, the empty finer.**  With weight `i + j = r - w`, `0 ≤ w`, and positive
inputs, both inputs lie strictly below `r`. -/
theorem active_private_empty {r w i j : ℤ} (hw0 : 0 ≤ w) (hi : 0 < i) (hj : 0 < j)
    (hw : i + j = r - w) : i < r ∧ j < r := ⟨by omega, by omega⟩

open SkewGluing SkewRibbonRecognition.Comparison in
/-- **`ph:active-dichotomy` on the actual finers.**  Let `μ`, `μ'` be ordinary case-(a) finers of
the same period `r` and width `v`, with phases.  An active pair compares the coface `G` of `μ.E`
at a proper column of value `j` with that of `μ'.E` at value `j + ε`, and the coface `P` of `μ.E`
at an available row `i` with that of `μ'.E` at `i + ε`, each by a rational constant
(`ph:ordinary-pair`).  If `i + j = N + δ - ε` and all four inputs exceed `v`, the pair is terminal
in its `G` or in its `P` comparison, or it is wholly private with both targets in `(v, r)`. -/
theorem ordinary_active_dichotomy {μ μ' : MarkedInner} {s t s' t' : ℤ}
    (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) (hph : μ.IsPhases s t)
    (hμ' : μ'.IsLegal) (hW' : μ'.W.Nonempty) (hca' : μ'.case = .a) (hph' : μ'.IsPhases s' t')
    (hr : μ'.period = μ.period) {δ ε : ℤ}
    (jk : Fin (cellProfile μ.E).1) (jk' : Fin (cellProfile μ'.E).1)
    (hjk' : properCols (cellProfile μ'.E).2 jk' = properCols (cellProfile μ.E).2 jk + ε)
    {i : ℤ} (hi0 : 0 < i) (hine : ∀ x, (cellProfile μ.E).2.xi x ≠ i)
    (hiN : i < (cellProfile μ.E).2.xi 0) (hine' : ∀ x, (cellProfile μ'.E).2.xi x ≠ i + ε)
    (hiN' : i + ε < (cellProfile μ'.E).2.xi 0) {cG cP : ℚ}
    (hG : cofaceG (cellProfile μ'.E).2 jk' = (cG : FractionRing Lambda) *
      cofaceG (cellProfile μ.E).2 jk)
    (hP : cofaceP (cellProfile μ'.E).2 (i + ε) = (cP : FractionRing Lambda) *
      cofaceP (cellProfile μ.E).2 i)
    (hiε : (μ.width : ℤ) < i + ε) (hjε : (μ.width : ℤ) < properCols (cellProfile μ.E).2 jk + ε)
    (hw : i + properCols (cellProfile μ.E).2 jk = (μ.period + μ.width) + δ - ε) :
    (μ.period ≤ properCols (cellProfile μ.E).2 jk ∧
        μ.period ≤ properCols (cellProfile μ.E).2 jk + ε) ∨
      (μ.period ≤ i ∧ μ.period ≤ i + ε) ∨
      ((i < μ.period ∧ properCols (cellProfile μ.E).2 jk < μ.period ∧ i + ε < μ.period ∧
          properCols (cellProfile μ.E).2 jk + ε < μ.period) ∧
        ((μ.width : ℤ) < i - δ ∧ i - δ < μ.period) ∧
        ((μ.width : ℤ) < properCols (cellProfile μ.E).2 jk - δ ∧
          properCols (cellProfile μ.E).2 jk - δ < μ.period)) := by
  have hrz : (μ.period.toNat : ℤ) = μ.period :=
    Int.toNat_of_nonneg (by have := hμ.period_pos; omega)
  have hrz' : (μ'.period.toNat : ℤ) = μ.period := by
    rw [← hr]; exact Int.toNat_of_nonneg (by have := hμ'.period_pos; omega)
  obtain ⟨b, m, S, -, hS, -, hSD, hDs, hGf, hGb⟩ := ordinary_G_head_band hμ hW hca hph jk
  obtain ⟨b', m', S', -, hS', -, hSD', hDs', hGf', hGb'⟩ :=
    ordinary_G_head_band hμ' hW' hca' hph' jk'
  obtain ⟨d, l, T, -, hT, -, hTD, hDt, hPf, hPb⟩ :=
    ordinary_P_head_band hμ hW hca hph i hi0 hine hiN
  obtain ⟨d', l', T', -, hT', -, hTD', hDt', hPf', hPb'⟩ :=
    ordinary_P_head_band hμ' hW' hca' hph' (i + ε) (by omega) hine' hiN'
  rw [hGf, hGf'] at hG
  rw [hPf, hPf'] at hP
  have eG := span_eq_of_cellSchur_eq hS' hS
    (child_equality_signed hS' hS hDs' hDs hSD' hSD _ _ hG).1
  have eP := span_eq_of_cellSchur_eq hT' hT
    (child_equality_signed hT' hT hDt' hDt hTD' hTD _ _ hP).1
  rw [hrz] at hGb hPb
  rw [hrz', hjk'] at hGb'
  rw [hrz'] at hPb'
  exact active_dichotomy hGb hGb' hPb hPb' (by rw [eG]) (by rw [eP]) hiε hjε hw

end SkewRibbonRecognition
