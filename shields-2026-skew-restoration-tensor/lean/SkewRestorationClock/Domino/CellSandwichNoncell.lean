/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/CellSandwichNoncell.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.HeadLayoutAssembly
import SkewRestorationClock.Windows.BordersWinClosingL2
import SkewRestorationClock.Cell.AdmitConverseMark

/-!
# The sandwich of a cell component when the mate has a noncell component

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`, clause 3) and «Admitting a mark on a single copy» (`prop:admission`).

Let `H` be a connected diagram with a component `Y₁`, a translate of the composite `ω ∘ D` of a
legal mark of pitch `p` and width `w` over a connected outer, agreeing in its end windows with `H`.
The first and last `p`-diagonal windows of `ω ∘ D` are those of the inner `ω.E`
(`windowsAgree_composite_inner`), so every connected `Y` of span `p + w` agreeing with `H` in its
windows agrees with `ω.E`, hence is a translate of `ω.E` (`eq_translate_of_windowsAgree`).  The
inner of a legal mark has its terminal head support inside its initial one
(`Cell.terminalInInitial_of_legal`), and the support words of a translate are those of the diagram.

`cellSandwich_of_noncell_component`: `CellSandwich E H p w` for every `E`, from one such component.
The component can be a noncell component of a large interval of `H` (its span exceeds `p + w`); a
cell component of `H` is itself a translate of `ω.E` only when the sandwich is the content of
`prop:admission`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows SkewRestorationClock.Grid

/-- **`Cell.TerminalInInitial` is invariant under translation.** -/
theorem terminalInInitial_translate {K : Diagram} {p w : ℕ} (hK : IsConnectedSkew K)
    (hs : span K = p + w) (t : ℤ × ℤ) (h : Cell.TerminalInInitial p w K) :
    Cell.TerminalInInitial p w (translate t K) := by
  intro ℓ r hr hsup
  have hX : ∀ k, k ≤ p + w → SkewRestorationClock.Words.wordX (translate t K) k =
      SkewRestorationClock.Words.wordX K k := fun k hk =>
    SkewRestorationClock.Words.wordX_translate hK t (by omega)
  have hY : ∀ k, k ≤ p + w → SkewRestorationClock.Words.wordY (translate t K) k =
      SkewRestorationClock.Words.wordY K k := fun k hk =>
    SkewRestorationClock.Words.wordY_translate hK t (by omega)
  have key : ∀ k, k ≤ p + w →
      SkewRestorationClock.Words.support (SkewRestorationClock.Words.wordX (translate t K))
        (SkewRestorationClock.Words.wordY (translate t K)) ℓ k =
      SkewRestorationClock.Words.support (SkewRestorationClock.Words.wordX K)
        (SkewRestorationClock.Words.wordY K) ℓ k := by
    intro k hk
    cases ℓ <;> simp [SkewRestorationClock.Words.support, hX k hk, hY k hk]
  rw [key _ (by omega)] at hsup
  rw [key _ (by omega)]
  exact h ℓ r hr hsup

/-- **The sandwich of a cell component from one component of the mate of the form `ω ∘ D`.**  `Y₁`
is a translate of the composite of a legal mark `ω` of pitch `p` and width `w` over a connected
outer `D`, with the end windows of `H`; every connected `Y` of span `p + w` with the end windows of
`H` has the terminal head support in the initial one. -/
theorem cellSandwich_of_noncell_component {ω : MarkedInner} {D Y₁ H : Diagram} {p w : ℕ}
    {u : ℤ × ℤ} (hω : ω.IsLegal) (hD : IsConnectedSkew D) (hp : ω.period = p)
    (hwid : ω.width = w) (hp2 : 2 ≤ p) (hY₁ : Y₁ = translate u (ω.compose D))
    (hA₁ : WindowsAgree p Y₁ H) (E : Diagram) : CellSandwich E H p w := by
  intro Y hY hsY hAY _
  have hE : IsConnectedSkew ω.E := hω.1.1
  have hspE : span ω.E = p + w := by
    have : (span ω.E : ℤ) = ω.period + ω.width := hω.1.span_eq
    rw [hp, hwid] at this
    exact_mod_cast this
  have hw : w < p := hwid ▸ (Strip.width_lt_of_legal hω hp)
  have hAE : WindowsAgree p Y ω.E :=
    (hAY.trans hA₁.symm).trans (windowsAgree_composite_inner hω hD hp hY₁)
  have hEE : WindowsAgree p ω.E ω.E :=
    ⟨⟨0, by rw [translate_zero]⟩, ⟨0, by rw [translate_zero]⟩⟩
  obtain ⟨δ, hδ⟩ := eq_translate_of_windowsAgree hE hY hw hspE (by omega) hEE hAE
  obtain ⟨-, -, hT⟩ := Cell.terminalInInitial_of_legal hω hp hwid hp2
  rw [hδ]
  exact Ribbon.ySandwich_of_admission (terminalInInitial_translate hE hspE δ hT)

/-- **The same for a chart.**  `Y₁` is a translate of the parent of a proper legal chart `χ'` of
pitch `p` and width `w`. -/
theorem cellSandwich_of_noncell_chart {χ' : Chart} {Y₁ H : Diagram} {p w : ℕ}
    (hχ : χ'.IsProperLegal) (hper : χ'.period = p) (hwid : χ'.ω.width = w) (hp2 : 2 ≤ p)
    (hch : χ'.IsChartOf Y₁) (hA₁ : WindowsAgree p Y₁ H) (E : Diagram) : CellSandwich E H p w := by
  obtain ⟨u, hu⟩ := hch
  have hωp : χ'.ω.period = (p : ℤ) := by rw [← hper]; rfl
  exact cellSandwich_of_noncell_component hχ.2.2.2 hχ.1 hωp hwid hp2 hu hA₁ E

/-- **Witness at the `l = 2` pair**: the mate `l2Mate` of `l2Src` (`p = 3`, `w = 2`) has the
noncell component `[3, 11]`, so `CellSandwich E l2Mate.cells 3 2` holds for every `E`, with no
hypothesis on the cell components. -/
theorem l2_cellSandwich (E : Diagram) : CellSandwich E l2Mate.cells 3 2 := by
  obtain ⟨S, -, hW, K, -, -, -, -⟩ := l2_lem_windows_prime
  have hr : 0 < S.O₂.r := S.O₂.r_pos
  have hi : 0 < S.O₂.r := hr
  have hc := S.O₂.flags.comp 0 hi
  have he := S.O₂.e_eq 0 hi
  have hcell : S.cellOf 1 = (compProfile hc).cells := by
    simp only [Setting.cellOf, hi, dite_true]
  have hspan : span (S.cellOf 1) = 8 := by
    rw [hcell]
    have h1 := span_compProfile hc
    have h2 : span (compProfile hc).cells = Prof.span (compProfile hc) := by
      unfold Prof.span; exact Prof.span_cells (P := compProfile hc)
    rw [h2, h1, he]
    omega
  obtain ⟨χ', h1, h2, h3, h4⟩ := l2_hIH S 1 le_rfl hr (by omega)
  exact cellSandwich_of_noncell_chart h1 h2 h3 (by norm_num) h4 (hW 1 hr) E

end SkewRestorationClock.Domino
