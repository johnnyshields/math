-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineDeck.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineDeck.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineDeck.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineFinerGcd

/-!
# The grouped cofactor deck of a line finer: the transport step

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "A line finer and the complete grouped
cofactor deck" (`app:boundary`, `rt:line-finer`, the case `g = 1`).

`lineFinerDeck_of_coarse` assembles `LineFinerDeck` from its coarse statement, carried as
`LineFinerCoarse` with the paper's conclusion: the negative deck `rt:line-negative-deck`, the
recovery of the grouped source and native decks, Dodgson's identity `rt:tail-product` and the
boundary-reconstruction theorem give `V' = V` or `V' = V*` up to translation.  The final step is
proved here: a line inner and its full mark are self-reflecting, so composition commutes with
rotation (`line_compose_rotate`); `V' = V*` makes the second source a translate of the rotation
of the first, and the literal and rotation cases of `thm:recognition` give the prescribed fiber.

For a row the commutation is `𝓛_{q,w}` commuting with rotation (`liftCells_rotate`); a column is
carried to a row by antitransposing the chart (`atChart`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.MarkedInner

/-- A legal mark on a row of at least two cells is a placed row mark. -/
theorem exists_isRowMark_of_row {μ : MarkedInner} (hl : μ.IsLegal) (hrow : IsRowDiagram μ.E)
    (hcard : 2 ≤ μ.E.card) : ∃ (s : RowShift) (u : ℤ × ℤ), μ.IsRowMark s u := by
  have hEc : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨a, ha⟩ := hrow
  obtain ⟨lo, hi, hle, -, -, hE⟩ := exists_eq_translate_rowCells hEc.1 hEc.2.1 ha
  set m : ℕ := (hi - lo + 1).toNat with hm
  have hmZ : ((m : ℕ) : ℤ) = hi - lo + 1 := by rw [hm]; exact Int.toNat_of_nonneg (by omega)
  have hE' : μ.E = SkewGluing.translate (a, lo) (rowCells 0 (m : ℤ)) := by rw [hmZ]; exact hE
  have hm2 : 2 ≤ m := by
    have hc : (rowCells 0 (m : ℤ)).card = m := by
      unfold rowCells
      rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h), Int.card_Ico]
      simp
    have : μ.E.card = m := by
      rw [hE', SkewGluing.translate, Finset.card_image_of_injective _ (add_left_injective _), hc]
    omega
  obtain ⟨s, hs⟩ := MarkedInner.IsLegal.exists_isRowMark hl hE' hm2
  exact ⟨s, _, hs⟩

/-- **A row mark commutes with rotation**, up to translation. -/
theorem row_compose_rotate {μ : MarkedInner} (hl : μ.IsLegal) (hrow : IsRowDiagram μ.E)
    (hcard : 2 ≤ μ.E.card) {X : Diagram} (hX : IsConnectedSkew X) :
    ∃ v, μ.compose (SkewGluing.rotate X) =
      SkewGluing.translate v (SkewGluing.rotate (μ.compose X)) := by
  obtain ⟨s, u, hs⟩ := exists_isRowMark_of_row hl hrow hcard
  have hXr := isConnectedSkew_rotate hX
  obtain ⟨a1, ha1⟩ := rowMark_compose_eq_liftCells s hXr
  obtain ⟨a2, ha2⟩ := rowMark_compose_eq_liftCells s hX
  obtain ⟨b, hb⟩ := liftCells_rotate s hX
  refine ⟨u + a1 + b + (u + a2), ?_⟩
  rw [hs.compose hXr.2.1, hs.compose hX.2.1, ha1, ha2, hb, SkewGluing.translate_translate,
    SkewGluing.translate_translate, SkewGluing.translate_translate, rotate_translate_eq,
    SkewGluing.translate_translate]
  congr 1
  abel

/-- **A line mark commutes with rotation**, up to translation. -/
theorem line_compose_rotate {μ : MarkedInner} {X : Diagram}
    (hμ : (⟨X, μ⟩ : Chart).IsProperLegal) (hline : LineInner μ) :
    ∃ v, μ.compose (SkewGluing.rotate X) =
      SkewGluing.translate v (SkewGluing.rotate (μ.compose X)) := by
  have hX : IsConnectedSkew X := hμ.1
  have hl : μ.IsLegal := hμ.2.2.2
  have hcard : 2 ≤ μ.E.card := hμ.2.2.1
  rcases hline with hrow | hcol
  · exact row_compose_rotate hl hrow hcard hX
  · set χ : Chart := ⟨X, μ⟩ with hχ
    have hβ := atChart_isProperLegal hμ
    have hβrow : IsRowDiagram (atChart χ).ω.E := by
      rw [atChart_E]; exact isRowDiagram_antitranspose hcol
    have hβcard : 2 ≤ (atChart χ).ω.E.card := by rw [atChart_E, card_antitranspose]; exact hcard
    have hrot : atOuter χ (SkewGluing.rotate X) = SkewGluing.rotate (atOuter χ X) := by
      unfold atOuter; split_ifs
      · exact antitranspose_rotate X
      · rfl
    obtain ⟨v, hv⟩ := row_compose_rotate hβ.2.2.2 hβrow hβcard (atOuter_conn χ hX)
    rw [← hrot, atChart_compose hl (isConnectedSkew_rotate hX), atChart_compose hl hX] at hv
    refine ⟨atVec v, ?_⟩
    have e := congrArg antitranspose hv
    rw [antitranspose_antitranspose, antitranspose_translate, antitranspose_rotate,
      antitranspose_antitranspose] at e
    exact e

/-- **`rt:line-finer`, `g = 1`, the coarse statement.**  The negative deck
`rt:line-negative-deck`, connected primality and the positive row degree recover the grouped
source and native decks; Dodgson's identity `rt:tail-product`, connected primality and boundary
reconstruction give `V' = V` or `V' = V*`, up to translation. -/
def LineFinerCoarse : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (η₂ μ : MarkedInner) (V V' : Diagram),
    LineFinerSetting n F H χ ψ η₂ μ V V' → Int.gcd μ.period χ.period = 1 →
    (∃ t, V' = SkewGluing.translate t V) ∨
      ∃ t, V' = SkewGluing.translate t (SkewGluing.rotate V)

/-- **`rt:line-finer`, `g = 1`**, from its coarse statement. -/
theorem lineFinerDeck_of_coarse (hC : LineFinerCoarse) : LineFinerDeck := by
  intro n F H χ ψ η₂ μ V V' hset hg
  have hC' := hC n F H χ ψ η₂ μ V V' hset hg
  obtain ⟨h, hp, -, -, hη, hVmin, hV'min, -, hline, -, hlit⟩ := hset
  rcases hC' with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact absurd ⟨t, ht⟩ hlit
  obtain ⟨t0, ht0⟩ := hVmin.2.1
  obtain ⟨t1, ht1⟩ := hV'min.2.1
  have hVc : IsConnectedSkew V := hVmin.1.1
  obtain ⟨v, hv⟩ := line_compose_rotate hVmin.1 hline
  -- the second source is a translate of the rotation of the first
  have hU : η₂.E = SkewGluing.translate (t1 + (μ.outerShift t + v) + t0)
      (SkewGluing.rotate χ.ω.E) := by
    have e3 : η₂.E = SkewGluing.translate t1 (μ.compose V') := ht1
    have e0 : χ.ω.E = SkewGluing.translate t0 (μ.compose V) := ht0
    rw [e3, ht, MarkedInner.compose_translate_outer t (isConnectedSkew_rotate hVc).2.1 μ, hv, e0,
      rotate_translate_eq, SkewGluing.translate_translate, SkewGluing.translate_translate,
      SkewGluing.translate_translate]
    congr 1
    abel
  apply literal_mainFiber h hp
  rcases hη with rfl | rfl
  · exact Or.inr ⟨_, hU⟩
  · left
    refine ⟨-(t1 + (μ.outerShift t + v) + t0), ?_⟩
    have e : ψ.ω.E = SkewGluing.rotate ψ.ω.rotate.E := by
      change ψ.ω.E = SkewGluing.rotate (SkewGluing.rotate ψ.ω.E)
      rw [SkewGluing.rotate_rotate]
    rw [e, hU, rotate_translate_eq, SkewGluing.rotate_rotate]

end SkewRibbonRecognition
