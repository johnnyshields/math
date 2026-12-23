/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/Register.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.Block0
import SkewRestorationClock.Domino.SkewLawDomino
import SkewRestorationClock.Domino.TurnRelation
import SkewRestorationClock.Words.ChartInner
import SkewRestorationClock.Words.Windows
import SkewRestorationClock.Statements.Probes

/-!
# `lem:register`: equal words on the two windows

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`lem:register`, forward direction: "By `eq:period-sum` the opposite readings have the same upper
equality, giving the true final window").

`empty_turned`: if the transformed difference `P₁ - P₃` of the source and mate strips has all
entries of order at least `1` (an empty color), so has `P₂ - P₄` of the two turned strips, because
`(P₁ + P₂) - (P₃ + P₄)` has entries of order at least `p + 1`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

theorem empty_turned {r p : ℕ} (PF PH : Profile (r + 1)) (hS : PF.schur = PH.schur) (hp : 0 < p)
    (hspan : 2 * p ≤ Prof.span PF + 1) (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries)
    (hU : ∃ hm : Prof.span PH = Prof.span PF,
      S₁.U = unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries ∧
      S₂.U = unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries ∧
      S₃.U = unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries ∧
      S₄.U = unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries)
    {K' : Type*} [Field K'] [Algebra LambdaField K'] {ζ : K'}
    (h13 : ∀ i j : Fin p, OrdGe 1 (tSeries p ζ (fun a b =>
      (cycProj S₁.L jtSeries S₁.û - cycProj S₃.L jtSeries S₃.û) a b) i j)) (i j : Fin p) :
    OrdGe 1 (tSeries p ζ (fun a b =>
      (cycProj S₂.L jtSeries S₂.û - cycProj S₄.L jtSeries S₄.û) a b) i j) := by
  have e : (cycProj S₂.L jtSeries S₂.û - cycProj S₄.L jtSeries S₄.û) =
      (((cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û) -
        (cycProj S₃.L jtSeries S₃.û + cycProj S₄.L jtSeries S₄.û)) -
        (cycProj S₁.L jtSeries S₁.û - cycProj S₃.L jtSeries S₃.û)) := by abel
  rw [e, tSeries_sub hp]
  have hΔ : OrdGe ((p : ℤ) + 1) (tSeries p ζ (fun a b =>
      ((cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û) -
        (cycProj S₃.L jtSeries S₃.û + cycProj S₄.L jtSeries S₄.û)) a b) i j) := by
    intro e he
    rw [coeff_tSeries]
    exact defect_transform_order PF PH hS hp hspan S₁ S₂ S₃ S₄ hU (i : ℕ) (j : ℕ) he
  exact (hΔ.mono (by omega)).sub (h13 i j)

theorem rot_words {n : ℕ} (P : Profile n) {j : ℕ} (hj : j ≤ Prof.span P) :
    wordX P.rotate.cells j = wordY P.cells (Prof.span P - j) ∧
      wordY P.rotate.cells j = wordX P.cells (Prof.span P - j) := by
  have hc := P.isConnectedSkew_cells
  have hrc := isConnectedSkew_rotate hc
  have hsp : span P.cells = Prof.span P := Prof.span_cells
  rw [P.cells_rotate]
  have hjs : j ≤ span (rotate P.cells) := by rw [span_rotate, hsp]; exact hj
  rw [wordX_translate hrc _ hjs, wordY_translate hrc _ hjs, wordX_rotate hc (by rw [hsp]; exact hj),
    wordY_rotate hc (by rw [hsp]; exact hj), hsp]
  exact ⟨rfl, rfl⟩

theorem eq_of_iff01 {a b : ℤ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (h : a = 1 ↔ b = 1) :
    a = b := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp_all

theorem empty_turned_blue {r p : ℕ} (PF PH : Profile (r + 1)) (hS : PF.schur = PH.schur)
    (hp : 0 < p)
    (hspan : 2 * p ≤ Prof.span PF + 1) (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries)
    (hU : ∃ hm : Prof.span PH = Prof.span PF,
      S₁.U = unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries ∧
      S₂.U = unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries ∧
      S₃.U = unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries ∧
      S₄.U = unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries)
    {K' : Type*} [Field K'] [Algebra LambdaField K'] {ζ : K'}
    (h14 : ∀ i j : Fin p, OrdGe 1 (tSeries p ζ (fun a b =>
      (cycProj S₁.L jtSeries S₁.û - cycProj S₄.L jtSeries S₄.û) a b) i j)) (i j : Fin p) :
    OrdGe 1 (tSeries p ζ (fun a b =>
      (cycProj S₂.L jtSeries S₂.û - cycProj S₃.L jtSeries S₃.û) a b) i j) := by
  have e : (cycProj S₂.L jtSeries S₂.û - cycProj S₃.L jtSeries S₃.û) =
      (((cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û) -
        (cycProj S₃.L jtSeries S₃.û + cycProj S₄.L jtSeries S₄.û)) -
        (cycProj S₁.L jtSeries S₁.û - cycProj S₄.L jtSeries S₄.û)) := by abel
  rw [e, tSeries_sub hp]
  have hΔ : OrdGe ((p : ℤ) + 1) (tSeries p ζ (fun a b =>
      ((cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û) -
        (cycProj S₃.L jtSeries S₃.û + cycProj S₄.L jtSeries S₄.û)) a b) i j) := by
    intro e he
    rw [coeff_tSeries]
    exact defect_transform_order PF PH hS hp hspan S₁ S₂ S₃ S₄ hU (i : ℕ) (j : ℕ) he
  exact (hΔ.mono (by omega)).sub (h14 i j)

universe u

/-- Universal form of `register_forward_words`: arbitrary strips with the finite-signal
hypotheses. -/
theorem register_forward_words_of {r p w : ℕ} {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hp : 2 ≤ p) (hw : w < p)
    (hNF : span F = 2 * p + w) (hNH : span H = 2 * p + w)
    (hVF : (diagramVariesSet F p).card ≤ 2) (hVH : (diagramVariesSet H p).card ≤ 2)
    {PF PH : Profile (r + 1)} (hcF : cellProfile F = ⟨r + 1, PF⟩)
    (hcH : cellProfile H = ⟨r + 1, PH⟩) (hS : PF.schur = PH.schur)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries)
    (h1 : S₁.U = unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries)
    (h2 : S₂.U = unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries)
    (h3 : S₃.U = unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
    (h4 : S₄.U = unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
    {K' : Type u} [Field K'] [Algebra LambdaField K'] {ζ : K'} (hζ : IsPrimitiveRoot ζ p)
    (hpK : (p : K') ≠ 0)
    (h13 : ∀ i j : Fin p, OrdGe 1 (tSeries p ζ (fun a b =>
      (cycProj S₁.L jtSeries S₁.û - cycProj S₃.L jtSeries S₃.û) a b) i j)) :
    (∀ k, 1 ≤ k → k < p → wordX F k = wordX H k ∧ wordY F k = wordY H k) ∧
      (∀ j, 1 ≤ j → j < p → wordX F (span F - j) = wordX H (span F - j) ∧
        wordY F (span F - j) = wordY H (span F - j)) := by
  obtain ⟨w', rfl⟩ : ∃ w', p = w' + 1 := ⟨p - 1, by omega⟩
  have hspF : Prof.span PF = span F := by
    have := span_cellProfile hF; rw [hcF] at this; exact this
  have hspH : Prof.span PH = span H := by
    have := span_cellProfile hH; rw [hcH] at this; exact this
  have hrF := isConnectedSkew_rotate hF
  have hrH := isConnectedSkew_rotate hH
  have hVrF : (diagramVariesSet (rotate F) (w' + 1)).card ≤ 2 :=
    (card_varies_rotate hF (by omega) (by omega)).trans hVF
  have hVrH : (diagramVariesSet (rotate H) (w' + 1)).card ≤ 2 :=
    (card_varies_rotate hH (by omega) (by omega)).trans hVH
  have hNrF : span (rotate F) = 2 * (w' + 1) + w := by rw [span_rotate]; exact hNF
  have hNrH : span (rotate H) = 2 * (w' + 1) + w := by rw [span_rotate]; exact hNH
  -- heights at the cut
  have hHF : heightB PF.cells w' = 1 := by
    have h := (domino_word_facts hF hp hw hNF hVF).2.1
    have e := heightB_cellProfile hF (k := w' + 1 - 1) (by omega)
    rw [hcF] at e
    rw [show w' + 1 - 1 = w' by omega] at h e
    exact e.trans h
  have hHH : heightB PH.cells w' = 1 := by
    have h := (domino_word_facts hH hp hw hNH hVH).2.1
    have e := heightB_cellProfile hH (k := w' + 1 - 1) (by omega)
    rw [hcH] at e
    rw [show w' + 1 - 1 = w' by omega] at h e
    exact e.trans h
  have hcrF := cellProfile_rotate hF
  have hcrH := cellProfile_rotate hH
  rw [hcF] at hcrF
  rw [hcH] at hcrH
  have hHrF : heightB PF.rotate.cells w' = 1 := by
    have h := (domino_word_facts hrF hp hw hNrF hVrF).2.1
    have e := heightB_cellProfile hrF (k := w' + 1 - 1) (by rw [span_rotate]; omega)
    rw [hcrF] at e
    rw [show w' + 1 - 1 = w' by omega] at h e
    exact e.trans h
  have hHrH : heightB PH.rotate.cells w' = 1 := by
    have h := (domino_word_facts hrH hp hw hNrH hVrH).2.1
    have e := heightB_cellProfile hrH (k := w' + 1 - 1) (by rw [span_rotate]; omega)
    rw [hcrH] at e
    rw [show w' + 1 - 1 = w' by omega] at h e
    exact e.trans h
  obtain ⟨hm, -⟩ := hW_of_schur_eq PF PH hS
  have hU : ∃ hm : Prof.span PH = Prof.span PF,
      S₁.U = unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries ∧
      S₂.U = unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries ∧
      S₃.U = unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries ∧
      S₄.U = unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries :=
    ⟨hm, h1, h2, by rw [h3]; exact (unitU_cast hm jtSeries _).symm,
      by rw [h4]; exact (unitU_antiT_cast hm jtSeries _).symm⟩
  have hm₁ : 2 * (w' + 1) ≤ Prof.span PF := by omega
  have hm₂ : 2 * (w' + 1) ≤ Prof.span PH := by omega
  have e24 := empty_turned PF PH hS (Nat.succ_pos w') (by omega) S₁ S₂ S₃ S₄ hU h13
  have fw1 := first_window_words_eq PF PH hm₁ hm₂ hHF hHH S₁ S₃ h1 h3 hζ hpK h13
  have hspr : ∀ P : Profile (r + 1), Prof.span P.rotate = Prof.span P := fun P => span_rotate_eq P
  have fw2 := first_window_words_eq PF.rotate PH.rotate (by rw [hspr]; exact hm₁)
    (by rw [hspr]; exact hm₂) hHrF hHrH S₂ S₄ (h2.trans (unitU_rotate PF).symm)
    (h4.trans (unitU_rotate PH).symm) hζ hpK e24
  have wx : ∀ k, wordX F k = wordX PF.cells k := fun k => by
    have := wordX_cellProfile hF k; rw [hcF] at this; exact this
  have wy : ∀ k, wordY F k = wordY PF.cells k := fun k => by
    have := wordY_cellProfile hF k; rw [hcF] at this; exact this
  have vx : ∀ k, wordX H k = wordX PH.cells k := fun k => by
    have := wordX_cellProfile hH k; rw [hcH] at this; exact this
  have vy : ∀ k, wordY H k = wordY PH.cells k := fun k => by
    have := wordY_cellProfile hH k; rw [hcH] at this; exact this
  refine ⟨fun k hk1 hk => ?_, fun j hj1 hj => ?_⟩
  · obtain ⟨hX, hY⟩ := fw1 k hk
    refine ⟨?_, ?_⟩
    · rw [wx, vx]
      exact eq_of_iff01 (by rw [← wx]; exact wordX_01 hF k) (by rw [← vx]; exact wordX_01 hH k) hX
    · rw [wy, vy]
      exact eq_of_iff01 (by rw [← wy]; exact wordY_01 hF k) (by rw [← vy]; exact wordY_01 hH k)
        (hY (by omega))
  · obtain ⟨hX, hY⟩ := fw2 j hj
    have hjF : j ≤ Prof.span PF := by omega
    have hjH : j ≤ Prof.span PH := by omega
    obtain ⟨rF1, rF2⟩ := rot_words PF hjF
    obtain ⟨rH1, rH2⟩ := rot_words PH hjH
    rw [hm] at rH1 rH2
    rw [rF1, rH1] at hX
    rw [rF2, rH2] at hY
    have hsF : span F - j = Prof.span PF - j := by rw [hspF]
    refine ⟨?_, ?_⟩
    · rw [hsF, wx, vx]
      exact eq_of_iff01 (by rw [← wx]; exact wordX_01 hF _) (by rw [← vx]; exact wordX_01 hH _)
        (hY (by omega))
    · rw [hsF, wy, vy]
      exact eq_of_iff01 (by rw [← wy]; exact wordY_01 hF _) (by rw [← vy]; exact wordY_01 hH _) hX

/-- **`lem:register`, forward direction at the level of words.**  For two Schur-equal domino charts
`F`, `H` (span `2p + w`), there are strips such that over every field `K'` with a primitive `p`-th
root of unity: if the transformed difference `P₁ - P₃` has an empty color, the words of `F` and `H`
agree on the first window `[1, p)` and on the last window `span - j`, `1 ≤ j < p`. -/
theorem register_forward_words {r p w : ℕ} {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hp : 2 ≤ p) (hw : w < p)
    (hNF : span F = 2 * p + w) (hNH : span H = 2 * p + w)
    (hVF : (diagramVariesSet F p).card ≤ 2) (hVH : (diagramVariesSet H p).card ≤ 2)
    {PF PH : Profile (r + 1)} (hcF : cellProfile F = ⟨r + 1, PF⟩)
    (hcH : cellProfile H = ⟨r + 1, PH⟩) (hS : PF.schur = PH.schur) :
    ∃ S₁ _S₂ S₃ _S₄ : AnyStrip LambdaField p jtSeries,
      ∀ (K' : Type u) [Field K'] [Algebra LambdaField K'] (ζ : K'), IsPrimitiveRoot ζ p →
        (p : K') ≠ 0 →
        (∀ i j : Fin p, OrdGe 1 (tSeries p ζ (fun a b =>
          (cycProj S₁.L jtSeries S₁.û - cycProj S₃.L jtSeries S₃.û) a b) i j)) →
        (∀ k, 1 ≤ k → k < p → wordX F k = wordX H k ∧ wordY F k = wordY H k) ∧
        (∀ j, 1 ≤ j → j < p → wordX F (span F - j) = wordX H (span F - j) ∧
          wordY F (span F - j) = wordY H (span F - j)) := by
  obtain ⟨S₁, h1, -⟩ := anyStrip_exists hF hp hw hNF hVF
  obtain ⟨S₂, h2, -⟩ := turnedStrip_exists hF hp hw hNF hVF
  obtain ⟨S₃, h3, -⟩ := anyStrip_exists hH hp hw hNH hVH
  obtain ⟨S₄, h4, -⟩ := turnedStrip_exists hH hp hw hNH hVH
  rw [hcF] at h1 h2
  rw [hcH] at h3 h4
  refine ⟨S₁, S₂, S₃, S₄, fun K' _ _ ζ hζ hpK h13 => ?_⟩
  exact register_forward_words_of hF hH hp hw hNF hNH hVF hVH hcF hcH hS S₁ S₂ S₃ S₄ h1 h2 h3 h4
    hζ hpK h13


/-- Universal form of `register_forward_words_blue`: arbitrary strips with the finite-signal
hypotheses. -/
theorem register_forward_words_blue_of {r p w : ℕ} {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hp : 2 ≤ p) (hw : w < p)
    (hNF : span F = 2 * p + w) (hNH : span H = 2 * p + w)
    (hVF : (diagramVariesSet F p).card ≤ 2) (hVH : (diagramVariesSet H p).card ≤ 2)
    {PF PH : Profile (r + 1)} (hcF : cellProfile F = ⟨r + 1, PF⟩)
    (hcH : cellProfile H = ⟨r + 1, PH⟩) (hS : PF.schur = PH.schur)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries)
    (h1 : S₁.U = unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries)
    (h2 : S₂.U = unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries)
    (h3 : S₃.U = unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
    (h4 : S₄.U = unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
    {K' : Type u} [Field K'] [Algebra LambdaField K'] {ζ : K'} (hζ : IsPrimitiveRoot ζ p)
    (hpK : (p : K') ≠ 0)
    (h14 : ∀ i j : Fin p, OrdGe 1 (tSeries p ζ (fun a b =>
      (cycProj S₁.L jtSeries S₁.û - cycProj S₄.L jtSeries S₄.û) a b) i j)) :
    (∀ k, 1 ≤ k → k < p → wordX F k = wordX (rotate H) k ∧ wordY F k = wordY (rotate H) k) ∧
      (∀ j, 1 ≤ j → j < p → wordX F (span F - j) = wordX (rotate H) (span F - j) ∧
        wordY F (span F - j) = wordY (rotate H) (span F - j)) := by
  obtain ⟨w', rfl⟩ : ∃ w', p = w' + 1 := ⟨p - 1, by omega⟩
  have hspF : Prof.span PF = span F := by
    have := span_cellProfile hF; rw [hcF] at this; exact this
  have hspH : Prof.span PH = span H := by
    have := span_cellProfile hH; rw [hcH] at this; exact this
  have hrF := isConnectedSkew_rotate hF
  have hrH := isConnectedSkew_rotate hH
  have hVrF : (diagramVariesSet (rotate F) (w' + 1)).card ≤ 2 :=
    (card_varies_rotate hF (by omega) (by omega)).trans hVF
  have hVrH : (diagramVariesSet (rotate H) (w' + 1)).card ≤ 2 :=
    (card_varies_rotate hH (by omega) (by omega)).trans hVH
  have hNrF : span (rotate F) = 2 * (w' + 1) + w := by rw [span_rotate]; exact hNF
  have hNrH : span (rotate H) = 2 * (w' + 1) + w := by rw [span_rotate]; exact hNH
  -- heights at the cut
  have hHF : heightB PF.cells w' = 1 := by
    have h := (domino_word_facts hF hp hw hNF hVF).2.1
    have e := heightB_cellProfile hF (k := w' + 1 - 1) (by omega)
    rw [hcF] at e
    rw [show w' + 1 - 1 = w' by omega] at h e
    exact e.trans h
  have hHH : heightB PH.cells w' = 1 := by
    have h := (domino_word_facts hH hp hw hNH hVH).2.1
    have e := heightB_cellProfile hH (k := w' + 1 - 1) (by omega)
    rw [hcH] at e
    rw [show w' + 1 - 1 = w' by omega] at h e
    exact e.trans h
  have hcrF := cellProfile_rotate hF
  have hcrH := cellProfile_rotate hH
  rw [hcF] at hcrF
  rw [hcH] at hcrH
  have hHrF : heightB PF.rotate.cells w' = 1 := by
    have h := (domino_word_facts hrF hp hw hNrF hVrF).2.1
    have e := heightB_cellProfile hrF (k := w' + 1 - 1) (by rw [span_rotate]; omega)
    rw [hcrF] at e
    rw [show w' + 1 - 1 = w' by omega] at h e
    exact e.trans h
  have hHrH : heightB PH.rotate.cells w' = 1 := by
    have h := (domino_word_facts hrH hp hw hNrH hVrH).2.1
    have e := heightB_cellProfile hrH (k := w' + 1 - 1) (by rw [span_rotate]; omega)
    rw [hcrH] at e
    rw [show w' + 1 - 1 = w' by omega] at h e
    exact e.trans h
  obtain ⟨hm, -⟩ := hW_of_schur_eq PF PH hS
  have hU : ∃ hm : Prof.span PH = Prof.span PF,
      S₁.U = unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries ∧
      S₂.U = unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries ∧
      S₃.U = unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries ∧
      S₄.U = unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries :=
    ⟨hm, h1, h2, by rw [h3]; exact (unitU_cast hm jtSeries _).symm,
      by rw [h4]; exact (unitU_antiT_cast hm jtSeries _).symm⟩
  have hm₁ : 2 * (w' + 1) ≤ Prof.span PF := by omega
  have hm₂ : 2 * (w' + 1) ≤ Prof.span PH := by omega
  have e23 := empty_turned_blue PF PH hS (Nat.succ_pos w') (by omega) S₁ S₂ S₃ S₄ hU h14
  have hspr : ∀ P : Profile (r + 1), Prof.span P.rotate = Prof.span P := fun P => span_rotate_eq P
  have fw1 := first_window_words_eq PF PH.rotate hm₁ (by rw [hspr]; exact hm₂) hHF hHrH S₁ S₄ h1
    (h4.trans (unitU_rotate PH).symm) hζ hpK h14
  have fw2 := first_window_words_eq PF.rotate PH (by rw [hspr]; exact hm₁) hm₂ hHrF hHH S₂ S₃
    (h2.trans (unitU_rotate PF).symm) h3 hζ hpK e23
  have wx : ∀ k, wordX F k = wordX PF.cells k := fun k => by
    have := wordX_cellProfile hF k; rw [hcF] at this; exact this
  have wy : ∀ k, wordY F k = wordY PF.cells k := fun k => by
    have := wordY_cellProfile hF k; rw [hcF] at this; exact this
  have vx : ∀ k, wordX H k = wordX PH.cells k := fun k => by
    have := wordX_cellProfile hH k; rw [hcH] at this; exact this
  have vy : ∀ k, wordY H k = wordY PH.cells k := fun k => by
    have := wordY_cellProfile hH k; rw [hcH] at this; exact this
  have hsPP : Prof.span PH = Prof.span PF := hm
  have hsF : ∀ j, span F - j = Prof.span PF - j := fun j => by rw [hspF]
  have hsH : ∀ j, span H - j = Prof.span PF - j := fun j => by rw [hNH, ← hNF, hspF]
  refine ⟨fun k hk1 hk => ?_, fun j hj1 hj => ?_⟩
  · obtain ⟨hX, hY⟩ := fw1 k hk
    have hkF : k ≤ Prof.span PH := by omega
    obtain ⟨rH1, rH2⟩ := rot_words PH hkF
    rw [rH1] at hX
    rw [rH2] at hY
    rw [wordX_rotate hH (by omega), wordY_rotate hH (by omega), hsH, vy, vx, wx, wy]
    rw [hsPP] at hX hY
    refine ⟨?_, ?_⟩
    · exact eq_of_iff01 (by rw [← wx]; exact wordX_01 hF k)
        (by rw [← vy, ← hsH]; exact wordY_01 hH _)
        hX
    · exact eq_of_iff01 (by rw [← wy]; exact wordY_01 hF k)
        (by rw [← vx, ← hsH]; exact wordX_01 hH _)
        (hY (by omega))
  · obtain ⟨hX, hY⟩ := fw2 j hj
    have hjF : j ≤ Prof.span PF := by omega
    obtain ⟨rF1, rF2⟩ := rot_words PF hjF
    rw [rF1] at hX
    rw [rF2] at hY
    have hjH : j ≤ span H := by omega
    have e1 : wordX (rotate H) (span F - j) = wordY H j := by
      rw [wordX_rotate hH (by omega), hNF, ← hNH]; congr 1; omega
    have e2 : wordY (rotate H) (span F - j) = wordX H j := by
      rw [wordY_rotate hH (by omega), hNF, ← hNH]; congr 1; omega
    rw [e1, e2, hsF, wx, wy, vx, vy]
    refine ⟨?_, ?_⟩
    · exact eq_of_iff01 (by rw [← wx]; exact wordX_01 hF _) (by rw [← vy]; exact wordY_01 hH _)
        (hY (by omega))
    · exact eq_of_iff01 (by rw [← wy]; exact wordY_01 hF _) (by rw [← vx]; exact wordX_01 hH _) hX

/-- **`lem:register`, forward direction at the level of words.**  For two Schur-equal domino charts
`F`, `H` (span `2p + w`), there are strips such that over every field `K'` with a primitive `p`-th
root of unity: if the transformed difference `P₁ - P₃` has an empty color, the words of `F` and `H`
agree on the first window `[1, p)` and on the last window `span - j`, `1 ≤ j < p`. -/
theorem register_forward_words_blue {r p w : ℕ} {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hp : 2 ≤ p) (hw : w < p)
    (hNF : span F = 2 * p + w) (hNH : span H = 2 * p + w)
    (hVF : (diagramVariesSet F p).card ≤ 2) (hVH : (diagramVariesSet H p).card ≤ 2)
    {PF PH : Profile (r + 1)} (hcF : cellProfile F = ⟨r + 1, PF⟩)
    (hcH : cellProfile H = ⟨r + 1, PH⟩) (hS : PF.schur = PH.schur) :
    ∃ S₁ _S₂ _S₃ S₄ : AnyStrip LambdaField p jtSeries,
      ∀ (K' : Type u) [Field K'] [Algebra LambdaField K'] (ζ : K'), IsPrimitiveRoot ζ p →
        (p : K') ≠ 0 →
        (∀ i j : Fin p, OrdGe 1 (tSeries p ζ (fun a b =>
          (cycProj S₁.L jtSeries S₁.û - cycProj S₄.L jtSeries S₄.û) a b) i j)) →
        (∀ k, 1 ≤ k → k < p → wordX F k = wordX (rotate H) k ∧ wordY F k = wordY (rotate H) k) ∧
        (∀ j, 1 ≤ j → j < p → wordX F (span F - j) = wordX (rotate H) (span F - j) ∧
          wordY F (span F - j) = wordY (rotate H) (span F - j)) := by
  obtain ⟨S₁, h1, -⟩ := anyStrip_exists hF hp hw hNF hVF
  obtain ⟨S₂, h2, -⟩ := turnedStrip_exists hF hp hw hNF hVF
  obtain ⟨S₃, h3, -⟩ := anyStrip_exists hH hp hw hNH hVH
  obtain ⟨S₄, h4, -⟩ := turnedStrip_exists hH hp hw hNH hVH
  rw [hcF] at h1 h2
  rw [hcH] at h3 h4
  refine ⟨S₁, S₂, S₃, S₄, fun K' _ _ ζ hζ hpK h14 => ?_⟩
  exact register_forward_words_blue_of hF hH hp hw hNF hNH hVF hVH hcF hcH hS S₁ S₂ S₃ S₄ h1 h2 h3
    h4 hζ hpK h14

/-- **The inners are translates when the parents' words agree on the two windows.**  For proper
legal charts `χ`, `χ'` of `F`, `H` (span `2p + w`) of pitch `p` and width `w`, equal words of `F`
and `H` on `[1, p)` and at `span - j`, `1 ≤ j < p`, give equal words of the inners on both windows,
hence `χ'.ω.E` is a translate of `χ.ω.E`. -/
theorem inner_translate_of_words {F H : Diagram} (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    {χ χ' : Chart} (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal) (hch : χ.IsChartOf F)
    (hch' : χ'.IsChartOf H) {p w : ℕ} (hper : χ.period = p) (hper' : χ'.period = p)
    (hwid : χ.ω.width = w) (hwid' : χ'.ω.width = w) (hp : 2 ≤ p) (hw : w < p)
    (hNF : span F = 2 * p + w) (hNH : span H = 2 * p + w)
    (W1 : ∀ k, 1 ≤ k → k < p → wordX F k = wordX H k ∧ wordY F k = wordY H k)
    (W2 : ∀ j, 1 ≤ j → j < p → wordX F (span F - j) = wordX H (span F - j) ∧
      wordY F (span F - j) = wordY H (span F - j)) :
    ∃ v, χ'.ω.E = translate v χ.ω.E := by
  have hE := chart_inner_words hF hχ hch hper hwid hp (M := 2) le_rfl hw hNF
  have hE' := chart_inner_words hH hχ' hch' hper' hwid' hp (M := 2) le_rfl hw hNH
  obtain ⟨-, hEw, -, -, -⟩ := chart_facts hF hχ hch hper hwid hp (M := 2) le_rfl hw hNF
  obtain ⟨-, hEw', -, -, -⟩ := chart_facts hH hχ' hch' hper' hwid' hp (M := 2) le_rfl hw hNH
  obtain ⟨-, -, -, hleg⟩ := hχ
  obtain ⟨-, -, -, hleg'⟩ := hχ'
  have hall : ∀ k, 1 ≤ k → k < p + w →
      wordX χ.ω.E k = wordX χ'.ω.E k ∧ wordY χ.ω.E k = wordY χ'.ω.E k := by
    intro k hk1 hk
    rw [(hE k hk.le).1, (hE k hk.le).2, (hE' k hk.le).1, (hE' k hk.le).2]
    by_cases hkp : k < p
    · rw [innerSel_lt hkp, innerSel_lt hkp, innerSel_lt hkp, innerSel_lt hkp]
      exact W1 k hk1 hkp
    · rw [innerSel_ge (not_lt.mp hkp), innerSel_ge (not_lt.mp hkp), innerSel_ge (not_lt.mp hkp),
        innerSel_ge (not_lt.mp hkp)]
      have hpos : (2 - 1) * p + k = span F - (p + w - k) := by omega
      have h := W2 (p + w - k) (by omega) (by omega)
      rw [hpos]
      exact h
  exact eq_translate_of_window_words hleg.1.1 hleg'.1.1 hw hEw hEw'
    (fun k hk1 hk => hall k hk1 (by omega)) (fun k hk1 hk => hall k (by omega) hk)

/-- **`lem:register`, forward direction (empty color of `D = P₁ - P₃`).**  Let `χ`, `χ'` be proper
legal charts of two Schur-equal domino parents `F`, `H` of the same pitch and width.  There are
strips such that over every field `K'` with a primitive `p`-th root of unity, if the transformed
difference `P₁ - P₃` has an empty color, the inner of `χ'` is a translate of the inner of `χ`:
`InnerSettled χ χ'`. -/
theorem lem_register_forward {r p w : ℕ} {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hp : 2 ≤ p) (hw : w < p)
    (hNF : span F = 2 * p + w) (hNH : span H = 2 * p + w)
    (hVF : (diagramVariesSet F p).card ≤ 2) (hVH : (diagramVariesSet H p).card ≤ 2)
    {PF PH : Profile (r + 1)} (hcF : cellProfile F = ⟨r + 1, PF⟩)
    (hcH : cellProfile H = ⟨r + 1, PH⟩) (hS : PF.schur = PH.schur)
    {χ χ' : Chart} (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal) (hch : χ.IsChartOf F)
    (hch' : χ'.IsChartOf H) (hper : χ.period = p) (hper' : χ'.period = p)
    (hwid : χ.ω.width = w) (hwid' : χ'.ω.width = w) :
    ∃ S₁ _S₂ S₃ _S₄ : AnyStrip LambdaField p jtSeries,
      ∀ (K' : Type u) [Field K'] [Algebra LambdaField K'] (ζ : K'), IsPrimitiveRoot ζ p →
        (p : K') ≠ 0 →
        (∀ i j : Fin p, OrdGe 1 (tSeries p ζ (fun a b =>
          (cycProj S₁.L jtSeries S₁.û - cycProj S₃.L jtSeries S₃.û) a b) i j)) →
        SkewRestorationClock.InnerSettled χ χ' := by
  obtain ⟨S₁, S₂, S₃, S₄, h⟩ := register_forward_words hF hH hp hw hNF hNH hVF hVH hcF hcH hS
  refine ⟨S₁, S₂, S₃, S₄, fun K' _ _ ζ hζ hpK h13 => ?_⟩
  obtain ⟨W1, W2⟩ := h K' ζ hζ hpK h13
  obtain ⟨v, hv⟩ := inner_translate_of_words hF hH hχ hχ' hch hch' hper hper' hwid hwid' hp hw
    hNF hNH W1 W2
  exact ⟨v, Or.inl hv⟩

/-- **`lem:register`, forward direction (empty color of `B = P₁ - P₄`).**  The same conclusion in
the blue case: the inner of `χ'` is a translate of the half-turn of the inner of `χ`. -/
theorem lem_register_forward_blue {r p w : ℕ} {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hp : 2 ≤ p) (hw : w < p)
    (hNF : span F = 2 * p + w) (hNH : span H = 2 * p + w)
    (hVF : (diagramVariesSet F p).card ≤ 2) (hVH : (diagramVariesSet H p).card ≤ 2)
    {PF PH : Profile (r + 1)} (hcF : cellProfile F = ⟨r + 1, PF⟩)
    (hcH : cellProfile H = ⟨r + 1, PH⟩) (hS : PF.schur = PH.schur)
    {χ χ' : Chart} (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal) (hch : χ.IsChartOf F)
    (hch' : χ'.IsChartOf H) (hper : χ.period = p) (hper' : χ'.period = p)
    (hwid : χ.ω.width = w) (hwid' : χ'.ω.width = w) :
    ∃ S₁ _S₂ _S₃ S₄ : AnyStrip LambdaField p jtSeries,
      ∀ (K' : Type u) [Field K'] [Algebra LambdaField K'] (ζ : K'), IsPrimitiveRoot ζ p →
        (p : K') ≠ 0 →
        (∀ i j : Fin p, OrdGe 1 (tSeries p ζ (fun a b =>
          (cycProj S₁.L jtSeries S₁.û - cycProj S₄.L jtSeries S₄.û) a b) i j)) →
        SkewRestorationClock.InnerSettled χ χ' := by
  obtain ⟨S₁, S₂, S₃, S₄, h⟩ := register_forward_words_blue hF hH hp hw hNF hNH hVF hVH hcF hcH hS
  refine ⟨S₁, S₂, S₃, S₄, fun K' _ _ ζ hζ hpK h14 => ?_⟩
  obtain ⟨W1, W2⟩ := h K' ζ hζ hpK h14
  have hNrH : span (rotate H) = 2 * p + w := by rw [span_rotate]; exact hNH
  obtain ⟨v, hv⟩ := inner_translate_of_words hF (isConnectedSkew_rotate hH) hχ hχ'.rotate hch
    (SkewGluing.TwoRoots.chart_rotate hχ' hch') hper hper' hwid
    ((MarkedInner.width_rotate χ'.ω).trans hwid') hp hw hNF hNrH W1 W2
  have hv' : rotate (rotate χ'.ω.E) = rotate (translate v χ.ω.E) := congrArg rotate hv
  rw [SkewGluing.rotate_rotate, rotate_translate_eq] at hv'
  exact ⟨-v, Or.inr hv'⟩

/-- **`eq:transform` in reverse (converse of `lem:register`, last step).**  If the matrix `D(0)` at
`t = 0` vanishes, every transformed entry has order at least `1`: the color is empty. -/
theorem ordGe_one_of_const_zero {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {p : ℕ}
    {ζ : K'} (D : Fin p → Fin p → K⟦X⟧) (h : ∀ a b, constantCoeff (D a b) = 0) (i j : ℕ) :
    OrdGe 1 (tSeries p ζ D i j) := by
  intro e he
  rw [coeff_tSeries]
  by_cases h1 : e < 1 - (p : ℤ)
  · exact tCoeff_eq_zero_of_lt D i j h1
  · obtain ⟨a, rfl⟩ : ∃ a : ℕ, e = -(a : ℤ) := ⟨(-e).toNat, by omega⟩
    rw [tCoeff_neg]
    simp [h]

/-- **`lem:register`, converse (translate case).**  If `H` has the same profile as `F` (for
instance `H` is a translate of `F`), there are strips `S₁, S₂, S₃, S₄` with the finite-signal
properties required by `register_forward_words_of` and `S₃ = S₁` (so `P₁ - P₃ = 0`): over every
field `K'` the transformed difference `P₁ - P₃` has an empty color. -/
theorem register_converse_translate {r p w : ℕ} {F H : Diagram} (hF : IsConnectedSkew F)
    (hp : 2 ≤ p) (hw : w < p) (hNF : span F = 2 * p + w)
    (hVF : (diagramVariesSet F p).card ≤ 2)
    {PF PH : Profile (r + 1)} (hcF : cellProfile F = ⟨r + 1, PF⟩)
    (hcH : cellProfile H = ⟨r + 1, PH⟩) (hc : cellProfile H = cellProfile F) :
    ∃ S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries,
      S₁.U = unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries ∧
      S₂.U = unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries ∧
      S₃.U = unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries ∧
      S₄.U = unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries ∧
      ∀ (K' : Type u) [Field K'] [Algebra LambdaField K'] (ζ : K'),
        ∀ i j : Fin p, OrdGe 1 (tSeries p ζ (fun a b =>
          (cycProj S₁.L jtSeries S₁.û - cycProj S₃.L jtSeries S₃.û) a b) i j) := by
  obtain ⟨S₁, h1, -⟩ := anyStrip_exists hF hp hw hNF hVF
  obtain ⟨S₂, h2, -⟩ := turnedStrip_exists hF hp hw hNF hVF
  rw [hcF] at h1 h2
  have hPP : PH = PF := by
    have := hcH.symm.trans (hc.trans hcF)
    exact eq_of_heq (Sigma.mk.inj this).2
  subst hPP
  refine ⟨S₁, S₂, S₁, S₂, h1, h2, h1, h2, fun K' _ _ ζ i j => ?_⟩
  exact ordGe_one_of_const_zero _ (fun a b => by simp) i j

/-- **`lem:register`, converse (half-turn case).**  If `H` has the profile of the half-turn of `F`,
there are strips with `S₄ = S₁`, so `P₁ - P₄ = 0`: the blue color is empty. -/
theorem register_converse_rotate {r p w : ℕ} {F H : Diagram} (hF : IsConnectedSkew F)
    (hp : 2 ≤ p) (hw : w < p) (hNF : span F = 2 * p + w)
    (hVF : (diagramVariesSet F p).card ≤ 2)
    {PF PH : Profile (r + 1)} (hcF : cellProfile F = ⟨r + 1, PF⟩)
    (hcH : cellProfile H = ⟨r + 1, PH⟩) (hc : cellProfile H = cellProfile (rotate F)) :
    ∃ S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries,
      S₁.U = unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries ∧
      S₂.U = unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries ∧
      S₃.U = unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries ∧
      S₄.U = unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries ∧
      ∀ (K' : Type u) [Field K'] [Algebra LambdaField K'] (ζ : K'),
        ∀ i j : Fin p, OrdGe 1 (tSeries p ζ (fun a b =>
          (cycProj S₁.L jtSeries S₁.û - cycProj S₄.L jtSeries S₄.û) a b) i j) := by
  obtain ⟨S₁, h1, -⟩ := anyStrip_exists hF hp hw hNF hVF
  obtain ⟨S₂, h2, -⟩ := turnedStrip_exists hF hp hw hNF hVF
  rw [hcF] at h1 h2
  have hcr := cellProfile_rotate hF
  rw [hcF] at hcr
  have hPP : PH = PF.rotate := by
    have := hcH.symm.trans (hc.trans hcr)
    exact eq_of_heq (Sigma.mk.inj this).2
  subst hPP
  have h3 : S₂.U = unitU (Prof.span PF.rotate) (Prof.properPaddedInverse PF.rotate) jtSeries :=
    h2.trans (unitU_rotate PF).symm
  have h4 : S₁.U = unitU (Prof.span PF.rotate) (antiT (Prof.properPaddedInverse PF.rotate))
      jtSeries := by
    have := unitU_rotate PF.rotate
    rw [Profile.rotate_rotate] at this
    exact h1.trans this
  refine ⟨S₁, S₂, S₂, S₁, h1, h2, h3, h4, fun K' _ _ ζ i j => ?_⟩
  exact ordGe_one_of_const_zero _ (fun a b => by simp) i j

end SkewRestorationClock.Domino
