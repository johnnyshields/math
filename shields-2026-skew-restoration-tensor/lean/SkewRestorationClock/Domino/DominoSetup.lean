/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/DominoSetup.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.StripFamily
import SkewRestorationClock.Domino.RegisterIff

/-!
# The setting of a domino comparison

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, `lem:register`) and the use of `thm:pitch` at a domino base.

* `domino_numerics`: a charted pair of pitch `p` with domino outers has parents of span
  `2p + w`, the same width `w` for both inners, and `2 ≤ p`, `w < p`.
* `rows_cases`: two Schur-equal connected diagrams either have profiles with at least two rows
  (`Profile (r + 1)`, the setting of the Fourier comparison) or are translates of one another
  (a single row each).
* `innerSettled_of_translate`: parents that are translates of one another have settled inners.
* `varies_le_two`: with `thm:pitch` as a hypothesis, the closed words of the parent of a proper
  legal chart at pitch `p` vary in at most two labeled residues.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

/-- The numerics of a charted pair of pitch `p` with domino outers. -/
theorem domino_numerics {p : ℕ} {χ χ' : Chart} (hχ : IsProperLegalOfPitch χ p)
    (hχ' : IsProperLegalOfPitch χ' p) (hs : cellSchur χ'.parent = cellSchur χ.parent)
    (hD : IsDominoOuter χ.D) (hD' : IsDominoOuter χ'.D) :
    ∃ w : ℕ, 2 ≤ p ∧ w < p ∧ span χ.parent = 2 * p + w ∧ span χ'.parent = 2 * p + w ∧
      χ.ω.width = w ∧ χ'.ω.width = w := by
  have hch : χ.IsChartOf χ.parent := ⟨0, (translate_zero).symm⟩
  have hch' : χ'.IsChartOf χ'.parent := ⟨0, (translate_zero).symm⟩
  obtain ⟨hF, hDs, -, hp2, hw⟩ := hχ.span_data hch
  obtain ⟨hH, hDs', -, -, hw'⟩ := hχ'.span_data hch'
  have hFc := hχ.1.isConnectedSkew_parent_of hch
  have hHc := hχ'.1.isConnectedSkew_parent_of hch'
  have hsp : span χ'.parent = span χ.parent := span_eq_of_cellSchur_eq hHc hFc hs
  rw [span_eq_two_of_card_two hD.1 hD.2] at hF
  rw [span_eq_two_of_card_two hD'.1 hD'.2] at hH
  exact ⟨χ.ω.width, hp2, hw, hF, by omega, rfl, by omega⟩

/-- Two Schur-equal connected diagrams have profiles with at least two rows (the same number for
both), or are translates of one another. -/
theorem rows_cases {F H : Diagram} (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hs : cellSchur H = cellSchur F) :
    (∃ (r : ℕ) (PF PH : Profile (r + 1)), cellProfile F = ⟨r + 1, PF⟩ ∧
        cellProfile H = ⟨r + 1, PH⟩ ∧ PF.schur = PH.schur) ∨ ∃ t, H = translate t F := by
  have hrows : numRows H = numRows F := numRows_eq_of_cellSchur_eq hH hF hs
  have hcard : H.card = F.card := card_eq_of_cellSchur_eq hF hH.1 hs
  have hnF := (cellProfile_spec hF).1
  have hnH := (cellProfile_spec hH).1
  have hSF := cellSchur_of_isConnectedSkew hF
  have hSH := cellSchur_of_isConnectedSkew hH
  have hvF := hF.exists_translate_cells
  have hvH := hH.exists_translate_cells
  rcases hF' : cellProfile F with ⟨n, PF⟩
  rcases hH' : cellProfile H with ⟨m, PH⟩
  rw [hF'] at hnF hSF hvF
  rw [hH'] at hnH hSH hvH
  simp only at hnF hnH hSF hSH hvF hvH
  obtain rfl : m = n := by omega
  rcases m with _ | r
  · right
    obtain ⟨v, hv⟩ := hvF
    obtain ⟨v', hv'⟩ := hvH
    have e1 : F.card = PF.r 0 := by
      rw [hv, card_translate, Profile.card_cells]; simp
    have e2 : H.card = PH.r 0 := by
      rw [hv', card_translate, Profile.card_cells]; simp
    have hPP : PH = PF := by
      refine Profile.ext ?_ ?_
      · funext i
        obtain rfl : i = 0 := Fin.ext (by have := i.2; simp only [Fin.val_zero]; omega)
        omega
      · funext j; exact j.elim0
    subst hPP
    exact ⟨v' - v, by rw [hv', hv, SkewGluing.translate_translate]; congr 1; abel⟩
  · left
    exact ⟨r, PF, PH, rfl, rfl, by rw [← hSF, ← hSH, hs]⟩

/-- Parents that are translates of one another have settled inners: the closed words of `F` and
`H` agree, so the words of the two inners agree on both windows. -/
theorem innerSettled_of_translate {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) {χ χ' : Chart} (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal)
    (hch : χ.IsChartOf F) (hch' : χ'.IsChartOf H) {p w : ℕ} (hper : χ.period = p)
    (hper' : χ'.period = p) (hwid : χ.ω.width = w) (hwid' : χ'.ω.width = w) (hp : 2 ≤ p)
    (hw : w < p) (hNF : span F = 2 * p + w) (hNH : span H = 2 * p + w) {t : ℤ × ℤ}
    (ht : H = translate t F) : SkewRestorationClock.InnerSettled χ χ' := by
  obtain ⟨v, hv⟩ := inner_translate_of_words hF hH hχ hχ' hch hch' hper hper' hwid hwid' hp hw
    hNF hNH
    (fun k _ hk => by
      rw [ht, wordX_translate hF t (by omega), wordY_translate hF t (by omega)]; exact ⟨rfl, rfl⟩)
    (fun j _ hj => by
      rw [ht, wordX_translate hF t (by omega), wordY_translate hF t (by omega)]; exact ⟨rfl, rfl⟩)
  exact ⟨v, Or.inl hv⟩

/-- **`thm:pitch` at a domino base.**  Given `thm:pitch`, the closed words of the parent of a
proper legal chart of pitch `p` vary in at most two labeled residues (exactly two). -/
theorem varies_le_two (hThm : ThmPitch) {p : ℕ} {χ : Chart} (hχ : IsProperLegalOfPitch χ p) :
    (diagramVariesSet χ.parent p).card ≤ 2 := by
  have hch : χ.IsChartOf χ.parent := ⟨0, (translate_zero).symm⟩
  have hFc := hχ.1.isConnectedSkew_parent_of hch
  exact (hThm χ.parent χ p hχ hch χ.parent hFc rfl).1.le

end SkewRestorationClock.Domino
