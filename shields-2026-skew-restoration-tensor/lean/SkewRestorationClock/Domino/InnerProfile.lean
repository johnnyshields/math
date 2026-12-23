/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/InnerProfile.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.DominoOuter
import SkewGluing.Lines.Rows
import SkewRestorationClock.Statements.Probes

/-!
# A settled inner comparison fixes the profile of the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, `lem:register`, converse) with «The prescribed marked fiber» (`lem:fixed-mark`).

* `translate_dom_cases`: a connected diagram of span `2` is a translate of the row domino `rowDom`
  or of the column domino `colDom`.
* `domino_translate_of_cellSchur`: a connected diagram with the skew Schur function of a domino
  is a translate of it (the numbers of rows and the span of Schur-equal connected diagrams agree).
* `cellProfile_of_innerSettled`: for charted parents `F`, `H` of equal skew Schur function and
  the same pitch, with a domino outer for `F` and a settled inner comparison, `H` has the profile
  of `F` or of the half-turn of `F` (`lem:fixed-mark`).  These are the hypotheses of
  `register_converse_translate` and `register_converse_rotate`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino
open SkewGluing SkewRestorationClock.Words

/-- The row domino. -/
def rowDom : Diagram := skewOf [2] []

/-- The column domino. -/
def colDom : Diagram := skewOf [1, 1] []

theorem numRows_translate' (v : ℤ × ℤ) (X : Diagram) :
    numRows (SkewGluing.translate v X) = numRows X := by
  unfold numRows rowSet SkewGluing.translate
  rw [Finset.image_image]
  have : (Prod.fst ∘ fun x : ℤ × ℤ => x + v) = (fun a : ℤ => a + v.1) ∘ Prod.fst := by
    funext x; simp
  rw [this, ← Finset.image_image]
  exact Finset.card_image_of_injective _ (add_left_injective _)

theorem translate_dom_cases {D : Diagram} (hD : IsConnectedSkew D) (h2 : span D = 2) :
    (∃ v, D = SkewGluing.translate v rowDom) ∨ ∃ v, D = SkewGluing.translate v colDom := by
  have hr : IsConnectedSkew rowDom := by decide
  have hc : IsConnectedSkew colDom := by decide
  have hsr : span rowDom = 2 := by decide
  have hsc : span colDom = 2 := by decide
  have hDx : wordX D 1 = bitB D (minContent D + 1) := wordX_internal (by omega) (by omega)
  have hDy : wordY D 1 = bitA D (minContent D + 1) := wordY_internal (by omega) (by omega)
  rcases outer_bits hD h2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · left
    refine eq_translate_of_bits hr hD (by rw [h2, hsr]) ?_ ?_ <;> intro k hk1 hk <;>
      obtain rfl : k = 1 := by rw [hsr] at hk; omega
    · simp only [Nat.cast_one]; rw [← hDy, hy]; decide
    · simp only [Nat.cast_one]; rw [← hDx, hx]; decide
  · right
    refine eq_translate_of_bits hc hD (by rw [h2, hsc]) ?_ ?_ <;> intro k hk1 hk <;>
      obtain rfl : k = 1 := by rw [hsc] at hk; omega
    · simp only [Nat.cast_one]; rw [← hDy, hy]; decide
    · simp only [Nat.cast_one]; rw [← hDx, hx]; decide

theorem domino_translate_of_cellSchur {D B : Diagram} (hD : IsConnectedSkew D) (h2 : span D = 2)
    (hB : IsConnectedSkew B) (hs : cellSchur B = cellSchur D) :
    ∃ v, B = SkewGluing.translate v D := by
  have hsp : span B = 2 := (span_eq_of_cellSchur_eq hB hD hs).trans h2
  have hrows : numRows B = numRows D := numRows_eq_of_cellSchur_eq hB hD hs
  have h1 : numRows rowDom = 1 := by decide
  have h2' : numRows colDom = 2 := by decide
  rcases translate_dom_cases hB hsp with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases translate_dom_cases hD h2 with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · exact ⟨a - b, by rw [SkewGluing.translate_translate]; simp⟩
  · rw [numRows_translate', numRows_translate', h1, h2'] at hrows; omega
  · rw [numRows_translate', numRows_translate', h1, h2'] at hrows; omega
  · exact ⟨a - b, by rw [SkewGluing.translate_translate]; simp⟩


theorem span_eq_two_of_card_two {D : Diagram} (hD : IsConnectedSkew D) (hc : D.card = 2) :
    span D = 2 := by
  have h1 := SkewGluing.two_le_span_of_two_le_card hD hc.ge
  have h2 : span D ≤ D.card := Finset.card_image_le
  omega

theorem cellProfile_of_innerSettled {χ χ' : Chart} {p : ℕ} {F H : Diagram}
    (hχ : IsProperLegalOfPitch χ p) (hχ' : IsProperLegalOfPitch χ' p) (hF : χ.IsChartOf F)
    (hH : χ'.IsChartOf H) (hs : cellSchur H = cellSchur F) (hD : IsDominoOuter χ.D)
    (hset : InnerSettled χ χ') :
    cellProfile H = cellProfile F ∨ cellProfile H = cellProfile (SkewGluing.rotate F) := by
  obtain ⟨B, hB, hBc, hBs, hcase⟩ := lemFixedMark χ χ' p F H hχ hχ' hF hH hs hset
  have hsp : span χ.D = 2 := span_eq_two_of_card_two hD.1 hD.2
  have hDne : χ.D.Nonempty := hD.1.2.1
  obtain ⟨s, hsB⟩ := domino_translate_of_cellSchur hD.1 hsp hB hBs
  have hpar : IsConnectedSkew χ.parent := hχ.1.2.2.2.isConnectedSkew_compose hχ.1.1
  obtain ⟨a, ha⟩ := hF
  have hFc : cellProfile F = cellProfile χ.parent := by
    rw [ha]; exact cellProfile_translate hpar a
  have hrpar : IsConnectedSkew (SkewGluing.rotate χ.parent) := isConnectedSkew_rotate hpar
  rcases hcase with ⟨t, ht⟩ | ⟨t, ht⟩
  · left
    have e : H = SkewGluing.translate t (SkewGluing.translate (χ.ω.outerShift s) χ.parent) := by
      rw [ht, hsB, MarkedInner.compose_translate_outer s hDne]; rfl
    rw [e, hFc, cellProfile_translate (isConnectedSkew_translate _ hpar),
      cellProfile_translate hpar]
  · right
    have hrD : IsConnectedSkew (SkewGluing.rotate χ.D) := isConnectedSkew_rotate hD.1
    obtain ⟨u, hu⟩ := domino_translate_of_cellSchur hD.1 hsp hrD (cellSchur_rotate _)
    have e1 : χ.ω.rotate.compose χ.D =
        SkewGluing.rotate (SkewGluing.translate (χ.ω.outerShift u) χ.parent) := by
      have := MarkedInner.rotate_compose (D := SkewGluing.rotate χ.D) (hDne.image _) χ.ω
      rw [SkewGluing.rotate_rotate] at this
      rw [this, hu, MarkedInner.compose_translate_outer u hDne]; rfl
    have e : H = SkewGluing.translate t (SkewGluing.translate (χ.ω.rotate.outerShift s)
        (SkewGluing.translate (-(χ.ω.outerShift u)) (SkewGluing.rotate χ.parent))) := by
      rw [ht, hsB, MarkedInner.compose_translate_outer s hDne, e1, rotate_translate_eq]
    have e2 : SkewGluing.rotate F = SkewGluing.translate (-a) (SkewGluing.rotate χ.parent) := by
      rw [ha, rotate_translate_eq]
    rw [e, e2,
      cellProfile_translate (isConnectedSkew_translate _ (isConnectedSkew_translate _ hrpar)),
      cellProfile_translate (isConnectedSkew_translate _ hrpar), cellProfile_translate hrpar,
      cellProfile_translate hrpar]

end SkewRestorationClock.Domino
