/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/CanonicalStrips.lean (neutral strip)
import SkewRestorationClock.Domino.StripFamily
import SkewRestorationClock.Domino.TurnedStrip
import SkewRestorationClock.Domino.HeadStrips

/-!
# Strips whose seat kind is determined by the words

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, `eq:signals`): "A row in HH or column in VV restores the input, the other two
choices the output."

`anyStrip_exists` gives a strip of either seat kind, and when no variable `Y` slot exists both
kinds are available (an input seat at a dummy position, or an output seat); the kind is not fixed
by `ActualStrips`.  The kind of the strip of the paper is the one the words force: the strip
restores the input exactly when some position `k < 2p` with `Y(k) = 1` is followed by
`Y(p + k mod p) ≠ 1` (`YDrop`).  `exists_strip_kind` constructs the strip of that kind;
`CanonicalStrips` is `ActualStrips` with the four kinds so fixed and with the head data of the
word-built construction (`HeadData`: the finite proper data of the strip on the last head
`[2p, 2p + w]`), and `exists_canonicalStrips` gives them.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators

/-- The word `Y` of `B` drops between the first two bands: some position `k < 2p` with `Y(k) = 1`
has `Y(p + k mod p) ≠ 1`. -/
def YDrop (B : Diagram) (p : ℕ) : Prop :=
  ∃ k, k < 2 * p ∧ wordY B k = 1 ∧ wordY B (p + k % p) ≠ 1

/-- A strip of `B` whose seat kind is the one of the words (it restores the input exactly when
`YDrop B p`), built from the words, with the head data of the last band. -/
theorem exists_strip_kind {B : Diagram} (hB : IsConnectedSkew B) {p w : ℕ} (hp : 2 ≤ p)
    (hw : w < p) (hN : span B = 2 * p + w) (hV : (diagramVariesSet B p).card ≤ 2) :
    ∃ S : AnyStrip LambdaField p jtSeries,
      S.U = unitU (Prof.span (cellProfile B).2) (Prof.properPaddedInverse (cellProfile B).2)
        jtSeries ∧
      IsPaddedInverse (phaseMat p jtSeries) S.L (neutralC (cellProfile B).2 p)
        (neutralI (cellProfile B).2 p) ∧
      (S.isInp = true ↔ YDrop B p) ∧ HeadData w S := by
  obtain ⟨hcases, hH1, hH2⟩ := domino_word_facts hB hp hw hN hV
  have hm : 2 * p ≤ Prof.span (cellProfile B).2 := by rw [span_cellProfile hB, hN]; omega
  have hspan : Prof.span (cellProfile B).2 = 2 * p + w := by rw [span_cellProfile hB, hN]
  obtain ⟨hyh0, hxh0, hc0⟩ := head_word_facts hB hp hw hN hV
  have hyh : ∀ c, c ≤ w → wordY (cellProfile B).2.cells (2 * p + c) = 1 →
      wordY (cellProfile B).2.cells (p + c) = 1 := by
    intro c hc h
    rw [← wordY_cellProfile hB] at h ⊢
    exact hyh0 c hc h
  have hxh : ∀ i, i < w → wordX (cellProfile B).2.cells (p + i) = 1 →
      wordX (cellProfile B).2.cells (2 * p + i) = 1 := by
    intro i hi h
    rw [← wordX_cellProfile hB] at h ⊢
    exact hxh0 i hi h
  have hc : ((Finset.range (w + 1)).filter fun i => wordX (cellProfile B).2.cells (p + i) = 1).card =
      ((Finset.range (w + 1)).filter fun c => wordY (cellProfile B).2.cells (p + c) = 1).card := by
    simpa only [← wordX_cellProfile hB, ← wordY_cellProfile hB] using hc0
  obtain ⟨L, hL⟩ := exists_cyclic_paddedInverse (cellProfile B).2 (by omega) hm
    (by rw [heightB_cellProfile hB (by omega)]; exact hH1)
    (by rw [heightB_cellProfile hB (by omega)]; exact hH2)
  by_cases hd : YDrop B p
  · rcases hcases with ⟨s0, hs0, hY, hX, hs, hz⟩ | ⟨r0, hr0, hY, hX, hz⟩
    · have hY' : ∀ k, k < 2 * p → wordY (cellProfile B).2.cells k = 1 → k ≠ 0 →
          wordY (cellProfile B).2.cells (p + k % p) = 1 ∨ k = (⟨s0, hs0⟩ : Fin p) := by
        intro k hk h1 h0
        rw [← wordY_cellProfile hB] at h1 ⊢
        exact hY k hk h1 h0
      have hX' : ∀ i : Fin p, wordX (cellProfile B).2.cells (p + i) = 1 →
          wordX (cellProfile B).2.cells i = 1 := by
        intro i hi
        rw [← wordX_cellProfile hB] at hi ⊢
        exact hX i i.2 hi
      have hs' : wordY (cellProfile B).2.cells (p + (⟨s0, hs0⟩ : Fin p)) ≠ 1 := by
        rw [← wordY_cellProfile hB]; exact hs
      have hz' : wordY (cellProfile B).2.cells p = 1 ∨ ((⟨s0, hs0⟩ : Fin p) : ℕ) = 0 := by
        rw [← wordY_cellProfile hB]; exact hz
      exact ⟨.inp (DominoStrip.ofWords (cellProfile B).2 (by omega) hm L ⟨s0, hs0⟩ hL hY' hX' hs'
        hz'), rfl, hL, by simpa [AnyStrip.isInp] using hd,
        headData_inp_ofWords _ _ _ _ _ _ _ _ _ _ hw hspan hyh hxh hc⟩
    · exfalso
      obtain ⟨k, hk, h1, h2⟩ := hd
      apply h2
      by_cases hk0 : k = 0
      · subst hk0; simpa using hz
      · exact hY k hk h1 hk0
  · have hY : ∀ k, k < 2 * p → wordY B k = 1 → k ≠ 0 → wordY B (p + k % p) = 1 := by
      intro k hk h1 _
      by_contra hne
      exact hd ⟨k, hk, h1, hne⟩
    have hzp : wordY B p = 1 := by
      by_contra hne
      exact hd ⟨0, by omega, by simp [wordY_zero], by simpa using hne⟩
    have hXr : ∃ r0, r0 < p ∧ ∀ i, i < p → wordX B (p + i) = 1 → i ≠ r0 → wordX B i = 1 := by
      rcases hcases with ⟨s0, hs0, -, hX, -, -⟩ | ⟨r0, hr0, -, hX, -⟩
      · exact ⟨0, by omega, fun i hi h1 _ => hX i hi h1⟩
      · exact ⟨r0, hr0, hX⟩
    obtain ⟨r0, hr0, hX⟩ := hXr
    have hY' : ∀ k, k < 2 * p → wordY (cellProfile B).2.cells k = 1 → k ≠ 0 →
        wordY (cellProfile B).2.cells (p + k % p) = 1 := by
      intro k hk h1 h0
      rw [← wordY_cellProfile hB] at h1 ⊢
      exact hY k hk h1 h0
    have hX' : ∀ i : Fin p, wordX (cellProfile B).2.cells (p + i) = 1 →
        i ≠ (⟨r0, hr0⟩ : Fin p) → wordX (cellProfile B).2.cells i = 1 := by
      intro i hi hne
      rw [← wordX_cellProfile hB] at hi ⊢
      exact hX i i.2 hi (fun h => hne (Fin.ext h))
    have hz' : wordY (cellProfile B).2.cells p = 1 := by
      rw [← wordY_cellProfile hB]; exact hzp
    exact ⟨.out (DominoStripOut.ofWords (cellProfile B).2 (by omega) hm L ⟨r0, hr0⟩ hL hY' hX' hz'),
      rfl, hL, by simpa [AnyStrip.isInp] using hd,
      headData_out_ofWords _ _ _ _ _ _ _ _ _ hw hspan hyh hxh hc⟩

/-- The turned strip of `B`, with the head data of the last band. -/
theorem exists_turnedStrip_kind {B : Diagram} (hB : IsConnectedSkew B) {p w : ℕ}
    (hp : 2 ≤ p) (hw : w < p) (hN : span B = 2 * p + w)
    (hV : (diagramVariesSet B p).card ≤ 2) :
    ∃ S : AnyStrip LambdaField p jtSeries,
      S.U = unitU (Prof.span (cellProfile B).2)
        (antiT (Prof.properPaddedInverse (cellProfile B).2)) jtSeries ∧
      IsPaddedInverse (phaseMat p jtSeries) S.L (neutralC (cellProfile (rotate B)).2 p)
        (neutralI (cellProfile (rotate B)).2 p) ∧
      (S.isInp = true ↔ YDrop (rotate B) p) ∧ HeadData w S := by
  have hc := isConnectedSkew_rotate hB
  have hsp : span (rotate B) = 2 * p + w := by rw [span_rotate]; exact hN
  have hV' : (diagramVariesSet (rotate B) p).card ≤ 2 :=
    (card_varies_rotate hB (by omega) (by omega)).trans hV
  obtain ⟨S, hS, hSL, hk, hH⟩ := exists_strip_kind hc hp hw hsp hV'
  refine ⟨S, ?_, hSL, hk, hH⟩
  rw [hS]
  have h := cellProfile_rotate hB
  rw [h]
  exact unitU_rotate (cellProfile B).2

/-- `ActualStrips` with the four seat kinds fixed by the words and the head data of the word-built
construction: the strips of `F`, of its half-turn, of `H` and of its half-turn restore the input
exactly when `YDrop` holds, and carry `HeadData` for `w = span PF - 2p` (their finite proper data
are those of the profiles: selected columns of the last head have phase in the neutral list, the
neutral rows below `w` are present, and the neutral lists have equal counts at positions `≤ w`). -/
def CanonicalStrips {r p : ℕ} (F H : Diagram) (PF PH : Profile (r + 1))
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries) : Prop :=
  ActualStrips F H PF PH S₁ S₂ S₃ S₄ ∧ (S₁.isInp = true ↔ YDrop F p) ∧
    (S₂.isInp = true ↔ YDrop (rotate F) p) ∧ (S₃.isInp = true ↔ YDrop H p) ∧
    (S₄.isInp = true ↔ YDrop (rotate H) p) ∧
    HeadData (Prof.span PF - 2 * p) S₁ ∧ HeadData (Prof.span PF - 2 * p) S₂ ∧
    HeadData (Prof.span PH - 2 * p) S₃ ∧ HeadData (Prof.span PH - 2 * p) S₄

/-- Canonical strips of two diagrams exist. -/
theorem exists_canonicalStrips {r p w : ℕ} {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hp : 2 ≤ p) (hw : w < p)
    (hNF : span F = 2 * p + w) (hNH : span H = 2 * p + w)
    (hVF : (diagramVariesSet F p).card ≤ 2) (hVH : (diagramVariesSet H p).card ≤ 2)
    {PF PH : Profile (r + 1)} (hcF : cellProfile F = ⟨r + 1, PF⟩)
    (hcH : cellProfile H = ⟨r + 1, PH⟩) :
    ∃ S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries, CanonicalStrips F H PF PH S₁ S₂ S₃ S₄ := by
  obtain ⟨S₁, h1, hL1, k1, g1⟩ := exists_strip_kind hF hp hw hNF hVF
  obtain ⟨S₂, h2, hL2, k2, g2⟩ := exists_turnedStrip_kind hF hp hw hNF hVF
  obtain ⟨S₃, h3, hL3, k3, g3⟩ := exists_strip_kind hH hp hw hNH hVH
  obtain ⟨S₄, h4, hL4, k4, g4⟩ := exists_turnedStrip_kind hH hp hw hNH hVH
  rw [hcF] at h1 h2
  rw [hcH] at h3 h4
  have sF : Prof.span PF - 2 * p = w := by
    have := span_cellProfile hF; rw [hcF] at this; simp only at this; omega
  have sH : Prof.span PH - 2 * p = w := by
    have := span_cellProfile hH; rw [hcH] at this; simp only at this; omega
  unfold CanonicalStrips
  rw [sF, sH]
  exact ⟨S₁, S₂, S₃, S₄, ⟨⟨⟨h1, h2, h3, h4⟩, hL1, hL2, hL3, hL4⟩, k1, k2, k3, k4, g1, g2, g3, g4⟩⟩

end SkewRestorationClock.Domino
