/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/AnyStripExists.lean (neutral strip)
import SkewRestorationClock.Domino.CaseWords
import SkewRestorationClock.Domino.HHStrip

/-!
# A domino strip of either seat kind for every domino chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`).

`anyStrip_exists`: for a connected diagram `B` of span `2p + w`, `p ≥ 2`, with at most two varying
labeled residues, there is an `AnyStrip` over the generic heat whose finite signal is
`U = 1 - L 𝓗` of the proper padded inverse of the profile of `B`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators

theorem anyStrip_exists {B : Diagram} (hB : IsConnectedSkew B) {p w : ℕ} (hp : 2 ≤ p) (hw : w < p)
    (hN : span B = 2 * p + w) (hV : (diagramVariesSet B p).card ≤ 2) :
    ∃ S : AnyStrip LambdaField p jtSeries,
      S.U = unitU (Prof.span (cellProfile B).2) (Prof.properPaddedInverse (cellProfile B).2)
        jtSeries ∧
      IsPaddedInverse (phaseMat p jtSeries) S.L (neutralC (cellProfile B).2 p)
        (neutralI (cellProfile B).2 p) := by
  obtain ⟨hcases, hH1, hH2⟩ := domino_word_facts hB hp hw hN hV
  have hm : 2 * p ≤ Prof.span (cellProfile B).2 := by rw [span_cellProfile hB, hN]; omega
  obtain ⟨L, hL⟩ := exists_cyclic_paddedInverse (cellProfile B).2 (by omega) hm
    (by rw [heightB_cellProfile hB (by omega)]; exact hH1)
    (by rw [heightB_cellProfile hB (by omega)]; exact hH2)
  rcases hcases with ⟨s0, hs0, hY, hX, hs, hz⟩ | ⟨r0, hr0, hY, hX, hz⟩
  · refine ⟨.inp (DominoStrip.ofWords (cellProfile B).2 (by omega) hm L ⟨s0, hs0⟩ hL ?_ ?_ ?_ ?_),
      rfl, hL⟩
    · intro k hk h1 h0
      rw [← wordY_cellProfile hB] at h1 ⊢
      exact hY k hk h1 h0
    · intro i hi
      rw [← wordX_cellProfile hB] at hi ⊢
      exact hX i i.2 hi
    · rw [← wordY_cellProfile hB]; exact hs
    · rw [← wordY_cellProfile hB]; exact hz
  · refine ⟨.out (DominoStripOut.ofWords (cellProfile B).2 (by omega) hm L ⟨r0, hr0⟩ hL ?_ ?_ ?_),
      rfl, hL⟩
    · intro k hk h1 h0
      rw [← wordY_cellProfile hB] at h1 ⊢
      exact hY k hk h1 h0
    · intro i hi hne
      rw [← wordX_cellProfile hB] at hi ⊢
      exact hX i i.2 hi (fun h => hne (Fin.ext h))
    · rw [← wordY_cellProfile hB]; exact hz

end SkewRestorationClock.Domino
