/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/SourceFacts.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.TiedSlots
import SkewRestorationClock.Operators.Tied2Sel
import SkewRestorationClock.Strip.WordsPorts

/-!
# The word-level facts of a tied source

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "The source neutral head has separate components `[0, d]`, `[w - d, w]`
[...].  In each source read the leading interval is stationary at sites `1, …, M`."

* `slotWords_of_compose`: the words of a composite `ω ∘ A` (`ω` legal of period `p`, `A` connected)
  have the slot structure `SlotWords` (at most two varying residues, `eq:ports`): the source input
  of `hsrcIncl_short`;
* `headLists_compose_row_neutral`: the internal heads of the strip of a row outer are one neutral
  choice (`compose_head_eq`);
* `SourceNeutral`: the three head-list facts of the source word (`hneutral`: all internal heads are
  one neutral choice; `hLM`: the terminal head agrees with it up to position `w - d - 1`; `hL0`: the
  initial head agrees with it from position `d + 1`);
* `hsrcSel_of_neutral`: from `SourceNeutral`, the source windows at the heads `j`, `j'` have equal
  selections (`lead_sel_eq`), in the form `hsrcSel` of `tied_trail_first_cuts`;
* `tied_trail_cell_of_neutral`: `tied_trail_cell` with `hsrcSel` from `SourceNeutral`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words
  SkewRestorationClock.Ribbon SkewRestorationClock.Strip Matrix PowerSeries

/-- **The slot structure of the words of a composite.** -/
theorem slotWords_of_compose {ω : MarkedInner} {A : Diagram} {s t p M w : ℕ} (hω : ω.IsLegal)
    (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t) (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew (ω.compose A)) (hM : 2 ≤ M) (hw : w < p)
    (hN : span (ω.compose A) = M * p + w) :
    ∃ R C : Finset ℕ, SlotWords (wordX (ω.compose A)) (wordY (ω.compose A)) p M w R C :=
  slotWords_of_varies hB hf hM hw hN (card_diagramVariesSet_compose_le hω hp hf hph hA)

/-- **The internal heads of the strip of a row outer are one neutral choice** (`hneutral`): the head
of the block `j` is the head of the block `0` with the two slots reset to the outer bits
`(x_j, y_j) = (0, 0)` (`compose_head_eq`, `wordX_row_eq_zero`). -/
theorem headLists_compose_row_neutral {ω : MarkedInner} {s t p : ℕ} (hω : ω.IsLegal)
    (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t) {R : Diagram}
    (hR : IsConnectedSkew R) {N : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {i : ℕ} (hi1 : 1 ≤ i) (hiN : i < N) :
    headLists (wordX (ω.compose R)) (wordY (ω.compose R)) p ω.width i =
      headLists (wordX (ω.compose R)) (wordY (ω.compose R)) p ω.width 1 := by
  have hs : ∀ j, j ≤ span R → _ := fun j hj => compose_head_eq hω hp hf hph hR hj
  rw [hs i (by omega), hs 1 (by omega), wordX_row_eq_zero hR hspR hRrow hi1 hiN,
    wordX_row_eq_zero hR hspR hRrow (le_refl 1) (by omega), hRrow i hi1 hiN.le,
    hRrow 1 (le_refl 1) (by omega)]

/-- The three head-list facts of a tied source word (`hneutral`, `hLM`, `hL0` of `lead_sel_eq`). -/
structure SourceNeutral {r : ℕ} (PF : Profile (r + 1)) (p M w d : ℕ) : Prop where
  neutral : ∀ i, 1 ≤ i → i < M →
    headLists (wordX PF.cells) (wordY PF.cells) p w i =
      headLists (wordX PF.cells) (wordY PF.cells) p w 1
  terminal : ∀ i, i ≤ w - d - 1 →
    ((i ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w M).1 ↔
      i ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w 1).1) ∧
    (i ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w M).2 ↔
      i ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w 1).2))
  initial : ∀ i, d + 1 ≤ i →
    ((i ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w 0).1 ↔
      i ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w 1).1) ∧
    (i ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w 0).2 ↔
      i ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w 1).2))

/-- **The source windows at the heads `j`, `j'` have equal selections.** -/
theorem hsrcSel_of_neutral {r : ℕ} (PF : Profile (r + 1)) {M p w d j j' : ℕ}
    (hspan : Prof.span PF = M * p + w) (hdw2 : 2 * d + 1 ≤ w) (hj : 1 ≤ j) (hjM : j ≤ M)
    (hj' : 1 ≤ j') (hjM' : j' ≤ M) (hp : 1 ≤ p) (hSN : SourceNeutral PF p M w d)
    (hwj : j * p + (d + 1) ≤ Prof.span PF + 1) (hwj' : j' * p + (d + 1) ≤ Prof.span PF + 1) :
    ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      winSel (j * p) d hwj CF = winSel (j' * p) d hwj' CF ∧
        winSel (j * p) d hwj IF = winSel (j' * p) d hwj' IF ∧
        winSel (j * p) d hwj (CF.map Fin.revPerm.toEmbedding) =
          winSel (j' * p) d hwj' (CF.map Fin.revPerm.toEmbedding) ∧
        winSel (j * p) d hwj (IF.map Fin.revPerm.toEmbedding) =
          winSel (j' * p) d hwj' (IF.map Fin.revPerm.toEmbedding) := by
  intro CF IF hF
  obtain ⟨hC, hI⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
  exact lead_sel_eq PF hspan hdw2 hj hjM hj' hjM' hSN.neutral hSN.terminal hSN.initial hp hwj hwj'
    CF IF hC hI

/-- **The trailing zone of the first head for a cell source, with `hsrcSel` and `hsrcIncl` from the
word-level facts of the source**: `SlotWords` (`hsrcIncl`) and `SourceNeutral` (`hsrcSel`). -/
theorem tied_trail_cell_of_neutral {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {M p w d : ℕ} (hp : 1 ≤ p) (hspan : Prof.span PF = M * p + w)
    (hd0 : 0 < d) (hdw : d + 1 ≤ w) (hM : 2 ≤ M) (hm : Prof.span PH = Prof.span PF)
    (ha1 : heightB PF.cells ((M - 1) * p - 1) = 1)
    (ha2 : heightB PF.cells (Prof.span PF - (M - 1) * p) = 1)
    (hb1 : heightB PF.cells ((M - 1) * p + d) = 1)
    (hb2 : heightB PF.cells (Prof.span PF - ((M - 1) * p + (d + 1))) = 1)
    (hc1 : heightB PF.cells (M * p - 1) = 1) (hc2 : heightB PF.cells (Prof.span PF - M * p) = 1)
    (hd1 : heightB PF.cells (M * p + d) = 1)
    (hd2 : heightB PF.cells (Prof.span PF - (M * p + (d + 1))) = 1)
    (he1 : heightB PF.cells d = 1) (he2 : heightB PF.cells (Prof.span PF - (d + 1)) = 1)
    (hconjF : ∃ s, conjN PF = s + 1) (hconjH : ∃ s, conjN PH = s + 1)
    (hwfull : 1 * p + (w + 1) ≤ Prof.span PF + 1)
    (hws : (M - 1) * p + (d + 1) ≤ Prof.span PF + 1) (hwM : M * p + (d + 1) ≤ Prof.span PF + 1)
    (hcs : blk (hm ▸ Prof.properPaddedInverse PH) ((M - 1) * p) ((M - 1) * p) (d + 1) 0
      (Fin.last d) ≠ 0)
    (hcsm : blk (antiT (hm ▸ Prof.properPaddedInverse PH)) ((M - 1) * p) ((M - 1) * p) (d + 1) 0
      (Fin.last d) ≠ 0)
    (hA1 : ∀ {n n' : ℕ} (P : Profile n) (P' : Profile n') (hs : Prof.span P = d)
      (hs' : Prof.span P' = d),
      blk (hm ▸ Prof.properPaddedInverse PH) ((M - 1) * p) ((M - 1) * p) (d + 1) =
        hs ▸ Prof.fullPaddedInverse P →
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) ((M - 1) * p) ((M - 1) * p) (d + 1) =
        hs' ▸ Prof.fullPaddedInverse P' → Associated P.schur P'.schur)
    (hdw2 : 2 * d + 1 ≤ w) (hSN : SourceNeutral PF p M w d)
    {R C : Finset ℕ} (hSW : SlotWords (wordX PF.cells) (wordY PF.cells) p M w R C) :
    ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      ∀ x : ℕ, w - d ≤ x → x ≤ w →
        (x ∈ natSet IH → p + x ∈ natSet IH) ∧ (p + x ∈ natSet CH → x ∈ natSet CH) := by
  have hmp : 1 ≤ (M - 1) := by omega
  exact tied_trail_cell PF PH hS hp hspan hd0 hdw hM hm ha1 ha2 hb1 hb2 hc1 hc2 hd1 hd2 he1 he2
    hconjF hconjH hwfull hws hwM hcs hcsm hA1
    (hsrcSel_of_neutral PF hspan hdw2 hmp (by omega) (by omega) le_rfl hp hSN hws hwM) hSW

end SkewRestorationClock.Cell
