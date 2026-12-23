/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsCapCompose.lean (dependency closure of the cell admission)
import SkewRestorationClock.Strip.WordsCellBlocks

/-!
# `InitialCap` for a composite of an arbitrary outer at a base-height window

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`eq:cap-table`, `lem:include`): the head of `ω ∘ A'` at a window `a p` whose two ends are cuts and
whose outer bits are `(0, 0)` has the window lists of the neutral head, so it agrees off the first
row with the initial head of `ω ∘ A` (`initialCap_of_windows`).  This is `initialCap_strip` with the
row outer replaced by an arbitrary connected outer `A'` at base heights
`heightB A' (a - 1) = heightB A' a = 1`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows PowerSeries

variable {ω : MarkedInner} {s t p : ℕ}

/-- **`InitialCap` for an arbitrary outer at a base-height window.**  The head of the composite of
`A'` at a window `a p` with `heightB A' (a - 1) = heightB A' a = 1` and outer bits `(0, 0)` agrees
off the first row with the head at the block `0` of the composite of any connected `A`; `R` is a row
outer of span `N ≥ 2` supplying the base lists of `eq:cap-table`. -/
theorem initialCap_compose (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {A A' R : Diagram} (hA : IsConnectedSkew A)
    (hA' : IsConnectedSkew A') (hR : IsConnectedSkew R) {N M' : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hNR : 2 ≤ N) (hspA' : span A' = M') {a : ℕ}
    (ha1 : 1 ≤ a) (haM : a < M') (hb1 : heightB A' (a - 1) = 1) (hb2 : heightB A' a = 1)
    (hX : wordX A' a = 0) (hY : wordY A' a = 0) :
    InitialCap (neutralHead ω A p 0) (neutralHead ω A' p a) := by
  obtain ⟨Rb, Cb, hbase, hz0, hz, hneut, -⟩ := strip_window_lists hω hp hf hph hR hspR hRrow
  have hw := width_lt_of_legal hω hp
  have hp0 : 0 < p := by omega
  have hspA := strip_span hω hp hA
  have hspS := strip_span hω hp hA'
  rw [hspA'] at hspS
  have hposA := Words.span_pos hA
  have hposR : 0 < M' := by rw [← hspA']; exact Words.span_pos hA'
  have hw₁ : a * p + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose A')).2 + 1 := by
    rw [hspS]; nlinarith
  have hw₂ : 0 + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose A)).2 + 1 := by
    rw [hspA]; omega
  have hw₀ : 0 + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose A')).2 + 1 := by
    rw [hspS]; omega
  obtain ⟨hL₁, h0₁, -⟩ := bdL_facts (ω.compose A')
  obtain ⟨hL₂, h0₂, -⟩ := bdL_facts (ω.compose A)
  have k1 : IsCut (bdL (ω.compose A')) (a * p) := by
    have := isCut_compose_private hω hp hf hA' (j := a - 1) (by omega) hb1
    rwa [Nat.sub_add_cancel ha1] at this
  have k2 : IsCut (bdL (ω.compose A')) (a * p + (ω.width + 1)) := by
    have := isCut_compose_head hω hp hf hA' (j := a) (by omega) hb2
    rwa [Nat.add_assoc] at this
  obtain ⟨zr₂, zc₂⟩ := hz A hA hw₂
  obtain ⟨zr₀, zc₀⟩ := hz A' hA' hw₀
  -- the neutral window lists of `A'` are those of the internal window `1` of the row strip
  have hN : 2 ≤ N := hNR
  have hCR := hω.isConnectedSkew_compose hR
  have hC' := hω.isConnectedSkew_compose hA'
  have hspSR := strip_span hω hp hR
  rw [hspR] at hspSR
  have hwR : 1 * p + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose R)).2 + 1 := by
    rw [hspSR]; nlinarith
  have hapR : 1 * p + ω.width < Prof.span (cellProfile (ω.compose R)).2 := by
    rw [hspSR]; nlinarith
  have hposR1 : 0 < 1 * p := by omega
  obtain ⟨nrR, ncR⟩ := hneut 1 le_rfl (by omega) hwR
  rw [winSel_rows_map _ hwR hapR, headLists_cellProfile hCR] at nrR
  rw [winSel_cols_map _ hwR hposR1, headLists_cellProfile hCR] at ncR
  have hh : headLists (wordX (ω.compose A')) (wordY (ω.compose A')) p ω.width a =
      headLists (wordX (ω.compose R)) (wordY (ω.compose R)) p ω.width 1 := by
    rw [compose_head_eq hω hp hf hph hA' (by omega), compose_head_eq hω hp hf hph hR (by omega),
      hX, hY, wordX_row_eq_zero hR hspR hRrow (a := 1) le_rfl (by omega),
      hRrow 1 le_rfl (by omega), headLists_zero_compose_eq hω hp hf hph hA' hR]
  have hap : a * p + ω.width < Prof.span (cellProfile (ω.compose A')).2 := by
    rw [hspS]; nlinarith
  have hpos : 0 < a * p := Nat.mul_pos (by omega) hp0
  have nr : (winSel (a * p) ω.width hw₁
      (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A')).2))).map Fin.valEmbedding =
        (slotHead ω.case s t Rb Cb 0 0).1 := by
    rw [winSel_rows_map _ hw₁ hap, headLists_cellProfile hC', hh]; exact nrR
  have nc : (winSel (a * p) ω.width hw₁
      (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A')).2))).map Fin.valEmbedding =
        (slotHead ω.case s t Rb Cb 0 0).2 := by
    rw [winSel_cols_map _ hw₁ hpos, headLists_cellProfile hC', hh]; exact ncR
  -- equal initial windows of the two boards
  have eC : winSel 0 ω.width hw₀
      (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A')).2)) =
      winSel 0 ω.width hw₂ (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2)) :=
    Finset.map_injective Fin.valEmbedding (zc₀.trans zc₂.symm)
  have eI : winSel 0 ω.width hw₀
      (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A')).2)) =
      winSel 0 ω.width hw₂ (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2)) :=
    Finset.map_injective Fin.valEmbedding (zr₀.trans zr₂.symm)
  -- the inclusions of `lem:include` from the cap table
  have mapimg : ∀ {n : ℕ} (S : Finset (Fin n)), S.map Fin.valEmbedding = S.image Fin.val :=
    fun S => Finset.map_eq_image _ _
  have e1 := (mapimg _).symm.trans zr₂
  have e3 := (mapimg _).symm.trans nr
  have e4 := (mapimg _).symm.trans nc
  have e2 : insert 0 ((winSel 0 ω.width hw₂
      (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2))).image Fin.val) =
      (slotHead ω.case s t Rb Cb 0 1).2 := by
    rw [← mapimg, zc₂]; exact Finset.insert_erase hz0
  have hcaps : BetweenCaps
      ((winSel 0 ω.width hw₂
          (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2))).image Fin.val,
        insert 0 ((winSel 0 ω.width hw₂
          (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2))).image Fin.val))
      (slotHead ω.case s t Rb Cb 1 0)
      ((winSel (a * p) ω.width hw₁
          (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A')).2))).image Fin.val,
        (winSel (a * p) ω.width hw₁
          (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A')).2))).image Fin.val) := by
    rw [e1, e2, e3, e4]
    exact (neutral_between hbase).1
  obtain ⟨hI, hC⟩ := incl_of_betweenCaps hcaps
  have hlowC : ∀ c < ω.width + 1,
      c ∈ posSet (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A')).2)) ↔
        c ∈ posSet (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2)) := by
    intro c hc
    refine (mem_posSet_winSel_zero hw₀ _ hc).symm.trans ?_
    rw [eC]
    exact mem_posSet_winSel_zero hw₂ _ hc
  have hlowI : ∀ c < ω.width + 1,
      c ∈ posSet (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A')).2)) ↔
        c ∈ posSet (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2)) := by
    intro c hc
    refine (mem_posSet_winSel_zero hw₀ _ hc).symm.trans ?_
    rw [eI]
    exact mem_posSet_winSel_zero hw₂ _ hc
  have hcap := initialCap_of_windows hL₁ h0₁ hL₂ h0₂ hw₁ hw₂ k1 k2
    (isCut_head_zero hω hp hf hA) hlowC hlowI hI hC
  have e0 : neutralHead ω A p 0 =
      Operators.blk (projOp (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A))
        jtSeries) 0 0 (ω.width + 1) := by
    unfold neutralHead; simp only [Nat.zero_mul]
  rw [e0]
  exact hcap


end SkewRestorationClock.Strip
