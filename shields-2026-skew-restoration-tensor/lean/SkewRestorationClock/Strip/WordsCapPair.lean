/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsCapPair.lean (dependency closure of the cell admission)
import SkewRestorationClock.Strip.WordsCapCompose
import SkewRestorationClock.Strip.WordsCap

/-!
# The cap identification and star duality of the heads of a composite at base-height windows

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`eq:two-frames`) and «The end inclusions for ribbon outers» (`lem:include`, `eq:cap-table`).

For an arbitrary connected outer `A'` and a window `a p` of `ω ∘ A'` whose two ends are cuts
(`heightB A' (a - 1) = heightB A' a = 1`) and whose outer bits are `(0, 0)`:

* `capIdentification_compose_pair`: `capIdentification_strip_pair` for `A'` (the head of `A'` at
  `a p` agrees with the initial head of `ω ∘ A` off the first row and with its terminal head on
  `R_0`, and the turned heads at the mirror window `k p`, `M' = a + k`, agree off the first row);
* `neutralHeadTurn_eq_adj_compose`: `neutralHeadTurn_eq_adj` for `A'`.

A row outer `R0` of span `≥ 2` only supplies the base lists of `eq:cap-table`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows PowerSeries

variable {ω : MarkedInner} {s t p : ℕ}

/-- **The cap identification for an arbitrary outer at a base-height window**, with the turned
initial half: `capIdentification_strip_pair` with the row outer replaced by an arbitrary connected
outer `A'` at base heights (`heightB A' (a - 1) = heightB A' a = 1`, outer bits `(0, 0)`),
`M' = a + k`.
A row outer `R0` of span `N ≥ 2` supplies the base lists of `eq:cap-table`. -/
theorem capIdentification_compose_pair (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {A A' R0 : Diagram} (hA : IsConnectedSkew A)
    (hA' : IsConnectedSkew A') (hR0 : IsConnectedSkew R0) {N M' : ℕ} (hspR0 : span R0 = N)
    (hRrow0 : ∀ i, 1 ≤ i → i ≤ N → wordY R0 i = 0) (hNR : 2 ≤ N) (hspA' : span A' = M')
    {a k : ℕ} (ha1 : 1 ≤ a) (hk : M' = a + k) (hk1 : 1 ≤ k)
    (hb1 : heightB A' (a - 1) = 1) (hb2 : heightB A' a = 1)
    (hX : wordX A' a = 0) (hY : wordY A' a = 0) :
    InitialCap (neutralHeadTurn ω A p 0) (neutralHeadTurn ω A' p k) ∧
      CapIdentification (jtSeries * gammaPair (ω.compose A')) (neutralHead ω A p 0)
        (neutralHead ω A p (span A)) (neutralHead ω A' p a) := by
  have haN : a < M' := by omega
  obtain ⟨Rb, Cb, hbase, hz0, hz, hneut, hterm⟩ := strip_window_lists hω hp hf hph hR0 hspR0 hRrow0
  have hw := width_lt_of_legal hω hp
  have hp0 : 0 < p := by omega
  have hspA := strip_span hω hp hA
  have hspS := strip_span hω hp hA'
  rw [hspA'] at hspS
  have hposA := Words.span_pos hA
  have hposR : 0 < M' := by rw [← hspA']; exact Words.span_pos hA'
  have hw₁ : a * p + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose A')).2 + 1 := by
    rw [hspS]; nlinarith
  have hw₁' : k * p + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose A')).2 + 1 := by
    have hkN : k * p ≤ M' * p := Nat.mul_le_mul_right p (by omega)
    rw [hspS]; omega
  have hw₂ : 0 + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose A)).2 + 1 := by
    rw [hspA]; omega
  have hw₀ : 0 + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose A')).2 + 1 := by
    rw [hspS]; omega
  have hw₁₀ := hw₀
  have hr₁ : (Prof.span (cellProfile (ω.compose A')).2 - ω.width) + (ω.width + 1) ≤
      Prof.span (cellProfile (ω.compose A')).2 + 1 := by omega
  have hr₂ : span A * p + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose A)).2 + 1 := by
    rw [hspA]; omega
  have hrR : span A' * p + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose A')).2 + 1 := by
    rw [hspS, hspA']; omega
  obtain ⟨hL₁, h0₁, hl₁⟩ := bdL_facts (ω.compose A')
  obtain ⟨hL₂, h0₂, hl₂⟩ := bdL_facts (ω.compose A)
  have c₁ : IsCut (bdL (ω.compose A')) (a * p) := by
    have := isCut_compose_private hω hp hf hA' (j := a - 1) (by omega) hb1
    rwa [Nat.sub_add_cancel ha1] at this
  have c₁' : IsCut (bdL (ω.compose A')) (a * p + (ω.width + 1)) := by
    have := isCut_compose_head hω hp hf hA' (j := a) (by omega) hb2
    rwa [Nat.add_assoc] at this
  obtain ⟨zr₂, zc₂⟩ := hz A hA hw₂
  obtain ⟨zr₀, zc₀⟩ := hz A' hA' hw₀
  have hCR := hω.isConnectedSkew_compose hR0
  have hC' := hω.isConnectedSkew_compose hA'
  have hspSR := strip_span hω hp hR0
  rw [hspR0] at hspSR
  have hwR : 1 * p + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose R0)).2 + 1 := by
    rw [hspSR]; nlinarith
  have hapR : 1 * p + ω.width < Prof.span (cellProfile (ω.compose R0)).2 := by
    rw [hspSR]; nlinarith
  have hposR1 : 0 < 1 * p := by omega
  obtain ⟨nrR, ncR⟩ := hneut 1 le_rfl (by omega) hwR
  rw [winSel_rows_map _ hwR hapR, headLists_cellProfile hCR] at nrR
  rw [winSel_cols_map _ hwR hposR1, headLists_cellProfile hCR] at ncR
  have hh : headLists (wordX (ω.compose A')) (wordY (ω.compose A')) p ω.width a =
      headLists (wordX (ω.compose R0)) (wordY (ω.compose R0)) p ω.width 1 := by
    rw [compose_head_eq hω hp hf hph hA' (by omega), compose_head_eq hω hp hf hph hR0 (by omega),
      hX, hY, wordX_row_eq_zero hR0 hspR0 hRrow0 (a := 1) le_rfl (by omega),
      hRrow0 1 le_rfl (by omega), headLists_zero_compose_eq hω hp hf hph hA' hR0]
  have hap : a * p + ω.width < Prof.span (cellProfile (ω.compose A')).2 := by
    rw [hspS]; nlinarith
  have hpos' : 0 < a * p := Nat.mul_pos (by omega) hp0
  have nr : (winSel (a * p) ω.width hw₁
      (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A')).2))).map Fin.valEmbedding =
        (slotHead ω.case s t Rb Cb 0 0).1 := by
    rw [winSel_rows_map _ hw₁ hap, headLists_cellProfile hC', hh]; exact nrR
  have nc : (winSel (a * p) ω.width hw₁
      (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A')).2))).map Fin.valEmbedding =
        (slotHead ω.case s t Rb Cb 0 0).2 := by
    rw [winSel_cols_map _ hw₁ hpos', headLists_cellProfile hC', hh]; exact ncR
  obtain ⟨tr₂, tc₂⟩ := hterm A hA hr₂
  obtain ⟨tr₁, tc₁⟩ := hterm A' hA' hrR
  have mapimg : ∀ {n : ℕ} (S : Finset (Fin n)), S.map Fin.valEmbedding = S.image Fin.val :=
    fun S => Finset.map_eq_image _ _
  -- equal first and last windows of the two boards
  have eC : winSel 0 ω.width hw₀
      (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A')).2)) =
      winSel 0 ω.width hw₂ (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2)) :=
    Finset.map_injective Fin.valEmbedding (zc₀.trans zc₂.symm)
  have eI : winSel 0 ω.width hw₀
      (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A')).2)) =
      winSel 0 ω.width hw₂ (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2)) :=
    Finset.map_injective Fin.valEmbedding (zr₀.trans zr₂.symm)
  have idx : Prof.span (cellProfile (ω.compose A')).2 - ω.width = span A' * p := by
    rw [hspS, hspA']; omega
  have tC : winSel (Prof.span (cellProfile (ω.compose A')).2 - ω.width) ω.width hr₁
      (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A')).2)) =
      winSel (span A * p) ω.width hr₂
        (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2)) := by
    rw [winSel_congr_idx idx hr₁ hrR]
    exact Finset.map_injective Fin.valEmbedding (tc₁.trans tc₂.symm)
  have tI : winSel (Prof.span (cellProfile (ω.compose A')).2 - ω.width) ω.width hr₁
      (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A')).2)) =
      winSel (span A * p) ω.width hr₂
        (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2)) := by
    rw [winSel_congr_idx idx hr₁ hrR]
    exact Finset.map_injective Fin.valEmbedding (tr₁.trans tr₂.symm)
  -- the four inclusions of the cap table
  obtain ⟨hb1, hb2, hb3, hb4⟩ := (neutral_between hbase).1
  have e2 : insert 0 ((winSel 0 ω.width hw₂
      (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2))).image Fin.val) =
      (slotHead ω.case s t Rb Cb 0 1).2 := by
    rw [← mapimg, zc₂]; exact Finset.insert_erase hz0
  have hI : winSel 0 ω.width hw₂ (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2))
      ⊆ winSel (a * p) ω.width hw₁
        (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A')).2)) := by
    refine fun x hx => ?_
    have h1 : x.val ∈ (slotHead ω.case s t Rb Cb 0 1).1 := by
      rw [← zr₂, mapimg]; exact Finset.mem_image_of_mem _ hx
    have h2 : x.val ∈ (slotHead ω.case s t Rb Cb 0 0).1 := hb1 h1
    rw [← nr, mapimg] at h2
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp h2
    rwa [Fin.val_injective hyx] at hy
  have hC : winSel (a * p) ω.width hw₁
      (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A')).2)) ⊆
      insert 0 (winSel 0 ω.width hw₂
        (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2))) := by
    refine fun x hx => ?_
    have h1 : x.val ∈ (slotHead ω.case s t Rb Cb 0 0).2 := by
      rw [← nc, mapimg]; exact Finset.mem_image_of_mem _ hx
    have h2 : x.val ∈ (slotHead ω.case s t Rb Cb 0 1).2 := hb4 h1
    rw [← e2] at h2
    rcases Finset.mem_insert.mp h2 with h | h
    · exact Finset.mem_insert.mpr (Or.inl (Fin.ext (by simpa using h)))
    · exact Finset.mem_insert_of_mem (by
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp h
        rwa [Fin.val_injective hyx] at hy)
  have hT : winSel (span A * p) ω.width hr₂
      (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2)) ⊆
      winSel (a * p) ω.width hw₁
        (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A')).2)) := by
    refine fun x hx => ?_
    have h1 : x.val ∈ (slotHead ω.case s t Rb Cb 1 0).2 := by
      rw [← tc₂, mapimg]; exact Finset.mem_image_of_mem _ hx
    have h2 : x.val ∈ (slotHead ω.case s t Rb Cb 0 0).2 := hb3 h1
    rw [← nc, mapimg] at h2
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp h2
    rwa [Fin.val_injective hyx] at hy
  have hA'' : winSel (a * p) ω.width hw₁
      (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A')).2)) ⊆
      insert (Fin.last ω.width) (winSel (span A * p) ω.width hr₂
        (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2))) := by
    refine fun x hx => ?_
    have h1 : x.val ∈ (slotHead ω.case s t Rb Cb 0 0).1 := by
      rw [← nr, mapimg]; exact Finset.mem_image_of_mem _ hx
    have h2 : x.val ∈ (slotHead ω.case s t Rb Cb 1 0).1 := hb2 h1
    by_cases hxw : x = Fin.last ω.width
    · exact Finset.mem_insert.mpr (Or.inl hxw)
    · refine Finset.mem_insert_of_mem ?_
      have h3 : x.val ∈ ((slotHead ω.case s t Rb Cb 1 0).1).erase ω.width :=
        Finset.mem_erase.mpr ⟨fun h => hxw (Fin.ext (by simpa using h)), h2⟩
      rw [← tr₂, mapimg] at h3
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp h3
      rwa [Fin.val_injective hyx] at hy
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
  obtain ⟨hidT, hid⟩ := capIdentification_pair_of_windows (a' := k * p) hL₁ h0₁ hl₁ hL₂ h0₂ hl₂
    (by rw [hspS, hk, Nat.add_mul]; omega) (by rw [hspA]; omega) hw₁ hw₁' hw₁₀ hr₁ hw₂ hr₂
    c₁ c₁' (isCut_head_last hω hp hf hA) (isCut_head_zero hω hp hf hA) hlowC hlowI hI hC tC tI hT
    hA''
  have eW : jtSeries * unitU (Prof.span (cellProfile (ω.compose A')).2) (bdL (ω.compose A'))
      jtSeries * unitU (Prof.span (cellProfile (ω.compose A')).2) (antiT (bdL (ω.compose A')))
      jtSeries = jtSeries * gammaPair (ω.compose A') := by
    unfold gammaPair diagU
    ring
  rw [eW] at hid
  have e0 : neutralHead ω A p 0 =
      Operators.blk (projOp (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A))
        jtSeries) 0 0 (ω.width + 1) := by
    unfold neutralHead; simp only [Nat.zero_mul]
  have e1 : neutralHeadTurn ω A p 0 =
      Operators.blk (projOp (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A)))
        jtSeries) 0 0 (ω.width + 1) := by
    unfold neutralHeadTurn; simp only [Nat.zero_mul]
  rw [e0, e1]
  exact ⟨hidT, hid⟩



/-- **`neutralHeadTurn_eq_adj` for an arbitrary outer at a base-height window.** -/
theorem neutralHeadTurn_eq_adj_compose (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {A' : Diagram} (hA' : IsConnectedSkew A') {M' : ℕ} (hspA' : span A' = M') {a k : ℕ}
    (hk : M' = a + k) (ha1 : 1 ≤ a) (hk1 : 1 ≤ k)
    (hb1 : heightB A' (a - 1) = 1) (hb2 : heightB A' a = 1) :
    neutralHeadTurn ω A' p k =
      adj (gram ω.width (jtSeries * gammaPair (ω.compose A'))) (neutralHead ω A' p a) := by
  have hw := width_lt_of_legal hω hp
  have hspS := strip_span hω hp hA'
  rw [hspA'] at hspS
  obtain ⟨hL₁, h0₁, hl₁⟩ := bdL_facts (ω.compose A')
  have c₁ : IsCut (bdL (ω.compose A')) (a * p) := by
    have := isCut_compose_private hω hp hf hA' (j := a - 1) (by omega) hb1
    rwa [Nat.sub_add_cancel ha1] at this
  have c₁' : IsCut (bdL (ω.compose A')) (a * p + (ω.width + 1)) := by
    have := isCut_compose_head hω hp hf hA' (j := a) (by omega) hb2
    rwa [Nat.add_assoc] at this
  have hU : constantCoeff (unitU (Prof.span (cellProfile (ω.compose A')).2) (bdL (ω.compose A'))
      jtSeries) ≠ 0 := by rw [unitU_const hL₁ h0₁]; exact one_ne_zero
  have h0' : (0 : Fin (Prof.span (cellProfile (ω.compose A')).2 + 1)) ∉
      (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A')).2)).map
        Fin.revPerm.toEmbedding := by
    rw [Finset.mem_map_equiv]; simpa using hl₁
  have hU' : constantCoeff (unitU (Prof.span (cellProfile (ω.compose A')).2)
      (antiT (bdL (ω.compose A'))) jtSeries) ≠ 0 := by
    rw [unitU_const (isPaddedInverse_antiT hL₁) h0']; exact one_ne_zero
  have h := blk_projOp_antiT_adj (w := ω.width)
    (m := Prof.span (cellProfile (ω.compose A')).2) (a := a * p) (a' := k * p)
    (by rw [hspS, hk, Nat.add_mul]; omega) c₁ c₁'
    (by
      refine isCut_antiT_of _ (by rw [hspS, hk, Nat.add_mul]; omega) ?_
      have e : Prof.span (cellProfile (ω.compose A')).2 + 1 - k * p =
          a * p + (ω.width + 1) := by
        rw [hspS, hk, Nat.add_mul]; omega
      rw [e]; exact c₁')
    (by
      refine isCut_antiT_of _ (by rw [hspS, hk, Nat.add_mul]; omega) ?_
      have e : Prof.span (cellProfile (ω.compose A')).2 + 1 - (k * p + (ω.width + 1)) =
          a * p := by
        rw [hspS, hk, Nat.add_mul]; omega
      rw [e]; exact c₁)
    hU hU'
  have eW : jtSeries * unitU (Prof.span (cellProfile (ω.compose A')).2) (bdL (ω.compose A'))
      jtSeries * unitU (Prof.span (cellProfile (ω.compose A')).2) (antiT (bdL (ω.compose A')))
      jtSeries = jtSeries * gammaPair (ω.compose A') := by
    unfold gammaPair diagU
    ring
  rw [eW] at h
  exact h

/-- **Non-vacuity with a non-row outer**: the chart-figure mark, the outer `A' = (2,1,1)`
(span `4`, heights `1, 1, 1, 1, 0`, base window `a = 3`, outer bits `(0, 0)`, `k = 1`), the
original `A = (2,2)` and the row `(5)` for the base lists. -/
theorem capCompose_nonvacuous : ∃ s t : ℕ, chartFigureInner.IsLegal ∧
    chartFigureInner.HasPhases s t ∧ ¬ (∀ i, 1 ≤ i → i ≤ 4 → wordY (skewOf [2, 1, 1] []) i = 0) ∧
    InitialCap (neutralHeadTurn chartFigureInner (skewOf [2, 2] []) 3 0)
      (neutralHeadTurn chartFigureInner (skewOf [2, 1, 1] []) 3 1) ∧
    CapIdentification (jtSeries * gammaPair (chartFigureInner.compose (skewOf [2, 1, 1] [])))
      (neutralHead chartFigureInner (skewOf [2, 2] []) 3 0)
      (neutralHead chartFigureInner (skewOf [2, 2] []) 3 (span (skewOf [2, 2] [])))
      (neutralHead chartFigureInner (skewOf [2, 1, 1] []) 3 3) := by
  have hleg : chartFigureInner.IsLegal := by decide +kernel
  obtain ⟨s, t, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hleg
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hleg hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have key := capIdentification_compose_pair (ω := chartFigureInner) (p := 3) hleg
    (by decide +kernel) (by norm_num) hph (A := skewOf [2, 2] []) (A' := skewOf [2, 1, 1] [])
    (R0 := skewOf [5] []) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (N := 5) (M' := 4) (by decide +kernel) (by decide +kernel) (by norm_num)
    (by decide +kernel) (a := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨s', t', hleg, hph, by decide +kernel, key.1, key.2⟩

end SkewRestorationClock.Strip
