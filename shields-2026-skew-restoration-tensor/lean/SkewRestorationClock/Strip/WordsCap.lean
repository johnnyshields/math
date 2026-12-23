/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsCap.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Strip.WordsTurn

/-!
# The cap identification for the strip board

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`eq:two-frames`): "each neutral agrees with its initial off the first row and with its terminal
on `R_0`", and «The end inclusions for ribbon outers» (`lem:include`, `eq:cap-table`).

`capIdentification_strip`: let `ω` be a legal mark of period `p ≥ 2` with phases `(s, t)`, `A` any
connected outer (the original, with its initial head `I = neutralHead ω A p 0` and terminal head
`T = neutralHead ω A p (span A)`), and `R` a connected row outer of span `N`.  For an internal
window `1 ≤ a < N` the neutral head `N = neutralHead ω R p a` of the strip `R ∘_ω E` satisfies
`CapIdentification (H Γ) I T N`, `Γ = gammaPair (ω ∘ R)` the paired input of the strip: `N` agrees
with `I` off the first row, and `T` agrees with `N` on `R_0`.

The inputs of the proof are the cuts of the strip (`Strip.isCut_row_priv`, `isCut_row_head`), the
lists of `eq:cap-table` for the windows (`strip_window_lists`, with the port bits
`x_a = y_a = 0`), the inclusions of `lem:include` from `neutral_between`, the gauges from
`unitU_gauge_prefix`, the orders from `exists_sorted_weak_pairing`, and the star duality
`blk_projOp_antiT_adj`; no input beyond the legality of `ω` and the shape of `R` remains.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows PowerSeries

variable {ω : MarkedInner} {s t p : ℕ}

/-- The cut of the proper board of a composite before its last head. -/
theorem isCut_head_last (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) {A : Diagram}
    (hA : IsConnectedSkew A) : IsCut (bdL (ω.compose A)) (span A * p) := by
  have hC := hω.isConnectedSkew_compose hA
  have hsp := strip_span hω hp hA
  have hpos := Words.span_pos hA
  have hw := width_lt_of_legal hω hp
  have hM : span A * p ≤ Prof.span (cellProfile (ω.compose A)).2 := by rw [hsp]; omega
  have hh1 : heightB A (span A - 1) = 1 := by
    have h0 := heightB_span hA
    have hlast : heightB A (span A) =
        heightB A (span A - 1) + (wordY A (span A) - wordX A (span A)) := by
      unfold heightB wordHeight
      obtain ⟨b, hb⟩ : ∃ b, span A = b + 1 := ⟨span A - 1, by omega⟩
      rw [hb, Finset.sum_range_succ _ (b + 1)]
      simp only [Nat.add_sub_cancel]
    rw [wordX_span hA, wordY_span hA] at hlast
    omega
  have hh : heightB (cellProfile (ω.compose A)).2.cells (span A * p - 1) = 1 := by
    have e : span A * p - 1 = (span A - 1 + 1) * p - 1 := by
      rw [Nat.sub_add_cancel hpos]
    rw [e, heightB_cellProfile hC (by rw [span_compose_nat hω hp hA]; omega),
      heightB_compose_private hω hp hf hA (by omega), hh1]
  exact isCut_properPadded_generic _ (Nat.mul_pos hpos (by omega)) hM hh

/-- **The cap identification for the strip board, with the turned initial half**
(see the module docstring): `N = a + k`, the turned neutral head at the reflected window `k p`
agrees off the first row with the turned initial head of the original. -/
theorem capIdentification_strip_pair (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {A R : Diagram} (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    {N : ℕ} (hspR : span R = N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {a k : ℕ}
    (ha1 : 1 ≤ a) (hk : N = a + k) (hk1 : 1 ≤ k) :
    InitialCap (neutralHeadTurn ω A p 0) (neutralHeadTurn ω R p k) ∧
      CapIdentification (jtSeries * gammaPair (ω.compose R)) (neutralHead ω A p 0)
        (neutralHead ω A p (span A)) (neutralHead ω R p a) := by
  have haN : a < N := by omega
  obtain ⟨Rb, Cb, hbase, hz0, hz, hneut, hterm⟩ := strip_window_lists hω hp hf hph hR hspR hRrow
  have hw := width_lt_of_legal hω hp
  have hp0 : 0 < p := by omega
  have hspA := strip_span hω hp hA
  have hspS := strip_span hω hp hR
  rw [hspR] at hspS
  have hposA := Words.span_pos hA
  have hposR : 0 < N := by rw [← hspR]; exact Words.span_pos hR
  have hw₁ : a * p + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose R)).2 + 1 := by
    rw [hspS]; nlinarith
  have hw₁' : k * p + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose R)).2 + 1 := by
    have hkN : k * p ≤ N * p := Nat.mul_le_mul_right p (by omega)
    rw [hspS]; omega
  have hw₂ : 0 + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose A)).2 + 1 := by
    rw [hspA]; omega
  have hw₀ : 0 + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose R)).2 + 1 := by
    rw [hspS]; omega
  have hw₁₀ := hw₀
  have hr₁ : (Prof.span (cellProfile (ω.compose R)).2 - ω.width) + (ω.width + 1) ≤
      Prof.span (cellProfile (ω.compose R)).2 + 1 := by omega
  have hr₂ : span A * p + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose A)).2 + 1 := by
    rw [hspA]; omega
  have hrR : span R * p + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose R)).2 + 1 := by
    rw [hspS, hspR]; omega
  obtain ⟨hL₁, h0₁, hl₁⟩ := bdL_facts (ω.compose R)
  obtain ⟨hL₂, h0₂, hl₂⟩ := bdL_facts (ω.compose A)
  obtain ⟨c₁, c₁'⟩ := strip_cuts hω hp hf hR hspR hRrow ha1 haN
  obtain ⟨zr₂, zc₂⟩ := hz A hA hw₂
  obtain ⟨zr₀, zc₀⟩ := hz R hR hw₀
  obtain ⟨nr, nc⟩ := hneut a ha1 haN hw₁
  obtain ⟨tr₂, tc₂⟩ := hterm A hA hr₂
  obtain ⟨tr₁, tc₁⟩ := hterm R hR hrR
  have mapimg : ∀ {n : ℕ} (S : Finset (Fin n)), S.map Fin.valEmbedding = S.image Fin.val :=
    fun S => Finset.map_eq_image _ _
  -- equal first and last windows of the two boards
  have eC : winSel 0 ω.width hw₀
      (Finset.univ.image (Prof.properCol (cellProfile (ω.compose R)).2)) =
      winSel 0 ω.width hw₂ (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2)) :=
    Finset.map_injective Fin.valEmbedding (zc₀.trans zc₂.symm)
  have eI : winSel 0 ω.width hw₀
      (Finset.univ.image (Prof.properRow (cellProfile (ω.compose R)).2)) =
      winSel 0 ω.width hw₂ (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2)) :=
    Finset.map_injective Fin.valEmbedding (zr₀.trans zr₂.symm)
  have idx : Prof.span (cellProfile (ω.compose R)).2 - ω.width = span R * p := by
    rw [hspS, hspR]; omega
  have tC : winSel (Prof.span (cellProfile (ω.compose R)).2 - ω.width) ω.width hr₁
      (Finset.univ.image (Prof.properCol (cellProfile (ω.compose R)).2)) =
      winSel (span A * p) ω.width hr₂
        (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2)) := by
    rw [winSel_congr_idx idx hr₁ hrR]
    exact Finset.map_injective Fin.valEmbedding (tc₁.trans tc₂.symm)
  have tI : winSel (Prof.span (cellProfile (ω.compose R)).2 - ω.width) ω.width hr₁
      (Finset.univ.image (Prof.properRow (cellProfile (ω.compose R)).2)) =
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
        (Finset.univ.image (Prof.properRow (cellProfile (ω.compose R)).2)) := by
    refine fun x hx => ?_
    have h1 : x.val ∈ (slotHead ω.case s t Rb Cb 0 1).1 := by
      rw [← zr₂, mapimg]; exact Finset.mem_image_of_mem _ hx
    have h2 : x.val ∈ (slotHead ω.case s t Rb Cb 0 0).1 := hb1 h1
    rw [← nr, mapimg] at h2
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp h2
    rwa [Fin.val_injective hyx] at hy
  have hC : winSel (a * p) ω.width hw₁
      (Finset.univ.image (Prof.properCol (cellProfile (ω.compose R)).2)) ⊆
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
        (Finset.univ.image (Prof.properCol (cellProfile (ω.compose R)).2)) := by
    refine fun x hx => ?_
    have h1 : x.val ∈ (slotHead ω.case s t Rb Cb 1 0).2 := by
      rw [← tc₂, mapimg]; exact Finset.mem_image_of_mem _ hx
    have h2 : x.val ∈ (slotHead ω.case s t Rb Cb 0 0).2 := hb3 h1
    rw [← nc, mapimg] at h2
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp h2
    rwa [Fin.val_injective hyx] at hy
  have hR' : winSel (a * p) ω.width hw₁
      (Finset.univ.image (Prof.properRow (cellProfile (ω.compose R)).2)) ⊆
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
      c ∈ posSet (Finset.univ.image (Prof.properCol (cellProfile (ω.compose R)).2)) ↔
        c ∈ posSet (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2)) := by
    intro c hc
    refine (mem_posSet_winSel_zero hw₀ _ hc).symm.trans ?_
    rw [eC]
    exact mem_posSet_winSel_zero hw₂ _ hc
  have hlowI : ∀ c < ω.width + 1,
      c ∈ posSet (Finset.univ.image (Prof.properRow (cellProfile (ω.compose R)).2)) ↔
        c ∈ posSet (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2)) := by
    intro c hc
    refine (mem_posSet_winSel_zero hw₀ _ hc).symm.trans ?_
    rw [eI]
    exact mem_posSet_winSel_zero hw₂ _ hc
  obtain ⟨hidT, hid⟩ := capIdentification_pair_of_windows (a' := k * p) hL₁ h0₁ hl₁ hL₂ h0₂ hl₂
    (by rw [hspS, hk, Nat.add_mul]; omega) (by rw [hspA]; omega) hw₁ hw₁' hw₁₀ hr₁ hw₂ hr₂
    c₁ c₁' (isCut_head_last hω hp hf hA) (isCut_head_zero hω hp hf hA) hlowC hlowI hI hC tC tI hT
    hR'
  have eW : jtSeries * unitU (Prof.span (cellProfile (ω.compose R)).2) (bdL (ω.compose R))
      jtSeries * unitU (Prof.span (cellProfile (ω.compose R)).2) (antiT (bdL (ω.compose R)))
      jtSeries = jtSeries * gammaPair (ω.compose R) := by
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

/-- **The cap identification for the strip board** (see the module docstring). -/
theorem capIdentification_strip (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {A R : Diagram} (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    {N : ℕ} (hspR : span R = N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {a : ℕ}
    (ha1 : 1 ≤ a) (haN : a < N) :
    CapIdentification (jtSeries * gammaPair (ω.compose R)) (neutralHead ω A p 0)
      (neutralHead ω A p (span A)) (neutralHead ω R p a) :=
  (capIdentification_strip_pair hω hp hf hph hA hR hspR hRrow ha1 (a := a) (k := N - a)
    (by omega) (by omega)).2

/-- **Star duality of the neutral heads of the strip.**  The neutral head of the turned strip at the
reflected window `k p`, `N = a + k`, is the adjoint of the neutral head at `a p` for the Gram matrix
of `H Γ` (`Γ = gammaPair (ω ∘ R)`). -/
theorem neutralHeadTurn_eq_adj (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {R : Diagram} (hR : IsConnectedSkew R) {N : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {a k : ℕ} (hk : N = a + k) (ha1 : 1 ≤ a)
    (hk1 : 1 ≤ k) :
    neutralHeadTurn ω R p k =
      adj (gram ω.width (jtSeries * gammaPair (ω.compose R))) (neutralHead ω R p a) := by
  have hw := width_lt_of_legal hω hp
  have hspS := strip_span hω hp hR
  rw [hspR] at hspS
  obtain ⟨hL₁, h0₁, hl₁⟩ := bdL_facts (ω.compose R)
  obtain ⟨c₁, c₁'⟩ := strip_cuts hω hp hf hR hspR hRrow ha1 (by omega : a < N)
  obtain ⟨d₁, d₁'⟩ := strip_cuts hω hp hf hR hspR hRrow hk1 (by omega : k < N)
  have hU : constantCoeff (unitU (Prof.span (cellProfile (ω.compose R)).2) (bdL (ω.compose R))
      jtSeries) ≠ 0 := by rw [unitU_const hL₁ h0₁]; exact one_ne_zero
  have h0' : (0 : Fin (Prof.span (cellProfile (ω.compose R)).2 + 1)) ∉
      (Finset.univ.image (Prof.properRow (cellProfile (ω.compose R)).2)).map
        Fin.revPerm.toEmbedding := by
    rw [Finset.mem_map_equiv]; simpa using hl₁
  have hU' : constantCoeff (unitU (Prof.span (cellProfile (ω.compose R)).2)
      (antiT (bdL (ω.compose R))) jtSeries) ≠ 0 := by
    rw [unitU_const (isPaddedInverse_antiT hL₁) h0']; exact one_ne_zero
  have h := blk_projOp_antiT_adj (w := ω.width)
    (m := Prof.span (cellProfile (ω.compose R)).2) (a := a * p) (a' := k * p)
    (by rw [hspS, hk, Nat.add_mul]; omega) c₁ c₁'
    (by
      refine isCut_antiT_of _ (by rw [hspS, hk, Nat.add_mul]; omega) ?_
      have e : Prof.span (cellProfile (ω.compose R)).2 + 1 - k * p = a * p + (ω.width + 1) := by
        rw [hspS, hk, Nat.add_mul]; omega
      rw [e]; exact c₁')
    (by
      refine isCut_antiT_of _ (by rw [hspS, hk, Nat.add_mul]; omega) ?_
      have e : Prof.span (cellProfile (ω.compose R)).2 + 1 - (k * p + (ω.width + 1)) = a * p := by
        rw [hspS, hk, Nat.add_mul]; omega
      rw [e]; exact c₁)
    hU hU'
  have eW : jtSeries * unitU (Prof.span (cellProfile (ω.compose R)).2) (bdL (ω.compose R))
      jtSeries * unitU (Prof.span (cellProfile (ω.compose R)).2) (antiT (bdL (ω.compose R)))
      jtSeries = jtSeries * gammaPair (ω.compose R) := by
    unfold gammaPair diagU
    ring
  rw [eW] at h
  exact h

/-- The hypotheses of `capIdentification_strip` are satisfiable: the case-(a) mark of the chart
figure (pitch `3`, width `2`), the outer `(1, 1)` and the row `(5)` at the window `1 · 3`. -/
example : ∃ s t : ℕ, chartFigureInner.IsLegal ∧ chartFigureInner.HasPhases s t ∧
    CapIdentification (jtSeries * gammaPair (chartFigureInner.compose (skewOf [5] [])))
      (neutralHead chartFigureInner (skewOf [1, 1] []) 3 0)
      (neutralHead chartFigureInner (skewOf [1, 1] []) 3 (span (skewOf [1, 1] [])))
      (neutralHead chartFigureInner (skewOf [5] []) 3 1) := by
  have hleg : chartFigureInner.IsLegal := by decide +kernel
  obtain ⟨s, t, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hleg
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hleg hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  exact ⟨s', t', hleg, hph, capIdentification_strip hleg (by decide +kernel) (by norm_num) hph
    (by decide +kernel) (by decide +kernel) (by decide +kernel : span (skewOf [5] []) = 5)
    (by decide +kernel) (by norm_num) (by norm_num)⟩

end SkewRestorationClock.Strip
