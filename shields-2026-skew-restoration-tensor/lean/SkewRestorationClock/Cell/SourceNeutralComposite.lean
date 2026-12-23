/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/SourceNeutralComposite.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Strip.WordsCapPair
import SkewRestorationClock.Cell.SourceNeutralIncl
import SkewRestorationClock.Strip.WordsPairN20
import SkewRestorationClock.Strip.RowOuter

/-!
# The neutral head of an arbitrary source against a row strip

Formalizes `shields-2026-skew-restoration-clock.tex`, «Heads» (l. 229) and «Admitting a mark on a single
copy» (l. 587): "On the source an intermediate neutral choice agrees with the initial head modulo the
first row and with the terminal on `R_0`."

For a legal mark `ω` of period `p`, an arbitrary connected outer `A` (the source `ω ∘ A`) and a row outer
`R` (the neutral step `ω ∘ R`), `Strip.capIdentification_strip_pair` identifies the neutral head of the
strip at an internal window with the initial and terminal heads of the source, for the series
`H Γ` of the strip.  `composite_boardW_low_eq` identifies that series with `boardW` of the source board
through degree `w` (the first and last windows of the two boards have equal selections), and
`sourceNeutral_of_strip` states the result in the form `NeutralRows` for the source, in both reads.

How `neutralHead` stands for the paper's neutral choice.  (i) The source of l. 587 is the composite
`ω ∘ A` of the chart; its internal heads carry the port bits of `A`, so they are not neutral in general.
(ii) The neutral choices of l. 229 are not heads of the source board: "From `I` to either neutral head one
restores column 0 and either adds a row at `a` or removes a column at `a`" (l. 281) defines them from the
initial lists, as the projection of the strip `R ∘_ω E` (`neutralHead ω R p a`).  The argument of l. 587
uses only that this projection lies between the two full end pairs (l. 229-233) and has the three
equalities: it agrees with the initial head of the source off the first row, with the terminal head of
the source on `R_0`, and the series `W` is that of the source board; `sourceNeutral_of_strip` proves
exactly these, with `W` identified with the series of the source board by `composite_boardW_low_eq`.
`NeutralRows ρ A T` is equivalent to `π (A - T)|_{R_0} = 0` (the matrix `B` is the first-row freedom), so
the conclusion about the heads of the source is the paper's; `neutralHead` of the strip is only the
witness.  Where the source is a ribbon (l. 453, all heads one neutral choice) the witness may be taken
among the heads of the source board (`Cell/SourceNeutralChart`).  No hypothesis beyond the paper's is
used: `ω` legal of period `p ≥ 2`, `A` connected.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip PowerSeries

variable {ω : MarkedInner} {s t p : ℕ}

/-- `H Γ` of a composite board is `boardW` of its proper board. -/
theorem jt_gammaPair_eq_boardW (B : Diagram) :
    jtSeries * gammaPair B = boardW (Prof.span (cellProfile B).2) (bdL B) jtSeries := by
  unfold gammaPair diagU boardW wOf
  ring

/-- **The series of the strip board agrees with that of the source board through degree `w`**: the
first and the last windows of `ω ∘ R` and `ω ∘ A` have equal selections. -/
theorem composite_boardW_low_eq (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {A R : Diagram} (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    {N : ℕ} (hspR : span R = N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {a k : ℕ}
    (ha1 : 1 ≤ a) (hk : N = a + k) (hk1 : 1 ≤ k) :
    ∀ n ≤ ω.width, coeff n (boardW (Prof.span (cellProfile (ω.compose A)).2)
      (bdL (ω.compose A)) jtSeries) = coeff n (jtSeries * gammaPair (ω.compose R)) := by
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
  have hwm₁ : ω.width ≤ Prof.span (cellProfile (ω.compose R)).2 := by omega
  have c₂' := isCut_head_zero hω hp hf hA
  have k2 : IsCut (antiT (bdL (ω.compose A))) (0 + (ω.width + 1)) := by
    refine Cell.isCut_antiT_of _ ?_
    have e : Prof.span (cellProfile (ω.compose A)).2 + 1 - (0 + (ω.width + 1)) = span A * p := by
      rw [hspA]; omega
    rw [e]; exact isCut_head_last hω hp hf hA
  have h0₁' : (0 : Fin (Prof.span (cellProfile (ω.compose R)).2 + 1)) ∉
      (Finset.univ.image (Prof.properRow (cellProfile (ω.compose R)).2)).map
        Fin.revPerm.toEmbedding := by
    rw [Finset.mem_map_equiv]; simpa using hl₁
  have h0₂' : (0 : Fin (Prof.span (cellProfile (ω.compose A)).2 + 1)) ∉
      (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2)).map
        Fin.revPerm.toEmbedding := by
    rw [Finset.mem_map_equiv]; simpa using hl₂
  have hb₁ : (Prof.span (cellProfile (ω.compose R)).2 - ω.width) + (ω.width + 1) + 0 =
      Prof.span (cellProfile (ω.compose R)).2 + 1 := by omega
  have hb₂ : span A * p + (ω.width + 1) + 0 = Prof.span (cellProfile (ω.compose A)).2 + 1 := by
    rw [hspA]; omega
  have gU : ∀ n ≤ ω.width, coeff n (unitU (Prof.span (cellProfile (ω.compose R)).2)
      (bdL (ω.compose R)) jtSeries) =
      coeff n (unitU (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries) :=
    unitU_low_eq hL₁ h0₁ hL₂ h0₂ hwm₁ hw₂ c₂' hlowC hlowI
  have gU' : ∀ n ≤ ω.width, coeff n (unitU (Prof.span (cellProfile (ω.compose R)).2)
      (antiT (bdL (ω.compose R))) jtSeries) =
      coeff n (unitU (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A)))
        jtSeries) :=
    unitU_low_eq (isPaddedInverse_antiT hL₁) h0₁' (isPaddedInverse_antiT hL₂) h0₂' hwm₁ hw₂ k2
      (turned_low_iff hb₁ hb₂ hw₀ hw₂ hr₁ hr₂ tI) (turned_low_iff hb₁ hb₂ hw₀ hw₂ hr₁ hr₂ tC)
  intro n hn
  rw [jt_gammaPair_eq_boardW]
  unfold boardW wOf
  exact coeff_mul_low_eq (fun _ _ => rfl)
    (coeff_mul_low_eq (fun k hk => (gU k hk).symm) (fun k hk => (gU' k hk).symm)) n hn

/-- **The neutral head of an arbitrary source against a row strip** (tex l. 229, 587).  For a legal
mark `ω` of period `p`, any connected outer `A` and a row outer `R` of span `N = a + k`
(`1 ≤ a`, `1 ≤ k`): the head of the strip `ω ∘ R` at the window `a p` agrees with the initial head of the
source `ω ∘ A` off the first row and with its terminal head on `R_0`, in both reads, for
`ρ = rhoRow w (boardW ...)` of the source board.  No hypothesis on `A` beyond connectedness. -/
theorem sourceNeutral_of_strip (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {A R : Diagram} (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    {N : ℕ} (hspR : span R = N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {a k : ℕ}
    (ha1 : 1 ≤ a) (hk : N = a + k) (hk1 : 1 ≤ k) :
    NeutralRows (rhoRow ω.width (boardW (Prof.span (cellProfile (ω.compose A)).2)
        (bdL (ω.compose A)) jtSeries))
      (neutralHead ω A p 0) (neutralHead ω A p (span A)) ∧
    NeutralRows (rhoRow ω.width (boardW (Prof.span (cellProfile (ω.compose A)).2)
        (bdL (ω.compose A)) jtSeries))
      (neutralHeadTurn ω A p 0) (neutralHeadTurn ω A p (span A)) := by
  have hWl := composite_boardW_low_eq hω hp hf hph hA hR hspR hRrow ha1 hk hk1
  obtain ⟨capT, cap⟩ := capIdentification_strip_pair hω hp hf hph hA hR hspR hRrow ha1 hk hk1
  have hρ : rhoRow ω.width (boardW (Prof.span (cellProfile (ω.compose A)).2)
      (bdL (ω.compose A)) jtSeries) = rhoRow ω.width (jtSeries * gammaPair (ω.compose R)) :=
    rhoRow_congr hWl
  rw [hρ]
  refine ⟨⟨neutralHead ω R p a, fun i hi j => cap.1 i j hi, fun x hx => (cap.2 x hx).symm⟩, ?_⟩
  -- the turned read
  have hw := width_lt_of_legal hω hp
  have hspA := strip_span hω hp hA
  have hGA : Operators.gram ω.width (boardW (Prof.span (cellProfile (ω.compose A)).2)
      (bdL (ω.compose A)) jtSeries) = Operators.gram ω.width (jtSeries * gammaPair (ω.compose R)) :=
    gram_congr hWl
  have hdualR := neutralHeadTurn_eq_adj hω hp hf hR hspR hRrow hk ha1 hk1
  -- star duality at the source: the turned terminal head is the adjoint of the initial head
  obtain ⟨hLA, h0A, hlA⟩ := bdL_facts (ω.compose A)
  obtain ⟨hLA', h0A', -⟩ := board_antiT hLA h0A hlA
  have hUA : constantCoeff (unitU (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A))
      jtSeries) = 1 := unitU_const hLA h0A
  have hUA' : constantCoeff (unitU (Prof.span (cellProfile (ω.compose A)).2)
      (antiT (bdL (ω.compose A))) jtSeries) = 1 := unitU_const hLA' h0A'
  have hmA : Prof.span (cellProfile (ω.compose A)).2 = span A * p + ω.width := by
    rw [hspA]
  have kb : IsCut (antiT (bdL (ω.compose A))) (span A * p) := by
    refine Cell.isCut_antiT_of _ ?_
    have e : Prof.span (cellProfile (ω.compose A)).2 + 1 - span A * p = 0 + (ω.width + 1) := by
      omega
    rw [e]; exact isCut_head_zero hω hp hf hA
  have key := blk_projOp_antiT_adj (w := ω.width) (m := Prof.span (cellProfile (ω.compose A)).2)
    (a := 0) (a' := span A * p) (L := bdL (ω.compose A)) (by omega)
    (fun k l hk _ => absurd hk (Nat.not_lt_zero _)) (isCut_head_zero hω hp hf hA) kb
    (by
      have e : span A * p + (ω.width + 1) = Prof.span (cellProfile (ω.compose A)).2 + 1 := by
        omega
      rw [e]; exact isCut_top _)
    (by rw [hUA]; exact one_ne_zero) (by rw [hUA']; exact one_ne_zero)
  have hWA : jtSeries * unitU (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A))
      jtSeries * unitU (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A)))
        jtSeries = boardW (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries := by
    unfold boardW wOf; ring
  rw [hWA, hGA] at key
  have eT : neutralHeadTurn ω A p (span A) =
      adj (Operators.gram ω.width (jtSeries * gammaPair (ω.compose R))) (neutralHead ω A p 0) := by
    have e0 : neutralHead ω A p 0 = Operators.blk (projOp (Prof.span (cellProfile (ω.compose A)).2)
        (bdL (ω.compose A)) jtSeries) 0 0 (ω.width + 1) := by
      unfold neutralHead; simp only [Nat.zero_mul]
    rw [e0]
    exact key
  refine ⟨neutralHeadTurn ω R p k, fun i hi j => capT i j hi, fun x hx => ?_⟩
  rw [eT, hdualR]
  have hN : neutralHead ω R p a - neutralHead ω A p 0 =
      Matrix.vecMulVec (coeffVec ω.width (1 : LambdaField⟦X⟧))
        ((neutralHead ω R p a - neutralHead ω A p 0) 0) := by
    ext i j
    by_cases hi : i = 0
    · subst hi
      simp [Matrix.vecMulVec_apply, coeffVec_one_eq_single]
    · rw [Matrix.sub_apply, cap.1 i j hi, sub_self]
      simp [Matrix.vecMulVec_apply, coeffVec_one_eq_single, hi]
  have := adj_vecMulVec_e_mulVec (jtSeries * gammaPair (ω.compose R))
    ((neutralHead ω R p a - neutralHead ω A p 0) 0) x hx
  rw [← hN, adj_sub, Matrix.sub_mulVec, sub_eq_zero] at this
  exact this

/-- **`sourceNeutral_of_strip` for a legal mark** (the phases exist). -/
theorem sourceNeutral_of_legal (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) {A : Diagram}
    (hA : IsConnectedSkew A) :
    NeutralRows (rhoRow ω.width (boardW (Prof.span (cellProfile (ω.compose A)).2)
        (bdL (ω.compose A)) jtSeries))
      (neutralHead ω A p 0) (neutralHead ω A p (span A)) ∧
    NeutralRows (rhoRow ω.width (boardW (Prof.span (cellProfile (ω.compose A)).2)
        (bdL (ω.compose A)) jtSeries))
      (neutralHeadTurn ω A p 0) (neutralHeadTurn ω A p (span A)) := by
  obtain ⟨s, t, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  lift s to ℕ using hs0
  lift t to ℕ using ht0
  exact sourceNeutral_of_strip hω hp hf hph hA (rowOuter_connected 2 (by norm_num))
    (span_rowOuter 2 (by norm_num)) (fun i hi _ => wordY_rowOuter 2 (by norm_num) i hi)
    (a := 1) (k := 1) le_rfl rfl le_rfl

/-- **Instance**: the mark of the `N = 20` pair (period `3`, width `2`) and the non-ribbon outer
`srcOuter` of its source. -/
theorem srcOuter_sourceNeutral :
    NeutralRows (rhoRow pairMark.width (boardW (Prof.span (cellProfile (pairMark.compose srcOuter)).2)
        (bdL (pairMark.compose srcOuter)) jtSeries))
      (neutralHead pairMark srcOuter 3 0) (neutralHead pairMark srcOuter 3 (span srcOuter)) :=
  (sourceNeutral_of_legal pairMark_legal pairMark_period (by norm_num) srcOuter_connected).1

end SkewRestorationClock.Cell
