/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.PaperTransportWindows
import SkewRibbonPeriod.Aligned.LiftSection.TransportAssemble
import SkewRibbonPeriod.Aligned.LiftSection.TransportWindows

/-!
# `lem:conormal-caps` with its permitted representative

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): "A permitted
transport here is the original marked `U`, or its simultaneous half-turn with both full end marks
and their attachments, up to translation. ... The first and last `q` windows use this same
representative."

`ConormalCapsStatement` is that statement: a connected `U` of span `q` with the row map of the fine
mark, equal to the inner `η.E` or to its half-turn, such that `BothWin E U` (the first window of
`(E, U)` and of their half-turns).  The representative is exact, not up to translation, which is
stronger.

`conormal_windows` proves each end window against its own representative of the fine fiber, by
running the first-window argument on `F` and on its half-turn.  `conormal_caps_of_agreement` is the
assembly: the statement follows when the two representatives are half-turns of each other.  That
agreement is the one input not supplied by the fine fiber, which records only the Schur class of the
occurrence and so cannot tell `η ∘ A` from `η* ∘ A`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner SkewMarkedFactor

/-- **`lem:conormal-caps`**: the first and last end windows of `E` against one representative of the
fine inner, `η.E` or its half-turn, carrying the row map of `η`. -/
def ConormalCapsStatement : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ χ' : Chart) (k b u : ℕ) (P L : Lambda) (R : ℕ+),
    AlignedSetting n F H χ' → FullImageHyp F H χ χ' k b u → (R : ℕ) = k + b →
    FullImageData χ χ' u P L R → ¬ DistinctPhases χ'.ω → NoncellInterior χ' → u = 0 →
    ∃ U : Diagram, IsConnectedSkew U ∧ (span U : ℤ) = χ'.period ∧
      (∀ j : ℕ+, cellSchur ((emptyMarkH U).compose (rowCells 0 ((j : ℕ) : ℤ))) =
        cellSchur (χ'.ω.compose (rowCells 0 ((j : ℕ) : ℤ)))) ∧
      (U = χ'.ω.E ∨ U = rotate χ'.ω.E) ∧ BothWin χ.ω.E U

/-- One window of the whole parent against a member of the fine fiber: a representative `U` in
`{η.E, rotate η.E}` with `η`'s row map, whose lists are those of any parent `F₀` of the function of
`η ∘ D` and area `n` and span above the period. -/
theorem conormal_fiber {n : ℕ} {F H F₀ : Diagram} {χ' : Chart} (hset : AlignedSetting n F H χ')
    (hs : cellSchur F = cellSchur H) (hηl : χ'.ω.IsLegal) (hemp : χ'.ω.IsEmptyMark)
    (hCc : IsConnectedSkew χ'.D) (hCc2 : 2 ≤ χ'.D.card) (hq2 : 2 ≤ χ'.ω.period)
    {Z : Diagram} (hZ' : Z ∈ edgeComponents (interior χ'.D)) (hZn : 2 ≤ Z.card)
    (hF₀c : IsConnectedSkew F₀) (hF₀C : cellSchur F₀ = cellSchur (χ'.ω.compose χ'.D))
    (hF₀n : F₀.card = n) (hsp : χ'.period < (span F₀ : ℤ)) :
    ∃ U : Diagram, IsConnectedSkew U ∧ (span U : ℤ) = χ'.period ∧
      (∀ j : ℕ+, cellSchur ((emptyMarkH U).compose (rowCells 0 ((j : ℕ) : ℤ))) =
        cellSchur (χ'.ω.compose (rowCells 0 ((j : ℕ) : ℤ)))) ∧
      (U = χ'.ω.E ∨ U = rotate χ'.ω.E) ∧
      (∀ x ∈ betaX F₀, 0 < x → x < χ'.period → x ∈ betaX U) ∧
      (∀ y ∈ betaY U, y < χ'.period → y ∈ betaY F₀) := by
  have hGc : IsConnectedSkew (χ'.ω.compose χ'.D) := hηl.isConnectedSkew_compose hCc
  obtain ⟨m, G, hGs, hpairs⟩ := paper_window_profile hηl hq2 hCc hCc2 hF₀c hF₀C hZ' hZn
  have hZc : IsConnectedSkew Z := isConnectedSkew_component (CornerGluing.IsSkew.interior hCc.1) hZ'
  have hVc : IsConnectedSkew G.cells := Profile.isConnectedSkew_cells G
  have hVs : cellSchur G.cells = cellSchur (χ'.ω.compose Z) := by
    rw [cellSchur_of_isConnectedSkew hVc, cellProfile_cells]; exact hGs
  have hZcard : (χ'.ω.compose Z).card < (χ'.ω.compose χ'.D).card := by
    have := (toCornerMark_isLegal hηl).child_card_descent hCc hCc2 hZ'
    rwa [toCornerMark_compose, toCornerMark_compose] at this
  have hHcard : F₀.card = (χ'.ω.compose χ'.D).card :=
    card_eq_of_cellSchur_eq hGc hF₀c.1 hF₀C
  have hVcard : G.cells.card = (χ'.ω.compose Z).card :=
    card_eq_of_cellSchur_eq (hηl.isConnectedSkew_compose hZc) hVc.1 hVs
  have hLE : χ'.ω.IsLegalEmpty := ⟨hηl, hemp.1⟩
  have hEc : IsConnectedSkew χ'.ω.E := hηl.1.1
  have hspE : (span χ'.ω.E : ℤ) = χ'.ω.period := MarkedInner.IsLegalEmpty.span_eq hLE
  have hper : χ'.period = χ'.ω.period := rfl
  have hpos : 0 < χ'.ω.period := hηl.period_pos
  have hqc2 : ((χ'.ω.period.toNat : ℕ) : ℤ) = χ'.ω.period := Int.toNat_of_nonneg (by omega)
  -- transfer of the lists of `F₀` to those of any `U` that matches the profile `G`
  have key : ∀ U : Diagram, (∀ x ∈ betaX G.cells, 0 < x → x < χ'.period → x ∈ betaX U) →
      (∀ y ∈ betaY U, y ∈ betaY G.cells) →
      (∀ x ∈ betaX F₀, 0 < x → x < χ'.period → x ∈ betaX U) ∧
      (∀ y ∈ betaY U, y < χ'.period → y ∈ betaY F₀) := by
    intro U hUX hUY
    refine ⟨fun x hx h0 hlt => ?_, fun y hy hyq => ?_⟩
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hx
      cases i using Fin.cases with
      | zero =>
        exfalso
        have : (cellProfile F₀).2.xi 0 = span F₀ := xi_zero_eq_span hF₀c
        omega
      | succ j =>
        have hb := (cellProfile F₀).2.zeta_le_xi_succ j
        have hlt' : x < (χ'.ω.period.toNat : ℤ) := by rw [hqc2]; exact hlt
        obtain ⟨j', h1, -, -⟩ := (hpairs x ((cellProfile F₀).2.zeta j.castSucc)).1
          ⟨j, hi, rfl, by omega⟩
        have hxG : x ∈ betaX G.cells := by
          rw [betaX_cells]; exact Finset.mem_image.2 ⟨j'.succ, Finset.mem_univ _, h1⟩
        exact hUX x hxG h0 hlt
    · have hyG := hUY y hy
      by_cases hy00 : y = 0
      · rw [hy00]; exact (betaY_iff_word hF₀c 0).2 (Or.inl rfl)
      · rw [betaY_cells] at hyG
        obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hyG
        induction i using Fin.lastCases with
        | last => exfalso; exact hy00 (by rw [← hi]; exact G.zeta_last)
        | cast j =>
          obtain ⟨j', -, h2, -⟩ := (hpairs (G.xi j.succ) y).2 ⟨j, rfl, hi, by rw [hqc2]; exact hyq⟩
          exact Finset.mem_image.2 ⟨j'.castSucc, Finset.mem_univ _, h2⟩
  obtain ⟨V', ⟨A, hA, -, -, hcase⟩, t, hVt⟩ := fine_factor hset hs hZc hZn ⟨hVc, hVs⟩ (by
    have := hset.2.2.1; omega)
  rcases hcase with rfl | rfl
  · obtain ⟨hw1, hw2⟩ := window_compose_self hLE hA hspE
    have hc : IsConnectedSkew (χ'.ω.compose A) := hηl.isConnectedSkew_compose hA
    have hX : ∀ x ∈ betaX G.cells, 0 < x → x < χ'.period → x ∈ betaX χ'.ω.E := fun x hx h0 hlt => by
      rw [hVt, mem_betaX_translate hc] at hx
      exact hw1 x hx h0 hlt
    have hY : ∀ y ∈ betaY χ'.ω.E, y ∈ betaY G.cells := fun y hy => by
      rw [hVt, mem_betaY_translate hc]; exact hw2 y hy
    obtain ⟨k1, k2⟩ := key χ'.ω.E hX hY
    refine ⟨χ'.ω.E, hEc, hspE, fun j => ?_, Or.inl rfl, k1, k2⟩
    rw [← MarkedInner.eq_emptyMarkH hemp]
  · have hLE' : χ'.ω.rotate.IsLegalEmpty := isLegalEmpty_rotate hLE
    have hspE' : (span χ'.ω.rotate.E : ℤ) = χ'.ω.rotate.period :=
      MarkedInner.IsLegalEmpty.span_eq hLE'
    obtain ⟨hw1, hw2⟩ := window_compose_self hLE' hA hspE'
    have hc : IsConnectedSkew (χ'.ω.rotate.compose A) := hLE'.1.isConnectedSkew_compose hA
    have hX : ∀ x ∈ betaX G.cells, 0 < x → x < χ'.period → x ∈ betaX χ'.ω.rotate.E :=
      fun x hx h0 hlt => by
        rw [hVt, mem_betaX_translate hc] at hx
        exact hw1 x hx h0 hlt
    have hY : ∀ y ∈ betaY χ'.ω.rotate.E, y ∈ betaY G.cells := fun y hy => by
      rw [hVt, mem_betaY_translate hc]; exact hw2 y hy
    obtain ⟨k1, k2⟩ := key χ'.ω.rotate.E hX hY
    refine ⟨χ'.ω.rotate.E, hLE'.1.1.1, hspE', fun j => ?_, Or.inr rfl, k1, k2⟩
    have hemp' : χ'.ω.rotate.IsEmptyMark := MarkedInner.isEmptyMark_rotate hEc hemp
    rw [← MarkedInner.eq_emptyMarkH hemp', compositionMap_X_of_empty hemp'.1 j |>.symm,
      compositionMap_rotate, compositionMap_X_of_empty hemp.1 j]

/-- **Each end window against its own representative.**  The first window of `E` is that of a
representative `U₁` and the first window of the half-turn of `E` (the last window of `E`) is that
of a representative `U₂`, each of them `η.E` or its half-turn and each carrying the row map of
`η`. -/
theorem conormal_windows : ∀ (n : ℕ) (F H : Diagram) (χ χ' : Chart) (k b u : ℕ) (P L : Lambda)
    (R : ℕ+), AlignedSetting n F H χ' → FullImageHyp F H χ χ' k b u → (R : ℕ) = k + b →
    FullImageData χ χ' u P L R → ¬ DistinctPhases χ'.ω → NoncellInterior χ' → u = 0 →
    ∃ U₁ U₂ : Diagram,
      (∀ U ∈ ({U₁, U₂} : Set Diagram), IsConnectedSkew U ∧ (span U : ℤ) = χ'.period ∧
        (∀ j : ℕ+, cellSchur ((emptyMarkH U).compose (rowCells 0 ((j : ℕ) : ℤ))) =
          cellSchur (χ'.ω.compose (rowCells 0 ((j : ℕ) : ℤ)))) ∧
        (U = χ'.ω.E ∨ U = rotate χ'.ω.E)) ∧
      Win χ.ω.E U₁ ∧ Win (rotate χ.ω.E) U₂ := by
  intro n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu
  have hset0 := hset
  obtain ⟨hJ, -, hn, hmin⟩ := hset
  obtain ⟨hχ, hχ', ⟨t, ht⟩, ⟨t', ht'⟩, hFH, -, -, hk, hp, hw, hu', hbk, huq⟩ := hyp
  obtain ⟨hDc, hDc2, hE2, hωl⟩ := hχ
  obtain ⟨hCc, hCc2, hU2, hηl⟩ := hχ'
  have hs : cellSchur F = cellSchur H := hFH
  have hemp : χ'.ω.IsEmptyMark := isEmptyMark_of_width hηl.1 (by rw [hu', hu])
  have hq2 : 2 ≤ χ'.ω.period := by
    have := Chart.IsProperLegal.two_le_period (χ := χ') ⟨hCc, hCc2, hU2, hηl⟩
    have h2 : ((χ'.period.toNat : ℕ) : ℤ) = χ'.ω.period := Int.toNat_of_nonneg (by
      have : (0 : ℤ) < χ'.ω.period := hηl.period_pos
      omega)
    omega
  have hq0 : 0 < χ'.ω.period := by omega
  have hqc : ((χ'.period.toNat : ℕ) : ℤ) = χ'.ω.period := Int.toNat_of_nonneg hq0.le
  obtain ⟨Z, hZ, hZn⟩ := hnc
  have hZ' : Z ∈ edgeComponents (interior χ'.D) := hZ
  have hEc : IsConnectedSkew χ.ω.E := hωl.1.1
  have hFc0 : IsConnectedSkew χ.parent := hωl.isConnectedSkew_compose hDc
  have hFc : IsConnectedSkew F := by rw [ht]; exact isConnectedSkew_translate _ hFc0
  have hFC : cellSchur F = cellSchur (χ'.ω.compose χ'.D) := by
    rw [hs, ht', cellSchur_translate]; rfl
  have hperq : (χ'.period.toNat : ℤ) < χ.ω.period := by
    have e : χ.ω.period = (k : ℤ) * χ'.period := hp
    rw [hqc]
    have : χ'.ω.period = χ'.period := rfl
    nlinarith
  have hspF : ((χ'.period.toNat : ℕ) : ℤ) < span F := by
    have h1 : span F = span (χ.ω.compose χ.D) := by
      rw [ht]; exact span_translate ..
    have hspan := MarkedInner.span_compose hDc hωl
    have hD1 : (1 : ℤ) ≤ span χ.D := by exact_mod_cast span_pos hDc
    have hw0 : (0 : ℤ) ≤ χ.ω.width := by positivity
    rw [h1]
    nlinarith
  have hFt : translate t (χ.ω.compose χ.D) = F := ht.symm
  have hper : χ'.period = (χ'.period.toNat : ℤ) := by rw [hqc]; rfl
  -- first window
  obtain ⟨U₁, h1c, h1s, h1r, h1e, h1X, h1Y⟩ := conormal_fiber hset0 hs hηl hemp hCc hCc2 hq2 hZ' hZn
    hFc hFC hn (by rw [← hper] at hspF; exact hspF)
  have hpw := paper_parent_window hωl hDc t hperq
  -- last window: the half-turn of `F`
  have hFRc : IsConnectedSkew (rotate F) := isConnectedSkew_rotate hFc
  have hFRC : cellSchur (rotate F) = cellSchur (χ'.ω.compose χ'.D) :=
    (cellSchur_rotate F).trans hFC
  have hFRn : (rotate F).card = n := by rw [← hn]; exact Finset.card_image_of_injective _ neg_injective
  have hspFR : χ'.period < (span (rotate F) : ℤ) := by
    rw [span_rotate]; rw [← hper] at hspF; exact hspF
  obtain ⟨U₂, h2c, h2s, h2r, h2e, h2X, h2Y⟩ := conormal_fiber hset0 hs hηl hemp hCc hCc2 hq2 hZ' hZn
    hFRc hFRC hFRn hspFR
  have hωr : χ.ω.rotate.IsLegal := isLegal_rotate hωl
  have hDr : IsConnectedSkew (rotate χ.D) := isConnectedSkew_rotate hDc
  have hperqr : (χ'.period.toNat : ℤ) < χ.ω.rotate.period := hperq
  have hpwr := paper_parent_window hωr hDr (-t) hperqr
  have hFRt : translate (-t) (χ.ω.rotate.compose (rotate χ.D)) = rotate F := by
    rw [rotate_compose hDc.2.1, ← rotate_translate_eq, hFt]
  refine ⟨U₁, U₂, ?_, ⟨fun x hx h0 hlt => ?_, fun y hy => ?_⟩,
    ⟨fun x hx h0 hlt => ?_, fun y hy => ?_⟩⟩
  · intro U hU
    rcases hU with rfl | rfl
    · exact ⟨h1c, h1s, h1r, h1e⟩
    · exact ⟨h2c, h2s, h2r, h2e⟩
  · have hlt' : x < (χ'.period.toNat : ℤ) := by rw [← hper, ← h1s]; exact hlt
    refine h1X x ?_ h0 (by rw [← h1s]; exact hlt)
    rw [← hFt]; exact hpw.1 x hx h0 hlt'
  · obtain ⟨hy0, hyl⟩ := betaY_bounds h1c hy
    rw [h1s] at hyl
    have hyF := h1Y y hy hyl
    rw [← hFt] at hyF
    exact hpw.2 y hyF (by rw [← hper]; exact hyl)
  · have hlt' : x < (χ'.period.toNat : ℤ) := by rw [← hper, ← h2s]; exact hlt
    refine h2X x ?_ h0 (by rw [← h2s]; exact hlt)
    rw [← hFRt]; exact hpwr.1 x hx h0 hlt'
  · obtain ⟨hy0, hyl⟩ := betaY_bounds h2c hy
    rw [h2s] at hyl
    have hyF := h2Y y hy hyl
    rw [← hFRt] at hyF
    exact hpwr.2 y hyF (by rw [← hper]; exact hyl)

/-- The representatives `η.E` and `rotate η.E` of an empty mark are connected of span the period
and carry the row map of `η`. -/
theorem conormal_rep_data {χ' : Chart} (hηl : χ'.ω.IsLegal) (hemp : χ'.ω.IsEmptyMark)
    {U : Diagram} (hU : U = χ'.ω.E ∨ U = rotate χ'.ω.E) :
    IsConnectedSkew U ∧ (span U : ℤ) = χ'.period ∧
      (∀ j : ℕ+, cellSchur ((emptyMarkH U).compose (rowCells 0 ((j : ℕ) : ℤ))) =
        cellSchur (χ'.ω.compose (rowCells 0 ((j : ℕ) : ℤ)))) := by
  have hLE : χ'.ω.IsLegalEmpty := ⟨hηl, hemp.1⟩
  have hEc : IsConnectedSkew χ'.ω.E := hηl.1.1
  have hspE : (span χ'.ω.E : ℤ) = χ'.ω.period := MarkedInner.IsLegalEmpty.span_eq hLE
  rcases hU with rfl | rfl
  · refine ⟨hEc, hspE, fun j => ?_⟩
    rw [← MarkedInner.eq_emptyMarkH hemp]
  · have hLE' : χ'.ω.rotate.IsLegalEmpty := isLegalEmpty_rotate hLE
    refine ⟨hLE'.1.1.1, MarkedInner.IsLegalEmpty.span_eq hLE', fun j => ?_⟩
    have hemp' : χ'.ω.rotate.IsEmptyMark := MarkedInner.isEmptyMark_rotate hEc hemp
    change cellSchur ((emptyMarkH χ'.ω.rotate.E).compose _) = _
    rw [← MarkedInner.eq_emptyMarkH hemp', compositionMap_X_of_empty hemp'.1 j |>.symm,
      compositionMap_rotate, compositionMap_X_of_empty hemp.1 j]

/-- **From one window per end to one representative for both.**  This is the step the fine fiber
does not give: the first and last windows of `E` are each those of a representative in
`{η.E, rotate η.E}`, and the paper's statement asks for one representative whose half-turn serves
the last window. -/
def ConormalOrientation : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ χ' : Chart) (k b u : ℕ) (P L : Lambda) (R : ℕ+),
    AlignedSetting n F H χ' → FullImageHyp F H χ χ' k b u → (R : ℕ) = k + b →
    FullImageData χ χ' u P L R → ¬ DistinctPhases χ'.ω → NoncellInterior χ' → u = 0 →
    ∀ U₁ U₂ : Diagram, (U₁ = χ'.ω.E ∨ U₁ = rotate χ'.ω.E) →
      (U₂ = χ'.ω.E ∨ U₂ = rotate χ'.ω.E) → Win χ.ω.E U₁ → Win (rotate χ.ω.E) U₂ →
      ∃ U : Diagram, (U = χ'.ω.E ∨ U = rotate χ'.ω.E) ∧ BothWin χ.ω.E U

/-- **`lem:conormal-caps`** from the orientation step. -/
theorem conormalCapsStatement_of_orientation (hO : ConormalOrientation) : ConormalCapsStatement := by
  intro n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu
  obtain ⟨U₁, U₂, hU, h1, h2⟩ := conormal_windows n F H χ χ' k b u P L R hset hyp hR hdata hdist
    hnc hu
  obtain ⟨U, hUe, hUW⟩ := hO n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu U₁ U₂
    (hU U₁ (Or.inl rfl)).2.2.2 (hU U₂ (Or.inr rfl)).2.2.2 h1 h2
  obtain ⟨-, hχ', -, -, -, -, -, -, -, -, hu', -, -⟩ := hyp
  have hηl : χ'.ω.IsLegal := hχ'.2.2.2
  have hemp : χ'.ω.IsEmptyMark := isEmptyMark_of_width hηl.1 (by rw [hu', hu])
  obtain ⟨c1, c2, c3⟩ := conormal_rep_data hηl hemp hUe
  exact ⟨U, c1, c2, c3, hUe, hUW⟩

/-- **`EndWindowListsT` from `lem:conormal-caps`**: the first window of `BothWin`. -/
theorem endWindowListsT_of_conormal (hC : ConormalCapsStatement) : EndWindowListsT := by
  intro n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu
  obtain ⟨U, hUc, hUs, hUr, -, hW⟩ := hC n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu
  have hηl : χ'.ω.IsLegal := hyp.2.1.2.2.2
  have hqc : ((χ'.period.toNat : ℕ) : ℤ) = χ'.period :=
    Int.toNat_of_nonneg hηl.period_pos.le
  refine ⟨U, hUc, hUs, hUr, fun x hx h0 hlt => hW.1.1 x hx h0 ?_, hW.1.2⟩
  rw [hUs, ← hqc]; exact hlt

/-- **`prop:noncell-realization`, empty-mark branch**, through `lem:conormal-caps`. -/
theorem emptyNoncellRealization' (hC : ConormalCapsStatement) : EmptyNoncellRealization :=
  emptyNoncellRealization_of_transport (endWindowListsT_of_conormal hC)

end SkewRibbonPeriod
