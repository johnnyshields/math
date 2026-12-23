-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/ZeroRemainderGrid.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/ZeroRemainderGrid.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/ZeroRemainderGrid.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.ZeroRemainderRibbonCharts
import SkewRibbonPeriod.Empty.ZeroRemainderClocks
import SkewRibbonPeriod.Empty.ZeroRemainderArith

/-!
# The selected-grid ribbons and the absent grid

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, proof of `prop:zero-remainder`): "At every positive grid position the two full flag
bits are both present or both absent … Equality gives an actual Schur-equal pair of such ribbons
… The complete row coding therefore makes its selected-grid ribbon an actual positive coprime
line-inner composition … Its coprime comparison and the full smaller-area/line fiber argument of
`lem:empty-seams` force the two selected natives into the same line orientation … All grid bits
are now uniformly absent or uniformly present."

For a parent `S` with `𝒫(g, 0)`, `R` is its selected-grid ribbon (`Samples S R g`).

* `grid_eq`: the two flag bits of `S` agree at every grid position `j g`.
* `pos_sample`: a positive chart of `S` of period `a g`, case (a) or (d), gives a chart of `R` of
  period `a` whose line inner forces `R` to be a row.  The outer is a row (`wide_outer_row`), the
  phases are `t = 0`, `s = w` (`OrdBits.confine_row_zero`, `MixBits.confine_row_zero`), and the
  selected bits are those of `ribbon_chart_ord` or `ribbon_chart_mix`.
* `any_sample`: any chart of `S` of period `a g`, `a ≥ 2`, gives a chart of `R` of period `a`;
  if the mark is positive, a line inner forces `R` to be a line.  Cases (b) and (c) are read on the
  antitransposes (`Samples.anti`, `chart_anti`).
* `grid_uniform`: two Schur-equal parents with `𝒫(g, 0)`, carrying charts of coprime periods
  `A g` and `B g`, the first positive, have no grid bits, or both antitransposes have none.  This
  is conditional on the cited ribbon classification (`coprime_charts_axis`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner Response SkewMarkedFactor

theorem lineInner_of_anti {ω : MarkedInner} (h : LineInner ω.anti) : LineInner ω := by
  rcases h with h | h
  · right
    have := isColumnDiagram_antitranspose h
    rwa [anti_E, antitranspose_antitranspose] at this
  · left
    have := isRowDiagram_antitranspose h
    rwa [anti_E, antitranspose_antitranspose] at this

/-- A chart with a nonempty mark, antitransposed. -/
theorem chart_anti {κ : Chart} {X : Diagram} (hκ : κ.IsProperLegal) (hW : κ.ω.W.Nonempty)
    (hX : κ.IsChartOf X) :
    (⟨κ.D, κ.ω.anti⟩ : Chart).IsProperLegal ∧
      (⟨κ.D, κ.ω.anti⟩ : Chart).IsChartOf (antitranspose X) := by
  obtain ⟨hD, hc, hE, hω⟩ := hκ
  refine ⟨⟨hD, hc, ?_, isLegal_anti hω hW⟩, ?_⟩
  · change 2 ≤ (antitranspose κ.ω.E).card
    rw [card_antitranspose]; exact hE
  · obtain ⟨t, rfl⟩ := hX
    refine ⟨atVec t, ?_⟩
    rw [antitranspose_translate]
    congr 1
    exact antitranspose_compose_of_isLegal hω hD

/-- Any chart, antitransposed, with its period. -/
theorem exists_chart_anti {κ : Chart} {X : Diagram} (hκ : κ.IsProperLegal) (hX : κ.IsChartOf X) :
    ∃ κ' : Chart, κ'.IsProperLegal ∧ κ'.IsChartOf (antitranspose X) ∧ κ'.period = κ.period ∧
      (κ.ω.W.Nonempty → κ'.ω.W.Nonempty) ∧ (LineInner κ'.ω → LineInner κ.ω) := by
  by_cases hW : κ.ω.W.Nonempty
  · obtain ⟨h1, h2⟩ := chart_anti hκ hW hX
    exact ⟨_, h1, h2, period_anti κ.ω, fun _ => hW.image _, lineInner_of_anti⟩
  have hW0 : κ.ω.W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hW
  have e := hκ.eq_emptyMarkH hW0
  obtain ⟨hD, hc, hE, hω⟩ := hκ
  have hEc : IsConnectedSkew κ.ω.E := hω.1.1
  refine ⟨⟨antitranspose κ.D, emptyMarkH (antitranspose κ.ω.E)⟩,
    ⟨isConnectedSkew_antitranspose hD, by rw [card_antitranspose]; exact hc,
      by change 2 ≤ (antitranspose κ.ω.E).card; rw [card_antitranspose]; exact hE,
      emptyMarkH_isLegal (isConnectedSkew_antitranspose hEc)⟩, ?_, ?_, fun h => absurd h hW,
      fun hl => ?_⟩
  · obtain ⟨t, rfl⟩ := hX
    refine ⟨atVec t, ?_⟩
    rw [antitranspose_translate]
    congr 1
    change antitranspose (κ.ω.compose κ.D) = _
    conv_lhs => rw [e]
    exact antitranspose_compose_emptyMarkH hEc hD
  · have hw : κ.ω.width = 0 := by simp [width, span, contents, hW0]
    have hs := hω.1.span_eq
    rw [hw] at hs
    change (emptyMarkH _).period = κ.ω.period
    rw [OrdinaryFold.emptyMarkH_period (isConnectedSkew_antitranspose hEc), span_antitranspose, hs]
    simp
  · change IsRowDiagram (antitranspose κ.ω.E) ∨ IsColumnDiagram (antitranspose κ.ω.E) at hl
    rcases hl with h | h
    · right
      have := isColumnDiagram_antitranspose h
      rwa [antitranspose_antitranspose] at this
    · left
      have := isRowDiagram_antitranspose h
      rwa [antitranspose_antitranspose] at this

/-- The selected-grid ribbon of a translate. -/
theorem Samples.of_translate {S P R : Diagram} {g : ℕ} (h : Samples S R g) (hg : 0 < g)
    (hP : IsConnectedSkew P) {t : ℤ × ℤ} (hS : S = SkewGluing.translate t P) : Samples P R g := by
  have hsp : span S = span P := by rw [hS, span_translate]
  have rng : ∀ k : ℕ, 1 ≤ k → k < span R →
      (1 : ℤ) ≤ ((g * k : ℕ) : ℤ) ∧ ((g * k : ℕ) : ℤ) < span P := fun k h1 h2 =>
    ⟨by exact_mod_cast Nat.mul_pos hg h1, by
      rw [← hsp, h.span_eq]; exact_mod_cast Nat.mul_lt_mul_of_pos_left h2 hg⟩
  refine ⟨h.conn, by rw [← hsp]; exact h.span_eq, fun k h1 h2 => ?_, fun k h1 h2 => ?_⟩
  · have hk := h.wordA_eq k h1 h2
    rw [hS, wordA_translate hP t (rng k h1 h2).1 (rng k h1 h2).2] at hk
    exact hk
  · have hk := h.wordB_eq k h1 h2
    rw [hS, wordB_translate hP t (rng k h1 h2).1 (rng k h1 h2).2] at hk
    exact hk

/-- The selected-grid ribbon of the antitranspose. -/
theorem Samples.anti {S R : Diagram} {g : ℕ} (h : Samples S R g) (hS : IsConnectedSkew S)
    (hg : 0 < g) : Samples (antitranspose S) (antitranspose R) g := by
  have hR := h.conn
  have hsp : span (antitranspose S) = g * span (antitranspose R) := by
    rw [span_antitranspose, span_antitranspose]; exact h.span_eq
  refine ⟨isConnectedSkew_antitranspose hR, hsp, fun k h1 h2 => ?_, fun k h1 h2 => ?_⟩ <;>
  · rw [span_antitranspose] at h2
    have hk1 : (1 : ℤ) ≤ ((g * k : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hg h1
    have hk2 : ((g * k : ℕ) : ℤ) < span S := by
      rw [h.span_eq]; exact_mod_cast Nat.mul_lt_mul_of_pos_left h2 hg
    first
    | rw [wordA_antitranspose hS hk1 hk2, wordA_antitranspose hR (by exact_mod_cast h1)
        (by exact_mod_cast h2), h.wordB_eq k h1 h2]
    | rw [wordB_antitranspose hS hk1 hk2, wordB_antitranspose hR (by exact_mod_cast h1)
        (by exact_mod_cast h2), h.wordA_eq k h1 h2]

/-- **Equal flag bits on the grid.** -/
theorem grid_eq {S : Diagram} {g : ℕ} (hP : HasP S g 0) {j : ℕ} (h1 : 1 ≤ j)
    (h2 : j * g < span S) : wordA S ((j * g : ℕ) : ℤ) = wordB S ((j * g : ℕ) : ℤ) := by
  obtain ⟨-, hg, hN, -, hsing⟩ := hP
  rw [add_zero] at hN
  have hjL : j < span S / g := by
    by_contra hc
    have : span S / g * g ≤ j * g := Nat.mul_le_mul_right _ (by omega)
    omega
  have a := (hsing j hjL).1
  have b := (hsing (j - 1) (by omega)).2
  rw [zero_add] at a
  rw [show j - 1 + 1 = j by omega] at b
  rw [isSingletonAt_iff_height] at a b
  have hpos : 1 ≤ j * g := Nat.mul_pos h1 hg
  have e : (((j * g - 1 : ℕ)) : ℤ) = ((j * g : ℕ) : ℤ) - 1 := by push_cast [hpos]; ring
  rw [e, show minContent S + (((j * g : ℕ) : ℤ) - 1) = minContent S + ((j * g : ℕ) : ℤ) - 1 by
    ring] at b
  unfold wordA wordB
  exact bits_eq_of_height_one S _ b a

/-- **A positive chart over `𝒫(g, 0)` has a row outer and width `k g`, `0 < k < a`.** -/
theorem pos_setup {ψ : Chart} (hψ : ψ.IsProperLegal) (hW : ψ.ω.W.Nonempty) {g a : ℕ} (hg : 0 < g)
    (hpz : ψ.ω.period = ((a * g : ℕ) : ℤ)) (hP : HasP ψ.parent g 0) :
    IsRowDiagram ψ.D ∧ ∃ k : ℕ, ψ.ω.width = k * g ∧ 1 ≤ k ∧ k < a := by
  obtain ⟨hD, hDc, hEc, hω⟩ := hψ
  have hl : ψ.ω.IsLegalNonempty := ⟨hω, hW⟩
  have hwpos := hl.width_pos
  have hwp := hl.width_lt_period
  have hsp := span_compose hD hω
  change ((span ψ.parent : ℕ) : ℤ) = _ at hsp
  have hgN : (span ψ.parent : ℤ) = ((span ψ.parent / g : ℕ) : ℤ) * g := by
    have := hP.2.2.1; rw [add_zero] at this; exact_mod_cast this
  obtain ⟨k, hk⟩ : (g : ℤ) ∣ (ψ.ω.width : ℤ) := by
    have e : (ψ.ω.width : ℤ) = (span ψ.parent : ℤ) - span ψ.D * ψ.ω.period := by
      rw [hsp]; ring
    rw [e, hpz]
    exact dvd_sub ⟨_, by rw [hgN]; ring⟩ ⟨span ψ.D * a, by push_cast; ring⟩
  have hg' : (0 : ℤ) < g := by exact_mod_cast hg
  have hwz : ψ.ω.widthZ = (ψ.ω.width : ℤ) := rfl
  have hk1 : 1 ≤ k := by
    by_contra hc
    have : (g : ℤ) * k ≤ 0 := by nlinarith
    omega
  have hka : k < a := by
    by_contra hc
    have h1 : (a : ℤ) * g ≤ k * g := by nlinarith
    rw [hpz, hwz, hk] at hwp; push_cast at hwp
    linarith
  obtain ⟨kn, rfl⟩ : ∃ kn : ℕ, k = kn := ⟨k.toNat, by omega⟩
  have hgw : g ≤ ψ.ω.width := by
    have : (g : ℤ) ≤ ψ.ω.width := by rw [hk]; nlinarith
    exact_mod_cast this
  have hlow : LowCorner (ψ.ω.compose ψ.D) g := lowCorner_of_hasPHeights hP.hasPHeights hg
  obtain ⟨-, hDr⟩ := wide_outer_row hl hD hDc hgw hlow
  refine ⟨hDr, kn, ?_, by exact_mod_cast hk1, by exact_mod_cast hka⟩
  have : (ψ.ω.width : ℤ) = ((kn * g : ℕ) : ℤ) := by rw [hk]; push_cast; ring
  exact_mod_cast this

/-- The words of the sample, read on the parent. -/
theorem Samples.wordA_at {S R : Diagram} {g : ℕ} (h : Samples S R g) {j : ℕ} (h1 : 1 ≤ j)
    (h2 : j < span R) : wordA R j = wordA S ((g : ℤ) * j) := by
  rw [← h.wordA_eq j h1 h2]; push_cast; rfl

/-- **The sample of a positive case-(a) or case-(d) chart.** -/
theorem pos_sample {S R : Diagram} {g a : ℕ} (hg : 0 < g) (ha : 2 ≤ a) (hR : Samples S R g)
    (hRI : interior R = ∅) (hP : HasP S g 0) {ψ : Chart} (hψ : ψ.IsProperLegal)
    (hψS : ψ.IsChartOf S) (hW : ψ.ω.W.Nonempty) (hcase : ψ.ω.case = .a ∨ ψ.ω.case = .d)
    (hpz : ψ.ω.period = ((a * g : ℕ) : ℤ)) :
    ∃ κ : Chart, κ.IsProperLegal ∧ κ.IsChartOf R ∧ κ.period = (a : ℤ) ∧
      (LineInner κ.ω → IsRowDiagram R) := by
  have hY : IsConnectedSkew ψ.parent := connected_of_chart_parent hψ
  obtain ⟨t0, ht0⟩ := hψS
  have hR' : Samples ψ.parent R g := hR.of_translate hg hY ht0
  have hP' : HasP ψ.parent g 0 := by
    have := hP.translate_of' (-t0)
    rwa [ht0, SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero] at this
  clear hR hP ht0
  obtain ⟨hDr, k, hwk, hk1, hka⟩ := pos_setup hψ hW hg hpz hP'
  obtain ⟨hD, hDc, hEc, hω⟩ := hψ
  have hl : ψ.ω.IsLegalNonempty := ⟨hω, hW⟩
  obtain ⟨s, t, hph⟩ := hl.exists_phases
  have hM : 2 ≤ span ψ.D := two_le_span_of_two_le_card hD hDc
  set M := span ψ.D with hMdef
  have hsp := span_compose hD hω
  change ((span ψ.parent : ℕ) : ℤ) = _ at hsp
  have hspN : span ψ.parent = M * (a * g) + k * g := by
    have : ((span ψ.parent : ℕ) : ℤ) = ((M * (a * g) + k * g : ℕ) : ℤ) := by
      rw [hsp, hpz, hwk]; push_cast; ring
    exact_mod_cast this
  have hspR : span R = M * a + k := by
    have h1 := hR'.span_eq
    rw [hspN, show M * (a * g) + k * g = g * (M * a + k) by ring] at h1
    exact (Nat.eq_of_mul_eq_mul_left hg h1).symm
  have hRc := hR'.conn
  have hwz : ψ.ω.widthZ = ((k * g : ℕ) : ℤ) := by
    change (ψ.ω.width : ℤ) = _; rw [hwk]
  have hp' : ((a * g : ℕ) : ℤ) = (a : ℤ) * g := by push_cast; ring
  have hgz : (0 : ℤ) < g := by exact_mod_cast hg
  have hNZ : (span ψ.parent : ℤ) = (M : ℤ) * ((a * g : ℕ) : ℤ) + ((k * g : ℕ) : ℤ) := by
    rw [hspN]; push_cast; ring
  -- residues of `g x` modulo `a g`
  have hmod : ∀ x : ℕ, ((g : ℤ) * x) % ((a * g : ℕ) : ℤ) = (g : ℤ) * ((x % a : ℕ) : ℤ) := by
    intro x
    rw [hp', show (a : ℤ) * g = g * a by ring]
    push_cast
    rw [Int.mul_emod_mul_of_pos _ _ hgz]
  have hmod0 : ∀ x : ℕ, x % a ≠ 0 → ((g : ℤ) * x) % ((a * g : ℕ) : ℤ) ≠ 0 := by
    intro x h0 hc
    rw [hmod] at hc
    rcases mul_eq_zero.mp hc with h | h
    · omega
    · exact h0 (by exact_mod_cast h)
  have hmodk : ∀ x : ℕ, x % a ≠ k → ((g : ℤ) * x) % ((a * g : ℕ) : ℤ) ≠ ((k * g : ℕ) : ℤ) := by
    intro x h0 hc
    rw [hmod, show ((k * g : ℕ) : ℤ) = (g : ℤ) * (k : ℕ) by push_cast; ring] at hc
    exact h0 (by exact_mod_cast mul_left_cancel₀ hgz.ne' hc)
  -- positions
  have pos1 : ∀ x : ℕ, 1 ≤ x → (1 : ℤ) ≤ (g : ℤ) * x := fun x hx => by
    have : (1 : ℤ) ≤ x := by exact_mod_cast hx
    nlinarith
  have posN : ∀ x : ℕ, x + a < span R →
      (g : ℤ) * x + ((a * g : ℕ) : ℤ) < (span ψ.parent : ℤ) := fun x hx => by
    rw [hspR] at hx
    rw [hNZ]
    have : ((x + a : ℕ) : ℤ) < ((M * a + k : ℕ) : ℤ) := by exact_mod_cast hx
    push_cast at this ⊢
    nlinarith
  have eshift : ∀ x : ℕ, (g : ℤ) * ((x + a : ℕ) : ℤ) = (g : ℤ) * x + ((a * g : ℕ) : ℤ) :=
    fun x => by push_cast; ring
  have emul : ∀ j : ℕ, (g : ℤ) * ((j * a : ℕ) : ℤ) = (j : ℤ) * ((a * g : ℕ) : ℤ) :=
    fun j => by push_cast; ring
  have hjaR : ∀ j : ℕ, 1 ≤ j → j ≤ M → 1 ≤ j * a ∧ j * a < span R := fun j h1 h2 =>
    ⟨Nat.mul_pos h1 (by omega), by rw [hspR]; have := Nat.mul_le_mul_right a h2; omega⟩
  -- a shift by `a` across the multiples of `a`, from vanishing at the multiples of `a g`
  have shift0 : (∀ j : ℕ, 1 ≤ j → j ≤ M →
      wordA ψ.parent ((j : ℤ) * ((a * g : ℕ) : ℤ)) = 0) →
      ∀ x : ℕ, 1 ≤ x → x + a < span R → x % a = 0 →
        wordA ψ.parent ((g : ℤ) * x + ((a * g : ℕ) : ℤ)) = wordA ψ.parent ((g : ℤ) * x) := by
    intro hz x hx1 hx2 h0
    obtain ⟨i, rfl⟩ := Nat.dvd_of_mod_eq_zero h0
    have hi1 : 1 ≤ i := by
      rcases Nat.eq_zero_or_pos i with h | h
      · subst h; simp at hx1
      · exact h
    have hiM : i + 1 ≤ M := by
      rw [hspR] at hx2
      have : a * (i + 1) < a * (M + 1) := by nlinarith
      have := Nat.lt_of_mul_lt_mul_left this; omega
    have e1 : (g : ℤ) * ((a * i : ℕ) : ℤ) + ((a * g : ℕ) : ℤ) =
        ((i + 1 : ℕ) : ℤ) * ((a * g : ℕ) : ℤ) := by push_cast; ring
    have e2 : (g : ℤ) * ((a * i : ℕ) : ℤ) = ((i : ℕ) : ℤ) * ((a * g : ℕ) : ℤ) := by
      push_cast; ring
    rw [e1, e2, hz (i + 1) (by omega) hiM, hz i hi1 (by omega)]
  have hspM : (span ψ.parent : ℤ) - ((k * g : ℕ) : ℤ) = (M : ℤ) * ((a * g : ℕ) : ℤ) := by
    rw [hNZ]; ring
  rcases hcase with hca | hcd
  · -- case (a)
    have hB : OrdBits ψ.parent ψ.ω.period ψ.ω.widthZ t s M 0 0 :=
      ordBits_of_chart hl hD hca hph hM (Or.inl ⟨hDr, rfl, rfl⟩)
    rw [hpz, hwz] at hB
    obtain ⟨ht0, hsw⟩ := hB.confine_row_zero hP' hp' rfl rfl
    subst ht0
    have hz : ∀ j : ℕ, 1 ≤ j → j ≤ M → wordA ψ.parent ((j : ℤ) * ((a * g : ℕ) : ℤ)) = 0 := by
      intro j h1 h2
      rcases h2.lt_or_eq with h2 | h2
      · have := hB.intA j (by exact_mod_cast h1) (by exact_mod_cast h2)
        rwa [add_zero] at this
      · have := hB.capA1
        rw [add_zero, hspM] at this
        rw [h2]; exact this
    obtain ⟨κ, h1, h2, h3, -, -, h6⟩ := ribbon_chart_ord hRc hRI (A := a) (J := M) hM hk1 hka hspR
      (fun j hj1 hj2 => by
        rw [hR'.wordA_at (by omega) hj2, hR'.wordA_at hj1 (by omega), eshift]
        by_cases h0 : j % a = 0
        · exact shift0 hz j hj1 hj2 h0
        · exact hB.perA _ (pos1 j hj1) (posN j hj2) (hmod0 j h0))
      (fun j hj1 hj2 => by
        rw [hR'.wordA_at (hjaR j hj1 hj2).1 (hjaR j hj1 hj2).2, emul]
        exact hz j hj1 hj2)
      (by
        rw [hR'.wordA_at hk1 (by rw [hspR]; nlinarith)]
        have hc := hB.capB0
        rw [hsw] at hc
        have hge := grid_eq hP' (j := k) hk1 (by rw [hspN]; nlinarith)
        rw [show (g : ℤ) * (k : ℤ) = ((k * g : ℕ) : ℤ) by push_cast; ring, hge]
        exact hc)
    exact ⟨κ, h1, h2, h3, h6⟩
  · -- case (d)
    have hB : MixBits ψ.parent ψ.ω.period ψ.ω.widthZ t s M 0 :=
      mixBits_of_chart hl hD hcd hph hM (Or.inl ⟨hDr, rfl⟩)
    rw [hpz, hwz] at hB
    obtain ⟨ht0, hsw⟩ := hB.confine_row_zero hP' hp' rfl
    subst ht0
    have hz : ∀ j : ℕ, 1 ≤ j → j ≤ M → wordA ψ.parent ((j : ℤ) * ((a * g : ℕ) : ℤ)) = 0 := by
      intro j h1 h2
      rcases h2.lt_or_eq with h2 | h2
      · have := hB.intAt j (by exact_mod_cast h1) (by exact_mod_cast h2)
        rwa [add_zero] at this
      · have := hB.capA1t
        rw [add_zero, hspM] at this
        rw [h2]; exact this
    have ho : ∀ j : ℕ, j < M →
        wordA ψ.parent ((j : ℤ) * ((a * g : ℕ) : ℤ) + ((k * g : ℕ) : ℤ)) = 1 := by
      intro j hj
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0
        have := hB.capA0s
        rw [hsw] at this
        simpa using this
      · have := hB.intAs j (by exact_mod_cast h0) (by exact_mod_cast hj)
        rw [hsw] at this
        rw [this]; norm_num
    obtain ⟨κ, h1, h2, h3, h4⟩ := ribbon_chart_mix hRc hRI (A := a) (J := M) hM hk1 hka hspR
      (fun x hx1 hx2 h0 hk => by
        rw [hR'.wordA_at (by omega) hx2, hR'.wordA_at hx1 (by omega), eshift]
        exact hB.perA _ (pos1 x hx1) (posN x hx2) (hmod0 x h0) (by rw [hsw]; exact hmodk x hk))
      (fun j hj1 hj2 => by
        rw [hR'.wordA_at (hjaR j hj1 hj2).1 (hjaR j hj1 hj2).2, emul]
        exact hz j hj1 hj2)
      (fun j hj => by
        rw [hR'.wordA_at (by omega) (by rw [hspR]; have := Nat.mul_le_mul_right a hj; nlinarith)]
        rw [show (g : ℤ) * ((j * a + k : ℕ) : ℤ) =
          (j : ℤ) * ((a * g : ℕ) : ℤ) + ((k * g : ℕ) : ℤ) by push_cast; ring]
        exact ho j hj)
    refine ⟨κ, h1, h2, h3, fun hl => ?_⟩
    exfalso
    have hE : IsLine κ.ω.E := hl
    have := (abs_offset_of_line h1.2.2.2 hE).2.1
    unfold MarkedInner.IsOrdinary AttachCase.IsMixed at this
    rw [h4] at this
    exact this (Or.inr rfl)

/-- **The sample of any chart**, of period `a g`, `a ≥ 2`: a chart of the selected ribbon of
period `a`; for a positive mark, a line inner forces the ribbon to be a line. -/
theorem any_sample {S R : Diagram} {g a : ℕ} (hg : 0 < g) (ha : 2 ≤ a) (hR : Samples S R g)
    (hRI : interior R = ∅) (hP : HasP S g 0) {ψ : Chart} (hψ : ψ.IsProperLegal)
    (hψS : ψ.IsChartOf S) (hpz : ψ.ω.period = ((a * g : ℕ) : ℤ)) :
    ∃ κ : Chart, κ.IsProperLegal ∧ κ.IsChartOf R ∧ κ.period = (a : ℤ) ∧
      (ψ.ω.W.Nonempty → LineInner κ.ω → IsLine R) := by
  have hS : IsConnectedSkew S := hP.1
  by_cases hW : ψ.ω.W.Nonempty
  · have hcases : (ψ.ω.case = .a ∨ ψ.ω.case = .d) ∨ (ψ.ω.case = .b ∨ ψ.ω.case = .c) := by
      rcases ψ.ω.case with _ | _ | _ | _ <;> simp
    rcases hcases with had | hbc
    · obtain ⟨κ, h1, h2, h3, h4⟩ := pos_sample hg ha hR hRI hP hψ hψS hW had hpz
      exact ⟨κ, h1, h2, h3, fun _ hl => Or.inl (h4 hl)⟩
    · obtain ⟨hψa, hψaS⟩ := chart_anti hψ hW hψS
      have hRa := hR.anti hS hg
      have hRaI : interior (antitranspose R) = ∅ :=
        (interior_antitranspose_eq_empty hR.conn.1).2 hRI
      obtain ⟨κ', h1, h2, h3, h4⟩ := pos_sample hg ha hRa hRaI (hasP_antitranspose hP) hψa hψaS
        (hW.image _) (by
          change ψ.ω.case.anti = .a ∨ ψ.ω.case.anti = .d
          rcases hbc with h | h <;> rw [h] <;> simp [AttachCase.anti])
        (by change ψ.ω.anti.period = _; rw [period_anti]; exact hpz)
      obtain ⟨κ, k1, k2, k3, -, k5⟩ := exists_chart_anti h1 h2
      rw [antitranspose_antitranspose] at k2
      refine ⟨κ, k1, k2, by rw [k3, h3], fun _ hl => ?_⟩
      have hr := h4 (k5 hl)
      right
      have := isColumnDiagram_antitranspose hr
      rwa [antitranspose_antitranspose] at this
  · -- an empty mark
    have he : ψ.ω.IsLegalEmpty := ⟨hψ.2.2.2, Finset.not_nonempty_iff_eq_empty.mp hW⟩
    have hY : IsConnectedSkew ψ.parent := connected_of_chart_parent hψ
    obtain ⟨t0, ht0⟩ := hψS
    have hR' : Samples ψ.parent R g := hR.of_translate hg hY ht0
    have hD := hψ.1
    have hM : 2 ≤ span ψ.D := two_le_span_of_two_le_card hD hψ.2.1
    have hpn : ψ.ω.period.toNat = a * g := by rw [hpz, Int.toNat_natCast]
    have hspN : span ψ.parent = span ψ.D * (a * g) := by
      rw [← hpn]; exact span_compose_empty he hD
    have hspR : span R = span ψ.D * a := by
      have h1 := hR'.span_eq
      rw [hspN, show span ψ.D * (a * g) = g * (span ψ.D * a) by ring] at h1
      exact (Nat.eq_of_mul_eq_mul_left hg h1).symm
    obtain ⟨κ, h1, h2, h3⟩ := ribbon_chart_empty hR'.conn hRI (B := a) (M := span ψ.D) hM ha hspR
      (fun j hj1 hj2 h0 => by
        have hjR : j < span R := by omega
        rw [hR'.wordA_at (by omega) hj2, hR'.wordA_at hj1 hjR]
        have hgj : g * j % (a * g) ≠ 0 := by
          rw [show a * g = g * a by ring, Nat.mul_mod_mul_left]
          exact mul_ne_zero (by omega) h0
        have hgj' : g * (j + a) % (a * g) = g * j % (a * g) := by
          rw [show g * (j + a) = g * j + 1 * (a * g) by ring, Nat.add_mul_mod_self_right]
        have hlt : g * (j + a) < span ψ.parent := by
          rw [hspN, show span ψ.D * (a * g) = g * (span ψ.D * a) by ring, ← hspR]
          exact Nat.mul_lt_mul_of_pos_left hj2 hg
        have e1 := wordA_compose_empty_off he hD (x := g * (j + a)) (by nlinarith) hlt
          (by rw [hpn, hgj']; exact hgj)
        have e2 := wordA_compose_empty_off he hD (x := g * j) (by nlinarith)
          (by have : g * j < g * (j + a) := Nat.mul_lt_mul_of_pos_left (by omega) hg
              change g * j < span ψ.parent; omega)
          (by rw [hpn]; exact hgj)
        rw [hpn, hgj'] at e1
        rw [hpn] at e2
        push_cast at e1 e2 ⊢
        change wordA ψ.parent _ = _ at e1
        change wordA ψ.parent _ = _ at e2
        rw [e1, e2])
    exact ⟨κ, h1, h2, h3, fun h => absurd h hW⟩

/-- The grid of a parent is absent when its selected ribbon is a row. -/
theorem grid_absent_of_row {S R : Diagram} {g : ℕ} (hg : 0 < g) (hR : Samples S R g)
    (hr : IsRowDiagram R) :
    ∀ j : ℕ, 1 ≤ j → j * g < span S →
      wordA S ((j * g : ℕ) : ℤ) = 0 ∧ wordB S ((j * g : ℕ) : ℤ) = 0 := by
  intro j h1 h2
  have hjR : j < span R := by
    rw [hR.span_eq, Nat.mul_comm] at h2
    exact Nat.lt_of_mul_lt_mul_left h2
  rw [Nat.mul_comm, hR.wordA_eq j h1 hjR, hR.wordB_eq j h1 hjR]
  exact words_row hR.conn hr (by exact_mod_cast h1) (by exact_mod_cast hjR)

/-- The absence of every grid bit. -/
def NoGrid (S : Diagram) (g : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j * g < span S →
    wordA S ((j * g : ℕ) : ℤ) = 0 ∧ wordB S ((j * g : ℕ) : ℤ) = 0

/-- **The grid is uniformly absent**, in the frame of the parents or of their antitransposes.
Two Schur-equal parents with `𝒫(g, 0)` carry charts of coprime periods `a g`, `b g`, the first
with a positive mark. -/
theorem grid_uniform (hRC : RibbonClassification) {S₁ S₂ : Diagram} {g a b : ℕ} (hg : 0 < g)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : Nat.Coprime a b) (hs : cellSchur S₁ = cellSchur S₂)
    (hP₁ : HasP S₁ g 0) (hP₂ : HasP S₂ g 0) {ψ₁ ψ₂ : Chart} (h₁ : ψ₁.IsProperLegal)
    (c₁ : ψ₁.IsChartOf S₁) (hW : ψ₁.ω.W.Nonempty) (hp₁ : ψ₁.ω.period = ((a * g : ℕ) : ℤ))
    (h₂ : ψ₂.IsProperLegal) (c₂ : ψ₂.IsChartOf S₂) (hp₂ : ψ₂.ω.period = ((b * g : ℕ) : ℤ)) :
    (NoGrid S₁ g ∧ NoGrid S₂ g) ∨ (NoGrid (antitranspose S₁) g ∧ NoGrid (antitranspose S₂) g) := by
  have hS₁ := hP₁.1
  have hS₂ := hP₂.1
  have hF₁ := GridFlat.of_hasPHeights hP₁.hasPHeights hg
  have hF₂ := GridFlat.of_hasPHeights hP₂.hasPHeights hg
  have hR₁ := samples_sampleOf hS₁ hF₁
  have hR₂ := samples_sampleOf hS₂ hF₂
  have hI₁ := (sample_ribbon hP₁.hasPHeights hg).1
  have hI₂ := (sample_ribbon hP₂.hasPHeights hg).1
  have hsR := samples_schur_eq hS₁ hS₂ hg hF₁ hF₂ hR₁ hR₂ hs
  obtain ⟨κ₁, k₁, d₁, e₁, l₁⟩ := any_sample hg ha hR₁ hI₁ hP₁ h₁ c₁ hp₁
  obtain ⟨κ₂, k₂, d₂, e₂, -⟩ := any_sample hg hb hR₂ hI₂ hP₂ h₂ c₂ hp₂
  have hax := coprime_charts_axis hRC hR₁.conn hI₁ hR₂.conn hsR k₁ k₂ d₁ d₂
    (by rw [e₁, e₂]; simpa using hab)
  have hl := l₁ hW hax.lineInner_left
  obtain ⟨t, ht⟩ := eq_translate_of_cellSchur_eq_of_isLine hR₁.conn hl hR₂.conn.1 hsR.symm
  rcases hl with hr | hc
  · left
    have hr₂ : IsRowDiagram (sampleOf S₂ g) := by rw [ht]; exact isRowDiagram_translate t hr
    exact ⟨grid_absent_of_row hg hR₁ hr, grid_absent_of_row hg hR₂ hr₂⟩
  · right
    have hc₂ : IsColumnDiagram (sampleOf S₂ g) := by
      obtain ⟨c, hc'⟩ := hc
      refine ⟨c + t.2, fun x hx => ?_⟩
      rw [ht] at hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have := hc' y hy
      simp only [Prod.snd_add]; omega
    exact ⟨grid_absent_of_row hg (hR₁.anti hS₁ hg) (isRowDiagram_antitranspose hc),
      grid_absent_of_row hg (hR₂.anti hS₂ hg) (isRowDiagram_antitranspose hc₂)⟩

end SkewRibbonPeriod
