-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/ZeroRemainderClocks.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/ZeroRemainderClocks.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/ZeroRemainderClocks.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.ZeroRemainderPhases
import SkewRibbonPeriod.Empty.ZeroRemainderHeights
import SkewRibbonPeriod.Reduction.CounterpartCorner
import SkewRibbonPeriod.Response.Producers.OrdBitsChart
import SkewRibbonPeriod.Response.Producers.MixBitsChart

/-!
# The ordinary clocks of the absent-grid frame

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, proof of `prop:zero-remainder`): "Thus that outer is a row.  Its actual singleton
pins force `t = 0, s = w` … The actual attachment bits at `w, p` make positive charts ordinary,
with the corresponding same-axis selector; a mixed attachment is incompatible.  In the absent-grid
frame, both genuine ordinary clocks are `N - p, N - q`."

`clock_of_grid`: a parent `X` with `𝒫(g, 0)` and no grid bits, carrying a proper legal chart of
period `π = a g`, satisfies `𝔇_π(N - π) s_X = 0`.

* An empty mark: the grid bits at `j π` are the bits of the outer, so the outer is a row, the
  read-outer function is `h_J` and the offset is zero (`line_chart_clock`).
* A positive mark: the low corner of `𝒫(g, 0)` makes the outer a row (`wide_outer_row`), since
  `g` divides the width.  In case (a) the phases are `t = 0`, `s = w`
  (`OrdBits.confine_row_zero`), so the offset is `w` and `π (J - 1) + w = N - π`.  In cases (b)
  and (c) the antitransposed mark is (a) or (d) on a row outer, whose interface bit `0` at `π` is a
  grid bit `1` of `X`; in case (d) the bit `1` of the mixed interface at `π + w` is a grid bit.
  Both contradict the absent grid.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner Response SkewMarkedFactor

theorem HasP.translate_of' {S : Diagram} {D v : ℕ} (h : HasP S D v) (t : ℤ × ℤ) :
    HasP (SkewGluing.translate t S) D v :=
  (h.hasPHeights.translate_of t).hasP

/-- A connected diagram whose interior bits all vanish is a row. -/
theorem isRowDiagram_of_words_zero {D : Diagram} (hD : IsConnectedSkew D)
    (h0 : ∀ k : ℕ, 1 ≤ k → k < span D → wordA D k = 0 ∧ wordB D k = 0) : IsRowDiagram D := by
  have hN : 0 < span D := by have := span_pos hD; omega
  have hbd : IsBitData (span D) (fun _ => 0) (fun _ => 0) :=
    ⟨hN, fun _ _ _ => ⟨Or.inl rfl, Or.inl rfl⟩, fun k _ => by unfold heightWord; simp,
      by unfold heightWord; simp⟩
  have hR := isConnectedSkew_fromBits hbd
  obtain ⟨v, hv⟩ := eq_translate_of_bits hR hD (span_fromBits hbd)
    (fun k h1 h2 => by
      rw [bitA_fromBits hbd h1 (by rw [span_fromBits hbd] at h2; exact h2)]
      have := (h0 k h1 (by rw [span_fromBits hbd] at h2; exact h2)).1
      unfold wordA at this; rw [this])
    (fun k h1 h2 => by
      rw [bitB_fromBits hbd h1 (by rw [span_fromBits hbd] at h2; exact h2)]
      have := (h0 k h1 (by rw [span_fromBits hbd] at h2; exact h2)).2
      unfold wordB at this; rw [this])
  rw [hv]
  exact isRowDiagram_translate v (isRowDiagram_fromBits_zero fun _ _ _ => ⟨rfl, rfl⟩)

/-- **The clock of a chart in the absent-grid frame**, on the composite itself. -/
theorem clock_of_grid_parent {ψ : Chart} (hψ : ψ.IsProperLegal) {g a : ℕ} (hg : 0 < g)
    (hpa : ψ.period = ((a * g : ℕ) : ℤ)) (hP : HasP ψ.parent g 0)
    (hgrid : ∀ j : ℕ, 1 ≤ j → j * g < span ψ.parent →
      wordA ψ.parent ((j * g : ℕ) : ℤ) = 0 ∧ wordB ψ.parent ((j * g : ℕ) : ℤ) = 0) :
    Response.clockDer (a * g) ((((span ψ.parent : ℤ) - ((a * g : ℕ) : ℤ)) : ℤ) : ℚ)
      (cellSchur ψ.parent) = 0 := by
  obtain ⟨hD, hDc, hEc, hω⟩ := hψ
  have hY : IsConnectedSkew ψ.parent := hω.isConnectedSkew_compose hD
  have hp0 : 0 < ψ.ω.period := hω.period_pos
  have hpz : ψ.ω.period = ((a * g : ℕ) : ℤ) := hpa
  have hpn : ψ.ω.period.toNat = a * g := by rw [hpz, Int.toNat_natCast]
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h, zero_mul] at hpz; omega
    · exact h
  have hsp := span_compose hD hω
  change ((span ψ.parent : ℕ) : ℤ) = _ at hsp
  have hJ : 1 ≤ ψ.D.card := Finset.card_pos.mpr hD.2.1
  have hM : 2 ≤ span ψ.D := two_le_span_of_two_le_card hD hDc
  -- `g` divides the span
  have hgN : (span ψ.parent : ℤ) = ((span ψ.parent / g : ℕ) : ℤ) * g := by
    have := hP.2.2.1; rw [add_zero] at this; exact_mod_cast this
  by_cases hW : ψ.ω.W = ∅
  · -- the empty mark: the outer is a row
    have he : ψ.ω.IsLegalEmpty := ⟨hω, hW⟩
    have hw0 : ψ.ω.width = 0 := by simp [width, span, contents, hW]
    have hDr : IsRowDiagram ψ.D := by
      refine isRowDiagram_of_words_zero hD fun k h1 h2 => ?_
      have hk := word_compose_empty_join he hD h1 h2
      rw [hpn] at hk
      have hlt : k * (a * g) < span ψ.parent := by
        have : (span ψ.parent : ℤ) = (span ψ.D : ℤ) * (a * g : ℕ) := by
          rw [hsp, hw0, hpz]; push_cast; ring
        have h3 : k * (a * g) < span ψ.D * (a * g) :=
          Nat.mul_lt_mul_of_pos_right h2 (Nat.mul_pos ha hg)
        have : span ψ.parent = span ψ.D * (a * g) := by exact_mod_cast this
        omega
      obtain ⟨g1, g2⟩ := hgrid (k * a) (by nlinarith) (by rw [Nat.mul_assoc]; exact hlt)
      rw [Nat.mul_assoc] at g1 g2
      exact ⟨hk.1 ▸ g1, hk.2 ▸ g2⟩
    have hcl := (line_chart_clock hω (by
      unfold MarkedInner.IsOrdinary AttachCase.IsMixed; rw [he.case_a]; simp) hD hJ).1 (by
      unfold readoutOuter; rw [if_neg (by rw [he.case_a]; simp)]
      exact cellSchur_row hD hDr)
    have hθ : readoutOffset ψ.ω = 0 := by
      unfold readoutOffset; rw [if_neg (by rw [he.case_a]; simp)]; exact ordTheta_eq_zero_empty he
    rw [hpn, hθ] at hcl
    change Response.clockDer _ _ (cellSchur (ψ.ω.compose ψ.D)) = 0
    convert hcl using 2
    rw [hsp, hw0, hpz, card_eq_span_of_line (Or.inl hDr)]
    push_cast; ring
  · -- a positive mark: the outer is a row
    have hWn : ψ.ω.W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hW
    have hl : ψ.ω.IsLegalNonempty := ⟨hω, hWn⟩
    have hwpos := hl.width_pos
    have hgw : g ≤ ψ.ω.width := by
      have hdv : (g : ℤ) ∣ (ψ.ω.width : ℤ) := by
        have e : (ψ.ω.width : ℤ) = (span ψ.parent : ℤ) - span ψ.D * ψ.ω.period := by
          rw [hsp]; ring
        rw [e, hpz]
        refine dvd_sub ⟨_, by rw [hgN]; ring⟩ ⟨span ψ.D * a, by push_cast; ring⟩
      have : (g : ℤ) ≤ ψ.ω.width := Int.le_of_dvd (by
        change (0 : ℤ) < ψ.ω.widthZ; omega) hdv
      exact_mod_cast this
    have hlow : LowCorner (ψ.ω.compose ψ.D) g := lowCorner_of_hasPHeights hP.hasPHeights hg
    obtain ⟨-, hDr⟩ := wide_outer_row hl hD hDc hgw hlow
    obtain ⟨s, t, hph⟩ := hl.exists_phases
    have hspD : ψ.D.card = span ψ.D := card_eq_span_of_line (Or.inl hDr)
    -- the grid bit at a position `j π + r`, `r` a multiple of `g`
    have gridAt : ∀ (j : ℕ) (r : ℤ), 1 ≤ j → 0 ≤ r → (g : ℤ) ∣ r →
        (j : ℤ) * ψ.ω.period + r < span ψ.parent →
        wordA ψ.parent ((j : ℤ) * ψ.ω.period + r) = 0 ∧
          wordB ψ.parent ((j : ℤ) * ψ.ω.period + r) = 0 := by
      intro j r hj hr hdr hlt
      obtain ⟨m, hm⟩ := hdr
      obtain ⟨mn, rfl⟩ : ∃ mn : ℕ, m = mn := ⟨m.toNat, by
        have : (0 : ℤ) < g := by exact_mod_cast hg
        have : 0 ≤ m := by nlinarith
        omega⟩
      have e : (j : ℤ) * ψ.ω.period + r = (((j * a + mn) * g : ℕ) : ℤ) := by
        rw [hpz, hm]; push_cast; ring
      rw [e] at hlt ⊢
      exact hgrid (j * a + mn) (by nlinarith) (by exact_mod_cast hlt)
    rcases hc : ψ.ω.case with _ | _ | _ | _
    · -- case (a)
      have hB := ordBits_of_chart hl hD hc hph hM (ea := 0) (eb := 0) (Or.inl ⟨hDr, rfl, rfl⟩)
      rw [hpz] at hB
      obtain ⟨ht0, hsw⟩ := hB.confine_row_zero hP (show ((a * g : ℕ) : ℤ) = (a : ℤ) * g by
        push_cast; ring) rfl rfl
      have hcl := (line_chart_clock hω (by
        unfold MarkedInner.IsOrdinary AttachCase.IsMixed; rw [hc]; simp) hD hJ).1 (by
        unfold readoutOuter; rw [if_neg (by rw [hc]; simp)]
        exact cellSchur_row hD hDr)
      have hwz : ψ.ω.widthZ = (ψ.ω.width : ℤ) := rfl
      rw [readoutOffset_case_a hl hc hph, ht0, hsw, hwz, hpn] at hcl
      change Response.clockDer _ _ (cellSchur (ψ.ω.compose ψ.D)) = 0
      convert hcl using 2
      rw [hsp, hpz, hspD]; push_cast; ring
    · -- case (b): the antitransposed mark is (a)
      exfalso
      have hla := hl.anti
      have hca : ψ.ω.anti.case = .a := by rw [anti_case, hc]; rfl
      have hpa' := hl.isPhases_anti hph
      have hpar : antitranspose ψ.parent = ψ.ω.anti.compose ψ.D :=
        antitranspose_compose_of_isLegal hω hD
      have hB := ordBits_of_chart hla hD hca hpa' hM (ea := 0) (eb := 0) (Or.inl ⟨hDr, rfl, rfl⟩)
      rw [← hpar, period_anti, hpz] at hB
      have hPa : HasP (antitranspose ψ.parent) g 0 := hasP_antitranspose hP
      obtain ⟨ht0, -⟩ := hB.confine_row_zero hPa (show ((a * g : ℕ) : ℤ) = (a : ℤ) * g by
        push_cast; ring) rfl rfl
      have h1 := hB.intA 1 le_rfl (by have := hB.M_two; omega)
      rw [ht0, add_zero, one_mul] at h1
      have hlt : ((a * g : ℕ) : ℤ) < span ψ.parent := by
        rw [hsp, hpz]; have : (2 : ℤ) ≤ span ψ.D := by exact_mod_cast hM
        have : (0 : ℤ) < ((a * g : ℕ) : ℤ) := by positivity
        nlinarith
      rw [wordA_antitranspose hY (by have : 0 < a * g := Nat.mul_pos ha hg; omega) hlt] at h1
      have := gridAt 1 0 le_rfl le_rfl (dvd_zero _) (by rw [hpz]; simpa using hlt)
      rw [hpz] at this
      simp only [Nat.cast_one, one_mul, add_zero] at this
      omega
    · -- case (c): the antitransposed mark is (d)
      exfalso
      have hla := hl.anti
      have hcd : ψ.ω.anti.case = .d := by rw [anti_case, hc]; rfl
      have hpa' := hl.isPhases_anti hph
      have hpar : antitranspose ψ.parent = ψ.ω.anti.compose ψ.D :=
        antitranspose_compose_of_isLegal hω hD
      have hB := mixBits_of_chart hla hD hcd hpa' hM (e := 0) (Or.inl ⟨hDr, rfl⟩)
      rw [← hpar, period_anti, hpz] at hB
      have hPa : HasP (antitranspose ψ.parent) g 0 := hasP_antitranspose hP
      obtain ⟨ht0, -⟩ := hB.confine_row_zero hPa (show ((a * g : ℕ) : ℤ) = (a : ℤ) * g by
        push_cast; ring) rfl
      have h1 := hB.intAt 1 le_rfl (by have := hB.M_two; omega)
      rw [ht0, add_zero, one_mul] at h1
      have hlt : ((a * g : ℕ) : ℤ) < span ψ.parent := by
        rw [hsp, hpz]; have : (2 : ℤ) ≤ span ψ.D := by exact_mod_cast hM
        have : (0 : ℤ) < ((a * g : ℕ) : ℤ) := by positivity
        nlinarith
      rw [wordA_antitranspose hY (by have : 0 < a * g := Nat.mul_pos ha hg; omega) hlt] at h1
      have := gridAt 1 0 le_rfl le_rfl (dvd_zero _) (by rw [hpz]; simpa using hlt)
      rw [hpz] at this
      simp only [Nat.cast_one, one_mul, add_zero] at this
      omega
    · -- case (d): the interface bit `1` at `π + w`
      exfalso
      have hB := mixBits_of_chart hl hD hc hph hM (e := 0) (Or.inl ⟨hDr, rfl⟩)
      rw [hpz] at hB
      obtain ⟨-, hsw⟩ := hB.confine_row_zero hP (show ((a * g : ℕ) : ℤ) = (a : ℤ) * g by
        push_cast; ring) rfl
      have h1 := hB.intAs 1 le_rfl (by have := hB.M_two; omega)
      rw [hsw, one_mul] at h1
      have hdw : (g : ℤ) ∣ ψ.ω.widthZ := by
        have e : ψ.ω.widthZ = (span ψ.parent : ℤ) - span ψ.D * ψ.ω.period := by
          rw [hsp]; change (ψ.ω.width : ℤ) = _; ring
        rw [e, hpz]
        exact dvd_sub ⟨_, by rw [hgN]; ring⟩ ⟨span ψ.D * a, by push_cast; ring⟩
      have hlt : ψ.ω.period + ψ.ω.widthZ < span ψ.parent := by
        rw [hsp]; have : (2 : ℤ) ≤ span ψ.D := by exact_mod_cast hM
        have : 0 < ψ.ω.period := hp0
        change ψ.ω.period + ψ.ω.widthZ < (span ψ.D : ℤ) * ψ.ω.period + ψ.ω.widthZ
        nlinarith
      have h2 := (gridAt 1 ψ.ω.widthZ le_rfl (by have := hwpos; omega) hdw
        (by simpa using hlt)).1
      simp only [Nat.cast_one, one_mul] at h2
      rw [hpz] at h2
      have h1' : wordA ψ.parent (((a * g : ℕ) : ℤ) + ψ.ω.widthZ) = 1 - 0 := h1
      rw [h2] at h1'
      norm_num at h1'

/-- **The clock of a chart in the absent-grid frame.** -/
theorem clock_of_grid {X : Diagram} {ψ : Chart} (hψ : ψ.IsProperLegal) (hX : ψ.IsChartOf X)
    {g a : ℕ} (hg : 0 < g) (hpa : ψ.period = ((a * g : ℕ) : ℤ)) (hP : HasP X g 0)
    (hgrid : ∀ j : ℕ, 1 ≤ j → j * g < span X →
      wordA X ((j * g : ℕ) : ℤ) = 0 ∧ wordB X ((j * g : ℕ) : ℤ) = 0) :
    Response.clockDer (a * g) ((((span X : ℤ) - ((a * g : ℕ) : ℤ)) : ℤ) : ℚ) (cellSchur X) = 0 := by
  obtain ⟨t, rfl⟩ := hX
  have hY := connected_of_chart_parent hψ
  have hP' : HasP ψ.parent g 0 := by
    have := hP.translate_of' (-t)
    rwa [SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero] at this
  rw [span_translate, cellSchur_translate]
  refine clock_of_grid_parent hψ hg hpa hP' fun j h1 h2 => ?_
  have hj : (1 : ℤ) ≤ ((j * g : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos h1 hg
  have hj2 : ((j * g : ℕ) : ℤ) < span ψ.parent := by exact_mod_cast h2
  obtain ⟨a1, b1⟩ := hgrid j h1 (by rw [span_translate]; exact h2)
  rw [wordA_translate hY t hj hj2] at a1
  rw [wordB_translate hY t hj hj2] at b1
  exact ⟨a1, b1⟩

end SkewRibbonPeriod
