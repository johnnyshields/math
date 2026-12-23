-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/ZeroRemainderFrame.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/ZeroRemainderFrame.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/ZeroRemainderFrame.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.ZeroRemainderGrid
import SkewRibbonPeriod.Reduction.ExitsAll
import SkewRibbonPeriod.Reduction.MixedRegroupWire

/-!
# The frame of the zero-remainder geometry

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, proof of `prop:zero-remainder`) up to "Put `m = N - q`", in three parts.

* `ZeroRemainderHeights`, `zeroRemainderHeights`: both original parents have whole `𝒫(g, 0)`.
  One original chart has a core chart with a line outer: a nondistinct mark over the ribbon outer
  of the source has a row core outer, and a distinct source has a line outer, given in case (i)
  and from `cor:nonline-outer-exit` in case (ii).  Fresh-factor descent of the two cores and
  `lem:propagation` along both factor chains then give `𝒯(g, 0)` on both cores
  (`hasP_both_of_core_line`); `g` divides the span in case (ii) by the span equation of the empty
  side.
* `ZeroRemainderGrid`, `zeroRemainderGrid`: the grid bits are absent on both parents, or on both
  antitransposes (`grid_uniform` at the positive mark).
* `ZeroRemainderClocks`, `zeroRemainderClocks`: in the absent-grid frame, both ordinary clocks
  `N - p`, `N - q` hold (`clock_of_grid`).
* `zeroRemainderFrame`: `ZeroRemainderFrame`, and with it `prop:zero-remainder` in both cases
  (`zeroRemainderOneEmpty`, `zeroRemainderLines`).

Conditional on the cited ribbon classification (the orientation of the selected ribbons) and on
`AlignedReconstruction` (through `cor:nonline-outer-exit`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner Response

/-- The two cases of `prop:zero-remainder`. -/
def ZeroRemainderCase {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') : Prop :=
  (markKind χ.ω = .empty ∧ markKind χ'.ω ≠ .empty ∨
      markKind χ.ω ≠ .empty ∧ markKind χ'.ω = .empty) ∨
    (IsLine χ.D ∧ IsLine χ'.D ∧ Nat.gcd c.p c.q ∣ span F ∧
      (markKind χ.ω ≠ .empty ∨ markKind χ'.ω ≠ .empty))

/-- **Whole `𝒫(g, 0)`** on both original parents. -/
def ZeroRemainderHeights : Prop :=
  ∀ {n F H χ χ'} (c : Comparison n F H χ χ'), ¬ c.q ∣ c.p → ZeroRemainderCase c →
    ∀ A B g : ℕ, c.p = A * g → c.q = B * g → Nat.Coprime A B → 0 < g →
      HasP F g 0 ∧ HasP H g 0

/-- **No grid bits**, on both original parents or on both antitransposes. -/
def ZeroRemainderGrid : Prop :=
  ∀ {n F H χ χ'} (c : Comparison n F H χ χ'), ¬ c.q ∣ c.p → ZeroRemainderCase c →
    ∀ A B g : ℕ, c.p = A * g → c.q = B * g → Nat.Coprime A B → 0 < g →
      HasP F g 0 → HasP H g 0 →
      (NoGrid F g ∧ NoGrid H g) ∨ (NoGrid (antitranspose F) g ∧ NoGrid (antitranspose H) g)

/-- **The two ordinary clocks** of the absent-grid frame. -/
def ZeroRemainderClocks : Prop :=
  ∀ {n F H χ χ'} (_c : Comparison n F H χ χ'), ∀ A B g : ℕ,
    χ.period = ((A * g : ℕ) : ℤ) → χ'.period = ((B * g : ℕ) : ℤ) → 0 < g →
    ∀ S S' : Diagram, (S = F ∧ S' = H ∨ S = antitranspose F ∧ S' = antitranspose H) →
      HasP S g 0 → HasP S' g 0 → NoGrid S g → NoGrid S' g →
      clockDer (A * g) (((span S : ℤ) - (A * g : ℕ) : ℤ) : ℚ) (cellSchur S) = 0 ∧
        clockDer (B * g) (((span S : ℤ) - (B * g : ℕ) : ℤ) : ℚ) (cellSchur S) = 0

theorem period_eq_p {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') :
    χ.period = (c.p : ℤ) := by
  have h1 := c.minH.1.2.2.2.period_pos
  have h2 := c.larger
  change χ.ω.period = ((χ.ω.period.toNat : ℕ) : ℤ)
  change 0 < χ'.ω.period at h1
  change χ'.ω.period < χ.ω.period at h2
  omega

theorem period_eq_q {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') :
    χ'.period = (c.q : ℤ) := by
  have h1 := c.minH.1.2.2.2.period_pos
  change χ'.ω.period = ((χ'.ω.period.toNat : ℕ) : ℤ)
  change 0 < χ'.ω.period at h1
  omega

/-- `A, B ≥ 2` for nondividing periods `A g`, `B g` with `B g < A g`. -/
theorem two_le_of_not_dvd {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ')
    (hnd : ¬ c.q ∣ c.p) {A B g : ℕ} (hpA : c.p = A * g) (hqB : c.q = B * g) (hg : 0 < g) :
    2 ≤ A ∧ 2 ≤ B := by
  have hlt := c.q_lt_p
  have hq := c.q_pos
  have hB : 2 ≤ B := by
    by_contra h
    have : B = 1 := by
      rcases Nat.lt_or_ge B 1 with h0 | h1
      · have : B = 0 := by omega
        rw [this, zero_mul] at hqB; omega
      · omega
    apply hnd
    rw [hqB, hpA, this, one_mul]; exact Dvd.intro_left A rfl
  refine ⟨?_, hB⟩
  by_contra h
  have : A * g ≤ B * g := Nat.mul_le_mul_right g (by omega)
  omega

/-- A positive mark has a nonempty copy. -/
theorem W_nonempty_of_ne_empty {ω : MarkedInner} (hk : markKind ω ≠ .empty) : ω.W.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  apply hk
  unfold markKind
  simp [width, span, contents, h]

/-- `g` divides the span of the parent of an empty chart of period a multiple of `g`. -/
theorem dvd_span_of_empty {χ : Chart} {X : Diagram} (hχ : χ.IsProperLegal) (hX : χ.IsChartOf X)
    (hk : markKind χ.ω = .empty) {g a : ℕ} (hp : χ.period = ((a * g : ℕ) : ℤ)) : g ∣ span X := by
  obtain ⟨t, rfl⟩ := hX
  rw [span_translate]
  have hsp := span_compose hχ.1 hχ.2.2.2
  change ((span χ.parent : ℕ) : ℤ) = _ at hsp
  have hw : χ.ω.width = 0 := by
    have := W_eq_empty_of_markKind_empty hk
    simp [width, span, contents, this]
  have hp' : χ.ω.period = ((a * g : ℕ) : ℤ) := hp
  rw [hw, hp'] at hsp
  refine ⟨span χ.D * a, ?_⟩
  have : ((span χ.parent : ℕ) : ℤ) = ((g * (span χ.D * a) : ℕ) : ℤ) := by
    rw [hsp]; push_cast; ring
  exact_mod_cast this

/-- **Whole `𝒫(g, 0)`.** -/
theorem zeroRemainderHeights (hAR : AlignedReconstruction) : ZeroRemainderHeights := by
  intro n F H χ χ' c hnd hcase A B g hpA hqB hAB hg
  obtain ⟨hA2, hB2⟩ := two_le_of_not_dvd c hnd hpA hqB hg
  have hFc := connected_of_isChartOf c.minF.1 c.minF.2.1
  have hHc := connected_of_isChartOf c.minH.1 c.minH.2.1
  have hp : χ.period = ((A * g : ℕ) : ℤ) := by rw [period_eq_p c, hpA]
  have hq : χ'.period = ((B * g : ℕ) : ℤ) := by rw [period_eq_q c, hqB]
  -- a core chart of the source with a line outer
  have hl : (markKind χ.ω = .distinct ∧ IsLine χ.D) ∨
      (markKind χ.ω ≠ .distinct ∧ interior χ.D = ∅) := by
    by_cases hk : markKind χ.ω = .distinct
    · refine Or.inl ⟨hk, ?_⟩
      rcases hcase with _ | ⟨hD, -⟩
      · by_contra hnl
        exact nonline_outer_exit_any hAR mixedCoreChart regroupMixed c hnd hk hnl
      · exact hD
    · exact Or.inr ⟨hk, c.ribbon⟩
  obtain ⟨ψ, hψ, hψF, hψp, hψl⟩ := exists_core_chart_line c.minF.1 c.minF.2.1 hl
  obtain ⟨ψ', hψ', hψ'H, hψ'p⟩ := exists_core_chart c.minH.1 c.minH.2.1
  -- `g` divides the span
  have hN : g ∣ span F := by
    rcases hcase with (⟨h1, -⟩ | ⟨-, h2⟩) | ⟨-, -, hd, -⟩
    · exact dvd_span_of_empty c.minF.1 c.minF.2.1 h1 hp
    · have := dvd_span_of_empty c.minH.1 c.minH.2.1 h2 hq
      rwa [← span_eq_of_cellSchur_eq hFc hHc c.schur] at this
    · have hgcd : Nat.gcd c.p c.q = g := by
        rw [hpA, hqB, Nat.gcd_mul_right, hAB, one_mul]
      rwa [hgcd] at hd
  exact hasP_both_of_core_line c.joint hFc hHc c.schur c.area hψ hψF hψ' hψ'H hg hA2 hB2 hAB
    (by rw [hψp, hp]) (by rw [hψ'p, hq]) hψl hN

/-- **No grid bits.** -/
theorem zeroRemainderGrid (hRC : RibbonClassification) : ZeroRemainderGrid := by
  intro n F H χ χ' c hnd hcase A B g hpA hqB hAB hg hPF hPH
  obtain ⟨hA2, hB2⟩ := two_le_of_not_dvd c hnd hpA hqB hg
  have hp : χ.ω.period = ((A * g : ℕ) : ℤ) := by rw [← hpA]; exact period_eq_p c
  have hq : χ'.ω.period = ((B * g : ℕ) : ℤ) := by rw [← hqB]; exact period_eq_q c
  have hpos : markKind χ.ω ≠ .empty ∨ markKind χ'.ω ≠ .empty := by
    rcases hcase with (⟨-, h⟩ | ⟨h, -⟩) | ⟨-, -, -, h⟩
    · exact Or.inr h
    · exact Or.inl h
    · exact h
  rcases hpos with h | h
  · exact grid_uniform hRC hg hA2 hB2 hAB c.schur hPF hPH c.minF.1 c.minF.2.1
      (W_nonempty_of_ne_empty h) hp c.minH.1 c.minH.2.1 hq
  · rcases grid_uniform hRC hg hB2 hA2 hAB.symm c.schur.symm hPH hPF c.minH.1 c.minH.2.1
      (W_nonempty_of_ne_empty h) hq c.minF.1 c.minF.2.1 hp with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨b, a⟩
    · exact Or.inr ⟨b, a⟩

/-- **The two ordinary clocks.** -/
theorem zeroRemainderClocks : ZeroRemainderClocks := by
  intro n F H χ χ' c A B g hp hq hg S S' hSS hP hP' hG hG'
  have hFc := connected_of_isChartOf c.minF.1 c.minF.2.1
  have hHc := connected_of_isChartOf c.minH.1 c.minH.2.1
  -- charts of `S` and `S'` of the two periods, and the comparison of `S'` with `S`
  obtain ⟨ρ, ρ', hρ, hρS, hρp, hρ', hρS', hρ'p, hsp, hsch⟩ :
      ∃ ρ ρ' : Chart, ρ.IsProperLegal ∧ ρ.IsChartOf S ∧ ρ.period = χ.period ∧
        ρ'.IsProperLegal ∧ ρ'.IsChartOf S' ∧ ρ'.period = χ'.period ∧
        span S' = span S ∧ cellSchur S' = cellSchur S := by
    have hspH : span H = span F := (span_eq_of_cellSchur_eq hFc hHc c.schur).symm
    rcases hSS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨χ, χ', c.minF.1, c.minF.2.1, rfl, c.minH.1, c.minH.2.1, rfl, hspH, c.schur.symm⟩
    · obtain ⟨ρ, h1, h2, h3, -⟩ := exists_chart_anti c.minF.1 c.minF.2.1
      obtain ⟨ρ', h1', h2', h3', -⟩ := exists_chart_anti c.minH.1 c.minH.2.1
      exact ⟨ρ, ρ', h1, h2, h3, h1', h2', h3', by rw [span_antitranspose, span_antitranspose, hspH],
        by rw [cellSchur_antitranspose, cellSchur_antitranspose, c.schur]⟩
  refine ⟨clock_of_grid hρ hρS hg (by rw [hρp, hp]) hP hG, ?_⟩
  have := clock_of_grid hρ' hρS' hg (by rw [hρ'p, hq]) hP' hG'
  rwa [hsp, hsch] at this

/-- **The frame of `prop:zero-remainder`.** -/
theorem zeroRemainderFrame (hRC : RibbonClassification) (hAR : AlignedReconstruction) :
    ZeroRemainderFrame := by
  intro n F H χ χ' c hnd hcase A B g hpA hqB hAB hg
  obtain ⟨hPF, hPH⟩ := zeroRemainderHeights hAR c hnd hcase A B g hpA hqB hAB hg
  have hp : χ.period = ((A * g : ℕ) : ℤ) := by rw [period_eq_p c, hpA]
  have hq : χ'.period = ((B * g : ℕ) : ℤ) := by rw [period_eq_q c, hqB]
  have build : ∀ S S' : Diagram, (S = F ∧ S' = H ∨ S = antitranspose F ∧ S' = antitranspose H) →
      HasP S g 0 → HasP S' g 0 → NoGrid S g → NoGrid S' g →
      ZeroRemainderFrameAt S A B g (span S / g) := by
    intro S S' hSS hP hP' hG hG'
    obtain ⟨cA, cB⟩ := zeroRemainderClocks c A B g hp hq hg S S' hSS hP hP' hG hG'
    have hspan : span S = span S / g * g := by have := hP.2.2.1; rwa [add_zero] at this
    refine ⟨hP.hasPHeights, hspan, fun j h1 h2 => hG j h1 ?_, cA, cB⟩
    rw [hspan]; exact Nat.mul_lt_mul_of_pos_right h2 hg
  rcases zeroRemainderGrid hRC c hnd hcase A B g hpA hqB hAB hg hPF hPH with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨F, span F / g, Or.inl rfl, build F H (Or.inl ⟨rfl, rfl⟩) hPF hPH a b⟩
  · exact ⟨antitranspose F, span (antitranspose F) / g, Or.inr (Or.inr (Or.inl rfl)),
      build _ _ (Or.inr ⟨rfl, rfl⟩) (hasP_antitranspose hPF) (hasP_antitranspose hPH) a b⟩

/-- **`prop:zero-remainder` (ii).** -/
theorem zeroRemainderOneEmpty (hRC : RibbonClassification) (hAR : AlignedReconstruction) :
    ZeroRemainderOneEmpty :=
  zeroRemainderOneEmpty_of_frame (zeroRemainderFrame hRC hAR)

/-- **`prop:zero-remainder` (i).** -/
theorem zeroRemainderLines (hRC : RibbonClassification) (hAR : AlignedReconstruction) :
    ZeroRemainderLines :=
  zeroRemainderLines_of_frame (zeroRemainderFrame hRC hAR)

end SkewRibbonPeriod
