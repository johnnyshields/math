-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PaperTransportWindows.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PaperTransportWindows.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PaperTransportWindows.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PaperFiberWindows
import SkewRibbonPeriod.Aligned.LiftSection.PaperParentWindow
import SkewRibbonPeriod.Aligned.LiftSection.PaperWindowProfile
import SkewRibbonPeriod.Aligned.LiftSection.SourceLists
import SkewRibbonPeriod.Aligned.AlignedClosing
import SkewRibbonPeriod.StrictArea
import SkewRibbonPeriod.Aligned.CornerBridge
import CornerGluing.ChildDescent

/-!
# The end windows of the source against a transport of the fine inner

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): "the first
and last `q` windows of the original `E` are the complete windows of one permitted transport of the
original marked `U`".

The proof follows the paper's component argument.  The lower window of the whole parent `F` is that
of the first occurrence of the high prime `s_{Z ∘_η U}` (`paper_window_profile`).  That occurrence
is a connected diagram of area below `n` whose function is `s_{Z ∘_η U}`, so by the original fine
minimum it lies in the fine fiber and its windows are those of `η.E` or of its half-turn
(`paper_fiber_windows`).  The windows of `E` are those of `F` (`paper_parent_window`).

`PaperEndWindowsT` is the statement of `EndWindowListsT`
(`TransportAssemble.lean`) restated here, because `TransportAssemble` and the window chain cannot
be imported together (both declare `SkewRibbonPeriod.sum_cols`); the two are definitionally equal.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor

/-- **The end windows against a transport of the fine inner** (the statement of
`EndWindowListsT`). -/
def PaperEndWindowsT : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ χ' : Chart) (k b u : ℕ) (P L : Lambda) (R : ℕ+),
    AlignedSetting n F H χ' → FullImageHyp F H χ χ' k b u → (R : ℕ) = k + b →
    FullImageData χ χ' u P L R → ¬ DistinctPhases χ'.ω → NoncellInterior χ' → u = 0 →
    ∃ U : Diagram, IsConnectedSkew U ∧ (span U : ℤ) = χ'.period ∧
      (∀ j : ℕ+, cellSchur ((emptyMarkH U).compose (rowCells 0 ((j : ℕ) : ℤ))) =
        cellSchur (χ'.ω.compose (rowCells 0 ((j : ℕ) : ℤ)))) ∧
      (∀ x ∈ betaX χ.ω.E, 0 < x → x < (χ'.period.toNat : ℤ) → x ∈ betaX U) ∧
      (∀ y ∈ betaY U, y ∈ betaY χ.ω.E)

/-- **`lem:conormal-caps`**: the end windows against a transport of the fine inner. -/
theorem paper_endWindowsT : PaperEndWindowsT := by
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
  have hGc : IsConnectedSkew (χ'.ω.compose χ'.D) := hηl.isConnectedSkew_compose hCc
  have hFC : cellSchur F = cellSchur (χ'.ω.compose χ'.D) := by
    rw [hs, ht', cellSchur_translate]; rfl
  obtain ⟨m, G, hGs, hpairs⟩ := paper_window_profile hηl hq2 hCc hCc2 hFc hFC hZ' hZn
  have hZc : IsConnectedSkew Z := isConnectedSkew_component (CornerGluing.IsSkew.interior hCc.1) hZ'
  have hVc : IsConnectedSkew G.cells := Profile.isConnectedSkew_cells G
  have hVs : cellSchur G.cells = cellSchur (χ'.ω.compose Z) := by
    rw [cellSchur_of_isConnectedSkew hVc, cellProfile_cells]; exact hGs
  have hZcard : (χ'.ω.compose Z).card < (χ'.ω.compose χ'.D).card :=
    by
      have := (toCornerMark_isLegal hηl).child_card_descent hCc hCc2 hZ'
      rwa [toCornerMark_compose, toCornerMark_compose] at this
  have hHcard : F.card = (χ'.ω.compose χ'.D).card :=
    card_eq_of_cellSchur_eq hGc hFc.1 hFC
  have hVcard : G.cells.card = (χ'.ω.compose Z).card :=
    card_eq_of_cellSchur_eq (hηl.isConnectedSkew_compose hZc) hVc.1 hVs
  have hZ2c : 2 ≤ Z.card := hZn
  obtain ⟨U, hU, hUs, hUrow, hUX, hUY⟩ := paper_fiber_windows hset0 hs hηl hemp hZc hZ2c
    ⟨hVc, hVs⟩ (by omega)
  have hperq : (χ'.period.toNat : ℤ) < χ.ω.period := by
    have e : χ.ω.period = (k : ℤ) * χ'.period := hp
    rw [hqc]
    have : χ'.ω.period = χ'.period := rfl
    nlinarith
  have hpw := paper_parent_window hωl hDc t hperq
  have hspF : ((χ'.period.toNat : ℕ) : ℤ) < span F := by
    have h1 : span F = span (χ.ω.compose χ.D) := by
      rw [ht]; exact span_translate ..
    have hspan := MarkedInner.span_compose hDc hωl
    have hD1 : (1 : ℤ) ≤ span χ.D := by exact_mod_cast span_pos hDc
    have hw0 : (0 : ℤ) ≤ χ.ω.width := by positivity
    rw [h1]
    nlinarith
  have hFt : translate t (χ.ω.compose χ.D) = F := ht.symm
  refine ⟨U, hU, hUs, hUrow, fun x hx h0 hlt => ?_, fun y hy => ?_⟩
  · have hxF : x ∈ betaX F := by
      rw [← hFt]; exact hpw.1 x hx h0 hlt
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hxF
    cases i using Fin.cases with
    | zero =>
      exfalso
      have : (cellProfile F).2.xi 0 = span F := xi_zero_eq_span hFc
      omega
    | succ j =>
      have hb := (cellProfile F).2.zeta_le_xi_succ j
      obtain ⟨j', h1, -, -⟩ := (hpairs x ((cellProfile F).2.zeta j.castSucc)).1
        ⟨j, hi, rfl, by omega⟩
      have hxG : x ∈ betaX G.cells := by
        rw [betaX_cells]; exact Finset.mem_image.2 ⟨j'.succ, Finset.mem_univ _, h1⟩
      exact hUX x hxG h0 (by have e : χ'.period = χ'.ω.period := rfl; omega)
  · have hyG := hUY y hy
    obtain ⟨hy0, hyl⟩ := betaY_bounds hU hy
    rw [hUs] at hyl
    have hyq : y < (χ'.period.toNat : ℤ) := by rw [hqc]; exact hyl
    by_cases hy00 : y = 0
    · rw [hy00]; exact (betaY_iff_word hEc 0).2 (Or.inl rfl)
    · rw [betaY_cells] at hyG
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hyG
      induction i using Fin.lastCases with
      | last => exfalso; exact hy00 (by rw [← hi]; exact G.zeta_last)
      | cast j =>
        obtain ⟨j', -, h2, -⟩ := (hpairs (G.xi j.succ) y).2 ⟨j, rfl, hi, hyq⟩
        have hyF : y ∈ betaY F :=
          Finset.mem_image.2 ⟨j'.castSucc, Finset.mem_univ _, h2⟩
        rw [← hFt] at hyF
        exact hpw.2 y hyF hyq

end SkewRibbonPeriod
