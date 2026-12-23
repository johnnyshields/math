-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/OrdPinDualRows.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/OrdPinDualRows.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/OrdPinDualRows.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.Transpose
import SkewRibbonRecognition.Cofaces.TwoCopyOrdinary

/-!
# The rows of the antitranspose of an ordinary finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`, `ph:first-response`: for an
ordinary finer `J` of period `r`, width `v` and phases `(s, t)`, the rows of `J†` are
`X† = A ∪ B ∪ {r + t}`, where `A = X† ∩ (0, r)` are the native rows of `J†` and
`B = {r + w : w ∈ A, w ≤ v}` are the shifted marked native rows, the three pieces being pairwise
disjoint.  The row `r + t` replaces the top row `r + v` of `J`.

* `dual_rows_partition`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

theorem dual_rows_partition {μ : MarkedInner} {s t : ℤ} (hμ : μ.IsLegal) (hW : μ.W.Nonempty)
    (hca : μ.case = .a) (hph : μ.IsPhases s t) :
    ∃ A B : Finset ℤ,
      A = (betaX (antitranspose μ.E)).filter (fun x => 0 < x ∧ x < μ.period) ∧
      B = (A.filter fun w => w ≤ (μ.width : ℤ)).image (fun w => μ.period + w) ∧
      Disjoint A B ∧ Disjoint (A ∪ B) {μ.period + t} ∧
      betaX (antitranspose μ.E) = (A ∪ B) ∪ {μ.period + t} := by
  classical
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -, -, -, hXN, hYr, hcopyY, hYt, hYv, -⟩ :=
    ordWords hμ hW hca hph
  have hJ : IsConnectedSkew μ.E := hμ.1.1
  have hD' : IsConnectedSkew (antitranspose μ.E) := isConnectedSkew_antitranspose hJ
  have hspD' : (span (antitranspose μ.E) : ℤ) = μ.period + μ.width := by
    rw [span_antitranspose]; exact hsp
  -- membership in `X†` and in `Y`
  have hY : ∀ y : ℤ, y ∈ betaY μ.E ↔ 0 ≤ y ∧ y < μ.period + μ.width ∧ Yw μ.E y = 1 := fun y => by
    rw [mem_betaY_iff_Yw hJ, hsp]
  have hXd : ∀ x : ℤ, x ∈ betaX (antitranspose μ.E) ↔
      (1 ≤ x ∧ x < μ.period + μ.width ∧ x ∉ betaY μ.E) ∨ x = μ.period + μ.width := by
    intro x
    constructor
    · intro hx
      have hx' := (mem_betaX_iff_Xw hD' x).1 hx
      rw [hspD'] at hx'
      rcases hx'.2.1.lt_or_eq with hlt | heq
      · exact Or.inl ⟨hx'.1, hlt, (betaX_antitranspose_iff hJ hx'.1 (by rw [hsp]; exact hlt)).1 hx⟩
      · exact Or.inr heq
    · rintro (⟨h1, h2, h3⟩ | rfl)
      · exact (betaX_antitranspose_iff hJ h1 (by rw [hsp]; exact h2)).2 h3
      · exact (mem_betaX_iff_Xw hD' _).2 ⟨by omega, by rw [hspD'], by
          rw [show μ.period + (μ.width : ℤ) = (span (antitranspose μ.E) : ℤ) by rw [hspD']]
          exact Xw_span (by omega)⟩
  obtain ⟨A, hA⟩ : ∃ A : Finset ℤ, A = (betaX (antitranspose μ.E)).filter
      (fun x => 0 < x ∧ x < μ.period) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset ℤ, B = (A.filter fun w => w ≤ (μ.width : ℤ)).image
      (fun w => μ.period + w) := ⟨_, rfl⟩
  have hAm : ∀ x, x ∈ A ↔ x ∈ betaX (antitranspose μ.E) ∧ 0 < x ∧ x < μ.period := fun x => by
    rw [hA, Finset.mem_filter]
  have hBm : ∀ x, x ∈ B ↔ ∃ w, (w ∈ A ∧ w ≤ (μ.width : ℤ)) ∧ μ.period + w = x := fun x => by
    rw [hB, Finset.mem_image]
    simp only [Finset.mem_filter]
  have htY : (t : ℤ) ∈ betaY μ.E := (hY t).2 ⟨ht0, by omega, hYt⟩
  have hvY : (μ.width : ℤ) ∉ betaY μ.E := fun h => by
    have := ((hY _).1 h).2.2; omega
  have hnotY : ∀ y : ℤ, 0 ≤ y → y < μ.period + μ.width → y ∉ betaY μ.E → Yw μ.E y ≠ 1 :=
    fun y h0 h1 h2 h3 => h2 ((hY y).2 ⟨h0, h1, h3⟩)
  have hinY : ∀ y : ℤ, 0 ≤ y → y < μ.period + μ.width → Yw μ.E y ≠ 1 → y ∉ betaY μ.E :=
    fun y h0 h1 h2 h3 => h2 ((hY y).1 h3).2.2
  refine ⟨A, B, hA, hB, ?_, ?_, ?_⟩
  · refine Finset.disjoint_left.2 fun x hxA hxB => ?_
    obtain ⟨w, ⟨hwA, -⟩, rfl⟩ := (hBm x).1 hxB
    have := ((hAm _).1 hxA).2.2
    have := ((hAm w).1 hwA).2.1
    omega
  · refine Finset.disjoint_left.2 fun x hx hxs => ?_
    rw [Finset.mem_singleton] at hxs
    subst hxs
    rcases Finset.mem_union.1 hx with hxA | hxB
    · have := ((hAm _).1 hxA).2.2; omega
    · obtain ⟨w, ⟨hwA, -⟩, hw⟩ := (hBm _).1 hxB
      have hwt : w = t := by omega
      subst hwt
      have hwX := ((hAm w).1 hwA).1
      rcases (hXd w).1 hwX with ⟨-, -, hwn⟩ | hN
      · exact hwn htY
      · omega
  · ext x
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_singleton, hXd]
    constructor
    · rintro (⟨h1, h2, h3⟩ | rfl)
      · rcases lt_trichotomy x μ.period with hlt | heq | hgt
        · exact Or.inl (Or.inl ((hAm x).2 ⟨(hXd x).2 (Or.inl ⟨h1, h2, h3⟩), by omega, hlt⟩))
        · subst heq
          have ht00 : t = 0 := by
            by_contra hne
            have hr0 : (0 : ℤ) < t := by omega
            have := hYr
            rw [if_pos hr0] at this
            exact h3 ((hY _).2 ⟨by omega, by omega, this⟩)
          exact Or.inr (by omega)
        · by_cases hb : x - μ.period = t
          · exact Or.inr (by omega)
          · refine Or.inl (Or.inr ((hBm x).2 ⟨x - μ.period, ⟨(hAm _).2 ⟨?_, by omega, by omega⟩,
              by omega⟩, by ring⟩))
            have hc := hcopyY (x - μ.period) (by omega) (by omega)
            rw [if_neg hb, show μ.period + (x - μ.period) = x by ring] at hc
            have hx1 : Yw μ.E x ≠ 1 := hnotY x (by omega) h2 h3
            have hb1 : Yw μ.E (x - μ.period) ≠ 1 := by omega
            exact (hXd _).2 (Or.inl ⟨by omega, by omega,
              hinY _ (by omega) (by omega) hb1⟩)
      · refine Or.inl (Or.inr ((hBm _).2 ⟨μ.width, ⟨(hAm _).2 ⟨?_, by omega, hvr⟩, le_rfl⟩, rfl⟩))
        exact (hXd _).2 (Or.inl ⟨by omega, by omega, hvY⟩)
    · rintro ((hxA | hxB) | rfl)
      · have h := (hAm x).1 hxA
        rcases (hXd x).1 h.1 with hh | hN
        · exact Or.inl hh
        · omega
      · obtain ⟨w, ⟨hwA, hwv⟩, rfl⟩ := (hBm x).1 hxB
        have h := (hAm w).1 hwA
        rcases (hXd w).1 h.1 with ⟨hw1, hw2, hw3⟩ | hN
        · rcases hwv.lt_or_eq with hlt | heq
          · have hwt : w ≠ t := fun e => hw3 (e ▸ htY)
            have hc := hcopyY w (by omega) hlt
            rw [if_neg hwt] at hc
            have hw4 := hnotY w (by omega) hw2 hw3
            refine Or.inl ⟨by omega, by omega, hinY _ (by omega) (by omega) (by omega)⟩
          · exact Or.inr (by rw [heq])
        · omega
      · rcases ht0.lt_or_eq with hpos | hzero
        · have hc := hcopyY t (by omega) htv
          rw [if_pos rfl, hYt] at hc
          exact Or.inl ⟨by omega, by omega, hinY _ (by omega) (by omega) (by omega)⟩
        · rw [← hzero]
          simp only [Int.cast_zero, add_zero]
          have hr0 : Yw μ.E μ.period = 0 := by
            have := hYr
            rw [if_neg (by omega)] at this
            exact this
          exact Or.inl ⟨by omega, by omega, hinY _ (by omega) (by omega) (by omega)⟩

end SkewRibbonRecognition.Comparison
