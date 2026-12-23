-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/ZeroMatrixFold.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/ZeroMatrixFold.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/ZeroMatrixFold.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ActivePairs
import SkewRibbonRecognition.Children.ZeroMatrixFinish
import SkewRibbonRecognition.Boundary.LiteralMixed

/-!
# The zero-matrix finish from the native closures

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "The whole-parent zero-matrix finish"
(`sec:boundary`, `ge:zero-matrix-finish`), with the fold chart supplied.

Let `ω` be the legal type-(d) mark of the finer inner `J = ω.E`, of period `r`.  The output of
`ph:zero-matrix` is the pair of native closures: the row word is carried into itself by `+δ`, and
the columns foreign to the two contacts modulo `g = gcd(r, δ)` by `-δ`.  The mixed residue fold
(`mixed_zero_matrix_fold`) then gives a proper legal chart of `J` of period `g`, which is
translated so that its parent is literally `J` (`Chart.exists_parent_eq`).  Through it:

* every source `V ∘_ω J` has a proper chart through the same full marked inner with a strictly
  smaller outer, and its displayed chart is not source-minimal;
* for two marks `μ`, `μ'` on `J` of periods divisible by `g` and above `g`, the conclusions of
  `zero_matrix_finish` hold (`zero_matrix_finish_of_closures`).

The two closures are the hypotheses `hrows`, `hcols`; they are produced by the first-response
analysis of `ph:zero-matrix`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied

/-- **`ge:zero-matrix-finish`**, from the native closures of `ph:zero-matrix`. -/
theorem zero_matrix_finish_of_closures {ω : MarkedInner} (hω : ω.IsLegal) (hW : ω.W.Nonempty)
    (hcd : ω.case = .d) {s t : ℤ} (hph : ω.IsPhases s t) {δ : ℤ}
    (hδ : ¬ (ω.period.toNat : ℤ) ∣ δ)
    (hv : ω.width ∈ mixRowSet ω.E ω.period.toNat)
    (hrows : ShiftClosedOn (mixRowSet ω.E ω.period.toNat) ω.period.toNat δ (fun _ => True))
    (hcols : ShiftClosedOn (mixColSet ω.E ω.period.toNat t.toNat) ω.period.toNat (-δ)
      (fun x => x % Int.gcd (ω.period.toNat : ℤ) δ ≠ t.toNat % Int.gcd (ω.period.toNat : ℤ) δ ∧
        x % Int.gcd (ω.period.toNat : ℤ) δ ≠ s.toNat % Int.gcd (ω.period.toNat : ℤ) δ)) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.parent = ω.E ∧
      χ.period = Int.gcd (ω.period.toNat : ℤ) δ ∧ χ.ω.case = .d ∧
      χ.ω.width = ω.width % Int.gcd (ω.period.toNat : ℤ) δ ∧
      χ.ω.E.card < ω.E.card ∧ χ.D.card < ω.E.card ∧
      (∀ V : Diagram, IsConnectedSkew V → 2 ≤ V.card →
        (∃ B : Diagram, (Chart.mk B χ.ω).IsProperLegal ∧
          (Chart.mk B χ.ω).IsChartOf (ω.compose V) ∧ B.card < (ω.compose V).card) ∧
        ¬ (Chart.mk V ω).IsSourceMinimal (ω.compose V)) ∧
      ∀ {μ μ' : MarkedInner}, μ.IsLegal → μ'.IsLegal → μ.E = ω.E → μ'.E = ω.E →
        χ.period ∣ μ.period → χ.period ∣ μ'.period → χ.period < μ.period →
        χ.period < μ'.period → ∀ {V V' : Diagram}, IsConnectedSkew V → IsConnectedSkew V' →
        2 ≤ V.card → 2 ≤ V'.card → cellSchur (μ.compose V) = cellSchur (μ'.compose V') →
        ¬ (Chart.mk V μ).IsSourceMinimal (μ.compose V) ∧
        ¬ (Chart.mk V' μ').IsSourceMinimal (μ'.compose V') ∧
        ∃ B B' : Diagram, (Chart.mk B χ.ω).IsProperLegal ∧ (Chart.mk B' χ.ω).IsProperLegal ∧
          (Chart.mk B χ.ω).IsChartOf (μ.compose V) ∧
          (Chart.mk B' χ.ω).IsChartOf (μ'.compose V') ∧
          B.card < (μ.compose V).card ∧ B'.card < (μ'.compose V').card ∧
          cellSchur B = cellSchur B' := by
  obtain ⟨χ₀, hχ₀, hF, hp, hc, hw, -, hE, hD⟩ :=
    mixed_zero_matrix_fold hω hW hcd hph hδ hv hrows hcols
  obtain ⟨χ, hχ, hpar, hDeq, hp', hc', hw', hEc⟩ := Chart.exists_parent_eq hχ₀ hF
  have hl : ω.IsLegalNonempty := ⟨hω, hW⟩
  have hG := period_toNat hω
  set g := Int.gcd (ω.period.toNat : ℤ) δ with hgdef
  have hgr : g ∣ ω.period.toNat := by exact_mod_cast Int.gcd_dvd_left (ω.period.toNat : ℤ) δ
  have hglt : g < ω.period.toNat := by
    have hr : 0 < ω.period.toNat := by have := hω.period_pos; omega
    refine lt_of_le_of_ne (Nat.le_of_dvd hr hgr) fun e => hδ ?_
    have := Int.gcd_dvd_right (ω.period.toNat : ℤ) δ
    rw [← hgdef, e] at this
    exact this
  have hdvd : χ.period ∣ ω.period := by
    rw [hp', hp, ← hG]; exact Int.natCast_dvd_natCast.2 hgr
  have hlt : χ.period < ω.period := by
    rw [hp', hp, ← hG]; exact_mod_cast hglt
  refine ⟨χ, hχ, hpar, hp'.trans hp, hc'.trans hc, hw'.trans hw, hEc ▸ hE, hDeq ▸ hD,
    fun V hV hV2 => ⟨?_, aligned_finish_not_minimal hχ hω hpar.symm hdvd hlt hV⟩, ?_⟩
  · obtain ⟨B, h1, h2, h3, -⟩ := aligned_finish_chart hχ hω hpar.symm hdvd hV hV2
    exact ⟨B, h1, h2, h3⟩
  · intro μ μ' hμ hμ' hμE hμE' hd hd' hl1 hl2 V V' hV hV' hV2 hV2' hs
    exact zero_matrix_finish hχ hμ hμ' (hμE.trans hpar.symm) (hμE'.trans hpar.symm) hd hd'
      hl1 hl2 hV hV' hV2 hV2' hs

end SkewRibbonRecognition
