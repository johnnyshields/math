-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/FreshDescent/Descent.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/FreshDescent/Descent.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/FreshDescent/Descent.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.FreshDescent.Step

/-!
# Fresh-factor descent

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `lem:fresh-descent`).

`fresh_descent_of_oneLine` proves `FreshDescent` by strong induction on the larger displayed
period: both natives nonline is a `descent_step` followed by the induction hypothesis at the
quotient parents; both natives lines is terminal; the case of exactly one line native is the
binder `FreshDescentOneLine`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

theorem card_eq_of_schur {F H : Diagram} {χ : Chart} {χ' : Chart} (hχ : χ.IsProperLegal)
    (hχF : χ.IsChartOf F) (hχ' : χ'.IsProperLegal) (hχ'H : χ'.IsChartOf H)
    (hs : cellSchur F = cellSchur H) : H.card = F.card :=
  card_eq_of_cellSchur_eq (connected_of_isChartOf hχ hχF)
    (connected_of_isChartOf hχ' hχ'H).1 hs.symm

theorem fresh_descent_aux (hOne : FreshDescentOneLine) :
    ∀ N : ℕ, ∀ (n : ℕ), JointBelow n → ∀ (F H : Diagram) (χ χ' : Chart),
      χ.period.toNat ≤ N →
      χ.IsProperLegal → χ.IsChartOf F → χ'.IsProperLegal → χ'.IsChartOf H →
      cellSchur F = cellSchur H → F.card = n → FullFiberClass F →
      ¬ χ.period ∣ χ'.period → ¬ χ'.period ∣ χ.period → TerminalLine n F H χ χ' := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro n hJ F H χ χ' hN hχ hχF hχ' hχ'H hs hn hFF hnd1 hnd2
    have hp : 0 < χ.period := hχ.2.2.2.period_pos
    have hq : 0 < χ'.period := hχ'.2.2.2.period_pos
    by_cases hax : CommonAxis χ.ω.E χ'.ω.E
    · refine ⟨⟨1, χ.period.toNat, χ'.period.toNat, F, H, χ, χ', le_rfl, ?_, ?_, hχ, hχ', hχF,
        hχ'H, ?_, ?_, hax, SameFnUpToAT.refl _, SameFnUpToAT.refl _, hs, hn.le, ?_, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩⟩
      · rw [Nat.mul_one]; exact (Int.toNat_of_nonneg hp.le).symm
      · rw [Nat.mul_one]; exact (Int.toNat_of_nonneg hq.le).symm
      · exact (Int.toNat_of_nonneg hp.le).symm
      · exact (Int.toNat_of_nonneg hq.le).symm
      · rw [card_eq_of_schur hχ hχF hχ' hχ'H hs]; exact hn.le
    by_cases hl : IsLine χ.ω.E ∨ IsLine χ'.ω.E
    · exact hOne n hJ F H χ χ' hχ hχF hχ' hχ'H hs hn hFF hnd1 hnd2 hl hax
    · have hl1 : ¬ IsLine χ.ω.E := fun h => hl (Or.inl h)
      have hl2 : ¬ IsLine χ'.ω.E := fun h => hl (Or.inr h)
      · obtain ⟨d, χ₁, χ₁', hd2, h1, h1', hp1, hq1, hD1, hD1', hs1, hcard, hn1, hn2⟩ :=
          descent_step hJ hχ hχF hχ' hχ'H hs hn hFF hnd1 hnd2 hl1 hl2
        have hc1 : IsConnectedSkew χ₁.parent := connected_of_chart_parent h1
        have hc1' : IsConnectedSkew χ₁'.parent := connected_of_chart_parent h1'
        have hroot : HasProperChart χ₁.parent := ⟨χ₁, h1, 0, (SkewGluing.translate_zero).symm⟩
        have hFF1 := FullFiberClass.of_lower hJ hc1 hcard hroot
        have hN1 : χ₁.period.toNat < N := by
          have : 1 ≤ χ₁.period.toNat := by
            have h : 0 < χ₁.period := h1.2.2.2.period_pos
            exact Int.lt_toNat.mpr (by simpa using h)
          nlinarith
        obtain ⟨⟨g, P, Q, Ft, Ht, χt, χt', hg, hPg, hQg, ht, ht', htF, htH, hPt, hQt, hlt,
          hDt, hDt', hst, hFc, hHc, -⟩⟩ :=
          ih χ₁.period.toNat hN1 χ₁.parent.card
            (JointBelow.mono (by omega) hJ) χ₁.parent χ₁'.parent χ₁ χ₁'
            le_rfl h1 ⟨0, (SkewGluing.translate_zero).symm⟩ h1' ⟨0, (SkewGluing.translate_zero).symm⟩ hs1 rfl hFF1 hn1 hn2
        have c1 : 0 < χ₁.period := h1.2.2.2.period_pos
        have c1' : 0 < χ₁'.period := h1'.2.2.2.period_pos
        have e1 : χ.period = χ₁.period * d := by
          have h : ((χ₁.period.toNat * d : ℕ) : ℤ) = ((χ.period.toNat : ℕ) : ℤ) := by
            exact_mod_cast hp1
          push_cast at h
          rw [Int.toNat_of_nonneg c1.le, Int.toNat_of_nonneg hp.le] at h
          exact h.symm
        have e2 : χ'.period = χ₁'.period * d := by
          have h : ((χ₁'.period.toNat * d : ℕ) : ℤ) = ((χ'.period.toNat : ℕ) : ℤ) := by
            exact_mod_cast hq1
          push_cast at h
          rw [Int.toNat_of_nonneg c1'.le, Int.toNat_of_nonneg hq.le] at h
          exact h.symm
        refine ⟨⟨d * g, P, Q, Ft, Ht, χt, χt', by nlinarith, ?_, ?_, ht, ht', htF, htH, hPt, hQt,
          hlt, hD1.toFn.trans hDt, hD1'.toFn.trans hDt', hst, hFc.trans hcard.le, hHc.trans hcard.le,
          fun h1 => absurd h1 (by nlinarith)⟩⟩
        · rw [e1, hPg]; push_cast; ring
        · rw [e2, hQg]; push_cast; ring

/-- **`lem:fresh-descent`**, modulo the branch with exactly one line native. -/
theorem fresh_descent_of_oneLine (hOne : FreshDescentOneLine) : FreshDescent :=
  fun n hJ F H χ χ' hχ hχF hχ' hχ'H hs hn hFF hnd1 hnd2 =>
    fresh_descent_aux hOne _ n hJ F H χ χ' le_rfl hχ hχF hχ' hχ'H hs hn hFF hnd1 hnd2

end SkewRibbonPeriod
