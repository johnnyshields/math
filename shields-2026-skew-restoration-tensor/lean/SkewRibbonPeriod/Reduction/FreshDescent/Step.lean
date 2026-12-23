-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/FreshDescent/Step.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/FreshDescent/Step.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/FreshDescent/Step.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.FreshDescent.Transfer
import SkewRibbonPeriod.LowerFull

/-!
# One step of the fresh-factor descent

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `lem:fresh-descent`): both displayed natives are nonline.  A fresh minimal
period `d` divides both displayed periods (`fresh_period_dvd`), the same marked factor is placed
on both parents (`fresh_transport`), stripping it gives Schur-equal quotient parents of strictly
smaller area (`quotient_functions_eq`) carrying charts of periods `p / d`, `q / d`, still
nondividing, in a class with full fibers (`lower_full`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

theorem connected_of_chart_parent {χ : Chart} (h : χ.IsProperLegal) : IsConnectedSkew χ.parent :=
  h.2.2.2.isConnectedSkew_compose h.1

theorem period_ge_two {χ : Chart} (h : χ.IsProperLegal) : 2 ≤ χ.period := by
  obtain ⟨hD, hc, hE, hω⟩ := h
  have hEs := two_le_span_of_two_le_card hω.1.1 hE
  have hspE := hω.1.span_eq
  have hwq := hω.2.2.1.2
  have : (2 : ℤ) ≤ span χ.ω.E := by exact_mod_cast hEs
  change 2 ≤ χ.ω.period
  omega

theorem SameUpToAT.trans {D D' D'' : Diagram} (h1 : SameUpToAT D D') (h2 : SameUpToAT D' D'') :
    SameUpToAT D D'' := by
  rcases h1 with rfl | rfl
  · exact h2
  · rcases h2 with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl antitranspose_antitranspose

theorem dvd_iff_toNat {a b : ℤ} (ha : 0 < a) (hb : 0 < b) : a ∣ b ↔ a.toNat ∣ b.toNat := by
  rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hb.le]

theorem FullFiberClass.of_lower {n : ℕ} (hJ : JointBelow n) {G : Diagram}
    (hc : IsConnectedSkew G) (hn : G.card < n) (hr : HasProperChart G) : FullFiberClass G := by
  rcases lower_full hJ hc hn with ⟨h, -⟩ | ⟨-, h⟩
  · exact absurd hr h
  · exact h

/-- **One descent step.** -/
theorem descent_step {n : ℕ} (hJ : JointBelow n) {F H : Diagram} {χ χ' : Chart}
    (hχ : χ.IsProperLegal) (hχF : χ.IsChartOf F) (hχ' : χ'.IsProperLegal)
    (hχ'H : χ'.IsChartOf H) (hs : cellSchur F = cellSchur H) (hn : F.card = n)
    (hFF : FullFiberClass F) (hnd1 : ¬ χ.period ∣ χ'.period) (hnd2 : ¬ χ'.period ∣ χ.period)
    (hnl : ¬ IsLine χ.ω.E) (hnl' : ¬ IsLine χ'.ω.E) :
    ∃ (d : ℕ) (χ₁ χ₁' : Chart), 2 ≤ d ∧ χ₁.IsProperLegal ∧ χ₁'.IsProperLegal ∧
      χ₁.period.toNat * d = χ.period.toNat ∧ χ₁'.period.toNat * d = χ'.period.toNat ∧
      SameUpToAT χ.D χ₁.D ∧ SameUpToAT χ'.D χ₁'.D ∧
      cellSchur χ₁.parent = cellSchur χ₁'.parent ∧ χ₁.parent.card < n ∧
      ¬ χ₁.period ∣ χ₁'.period ∧ ¬ χ₁'.period ∣ χ₁.period := by
  have hFc := connected_of_isChartOf hχ hχF
  have hHc := connected_of_isChartOf hχ' hχ'H
  obtain ⟨ψ, hψ⟩ := Chart.exists_isSourceMinimal (F := F) ⟨χ, hχ, hχF⟩
  obtain ⟨ψ', t, hψ', hper, -, hom, hHt⟩ := fresh_transport hFF hψ hHc hs.symm ⟨χ', hχ', hχ'H⟩
  have hp : 0 < χ.period := hχ.2.2.2.period_pos
  have hq : 0 < χ'.period := hχ'.2.2.2.period_pos
  have hd0 : 0 < ψ.period := hψ.1.2.2.2.period_pos
  have d1 := fresh_period_dvd hψ hχ hχF hnl
  have d2 := fresh_period_dvd hψ' hχ' hχ'H hnl'
  rw [hper] at d2
  have e1 : ψ.period ∣ χ.period := (dvd_iff_toNat hd0 hp).2 d1
  have e2 : ψ.period ∣ χ'.period := (dvd_iff_toNat hd0 hq).2 d2
  have hlt1 : ψ.period < χ.period := by
    refine lt_of_le_of_ne (Int.le_of_dvd hp e1) ?_
    intro h; rw [h] at e2; exact hnd1 e2
  have hlt2 : ψ.period < χ'.period := by
    refine lt_of_le_of_ne (Int.le_of_dvd hq e2) ?_
    intro h; rw [h] at e1; exact hnd2 e1
  obtain ⟨χ₁, t₁, h₁p, h₁per, h₁D, h₁F, -⟩ := strip_fresh hψ.1 hχ hψ.2.1 hχF hlt1 e1
  have hψ'F : ψ'.IsChartOf H := hψ'.2.1
  have hper' : ψ.period = ψ'.period := hper.symm
  obtain ⟨χ₁', t₂, h₁'p, h₁'per, h₁'D, h₁'F, -⟩ := strip_fresh hψ'.1 hχ' hψ'F hχ'H
    (by rw [hper]; exact hlt2) (by rw [hper]; exact e2)
  have hA := connected_of_chart_parent h₁p
  have hA' := connected_of_chart_parent h₁'p
  have hq2 := hψ.1.2.2.2
  have hHform : H = translate t₂ (ψ.ω.compose χ₁'.parent) ∨
      H = translate t₂ (ψ.ω.rotate.compose χ₁'.parent) := by
    rcases hom with h | h <;> rw [h] at h₁'F
    · exact Or.inl h₁'F
    · exact Or.inr h₁'F
  have hsA : cellSchur χ₁.parent = cellSchur χ₁'.parent :=
    quotient_functions_eq hψ.1.2.2.2 hA hA' (Or.inl h₁F) hHform hs
  have hcard : χ₁.parent.card < n := by
    have hpl : (⟨χ₁.parent, ψ.ω⟩ : Chart).IsProperLegal :=
      ⟨hA, le_trans h₁p.2.2.1 (card_le_compose h₁p.1.2.1), hψ.1.2.2.1, hψ.1.2.2.2⟩
    have := hpl.outer_card_lt
    change χ₁.parent.card < (ψ.ω.compose χ₁.parent).card at this
    have hFcard : F.card = (ψ.ω.compose χ₁.parent).card := by
      rw [h₁F, SkewGluing.translate, Finset.card_image_of_injective _ (add_left_injective _)]
    omega
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = ψ.period := ⟨ψ.period.toNat, Int.toNat_of_nonneg hd0.le⟩
  have hd2 : 2 ≤ d := by
    have h := period_ge_two hψ.1
    rw [← hd] at h
    exact_mod_cast h
  have c1 : 0 < χ₁.period := h₁p.2.2.2.period_pos
  have c1' : 0 < χ₁'.period := h₁'p.2.2.2.period_pos
  have cast1 : ((χ₁.period.toNat * d : ℕ) : ℤ) = ((χ.period.toNat : ℕ) : ℤ) := by
    push_cast
    rw [Int.toNat_of_nonneg c1.le, Int.toNat_of_nonneg hp.le, hd]
    exact h₁per
  have cast2 : ((χ₁'.period.toNat * d : ℕ) : ℤ) = ((χ'.period.toNat : ℕ) : ℤ) := by
    push_cast
    rw [Int.toNat_of_nonneg c1'.le, Int.toNat_of_nonneg hq.le, hd, ← hper]
    exact h₁'per
  refine ⟨d, χ₁, χ₁', hd2, h₁p, h₁'p, Nat.cast_injective cast1, Nat.cast_injective cast2, h₁D,
    h₁'D, hsA, hcard, ?_, ?_⟩
  · intro hdv
    apply hnd1
    rw [← h₁per, ← h₁'per, hper]
    exact mul_dvd_mul_right hdv _
  · intro hdv
    apply hnd2
    rw [← h₁per, ← h₁'per, hper]
    exact mul_dvd_mul_right hdv _

end SkewRibbonPeriod
