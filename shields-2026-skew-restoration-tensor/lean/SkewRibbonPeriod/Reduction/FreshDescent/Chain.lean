-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/FreshDescent/Chain.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/FreshDescent/Chain.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/FreshDescent/Chain.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.FreshDescent.OneLine
import SkewRibbonPeriod.Reduction.FreshDescent.ChainDefs

/-!
# Fresh-factor descent with its chain of stripped factors

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `lem:fresh-descent`), keeping the factors the descent strips.

`descent_step_data` is one nonline step as a `DescentStep`.  `fresh_descent_chain` produces, under
the hypotheses of `fresh_descent`, a `DescentChain` of index `g` (the product of the stripped
periods) together with the `TerminalAt` data of the same `g`: nonline steps, then in the branch with
a line native one actual line transport and one stripped line factor, ending at natives that are
lines in a common axis.  `fresh_descent'` recovers `FreshDescent` from it.

Sorry-free.
-/
namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- **One descent step, with its data.** -/
theorem descent_step_data {n : ℕ} (_hJ : JointBelow n) {F H : Diagram} {χ χ' : Chart}
    (hχ : χ.IsProperLegal) (hχF : χ.IsChartOf F) (hχ' : χ'.IsProperLegal)
    (hχ'H : χ'.IsChartOf H) (hs : cellSchur F = cellSchur H) (hn : F.card = n)
    (hFF : FullFiberClass F) (hnd1 : ¬ χ.period ∣ χ'.period) (hnd2 : ¬ χ'.period ∣ χ.period)
    (hnl : ¬ IsLine χ.ω.E) (hnl' : ¬ IsLine χ'.ω.E) :
    ∃ (κ κ' : MarkedInner) (d : ℕ) (χ₁ χ₁' : Chart), DescentStep F H χ χ' κ κ' d χ₁ χ₁' ∧
      χ₁.parent.card < n ∧ ¬ χ₁.period ∣ χ₁'.period ∧ ¬ χ₁'.period ∣ χ₁.period := by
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
  obtain ⟨χ₁, t₁, h₁p, h₁per, h₁D, h₁F, hnat, hw⟩ :=
    strip_fresh_width hψ.1 hχ hψ.2.1 hχF hlt1 e1
  obtain ⟨χ₁', t₂, h₁'p, h₁'per, h₁'D, h₁'F, hnat', hw'⟩ :=
    strip_fresh_width hψ'.1 hχ' hψ'.2.1 hχ'H
    (by rw [hper]; exact hlt2) (by rw [hper]; exact e2)
  have hA := connected_of_chart_parent h₁p
  have hA' := connected_of_chart_parent h₁'p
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
  have hd2 : 2 ≤ ψ.period.toNat := by
    have h := period_ge_two hψ.1
    omega
  have hdz : ((ψ.period.toNat : ℕ) : ℤ) = ψ.ω.period := Int.toNat_of_nonneg hd0.le
  have hper' : ψ'.ω.period = ψ.ω.period := hper
  refine ⟨ψ.ω, ψ'.ω, ψ.period.toNat, χ₁, χ₁', ⟨hd2, hdz.symm, hψ.1.2.2.2, hψ'.1.2.2.2, hom,
    h₁p, h₁'p, h₁per, ?_, h₁D, h₁'D, ⟨t₁, h₁F⟩, ⟨t₂, h₁'F⟩, hnat, ?_, hsA, ?_, hw'⟩, hcard, ?_,
    ?_⟩
  · have := h₁'per; change χ₁'.period * ψ'.ω.period = χ'.period at this
    rw [hper'] at this; exact this
  · exact hnat'
  · exact hw
  · intro hdv
    apply hnd1
    rw [← h₁per, ← h₁'per, hper]
    exact mul_dvd_mul_right hdv _
  · intro hdv
    apply hnd2
    rw [← h₁per, ← h₁'per, hper]
    exact mul_dvd_mul_right hdv _

theorem fresh_descent_chain_aux :
    ∀ N : ℕ, ∀ (n : ℕ), JointBelow n → ∀ (F H : Diagram) (χ χ' : Chart),
      χ.period.toNat ≤ N →
      χ.IsProperLegal → χ.IsChartOf F → χ'.IsProperLegal → χ'.IsChartOf H →
      cellSchur F = cellSchur H → F.card = n → FullFiberClass F →
      ¬ χ.period ∣ χ'.period → ¬ χ'.period ∣ χ.period →
      ∃ g, DescentChain F H χ χ' g ∧ TerminalAt n g F H χ χ' := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro n hJ F H χ χ' hN hχ hχF hχ' hχ'H hs hn hFF hnd1 hnd2
    have hp : 0 < χ.period := hχ.2.2.2.period_pos
    have hq : 0 < χ'.period := hχ'.2.2.2.period_pos
    by_cases hax : CommonAxis χ.ω.E χ'.ω.E
    · have hT : TerminalAt n 1 F H χ χ' := by
        refine ⟨χ.period.toNat, χ'.period.toNat, F, H, χ, χ', le_rfl, ?_, ?_, hχ, hχ', hχF,
          hχ'H, ?_, ?_, hax, SameFnUpToAT.refl _, SameFnUpToAT.refl _, hs, hn.le, ?_,
          fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
        · rw [Nat.mul_one]; exact (Int.toNat_of_nonneg hp.le).symm
        · rw [Nat.mul_one]; exact (Int.toNat_of_nonneg hq.le).symm
        · exact (Int.toNat_of_nonneg hp.le).symm
        · exact (Int.toNat_of_nonneg hq.le).symm
        · rw [card_eq_of_schur hχ hχF hχ' hχ'H hs]; exact hn.le
      exact ⟨1, DescentChain.terminal hχ hχF hχ' hχ'H hs hax, hT⟩
    by_cases hl : IsLine χ.ω.E ∨ IsLine χ'.ω.E
    · exact freshDescentOneLine_chain hχ hχF hχ' hχ'H hs hn hnd1 hnd2 hl hax
    · have hl1 : ¬ IsLine χ.ω.E := fun h => hl (Or.inl h)
      have hl2 : ¬ IsLine χ'.ω.E := fun h => hl (Or.inr h)
      obtain ⟨κ, κ', d, χ₁, χ₁', hst, hcard, hn1, hn2⟩ :=
        descent_step_data hJ hχ hχF hχ' hχ'H hs hn hFF hnd1 hnd2 hl1 hl2
      have h1 := hst.proper
      have h1' := hst.proper'
      have hc1 : IsConnectedSkew χ₁.parent := connected_of_chart_parent h1
      have hroot : HasProperChart χ₁.parent := ⟨χ₁, h1, 0, (SkewGluing.translate_zero).symm⟩
      have hFF1 := FullFiberClass.of_lower hJ hc1 hcard hroot
      have c1 : 0 < χ₁.period := h1.2.2.2.period_pos
      have c1' : 0 < χ₁'.period := h1'.2.2.2.period_pos
      have hd := hst.period_eq
      have e1 : χ.period = χ₁.period * d := by rw [← hst.per, hd]
      have e2 : χ'.period = χ₁'.period * d := by rw [← hst.per', hd]
      have hd2 := hst.two_le
      have hN1 : χ₁.period.toNat < N := by
        have : χ₁.period < χ.period := by
          rw [e1]; have : (2 : ℤ) ≤ d := by exact_mod_cast hd2
          nlinarith
        omega
      obtain ⟨g, hch, P, Q, Ft, Ht, χt, χt', hg, hPg, hQg, ht, ht', htF, htH, hPt, hQt, hlt,
          hDt, hDt', hst2, hFc, hHc, -⟩ :=
        ih χ₁.period.toNat hN1 χ₁.parent.card
          (JointBelow.mono (by omega) hJ) χ₁.parent χ₁'.parent χ₁ χ₁'
          le_rfl h1 ⟨0, (SkewGluing.translate_zero).symm⟩ h1'
          ⟨0, (SkewGluing.translate_zero).symm⟩ hst.schur rfl hFF1 hn1 hn2
      refine ⟨d * g, DescentChain.step hst hch, P, Q, Ft, Ht, χt, χt', by nlinarith, ?_, ?_, ht,
        ht', htF, htH, hPt, hQt, hlt, hst.outer.toFn.trans hDt, hst.outer'.toFn.trans hDt',
        hst2, hFc.trans hcard.le, hHc.trans hcard.le, fun h1 => absurd h1 (by nlinarith)⟩
      · rw [e1, hPg]; push_cast; ring
      · rw [e2, hQg]; push_cast; ring

/-- **`lem:fresh-descent`, with its chain.**  Under the hypotheses of `FreshDescent`, the descent
records its stripped factors (`DescentChain`) and reaches a terminal line of the same total
stripped period `g`. -/
theorem fresh_descent_chain (n : ℕ) (hJ : JointBelow n) (F H : Diagram) (χ χ' : Chart)
    (hχ : χ.IsProperLegal) (hχF : χ.IsChartOf F) (hχ' : χ'.IsProperLegal)
    (hχ'H : χ'.IsChartOf H) (hs : cellSchur F = cellSchur H) (hn : F.card = n)
    (hFF : FullFiberClass F) (hnd1 : ¬ χ.period ∣ χ'.period) (hnd2 : ¬ χ'.period ∣ χ.period) :
    ∃ g, DescentChain F H χ χ' g ∧ TerminalAt n g F H χ χ' :=
  fresh_descent_chain_aux _ n hJ F H χ χ' le_rfl hχ hχF hχ' hχ'H hs hn hFF hnd1 hnd2

/-- `FreshDescent` recovered from the chain. -/
theorem fresh_descent' : FreshDescent := by
  intro n hJ F H χ χ' hχ hχF hχ' hχ'H hs hn hFF hnd1 hnd2
  obtain ⟨g, -, hT⟩ := fresh_descent_chain n hJ F H χ χ' hχ hχF hχ' hχ'H hs hn hFF hnd1 hnd2
  exact hT.toLine

end SkewRibbonPeriod
