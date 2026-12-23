-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/OrdinaryWrappedTargets.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/OrdinaryWrappedTargets.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/OrdinaryWrappedTargets.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.OrdinaryFirstResponseMarked
import SkewRibbonRecognition.Comparison.SplRowRecord

/-!
# Active ordinary targets in the first period

For the ordinary first response in `ph:first-response`, a target in the second period
reads the zeroth coefficient in the first period. Its outside derivative vanishes.
Skew symmetry gives the bound for both targets, leaving only a positive shift in the
nonprivate terminal-pair input.
-/

namespace SkewRibbonRecognition
open SkewGluing Comparison PowerSeries
attribute [local instance] Classical.propDecidable

private theorem kindF_one_period_carry {K : Type*} [Field K] {k : ℕ} (h : ℤ → K)
    (hneg : ∀ m < 0, h m = 0) (r : ℕ) (hr : 0 < r) (s : ℤ) (B₀ C₀ : Fin k → ℤ)
    (hs : s < r) (hB : ∀ b, B₀ b < r) (β : ℤ) (hβ : 0 ≤ β) (hβr : β < r)
    (κ : Bool) (δ : ℤ) :
    kindF κ h r s δ B₀ C₀ (β + δ + r) = X * kindF κ h r s δ B₀ C₀ (β + δ) := by
  have hfirst : β + δ + (r : ℤ) - δ = β + r := by ring
  cases κ
  · simp only [kindF, Bool.false_eq_true, ite_false, ordinaryFG, hfirst, add_sub_cancel_right]
    unfold Comparison.thetaSeries
    rw [show s - (β + (r : ℤ)) = (s - β) - r by ring,
      respSeries_sub_period h r (s - β) (hneg _ (by omega)), mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show B₀ b - (β + (r : ℤ)) = (B₀ b - β) - r by ring,
      respSeries_sub_period h r (B₀ b - β) (hneg _ (by have := hB b; omega))]
    ring
  · simp only [kindF, ite_true, ordinaryFP, hfirst, add_sub_cancel_right]
    have h1 := lambdaSeries_add_mul h r hr s B₀ C₀ hβ hβr 1
    have h0 := lambdaSeries_add_mul h r hr s B₀ C₀ hβ hβr 0
    rw [show Comparison.lambdaSeries h r s B₀ C₀ β = lambdaBase h r s B₀ C₀ β by
      simpa using h0]
    simpa using h1

namespace Comparison

noncomputable local instance (priority := 2000) {ι : Type*} :
    Algebra ℚ (CoordField ι) := OreLocalization.instAlgebra

theorem ordinary_fine_entry_zero_wrap {L : LandingData} {s t : ℕ}
    (hca : L.μ.case = .a) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) L.M)
    (o j : OutIn L) (ho : L.μ.period ≤ (inPos L o : ℤ) - L.δ)
    (ho' : (inPos L o : ℤ) - L.δ < 2 * L.μ.period) :
    fineA t L.μ.period.toNat s L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) o j = 0 := by
  let B₀ := listOf (landingRows L) (landingRows L).card
  let C₀ := listOf (landingColsOrd L t) (landingRows L).card
  let r := L.μ.period.toNat
  let i : ℤ := inPos L o
  let H := fineH L t
  let β := i - L.δ - r
  have hperiod := L.legal.period_pos
  have hr : (r : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hβ : 0 ≤ β := by dsimp [β, i]; omega
  have hβr : β < r := by dsimp [β, i]; omega
  have hi : i = β + L.δ + r := by dsimp [β]; ring
  obtain ⟨hBe, hCe⟩ := landing_lists_eq hca hph
  have hlo : ∀ b, B₀ b ≤ L.μ.width ↔ C₀ b ≤ L.μ.width := by
    intro b
    change listOf (landingRows L) (landingRows L).card b ≤ _ ↔
      listOf (landingColsOrd L t) (landingRows L).card b ≤ _
    rw [← hBe, ← hCe]
    change (natRows L b : ℤ) ≤ L.μ.width ↔ (natCols L t b : ℤ) ≤ L.μ.width
    exact_mod_cast (natListFacts hca hph).hlo b
  have hs := (hasPhases_bounds hph).2.1
  have hz := der_coeffZ_zero_kindF (partialField (inFine L j)) r
    (fun _ hm => alphabet_neg H hm) (Int.natCast_nonneg L.μ.width)
    (partialField_alphabet_outside j) hlo hs d.lists.hC d.hD (inKind L o) L.δ (β + L.δ)
    (fun _ => by omega)
  change partialField (inFine L j) (coeffZ 1 (kindF (inKind L o) (alphabet H) r s L.δ B₀ C₀ i)) = 0
  rw [hi, kindF_one_period_carry (alphabet H) (fun _ hm => alphabet_neg H hm) r
    (Nat.pos_of_ne_zero d.hr) s B₀ C₀ d.lists.hs d.lists.hB β hβ hβr]
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, coeffZ_natCast,
    show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul]
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, coeffZ_natCast] at hz
  exact hz

end Comparison

/-- Neither target of an active ordinary entry wraps past the first period. -/
theorem ordinary_active_targets_lt {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L) (hW : L.μ.W.Nonempty) (hca : L.μ.case = .a)
    {s t : ℕ} (hph : L.μ.IsPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card) (hsh : OrdinaryShape L s t σ)
    (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width)
    (hne : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g) ≠ 0) :
    p.val - L.δ < L.μ.period ∧ g.val - L.δ < L.μ.period := by
  have hph' : L.μ.HasPhases (s : ℤ) (t : ℤ) := Or.inr ⟨hW, hph⟩
  have Hb := emptyBaselineHyp_of_current (originalMark_of_branch hb) hcur hca hph'
  obtain ⟨q, hq, hfirst⟩ := exists_first_grade L
  have hcur' := landingWaveCurrents_of_first Hb q hfirst
  let d := wholeData_ordinary_landing Hb.o hca hph' q hq hfirst hcur'
  obtain ⟨hr, hJ⟩ := period_span L.legal
  have hp := Finset.mem_Ioo.mp (Finset.mem_filter.mp p.2).1
  have hg := Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1
  have hpz : (p.val.toNat : ℤ) = p.val := Int.toNat_of_nonneg (by omega)
  have hgz : (g.val.toNat : ℤ) = g.val := Int.toNat_of_nonneg (by omega)
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hw := L.w_lt
  have hp2 : (inPos L (.inl p) : ℤ) - L.δ < 2 * L.μ.period := by
    simp only [inPos, Sum.elim_inl, hpz]; omega
  have hg2 : (inPos L (.inr g) : ℤ) - L.δ < 2 * L.μ.period := by
    simp only [inPos, Sum.elim_inr, hgz]; omega
  constructor
  · by_contra h
    have hp1 : L.μ.period ≤ (inPos L (.inl p) : ℤ) - L.δ := by
      simp only [inPos, Sum.elim_inl, hpz]; omega
    apply hne
    rw [firstMatrix_eq_fineMap (by omega) σ d,
      ordinary_fine_entry_zero_wrap hca hph' d (.inl p) (.inr g) hp1 hp2, map_zero]
  · by_contra h
    have hg1 : L.μ.period ≤ (inPos L (.inr g) : ℤ) - L.δ := by
      simp only [inPos, Sum.elim_inr, hgz]; omega
    apply hne
    rw [hsh.2.2.1 (.inl p) (.inr g), firstMatrix_eq_fineMap (by omega) σ d,
      ordinary_fine_entry_zero_wrap hca hph' d (.inr g) (.inl p) hg1 hg2, map_zero, neg_zero]

/-- The ordinary active bound, with neither a balance nor a sign hypothesis. -/
theorem ordinaryActiveBound : OrdinaryActiveBound := by
  intro n F H χ ψ L hb hcur hW hca s t hph hsh σ p g hne hpr
  obtain ⟨_, hg⟩ := ordinary_active_targets_lt hb hcur hW hca hph σ (hsh σ) p g hne
  have hline := active_line_branchH hb hcur hca (Or.inr ⟨hW, hph⟩) σ p g hne
  have hpv := (Finset.mem_Ioo.mp (Finset.mem_filter.mp p.2).1).1
  have hgv := (Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1).1
  have hperiod := L.legal.period_pos
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ p.val), Int.toNat_of_nonneg (by omega : 0 ≤ g.val),
    Int.toNat_of_nonneg (by omega : 0 ≤ L.μ.period)] at hline
  omega

/-- The nonprivate terminal-pair input at a positive shift. -/
abbrev OrdinaryTerminalPairMarkedPos : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    CurrentEq L → L.μ.W.Nonempty → L.μ.case = .a → ∀ s t : ℕ, L.μ.IsPhases (s : ℤ) (t : ℤ) →
    (∀ σ, OrdinaryShape L s t σ) → ∀ σ (p : OutsideP L.μ.E L.μ.width)
      (g : OutsideG L.μ.E L.μ.width),
    firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g) ≠ 0 →
    ¬ PrivateIn L p g → 0 < L.δ →
    ∃ (jk : Fin (cellProfile L.μ.E).1) (jk' : Fin (cellProfile L.μ.rotate.E).1) (i : ℤ),
      OrdinaryPairMarked L.μ s t L.δ jk jk' i ∧ (TerminalPair L.μ s t jk i → 0 < L.δ)

/-- At negative shift the wrapped-target bound makes the pair private. -/
theorem ordinaryTerminalPairMarked_of_pos (h : OrdinaryTerminalPairMarkedPos) :
    OrdinaryTerminalPairMarked := by
  intro n F H χ ψ L hb hcur hW hca s t hph hsh σ p g hact hpr
  rcases lt_or_gt_of_ne L.delta_ne_zero with hn | hp
  · have hP := (Finset.mem_Ioo.mp (Finset.mem_filter.mp p.2).1).1
    have hG := (Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1).1
    obtain ⟨hlt, _⟩ := ordinary_active_targets_lt hb hcur hW hca hph σ (hsh σ) p g hact
    exact False.elim (hpr ⟨by omega, hlt, by omega⟩)
  · exact h n F H χ ψ L hb hcur hW hca s t hph hsh σ p g hact hpr hp

end SkewRibbonRecognition
