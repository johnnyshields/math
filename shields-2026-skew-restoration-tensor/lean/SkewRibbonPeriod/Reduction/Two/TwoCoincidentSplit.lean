-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/Two/TwoCoincidentSplit.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/Two/TwoCoincidentSplit.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/Two/TwoCoincidentSplit.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.Two.RibbonWordSplit
import SkewRibbonPeriod.Reduction.Two.TwoClassPeriodic
import SkewRibbonPeriod.Reduction.Two.TwoCoincidentLineFromBands
import SkewRibbonPeriod.Reduction.Two.TwoCounterpartBands
import SkewRibbonPeriod.Reduction.One.GeometryBands

/-!
# `TwoCoincidentLine` from the seam steps of the coincident source

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`lem:mark-pair`, `eq:two-coincident-counts`, `prop:two-coincident`): "At an original source seam,
the horizontal step contributes class `B` and the vertical step class `A`", and "the row
orientation gives `B₀`-divisibility of every actual row length, and the column orientation gives
its genuine column version".

`TwoSeamStepClass` is the one named input: the class of the single component at the seam band
`t A` of the case-(a) source on a ribbon outer `D` is the same for two seams exactly when the two
steps of `D` have the same direction.  `twoSide_split` closes the outer of the coincident side as
a line or a split `T ∘_∅ V_B`, and `twoCoincidentLine_of_stepClass` closes `TwoCoincidentLine`.

**Differs from the paper's route.**  The paper shows that every internal class is the mark
function or the full-hat function and reads the step directions from a valuation count.  Here the
common-cuts statement `coprime_cuts_common` puts every band off the multiples of `A B` in the
class of band `1`, so the steps at the seams `t A` with `B ∤ t` all have one direction, and the
word criterion `outerLineSplit_of_word` finishes; no counterpart seam periodicity enters.

Conditional on the cited ribbon classification and `TwoSeamStepClass`.  Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner Finset

/-- **The class of a seam band follows the step of the ribbon outer.**  For the case-(a)
coincident source on a ribbon outer `D`, two seam bands `t A`, `t' A` carry components of equal
Schur function exactly when the steps `t`, `t'` of `D` have the same direction (`wordA`). -/
def TwoSeamStepClass : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {P Q S : Diagram}
    {κ ρ χS : Chart} {A B g : ℕ}, TwoBandHyp c P Q S κ ρ χS A B g →
      ∀ t t' : ℕ, 1 ≤ t → t < span κ.D → 1 ≤ t' → t' < span κ.D → ∀ C C' : Diagram,
        bandComponents S g κ.ω.width (t * A) = {C} →
        bandComponents S g κ.ω.width (t' * A) = {C'} →
          (cellSchur C = cellSchur C' ↔ wordA κ.D (t : ℤ) = wordA κ.D (t' : ℤ))

/-- **One side of the two-coincident outer**: a line or a split `T ∘_∅ V_B`, `B` the cofactor of
the other period. -/
theorem twoSide_split (hRC : RibbonClassification) (hTop : TopSeamForm) (hS : TwoSeamStepClass)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {P Q : Diagram}
    {κ ρ : Chart}
    (hside : (κ = χ ∧ ρ = χ' ∧ P = F ∧ Q = H) ∨ (κ = χ' ∧ ρ = χ ∧ P = H ∧ Q = F))
    (hκ : κ.IsSourceMinimal P) (hρ : ρ.IsSourceMinimal Q) (hPn : P.card = n)
    (hs : cellSchur P = cellSchur Q) (hk : markKind κ.ω = .coincident)
    (hk' : markKind ρ.ω = .coincident) (hD : interior κ.D = ∅)
    (hnd1 : ¬ κ.period ∣ ρ.period) (hnd2 : ¬ ρ.period ∣ κ.period) :
    ∃ A B g : ℕ, κ.period = ((A * g : ℕ) : ℤ) ∧ ρ.period = ((B * g : ℕ) : ℤ) ∧
      Nat.Coprime A B ∧ 0 < g ∧ (IsLine κ.D ∨ OuterLineSplit κ.D B) := by
  obtain ⟨S, χS, hSP, hSD, cf⟩ := coin_ribbon_frame hκ hk hD
  obtain ⟨A, B, g, hA, hB, hA2, hB2, hcop, hu2, hug, hPS, hspS, -, heq, -, hcc⟩ :=
    coin_frame_arith c.joint hκ hρ hPn hs (by rw [hk']; decide) hnd1 hnd2 hSP cf
  have hyp : TwoBandHyp c P Q S κ ρ χS A B g :=
    ⟨hside, hk, hk', hSP, hSD, cf, hA, hB, hcop, hug, hPS, hspS, hnd1, hnd2⟩
  obtain ⟨T, hTQ, hTS, hPT, honeT, hperT⟩ := two_counterpart_parts c hyp
  have honeS : ∀ i, 0 < i → i < span κ.D * A →
      ∃ C, bandComponents S g κ.ω.width i = {C} ∧ span C = κ.ω.width :=
    fun i hi0 hiL => coin_source_band_single hk cf hSD hA hug hPS hspS hi0 hiL
  have hperS := twoClassPeriodic c hyp
  refine ⟨A, B, g, hA, hB, hcop, by omega, ?_⟩
  set m := span κ.D
  set j := span ρ.D
  set u := κ.ω.width
  have hm2 : 2 ≤ m := two_le_span_of_two_le_card hκ.1.1 hκ.1.2.1
  have hj2 : 2 ≤ j := two_le_span_of_two_le_card hρ.1.1 hρ.1.2.1
  have hwu : ρ.ω.width = u := hcc hk'
  have hg : 0 < g := by omega
  have hL : m * A = j * B := by
    have : m * A * g = j * B * g := by omega
    exact Nat.eq_of_mul_eq_mul_right hg this
  have hL1 : 1 < m * A := by nlinarith
  have hBm : B ∣ m := by
    have : B ∣ m * A := ⟨j, by rw [hL]; ring⟩
    exact (Nat.Coprime.dvd_of_dvd_mul_right hcop.symm this)
  obtain ⟨C₀, hC₀s, -⟩ := honeS 1 Nat.one_pos hL1
  have hC₀ : C₀ ∈ bandComponents S g u 1 := by rw [hC₀s]; exact mem_singleton_self _
  set φ := cellSchur C₀
  have hq := classCuts_ribQ_of_top hTop hTS.symm hPS hPT hu2 (by omega)
    (by rw [hspS]) honeS honeT φ
  have h1 : 1 ∈ classCuts S g u (m * A) φ :=
    mem_filter.mpr ⟨mem_Ioo.mpr ⟨Nat.one_pos, hL1⟩, C₀, hC₀, rfl⟩
  have hcom := coprime_cuts_common hRC hA2 hB2 hcop hm2 hj2 rfl hL
    (fun i hi hiA hm => hperS φ i hi hiA hm)
    (fun i hi hiB hm => hperT φ i hi hiB hm) hq
  -- every band off the multiples of `A B` carries the class `φ`
  have hall : ∀ x, 0 < x → x < m * A → ¬ A * B ∣ x → x ∈ classCuts S g u (m * A) φ := by
    intro x hx0 hxL hnd
    rcases hcom with h | h
    · exact absurd (h 1 Nat.one_pos hL1 h1) (by
        intro hd
        have := Nat.le_of_dvd Nat.one_pos hd
        nlinarith)
    · by_contra hn
      exact hnd (h x hx0 hxL hn)
  have hcls : ∀ t : ℕ, 1 ≤ t → t < m → ¬ B ∣ t → ∀ C : Diagram,
      bandComponents S g u (t * A) = {C} → cellSchur C = φ := by
    intro t ht1 htm hBt C hC
    have hx : t * A ∈ classCuts S g u (m * A) φ := by
      refine hall _ (by nlinarith) (Nat.mul_lt_mul_of_pos_right htm (by omega)) ?_
      intro hd
      apply hBt
      have : A * B ∣ A * t := by rw [mul_comm t A] at hd; exact hd
      exact Nat.dvd_of_mul_dvd_mul_left (by omega) this
    obtain ⟨-, C', hC', hφ⟩ := mem_filter.mp hx
    rw [hC, mem_singleton] at hC'
    rw [← hC']; exact hφ
  have hRs : IsConnectedSkew κ.D := hκ.1.1
  have hwb : ∀ t : ℕ, 1 ≤ t → t < m → wordA κ.D (t : ℤ) = 0 ∨ wordA κ.D (t : ℤ) = 1 := fun t h1 h2 =>
    (words_bits hRs (k := (t : ℤ)) (by exact_mod_cast h1) (by exact_mod_cast h2)).1
  by_cases hex : ∃ t : ℕ, 1 ≤ t ∧ t < m ∧ ¬ B ∣ t
  · obtain ⟨t0, ht01, ht0m, hBt0⟩ := hex
    -- all steps off the multiples of `B` have the direction of `t0`
    have hsame : ∀ t : ℕ, 1 ≤ t → t < m → ¬ B ∣ t → wordA κ.D (t : ℤ) = wordA κ.D (t0 : ℤ) := by
      intro t ht1 htm hBt
      obtain ⟨C, hC, -⟩ := honeS (t * A) (by nlinarith) (Nat.mul_lt_mul_of_pos_right htm (by omega))
      obtain ⟨C0, hC0, -⟩ := honeS (t0 * A) (by nlinarith)
        (Nat.mul_lt_mul_of_pos_right ht0m (by omega))
      exact (hS c hyp t t0 ht1 htm ht01 ht0m C C0 hC hC0).mp
        ((hcls t ht1 htm hBt C hC).trans (hcls t0 ht01 ht0m hBt0 C0 hC0).symm)
    have hspR : span κ.D = m := rfl
    rcases hwb t0 ht01 ht0m with h0 | h0
    · rcases outerLineSplit_of_word hRs hD hB2 hBm (fun t h1 h2 hw1 => by
        by_contra hBt
        have := hsame t h1 h2 hBt
        omega) with hl | hl
      · exact Or.inl hl
      · exact Or.inr hl
    · rcases outerLineSplit_of_word_col hRs hD hB2 hBm (fun t h1 h2 hw1 => by
        by_contra hBt
        have := hsame t h1 h2 hBt
        omega) with hl | hl
      · exact Or.inl hl
      · exact Or.inr hl
  · push Not at hex
    rcases outerLineSplit_of_word hRs hD hB2 hBm (fun t h1 h2 _ => hex t h1 h2) with hl | hl
    · exact Or.inl hl
    · exact Or.inr hl

/-- **`TwoCoincidentLine`** from the ribbon classification and `TwoSeamStepClass`. -/
theorem twoCoincidentLine_of_stepClass (hRC : RibbonClassification) (hS : TwoSeamStepClass) :
    TwoCoincidentLine := by
  intro n F H χ χ' c hnd hk hk'
  obtain ⟨h1, h2⟩ := c.not_dvd_both hnd
  obtain ⟨A, B, g, hA, hB, hcop, hg, hl⟩ := twoSide_split hRC topSeamForm hS c
    (Or.inl ⟨rfl, rfl, rfl, rfl⟩) c.minF c.minH c.area c.schur hk hk' c.ribbon h1 h2
  have e1 : (c.p : ℤ) = ((A * g : ℕ) : ℤ) := by
    rw [← hA]; exact (Int.toNat_of_nonneg (by have := period_ge_two c.minF.1; omega))
  have e2 : (c.q : ℤ) = ((B * g : ℕ) : ℤ) := by
    rw [← hB]; exact (Int.toNat_of_nonneg (by have := period_ge_two c.minH.1; omega))
  have ep : c.p = A * g := by exact_mod_cast e1
  have eq' : c.q = B * g := by exact_mod_cast e2
  have hgcd : Nat.gcd c.p c.q = g := by
    rw [ep, eq', Nat.gcd_mul_right, hcop, one_mul]
  rw [hgcd, eq', Nat.mul_div_cancel _ hg]
  exact hl

end SkewRibbonPeriod
