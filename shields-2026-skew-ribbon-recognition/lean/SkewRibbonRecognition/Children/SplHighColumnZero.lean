/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.MixedF0Zero
import SkewRibbonRecognition.Cofaces.ToepMixedRat
import SkewRibbonRecognition.Cofaces.ToepMixedConv
import SkewRibbonRecognition.Cofaces.ToepMixedHyps
import SkewRibbonRecognition.Children.SplFineSkew
import SkewRibbonRecognition.Children.SplLinePrivateCtx
import SkewRibbonRecognition.Cofaces.ActiveProducers
import SkewRibbonRecognition.Cofaces.MixedChildren

/-!
# The first matrix has no column at a high mate of a low column, for `δ < 0`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-native`: "the genuine zero-order
aliases kill the entire matrix column at each high mark input `r + c`".  At `δ < 0` the order-zero
response `F₀` vanishes at every outside input (`fineMixedF_zero_neg`), and the mate alias
`∂_{low k₀} F_n = ∂_{G_g} F_{n+1}` (`partialField_lowG_fineMixedF`) at `n = 0` gives that every
entry `∂_{G_g} F₁(o)` of the column `g = r + k₀` is zero (`entry_zero_high_G`).  So an active pair
cannot have its column at such a `g`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

attribute [local instance] Classical.propDecidable

variable {L : LandingData} {s t : ℕ}

/-- **`F₀ = 0` at `δ < 0`** for every outside input past the width. -/
theorem fineMixedF_zero_neg (hc : L.μ.case = .d) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s) (hδ : L.δ < 0)
    (o : OutIn L) (ho : (L.μ.width : ℤ) < (inPos L o : ℤ)) :
    fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card) σ 0 o = 0 := by
  obtain ⟨hs, hr0, hl, hD, hlo, hσw⟩ := mixed_private_hyps hc hph σ hσ
  exact fineMixedF_zero_private t L.μ.period.toNat L.δ _ _ σ hlo hD hσw o (by omega)

/-- The mate alias at a prescribed high coordinate (the statement of
`partialField_lowG_fineMixedF` with the mate named). -/
theorem partialField_lowG_fineMixedF_at {k : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ}
    (hl : MixedWholeLists L B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ)
    {k₀ : ℕ} (hk : k₀ ∈ lowGPositions L t) (g : OutsideG L.μ.E L.μ.width)
    (hg : g.val.toNat = L.μ.period.toNat + k₀) (σ : Fin k) (n : ℤ) (o : OutIn L) :
    partialField (lowGC k₀ : FineCoords L) (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ n o)
      = partialField (inFine L (.inr g))
        (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ (n + 1) o) := by
  have hlowE : (lowGC k₀ : FineCoords L) ∉ eulerSet L := fun h =>
    eulerSet_disjoint_gSet t h
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k₀, hk, rfl⟩))
  have houtE : (outGC g : FineCoords L) ∉ eulerSet L := fun h =>
    eulerSet_disjoint_gSet t h
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩))
  have hG0 := serDer_partialField_fineH_G (t := t) (lowGC k₀ : FineCoords L) k₀
    (fun n => partial_P_of_not_mem _ hlowE n) (partial_G_lowG hk)
  have hG1 := serDer_partialField_fineH_G (t := t) (outGC g : FineCoords L) g.val.toNat
    (fun n => partial_P_of_not_mem _ houtE n) (partial_G_outG g)
  rw [hg] at hG1
  exact (partialField_fineMixedF_alias hl hD hin (lowGC k₀ : FineCoords L) (outGC g) k₀ _ hG0 hG1
    σ n o).symm

/-- **The column at a high mate of a low column is zero** (`δ < 0`). -/
theorem entry_zero_high_G (hc : L.μ.case = .d) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s) (hδ : L.δ < 0)
    {k₀ : ℕ} (hk : k₀ ∈ lowGPositions L t) (g : OutsideG L.μ.E L.μ.width)
    (hg : g.val.toNat = L.μ.period.toNat + k₀) (o : OutIn L)
    (ho : (L.μ.width : ℤ) < (inPos L o : ℤ)) :
    partialField (inFine L (Sum.inr g)) (fineMixedF L t L.μ.period.toNat L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card) σ 1 o) = 0 := by
  obtain ⟨hs, hr0, hl, hD, hlo, hσw⟩ := mixed_private_hyps hc hph σ hσ
  have h := partialField_lowG_fineMixedF_at hl hD (fun o hk => hin_landing o hk) hk g hg σ 0 o
  have h0 := fineMixedF_zero_neg hc hph σ hσ hδ o ho
  rw [h0, map_zero] at h
  simpa using h.symm

/-- **A high outside column has a low mate.**  An available column `g ≥ r` is `r + y` with `y` a
native column, so `y ∈ lowGPositions`. -/
theorem high_G_mate (hc : L.μ.case = .d) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (g : OutsideG L.μ.E L.μ.width) (hg : (L.μ.period : ℤ) ≤ g.val) :
    ∃ k₀ ∈ lowGPositions L t, g.val.toNat = L.μ.period.toNat + k₀ := by
  obtain ⟨hr1, hsp⟩ := period_span L.legal
  have nl := mixedListFacts hc hph
  have hlo : ∀ b, natRows L b ≤ L.μ.width ↔ natColsMix L s t b ≤ L.μ.width := fun b => by
    have := nl.hlo b; omega
  have hgm := (Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1)
  have hgY : g.val ∈ betaY L.μ.E := (Finset.mem_filter.mp g.2).2
  have hper : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  obtain ⟨-, -, hCt, -, -, -, hCY1, -⟩ := mixed_flags_of_lists hc hph hper rfl
    (natRows L) (natColsMix L s t) nl.hρ nl.hκ
  set y := g.val.toNat - L.μ.period.toNat with hy
  have hgy : g.val.toNat = L.μ.period.toNat + y := by omega
  have hyv : y < L.μ.width := by omega
  have hY : ((L.μ.period.toNat + y : ℕ) : ℤ) ∈ betaY L.μ.E := by
    rw [← hgy]; rwa [Int.toNat_of_nonneg (by omega)]
  obtain ⟨c, hcy, -⟩ := hCY1 y hyv hY
  have hmem := (nl.hκ (y : ℤ)).mpr ⟨c, by rw [hcy]⟩
  have hmem' := Finset.mem_erase.mp hmem
  have hmem'' := Finset.mem_filter.mp hmem'.2
  refine ⟨y, ?_, hgy⟩
  unfold lowGPositions
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨by omega, ?_, hmem''.1⟩
  intro hyt
  exact hCt c (by rw [hcy, hyt])

/-- **Active columns at `δ < 0` lie below the period.** -/
theorem active_lt_period {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L) (hc : L.μ.case = .d)
    (hph0 : L.μ.IsPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s) (hδ : L.δ < 0)
    (a b : OutsideG L.μ.E L.μ.width)
    (hne : partialField (inFine L (Sum.inr b)) (fineMixedF L t L.μ.period.toNat L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (Sum.inr a)) ≠ 0) :
    a.val < L.μ.period ∧ b.val < L.μ.period := by
  have hW : L.μ.W.Nonempty := nonempty_of_mixed L.legal (Or.inr hc)
  have hph : L.μ.HasPhases (s : ℤ) (t : ℤ) := Or.inr ⟨hW, hph0⟩
  have hsk := fine_skew_of_landing_skew hb hcur hc hph0 σ hσ b a
  have hne' : partialField (inFine L (Sum.inr a)) (fineMixedF L t L.μ.period.toNat L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (Sum.inr b)) ≠ 0 := by
    rw [hsk]; exact neg_ne_zero.mpr hne
  have hva := (Finset.mem_Ioo.mp (Finset.mem_filter.mp a.2).1).1
  have hvb := (Finset.mem_Ioo.mp (Finset.mem_filter.mp b.2).1).1
  constructor
  · by_contra hlt
    obtain ⟨k₀, hk₀, hk₀g⟩ := high_G_mate hc hph a (by omega)
    have := entry_zero_high_G hc hph σ hσ hδ hk₀ a hk₀g (Sum.inr b)
      (by simp only [inPos, Sum.elim_inr]; omega)
    exact hne' this
  · by_contra hlt
    obtain ⟨k₀, hk₀, hk₀g⟩ := high_G_mate hc hph b (by omega)
    have := entry_zero_high_G hc hph σ hσ hδ hk₀ b hk₀g (Sum.inr a)
      (by simp only [inPos, Sum.elim_inr]; omega)
    exact hne this

end SkewRibbonRecognition.Comparison

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

attribute [local instance] Classical.propDecidable

/-- **The coface head bound at `δ < 0`** (`ph:coface-data`: `N_J + δ − j > v`, hence `j − δ < r`,
and the swapped row for `k`).  The one named residual of the `δ < 0` private gate. -/
def HeadBoundNeg : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t j k : ℤ),
    BranchCtx n F H χ ψ L → L.μ.case = .d → 0 < L.w → L.δ < 0 → L.μ.IsPhases s t →
    ActiveGGAt L s t j k → j - L.δ < L.μ.period ∧ k - L.δ < L.μ.period

/-- **`PrivateAtActiveNeg` from the head bound**: the ranges `v < j, k` are `OutsideG`, `j, k < r`
is `active_lt_period`, `v < j − δ` is `δ < 0`. -/
theorem privateAtActiveNeg_of_head (hHead : HeadBoundNeg)
    (hCur : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
      BranchCtx n F H χ ψ L → CurrentEq L) : PrivateAtActiveNeg := by
  intro n F H χ ψ L s t j k hb hc hw hδ hph0 hAct
  obtain ⟨hjd, hkd⟩ := hHead n F H χ ψ L s t j k hb hc hw hδ hph0 hAct
  obtain ⟨σ, hσ, a, b, ha, hb', hne0⟩ := hAct
  have hAct' : ActiveGGAt L s t j k := ⟨σ, hσ, a, b, ha, hb', hne0⟩
  have hs1 : 0 ≤ s := by have := hph0.1; omega
  have ht0 := hph0.2.2.1
  lift s to ℕ using hs1
  lift t to ℕ using ht0
  have hW : L.μ.W.Nonempty := nonempty_of_mixed L.legal (Or.inr hc)
  have hph : L.μ.HasPhases (s : ℤ) (t : ℤ) := Or.inr ⟨hW, hph0⟩
  have nl := mixedListFacts hc hph
  simp only [Int.toNat_natCast] at hσ hne0
  have hσ' : listOf (landingColsMix L s t) (landingRows L).card σ = s := hσ
  have hfine : partialField (inFine L (Sum.inr b)) (fineMixedF L t L.μ.period.toNat L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (Sum.inr a)) ≠ 0 := by
    intro h0
    apply hne0
    rw [firstMatrix_mixed_fine hc hph σ hσ' (Sum.inr a) (Sum.inr b), h0, map_zero]
  obtain ⟨hlt1, hlt2⟩ := active_lt_period hb (hCur n F H χ ψ L hb) hc hph0 σ hσ' hδ a b hfine
  have hva := (Finset.mem_Ioo.mp (Finset.mem_filter.mp a.2).1).1
  have hvb := (Finset.mem_Ioo.mp (Finset.mem_filter.mp b.2).1).1
  subst ha hb'
  exact ⟨hva, hvb, by omega, by omega, hlt1, hlt2, hjd, hkd⟩

/-- **The head bound from the two `ph:CF0` equations.**  `mixed_children` for the pair `(k, k + ε)`
gives `bN = N - (k + ε) < r`, and `N - (k + ε) = j - δ` on the weight line; the second equation
(constant `-c`) gives `k - δ < r`.  Valid for either sign of `δ`. -/
theorem headBound_of_CF0 {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℤ}
    (hph : μ.HasPhases s t) {δ j k : ℤ} (hjk : j + k = μ.period + s + t + δ)
    (hcf : MixedCF0 μ s t j k) : j - δ < μ.period ∧ k - δ < μ.period := by
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨c, hjY, hkY, hvj, hvk, hvak, hakN, hbk, hvaj, hajN, hbj, hek, hej⟩ := hcf
  obtain ⟨S, T, NW, DW, PiG, PiQ, H, L, bN, kN, ξ, e1, -, -, -, -, -, -, hbp, -⟩ :=
    mixed_children hl hc hph hkY hvk hvak hakN hbk hek
  obtain ⟨S', T', NW', DW', PiG', PiQ', H', L', bN', kN', ξ', e1', -, -, -, -, -, -, hbp', -⟩ :=
    mixed_children hl hc hph hjY hvj hvaj hajN hbj hej
  constructor <;> omega

/-- **`ph:CF0` at `δ < 0`**: the two coface equations at every active pair on the line.  Superseded
by `MixedCF0NegLine`, which carries the weight line as output. -/
def MixedCF0Neg : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t j k : ℤ),
    BranchCtx n F H χ ψ L → L.μ.case = .d → 0 < L.w → L.δ < 0 → L.μ.IsPhases s t →
    ActiveGGAt L s t j k → MixedCF0 L.μ s t j k

/-- Superseded by `headBoundNeg_of_CF0'` (this one takes `MixedActiveOnLine`). -/
theorem headBoundNeg_of_CF0 (hCF : MixedCF0Neg) (hLine : MixedActiveOnLine) : HeadBoundNeg := by
  intro n F H χ ψ L s t j k hb hc hw hδ hph0 hAct
  have hW : L.μ.W.Nonempty := nonempty_of_mixed L.legal (Or.inr hc)
  exact headBound_of_CF0 L.legal hc (Or.inr ⟨hW, hph0⟩) (hLine n F H χ ψ L hb hc s t j k hAct)
    (hCF n F H χ ψ L s t j k hb hc hw hδ hph0 hAct)

/-- **`ph:CF0` at `δ < 0` with the weight line as output**, as `MixedCF0Input` does at `δ > 0`.
Supersedes `MixedCF0Neg` + `MixedActiveOnLine`. -/
def MixedCF0NegLine : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t j k : ℤ),
    BranchCtx n F H χ ψ L → L.μ.case = .d → 0 < L.w → L.δ < 0 → L.μ.IsPhases s t →
    ActiveGGAt L s t j k →
      j + k = L.μ.period + s + t + L.δ ∧ MixedCF0 L.μ s t j k

/-- `HeadBoundNeg` from `ph:CF0` at `δ < 0` (line included), with no `MixedActiveOnLine`. -/
theorem headBoundNeg_of_CF0' (hCF : MixedCF0NegLine) : HeadBoundNeg := by
  intro n F H χ ψ L s t j k hb hc hw hδ hph0 hAct
  have hW : L.μ.W.Nonempty := nonempty_of_mixed L.legal (Or.inr hc)
  obtain ⟨hl, hcf⟩ := hCF n F H χ ψ L s t j k hb hc hw hδ hph0 hAct
  exact headBound_of_CF0 L.legal hc (Or.inr ⟨hW, hph0⟩) hl hcf

end SkewRibbonRecognition
