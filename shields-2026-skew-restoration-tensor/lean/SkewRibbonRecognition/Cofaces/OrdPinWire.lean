-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdPinWire.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdPinWire.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdPinWire.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdPinFacts
import SkewRibbonRecognition.Comparison.OrdPinConst
import SkewRibbonRecognition.Comparison.SplMid
import SkewRibbonRecognition.Comparison.SplFineF0Pin
import SkewRibbonRecognition.Comparison.SplD0Subst

/-!
# The order-zero response substitutes to a constant

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: a field element is
*twist-constant* when `wholeTwistMap` sends it to a constant series.  Rational constants and
coordinates other than the clock are twist-constant, and so are their sums and products, hence
`lowLin` whenever the first-matrix entries on the mates are rational.

* `TwistConst`: the predicate and its closure properties.
* `twistConst_fineF_zero`: `F_0` of an ordinary landing is twist-constant.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial PowerSeries SkewGluing Endpoints

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgOPW {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData}

/-- The element substitutes to a constant series. -/
def TwistConst (L : LandingData) (s : ℕ) (f : CoordField (FineCoords L)) : Prop :=
  ∃ a : CoordField (LandingCoords L), wholeTwistMap L s f = PowerSeries.C a

theorem TwistConst.add {s : ℕ} {f g : CoordField (FineCoords L)} (hf : TwistConst L s f)
    (hg : TwistConst L s g) : TwistConst L s (f + g) := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩

theorem TwistConst.mul {s : ℕ} {f g : CoordField (FineCoords L)} (hf : TwistConst L s f)
    (hg : TwistConst L s g) : TwistConst L s (f * g) := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hg
  exact ⟨a * b, by rw [map_mul, ha, hb, map_mul]⟩

theorem TwistConst.zero {s : ℕ} : TwistConst L s (0 : CoordField (FineCoords L)) :=
  ⟨0, by rw [map_zero, map_zero]⟩

theorem TwistConst.sum {s : ℕ} {ι : Type*} (S : Finset ι) (f : ι → CoordField (FineCoords L))
    (h : ∀ i ∈ S, TwistConst L s (f i)) : TwistConst L s (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (TwistConst.zero (L := L) (s := s))
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem TwistConst.rat {s : ℕ} (q : ℚ) : TwistConst L s (q : CoordField (FineCoords L)) := by
  refine ⟨(q : CoordField (LandingCoords L)), ?_⟩
  have e : (wholeTwistMap L s).comp (algebraMap ℚ (CoordField (FineCoords L))) =
      PowerSeries.C.comp (algebraMap ℚ (CoordField (LandingCoords L))) := RingHom.ext_rat _ _
  have h1 : (q : CoordField (FineCoords L)) = algebraMap ℚ _ q := by simp
  have h2 : (q : CoordField (LandingCoords L)) = algebraMap ℚ _ q := by simp
  rw [h1, h2]
  exact congrArg (fun f => f q) e

theorem TwistConst.coord {s : ℕ} (c : FineCoords L) (hc : c ≠ clockCoord L s) :
    TwistConst L s (coordElt c) :=
  ⟨coordElt (fineEmb L c), by rw [wholeTwistMap_coordElt]; unfold wholeCoord; rw [if_neg hc, add_zero]⟩

/-- **`F_0` of an ordinary landing is twist-constant**, given the pure blocks (`PP = GG = 0`) and
that no outside denominator sits at the input position `δ + t`. -/
theorem twistConst_fineF_zero {s t : ℕ} (bd : OrdLandingBundle L s t)
    [hPne : Nonempty (OutsideP L.μ.E L.μ.width)] [hGne : Nonempty (OutsideG L.μ.E L.μ.width)]
    (hPP : ∀ p p' : OutsideP L.μ.E L.μ.width,
      fineA t L.μ.period.toNat s L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card) (.inl p) (.inl p') = 0)
    (hGG : ∀ g g' : OutsideG L.μ.E L.μ.width,
      fineA t L.μ.period.toNat s L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card) (.inr g) (.inr g') = 0)
    (hδt : L.δ + t ≤ (L.μ.width : ℤ)) (o' : OutIn L) :
    TwistConst L s (fineF L t L.μ.period.toNat s L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) 0 o') := by
  classical
  set B := listOf (landingRows L) (landingRows L).card with hB
  set C := listOf (landingColsOrd L t) (landingRows L).card with hC
  have hA1 : ∀ o j j', partialField (inFine L j') (fineA t L.μ.period.toNat s L.δ B C o j) = 0 :=
    fun o j j' => bd.fb.hess o j j'
  have hF2 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s L.δ B C 2 o) = 0 :=
    fun o j => by
      rcases lt_or_eq_of_le (show 2 ≤ L.M by have := L.span_ge; unfold LandingData.M; omega) with h2 | h2
      · exact bd.fb.mid 2 le_rfl (by exact_mod_cast h2) o j
      · have := bd.fb.top o
        rw [← h2] at this
        rw [show ((2 : ℕ) : ℤ) = 2 by norm_num] at this
        rw [this, map_zero]
  obtain ⟨mP, hmP⟩ : ∃ mP : ℕ → OutsideP L.μ.E L.μ.width,
      ∀ k₀ ∈ (lowPPositions L).erase s, (mP k₀).val.toNat = L.μ.period.toNat + k₀ := by
    refine ⟨fun k₀ => if h : k₀ ∈ (lowPPositions L).erase s then
      Classical.choose (bd.mates.lowP k₀ (Finset.mem_erase.mp h).2 (Finset.mem_erase.mp h).1)
      else hPne.some, fun k₀ hk => ?_⟩
    beta_reduce
    rw [dif_pos hk]
    exact Classical.choose_spec (bd.mates.lowP k₀ (Finset.mem_erase.mp hk).2
      (Finset.mem_erase.mp hk).1)
  obtain ⟨mG, hmG⟩ : ∃ mG : ℕ → OutsideG L.μ.E L.μ.width,
      ∀ k₀ ∈ lowGPositions L t, (mG k₀).val.toNat = L.μ.period.toNat + k₀ := by
    refine ⟨fun k₀ => if h : k₀ ∈ lowGPositions L t then
      Classical.choose (bd.mates.lowG k₀ h) else hGne.some, fun k₀ hk => ?_⟩
    beta_reduce
    rw [dif_pos hk]
    exact Classical.choose_spec (bd.mates.lowG k₀ hk)
  -- the linearization is twist-constant
  have hlow : TwistConst L s (lowLin L s t L.δ B C mP mG o') := by
    unfold lowLin
    refine TwistConst.add (TwistConst.sum _ _ fun k₀ hk => ?_) (TwistConst.sum _ _ fun k₀ hk => ?_)
    · refine TwistConst.mul ?_ (TwistConst.coord _ ?_)
      · rcases o' with p | g
        · rw [hPP]; exact TwistConst.zero
        · -- `A(g, p) = -A(p, g)` is a rational constant
          have hsk := bd.skew (Sum.inr g) (Sum.inl (mP k₀))
          obtain ⟨q, hq⟩ := fineA_PG_rat bd.hs bd.hD bd.hAvan (mP k₀) g
          have : fineA t L.μ.period.toNat s L.δ B C (.inr g) (.inl (mP k₀)) = -(q : _) := by
            unfold fineA
            rw [hsk]
            have := hq
            unfold fineA at this
            rw [this]
          rw [this]
          simpa using TwistConst.rat (L := L) (s := s) (-q)
      · intro h
        have : (lowPC k₀ : FineCoords L) = clockCoord L s := h
        have hk0 : k₀ = s := by simpa [lowPC, clockCoord] using this
        exact (Finset.mem_erase.mp hk).1 hk0
    · refine TwistConst.mul ?_ (TwistConst.coord _ ?_)
      · rcases o' with p | g
        · obtain ⟨q, hq⟩ := fineA_PG_rat bd.hs bd.hD bd.hAvan p (mG k₀)
          rw [hq]; exact TwistConst.rat q
        · rw [hGG]; exact TwistConst.zero
      · intro h
        have : (lowGC k₀ : FineCoords L) = clockCoord L s := h
        simp [lowGC, clockCoord] at this
  rcases o' with p | g
  · obtain ⟨q, hq, -⟩ := fineF_zero_inl_decomp bd.lists bd.hD bd.hin bd.mates bd.hs hF2 hA1 bd.h0
      mP mG hmP hmG p
    rw [hq]
    exact hlow.add (TwistConst.rat q)
  · obtain ⟨q, hq, hq0⟩ := fineF_zero_inr_decomp bd.lists bd.hD bd.hin bd.mates bd.hs hF2 hA1 bd.h0
      mP mG hmP hmG g
    have hpos : (inPos L (.inr g : OutIn L) : ℤ) ≠ L.δ + t := by
      have : (inPos L (.inr g : OutIn L) : ℤ) = (g.val.toNat : ℤ) := rfl
      have hg0 : (L.μ.width : ℤ) < g.val := outsidePosG_gt L g
      omega
    have hq' := hq0 hpos
    rw [hq, hq']
    simpa using hlow

/-- **A denominator coordinate moves the denominator coefficient at its own position only.** -/
theorem partialField_outGC_coeff_fineBaseG (t N : ℕ) (g0 : OutsideG L.μ.E L.μ.width) :
    partialField (outGC g0 : FineCoords L) ((fineBaseG L t).coeff N)
      = if N = g0.val.toNat then 1 else 0 := by
  classical
  rw [coeff_fineBaseG]
  simp only [map_add, map_sum, partialField_coordElt, apply_ite (partialField (outGC g0 : FineCoords L)), map_zero]
  have h1 : ∀ x : ℕ, (outGC g0 : FineCoords L) ≠ lowGC x := fun x => by simp [outGC, lowGC]
  have h2 : ∀ x : OutsideG L.μ.E L.μ.width, ((outGC g0 : FineCoords L) = outGC x) ↔ g0 = x :=
    fun x => by simp [outGC]
  simp only [Derivation.map_one_eq_zero, ite_self, h1, if_false, ite_self, h2]
  simp only [Finset.sum_const_zero, zero_add, add_zero]
  rw [Finset.sum_eq_single g0]
  · by_cases h : N = g0.val.toNat <;> simp [h]
  · intro g _ hg
    have : ¬ g0 = g := fun h => hg h.symm
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- A numerator coordinate does not move the denominator coefficients. -/
theorem partialField_outPC_coeff_fineBaseG (t N : ℕ) (p0 : OutsideP L.μ.E L.μ.width) :
    partialField (outPC p0 : FineCoords L) ((fineBaseG L t).coeff N) = 0 := by
  classical
  rw [coeff_fineBaseG]
  simp only [map_add, map_sum, partialField_coordElt, apply_ite (partialField (outPC p0 : FineCoords L)),
    map_zero]
  have h1 : ∀ x : ℕ, (outPC p0 : FineCoords L) ≠ lowGC x := fun x => by simp [outPC, lowGC]
  have h2 : ∀ x : OutsideG L.μ.E L.μ.width, (outPC p0 : FineCoords L) ≠ outGC x :=
    fun x => by simp [outPC, outGC]
  simp [Derivation.map_one_eq_zero, h1, h2]

/-- **The constant of the whole response at the order `n ≥ 2` of an ordinary landing.** -/
theorem wholeConst_ordinary_landing {s t : ℕ} (bd : OrdLandingBundle L s t)
    (nl : NatListFacts L s t)
    (hT : ∀ o'' : OutIn L, TwistConst L s (fineF L t L.μ.period.toNat s L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) 0 o''))
    (htv : t ≤ L.μ.width)
    (hnum : (L.μ.width : ℤ) ≤ s + L.δ)
    (n : ℕ) (hn2 : 2 ≤ n) (hnM : n ≤ L.M) (o' : OutIn L) :
    wholeConst L s t L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card) n o' =
      fineMap L (partialField (inFine L o') (fineGz L t (L.μ.period.toNat + L.δ + t))) *
        PowerSeries.coeff (n - 1) (clockSeries L s) := by
  classical
  set B := listOf (landingRows L) (landingRows L).card with hB
  set C := listOf (landingColsOrd L t) (landingRows L).card with hC
  have hrM : 3 ≤ L.M := L.span_ge
  obtain ⟨hr1, hsp⟩ := period_span L.legal
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hwr : (L.w : ℤ) < L.μ.period.toNat := by rw [hrz]; exact L.w_lt
  have hδw : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hA1 : ∀ o j j', partialField (inFine L j') (fineA t L.μ.period.toNat s L.δ B C o j) = 0 :=
    fun o j j' => bd.fb.hess o j j'
  have hOut : ∀ m : ℤ, 2 ≤ m → m ≤ L.M → ∀ i j, partialField (inFine L j)
      (fineF L t L.μ.period.toNat s L.δ B C m i) = 0 := fun m h2 hm i j => by
    rcases hm.lt_or_eq with h' | h'
    · exact bd.fb.mid m h2 h' i j
    · rw [h', bd.fb.top i, map_zero]
  have hF2 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s L.δ B C 2 o) = 0 :=
    fun o j => hOut 2 le_rfl (by exact_mod_cast (by omega : 2 ≤ L.M)) o j
  have hpos : ∀ o : OutIn L, (inPos L o : ℤ) < (L.μ.period.toNat : ℤ) + L.μ.width := by
    intro o
    rcases o with p | g
    · have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp p.2).1).2
      show (p.val.toNat : ℤ) < _
      rw [hrz]; omega
    · have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1).2
      show (g.val.toNat : ℤ) < _
      rw [hrz]; omega
  have hFm : ∀ m : ℕ, 2 ≤ m → m ≤ n →
      fineF L t L.μ.period.toNat s L.δ B C (m : ℤ) o' = 0 := fun m hm hmn => by
    rcases (show m ≤ L.M by omega).lt_or_eq with hlt | heq
    · exact fineF_mid_eq_zero bd.lists bd.hD bd.hin bd.mates bd.hs m
        (fun o j => hOut m (by exact_mod_cast hm) (by exact_mod_cast hlt.le) o j)
        (fun o j => hOut ((m : ℤ) + 1) (by omega) (by exact_mod_cast hlt) o j) o'
        (mid_weight_hyps o' m hm hδw hwr (hpos o'))
    · rw [heq]; exact bd.fb.top o'
  have hF0 : ∀ j : ℕ, 1 ≤ j →
      PowerSeries.coeff j (wholeTwistMap L s (fineF L t L.μ.period.toNat s L.δ B C 0 o')) = 0 := by
    intro j hj
    obtain ⟨a, ha⟩ := hT o'
    rw [ha, PowerSeries.coeff_C, if_neg (by omega)]
  have hBX : ∀ b, B b ∈ betaX L.μ.E := fun b => by
    rw [hB, ← nl.hB b]; exact (ordinary_pin_list_hyps nl).1 b
  have hCY : ∀ y : ℤ, y ∈ betaY L.μ.E → 0 ≤ y → y < L.μ.period.toNat → y ≠ t →
      ∃ c, C c = y := fun y hy h0 hr ht => by
    obtain ⟨c, hc⟩ := (ordinary_pin_list_hyps nl).2 y hy h0 hr ht
    exact ⟨c, by rw [hC, ← nl.hC c]; exact hc⟩
  have hGcoef : ∀ N : ℕ, (N : ℤ) = L.μ.period.toNat + L.δ + t →
      fineGz L t (L.μ.period.toNat + L.δ + t) = (fineBaseG L t).coeff N := by
    intro N hN
    unfold fineGz
    rw [if_pos (by omega)]
    congr 1; omega
  have hNnn : 0 ≤ (L.μ.period.toNat : ℤ) + L.δ + t := by omega
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℤ) = L.μ.period.toNat + L.δ + t := ⟨_, Int.toNat_of_nonneg hNnn⟩
  rw [hGcoef N hN]
  rcases o' with p | g
  · have hb0 : fineB t L.μ.period.toNat s L.δ B C (.inl p) = ((0 : ℚ) : CoordField (FineCoords L)) *
        coordElt (clockCoord L s) := by
      rw [Rat.cast_zero, zero_mul]
      refine fineB_inl_eq_zero bd.lists bd.hD bd.hin bd.mates bd.hs hF2 hA1 bd.hb p ?_
      have hp := (Finset.mem_Ioo.mp (Finset.mem_filter.mp p.2).1).2
      show (s : ℤ) + L.μ.period.toNat + L.δ - (p.val.toNat : ℤ) ≠ 0
      rw [hrz]; omega
    have := wholeConst_eq_of_pins s t L.δ B C n hn2 (.inl p) hFm hF0 0 hb0
    rw [this, show inFine L (.inl p : OutIn L) = outPC p from rfl,
      partialField_outPC_coeff_fineBaseG, map_zero]; simp
  · by_cases hp : (L.μ.period.toNat : ℤ) + t - (g.val.toNat : ℤ) + L.δ = 0
    · have hb1 : fineB t L.μ.period.toNat s L.δ B C (.inr g) = ((1 : ℚ) : CoordField (FineCoords L)) *
          coordElt (clockCoord L s) := by
        rw [Rat.cast_one, one_mul]
        exact fineB_inr_pin bd.hs htv B C bd.lists bd.hD hBX hCY g hp
      have := wholeConst_eq_of_pins s t L.δ B C n hn2 (.inr g) hFm hF0 1 hb1
      rw [this, show inFine L (.inr g : OutIn L) = outGC g from rfl,
        partialField_outGC_coeff_fineBaseG, if_pos (by omega)]
      simp
    · have hb0 : fineB t L.μ.period.toNat s L.δ B C (.inr g) = ((0 : ℚ) : CoordField (FineCoords L)) *
          coordElt (clockCoord L s) := by
        rw [Rat.cast_zero, zero_mul]
        exact fineB_inr_eq_zero bd.lists bd.hD bd.hin bd.mates bd.hs hF2 hA1 bd.hb g hp
      have := wholeConst_eq_of_pins s t L.δ B C n hn2 (.inr g) hFm hF0 0 hb0
      rw [this, show inFine L (.inr g : OutIn L) = outGC g from rfl,
        partialField_outGC_coeff_fineBaseG, if_neg (by omega)]
      simp

end SkewRibbonRecognition.Comparison
