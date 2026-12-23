/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.OrdPinWire2

/-!
# The genuine order-zero clock in the ordinary row

Formalizes the order-zero clock correction in `ph:gradient`, retaining both
denominator terms when taking outside derivatives after substitution.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial PowerSeries SkewGluing Endpoints
attribute [local instance] Classical.propDecidable
noncomputable local instance (priority := 2000) pgAlg {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData}

/-- The moving part of the neutral order-zero ordinary response is the actual denominator pin. -/
private def OrdinaryZeroClock (L : LandingData) (s t : ℕ) (o : OutIn L) : Prop :=
  ∃ a : CoordField (LandingCoords L),
    wholeTwistMap L s (fineF L t L.μ.period.toNat s L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) 0 o) =
      PowerSeries.C a + PowerSeries.C (fineMap L (partialField (inFine L o)
        (fineGz L t (L.δ + t)))) * clockSeries L s

private theorem ordinary_zero_clock_with_mates {s t : ℕ} (bd : OrdLandingBundle L s t)
    [hPne : Nonempty (OutsideP L.μ.E L.μ.width)] [hGne : Nonempty (OutsideG L.μ.E L.μ.width)]
    (hPP : ∀ p p' : OutsideP L.μ.E L.μ.width,
      fineA t L.μ.period.toNat s L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card) (.inl p) (.inl p') = 0)
    (hGG : ∀ g g' : OutsideG L.μ.E L.μ.width,
      fineA t L.μ.period.toNat s L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card) (.inr g) (.inr g') = 0)
    (nl : NatListFacts L s t) (htv : t ≤ L.μ.width) (o' : OutIn L) :
    OrdinaryZeroClock L s t o' := by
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
    rw [dite_eq_left hk]
    exact Classical.choose_spec (bd.mates.lowP k₀ (Finset.mem_erase.mp hk).2
      (Finset.mem_erase.mp hk).1)
  obtain ⟨mG, hmG⟩ : ∃ mG : ℕ → OutsideG L.μ.E L.μ.width,
      ∀ k₀ ∈ lowGPositions L t, (mG k₀).val.toNat = L.μ.period.toNat + k₀ := by
    refine ⟨fun k₀ => if h : k₀ ∈ lowGPositions L t then
      Classical.choose (bd.mates.lowG k₀ h) else hGne.some, fun k₀ hk => ?_⟩
    beta_reduce
    rw [dite_eq_left hk]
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
  unfold OrdinaryZeroClock
  rcases o' with p | g
  · obtain ⟨q, hq, -⟩ := fineF_zero_inl_decomp bd.lists bd.hD bd.hin bd.mates bd.hs hF2 hA1 bd.h0
      mP mG hmP hmG p
    have hd : partialField (inFine L (.inl p : OutIn L)) (fineGz L t (L.δ + t)) = 0 :=
      partialField_fineGz_nonG _ (eulerSet_disjoint_gSet t (outPC_mem_eulerSet p)) _
    rw [hq, hd]
    simpa [TwistConst] using hlow.add (TwistConst.rat q)
  · by_cases hpos : (inPos L (.inr g) : ℤ) = L.δ + t
    · have hBX : ∀ b, B b ∈ betaX L.μ.E := fun b => by
        rw [hB, ← nl.hB b]; exact (ordinary_pin_list_hyps nl).1 b
      have hCY : ∀ y : ℤ, y ∈ betaY L.μ.E → 0 ≤ y → y < L.μ.period.toNat → y ≠ t →
          ∃ c, C c = y := by
        intro y hy h0 hr ht
        obtain ⟨c, hc⟩ := (ordinary_pin_list_hyps nl).2 y hy h0 hr ht
        exact ⟨c, by rw [hC, ← nl.hC c]; exact hc⟩
      have h := fineF_zero_inr_pin bd.hs htv B C bd.lists bd.hD hBX hCY g hpos
      have hd : (L.δ + (t : ℤ)) = (g.val.toNat : ℤ) := hpos.symm
      refine ⟨0, ?_⟩
      change wholeTwistMap L s (fineF L t L.μ.period.toNat s L.δ B C 0 (.inr g)) = _
      rw [h, wholeTwistMap_clock, show inFine L (.inr g) = (outGC g : FineCoords L) from rfl,
        partialField_fineGz_outG, ite_eq_left hd, map_one, map_one, one_mul, map_zero, zero_add]
    · obtain ⟨q, hq, hq0⟩ := fineF_zero_inr_decomp bd.lists bd.hD bd.hin bd.mates bd.hs hF2 hA1 bd.h0
        mP mG hmP hmG g
      have hd : L.δ + (t : ℤ) ≠ (g.val.toNat : ℤ) := fun h => hpos h.symm
      rw [hq, hq0 hpos, Rat.cast_zero, zero_mul, add_zero,
        show inFine L (.inr g) = (outGC g : FineCoords L) from rfl,
        partialField_fineGz_outG, ite_eq_right hd, map_zero, map_zero, zero_mul]
      simpa [TwistConst] using hlow

private theorem ordinary_zero_clock {s t : ℕ} (bd : OrdLandingBundle L s t) (hs : 1 ≤ s)
    (hPP : ∀ p p' : OutsideP L.μ.E L.μ.width,
      fineA t L.μ.period.toNat s L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card) (.inl p) (.inl p') = 0)
    (hGG : ∀ g g' : OutsideG L.μ.E L.μ.width,
      fineA t L.μ.period.toNat s L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card) (.inr g) (.inr g') = 0)
    (nl : NatListFacts L s t) (htv : t ≤ L.μ.width) (o : OutIn L) : OrdinaryZeroClock L s t o := by
  classical
  rcases isEmpty_or_nonempty (OutsideG L.μ.E L.μ.width) with h | h
  · rcases o with p | g
    · obtain ⟨q, hq⟩ := fineF_zero_inl_const_of_noG bd hPP p
      unfold OrdinaryZeroClock
      have hd : partialField (inFine L (.inl p : OutIn L)) (fineGz L t (L.δ + t)) = 0 :=
        partialField_fineGz_nonG _ (eulerSet_disjoint_gSet t (outPC_mem_eulerSet p)) _
      rw [hq, hd]
      simpa [TwistConst] using TwistConst.rat (L := L) (s := s) q
    · exact (IsEmpty.false g).elim
  · have := outsideP_nonempty bd.mates hs
    exact ordinary_zero_clock_with_mates bd hPP hGG nl htv o

private theorem wholeConst_with_zero_clock {k : ℕ} (s t : ℕ) (δ : ℤ) (B C : Fin k → ℤ)
    (n : ℕ) (hn : 2 ≤ n) (o : OutIn L)
    (hFm : ∀ m : ℕ, 2 ≤ m → m ≤ n → fineF L t L.μ.period.toNat s δ B C (m : ℤ) o = 0)
    (d₀ : CoordField (LandingCoords L))
    (hF0 : ∀ j : ℕ, 1 ≤ j → PowerSeries.coeff j (wholeTwistMap L s
      (fineF L t L.μ.period.toNat s δ B C 0 o)) = d₀ * PowerSeries.coeff j (clockSeries L s))
    (c : ℚ) (hB : fineB t L.μ.period.toNat s δ B C o = (c : CoordField (FineCoords L)) *
      coordElt (clockCoord L s)) :
    wholeConst L s t δ B C n o = d₀ * PowerSeries.coeff n (clockSeries L s) +
      (c : CoordField (LandingCoords L)) * PowerSeries.coeff (n - 1) (clockSeries L s) := by
  unfold wholeConst
  have hh : (0 : ℕ) ∈ (Finset.range (n + 1)).erase 1 := by simp
  rw [Finset.sum_eq_single_of_mem 0 hh (fun m hm hm0 => by
      rw [Finset.mem_erase, Finset.mem_range] at hm
      rw [hFm m (by omega) (by omega), map_zero, map_zero]), Nat.sub_zero, Nat.cast_zero,
    hF0 n (by omega), hB, map_mul, wholeTwistMap_clock]
  obtain ⟨a, ha⟩ := TwistConst.rat (L := L) (s := s) c
  have he : a = (c : CoordField (LandingCoords L)) := by
    have h := congrArg PowerSeries.constantCoeff ha
    rw [constantCoeff_wholeTwistMap, PowerSeries.constantCoeff_C, map_ratCast] at h
    exact h.symm
  rw [ha, he, PowerSeries.coeff_C_mul]

/-- The two genuine moving intercept terms, including the order-zero contact when it lands
outside the mark. -/
theorem wholeConst_ordinary_all_phases {s t : ℕ} (bd : OrdLandingBundle L s t)
    (nl : NatListFacts L s t)
    (hPP : ∀ p p' : OutsideP L.μ.E L.μ.width,
      fineA t L.μ.period.toNat s L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card) (.inl p) (.inl p') = 0)
    (hGG : ∀ g g' : OutsideG L.μ.E L.μ.width,
      fineA t L.μ.period.toNat s L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card) (.inr g) (.inr g') = 0)
    (hs1 : 1 ≤ s)
    (htv : t ≤ L.μ.width)
    (hnum : (L.μ.width : ℤ) ≤ s + L.δ)
    (n : ℕ) (hn2 : 2 ≤ n) (hnM : n ≤ L.M) (o' : OutIn L) :
    wholeConst L s t L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card) n o' =
      fineMap L (partialField (inFine L o') (fineGz L t (L.δ + t))) *
        PowerSeries.coeff n (clockSeries L s) +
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
  let d₀ := fineMap L (partialField (inFine L o') (fineGz L t (L.δ + t)))
  have hF0 : ∀ j : ℕ, 1 ≤ j →
      PowerSeries.coeff j (wholeTwistMap L s (fineF L t L.μ.period.toNat s L.δ B C 0 o')) =
        d₀ * PowerSeries.coeff j (clockSeries L s) := by
    intro j hj
    obtain ⟨a, ha⟩ := ordinary_zero_clock bd hs1 hPP hGG nl htv o'
    change wholeTwistMap L s (fineF L t L.μ.period.toNat s L.δ B C 0 o') =
      PowerSeries.C a + PowerSeries.C d₀ * clockSeries L s at ha
    rw [ha, map_add, PowerSeries.coeff_C, ite_eq_right (by omega), zero_add, PowerSeries.coeff_C_mul]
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
    rw [ite_eq_left (by omega)]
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
    have := wholeConst_with_zero_clock s t L.δ B C n hn2 (.inl p) hFm d₀ hF0 0 hb0
    rw [this, show inFine L (.inl p : OutIn L) = outPC p from rfl,
      partialField_outPC_coeff_fineBaseG, map_zero]; simp [d₀, inFine]
  · by_cases hp : (L.μ.period.toNat : ℤ) + t - (g.val.toNat : ℤ) + L.δ = 0
    · have hb1 : fineB t L.μ.period.toNat s L.δ B C (.inr g) = ((1 : ℚ) : CoordField (FineCoords L)) *
          coordElt (clockCoord L s) := by
        rw [Rat.cast_one, one_mul]
        exact fineB_inr_pin bd.hs htv B C bd.lists bd.hD hBX hCY g hp
      have := wholeConst_with_zero_clock s t L.δ B C n hn2 (.inr g) hFm d₀ hF0 1 hb1
      rw [this, show inFine L (.inr g : OutIn L) = outGC g from rfl,
        partialField_outGC_coeff_fineBaseG, ite_eq_left (by omega)]
      simp [d₀, inFine]
    · have hb0 : fineB t L.μ.period.toNat s L.δ B C (.inr g) = ((0 : ℚ) : CoordField (FineCoords L)) *
          coordElt (clockCoord L s) := by
        rw [Rat.cast_zero, zero_mul]
        exact fineB_inr_eq_zero bd.lists bd.hD bd.hin bd.mates bd.hs hF2 hA1 bd.hb g hp
      have := wholeConst_with_zero_clock s t L.δ B C n hn2 (.inr g) hFm d₀ hF0 0 hb0
      rw [this, show inFine L (.inr g : OutIn L) = outGC g from rfl,
        partialField_outGC_coeff_fineBaseG, ite_eq_right (by omega)]
      simp [d₀, inFine]

end SkewRibbonRecognition.Comparison
