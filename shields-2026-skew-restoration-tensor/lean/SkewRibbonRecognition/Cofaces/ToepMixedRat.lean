-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedRat.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedRat.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedRat.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepMixedWeight
import SkewRibbonRecognition.Comparison.LandingMixed6Fine
import SkewRibbonRecognition.Comparison.PairWeightLine
import SkewRibbonRecognition.Comparison.LandingMixed5Whole
import SkewRibbonRecognition.Comparison.LandingMixed6Mates

/-!
# The `GG` entries of the first matrix of a mixed fine series are rational

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:finite-block` and
`ph:two-copy-equation`, on the mixed fine series.  With the second outside derivatives of `F_1` and
the outside derivatives of `F_2` zero, a coordinate that does not move the fine alphabet leaves
`F_n` alone, every low coordinate other than the clock `G'_s` moves `F_n` as its high mate moves
`F_{n+1}`, and so every entry of the first matrix is stationary along every coordinate but the
clock.  An entry on the weight line `i_o + i_j = s + r + δ + t` has weight `0`, so the clock
variation vanishes as well (the clock has weight `s - t ≠ 0`), and the entry is a rational constant.

* `partialField_fineMixedF_of_nonmoving`: a coordinate off the alphabet leaves `F_n` alone.
* `partialField_lowG_fineMixedF`: the mate alias of a low denominator coordinate.
* `fineMixedA_partial_vanish`: every entry is stationary along the non-clock coordinates.
* `fineMixedA_rat_of_weight_zero`: an entry on the weight line is a rational constant.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgTMR {ι : Type*} :
    Algebra ℚ (CoordField ι) := OreLocalization.instAlgebra

variable {L : LandingData} {t : ℕ} {k : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ}

/-- **A coordinate off the fine alphabet leaves every mixed fine response alone.** -/
theorem partialField_fineMixedF_of_nonmoving (hl : MixedWholeLists L B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ)
    (c : FineCoords L) (hE : c ∉ eulerSet L) (hG : c ∉ gSet L t) (σ : Fin k) (n : ℤ)
    (o : OutIn L) :
    partialField c (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ n o) = 0 := by
  have h0 := serDer_partialField_fineH_zero (t := t) c hE hG
  have key : ∀ m : ℤ, partialField c (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ (m + 1) o)
      = partialField c (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ m o) := fun m =>
    partialField_fineMixedF_alias hl hD hin c c 0 0 (by rw [h0]; simp) (by rw [h0]; simp) σ m o
  have base : ∀ m : ℤ, m < 0 →
      partialField c (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ m o) = 0 := fun m hm => by
    unfold fineMixedF coeffZ
    rw [if_pos hm, map_zero]
  have step : ∀ m : ℕ,
      partialField c (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ ((m : ℤ) - 1) o) = 0 := by
    intro m
    induction m with
    | zero => exact base _ (by norm_num)
    | succ m ih =>
      have := key ((m : ℤ) - 1)
      rw [show ((m : ℤ) - 1 + 1) = (((m + 1 : ℕ) : ℤ) - 1) by push_cast; ring] at this
      rw [this]; exact ih
  rcases lt_or_ge n 0 with hn | hn
  · exact base n hn
  · have := step (n.toNat + 1)
    rwa [show (((n.toNat + 1 : ℕ) : ℤ) - 1) = n by omega] at this

/-- **The mate alias for a low denominator coordinate of a mixed fine series.** -/
theorem partialField_lowG_fineMixedF (hl : MixedWholeLists L B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ)
    {k₀ : ℕ} (hk : k₀ ∈ lowGPositions L t)
    (hmate : ∃ g : OutsideG L.μ.E L.μ.width, g.val.toNat = L.μ.period.toNat + k₀)
    (σ : Fin k) (n : ℤ) (o : OutIn L) :
    ∃ g : OutsideG L.μ.E L.μ.width,
      partialField (lowGC k₀ : FineCoords L) (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ n o)
        = partialField (inFine L (.inr g))
          (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ (n + 1) o) := by
  obtain ⟨g, hg⟩ := hmate
  refine ⟨g, ?_⟩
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

variable {s : ℕ}

/-- **Every entry of the first matrix of a mixed fine series is stationary along every coordinate
but the clock.** -/
theorem fineMixedA_partial_vanish (hl : MixedWholeLists L B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ)
    (hmateP : ∀ k ∈ lowPPositions L, ∃ p : OutsideP L.μ.E L.μ.width,
      p.val.toNat = L.μ.period.toNat + k)
    (hmateG : ∀ k ∈ lowGPositions L t, k ≠ s → ∃ g : OutsideG L.μ.E L.μ.width,
      g.val.toNat = L.μ.period.toNat + k)
    (σ : Fin k)
    (hF2 : ∀ o j, partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 2 o) = 0)
    (hsec : ∀ i j k', partialField (inFine L k') (partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 i)) = 0)
    (c : FineCoords L) (hc : c ≠ clockG L s) (o j : OutIn L) :
    partialField c (partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 o)) = 0 := by
  have hmain : partialField (inFine L j) (partialField c
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 o)) = 0 := by
    by_cases hE : c ∈ eulerSet L
    · unfold eulerSet at hE
      rcases Finset.mem_union.mp hE with hE | hE
      · obtain ⟨k₀, hk₀, rfl⟩ := Finset.mem_image.mp hE
        obtain ⟨pm, hpm⟩ := partialField_lowP_fineMixedF hl hD hin hmateP hk₀ σ 1 o
        rw [hpm, show (1 : ℤ) + 1 = 2 by norm_num, hF2, map_zero]
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hE
        exact hsec o (.inl p) j
    · by_cases hG : c ∈ gSet L t
      · unfold gSet at hG
        rcases Finset.mem_union.mp hG with hG | hG
        · obtain ⟨k₀, hk₀, rfl⟩ := Finset.mem_image.mp hG
          have hk₀s : k₀ ≠ s := fun h => hc (by rw [h]; rfl)
          obtain ⟨gm, hgm⟩ := partialField_lowG_fineMixedF hl hD hin hk₀ (hmateG k₀ hk₀ hk₀s)
            σ 1 o
          rw [hgm, show (1 : ℤ) + 1 = 2 by norm_num, hF2, map_zero]
        · obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hG
          exact hsec o (.inr g) j
      · rw [partialField_fineMixedF_of_nonmoving hl hD hin c hE hG σ 1 o, map_zero]
  rw [partialField_comm]; exact hmain

/-- **An entry of the first matrix of a mixed fine series on the weight line is a rational
constant.**  The clock `G'_s` has weight `s - t ≠ 0`, so a weight-zero entry that is stationary
along every other coordinate is stationary along the clock too. -/
theorem fineMixedA_rat_of_weight_zero (hl : MixedWholeLists L B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ)
    (hmateP : ∀ k ∈ lowPPositions L, ∃ p : OutsideP L.μ.E L.μ.width,
      p.val.toNat = L.μ.period.toNat + k)
    (hmateG : ∀ k ∈ lowGPositions L t, k ≠ s → ∃ g : OutsideG L.μ.E L.μ.width,
      g.val.toNat = L.μ.period.toNat + k)
    (σ : Fin k) (hs : s ∈ lowGPositions L t) (hst : s ≠ t) (hσ : C₀ σ = s)
    (hF2 : ∀ o j, partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 2 o) = 0)
    (hsec : ∀ i j k', partialField (inFine L k') (partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 i)) = 0)
    (o j : OutIn L)
    (hline : (inPos L o : ℤ) + inPos L j = s + L.μ.period.toNat + δ + t) :
    ∃ q : ℚ, partialField (inFine L j) (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 o)
      = (q : CoordField (FineCoords L)) := by
  set A := partialField (inFine L j) (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 o) with hA
  have hpar : ∀ c, c ≠ clockG L s → partialField c A = 0 := fun c hc =>
    fineMixedA_partial_vanish hl hD hin hmateP hmateG σ hF2 hsec c hc o j
  have hw := fineWeight_partial_fineMixedF (L := L) t L.μ.period.toNat δ B₀ C₀ hD σ s hσ o j
  rw [← hA, show (s + L.μ.period.toNat + δ + t - (inPos L o : ℤ) - (inPos L j : ℤ) : ℤ) = 0
    by omega, Int.cast_zero, zero_mul] at hw
  have hclockW : (clockG L s : FineCoords L) ∈ weightSet L t := lowGC_mem_weightSet hs
  rw [fineWeight_apply, Finset.sum_eq_single (clockG L s)] at hw
  · have hne : ((fineCoordWeight L t (clockG L s) : ℤ) : CoordField (FineCoords L)) ≠ 0 := by
      have : fineCoordWeight L t (clockG L s) = (s : ℤ) - t := rfl
      rw [this]
      have h1 : ((s : ℤ) - t) ≠ 0 := by omega
      exact_mod_cast h1
    have hclock : partialField (clockG L s) A = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hw).resolve_left hne)).resolve_left (coordElt_ne_zero' _)
    obtain ⟨q, hq⟩ := exists_rat_of_partialField_eq_zero A fun c => by
      by_cases hc : c = clockG L s
      · rw [hc]; exact hclock
      · exact hpar c hc
    exact ⟨q, hq⟩
  · intro c _ hc
    rw [hpar c hc, mul_zero, mul_zero]
  · intro hn; exact absurd hclockW hn

/-- **The actual high mates of the low denominator coordinates of a mixed finer**, other than the
clock `s` and the phase `t`. -/
theorem mixed_lowG_mate (hc : L.μ.case = .d) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) :
    ∀ k ∈ lowGPositions L t, k ≠ s → ∃ g : OutsideG L.μ.E L.μ.width,
      g.val.toNat = L.μ.period.toNat + k := by
  intro k hk hks
  have hE : IsConnectedSkew L.μ.E := L.legal.1.1
  obtain ⟨hr1, hsp⟩ := period_span L.legal
  have hvr : (L.μ.width : ℤ) < L.μ.period := by
    have := L.legal.2.2.1
    unfold MarkedInner.IsNarrow at this
    omega
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  simp only [lowGPositions, Finset.mem_filter, Finset.mem_range] at hk
  obtain ⟨hkv, hkt, hkY⟩ := hk
  have hYk := ((mem_betaY_iff_Yw hE _).1 hkY).2.2
  have hhigh := mixed_Yw_high L.legal hc hph (x := (k : ℤ)) (by positivity) (by omega)
  have hkne : ¬ ((k : ℤ) = s ∨ (k : ℤ) = t) := by
    rintro (h | h)
    · exact hks (by exact_mod_cast h)
    · exact hkt (by exact_mod_cast h)
  rw [if_neg hkne] at hhigh
  have hkv' : (k : ℤ) < L.μ.width := by
    rcases Nat.lt_or_ge k L.μ.width with h | h
    · exact_mod_cast h
    · exfalso
      have hk' : (k : ℤ) = L.μ.width := by omega
      rw [hk', show (L.μ.period + L.μ.width : ℤ) = (span L.μ.E : ℤ) by omega,
        Yw_span (span_pos hE)] at hhigh
      rw [hk'] at hYk
      omega
  have hmem : ((L.μ.period + k : ℤ)) ∈ availableCols L.μ.E (L.μ.width : ℤ) := by
    unfold availableCols
    rw [Finset.mem_filter, Finset.mem_Ioo]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    exact (mem_betaY_iff_Yw hE _).2 ⟨by omega, by omega, by rw [hhigh]; exact hYk⟩
  exact ⟨⟨_, hmem⟩, by simp only; omega⟩

end SkewRibbonRecognition.Comparison
