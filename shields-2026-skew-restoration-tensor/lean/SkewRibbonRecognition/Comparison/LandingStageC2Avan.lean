-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingStageC2Avan.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingStageC2Avan.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingStageC2Avan.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingStageC2Pulse
import SkewRibbonRecognition.Comparison.LandingStageC2Coherent
import SkewRibbonRecognition.Cofaces.OrdinaryBlocks
import SkewRibbonRecognition.Comparison.OrdinaryFlags

/-!
# The first matrix depends only on the clock

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:finite-block` ("For positive ordinary
finers all coefficients of `A, b`, and all stationary responses, depend only on the actual returned
clock"; "descent from `F_M = 0` leaves each stationary coefficient a function of `R_0`").

A coefficient `∂_j F_1` of the first matrix is annihilated by every outside partial derivation
(`F_1` is affine in the outside coordinates); by every low coordinate, since the low coordinate
moves `F_1` as its high mate moves `F_2`, which is outside constant; and by every coordinate that does
not occur in the fine series.  Only the clock is left (`partialField_fineA_of_ne_clock`), and
`wholeCoherent_of_mates` then gives the coherent form.

* `FineMates`: every low coordinate other than the clock has its actual high mate, at the position
  shifted by the period.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial PowerSeries

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlg4 {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData}

/-- **The actual high mates of the low coordinates.**  Every low numerator coordinate other than the
clock `R_0 = P'_s`, and every low denominator coordinate, has an outside coordinate of the same
kind at the position shifted by the period. -/
structure FineMates (L : LandingData) (s t : ℕ) : Prop where
  lowP : ∀ k ∈ lowPPositions L, k ≠ s →
    ∃ p : OutsideP L.μ.E L.μ.width, p.val.toNat = L.μ.period.toNat + k
  lowG : ∀ k ∈ lowGPositions L t,
    ∃ g : OutsideG L.μ.E L.μ.width, g.val.toNat = L.μ.period.toNat + k

variable {k : ℕ} {s t : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ}

theorem partialField_fineF_of_zero (hD : IsUnit (fixedBlock (alphabet (fineH L t))
      L.μ.period.toNat B₀ C₀).det)
    (c : FineCoords L) (h1 : c ∉ eulerSet L) (h2 : c ∉ gSet L t) (n : ℤ) (o : OutIn L) :
    partialField c (fineF L t L.μ.period.toNat s δ B₀ C₀ n o) = 0 := by
  have hz := serDer_partialField_fineH_zero (t := t) c h1 h2
  have hz' : ∀ m, partialField c (alphabet (fineH L t) m) = 0 := fun m => by
    rw [der_alphabet_of_serDer (partialField c) (fineH L t) 0 0 (by rw [hz]; simp) m]
    simp [alphabet]
  unfold fineF
  rw [der_coeffZ, serDer_kindF_zero _ _ hz' _ _ _ _ _ _ hD]
  simp [coeffZ]

/-- **The first matrix depends only on the clock.** -/
theorem partialField_fineA_of_ne_clock (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ) (hm : FineMates L s t)
    (hF2 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ 2 o) = 0)
    (hA1 : ∀ o j j', partialField (inFine L j')
      (fineA t L.μ.period.toNat s δ B₀ C₀ o j) = 0)
    (c : FineCoords L) (hc : c ≠ clockCoord L s) (o j : OutIn L) :
    partialField c (fineA t L.μ.period.toNat s δ B₀ C₀ o j) = 0 := by
  set r := L.μ.period.toNat with hr
  have hcomm : partialField c (fineA t r s δ B₀ C₀ o j)
      = partialField (inFine L j) (partialField c (fineF L t r s δ B₀ C₀ 1 o)) := by
    unfold fineA; exact partialField_comm _ _ _
  have hAdd : ∀ n, ∀ o', partialField (inFine L j) (partialField c (fineF L t r s δ B₀ C₀ n o'))
      = partialField c (partialField (inFine L j) (fineF L t r s δ B₀ C₀ n o')) := fun n o' =>
    partialField_comm _ _ _
  rcases c with (p | g) | w | k₀ | k₀
  · exact hA1 o j (.inl p)
  · exact hA1 o j (.inr g)
  · rw [hcomm, partialField_fineF_of_zero hD _ (by simp [eulerSet]) (by simp [gSet]), map_zero]
  · -- a low numerator coordinate
    by_cases hk : k₀ ∈ lowPPositions L
    · have hks : k₀ ≠ s := fun h => hc (by rw [h]; rfl)
      obtain ⟨p, hp⟩ := hm.lowP k₀ hk hks
      have hP0 := serDer_partialField_fineH_P (t := t) (lowPC k₀ : FineCoords L) k₀
        (partial_P_lowP hk) (fun n => partial_G_of_not_mem t _
          (eulerSet_disjoint_gSet t (lowPC_mem_eulerSet hk)) n)
      have hP1 := serDer_partialField_fineH_P (t := t) (outPC p : FineCoords L) p.val.toNat
        (partial_P_outP p) (fun n => partial_G_of_not_mem t _
          (eulerSet_disjoint_gSet t (outPC_mem_eulerSet p)) n)
      rw [hp] at hP1
      have hal := partialField_fineF_alias (s := s) (δ := δ) hl hD hin (lowPC k₀ : FineCoords L)
        (outPC p) k₀ _ hP0 hP1 1 o
      have h2 : (1 : ℤ) + 1 = 2 := by norm_num
      rw [hcomm, ← hal, h2, partialField_comm, hF2, map_zero]
    · rw [hcomm, partialField_fineF_of_zero hD _ (by simp [eulerSet]; exact fun h => hk h) 
        (by simp [gSet]), map_zero]
  · -- a low denominator coordinate
    by_cases hk : k₀ ∈ lowGPositions L t
    · obtain ⟨g, hg⟩ := hm.lowG k₀ hk
      have hP0 := serDer_partialField_fineH_G (t := t) (lowGC k₀ : FineCoords L) k₀
        (fun n => partial_P_of_not_mem _ (lowGC_not_mem_eulerSet k₀) n) (partial_G_lowG hk)
      have hP1 := serDer_partialField_fineH_G (t := t) (outGC g : FineCoords L) g.val.toNat
        (fun n => partial_P_of_not_mem _ (outGC_not_mem_eulerSet g) n) (partial_G_outG g)
      rw [hg] at hP1
      have hal := partialField_fineF_alias (s := s) (δ := δ) hl hD hin (lowGC k₀ : FineCoords L)
        (outGC g) k₀ _ hP0 hP1 1 o
      have h2 : (1 : ℤ) + 1 = 2 := by norm_num
      rw [hcomm, ← hal, h2, partialField_comm, hF2, map_zero]
    · rw [hcomm, partialField_fineF_of_zero hD _ (lowGC_not_mem_eulerSet k₀)
        (by simp [gSet]; exact fun h => hk h), map_zero]

section Mates

/-- **The actual high mates of an ordinary finer.**  By `ph:ordinary-flags`, a missing row `k` of
the finer other than the returned row `s` has the missing row `r + k` in `(v, N_J)`, and a present
column `k` other than the returned column `t` has the present column `r + k` in `(v, N_J)`;
`r ∉ X_J`, `r ∈ Y_J` (`t > 0`), `v ∈ X_J` (`s < v`), `v ∉ Y_J` handle the ends. -/
theorem fineMates_of_ordinary (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty)
    (hphi : L.μ.IsPhases (s : ℤ) (t : ℤ)) : FineMates L s t := by
  have hph' : L.μ.HasPhases (s : ℤ) (t : ℤ) := Or.inr ⟨hW, hphi⟩
  have hE : SkewGluing.IsConnectedSkew L.μ.E := L.legal.1.1
  obtain ⟨hr1, hsp⟩ := period_span L.legal
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases L.legal hc hphi hW
  obtain ⟨hXr, hYr, hXv, hYv⟩ := ordinary_ends L.legal hc hphi hW
  have hvr : (L.μ.width : ℤ) < L.μ.period := by
    have := L.legal.2.2.1
    unfold SkewGluing.MarkedInner.IsNarrow at this
    omega
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  refine ⟨fun k hk hks => ?_, fun k hk => ?_⟩
  · simp only [lowPPositions, Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hkv, hkX⟩ := hk
    have hks' : (k : ℤ) ≠ s := fun h => hks (by exact_mod_cast h)
    have hkv' : (k : ℤ) < L.μ.width := by
      rcases Nat.lt_or_ge k L.μ.width with h | h
      · exact_mod_cast h
      · exfalso
        have hk' : (k : ℤ) = L.μ.width := by omega
        have hsl : (s : ℤ) < L.μ.width := by omega
        apply hkX
        rw [hk']
        exact (mem_betaX_iff_Xw hE _).2 ⟨by omega, by omega, hXv hsl⟩
    have hmem : ((L.μ.period + k : ℤ)) ∈ availableRows L.μ.E (L.μ.width : ℤ) := by
      unfold availableRows
      rw [Finset.mem_filter, Finset.mem_Ioo]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0
        simp only [Nat.cast_zero, add_zero]
        intro h
        have := ((mem_betaX_iff_Xw hE _).1 h).2.2
        rw [hXr] at this; exact absurd this (by norm_num)
      · intro h
        apply hkX
        exact (ordinary_row_mate L.legal hph' hc (by exact_mod_cast h0) hkv' hks').2 h
    exact ⟨⟨_, hmem⟩, by simp only; omega⟩
  · simp only [lowGPositions, Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hkv, hkt, hkY⟩ := hk
    have hkt' : (k : ℤ) ≠ t := fun h => hkt (by exact_mod_cast h)
    have hkv' : (k : ℤ) < L.μ.width := by
      rcases Nat.lt_or_ge k L.μ.width with h | h
      · exact_mod_cast h
      · exfalso
        have hk' : (k : ℤ) = L.μ.width := by omega
        rw [hk'] at hkY
        have := ((mem_betaY_iff_Yw hE _).1 hkY).2.2
        rw [hYv] at this; exact absurd this (by norm_num)
    have hmem : ((L.μ.period + k : ℤ)) ∈ availableCols L.μ.E (L.μ.width : ℤ) := by
      unfold availableCols
      rw [Finset.mem_filter, Finset.mem_Ioo]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0
        simp only [Nat.cast_zero, add_zero]
        have ht : 0 < t := by
          rcases Nat.eq_zero_or_pos t with h | h
          · exact absurd (by simp [h]) hkt'
          · exact h
        exact (mem_betaY_iff_Yw hE _).2 ⟨by omega, by omega, hYr (by exact_mod_cast ht)⟩
      · exact (ordinary_col_mate L.legal hph' hc (by exact_mod_cast h0) hkv' hkt').1 hkY
    exact ⟨⟨_, hmem⟩, by simp only; omega⟩

end Mates

end SkewRibbonRecognition.Comparison
