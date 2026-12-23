/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitMarkedExclusion

/-!
# The marked exclusion at the owner span with two owner primes

Two-owner version of `tts_split_marked_exclusion` for the equal-start split-zero mate.  The two end
primes `U` and `U'` of span `d` are each handled by the stationarity of their own occupancy
(`hint`, `hint'`); every other selected prime is handled by the regularity of the corner entry
at offset `d` of the first-window difference (`hcorner2`).  The proofs are those of the one-owner
theorems, with the case split on the prime of the selected coordinate taken twice.

Sorry-free.
-/

open scoped Matrix
open MvPolynomial

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

-- The elaborated terms of the entrance bookkeeping are large.
set_option maxHeartbeats 6400000 in
/-- **Offset-`d` entries of an adjacent marked change of the split-zero mate are regular at the
primes of span `d`.** -/
theorem tts_eq_marked_change_regular_span_d2 {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hsrc : TtsSourceMarkedConst χ hF hNF)
    {d : ℕ} (hdpos : 0 < d) (hdlt : d < χ.ω.width)
    (U : Diagram) (hU : IsConnectedSkew U) (hspanU : span U = d)
    (hint : ∀ τ : Bool, ∀ j, 1 ≤ j → j + 1 ≤ span χ.D - 1 → ∀ i : Fin (χ.ω.width + 1),
      occBit (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat d (cellSchur U) (j + 1) i.val =
        occBit (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat d (cellSchur U) j i.val)
    (U' : Diagram) (hU' : IsConnectedSkew U') (hspanU' : span U' = d)
    (hint' : ∀ τ : Bool, ∀ j, 1 ≤ j → j + 1 ≤ span χ.D - 1 → ∀ i : Fin (χ.ω.width + 1),
      occBit (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat d (cellSchur U') (j + 1) i.val =
        occBit (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat d (cellSchur U') j i.val)
    (hcorner2 : ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (cS : SelectedCoordinate P hP),
      CornerGluing.cellSchur P hP.1 ≠ CornerGluing.cellSchur U hU.1 →
      CornerGluing.cellSchur P hP.1 ≠ CornerGluing.cellSchur U' hU'.1 →
      ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
        (noTailWindow (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat (χ.ω.width + 1))
          0 ⟨d, by omega⟩) :
    (∀ j, j + 1 < span χ.D - 1 → BalancedPrivateUpperCut d
        (noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.period.toNat + (j + 1) * χ.ω.period.toNat) (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1))) →
      ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
        (cS : SelectedCoordinate P hP), CornerGluing.span P = d →
        ∀ j, j + 1 < span χ.D - 1 → ∀ i k : Fin (χ.ω.width + 1), k.val = i.val + d →
          ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
            (noTailWindow (oneTailOriginalRead H hH hNH false)
                (χ.ω.period.toNat + (j + 1) * χ.ω.period.toNat) (χ.ω.width + 1) -
              noTailWindow (oneTailOriginalRead H hH hNH false)
                (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1)) i k := by
  classical
  intro hUpper P hP cS hspan j hj i k hik
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  let p := χ.ω.period.toNat
  let w := χ.ω.width
  let M := span χ.D
  let h := oneTailOriginalRead H hH hNH
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  have hpos : 0 < p := by omega
  have hMp : (M - 1) * p + p = M * p := by
    have := Nat.add_mul (M - 1) 1 p
    rw [Nat.sub_add_cancel (by omega : 1 ≤ M), one_mul] at this
    exact this.symm
  have hd0 : 0 < d := hdpos
  have hdw : d < w + 1 := by omega
  have hfit : ∀ s, s ≤ M - 1 → s * p + (w + 1) ≤ N + 1 := by
    intro s hs
    have := Nat.mul_le_mul_right p hs
    omega
  have hshift : ∀ j', p + j' * p = (j' + 1) * p := fun j' => by rw [Nat.add_mul, one_mul, add_comm]
  have hGrid : OrdinaryRibbonGridCuts (h false).diagram M p w := cH
  have ha : ∀ j', j' < M - 1 → (p + j' * p) + (w + 1) ≤ N + 1 := fun j' hj' => by
    rw [hshift]; exact hfit (j' + 1) (by omega)
  have ha0 : ∀ j', j' < M - 1 → 0 < p + j' * p := fun j' _ => by omega
  have hc0' : ∀ j', j' < M - 1 → HasPhysicalSquareCutBefore (h false).diagram (p + j' * p) := by
    intro j' hj'; rw [hshift]; exact hGrid.1 (j' + 1) (by omega) (by omega)
  have hc1' : ∀ j', j' < M - 1 →
      HasPhysicalSquareCutBefore (h false).diagram ((p + j' * p) + (w + 1)) := by
    intro j' hj'
    rw [hshift]
    have := hGrid.2 (j' + 1) (by omega)
    rwa [show (j' + 1) * p + w + 1 = (j' + 1) * p + (w + 1) by omega] at this
  have hhR : IsConnectedSkew (h false).diagram := by simpa [h, oneTailOriginalRead] using hH
  have hπS : SkewGluing.cellSchur U = CornerGluing.cellSchur U hU.1 :=
    SkewRibbonPeriod.cellSchur_eq_corner hU
  have hπS' : SkewGluing.cellSchur U' = CornerGluing.cellSchur U' hU'.1 :=
    SkewRibbonPeriod.cellSchur_eq_corner hU'
  have hjM : j + 1 < M - 1 := hj
  have hspanU' : CornerGluing.span U = d := hspanU
  -- the occupancy change at the entry vanishes
  have hbit : windowBit (h false) (CornerGluing.cellSchur P hP.1) (p + j * p) (d) k.val -
      windowBit (h false) (CornerGluing.cellSchur P hP.1) (p + (j + 1) * p) (d) k.val = 0 := by
    have hdk : d ≤ k.val := by omega
    by_cases hπ : CornerGluing.cellSchur P hP.1 = CornerGluing.cellSchur U hU.1
    · rw [hπ, hshift j, hshift (j + 1), windowBit_eq_occBit _ _ _ _ _ _ (by omega) hdk,
        windowBit_eq_occBit _ _ _ _ _ _ (by omega) hdk, ← hπS]
      have := hint false (j + 1) (by omega) (by omega) k
      rw [this]
      exact sub_self _
    · by_cases hπ' : CornerGluing.cellSchur P hP.1 = CornerGluing.cellSchur U' hU'.1
      · rw [hπ', hshift j, hshift (j + 1), windowBit_eq_occBit _ _ _ _ _ _ (by omega) hdk,
          windowBit_eq_occBit _ _ _ _ _ _ (by omega) hdk, ← hπS']
        have := hint' false (j + 1) (by omega) (by omega) k
        rw [this]
        exact sub_self _
      · have obs := tts_split_marked_traces hχ hW hI hF hNF hH hs hNH hsrc
        obtain ⟨z0, hz0⟩ := hcorner2 P hP cS hπ hπ'
        have hconn : ∀ τ : Bool, noTailConnection (h τ) (1 * p) (d) 0 =
            noTailWindow (h τ) p (w + 1) 0 ⟨d, hdw⟩ := by
          intro τ
          have hf1 : p + (w + 1) ≤ N + 1 := by have := hfit 1 (by omega); omega
          have hlt : p + (d) < N + 1 := by omega
          rw [Nat.one_mul, noTailConnection_eq_Q (h τ) hlt,
            noTailWindow_apply' (h τ) hf1 0 ⟨d, hdw⟩]
          rfl
        have hzcloc : privatePhysicalLocal cS (selectedBirthMonic cS * z0) =
            privatePhysicalLocal cS (selectedBirthMonic cS) *
              (noTailConnection (h false) (1 * p) (CornerGluing.span P) 0 -
                noTailConnection (h true) (1 * p) (CornerGluing.span P) 0) := by
          rw [map_mul, hspan, hconn false, hconn true]
          congr 1
        have hres0 : cS.regularResidue (selectedBirthMonic cS * z0) = 0 := by
          rw [map_mul, selected_birth_monic_residue, zero_mul]
        have hUpper' : ∀ j', j' + 1 < M - 1 → BalancedPrivateUpperCut (CornerGluing.span P)
            (noTailWindow (h false) (p + (j' + 1) * p) (w + 1) -
              noTailWindow (h false) (p + j' * p) (w + 1)) := by
          intro j' hj'
          rw [hspan]
          exact hUpper j' hj'
        have key := private_local_double_residue cS (h false) hhR (fun j' => p + j' * p) ha ha0 hc0'
          hc1' (by omega) _ obs hUpper' (selectedBirthMonic cS * z0) hzcloc
        rw [hres0, zero_mul] at key
        have hzI : (∑ j' : Fin (M - 1 - 1), ∑ i' : Fin (w + 1),
            (windowBit (h false) (CornerGluing.cellSchur P hP.1) (p + j'.val * p)
                (CornerGluing.span P) i'.val -
              windowBit (h false) (CornerGluing.cellSchur P hP.1) (p + (j'.val + 1) * p)
                (CornerGluing.span P) i'.val) ^ 2 : ℤ) = 0 := by
          have h2 : (((∑ j' : Fin (M - 1 - 1), ∑ i' : Fin (w + 1),
            (windowBit (h false) (CornerGluing.cellSchur P hP.1) (p + j'.val * p)
                (CornerGluing.span P) i'.val -
              windowBit (h false) (CornerGluing.cellSchur P hP.1) (p + (j'.val + 1) * p)
                (CornerGluing.span P) i'.val) ^ 2 : ℤ) : ℤ) : OtherField cS.top) = 0 := by
            simp only [Int.cast_sum, Int.cast_pow]
            exact key
          exact_mod_cast h2
        have hj1 := (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => Finset.sum_nonneg
          (fun i' _ => sq_nonneg _))).mp hzI ⟨j, by omega⟩ (Finset.mem_univ _)
        have hj2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ => sq_nonneg _)).mp hj1 k
          (Finset.mem_univ _)
        have := pow_eq_zero_iff (two_ne_zero) |>.mp hj2
        rw [hspan] at this
        simpa [hspan] using this
  -- the residue of the entry vanishes, so the entry is regular
  have hsp : CornerGluing.span P = d := hspan
  have hik' : k.val = i.val + CornerGluing.span P := by rw [hsp]; exact hik
  have hcutB : BalancedPrivateUpperCut (CornerGluing.span P)
      (noTailWindow (h false) (p + (j + 1) * p) (w + 1) -
        noTailWindow (h false) (p + j * p) (w + 1)) := by
    rw [hsp]; exact hUpper j hj
  obtain ⟨z, hz1, hz2⟩ := window_diag_residue cS (h false) hhR (ha j (by omega)) (ha (j + 1) hj)
    (ha0 j (by omega)) (ha0 (j + 1) hj) (hc0' j (by omega)) (hc1' j (by omega)) (hc0' (j + 1) hj)
    (hc1' (j + 1) hj) hcutB i k hik'
  have hz0 : cS.regularResidue z = 0 := by
    rw [hz2, ← windowBit_eq_placedBit (h false) _ _ _ (ha (j + 1) hj) i k hik',
      ← windowBit_eq_placedBit (h false) _ _ _ (ha j (by omega)) i k hik', hsp]
    have := sub_eq_zero.mp hbit
    rw [this]; simp
  obtain ⟨Num, hNum, -, -⟩ := window_entry_form (h false) (ha j (by omega)) (ha (j + 1) hj)
    (hc0' j (by omega)) (hc1' j (by omega)) (hc0' (j + 1) hj) (hc1' (j + 1) hj)
    (hUpper j hj) i k hik
  obtain ⟨z', hz'⟩ := regular_of_residue_zero cS
    (originalMap Num / originalMap (properJT (h false)).det) z (by
      apply positiveRawEmbedding.injective
      rw [map_mul]
      change privatePhysicalLocal cS z = privatePhysicalLocal cS (selectedBirthMonic cS) * _
      rw [hz1, hNum]) hz0
  exact ⟨z', by rw [hz', hNum]⟩

-- The elaborated terms of the entrance bookkeeping are large.
set_option maxHeartbeats 6400000 in
/-- **The marked exclusion of the split-zero mate at the owner span `d`, from the regularity at the
primes of larger span.** -/
theorem tts_eq_marked_exclusion_of_larger_spans2 {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hsrc : TtsSourceMarkedConst χ hF hNF)
    {d : ℕ} (hdpos : 0 < d) (hdlt : d < χ.ω.width)
    (U : Diagram) (hU : IsConnectedSkew U) (hspanU : span U = d)
    (hint : ∀ τ : Bool, ∀ j, 1 ≤ j → j + 1 ≤ span χ.D - 1 → ∀ i : Fin (χ.ω.width + 1),
      occBit (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat d (cellSchur U) (j + 1) i.val =
        occBit (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat d (cellSchur U) j i.val)
    (U' : Diagram) (hU' : IsConnectedSkew U') (hspanU' : span U' = d)
    (hint' : ∀ τ : Bool, ∀ j, 1 ≤ j → j + 1 ≤ span χ.D - 1 → ∀ i : Fin (χ.ω.width + 1),
      occBit (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat d (cellSchur U') (j + 1) i.val =
        occBit (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat d (cellSchur U') j i.val)
    (hcorner2 : ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (cS : SelectedCoordinate P hP),
      CornerGluing.cellSchur P hP.1 ≠ CornerGluing.cellSchur U hU.1 →
      CornerGluing.cellSchur P hP.1 ≠ CornerGluing.cellSchur U' hU'.1 →
      ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
        (noTailWindow (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat (χ.ω.width + 1))
          0 ⟨d, by omega⟩)
    (hLarger : (∀ j, j + 1 < span χ.D - 1 → BalancedPrivateUpperCut d
        (noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.period.toNat + (j + 1) * χ.ω.period.toNat) (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1))) →
      ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
        (cS : SelectedCoordinate P hP), d < CornerGluing.span P →
        ∀ j, j + 1 < span χ.D - 1 → ∀ i k : Fin (χ.ω.width + 1), k.val = i.val + d →
          ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
            (noTailWindow (oneTailOriginalRead H hH hNH false)
                (χ.ω.period.toNat + (j + 1) * χ.ω.period.toNat) (χ.ω.width + 1) -
              noTailWindow (oneTailOriginalRead H hH hNH false)
                (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1)) i k) :
    BalancedOffsetExcluded
      (fun j => noTailWindow (oneTailOriginalRead H hH hNH false)
        (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1)) (span χ.D - 1) d := by
  classical
  intro hUp j hj i k hik
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  let p := χ.ω.period.toNat
  let w := χ.ω.width
  let M := span χ.D
  let h := oneTailOriginalRead H hH hNH
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  have hpos : 0 < p := by omega
  have hMp : (M - 1) * p + p = M * p := by
    have := Nat.add_mul (M - 1) 1 p
    rw [Nat.sub_add_cancel (by omega : 1 ≤ M), one_mul] at this
    exact this.symm
  have hd0 : 0 < d := hdpos
  have hdw : d < w + 1 := by omega
  have hhR : IsConnectedSkew (h false).diagram := by simpa [h, oneTailOriginalRead] using hH
  have hfit : ∀ s, s ≤ M - 1 → s * p + (w + 1) ≤ N + 1 := by
    intro s hs
    have := Nat.mul_le_mul_right p hs
    omega
  have hshift : ∀ j', p + j' * p = (j' + 1) * p := fun j' => by rw [Nat.add_mul, one_mul, add_comm]
  have hGrid : OrdinaryRibbonGridCuts (h false).diagram M p w := cH
  have ha : ∀ j', j' < M - 1 → (p + j' * p) + (w + 1) ≤ N + 1 := fun j' hj' => by
    rw [hshift]; exact hfit (j' + 1) (by omega)
  have hc0' : ∀ j', j' < M - 1 → HasPhysicalSquareCutBefore (h false).diagram (p + j' * p) := by
    intro j' hj'; rw [hshift]; exact hGrid.1 (j' + 1) (by omega) (by omega)
  have hc1' : ∀ j', j' < M - 1 →
      HasPhysicalSquareCutBefore (h false).diagram ((p + j' * p) + (w + 1)) := by
    intro j' hj'
    rw [hshift]
    have := hGrid.2 (j' + 1) (by omega)
    rwa [show (j' + 1) * p + w + 1 = (j' + 1) * p + (w + 1) by omega] at this
  obtain ⟨Num, hNum, hNw, hNz⟩ := window_entry_form (h false) (ha j (by omega)) (ha (j + 1) hj)
    (hc0' j (by omega)) (hc1' j (by omega)) (hc0' (j + 1) hj) (hc1' (j + 1) hj) (hUp j hj) i k hik
  obtain ⟨m, hm, hmw⟩ := properJT_det_weighted (h false)
  obtain ⟨cs, q, hdet, hq, hsel, hne⟩ := properDet_factor (h false)
  by_cases hN0 : Num = 0
  · rw [hNum, hN0]
    simp
  · have hdm : d ≤ m := by
      by_contra hlt
      apply hN0
      apply hNz
      rw [← hm]
      omega
    have hNwt : IsWeightedHomogeneous rawWeight Num (m - (d)) :=
      hNw (m - (d)) (by rw [← hm]; omega)
    have hzero : (0 : CohField) = positiveRawEmbedding
        (originalMap (0 : Lambda) / originalMap (properJT (h false)).det) := by simp
    exact entry_eq_of_regular_at_components (κ := Diagram) Num 0 (properJT (h false)).det
      (a := m - (d)) (m := m) hmw hNwt (isWeightedHomogeneous_zero _ _ _) (by omega) cs q
      hq hdet hsel hNum hzero (by
        intro C hC D hD c' hcD
        by_cases hsp : CornerGluing.span D = d
        · obtain ⟨z, hz⟩ := tts_eq_marked_change_regular_span_d2 hχ hW hI hF hNF hH hs hNH hsrc
            hdpos hdlt U hU hspanU hint U' hU' hspanU' hint' hcorner2 hUp D hD c' hsp j hj i k hik
          exact ⟨z, by rw [hz, sub_zero]⟩
        · rcases lt_or_gt_of_ne hsp with hlt | hgt
          · obtain ⟨z, hz⟩ := window_change_regular_of_span_lt c' (h false) hhR (ha j (by omega))
              (ha (j + 1) hj) (hc0' j (by omega)) (hc1' j (by omega)) (hc0' (j + 1) hj)
              (hc1' (j + 1) hj) (hUp j hj) hlt i k hik
            exact ⟨z, by rw [sub_zero]; exact hz⟩
          · obtain ⟨z, hz⟩ := hLarger hUp D hD c' hgt j hj i k hik
            exact ⟨z, by rw [hz, sub_zero]⟩)

-- The elaborated terms of the entrance bookkeeping are large.
set_option maxHeartbeats 6400000 in
/-- **Offset-`d` entries of an adjacent marked change of the split-zero mate are regular at every
selected prime other than the owner prime.** -/
theorem tts_eq_marked_change_regular_other_prime2 {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hsrc : TtsSourceMarkedConst χ hF hNF)
    {d : ℕ} (hdpos : 0 < d) (hdlt : d < χ.ω.width)
    (U : Diagram) (hU : IsConnectedSkew U) (U' : Diagram) (hU' : IsConnectedSkew U')
    (hcorner2 : ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (cS : SelectedCoordinate P hP),
      CornerGluing.cellSchur P hP.1 ≠ CornerGluing.cellSchur U hU.1 →
      CornerGluing.cellSchur P hP.1 ≠ CornerGluing.cellSchur U' hU'.1 →
      ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
        (noTailWindow (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat (χ.ω.width + 1))
          0 ⟨d, by omega⟩) :
    (∀ j, j + 1 < span χ.D - 1 → BalancedPrivateUpperCut d
        (noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.period.toNat + (j + 1) * χ.ω.period.toNat) (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1))) →
      ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
        (cS : SelectedCoordinate P hP),
        CornerGluing.cellSchur P hP.1 ≠ CornerGluing.cellSchur U hU.1 →
        CornerGluing.cellSchur P hP.1 ≠ CornerGluing.cellSchur U' hU'.1 →
        ∀ j, j + 1 < span χ.D - 1 → ∀ i k : Fin (χ.ω.width + 1), k.val = i.val + d →
          ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
            (noTailWindow (oneTailOriginalRead H hH hNH false)
                (χ.ω.period.toNat + (j + 1) * χ.ω.period.toNat) (χ.ω.width + 1) -
              noTailWindow (oneTailOriginalRead H hH hNH false)
                (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1)) i k := by
  classical
  intro hUpper P hP cS hne hne' j hj i k hik
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  let p := χ.ω.period.toNat
  let w := χ.ω.width
  let M := span χ.D
  let h := oneTailOriginalRead H hH hNH
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  have hpos : 0 < p := by omega
  have hMp : (M - 1) * p + p = M * p := by
    have := Nat.add_mul (M - 1) 1 p
    rw [Nat.sub_add_cancel (by omega : 1 ≤ M), one_mul] at this
    exact this.symm
  have hd0 : 0 < d := hdpos
  have hdw : d < w + 1 := by omega
  have hfit : ∀ s, s ≤ M - 1 → s * p + (w + 1) ≤ N + 1 := by
    intro s hs
    have := Nat.mul_le_mul_right p hs
    omega
  have hshift : ∀ j', p + j' * p = (j' + 1) * p := fun j' => by rw [Nat.add_mul, one_mul, add_comm]
  have hGrid : OrdinaryRibbonGridCuts (h false).diagram M p w := cH
  have ha : ∀ j', j' < M - 1 → (p + j' * p) + (w + 1) ≤ N + 1 := fun j' hj' => by
    rw [hshift]; exact hfit (j' + 1) (by omega)
  have ha0 : ∀ j', j' < M - 1 → 0 < p + j' * p := fun j' _ => by omega
  have hc0' : ∀ j', j' < M - 1 → HasPhysicalSquareCutBefore (h false).diagram (p + j' * p) := by
    intro j' hj'; rw [hshift]; exact hGrid.1 (j' + 1) (by omega) (by omega)
  have hc1' : ∀ j', j' < M - 1 →
      HasPhysicalSquareCutBefore (h false).diagram ((p + j' * p) + (w + 1)) := by
    intro j' hj'
    rw [hshift]
    have := hGrid.2 (j' + 1) (by omega)
    rwa [show (j' + 1) * p + w + 1 = (j' + 1) * p + (w + 1) by omega] at this
  have hhR : IsConnectedSkew (h false).diagram := by simpa [h, oneTailOriginalRead] using hH
  have obs := tts_split_marked_traces hχ hW hI hF hNF hH hs hNH hsrc
  obtain ⟨z0, hz0⟩ := hcorner2 P hP cS hne hne'
  have hconn : ∀ τ : Bool, noTailConnection (h τ) (1 * p) (d) 0 =
      noTailWindow (h τ) p (w + 1) 0 ⟨d, hdw⟩ := by
    intro τ
    have hf1 : p + (w + 1) ≤ N + 1 := by have := hfit 1 (by omega); omega
    have hlt : p + (d) < N + 1 := by omega
    rw [Nat.one_mul, noTailConnection_eq_Q (h τ) hlt,
      noTailWindow_apply' (h τ) hf1 0 ⟨d, hdw⟩]
    rfl
  have hzcloc : privatePhysicalLocal cS (selectedBirthMonic cS * z0) =
      privatePhysicalLocal cS (selectedBirthMonic cS) *
        (noTailConnection (h false) (1 * p) (d) 0 -
          noTailConnection (h true) (1 * p) (d) 0) := by
    rw [map_mul, hconn false, hconn true]
    congr 1
  have hres0 : cS.regularResidue (selectedBirthMonic cS * z0) = 0 := by
    rw [map_mul, selected_birth_monic_residue, zero_mul]
  have hloc : ∀ (j' : Fin (M - 1 - 1)) (i' : Fin (w + 1)), ∃ z : cS.RegularRing,
      privatePhysicalLocal cS z = privatePhysicalLocal cS (selectedBirthMonic cS) *
        (ordinaryStrideShift CohField (w + 1) (d) *
          (noTailWindow (h false) (p + (j'.val + 1) * p) (w + 1) -
            noTailWindow (h false) (p + j'.val * p) (w + 1))) i' i' := by
    intro j' i'
    have hj' := j'.isLt
    exact window_diag_locals cS (h false) hhR (ha j'.val (by omega)) (ha (j'.val + 1) (by omega))
      (hc0' j'.val (by omega)) (hc1' j'.val (by omega)) (hc0' (j'.val + 1) (by omega))
      (hc1' (j'.val + 1) (by omega)) hd0 (hUpper j'.val (by omega)) i'
  obtain ⟨z, hz1, hz2⟩ := change_entry_residue_zero cS
    (fun j' => noTailWindow (h false) (p + j' * p) (w + 1))
    (fun u q => noTailConnection (h false) (u * p) q 0 - noTailConnection (h true) (u * p) q 0)
    obs (d) hdw (fun j' hj' => hUpper j' hj') (selectedBirthMonic cS * z0) hzcloc hres0
    hloc ⟨j, by omega⟩ i k hik
  obtain ⟨Num, hNum, -, -⟩ := window_entry_form (h false) (ha j (by omega)) (ha (j + 1) hj)
    (hc0' j (by omega)) (hc1' j (by omega)) (hc0' (j + 1) hj) (hc1' (j + 1) hj)
    (hUpper j hj) i k hik
  obtain ⟨z', hz'⟩ := regular_of_residue_zero cS
    (originalMap Num / originalMap (properJT (h false)).det) z (by
      apply positiveRawEmbedding.injective
      rw [map_mul]
      change privatePhysicalLocal cS z = privatePhysicalLocal cS (selectedBirthMonic cS) * _
      rw [hz1, hNum]) hz2
  exact ⟨z', by rw [hz', hNum]⟩

set_option maxHeartbeats 6400000 in
/-- **The marked exclusion of the split-zero mate at the owner span `d`, from the corner
    regularity.**
The primes of span `d`, below `d` and above `d` are all handled: the premise `hLarger` of
`tts_eq_marked_exclusion_of_larger_spans2` is derived from `hcorner2`. -/
theorem tts_eq_marked_exclusion2 {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hsrc : TtsSourceMarkedConst χ hF hNF)
    {d : ℕ} (hdpos : 0 < d) (hdlt : d < χ.ω.width)
    (U : Diagram) (hU : IsConnectedSkew U) (hspanU : span U = d)
    (hint : ∀ τ : Bool, ∀ j, 1 ≤ j → j + 1 ≤ span χ.D - 1 → ∀ i : Fin (χ.ω.width + 1),
      occBit (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat d (cellSchur U) (j + 1) i.val =
        occBit (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat d (cellSchur U) j i.val)
    (U' : Diagram) (hU' : IsConnectedSkew U') (hspanU' : span U' = d)
    (hint' : ∀ τ : Bool, ∀ j, 1 ≤ j → j + 1 ≤ span χ.D - 1 → ∀ i : Fin (χ.ω.width + 1),
      occBit (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat d (cellSchur U') (j + 1) i.val =
        occBit (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat d (cellSchur U') j i.val)
    (hcorner2 : ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (cS : SelectedCoordinate P hP),
      CornerGluing.cellSchur P hP.1 ≠ CornerGluing.cellSchur U hU.1 →
      CornerGluing.cellSchur P hP.1 ≠ CornerGluing.cellSchur U' hU'.1 →
      ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
        (noTailWindow (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat (χ.ω.width + 1))
          0 ⟨d, by omega⟩) :
    BalancedOffsetExcluded
      (fun j => noTailWindow (oneTailOriginalRead H hH hNH false)
        (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1)) (span χ.D - 1) d := by
  classical
  refine tts_eq_marked_exclusion_of_larger_spans2 hχ hW hI hF hNF hH hs hNH hsrc hdpos hdlt U hU
    hspanU hint U' hU' hspanU' hint' hcorner2 ?_
  intro hUp P hP cS hgt j hj i k hik
  have hne : CornerGluing.cellSchur P hP.1 ≠ CornerGluing.cellSchur U hU.1 := by
    intro hPU
    have h2 := congrArg polynomialSpan hPU
    rw [CornerGluing.polynomialSpan_cellSchur hP,
      CornerGluing.polynomialSpan_cellSchur (show CornerGluing.IsConnectedSkew U from hU)] at h2
    have hsp : CornerGluing.span U = d := hspanU
    omega
  have hne' : CornerGluing.cellSchur P hP.1 ≠ CornerGluing.cellSchur U' hU'.1 := by
    intro hPU
    have h2 := congrArg polynomialSpan hPU
    rw [CornerGluing.polynomialSpan_cellSchur hP,
      CornerGluing.polynomialSpan_cellSchur (show CornerGluing.IsConnectedSkew U' from hU')] at h2
    have hsp : CornerGluing.span U' = d := hspanU'
    omega
  exact tts_eq_marked_change_regular_other_prime2 hχ hW hI hF hNF hH hs hNH hsrc hdpos hdlt U hU
    U' hU' hcorner2 hUp P hP cS hne hne' j hj i k hik


end SkewRestorationBash
