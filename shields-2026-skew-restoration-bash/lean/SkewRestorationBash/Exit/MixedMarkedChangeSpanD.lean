/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedOccupancyInterior
import SkewRestorationBash.Exit.AllEastMarkedChangeSpanD

/-!
# Offset-`d` entries of an adjacent marked change of the mixed (c) mate, at the primes of span `d`

`mixed_marked_change_regular_span_d` is `all_east_marked_change_regular_span_d` for the mixed (c)
mate, with the owner data as parameters: if the adjacent changes of the marked windows have no entry
above the offset `d`, every entry at the offset `d` is regular at every selected prime of span `d`.
At the terminal prime this is the stationarity of the placed occupancy between interior sites
(`mixed_occupancy_interior_stationary_of_pair`); at any other prime of span `d` it is the double
residue of the marked traces (`mixed_c_marked_traces`), normalized by the regularity of the
first-row
corner difference at that prime, which is the premise `hcornerU`.

**`hcornerU` is not proved for the mixed source.**  It is the mixed analog of
`all_east_cap_edge_hcc`: the difference of the two first-row corners of the mate at the offset `d`
is regular at every selected prime other than the terminal prime.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

-- The elaborated terms of the entrance bookkeeping are large.
set_option maxHeartbeats 6400000 in
/-- **Offset-`d` entries of an adjacent marked change of the mixed (c) mate are regular at the
primes of span `d`.** -/
theorem mixed_marked_change_regular_span_d {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    {d : ℕ} (hdpos : 0 < d) (hdlt : d < χ.ω.width)
    (U : Diagram) (hU : IsConnectedSkew U) (hspanU : span U = d)
    (hint : ∀ τ : Bool, ∀ j, 1 ≤ j → j + 1 ≤ span χ.D - 1 → ∀ i : Fin (χ.ω.width + 1),
      occBit (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat d (cellSchur U) (j + 1) i.val =
        occBit (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat d (cellSchur U) j i.val)
    (hcornerU : ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (cS : SelectedCoordinate P hP),
      CornerGluing.cellSchur P hP.1 ≠ CornerGluing.cellSchur U hU.1 →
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
    · have obs := mixed_c_marked_traces hχ hW hc hI hph hF hNF hH hs hNH hAE
      obtain ⟨z0, hz0⟩ := hcornerU P hP cS hπ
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

end SkewRestorationBash
