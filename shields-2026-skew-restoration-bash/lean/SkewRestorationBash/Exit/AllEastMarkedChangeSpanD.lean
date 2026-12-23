/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastOccupancyInterior
import SkewRestorationBash.Exit.AllEastMarkedGradientData
import SkewRestorationBash.Exit.BalancedLocalEnergy
import SkewRestorationBash.Exit.OneTailDiagResidue
import SkewRestorationBash.Exit.WindowEntryForm
import SkewRestorationBash.Exit.PoleOfEntries
import SkewRestorationBash.Exit.MarkedTraces

/-!
# Offset-`d` entries of an adjacent marked change are regular at every prime of span `d`

At an all-east entrance, with `c`, `U` the data of `FirstRowSpec` and `d = w - c`, let `A j` be the
window of the false reading of the mate at the start `p + j p`.  If the adjacent changes
`A (j + 1) - A j` have no entry above the offset `d`, then every entry at the offset `d` of every
such change is the image of an element regular at each selected prime of span exactly `d`:

* at the terminal prime, the placed occupancy does not change between interior marked sites
  (`mate_interior_occupancy_stationary`), so the residue of the entry vanishes;
* at every other prime of span `d`, the double residue of the marked traces
  (`private_local_double_residue`) has the regular first-row coefficient of `all_east_cap_edge_hcc`
  as its normalizer, so the sum of the squares of the occupancy changes is zero, and every change
  is zero.

What remains for the exclusion of a change at the offset `d` is the regularity of those entries at
the selected primes of span different from `d`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

/-- The window bit at a grid start `s * p` is the occupancy bit of the site `s`. -/
theorem windowBit_eq_occBit {N : ℕ} (R : NoTailRead N) (π : Lambda) (p d s k : ℕ) (hs : s ≠ 0)
    (hk : d ≤ k) : windowBit R π (s * p) d k = occBit R p d π s k := by
  unfold windowBit occBit seatBit
  rw [if_pos hk, if_neg hs]
  by_cases h : s * p + k < N + 1
  · rw [dif_pos ⟨hk, h⟩, dif_pos ⟨by omega, h⟩]
  · rw [dif_neg (by omega), dif_neg (by intro h'; exact h h'.2)]

/-- The window bit at the column `k = i + B` is the placed bit at the two seats of the window. -/
theorem windowBit_eq_placedBit {N w : ℕ} (R : NoTailRead N) (π : Lambda) (a B : ℕ)
    (ha : a + (w + 1) ≤ N + 1) (i k : Fin (w + 1)) (hik : k.val = i.val + B) :
    windowBit R π a B k.val = placedBit R (strideWindow ha i) (strideWindow ha k) π := by
  have hk := k.isLt
  unfold windowBit
  rw [dif_pos ⟨by omega, by omega⟩]
  congr 1 <;> apply Fin.ext <;> simp [strideWindow] <;> omega

-- The elaborated terms of the entrance bookkeeping are large.
set_option maxHeartbeats 6400000 in
/-- **Offset-`d` entries of an adjacent marked change are regular at the primes of span `d`.** -/
theorem all_east_marked_change_regular_span_d {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s₀ : ℤ} (hph : χ.ω.IsPhases s₀ 0) (hshort : s₀ < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : OneTailAllEast χ) :
    ∃ (c : Fin (χ.ω.width + 1)) (U : Diagram) (hU : IsConnectedSkew U),
      FirstRowSpec hF hNF hH hNH hHTop c U hU ∧
      ((∀ j, j + 1 < span χ.D - 1 → BalancedPrivateUpperCut (χ.ω.width - c.val)
        (noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.period.toNat + (j + 1) * χ.ω.period.toNat) (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1))) →
      ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
        (cS : SelectedCoordinate P hP), CornerGluing.span P = χ.ω.width - c.val →
        ∀ j, j + 1 < span χ.D - 1 → ∀ i k : Fin (χ.ω.width + 1),
          k.val = i.val + (χ.ω.width - c.val) →
          ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
            (noTailWindow (oneTailOriginalRead H hH hNH false)
                (χ.ω.period.toNat + (j + 1) * χ.ω.period.toNat) (χ.ω.width + 1) -
              noTailWindow (oneTailOriginalRead H hH hNH false)
                (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1)) i k) := by
  classical
  obtain ⟨c, U, hU, hspec, σ, hcor, hint⟩ :=
    mate_interior_occupancy_stationary hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH hHTop hAE
  refine ⟨c, U, hU, hspec, ?_⟩
  intro hUpper P hP cS hspan j hj i k hik
  have hcc := all_east_cap_edge_hcc hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH hHTop hAE
  have hspec' := hspec
  obtain ⟨hcR, -, hc0, hcw, hspanU, cU, hbits⟩ := hspec'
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
  have hd0 : 0 < w - c.val := by omega
  have hdw : w - c.val < w + 1 := by omega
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
  have hspanU' : CornerGluing.span U = w - c.val := hspanU
  -- the occupancy change at the entry vanishes
  have hbit : windowBit (h false) (CornerGluing.cellSchur P hP.1) (p + j * p) (w - c.val) k.val -
      windowBit (h false) (CornerGluing.cellSchur P hP.1) (p + (j + 1) * p) (w - c.val) k.val = 0 := by
    have hdk : w - c.val ≤ k.val := by omega
    by_cases hπ : CornerGluing.cellSchur P hP.1 = CornerGluing.cellSchur U hU.1
    · rw [hπ, hshift j, hshift (j + 1), windowBit_eq_occBit _ _ _ _ _ _ (by omega) hdk,
        windowBit_eq_occBit _ _ _ _ _ _ (by omega) hdk, ← hπS]
      have := hint false (j + 1) (by omega) (by omega) k
      rw [this]
      exact sub_self _
    · have obs := all_east_marked_traces hχ hW hHH hI hph hshort hF hNF hH hs hNH hAE
      obtain ⟨z0, hz0⟩ := hcc c U hU hspec false P hP cS hπ
      have hconn : ∀ τ : Bool, noTailConnection (h τ) (1 * p) (w - c.val) 0 =
          noTailWindow (h τ) p (w + 1) 0 ⟨w - c.val, hdw⟩ := by
        intro τ
        have hf1 : p + (w + 1) ≤ N + 1 := by have := hfit 1 (by omega); omega
        have hlt : p + (w - c.val) < N + 1 := by omega
        rw [Nat.one_mul, noTailConnection_eq_Q (h τ) hlt,
          noTailWindow_apply' (h τ) hf1 0 ⟨w - c.val, hdw⟩]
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
  have hsp : CornerGluing.span P = w - c.val := hspan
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
