/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleReadingBoard
import SkewRestorationBash.Exit.MultipleGapWindow
import SkewRestorationBash.Exit.MultipleFamilySpectator
import SkewRestorationBash.PeriodicModule

/-!
# The data of the board of a profile with a first-period cut

A profile `P` of a diagram `F` with the square cut at `p`, whose top cofactor is regular at the
selected coordinate, has one retained residue board `(rows, cols, B)` on `Fin (topVar + 1)` (its
probe rows and columns, and the inverse of the raw block).  The output flag zero is absent, the
board has a `HasPhysicalInverseCut` at every square cut of `F`, and the first `p` coefficients of
its creation column are killed by every chart derivative of index at least `p`.  Every node and
every shift of a run is then a `residueReading` of this one board.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix Shields

section Board

variable {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
  (c : SelectedCoordinate X hX)

/-- **The retained board of a profile.** -/
theorem board_data {F : Diagram} {n : ℕ} (P : CornerGluing.Profile n) (u : ℤ × ℤ)
    (hP : F = CornerGluing.translate u P.cells)
    (hreg : c.residueMap (MvPolynomial.pderiv P.topVar P.schur) ≠ 0) {p : ℕ} (hp : 0 < p)
    (hpK : p ≤ (c.top : ℕ)) (hfit : p ≤ (P.topVar : ℕ) + 1)
    (hcutp : HasPhysicalSquareCutBefore F p) :
    ∃ (B : Matrix (Fin n) (Fin n) (OtherField c.top))
      (hAB : (residuePhysicalRawMatrix c ((P.topVar : ℕ) + 1)).submatrix
        ((Fin.succEmb n).trans (residueProbeRows P))
        (Fin.castSuccEmb.trans (residueProbeCols P)) * B = 1)
      (hBA : B * (residuePhysicalRawMatrix c ((P.topVar : ℕ) + 1)).submatrix
        ((Fin.succEmb n).trans (residueProbeRows P))
        (Fin.castSuccEmb.trans (residueProbeCols P)) = 1)
      (hz : 0 ∉ Set.range (Fin.castSuccEmb.trans (residueProbeCols P))),
      (∀ L : ℕ, HasPhysicalSquareCutBefore F L →
        HasPhysicalInverseCut (embeddedNegativeInverse ((Fin.succEmb n).trans (residueProbeRows P))
          (Fin.castSuccEmb.trans (residueProbeCols P)) B) L) ∧
      (∀ (jj : ℕ+), p ≤ (jj : ℕ) → ∀ k < p,
        residueChartDeriv c.top jj (boardSeries c ((Fin.succEmb n).trans (residueProbeRows P))
          (Fin.castSuccEmb.trans (residueProbeCols P)) B k) = 0) ∧
      (∀ k < p, boardSeries c ((Fin.succEmb n).trans (residueProbeRows P))
          (Fin.castSuccEmb.trans (residueProbeCols P)) B k ∈
        residueLowerField c.top ⟨p, hp⟩) := by
  let r := (Fin.succEmb n).trans (residueProbeRows P)
  let s := Fin.castSuccEmb.trans (residueProbeCols P)
  have hr (i : Fin n) : ((r i).val : ℤ) = P.xi i.succ :=
    Int.toNat_of_nonneg (P.xi_pos i.succ).le
  have hs' (i : Fin n) : ((s i).val : ℤ) = P.zeta i.castSucc :=
    Int.toNat_of_nonneg (P.zeta_nonneg i.castSucc)
  obtain ⟨B, hAB, hBA⟩ := original_proper_residue_inverse_exists c P r s hr hs' hreg
  have hz : 0 ∉ Set.range s := by
    rintro ⟨i, hi⟩
    have h0 := hs' i
    rw [hi, Fin.val_zero, Nat.cast_zero] at h0
    have hp' := P.zeta_strictAnti (Fin.castSucc_lt_last i)
    rw [P.zeta_last] at hp'
    omega
  refine ⟨B, hAB, hBA, hz, ?_, ?_, ?_⟩
  · intro L hL
    exact residue_embedded_inverse_has_cut c r s B L
      (original_profile_flags_at_physical_cut P u hP L hL r s hr hs') hAB hBA
  · intro jj hjj k hk
    have h0 := original_profile_flags_at_physical_cut P u hP 0
      (by intro i; simp) r s hr hs'
    have h1 := original_profile_flags_at_physical_cut P u hP p hcutp r s hr hs'
    let W := residueWindowOfCuts c r s B hAB hBA (a := 0) (len := p) (by omega) h0
      (by simpa using h1)
    exact chart_deriv_creation_low_zero c W rfl hp hpK (Nat.succ_pos _) jj hjj k hk
  · intro k hk
    have h0 := original_profile_flags_at_physical_cut P u hP 0
      (by intro i; simp) r s hr hs'
    have h1 := original_profile_flags_at_physical_cut P u hP p hcutp r s hr hs'
    let W := residueWindowOfCuts c r s B hAB hBA (a := 0) (len := p) (by omega) h0
      (by simpa using h1)
    have hkN : k < (P.topVar : ℕ) + 1 := by omega
    have := creation_low_mem_lower c W rfl hp hpK (Nat.succ_pos _) ⟨k, hkN⟩ hk
    unfold boardSeries columnCoefficients
    rw [dif_pos hkN]
    exact this

/-- **A derivation killing the low letters kills the first creation coefficients of the board and
their products with the raw series.** -/
theorem board_series_low_killed {n : ℕ} {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I]
    (rows : I ↪ Fin (n + 1)) (cols : C ↪ Fin (n + 1)) (B : Matrix C I (OtherField c.top))
    {p : ℕ} (hp : 0 < p) (hpK : p ≤ (c.top : ℕ))
    (hmem : ∀ k < p, boardSeries c rows cols B k ∈ residueLowerField c.top ⟨p, hp⟩)
    (δ : Derivation ℚ (OtherField c.top) (OtherField c.top))
    (hlet : ∀ k < p, δ (residuePhysicalLetters c k) = 0) :
    (∀ r < p, δ (boardSeries c rows cols B r) = 0) ∧
    (∀ r < p, δ (PeriodicModule.rawProdCoeff (residuePhysicalLetters c) (boardSeries c rows cols B) r) = 0) := by
  have hker := derivation_kills_lower_of_letters c δ ⟨p, hp⟩ hpK hlet
  refine ⟨fun r hr => hker _ (hmem r hr), fun r hr => ?_⟩
  apply hker
  unfold PeriodicModule.rawProdCoeff
  refine Subfield.sum_mem _ fun k hk => Subfield.mul_mem _ ?_ (hmem k (by
    have := Finset.mem_range.mp hk; omega))
  exact physical_letter_mem_lower c ⟨p, hp⟩ hpK _ (by
    have := Finset.mem_range.mp hk; change r - k < p; omega)

end Board

end SkewRestorationBash
