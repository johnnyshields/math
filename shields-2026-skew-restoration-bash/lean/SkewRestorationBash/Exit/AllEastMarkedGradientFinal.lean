/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastMarkedChangeSpanLt
import SkewRestorationBash.Exit.MarkedChangeEnergyLocals

/-!
# The marked gradient of the all-east mate

Offset-`d` entries of an adjacent marked change are regular at every selected prime other than the
terminal one.  The energy identity of the marked traces at the offset `d` has, at such a prime, the
regular first-row coefficient of `all_east_cap_edge_hcc` as its normalizer, so the sum of the squares
of the residues of the monic-cleared diagonal entries is zero.  Each entry is the difference of two
raw private entries, and a raw private entry has at most a simple pole at a selected prime
(`ordinary_private_raw_monic_local`).  The residue field is formally real, so every residue is zero
and every entry is regular.  Together with the terminal prime and the primes of span `d`
(`all_east_marked_change_regular_span_d`), and the primes of span below `d`, this discharges the
marked exclusion, and `AllEastMarkedGradient` holds with no premise.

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
/-- **Offset-`d` entries of an adjacent marked change are regular at every selected prime other than the terminal one.** -/
theorem all_east_marked_change_regular_other_prime {χ : Chart} {H : Diagram} {N : ℕ}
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
        (cS : SelectedCoordinate P hP),
        CornerGluing.cellSchur P hP.1 ≠ CornerGluing.cellSchur U hU.1 →
        ∀ j, j + 1 < span χ.D - 1 → ∀ i k : Fin (χ.ω.width + 1),
          k.val = i.val + (χ.ω.width - c.val) →
          ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
            (noTailWindow (oneTailOriginalRead H hH hNH false)
                (χ.ω.period.toNat + (j + 1) * χ.ω.period.toNat) (χ.ω.width + 1) -
              noTailWindow (oneTailOriginalRead H hH hNH false)
                (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1)) i k) := by
  classical
  obtain ⟨c, U, hU, hspec⟩ :=
    mate_first_row_bit_sum hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH hHTop hAE
  refine ⟨c, U, hU, hspec, ?_⟩
  intro hUpper P hP cS hne j hj i k hik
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
  have obs := all_east_marked_traces hχ hW hHH hI hph hshort hF hNF hH hs hNH hAE
  obtain ⟨z0, hz0⟩ := hcc c U hU hspec false P hP cS hne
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
        (noTailConnection (h false) (1 * p) (w - c.val) 0 -
          noTailConnection (h true) (1 * p) (w - c.val) 0) := by
    rw [map_mul, hconn false, hconn true]
    congr 1
  have hres0 : cS.regularResidue (selectedBirthMonic cS * z0) = 0 := by
    rw [map_mul, selected_birth_monic_residue, zero_mul]
  have hloc : ∀ (j' : Fin (M - 1 - 1)) (i' : Fin (w + 1)), ∃ z : cS.RegularRing,
      privatePhysicalLocal cS z = privatePhysicalLocal cS (selectedBirthMonic cS) *
        (ordinaryStrideShift CohField (w + 1) (w - c.val) *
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
    obs (w - c.val) hdw (fun j' hj' => hUpper j' hj') (selectedBirthMonic cS * z0) hzcloc hres0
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

/-- **`AllEastMarkedGradient`.** -/
theorem all_east_marked_gradient : AllEastMarkedGradient := by
  classical
  apply all_east_marked_gradient_of_larger_spans
  intro H χ s₀ N hE hH hNH hM3 c hcR hUp P hP cS hsp j hj i k hik
  have hE' := hE
  obtain ⟨hχ, -, hs, hI, hW, hHH, hph, hshort, hNF, -, -, hae⟩ := hE'
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  have hFTop := (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top
  have hHTop := (oneTailOriginalRead H hH hNH false).top
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  obtain ⟨c₂, U, hU, hspec, hreg⟩ := all_east_marked_change_regular_other_prime hχ hW hHH hI hph
    hshort hF hNF hFTop hH hs hNH hHTop hae
  have hcutF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 (by omega)
  have hcc : c₂ = c := BlockCorner.ReaderStart.unique (hspec.1 hcutF) (hcR hcutF)
  subst hcc
  have hspanU : CornerGluing.span U = χ.ω.width - c₂.val := hspec.2.2.2.2.1
  have hne : CornerGluing.cellSchur P hP.1 ≠ CornerGluing.cellSchur U hU.1 := by
    intro hPU
    have h2 := congrArg polynomialSpan hPU
    rw [CornerGluing.polynomialSpan_cellSchur hP,
      CornerGluing.polynomialSpan_cellSchur (show CornerGluing.IsConnectedSkew U from hU)] at h2
    omega
  exact hreg hUp P hP cS hne j hj i k hik

end SkewRestorationBash
