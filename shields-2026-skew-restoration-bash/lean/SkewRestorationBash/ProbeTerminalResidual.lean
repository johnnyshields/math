/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.ResidueProbePrefix
import SkewRestorationBash.ResidueProbeMonic

/-!
# The terminal residual of a long native row probe is a constant of the protected spectator

At the true terminal of a shorter native row probe, the product with the raw series of the
coframe of a longer probe is the monic response of the shorter probe, and that response is fixed by
every protected spectator that fixes the coarse generator.  This is the `hterm` input of
`grid_unknowns_coarse_of_probe` at the terminal residue, in the narrow convention
(attachment (a), width at most one).

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate MvPolynomial

/-- **`hterm` at the terminal residue.**  Special case (attachment (a), width at most one) of
`Rational.terminal_hterm_protected` and `Rational.grid_unknowns_general_der₀`. -/
theorem long_probe_terminal_residual_fixed {ω : MarkedInner} (hω : ω.IsLegal)
    (ha : ω.case = .a) (hw : ω.widthZ ≤ 1) (hp : 2 ≤ ω.period)
    {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    {m M n r d : ℕ} (hm : 0 < m) (hmM : m < M)
    (P : CornerGluing.Profile n) (Q : CornerGluing.Profile r)
    (hP : ∃ u, P.cells = translate u (nativeRowProbe ω m))
    (hQ : ∃ u, Q.cells = translate u (nativeRowProbe ω M))
    (R C : Fin (n + 1) ↪ Fin (d + 1)) (R' C' : Fin (r + 1) ↪ Fin (d + 1))
    (hR : ∀ i, ((R i).val : ℤ) = P.xi i) (hC : ∀ i, ((C i).val : ℤ) = P.zeta i)
    (hR' : ∀ i, ((R' i).val : ℤ) = Q.xi i) (hC' : ∀ i, ((C' i).val : ℤ) = Q.zeta i)
    (B : Matrix (Fin n) (Fin n) (OtherField c.top))
    (B' : Matrix (Fin r) (Fin r) (OtherField c.top))
    (hreg : c.residueMap (pderiv P.topVar P.schur) ≠ 0)
    (hPs : P.schur = (SkewRibbonPeriod.toCornerMark ω).rowSchur (SkewRibbonPeriod.toCornerMark_isLegal hω) ⟨m, hm⟩)
    (hMtop : (P.topVar : ℤ) = (m : ℤ) * (SkewRibbonPeriod.toCornerMark ω).period + (SkewRibbonPeriod.toCornerMark ω).width)
    (hper : (SkewRibbonPeriod.toCornerMark ω).period ≤ (c.top : ℤ))
    {I : Type*} [Fintype I] (index : I → ℕ+) (hindex : ∀ i, c.top < index i)
    (weight : I → OtherField c.top)
    (hy : protectedResidueSpectator c index hindex weight
      (c.residueMap ((SkewRibbonPeriod.toCornerMark ω).modifiedGenerator (SkewRibbonPeriod.toCornerMark_isLegal hω) ⟨m, hm⟩)) = 0) :
    let H := residuePhysicalRawMatrix c (d + 1)
    let rows := (Fin.succEmb n).trans R
    let cols := Fin.castSuccEmb.trans C
    let rows' := (Fin.succEmb r).trans R'
    let cols' := Fin.castSuccEmb.trans C'
    H.submatrix rows cols * B = 1 →
    B * H.submatrix rows cols = 1 →
    H.submatrix rows' cols' * B' = 1 →
    protectedResidueSpectator c index hindex weight
      (Shields.convCoeff (residuePhysicalLetters c)
        (columnCoefficients (creationColumn (embeddedNegativeInverse rows' cols' B') H
          (Pi.single 0 1))) (R 0).val) = 0 := by
  intro H rows cols rows' cols' hAB hBA hAB'
  have hlong := residue_long_probe_at_short_top hω ha hw hp c hm hmM P Q hP hQ R C R' C' hR hC hR' hC'
    B B' hreg hAB hBA hAB'
  rw [hlong]
  have hωc := SkewRibbonPeriod.toCornerMark_isLegal hω
  have hown := residue_native_row_probe_original_coarse c hωc hper ⟨m, hm⟩ P hPs hMtop
  have hmon := residue_probe_creation_monic c P hreg
  have hratio : c.residueMap P.schur / c.residueMap (pderiv P.topVar P.schur) =
      c.residueMap ((SkewRibbonPeriod.toCornerMark ω).modifiedGenerator hωc ⟨m, hm⟩) /
        c.residueMap (pderiv P.topVar
          ((SkewRibbonPeriod.toCornerMark ω).modifiedGenerator hωc ⟨m, hm⟩)) := by
    rw [← hmon]
    exact hown
  rw [hratio]
  exact protected_residue_monic_coarse_fixed c hωc hper ⟨m, hm⟩ P.topVar hMtop index hindex weight hy

end SkewRestorationBash
