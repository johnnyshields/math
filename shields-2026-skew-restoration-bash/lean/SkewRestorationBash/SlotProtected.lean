/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SlotProbe
import SkewRestorationBash.ProbeTerminalResidual
import SkewRestorationBash.GridNarrow

/-!
# The slot-row residual is a constant of the protected spectator

`slot_hterm_of_probes` for the protected spectators of the selected residue: the raw letters of index
at most the width are constants because the spectator moves generators above the selected prime
only, and the monic response of the `m`-block row probe is fixed whenever the spectator fixes its
modified generator.  This is the `hterm` input of the probe form of the grid unknowns at the row
slot `s < w` of attachment (a), for every width.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate MvPolynomial

namespace Rational

open PeriodicModule

/-- **The slot-row residual of the long probe is a constant of the protected spectator.** -/
theorem slot_hterm_protected {ω : MarkedInner} (hω : ω.IsLegal) {s t : ℤ}
    (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period) (hac : ω.case = .a ∨ ω.case = .c)
    {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    (hper : ω.period ≤ (c.top : ℤ)) {I : Type*} [Fintype I] (index : I → ℕ+)
    (hindex : ∀ i, c.top < index i) (weight : I → OtherField c.top) {m M n r d : ℕ} (hm : 0 < m)
    (hmM : m < M) (hs0 : 0 ≤ s) (hs : s < ω.widthZ)
    (P : CornerGluing.Profile n) (Q : CornerGluing.Profile r)
    (hP : ∃ u, P.cells = translate u (nativeRowProbe ω m))
    (hQ : ∃ u, Q.cells = translate u (nativeRowProbe ω M))
    (R C : Fin (n + 1) ↪ Fin (d + 1)) (R' C' : Fin (r + 1) ↪ Fin (d + 1))
    (hR : ∀ i, ((R i).val : ℤ) = P.xi i) (hC : ∀ i, ((C i).val : ℤ) = P.zeta i)
    (hR' : ∀ i, ((R' i).val : ℤ) = Q.xi i) (hC' : ∀ i, ((C' i).val : ℤ) = Q.zeta i)
    (B : Matrix (Fin n) (Fin n) (OtherField c.top)) (B' : Matrix (Fin r) (Fin r) (OtherField c.top))
    (hAB : (residuePhysicalRawMatrix c (d + 1)).submatrix ((Fin.succEmb n).trans R)
      (Fin.castSuccEmb.trans C) * B = 1)
    (hAB' : (residuePhysicalRawMatrix c (d + 1)).submatrix ((Fin.succEmb r).trans R')
      (Fin.castSuccEmb.trans C') * B' = 1)
    (hy : protectedResidueSpectator c index hindex weight
      (c.residueMap ((SkewRibbonPeriod.toCornerMark ω).modifiedGenerator
        (SkewRibbonPeriod.toCornerMark_isLegal hω) ⟨m, hm⟩)) = 0)
    {ns : ℕ} (hns : (ns : ℤ) = (m : ℤ) * ω.period + s) :
    protectedResidueSpectator c index hindex weight
      (rawProdCoeff (residuePhysicalLetters c) (columnCoefficients (creationColumn
        (embeddedNegativeInverse ((Fin.succEmb r).trans R') (Fin.castSuccEmb.trans C') B')
        (Shields.toeplitzLower (residuePhysicalLetters c) (d + 1)) (Pi.single 0 1))) ns) = 0 := by
  have hωc := SkewRibbonPeriod.toCornerMark_isLegal hω
  have hwp : ω.widthZ < ω.period := hω.2.2.1.2
  have hDer := protected_spectator_isDer c index hindex weight
  obtain ⟨hPs, hMtop⟩ := native_probe_schur_top hω hm P hP
  have hreg : c.residueMap (pderiv P.topVar P.schur) ≠ 0 := by
    rw [hPs]
    exact residue_native_row_probe_cofactor_regular c hωc hper ⟨m, hm⟩ P.topVar hMtop
  have hmon : Shields.convCoeff (residuePhysicalLetters c) (columnCoefficients (creationColumn
      (embeddedNegativeInverse ((Fin.succEmb n).trans R) (Fin.castSuccEmb.trans C) B)
      (residuePhysicalRawMatrix c (d + 1)) (Pi.single 0 1))) (R 0).val =
      c.residueMap P.schur / c.residueMap (pderiv P.topVar P.schur) :=
    residue_probe_convolution_is_monic c P R C hR hC B hAB hreg
  have hown := residue_native_row_probe_original_coarse c hωc hper ⟨m, hm⟩ P hPs hMtop
  have hmon' := residue_probe_creation_monic c P hreg
  have hratio : c.residueMap P.schur / c.residueMap (pderiv P.topVar P.schur) =
      c.residueMap ((SkewRibbonPeriod.toCornerMark ω).modifiedGenerator hωc ⟨m, hm⟩) /
        c.residueMap (pderiv P.topVar
          ((SkewRibbonPeriod.toCornerMark ω).modifiedGenerator hωc ⟨m, hm⟩)) := by
    rw [← hmon']
    exact hown
  refine slot_hterm_of_probes hω hph hp hac c hDer hm hmM hs0 hs P Q hP hQ R C R' C' hR hC hR' hC'
    B B' hAB hAB' (fun k hk => ?_) ?_ hns
  · exact protected_spectator_low_letter c index hindex weight (by
      have : (ω.width : ℤ) < c.top := lt_of_lt_of_le hwp hper
      have h2 : k ≤ ω.width := hk
      omega)
  · change protectedResidueSpectator c index hindex weight
      (Shields.convCoeff (residuePhysicalLetters c) (columnCoefficients (creationColumn
        (embeddedNegativeInverse ((Fin.succEmb n).trans R) (Fin.castSuccEmb.trans C) B)
        (residuePhysicalRawMatrix c (d + 1)) (Pi.single 0 1))) (R 0).val) = 0
    rw [hmon, hratio]
    exact protected_residue_monic_coarse_fixed c hωc hper ⟨m, hm⟩ P.topVar hMtop index hindex
      weight hy

end Rational

end SkewRestorationBash
