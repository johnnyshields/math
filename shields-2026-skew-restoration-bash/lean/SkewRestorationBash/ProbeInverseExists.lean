/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.LongProbeBoard
import SkewRestorationBash.Exit.MultipleCoarseChain

/-!
# The inverse data of a native row probe exists

For a legal mark, a selected coordinate whose top is at least the period, and the profile `Q` of the
native `m`-block row probe with its row and column embeddings into a board of size `d₀ + 1`, the
proper block `T(h).submatrix rows₀ cols₀` of the raw Toeplitz matrix of the residue letters is
invertible: it is the matrix `(h_{ξ_i - ζ_j})` of the proper rows and columns of `Q`, whose residue
is a unit because the proper cofactor of a native row probe is regular at the selected prime.  So
the binders `B₀`, `hAB₀` of `grid_unknowns_general_der₀` are satisfiable for every probe, not only
for the single-row probes of the witness.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

/-- **The proper Toeplitz block of a native row probe has an inverse over the residue field.** -/
theorem exists_probe_inverse {ω : MarkedInner} (hω : ω.IsLegal) {Y : CornerGluing.Diagram}
    {hY : CornerGluing.IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    (hper : (SkewRibbonPeriod.toCornerMark ω).period ≤ (c.top : ℤ)) {m : ℕ} (hm : 0 < m)
    {r₀ : ℕ} (Q : CornerGluing.Profile r₀)
    (hQ : ∃ v, Q.cells = translate v (nativeRowProbe ω m)) {d₀ : ℕ}
    (R₀ C₀ : Fin (r₀ + 1) ↪ Fin (d₀ + 1)) (hR₀ : ∀ i, ((R₀ i).val : ℤ) = Q.xi i)
    (hC₀ : ∀ i, ((C₀ i).val : ℤ) = Q.zeta i) :
    ∃ B₀ : Matrix (Fin r₀) (Fin r₀) (OtherField c.top),
      (Shields.toeplitzLower (residuePhysicalLetters c) (d₀ + 1)).submatrix
        ((Fin.succEmb r₀).trans R₀) (Fin.castSuccEmb.trans C₀) * B₀ = 1 := by
  obtain ⟨hS, hT⟩ := Rational.native_probe_schur_top hω hm Q hQ
  have hωc := SkewRibbonPeriod.toCornerMark_isLegal hω
  have hreg := native_probe_cofactor_regular c hωc hper ⟨m, hm⟩ Q hS hT
  have hunit := numerator_beta_isUnit c Q hreg
  have hA : (Shields.toeplitzLower (residuePhysicalLetters c) (d₀ + 1)).submatrix
      ((Fin.succEmb r₀).trans R₀) (Fin.castSuccEmb.trans C₀) =
      vertexBetaMatrix c.residueMap (numeratorRows Q) (numeratorCols Q) := by
    ext i j
    have := residuePhysicalRawMatrix_apply c (R₀ i.succ) (C₀ j.castSucc)
    rw [residuePhysicalRawMatrix] at this
    simp only [Matrix.submatrix_apply, Function.comp_apply, Function.Embedding.trans_apply,
      Fin.coe_succEmb, Fin.coe_castSuccEmb] at this ⊢
    rw [this, hR₀, hC₀]
    rfl
  rw [hA]
  rw [Matrix.isUnit_iff_isUnit_det] at hunit
  exact ⟨_, Matrix.mul_nonsing_inv _ hunit⟩

end SkewRestorationBash
