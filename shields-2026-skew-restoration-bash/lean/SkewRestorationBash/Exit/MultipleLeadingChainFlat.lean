/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleCoarseOnly
import SkewRestorationBash.Exit.MultipleDegreeAdditivity

/-!
# Spectator flatness of the leading-chain factors: the intermediate form

Manuscript, `a22repeat:all-phase`: "At \(\chi=0\) the matrix is triangular, so
\(\det\mathcal H_H(0)=\prod_{i=0}^e B_i(0)\ne0\).  Lemma~\ref{a22repeat:image-ring} makes this
product spectator-flat.  Each denominator is itself spectator-flat and \(f\)-regular.  After
clearing them, every factor is a polynomial in the same physical spectators over the residue
fraction field of the coarse pivot ring.  Degree additivity in each spectator forces every
\(B_i(0)\) to be spectator-flat individually."

The flatness of an individual factor `B_i(0) = χ̄_{Z_i}` is a consequence of the flatness of the
whole parent `H` and of every other factor of the chain, not a property of the numerator `Z_i`
alone: a hook `(4,1)` of top `5` has a monic response with a nonzero derivative along `h_4`
(`scripts/check_spectator_flat_instance.py`), while the native row probes are flat.  The statement
below is the exact shape in which the paper's step is used, with each input named and owned.

`LeadingChainFlatness` is an intermediate form.  Its fields are not proved in the tree, and the
structure must not be read as a closer for the several-component proposition.

* `frame`, owner: the coordinate theorem.  "Triangular inversion is a polynomial change of
  coordinates over \(\mathbb K\) between the original high raws and \((\mathbf y,\mathbf z)\)."
  The coarse field `F`, the spectators `z`, their algebraic independence, the flatness of every
  element of `F`, and that every flat element lies in `F`.
* `hessenberg`, owner: the residue Hessenberg determinant identity.  "\(\det\mathcal
  H_H(\chi)=(-\chi)^e\chi_H\)" and, at \(\chi=0\), "\(\det\mathcal H_H(0)=\prod_{i=0}^e
  B_i(0)\)": the product of the factors is the leading coefficient of `χ_H`.
* `parent_flat`, owner: Lemma `a22repeat:image-ring`.  The whole of `H` belongs to
  \(\mathbb K[\mathbf y]\), so its leading coefficient at `f` is spectator-flat.
* `polynomial_form`, owner: the regularity and flatness of the denominators.  "Each denominator is
  itself spectator-flat and \(f\)-regular.  After clearing them, every factor is a polynomial in
  the same physical spectators over the residue fraction field of the coarse pivot ring."
-/

open MvPolynomial

namespace SkewRestorationBash

variable {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y}
variable (c : SkewCornerDescent.Matrix.SelectedCoordinate Y hY)

/-- The coordinate frame of the residue field: a coarse subfield `F`, spectators independent over
it, with `F` exactly the spectator-flat elements. -/
structure SpectatorFrame (ω : CornerGluing.MarkedInner) (hω : ω.IsLegal) (M₀ : ℕ) where
  /-- The residue field of the coarse pivot ring. -/
  F : Type
  [field : Field F]
  [alg : Algebra F (SkewCornerDescent.Matrix.OtherField c.top)]
  /-- The spectators. -/
  σ : Type
  z : σ → SkewCornerDescent.Matrix.OtherField c.top
  indep : AlgebraicIndependent F z
  /-- Every coarse element is spectator-flat. -/
  coarse_flat : ∀ b : F, SpectatorFlat c ω hω M₀ (algebraMap F _ b)
  /-- Every spectator-flat element is coarse. -/
  flat_coarse : ∀ x, SpectatorFlat c ω hω M₀ x → ∃ b : F, x = algebraMap F _ b

attribute [instance] SpectatorFrame.field SpectatorFrame.alg

/-- **Intermediate form of the leading-chain flatness.**  Given the coordinate frame, factors
`B_i` that are polynomials in the spectators times nonzero coarse elements, whose product is the
spectator-flat leading coefficient `χ₀` of the parent, are each spectator-flat. -/
theorem leading_chain_factors_flat {ω : CornerGluing.MarkedInner} {hω : ω.IsLegal} {M₀ : ℕ}
    (fr : SpectatorFrame c ω hω M₀) {e : ℕ} (B : Fin (e + 1) → SkewCornerDescent.Matrix.OtherField c.top)
    (χ₀ : SkewCornerDescent.Matrix.OtherField c.top)
    (hessenberg : ∏ i, B i = χ₀) (parent_flat : SpectatorFlat c ω hω M₀ χ₀)
    (N : Fin (e + 1) → MvPolynomial fr.σ fr.F) (u : Fin (e + 1) → fr.F)
    (hN : ∀ i, N i ≠ 0) (hu : ∀ i, u i ≠ 0)
    (polynomial_form : ∀ i, B i = aeval fr.z (N i) * algebraMap fr.F _ (u i)) :
    ∀ i, SpectatorFlat c ω hω M₀ (B i) := by
  obtain ⟨a, ha⟩ := fr.flat_coarse χ₀ parent_flat
  have hprod : ∏ i ∈ Finset.univ, (aeval fr.z (N i) * algebraMap fr.F _ (u i)) =
      algebraMap fr.F _ a := by
    rw [← ha, ← hessenberg]
    exact Finset.prod_congr rfl fun i _ => (polynomial_form i).symm
  intro i
  obtain ⟨b, hb⟩ := factors_flat_of_product_flat fr.indep Finset.univ N u (fun i _ => hN i)
    (fun i _ => hu i) a hprod i (Finset.mem_univ i)
  rw [polynomial_form i, hb]
  exact fr.coarse_flat b

end SkewRestorationBash
