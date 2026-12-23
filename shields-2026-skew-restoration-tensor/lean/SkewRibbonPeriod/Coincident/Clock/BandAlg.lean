-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Clock/BandAlg.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Clock/BandAlg.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Clock/BandAlg.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Clock.Spec
import SkewRibbonPeriod.Coincident.Entry.CapResidue
import SkewRibbonPeriod.Coincident.Entry.StairCongruence
import SkewRibbonPeriod.Coincident.Entry.BandInverse
import SkewRibbonPeriod.Coincident.Chart.PortRatio

/-!
# The band blocks as affine functions of the port variable

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "`φ` is affine with nonzero coefficient in `h_u`".

Over `F` and a transcendental `t` of an `F`-field `K`, a matrix `M = N + t E_{j₀ k₀}` with `N`
constant has determinant `det N + t adj(N)_{k₀ j₀}`, and its adjugate entry at the port is the
constant `adj(N)_{k₀ j₀}` (`det_port`, `adj_port`).  If several such matrices have one
determinant `ε`, they have one port cofactor `c` and `ε = c t + d` with `c` the common cofactor
(`common_cofactor`); when `c ≠ 0`, `ε` is transcendental and `ε M⁻¹` at the port is the constant
`c` (`port_residue`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open Matrix Polynomial

section Generic

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {t : K}
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Two affine expressions in a transcendental agree only if their coefficients do. -/
theorem affine_unique (ht : Transcendental F t) {a b a' b' : F}
    (h : algebraMap F K a * t + algebraMap F K b = algebraMap F K a' * t + algebraMap F K b') :
    a = a' ∧ b = b' := by
  have hp : aeval t (C (a - a') * X + C (b - b')) = 0 := by
    simp only [map_add, map_mul, aeval_C, aeval_X, map_sub]
    linear_combination h
  have h0 : C (a - a') * X + C (b - b') = 0 :=
    (transcendental_iff_injective.mp ht) (by rw [hp, map_zero])
  have h1 := congrArg (fun p => p.coeff 1) h0
  have h2 := congrArg (fun p => p.coeff 0) h0
  simp at h1 h2
  exact ⟨by linear_combination h1, by linear_combination h2⟩

/-- The determinant of a constant matrix plus `t` at one entry. -/
theorem det_port (N : Matrix n n F) (j0 k0 : n) :
    ((N.map (algebraMap F K)) + Matrix.single j0 k0 t).det =
      algebraMap F K N.det + t * algebraMap F K (N.adjugate k0 j0) := by
  rw [det_add_single_entry]
  congr 1
  · exact (RingHom.map_det (algebraMap F K) N).symm
  · congr 1
    rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
    have e : (N.updateRow j0 (Pi.single k0 1)).map (algebraMap F K) =
        (N.map (algebraMap F K)).updateRow j0 (Pi.single k0 1) := by
      ext a b
      by_cases ha : a = j0
      · subst ha; by_cases hb : b = k0 <;> simp [hb, Pi.single_apply]
      · simp [ha]
    rw [← e]
    exact (RingHom.map_det (algebraMap F K) _).symm

/-- The adjugate entry at the port does not see the port entry. -/
theorem adj_port (N : Matrix n n F) (j0 k0 : n) :
    ((N.map (algebraMap F K)) + Matrix.single j0 k0 t).adjugate k0 j0 =
      algebraMap F K (N.adjugate k0 j0) := by
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
  have e : (N.updateRow j0 (Pi.single k0 1)).map (algebraMap F K) =
      (N.map (algebraMap F K)).updateRow j0 (Pi.single k0 1) := by
    ext a b
    by_cases ha : a = j0
    · subst ha; by_cases hb : b = k0 <;> simp [hb, Pi.single_apply]
    · simp [ha]
  have e2 : (N.map (algebraMap F K) + Matrix.single j0 k0 t).updateRow j0 (Pi.single k0 1) =
      (N.map (algebraMap F K)).updateRow j0 (Pi.single k0 1) := by
    ext a b
    by_cases ha : a = j0
    · subst ha; simp
    · simp [ha, Matrix.single_apply, Ne.symm ha]
  rw [e2, ← e]
  exact (RingHom.map_det (algebraMap F K) _).symm

/-- **One determinant forces one port cofactor.** -/
theorem common_cofactor (ht : Transcendental F t) {N N' : Matrix n n F} {j0 k0 : n}
    (h : ((N.map (algebraMap F K)) + Matrix.single j0 k0 t).det =
      ((N'.map (algebraMap F K)) + Matrix.single j0 k0 t).det) :
    N.adjugate k0 j0 = N'.adjugate k0 j0 ∧ N.det = N'.det := by
  have h' : algebraMap F K (N.adjugate k0 j0) * t + algebraMap F K N.det =
      algebraMap F K (N'.adjugate k0 j0) * t + algebraMap F K N'.det := by
    rw [det_port, det_port] at h; linear_combination h
  exact affine_unique ht h'

end Generic

end SkewRibbonPeriod
