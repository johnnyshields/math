/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Periods/Periodic.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.Periods.FirstRejecting
import Mathlib.Data.ZMod.Basic

/-!
# The complete periodic alphabet

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The periods measured by strict row
replacements» (`thm:periodic-gcd`, the periodic-alphabet equivalence).

The complete periodic alphabet of modulus `d` has independent entries `h_{k, y mod d}` on the
causal gaps `(y + k, y)`, including gap zero, and no entries above the diagonal.  Its minors for the
two diagrams agree identically exactly when `d ∣ g`.

Sorry-free.
-/

namespace SkewCoframeRigidity.Periods

open SkewCofactorIndependence SkewCoframeRigidity.Coframe SkewCoframeRigidity.Exchange
  Polynomial

/-- The complete periodic alphabet of modulus `d`: the entry `(y + k, y)` is the variable
`(k, y mod d)`, for `y + k ≤ M`; all other entries vanish. -/
noncomputable def periodicL (d M : ℕ) (x y : ℕ) : MvPolynomial (ℕ × ZMod d) ℚ :=
  open Classical in
  if y ≤ x ∧ x ≤ M then MvPolynomial.X (x - y, (y : ZMod d)) else 0

variable {n : ℕ} {S : Setting n} {E : Type*} [Field E] [CharZero E] (p : Point S E)

/-- Residue classes of the components of the join graph, when `d` divides every element of
`Σ`. -/
noncomputable def compToPeriodic {Sg : Finset ℕ} {M d : ℕ} (hd : ∀ j ∈ Sg, d ∣ j) :
    CompVar Sg M → ℕ × ZMod d :=
  fun c => (c.1, Quot.lift (fun y : ℕ => (y : ZMod d)) (by
    intro y y' h
    obtain ⟨-, -, j, hj, rfl⟩ := h
    have : ((j : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff j d).2 (hd j hj)
    rw [Nat.cast_add, this, add_zero]) c.2)

/-- The substitution of the generic causal alphabet into the periodic alphabet. -/
noncomputable def toPeriodic {Sg : Finset ℕ} {M d : ℕ} (hd : ∀ j ∈ Sg, d ∣ j) :
    MvPolynomial (CompVar Sg M) ℚ →ₐ[ℚ] MvPolynomial (ℕ × ZMod d) ℚ :=
  MvPolynomial.aeval fun c => MvPolynomial.X (compToPeriodic hd c)

theorem toPeriodic_genericL {Sg : Finset ℕ} {M d : ℕ} (hd : ∀ j ∈ Sg, d ∣ j) (x y : ℕ) :
    toPeriodic (M := M) hd (genericL Sg M x y) = periodicL d M x y := by
  unfold genericL periodicL
  by_cases h : y ≤ x ∧ x ≤ M
  · rw [if_pos h, if_pos h]
    exact MvPolynomial.aeval_X _ _
  · simp [h]

theorem toPeriodic_minorOf {Sg : Finset ℕ} {M d : ℕ} (hd : ∀ j ∈ Sg, d ∣ j)
    (D : BetaDiagram (n + 1)) :
    toPeriodic (M := M) hd (minorOf (genericL Sg M) D) = minorOf (periodicL d M) D := by
  unfold minorOf
  rw [show toPeriodic (M := M) hd (Matrix.of fun i j : Fin (n + 1) =>
      genericL Sg M (D.row i).toNat (D.col j).toNat).det =
    (toPeriodic (M := M) hd : MvPolynomial (CompVar Sg M) ℚ →+* MvPolynomial (ℕ × ZMod d) ℚ)
      (Matrix.of fun i j : Fin (n + 1) => genericL Sg M (D.row i).toNat (D.col j).toNat).det from
    rfl, RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  exact toPeriodic_genericL hd _ _

/-- If `d ∣ g`, the two minors agree in the complete periodic alphabet of modulus `d`:
the periodic alphabet is a specialization of the generic commutant alphabet of
`thm:finite-exchange`. -/
theorem periodicMinor_eq_of_dvd {d : ℕ} (hdg : d ∣ p.sigma.gcd id) :
    minorOf (periodicL d S.M) S.A = minorOf (periodicL d S.M) S.B := by
  have hd : ∀ j ∈ p.sigma, d ∣ j := fun j hj => hdg.trans (Finset.gcd_dvd (f := id) hj)
  rw [← toPeriodic_minorOf hd, ← toPeriodic_minorOf hd, finite_exchange_minors p]

end SkewCoframeRigidity.Periods
