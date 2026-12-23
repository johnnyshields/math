/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.Chronological.Bridge
import SkewCoframeRigidity.Periods.Periodic

/-!
# The complete periodic alphabet and the colored word counts

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Chronological departure colors»
(`thm:chronological-periods`), the last step of the converse: equal colored word counts give equal
minors in the complete periodic alphabet of modulus `d` of `thm:periodic-gcd`.

* `minorOf_periodicL_eq_flagMinor`: the minor of the complete periodic alphabet
  `Periods.periodicL d M` on a member diagram is `flagMinor` of the flag pair on the periodic
  matrix `polyPer` with the variables `(k, y mod d)`.
* `periodicMinor_eq_of_colorCount_eq`: equal colored word counts give equal periodic minors.

Sorry-free.
-/

namespace SkewCoframeRigidity.Chronological

open SkewCofactorIndependence SkewCoframeRigidity.Exchange SkewParityWord

variable {n : ℕ}

/-- The variables of the complete periodic alphabet of modulus `d`: the entry on gap `k` at a
start of residue `i` is `(k, i mod d)`. -/
def periodicVar (d : ℕ) (k i : ℕ) : ℕ × ZMod d := (k, (i : ZMod d))

/-- The minor of the complete periodic alphabet on a member diagram is the minor of its flag pair
on the periodic matrix. -/
theorem minorOf_periodicL_eq_flagMinor (S : Setting n) (d : ℕ) (D : BetaDiagram (n + 1))
    (hD : S.IsMember D) :
    minorOf (Periods.periodicL d S.M) D =
      flagMinor (pairOf S D hD) (polyPer (N := S.M) d (periodicVar d)) := by
  rw [← minorOf_eq_flagMinor S D hD]
  congr 1
  funext x y
  unfold Periods.periodicL extend polyPer
  by_cases h : y ≤ x ∧ x ≤ S.M
  · rw [ite_eq_left h, dite_eq_left ⟨by omega, by omega⟩]
    simp only [Matrix.of_apply, ite_eq_left h.1, periodicVar, ZMod.natCast_mod]
  · rw [ite_eq_right h]
    by_cases h2 : x < S.M + 1 ∧ y < S.M + 1
    · rw [dite_eq_left h2]
      simp only [Matrix.of_apply]
      have : ¬ y ≤ x := fun hy ↦ h ⟨hy, by omega⟩
      rw [ite_eq_right this]
    · rw [dite_eq_right h2]

/-- Equal colored word counts of the two diagrams of a comparison give equal minors in the
complete periodic alphabet of modulus `d`. -/
theorem periodicMinor_eq_of_colorCount_eq (S : Setting n) {d : ℕ} (hd : 0 < d)
    (hC : ∀ w, colorCount d (pairOf S S.A (memA S)) w = colorCount d (pairOf S S.B (memB S)) w) :
    minorOf (Periods.periodicL d S.M) S.A = minorOf (Periods.periodicL d S.M) S.B := by
  rw [minorOf_periodicL_eq_flagMinor S d S.A (memA S),
    minorOf_periodicL_eq_flagMinor S d S.B (memB S)]
  exact flagMinor_polyPer_eq hd (pairOf_eps_eq S) hC (periodicVar d)

end SkewCoframeRigidity.Chronological
