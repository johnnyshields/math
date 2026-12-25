/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Periods/PeriodicIff.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.Periods.ShiftMinor

/-!
# The periodic-alphabet equivalence

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The periods measured by strict row
replacements» (`thm:periodic-gcd`): the two original minors agree identically in the complete
periodic alphabet of modulus `d` if and only if `d ∣ g`, `g = gcd Σ`.

The direction `d ∣ g ⟹ equality` specializes `Exchange.finite_exchange_minors`; the converse is
independent of it.  Sorry-free.
-/

namespace SkewCoframeRigidity.Periods

open SkewCofactorIndependence SkewCoframeRigidity.Coframe SkewCoframeRigidity.Exchange
  Polynomial

variable {n : ℕ} {S : Setting n} {E : Type*} [Field E] [CharZero E] (p : Point S E)

/-- `thm:periodic-gcd`, last sentence, converse direction: if the two minors agree in the complete
periodic alphabet of modulus `d`, then `d ∣ g`.  Independent of `Exchange.finite_exchange_minors`. -/
theorem dvd_gcd_of_periodicMinor_eq {d : ℕ} (hd : 0 < d)
    (h : minorOf (periodicL d S.M) S.A = minorOf (periodicL d S.M) S.B) :
    d ∣ p.sigma.gcd id :=
  (remainders_zero_iff p hd).1 fun _ ht => remainder_eq_zero_of_periodicMinor_eq hd h ht

/-- `thm:periodic-gcd`: the two original minors agree identically in the complete periodic
alphabet of modulus `d` if and only if `d ∣ g`. -/
theorem periodicMinor_eq_iff {d : ℕ} (hd : 0 < d) :
    minorOf (periodicL d S.M) S.A = minorOf (periodicL d S.M) S.B ↔ d ∣ p.sigma.gcd id := by
  constructor
  · exact dvd_gcd_of_periodicMinor_eq p hd
  · exact periodicMinor_eq_of_dvd p

end SkewCoframeRigidity.Periods
