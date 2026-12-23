/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Domino.Cyclotomic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# The field with a primitive `p`-th root of unity

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`): "take a primitive `p`-th root of unity `ζ`" over the field of the letters.

Over a characteristic-zero field `K` on which `Φ_p` is irreducible, `AdjoinRoot (Φ_p)` is a field
of characteristic zero in which `AdjoinRoot.root` is a primitive `p`-th root of unity and
`p ≠ 0`.  For the field of the letters, irreducibility is `cyclotomic_irreducible_fractionRing`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open Polynomial

variable {K : Type*} [Field K] [CharZero K] {p : ℕ}

/-- The field `K' = K[ζ]`. -/
abbrev CycField (K : Type*) [Field K] (p : ℕ) [Fact (Irreducible (cyclotomic p K))] : Type _ :=
  AdjoinRoot (cyclotomic p K)

instance [Fact (Irreducible (cyclotomic p K))] : CharZero (CycField K p) :=
  charZero_of_injective_algebraMap (algebraMap K (CycField K p)).injective

theorem cycField_isPrimitiveRoot (hp : 0 < p) [Fact (Irreducible (cyclotomic p K))] :
    IsPrimitiveRoot (AdjoinRoot.root (cyclotomic p K) : CycField K p) p := by
  have h : (cyclotomic p (CycField K p)).IsRoot (AdjoinRoot.root (cyclotomic p K)) := by
    rw [Polynomial.IsRoot, ← map_cyclotomic p (algebraMap K (CycField K p)), eval_map]
    exact AdjoinRoot.eval₂_root (cyclotomic p K)
  exact (isRoot_cyclotomic_iff_charZero hp).mp h

theorem cycField_natCast_ne_zero (hp : 0 < p) [Fact (Irreducible (cyclotomic p K))] :
    (p : CycField K p) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'

end SkewRestorationClock.Domino
