-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/CoreGeneric.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Core.CoreSlotsA

/-!
# Core words at generic residues do not depend on the outer

Supports `lem:marked-core` in `shields-2026-skew-ribbon-period.tex` (`sec:descent`), case (a).

For a legal mark `ω` of case (a) and a connected outer `D` with at least two content diagonals,
the core boundary words of `ω.compose D` at every position whose residue modulo the period is
neither phase equal `(genWordA E r - genWordB E r)_+` and `(genWordB E r - genWordA E r)_+`:
they are read off the inner `E` alone.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner MarkedInnerFacts

variable {ω : MarkedInner} {D : Diagram}

/-- The northwest core word at a generic residue is read off the inner. -/
theorem coreA_generic (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D)
    (hca : ω.case = .a) {s t : ℤ} (hph : ω.IsPhases s t) {x : ℕ} (h1 : 1 ≤ x)
    (h2 : x < span (ω.compose D)) (hs : x % ω.period.toNat ≠ s.toNat)
    (ht : x % ω.period.toNat ≠ t.toNat) :
    coreA (ω.compose D) x =
      max (genWordA ω.E (x % ω.period.toNat) - genWordB ω.E (x % ω.period.toNat)) 0 := by
  unfold coreA
  rw [wordA_generic_eq hl hD hD2 hca hph h1 h2 ht, wordB_generic_eq hl hD hD2 hca hph h1 h2 hs]

/-- The southeast core word at a generic residue is read off the inner. -/
theorem coreB_generic (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D)
    (hca : ω.case = .a) {s t : ℤ} (hph : ω.IsPhases s t) {x : ℕ} (h1 : 1 ≤ x)
    (h2 : x < span (ω.compose D)) (hs : x % ω.period.toNat ≠ s.toNat)
    (ht : x % ω.period.toNat ≠ t.toNat) :
    coreB (ω.compose D) x =
      max (genWordB ω.E (x % ω.period.toNat) - genWordA ω.E (x % ω.period.toNat)) 0 := by
  unfold coreB
  rw [wordA_generic_eq hl hD hD2 hca hph h1 h2 ht, wordB_generic_eq hl hD hD2 hca hph h1 h2 hs]

end SkewRibbonPeriod
