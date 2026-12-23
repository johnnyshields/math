/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrivateReading.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.PrivateAdapter

/-!
# The neutral reading of a strip from its cyclic matrix

Formalizes `shields-2026-skew-restoration-clock.tex`, `prop:private-period` ("Consider just one
neutral reading of `sec:domino`, with its true initial restoration ... Use integer indices by
simultaneously translating row and column by `p`").

* `P0cyc S i j = sLevel (cycProj S.L jtSeries S.û) (i - j) j`: the cyclic entries as a function on
  `ℕ × ℕ` (output `i - p ⌊j/p⌋`, input `j mod p`, zero if that output is negative).  With this `D.P`
  the identification `OneSidedAgrees` (part (B) of `LemPrivatePeriod`) holds by definition, on every
  row.
* `CycPrefixSpec p C I P₀`: the content that remains.  It is `NeutralReading.spec`: on every
  balanced prefix `[0, m]` the function `P₀` is the projection `M_{1/u} L M_{Hu}` of a padded inverse
  `L` of `M_H` on the periodic masks `{k ≠ 0 : k mod p ∈ C}`, `{k ≠ 0 : k mod p ∈ I}` and a strip
  signal `u` with the seat at the origin.
* `stripDict_of_cycPrefixSpec`: `StripDict p S` from `CycPrefixSpec` for the cyclic entries of `S`
  and the criterion for the resulting reading.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix
open SkewRestorationClock.Compensation

variable {p : ℕ}

/-- The cyclic entries of a strip as a function of the row `i` (output) and column `j` (input). -/
noncomputable def P0cyc (S : AnyStrip LambdaField p jtSeries) (i j : ℕ) : LambdaField :=
  sLevel (cycProj S.L jtSeries S.û) ((i : ℤ) - j) j

theorem oneSidedAgrees_P0cyc (S : AnyStrip LambdaField p jtSeries) :
    OneSidedAgrees p (P0cyc S) (cycProj S.L jtSeries S.û) := fun _ _ _ => rfl

/-- **The prefix reading of a periodic pair of masks.**  `NeutralReading.spec` for `P₀`. -/
def CycPrefixSpec (p : ℕ) (C I : Finset ℕ) (P₀ : ℕ → ℕ → LambdaField) : Prop :=
  ∀ m : ℕ,
    (Finset.univ.filter fun k : Fin (m + 1) => k ≠ 0 ∧ (k : ℕ) % p ∈ C).card =
      (Finset.univ.filter fun k : Fin (m + 1) => k ≠ 0 ∧ (k : ℕ) % p ∈ I).card →
    ∃ (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (u : LambdaField⟦X⟧),
    IsPaddedInverse (mulMat m jtSeries) L
      (Finset.univ.filter fun k : Fin (m + 1) => k ≠ 0 ∧ (k : ℕ) % p ∈ C)
      (Finset.univ.filter fun k : Fin (m + 1) => k ≠ 0 ∧ (k : ℕ) % p ∈ I) ∧
    IsStripSignal m (Finset.univ.filter fun k : Fin (m + 1) => k ≠ 0 ∧ (k : ℕ) % p ∈ C)
      (Finset.univ.filter fun k : Fin (m + 1) => k ≠ 0 ∧ (k : ℕ) % p ∈ I) jtSeries u ∧
    ∀ i j : Fin (m + 1), P₀ i j = projOpOf L jtSeries u i j

/-- The neutral reading with the cyclic entries of `S`, from `CycPrefixSpec`. -/
noncomputable def readingOfStrip (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries)
    (C I : Finset (Fin p))
    (hspec : CycPrefixSpec p (C.image Fin.val) (I.image Fin.val) (P0cyc S)) : NeutralReading where
  p := p
  hp := hp
  C := C.image Fin.val
  I := I.image Fin.val
  hC := fun r hr => by
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hr; exact c.2
  hI := fun r hr => by
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hr; exact c.2
  P := P0cyc S
  spec := hspec

/-- **`StripDict` from `CycPrefixSpec` and the criterion.**  `OneSidedAgrees` holds by definition of
the reading; the two named inputs are the prefix reading of the periodic masks (B2) and
`PrivatePeriodCriterion` of the resulting reading (A). -/
theorem stripDict_of_cycPrefixSpec (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries)
    (C I : Finset (Fin p))
    (hspec : CycPrefixSpec p (C.image Fin.val) (I.image Fin.val) (P0cyc S))
    (hcrit : PrivatePeriodCriterion (readingOfStrip hp S C I hspec)) : StripDict p S :=
  ⟨readingOfStrip hp S C I hspec, rfl, hcrit, oneSidedAgrees_P0cyc S⟩

end SkewRestorationClock.Domino
