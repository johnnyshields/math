/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/PrivatePeriodDefs.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import SkewRibbonCoarsenings.Normalization
import SkewRibbonAYB.Subgroup

/-!
# Private period: statements

Formalizes `shields-2026-skew-ribbon-ayb.tex`, section `sec:two-readings`
(`prop:private-period`, with `eq:cyclic`, `eq:linear-slice`, `eq:linear`).

Two cut sets `S, S'` of weight `N` carry the cut bits `c = cutInd N S`, `d = cutInd N S'`
(`SkewRibbonCoarsenings.cutInd`); the contrasts are `a_i = c_i - d_i` and `b_i = c_i - d_{N-i}`
(`contrA`, `contrB`), and `v_i = 1 - c_i - c_{N-i}` (`vBit`).  `AybIdentities` collects the
hypotheses on the contrasts: both are odd and nonzero with disjoint supports, and the cyclic
identity `eq:cyclic` and the linear identity `eq:linear` hold.  `PrivatePeriodConclusion` is
the conclusion of `prop:private-period` for the direct reading (the other reading replaces `S'`
by its reversal).  Sorry-free.
-/

namespace SkewRibbonAYB

open SkewRibbonCoarsenings

section Statements

variable {N : ℕ}

/-- The contrast `a_i = c_i - d_i` of two cut words. -/
def contrA (c d : ZMod N → ℤ) : ZMod N → ℤ := fun x => c x - d x

/-- The contrast `b_i = c_i - d_{N-i}` of a cut word with the reflection of another. -/
def contrB (c d : ZMod N → ℤ) : ZMod N → ℤ := fun x => c x - d (-x)

/-- The function `v_i = 1 - c_i - c_{N-i}` of `sec:two-readings`. -/
def vBit (c : ZMod N → ℤ) (x : ZMod N) : ℤ := 1 - c x - c (-x)

/-- The slice `L_f(t, i)` of `eq:linear-slice`, for `v = vBit c`; it is zero unless `t < i < N`. -/
def sliceL (v f : ZMod N → ℤ) (t i : ℕ) : ℤ :=
  if t < i ∧ i < N then
    (v i - v t) * f ((i - t : ℕ) : ZMod N) + (v ((i - t : ℕ) : ZMod N) - v t) * f i
      + f t * (v i - v ((i - t : ℕ) : ZMod N))
  else 0

/-- The linear identity `eq:linear` for contrasts `a, b` and `v`: for `1 ≤ t < N` and
`i + j + k = 2 N + t` with `1 ≤ i, j, k ≤ N`, the cyclic sum of
`L_a(t,i)(b_j + b_k) + L_b(t,i)(a_j + a_k)` vanishes. -/
def LinearIdentity (v a b : ZMod N → ℤ) : Prop :=
  ∀ t i j k : ℕ, 1 ≤ t → t < N → 1 ≤ i → i ≤ N → 1 ≤ j → j ≤ N → 1 ≤ k → k ≤ N →
    i + j + k = 2 * N + t →
    (sliceL v a t i * (b j + b k) + sliceL v b t i * (a j + a k))
      + (sliceL v a t j * (b k + b i) + sliceL v b t j * (a k + a i))
      + (sliceL v a t k * (b i + b j) + sliceL v b t k * (a i + a j)) = 0

end Statements

/-- The identities that the two readings of an equal pair of ribbons impose on the contrasts
`a = c - d`, `b = c - d(-·)` of their cut words: `a, b` are odd and nonzero with disjoint
supports, and `eq:cyclic` and `eq:linear` hold.  Here `c, d` are the cut indicators of `S, S'`
on `ℤ/N`. -/
structure AybIdentities (N : ℕ) (S S' : Finset ℕ) : Prop where
  odd_a : IsOdd (contrA (cutInd N S) (cutInd N S'))
  odd_b : IsOdd (contrB (cutInd N S) (cutInd N S'))
  a_ne : contrA (cutInd N S) (cutInd N S') ≠ 0
  b_ne : contrB (cutInd N S) (cutInd N S') ≠ 0
  disj : ∀ x, contrA (cutInd N S) (cutInd N S') x = 0 ∨ contrB (cutInd N S) (cutInd N S') x = 0
  cyclic : SwitchLemma.CyclicIdentity (contrA (cutInd N S) (cutInd N S'))
    (contrB (cutInd N S) (cutInd N S'))
  linear : LinearIdentity (vBit (cutInd N S)) (contrA (cutInd N S) (cutInd N S'))
    (contrB (cutInd N S) (cutInd N S'))

/-- The conclusion of `prop:private-period` for two cut words `c, d : ℤ/N → ℤ` (the direct
reading).  There are `p = gcd(N, supp a)` (`supportGcd`), with `N / p ≥ 3`, a nonzero odd
function `B` on `ℤ/p` with `b = B` off `pℤ`, whose least period `ℓ` (dividing `p`) is at
least three; the two cut words agree off `pℤ`; off `ℓℤ` the word `c` is `p`-periodic and
satisfies `c_i - c_{N-i} = B(i)`; and `c_i = c_{N-i}` on `ℓℤ ∖ pℤ`. -/
def PrivatePeriodWords (N : ℕ) (c d : ZMod N → ℤ) : Prop :=
  ∃ (p ℓ : ℕ) (hp : p ∣ N) (B : ZMod p → ℤ),
    p = supportGcd (contrA c d) ∧ 3 ≤ N / p ∧ IsOdd B ∧ B ≠ 0 ∧
    (∀ x : ZMod N, ¬ p ∣ x.val → contrB c d x = B (ZMod.castHom hp (ZMod p) x)) ∧
    IsLeastPeriod B ℓ ∧ 3 ≤ ℓ ∧
    (∀ x : ZMod N, ¬ p ∣ x.val → c x = d x) ∧
    (∀ x : ZMod N, ¬ ℓ ∣ x.val → c (x + p) = c x) ∧
    (∀ x : ZMod N, ¬ ℓ ∣ x.val → c x - c (-x) = B (ZMod.castHom hp (ZMod p) x)) ∧
    (∀ x : ZMod N, ℓ ∣ x.val → ¬ p ∣ x.val → c x = c (-x))

/-- The conclusion of `prop:private-period` for the cut sets `S, S'` of weight `N`: the
conclusion `PrivatePeriodWords` for their cut words. -/
def PrivatePeriodConclusion (N : ℕ) (S S' : Finset ℕ) : Prop :=
  PrivatePeriodWords N (cutInd N S) (cutInd N S')

end SkewRibbonAYB
