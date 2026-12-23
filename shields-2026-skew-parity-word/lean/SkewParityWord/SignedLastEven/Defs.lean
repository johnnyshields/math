/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib
import SkewParityWord.LastEven

/-!
# The signed last-even sum `L_k(B)`

Formalizes `shields-2026-skew-parity-word.tex`, «Cutting at the last even letter»
(`sec:reduction`), `eq:signed-last-even`:
\[
 L_k(B)=\sum_{S\subseteq\mathcal V,\ |S|=k}\ \sum_{0\le j<N,\ H(j)>0,\ j\in Y_S,\ j+1\in X_S}
 (-1)^{H(j)-1+\sum_{t\in S}H(t)}\,s_{D_{j,S}} .
\]

`FlagPair.relSign` is the sign `(-1)^{H(j)-1+∑_{t∈S}H(t)}` (the exponent is nonnegative on every
index of the sum, where `H(j) > 0`), `FlagPair.signedLastEven` is `L_k(B)` in `Lam`, and
`FlagPair.residualCount` is the sum of residual characters that `eq:last-even` produces.

Sorry-free.
-/

namespace SkewParityWord

open Finset

variable {N r : ℕ}

/-- The sign `(-1)^{H(j) - 1 + ∑_{t ∈ S} H(t)}` of the residual `D_{j,S}` relative to the
source. -/
def FlagPair.relSign (F : FlagPair N r) (S : Finset ℕ) (j : ℕ) : ℤ :=
  (((F.height j - 1 + ∑ t ∈ S, F.height t).negOnePow : ℤˣ) : ℤ)

open Classical in
/-- `eq:signed-last-even`: the signed sum of the skew Schur functions of the residual flags
`D_{j,S}`, over `S ⊆ 𝒱` of size `k` and the `j` of the reverse even hop. -/
noncomputable def FlagPair.signedLastEven (F : FlagPair N r) (k : ℕ) : Lam :=
  ∑ S ∈ F.vac.powersetCard k, ∑ j ∈ range N,
    if h : S ⊆ F.vac ∧ F.RevEven S j then
      F.relSign S j • (F.residual S h.1 j h.2).s
    else 0

open Classical in
/-- The sum of the characters of the residual states: the right side of `eq:last-even`, indexed
by vacancies and reverse even hops instead of intervals. -/
noncomputable def FlagPair.residualCount (F : FlagPair N r) (k : ℕ) (v : List Letter) : ℕ :=
  ∑ S ∈ F.vac.powersetCard k, ∑ j ∈ range N,
    if h : S ⊆ F.vac ∧ F.RevEven S j then
      histCount v (ground N) (F.residual S h.1 j h.2).target
    else 0

end SkewParityWord
