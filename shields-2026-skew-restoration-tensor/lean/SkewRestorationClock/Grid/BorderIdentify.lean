/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/BorderIdentify.lean (incident-end signal or its nonvanishing support)
import SkewRestorationClock.Grid.NormalBorder
import SkewRestorationClock.Windows.BordersLocality

/-!
# The paired product of the border board is `U_H U_{Y^*}`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`, proof): "For the border of top `a + S` the prefix comparison following
`eq:borders` applies through `m`, since `m < S` and `m < a`.  If `Y` is the selected whole, this
gives `U_H U_{Y^*} = U_left U_right (mod (f, z^{m+1}))`."

The border board `Z` of top `a + S` (padded inverse `L_Z` of a selection of `M_H` of span `mb`) has
the paired product `G(L_Z) = U_Z^* U_Z`.  Its forward input `U_Z` agrees with the forward input of
the parent `H` through degree `< a` and its turned input `U_Z^*` with the input `U_{Y^*}` of the
selected whole through degree `≤ S`: prefix locality of the end inputs
(`Windows.borderU_prefix`) and its mirror for the turned input (`Windows.unitU_antiT_prefix`).

* `unitU_prefix`: the forward statement in the form of `unitU`;
* `agreeBelow_G_of_factors`: if `U_H`, `U_{Y^*}` agree with `U_Z`, `U_Z^*` below `n`, then
  `U_H U_{Y^*}` agrees with `G(L_Z)` below `n`;
* `border_G_identify`: the two combined with the prefix hypotheses (equal selections below the
  cut, trivial prefix kernel), giving the input `h₁` of `smallSeries_border_of_G`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon PowerSeries

/-- **Forward prefix locality in the form of `unitU`.** -/
theorem unitU_prefix {m m' p : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {L' : Matrix (Fin (m' + 1)) (Fin (m' + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    {C' I' : Finset (Fin (m' + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (hL' : IsPaddedInverse (mulMat m' jtSeries) L' C' I') (h0 : (0 : Fin (m + 1)) ∉ C)
    (h0' : (0 : Fin (m' + 1)) ∉ C') (hp : p ≤ m + 1) (hp' : p ≤ m' + 1)
    (hC : ∀ c < p, c ∈ posSet C ↔ c ∈ posSet C') (hI : ∀ ρ < p, ρ ∈ posSet I ↔ ρ ∈ posSet I')
    (hker : ∀ z : ℕ → LambdaField, (∀ c < p, c ∉ posSet C → z c = 0) →
      (∀ ρ < p, ρ ∈ posSet I →
        ∑ c ∈ Finset.range p, (if c ≤ ρ then coeff (ρ - c) jtSeries else 0) * z c = 0) →
      ∀ c < p, z c = 0) :
    AgreeBelow p (unitU m L jtSeries) (unitU m' L' jtSeries) := by
  intro j hj
  have := borderU_prefix hL hL' h0 h0' hp hp' hC hI hker hj
  rw [borderU_eq_unitU, borderU_eq_unitU] at this
  simpa [coeffVec] using this

/-- If the two factors agree below `n`, so do the products. -/
theorem agreeBelow_G_of_factors {mb : ℕ} {UH UY : PowerSeries LambdaField}
    {LZ : Matrix (Fin (mb + 1)) (Fin (mb + 1)) LambdaField} {n : ℕ}
    (hH : AgreeBelow n UH (unitU mb LZ jtSeries))
    (hY : AgreeBelow n UY (unitU mb (antiT LZ) jtSeries)) :
    AgreeBelow n (UH * UY) (gOf mb jtSeries LZ) := by
  unfold gOf
  rw [mul_comm (unitU mb (antiT LZ) jtSeries)]
  exact hH.mul hY

/-- **`G` of the border board is `U_H U_{Y^*}` through degree `n`**, from prefix locality of the
forward input (the border board `Z` of span `mb` against the parent board of span `m`, cut at
`a ≥ n`) and of the turned input (against the selected whole of span `m'`, within `S ≥ n` of the
top). -/
theorem border_G_identify {mb m mY a S n : ℕ}
    {LZ : Matrix (Fin (mb + 1)) (Fin (mb + 1)) LambdaField}
    {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {LY : Matrix (Fin (mY + 1)) (Fin (mY + 1)) LambdaField}
    {CZ IZ : Finset (Fin (mb + 1))} {CH IH : Finset (Fin (m + 1))}
    {CY IY : Finset (Fin (mY + 1))}
    (hZ : IsPaddedInverse (mulMat mb jtSeries) LZ CZ IZ)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (hY : IsPaddedInverse (mulMat mY jtSeries) LY CY IY)
    (h0Z : (0 : Fin (mb + 1)) ∉ CZ) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (hlZ : Fin.last mb ∉ IZ) (hlY : Fin.last mY ∉ IY)
    (hnH : n ≤ m + 1) (hnY : n ≤ mY + 1) (hnZ : n ≤ mb + 1)
    (hC : ∀ c < n, c ∈ posSet CH ↔ c ∈ posSet CZ) (hI : ∀ ρ < n, ρ ∈ posSet IH ↔ ρ ∈ posSet IZ)
    (hker : ∀ z : ℕ → LambdaField, (∀ c < n, c ∉ posSet CH → z c = 0) →
      (∀ ρ < n, ρ ∈ posSet IH →
        ∑ c ∈ Finset.range n, (if c ≤ ρ then coeff (ρ - c) jtSeries else 0) * z c = 0) →
      ∀ c < n, z c = 0)
    (hC' : ∀ c < n, c ∈ posSet (IY.map Fin.revPerm.toEmbedding) ↔
      c ∈ posSet (IZ.map Fin.revPerm.toEmbedding))
    (hI' : ∀ ρ < n, ρ ∈ posSet (CY.map Fin.revPerm.toEmbedding) ↔
      ρ ∈ posSet (CZ.map Fin.revPerm.toEmbedding))
    (hker' : ∀ z : ℕ → LambdaField,
      (∀ c < n, c ∉ posSet (IY.map Fin.revPerm.toEmbedding) → z c = 0) →
      (∀ ρ < n, ρ ∈ posSet (CY.map Fin.revPerm.toEmbedding) →
        ∑ c ∈ Finset.range n, (if c ≤ ρ then coeff (ρ - c) jtSeries else 0) * z c = 0) →
      ∀ c < n, z c = 0) :
    AgreeBelow n (unitU m LH jtSeries * unitU mY (antiT LY) jtSeries)
      (gOf mb jtSeries LZ) := by
  have h1 : AgreeBelow n (unitU m LH jtSeries) (unitU mb LZ jtSeries) :=
    unitU_prefix hH hZ h0H h0Z hnH hnZ hC hI hker
  have h2 : AgreeBelow n (unitU mY (antiT LY) jtSeries) (unitU mb (antiT LZ) jtSeries) := by
    intro j hj
    exact unitU_antiT_prefix hY hZ hlY hlZ (by omega) (by omega) hC' hI' hker' hj
  exact agreeBelow_G_of_factors h1 h2

end SkewRestorationClock.Grid
