/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.Diagonals
import SkewExistenceAyb.PhaseCoords.SortOperator

/-!
# The inverse of a strict sort, from the static coordinates

The end of `subsec:reverse-sort`: from the static form of `eq:inverse-sort` the lists of the sort
are
constant.  The static form is taken as the bundle `StaticForm`; it is what
`subsec:phase-coordinates` and the two differentiations of the top predictions provide, and it is
not proved here.
-/

namespace SkewExistenceAyb.PhaseCoords

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
open SkewExistenceAyb.Induction SkewExistenceAyb.Grids PowerSeries Finset

/-- **The static form of `eq:inverse-sort`**, over a domain `Ω` of characteristic
zero containing the coordinates: static donors `γ ∈ Γ`, one for each residue class of ages, with
series
`F γ`, lists `wA γ`, `wB γ` and last age `h γ` (the selected donor's class is the separate term
`Φs`, `Ps`, `wAs`, `wBs`, `hs`), opposed coordinates `Φ γ`, the normalized ports `P`, `Q`, the
aligned ratio `b`, a donor `γ₀` with a static argument off the donors in which `Φ γ₀` has a
nonzero instantaneous derivative at `T = 0`, and the derivatives `δd`, `δj` in the coefficients of
these two arguments.  `zero` is `eq:inverse-sort` in the form `eq:sort-operator`. -/
structure StaticForm {Ω ι : Type*} [CommRing Ω] [DecidableEq ι] (Γ : Finset ι) (γ₀ : ι)
    (b : PowerSeries Ω) (wA wB : ι → ℕ → ℤ) (h : ι → ℕ) (wAs wBs : ℕ → ℤ) (hs : ℕ) where
  (P Q Φs Ps Φs1 Φs2 : PowerSeries Ω)
  (F Φ Φ1 Φj Φ2 : ι → PowerSeries Ω)
  (δd δj : ℕ → Derivation ℤ Ω Ω)
  mem : γ₀ ∈ Γ
  zero : inverseSum Γ b P Q F Φ Φs Ps wA wB h wAs wBs hs = 0
  db : ∀ l i, δd l (coeff i b) = 0
  jb : ∀ l i, δj l (coeff i b) = 0
  dP : ∀ l i, δd l (coeff i P) = 0
  jP : ∀ l i, δj l (coeff i P) = 0
  dQ : ∀ l i, δd l (coeff i Q) = 0
  jQ : ∀ l i, δj l (coeff i Q) = 0
  dPs : ∀ l i, δd l (coeff i Ps) = 0
  jPs : ∀ l i, δj l (coeff i Ps) = 0
  dF : ∀ γ ∈ Γ, Retimed (h γ₀ + 1) δd (F γ) (if γ = γ₀ then 1 else 0)
  jF : ∀ γ ∈ Γ, Retimed (h γ₀ + 1) δj (F γ) 0
  dΦ : ∀ γ ∈ Γ, Retimed (h γ₀ + 1) δd (Φ γ) (Φ1 γ)
  jΦ : ∀ γ ∈ Γ, Retimed (h γ₀ + 1) δj (Φ γ) (Φj γ)
  jΦ1 : ∀ γ ∈ Γ, Retimed (h γ₀ + 1) δj (Φ1 γ) (Φ2 γ)
  dΦs : Retimed (h γ₀ + 1) δd Φs Φs1
  jΦs1 : Retimed (h γ₀ + 1) δj Φs1 Φs2
  P0 : constantCoeff P ≠ 0
  Q0 : constantCoeff Q ≠ 0
  Φ0 : constantCoeff (Φj γ₀) ≠ 0

variable {Ω ι : Type*} [CommRing Ω] [IsDomain Ω] [CharZero Ω] [DecidableEq ι]

/-- **The lists of a sort are constant** (the passage from `eq:sort-operator` to the constancy of
the indicators in `subsec:reverse-sort`).  `A → B` is a primitive arrow of span `m` with
`2 m ≤ N`, and `γ₀` a class with a static donor, whose horizon `h γ₀ + 1` is `m` or `m + 1`, whose
list `wA γ₀` is binary and with `wA γ₀ 0 = wB γ₀ 0`.  Conditional on
three statements of the companion paper, on `E_{<N}`, and on the static form. -/
theorem lists_const_of_staticForm (hP : PitchStatement) (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) {N : ℕ} (hN : OrientedBelow N)
    {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (co : cellSchur A = cellSchur B) (hne : ¬IsTranslate A B) (prim : gridDivisor hA hB = 1)
    (hsp : 2 * span A ≤ N) (f : HField →+* Ω) {Γ : Finset ι} {γ₀ : ι}
    {wA wB : ι → ℕ → ℤ} {h : ι → ℕ} {wAs wBs : ℕ → ℤ} {hs : ℕ}
    (S : StaticForm Γ γ₀ (PowerSeries.map f (ratio hA hB)) wA wB h wAs wBs hs)
    (hn : h γ₀ + 1 = span A ∨ h γ₀ + 1 = span A + 1)
    (bin : ∀ i < h γ₀ + 1, wA γ₀ i = 0 ∨ wA γ₀ i = 1) (head : wA γ₀ 0 = wB γ₀ 0) :
    ∀ i < h γ₀ + 1, wA γ₀ i = wA γ₀ 0 ∧ wB γ₀ i = wA γ₀ 0 := by
  refine sort_lists_const hP hfix hfaith hN hA hB co hne prim hsp hn (wA γ₀) (wB γ₀) bin head
    fun s hs' a ha => ?_
  refine constant_subdiagonals S.mem S.zero S.db S.jb S.dP S.jP S.dQ S.jQ S.dPs S.jPs S.dF S.jF
    S.dΦ S.jΦ S.jΦ1 S.dΦs S.jΦs1 S.P0 S.Q0 S.Φ0 s ?_ a (by omega)
  rw [PowerSeries.coeff_map]
  exact (map_ne_zero f).2 hs'

end SkewExistenceAyb.PhaseCoords
