/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonFourier.Setting

/-!
# Definitions for the columns and the grid

Formalizes `shields-2026-skew-ribbon-fourier.tex`, sections `sec:columns` and `sec:joins`
(`eq:slots`, `eq:ratio`, `eq:marked`, `eq:orientation`).

`bdry h S` is the prefix series `U` of the ribbon with cut set `S` over generic generators `h`
(`eq:slots`).  `rowSeries b` is the same series for the generators `h_{dj} = X j` supported on
the multiples of `d`, indexed by the row `j`, for a bit word `b` on the rows; `Rcoef d F H` is
the quotient `R = V_F / V_H` of `eq:ratio`.  `colBit d F u j` is the bit of `F` at `u + d j`.
`MarkedIdentity N F H` is `eq:marked` in every specialization, and `GridData N d m F H bt` collects
the conclusion of `prop:orientation` together with `eq:pairs` and `eq:marked`, in the form the
column and grid arguments consume.  Definitions and two identities of `Rcoef`; sorry-free.
-/

namespace SkewRibbonFourier

namespace Grid

open SkewRibbonCoarsenings Finset

/-- The coefficient ring of the row series. -/
abbrev K : Type := MvPolynomial ℕ ℤ

/-- Convolution of coefficient sequences (the product in `W`, read below index `m`). -/
noncomputable def conv (a b : ℕ → K) (j : ℕ) : K := ∑ l ∈ range (j + 1), a l * b (j - l)

/-- `eq:slots` over generic generators `h`: the coefficient sequence of the prefix series `U` of
the ribbon with cut set `S`.  A noncut position carries `0`; a cut position carries
`∑_{0<l≤i} h_l U_{i-l}`. -/
noncomputable def bdry {B : Type*} [CommRing B] (h : ℕ → B) (S : Finset ℕ) (i : ℕ) : B :=
  if i = 0 then 1 else
    if i ∈ S then ∑ l ∈ (Ioc 0 i).attach, h l.1 * bdry h S (i - l.1) else 0
termination_by i
decreasing_by
  have := Finset.mem_Ioc.mp l.2
  omega

/-- `eq:slots` for the generators `h_{dj} = X j` supported on the multiples of `d`: the row series
of a bit word `b` on the rows `j ≥ 1`. -/
noncomputable def rowSeries (b : ℕ → Prop) [DecidablePred b] (j : ℕ) : K :=
  if j = 0 then 1 else
    if b j then ∑ l ∈ (Ioc 0 j).attach, MvPolynomial.X l.1 * rowSeries b (j - l.1) else 0
termination_by j
decreasing_by
  have := Finset.mem_Ioc.mp l.2
  omega

/-- The bit of the cut set `S` at the grid position `d j`. -/
def gridBit (d : ℕ) (S : Finset ℕ) (j : ℕ) : Prop := d * j ∈ S

instance (d : ℕ) (S : Finset ℕ) : DecidablePred (gridBit d S) :=
  fun j => by unfold gridBit; infer_instance

/-- The bit of `S` at position `u + d j`: the entry in row `j` of the column at the residue `u`. -/
def colBit (d : ℕ) (S : Finset ℕ) (u j : ℕ) : ℤ := if u + d * j ∈ S then 1 else 0

/-- The quotient `R = V_F / V_H` of the two row series (`eq:ratio`), solved row by row. -/
noncomputable def Rcoef (d : ℕ) (F H : Finset ℕ) (j : ℕ) : K :=
  rowSeries (gridBit d F) j -
    ∑ l ∈ (range j).attach, Rcoef d F H l.1 * rowSeries (gridBit d H) (j - l.1)
termination_by j
decreasing_by
  have := Finset.mem_range.mp l.2
  omega

/-- `eq:marked` in every specialization of the generators, below `z^N`. -/
def MarkedIdentity (N : ℕ) (F H : Finset ℕ) : Prop :=
  ∀ (B : Type) [CommRing B] (h : ℕ → B) (i : ℕ), i < N →
    ∑ l ∈ range (i + 1), bdry h F l * bdry h (revCuts N F) (i - l)
      = ∑ l ∈ range (i + 1), bdry h H l * bdry h (revCuts N H) (i - l)

/-- The supported rows: `i` with `0 < i < m` and `a_{d i} ≠ 0`, for `a = c - f`. -/
noncomputable def Sset (N d m : ℕ) (F H : Finset ℕ) : Finset ℕ := by
  classical
  exact (Ioo 0 m).filter fun i => vFun N F H ((d * i : ℕ) : ZMod N) ≠ 0

/-- The hypotheses of the column and grid arguments: `N = d m` with `d, m ≥ 3`, the marked
identity and `eq:pairs`, and the conclusion of `prop:orientation` for `a = c - f`, `b = c - f*`
(`eq:orientation`); `bt` is the odd function `b̃`. -/
structure GridData (N d m : ℕ) (F H : Finset ℕ) (bt : ZMod N → ℤ) : Prop where
  N_eq : N = d * m
  three_d : 3 ≤ d
  three_m : 3 ≤ m
  hF : IsCutSet N F
  hH : IsCutSet N H
  marked : MarkedIdentity N F H
  pairs : ∀ x : ZMod N, cutInd N F x + cutInd N F (-x) = cutInd N H x + cutInd N H (-x)
  bt_odd : IsOdd bt
  bt_ne : bt ≠ 0
  bt_least : IsLeast {q : ℕ | 0 < q ∧ IsPeriod bt q} d
  a_off : ∀ i : ZMod N, ¬ d ∣ i.val → vFun N F H i = 0
  b_off : ∀ i : ZMod N, ¬ d ∣ i.val → uFun N F H i = bt i

theorem rowSeries_zero (b : ℕ → Prop) [DecidablePred b] : rowSeries b 0 = 1 := by
  rw [rowSeries]; simp

theorem Rcoef_zero (d : ℕ) (F H : Finset ℕ) : Rcoef d F H 0 = 1 := by
  rw [Rcoef]; simp [rowSeries_zero]

/-- `eq:ratio`, as the defining relation of `R`: `V_F = R V_H` in every row. -/
theorem Rcoef_spec (d : ℕ) (F H : Finset ℕ) (j : ℕ) :
    conv (Rcoef d F H) (rowSeries (gridBit d H)) j = rowSeries (gridBit d F) j := by
  unfold conv
  rw [Finset.sum_range_succ, Nat.sub_self, rowSeries_zero, mul_one]
  have h : Rcoef d F H j = rowSeries (gridBit d F) j -
      ∑ l ∈ range j, Rcoef d F H l * rowSeries (gridBit d H) (j - l) := by
    conv_lhs => rw [Rcoef]
    congr 1
    exact Finset.sum_attach (range j) (fun l => Rcoef d F H l * rowSeries (gridBit d H) (j - l))
  rw [h]; ring

end Grid

end SkewRibbonFourier
