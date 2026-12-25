/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/FittedLiftIndependence.lean (cited tensor)
import SkewRestorationTensor.PrivateLiftIndependence
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.GCDMonoid.Finset

/-!
# Fitted lift independence

The two-private tests and the symmetric grid test of `lem:fitted` in
`shields-2026-skew-restoration-tensor.tex`, «Separation and propagation of shifts».
-/

open Finset
open scoped BigOperators

namespace SkewRestorationTensor
namespace FittedLiftIndependence

open PrivateLiftIndependence LeadingAverages

variable {K : Type*} [Field K] {p g : ℕ}

local notation "Pitch" => ZMod p
local notation "Residue" => ZMod g

/-- The direct coefficient minus its fiber mean. -/
def residual (D : MeanData Pitch Residue K) (π : Pitch →+ Residue) (u : ℕ) (i : Pitch) : K :=
  D.direct u i - D.mean u (π i)

/-- The shift of an active residual, indexed by its actual pulse and cost. -/
def residualShift (h i : Pitch) (u : ℕ) : Pitch := i - h + u

/-- The row term of `eq:two-private`, or one half of `eq:one-ended` on two grid inputs. -/
def residualRow (D : MeanData Pitch Residue K) (π : Pitch →+ Residue) (h i j : Pitch) : K :=
  ∑ u ∈ range D.count, residual D π u i *
    (D.partner u j - D.partner u (j + residualShift h i u))

/-- On a private first argument every coefficient in the residual row is zero. -/
theorem residualRow_eq_zero_of_private (D : MeanData Pitch Residue K) (π : Pitch →+ Residue)
    {h i j : Pitch} (read : PrivateReads D π (π h)) (hi : π i ≠ π h) :
    residualRow D π h i j = 0 := by
  apply Finset.sum_eq_zero
  intro u hu
  rw [residual, read u (mem_range.mp hu) i hi, sub_self, zero_mul]

/-- When the third argument is private, the raw expression splits into the pulse part,
the two mean combinations, and the two reflected residual rows. This specializes to
`eq:two-private` if exactly one of the first two inputs is gridded. -/
theorem common_with_private_third (D : MeanData Pitch Residue K) (π : Pitch →+ Residue)
    {w h T i j k : Pitch} (sum : i + j + k = w + h + T)
    (read : PrivateReads D π (π h)) (freshSign : FreshSign D)
    (reflect : ∀ u < D.count, ∀ y, D.partner u (w + T + (u : Pitch) - y) = D.sign * D.partner u y)
    (hk : π k ≠ π h) :
    common D π i j k =
      pulsePart D i (π j) (π k) + combination D j (π i) (π k) -
        D.sign * combination D k (π i) (π j) + residualRow D π h i j + residualRow D π h j i := by
  let P u := (D.mean u (π j) - D.sign * D.mean u (π k)) * D.partner u i
  let Q u := D.partner u j * (D.mean u (π i) + D.mean u (π k))
  let R u := D.partner u k * (D.mean u (π i) + D.mean u (π j))
  let E u := residual D π u i * (D.partner u j - D.partner u (j + residualShift h i u))
  let E' u := residual D π u j * (D.partner u i - D.partner u (i + residualShift h j u))
  have hsum : (∑ u ∈ range D.count,
      ((D.direct u j - D.sign * D.direct u k) * D.partner u i +
        (D.direct u i + D.direct u k) * D.partner u j -
        D.sign * (D.direct u i + D.direct u j) * D.partner u k)) =
      ∑ u ∈ range D.count, (P u + Q u - D.sign * R u + E u + E' u) := by
    apply Finset.sum_congr rfl
    intro u hu
    have hu' := mem_range.mp hu
    have hr := reflect u hu' k
    rw [show w + T + (u : Pitch) - k = j + residualShift h i u by
      unfold residualShift; linear_combination -sum] at hr
    dsimp only [P, Q, R, E, E']
    rw [show i + residualShift h j u = j + residualShift h i u by unfold residualShift; abel,
      hr, read u hu' k hk]
    unfold residual
    ring
  unfold common pulsePart combination residualRow
  rw [hsum]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    P, Q, R, E, E', mul_add]
  linear_combination (D.beta (π i) + D.beta (π j)) * (freshSign k)

/-- The relevant higher-list periods are only required for coefficient-active shifts.
Inactive partner degrees need no preservation law. -/
def EarlierActiveOn (D : MeanData Pitch Residue K) (π : Pitch →+ Residue) (h : Pitch)
    (r : Residue) : Prop :=
  ∀ i, π i = π h → ∀ u v : ℕ, u < v → v < D.count → π (v : Pitch) = 0 →
    residual D π u i ≠ 0 → ∀ j, π j = r →
      D.partner v (j + residualShift h i u) = D.partner v j

/-- An active residual has a grid cost. -/
def GridCosts (D : MeanData Pitch Residue K) (π : Pitch →+ Residue) : Prop :=
  ∀ u < D.count, ∀ i, residual D π u i ≠ 0 → π (u : Pitch) = 0

private theorem shift_in_kernel {π : Pitch →+ Residue} {h i : Pitch} {u : ℕ}
    (hi : π i = π h) (hu : π (u : Pitch) = 0) : π (residualShift h i u) = 0 := by
  rw [residualShift, map_add, map_sub, hi, hu, sub_self, add_zero]

/-- The shift in the kernel, using zero at an inactive off-grid degree. -/
noncomputable def kernelShift (π : Pitch →+ Residue) (h i : Pitch) (u : ℕ) : π.ker := by
  classical
  exact if hker : π (residualShift h i u) = 0 then ⟨residualShift h i u, hker⟩ else 0

private theorem kernelShift_coe {π : Pitch →+ Residue} {h i : Pitch} {u : ℕ}
    (hker : π (residualShift h i u) = 0) : (kernelShift π h i u : Pitch) = residualShift h i u := by
  unfold kernelShift
  rw [dite_eq_left hker]

/-- The reverse degree order used for the ordered test. -/
def reverseCost (n v : ℕ) : ℕ := n - 1 - v

private theorem reverseCost_lt {n v : ℕ} (hv : v < n) : reverseCost n v < n := by
  unfold reverseCost
  omega

private theorem reverseCost_reverse {n v : ℕ} (hv : v < n) :
    reverseCost n (reverseCost n v) = v := by
  unfold reverseCost
  omega

/-- A partner in a fiber, parameterized by the actual kernel of reduction. Degrees
outside the grid-cost class are replaced by zero since their coefficient is zero. -/
noncomputable def orderedPartner (D : MeanData Pitch Residue K) (π : Pitch →+ Residue)
    (j₀ : Pitch) (v : ℕ) (y : π.ker) : K := by
  classical
  let u := reverseCost D.count v
  exact if π (u : Pitch) = 0 then D.partner u (j₀ + y) else 0

private theorem orderedPartner_eq {D : MeanData Pitch Residue K} {π : Pitch →+ Residue}
    {j₀ : Pitch} {v : ℕ} (hv : π (reverseCost D.count v : Pitch) = 0) (y : π.ker) :
    orderedPartner D π j₀ v y = D.partner (reverseCost D.count v) (j₀ + y) := by
  unfold orderedPartner
  dsimp only
  rw [ite_eq_left hv]

private theorem orderedPartner_zero {D : MeanData Pitch Residue K} {π : Pitch →+ Residue}
    {j₀ : Pitch} {v : ℕ} (hv : π (reverseCost D.count v : Pitch) ≠ 0) (y : π.ker) :
    orderedPartner D π j₀ v y = 0 := by
  unfold orderedPartner
  dsimp only
  rw [ite_eq_right hv]

/-- The inverse degree order converts a residual row to the actual ordered kernel test. -/
theorem residualRow_ordered (D : MeanData Pitch Residue K) (π : Pitch →+ Residue)
    {h i j₀ : Pitch} (hi : π i = π h) (gridCost : GridCosts D π) (y : π.ker) :
    residualRow D π h i (j₀ + y) =
      partnerRow D.count (fun v ↦ residual D π (reverseCost D.count v) i)
        (fun v ↦ kernelShift π h i (reverseCost D.count v)) (orderedPartner D π j₀) y := by
  unfold residualRow partnerRow
  rw [← Finset.sum_range_reflect (fun u ↦ residual D π u i *
    (D.partner u (j₀ + y) - D.partner u (j₀ + y + residualShift h i u))) D.count]
  apply Finset.sum_congr rfl
  intro v hv
  let u := reverseCost D.count v
  change residual D π u i * _ = residual D π u i * _
  by_cases hu : residual D π u i = 0
  · rw [hu, zero_mul, zero_mul]
  · have hgrid := gridCost u (reverseCost_lt (mem_range.mp hv)) i hu
    rw [orderedPartner_eq hgrid, orderedPartner_eq hgrid, AddSubgroup.coe_add,
      kernelShift_coe (shift_in_kernel hi hgrid), add_assoc]
    rfl

private theorem ordered_preserves_active {D : MeanData Pitch Residue K} {π : Pitch →+ Residue}
    {h i j₀ : Pitch} (hi : π i = π h) (grid : GridCosts D π)
    (earlier : EarlierActiveOn D π h (π j₀)) {v b : ℕ} (hb : b < v) (hv : v < D.count)
    (active : residual D π (reverseCost D.count v) i ≠ 0) (y : π.ker) :
    orderedPartner D π j₀ b (y + kernelShift π h i (reverseCost D.count v)) =
      orderedPartner D π j₀ b y := by
  let u := reverseCost D.count v
  let t := reverseCost D.count b
  by_cases hgrid : π (t : Pitch) = 0
  · have hgu := grid u (reverseCost_lt hv) i active
    rw [orderedPartner_eq hgrid, orderedPartner_eq hgrid, AddSubgroup.coe_add,
      kernelShift_coe (shift_in_kernel hi hgu), ← add_assoc]
    have hut : u < t := by dsimp [u, t, reverseCost]; omega
    exact earlier i hi u t hut (reverseCost_lt (hb.trans hv)) hgrid active _ (by
      rw [map_add, show π (y : Pitch) = 0 from y.2, add_zero])
  · rw [orderedPartner_zero hgrid, orderedPartner_zero hgrid]

variable [CharZero K]

/-- Fixed-row elimination on a fiber separates all fitted products. The only preservation
input is for the earlier partners of a coefficient-active shift. -/
theorem separate_constant_residualRow [NeZero p]
    {D : MeanData Pitch Residue K} {π : Pitch →+ Residue}
    {h i j₀ : Pitch} (hi : π i = π h) (grid : GridCosts D π)
    (earlier : EarlierActiveOn D π h (π j₀)) (q : K)
    (constant : ∀ j, π j = π j₀ → residualRow D π h i j = q) :
    ∀ u < D.count, ∀ j, π j = π j₀ → residual D π u i *
      (D.partner u j - D.partner u (j + residualShift h i u)) = 0 := by
  have hc (y : π.ker) : partnerRow D.count (fun v ↦ residual D π (reverseCost D.count v) i)
      (fun v ↦ kernelShift π h i (reverseCost D.count v)) (orderedPartner D π j₀) y = q := by
    rw [← residualRow_ordered D π hi grid]
    exact constant _ (by rw [map_add, show π (y : Pitch) = 0 from y.2, add_zero])
  have hk := fixed_row_elimination D.count (fun v ↦ residual D π (reverseCost D.count v) i)
    (fun v ↦ kernelShift π h i (reverseCost D.count v)) (orderedPartner D π j₀)
    (fun _ _ hb hv active y ↦ ordered_preserves_active hi grid earlier hb hv active y) q hc
  intro u hu j hj
  by_cases hz : residual D π u i = 0
  · rw [hz, zero_mul]
  · let y : π.ker := ⟨j - j₀, by change π (j - j₀) = 0; rw [map_sub, hj, sub_self]⟩
    have hread : j₀ + (y : Pitch) = j := by dsimp [y]; abel
    have he := hk (reverseCost D.count u) (reverseCost_lt hu) y
    have hgrid := grid u hu i hz
    have hv : π (reverseCost D.count (reverseCost D.count u) : Pitch) = 0 := by
      rwa [reverseCost_reverse hu]
    rw [orderedPartner_eq hv, orderedPartner_eq hv, reverseCost_reverse hu,
      AddSubgroup.coe_add, kernelShift_coe (shift_in_kernel hi hgrid), ← add_assoc, hread] at he
    exact he

omit [CharZero K] in
private theorem residualRow_zero_of_products {D : MeanData Pitch Residue K} {π : Pitch →+ Residue}
    {h i j : Pitch} (products : ∀ u < D.count, residual D π u i *
      (D.partner u j - D.partner u (j + residualShift h i u)) = 0) :
    residualRow D π h i j = 0 := by
  exact Finset.sum_eq_zero fun u hu ↦ products u (mem_range.mp hu)

/-- The two-private class at the current partner reach `T`. -/
def TwoPrivate (π : Pitch →+ Residue) (h T j : Pitch) : Prop :=
  π j ≠ π h ∧ π j ≠ π T

variable [NeZero g]

/-- Direct inputs to the fitted comparison; grid lift independence and fitted periods
are not among these fields. -/
structure Inputs (D : MeanData Pitch Residue K) (π : Pitch →+ Residue)
    (w h T : Pitch) (I : Set Pitch) : Prop where
  anchor : π w = π h
  reads : PrivateReads D π (π h)
  freshSign : FreshSign D
  reflect : ∀ u < D.count, ∀ y,
    D.partner u (w + T + (u : Pitch) - y) = D.sign * D.partner u y
  measured : Measured π (π h) (w + h + T) I (common D π)
  privateLift : LiftIndependent D π (π h) (π (w + h + T))
  gridCost : GridCosts D π
  beta_sum : ∑ r : Residue, D.beta r = 0
  mean_sum : ∀ u < D.count, ∑ r : Residue, D.mean u r = 0

omit [NeZero g] in
private theorem third_residue {π : Pitch →+ Residue} {w h T i j : Pitch}
    (hi : π i = π h) (hw : π w = π h) :
    π (w + h + T - i - j) = π h + π T - π j := by
  rw [map_sub, map_sub, map_add, map_add, hw, hi]
  abel

omit [NeZero g] in
private theorem third_private {π : Pitch →+ Residue} {w h T i j : Pitch}
    (hi : π i = π h) (hw : π w = π h) (hj : π j ≠ π T) :
    π (w + h + T - i - j) ≠ π h := by
  rw [third_residue hi hw]
  intro he
  apply hj
  have hz : π T - π j = 0 := by linear_combination he
  exact (sub_eq_zero.mp hz).symm

omit [NeZero g] in
private theorem triple_sum_residues (π : Pitch →+ Residue) (t i j : Pitch) :
    π i + π j + π (t - i - j) = π t := by
  rw [map_sub, map_sub]
  abel

omit [CharZero K] in
/-- At a measured grid pulse the two-private residual is constant along its fiber.
This is the first test of `eq:two-private`; it uses only private lift independence. -/
theorem measured_grid_residual_constant {D : MeanData Pitch Residue K} {π : Pitch →+ Residue}
    {w h T : Pitch} {I : Set Pitch} (inputs : Inputs D π w h T I)
    {i j j' : Pitch} (hiI : i ∈ I) (hi : π i = π h)
    (hjPriv : TwoPrivate π h T j) (he : π j = π j') :
    residualRow D π h i j = residualRow D π h i j' := by
  let t := w + h + T
  let k := t - i - j
  let k' := t - i - j'
  have hj' : π j' ≠ π h := he ▸ hjPriv.1
  have hk : π k ≠ π h := third_private hi inputs.anchor hjPriv.2
  have hk' : π k' ≠ π h := third_private hi inputs.anchor (he ▸ hjPriv.2)
  have heK : π k = π k' := by
    change π (t - i - j) = π (t - i - j')
    simp only [map_sub, he]
  have raw := inputs.measured i hiI j j' he (Or.inl hjPriv.1)
  change common D π i j k = common D π i j' k' at raw
  have hs : i + j + k = w + h + T := by dsimp [k, t]; abel
  have hs' : i + j' + k' = w + h + T := by dsimp [k', t]; abel
  rw [common_with_private_third D π hs inputs.reads inputs.freshSign inputs.reflect hk,
    common_with_private_third D π hs' inputs.reads inputs.freshSign inputs.reflect hk',
    residualRow_eq_zero_of_private D π inputs.reads hjPriv.1,
    residualRow_eq_zero_of_private D π inputs.reads hj', ← he, ← heK] at raw
  have hJ := inputs.privateLift j j' he hjPriv.1 (π i) (π k) (triple_sum_residues π t i j)
  have hK := inputs.privateLift k k' heK hk (π i) (π j) (by
    rw [show π i + π k + π j = π i + π j + π k by abel]
    exact triple_sum_residues π t i j)
  rw [hJ, hK] at raw
  linear_combination raw

/-- Fixed-row elimination kills each product on a measured grid pulse. -/
theorem measured_grid_products_zero [NeZero p] {D : MeanData Pitch Residue K} {π : Pitch →+ Residue}
    {w h T : Pitch} {I : Set Pitch} (inputs : Inputs D π w h T I)
    {i j : Pitch} (hiI : i ∈ I) (hi : π i = π h)
    (hjPriv : TwoPrivate π h T j) (earlier : EarlierActiveOn D π h (π j)) :
    ∀ u < D.count, residual D π u i *
      (D.partner u j - D.partner u (j + residualShift h i u)) = 0 := by
  have hc (y : Pitch) (hy : π y = π j) : residualRow D π h i y = residualRow D π h i j :=
    (measured_grid_residual_constant inputs hiI hi hjPriv hy.symm).symm
  intro u hu
  exact separate_constant_residualRow hi inputs.gridCost earlier _ hc u hu j rfl

omit [CharZero K] in
/-- Changing the grid column from the initial head to an arbitrary lift, with a fixed
measured private pulse, leaves just the grid mean difference and the two residual rows. -/
theorem measured_private_pulse_comparison
    {D : MeanData Pitch Residue K} {π : Pitch →+ Residue}
    {w h T : Pitch} {I : Set Pitch} (inputs : Inputs D π w h T I)
    {i j : Pitch} (hi : π i = π h) (hjI : j ∈ I) (hjPriv : TwoPrivate π h T j) :
    let k := w + h + T - j - i
    residualRow D π h i j - residualRow D π h h j =
      combination D h (π j) (π k) - combination D i (π j) (π k) := by
  let t := w + h + T
  let k := t - j - i
  let k₀ := t - j - h
  have heK : π k = π k₀ := by
    change π (t - j - i) = π (t - j - h)
    simp only [map_sub, hi]
  have hk : π k ≠ π h := by
    have eq : k = t - i - j := by dsimp [k]; abel
    rw [eq]
    exact third_private hi inputs.anchor hjPriv.2
  have hk₀ : π k₀ ≠ π h := heK ▸ hk
  have raw := inputs.measured j hjI i h hi (Or.inr hk)
  change common D π j i k = common D π j h k₀ at raw
  have hs : j + i + k = w + h + T := by dsimp [k, t]; abel
  have hs₀ : j + h + k₀ = w + h + T := by dsimp [k₀, t]; abel
  rw [common_with_private_third D π hs inputs.reads inputs.freshSign inputs.reflect hk,
    common_with_private_third D π hs₀ inputs.reads inputs.freshSign inputs.reflect hk₀,
    residualRow_eq_zero_of_private D π inputs.reads hjPriv.1,
    residualRow_eq_zero_of_private D π inputs.reads hjPriv.1, hi, ← heK] at raw
  have hK := inputs.privateLift k k₀ heK hk (π j) (π h) (by
    rw [← hi, show π j + π k + π i = π j + π i + π k by abel]
    exact triple_sum_residues π t j i)
  rw [hK] at raw
  change residualRow D π h i j - residualRow D π h h j =
    combination D h (π j) (π k) - combination D i (π j) (π k)
  linear_combination raw

variable [NeZero p]

/-- The exact inputs for the two-private tests. The active leading shift `x` is measured,
as are the pulses in the interval of length `gcd(p,x)` from `h`. -/
structure FittedGrid (hgp : g ∣ p) (D : MeanData Pitch Residue K)
    (w h T : Pitch) (I : Set Pitch) (x : ℕ) : Prop where
  inputs : Inputs D (reduction hgp) w h T I
  nonempty : 0 < D.count
  x_grid : g ∣ x
  x_active : residual D (reduction hgp) 0 (h + x) ≠ 0
  available_x : h + x ∈ I
  available : ∀ n : ℕ, n < p.gcd x → h + n ∈ I
  earlier : ∀ r, r ≠ reduction hgp h → r ≠ reduction hgp T →
    EarlierActiveOn D (reduction hgp) h r

omit [NeZero p] [NeZero g] in
private theorem kernel_x {hgp : g ∣ p} {x : ℕ} (hx : g ∣ x) :
    reduction hgp (x : Pitch) = 0 :=
  (reduction_natCast hgp x).trans ((ZMod.natCast_eq_zero_iff x g).mpr hx)

omit [CharZero K] [NeZero p] in
private theorem FittedGrid.x_pulse_grid {hgp : g ∣ p} {D : MeanData Pitch Residue K}
    {w h T : Pitch} {I : Set Pitch} {x : ℕ} (F : FittedGrid hgp D w h T I x) :
    reduction hgp (h + x) = reduction hgp h := by
  rw [map_add, kernel_x F.x_grid, add_zero]

/-- The measured leading coefficient at `h+x` gives the period `x` on the current
two-private class. The same coefficient preserves each earlier relevant partner. -/
theorem FittedGrid.partner_x_period {hgp : g ∣ p} {D : MeanData Pitch Residue K}
    {w h T : Pitch} {I : Set Pitch} {x : ℕ} (F : FittedGrid hgp D w h T I x)
    {j : Pitch} (hj : TwoPrivate (reduction hgp) h T j)
    {u : ℕ} (hu : u < D.count) (hgu : reduction hgp (u : Pitch) = 0) :
    D.partner u (j + x) = D.partner u j := by
  have earlier := F.earlier (reduction hgp j) hj.1 hj.2
  have shift : residualShift h (h + (x : Pitch)) 0 = (x : Pitch) := by
    simp only [residualShift, Nat.cast_zero, add_zero]; abel
  by_cases hu₀ : u = 0
  · subst u
    have he := measured_grid_products_zero F.inputs F.available_x F.x_pulse_grid hj earlier
      0 F.nonempty
    rw [shift] at he
    exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left F.x_active)).symm
  · have he := earlier (h + x) F.x_pulse_grid 0 u (Nat.pos_of_ne_zero hu₀) hu hgu
      F.x_active j rfl
    rwa [shift] at he

private theorem FittedGrid.residual_x_period {hgp : g ∣ p} {D : MeanData Pitch Residue K}
    {w h T : Pitch} {I : Set Pitch} {x : ℕ} (F : FittedGrid hgp D w h T I x)
    {i j : Pitch} (hi : reduction hgp i = reduction hgp h)
    (hj : TwoPrivate (reduction hgp) h T j) :
    residualRow D (reduction hgp) h i (j + x) = residualRow D (reduction hgp) h i j := by
  unfold residualRow
  apply Finset.sum_congr rfl
  intro u hu
  by_cases hz : residual D (reduction hgp) u i = 0
  · rw [hz, zero_mul, zero_mul]
  · have hlt := mem_range.mp hu
    have hgu := F.inputs.gridCost u hlt i hz
    have hker := shift_in_kernel hi hgu
    have hs : TwoPrivate (reduction hgp) h T (j + residualShift h i u) := by
      unfold TwoPrivate
      rw [map_add, hker, add_zero]
      exact hj
    rw [F.partner_x_period hj hlt hgu, add_right_comm j (x : Pitch),
      F.partner_x_period hs hlt hgu]

omit [NeZero p] in
private theorem gcd_cast_mem {S : AddSubgroup Pitch} {a b : ℕ}
    (ha : (a : Pitch) ∈ S) (hb : (b : Pitch) ∈ S) : (a.gcd b : Pitch) ∈ S := by
  have h := congrArg (fun z : ℤ ↦ (z : Pitch)) (Nat.gcd_eq_gcd_ab a b)
  simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul] at h
  have he : (a.gcd b : Pitch) = Nat.gcdA a b • (a : Pitch) + Nat.gcdB a b • (b : Pitch) := by
    simpa only [zsmul_eq_mul, mul_comm] using h
  rw [he]
  exact S.add_mem (S.zsmul_mem ha _) (S.zsmul_mem hb _)

omit [NeZero p] in
private theorem gcd_period_mem {S : AddSubgroup Pitch} {x : ℕ} (hx : (x : Pitch) ∈ S) :
    (p.gcd x : Pitch) ∈ S :=
  gcd_cast_mem (by simpa only [ZMod.natCast_self] using S.zero_mem) hx

private theorem gcd_pos (x : ℕ) : 0 < p.gcd x :=
  Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left p x) (NeZero.pos p)

/-- The concrete representative of a phase in the interval starting at `h`, and its
displacement by a nonnegative multiple of `gcd(p,x)`. -/
private theorem representative_mod_gcd (h j : Pitch) (x : ℕ) :
    ∃ n < p.gcd x, ∃ t : ℕ, j = (h + (n : Pitch)) + t • (p.gcd x : Pitch) := by
  let s := (j - h).val
  let d₀ := p.gcd x
  refine ⟨s % d₀, Nat.mod_lt _ (gcd_pos x), s / d₀, ?_⟩
  have he := congrArg (fun z : ℕ ↦ (z : Pitch)) (Nat.mod_add_div s d₀)
  simp only [Nat.cast_add, Nat.cast_mul] at he
  have hs : (s : Pitch) = j - h := ZMod.natCast_zmod_val _
  rw [hs] at he
  rw [nsmul_eq_mul, mul_comm (↑(s / d₀) : Pitch) (d₀ : Pitch), add_assoc, he]
  abel

private theorem FittedGrid.residual_representative {hgp : g ∣ p} {D : MeanData Pitch Residue K}
    {w h T : Pitch} {I : Set Pitch} {x : ℕ} (F : FittedGrid hgp D w h T I x)
    {i j : Pitch} (hi : reduction hgp i = reduction hgp h)
    (hj : TwoPrivate (reduction hgp) h T j) :
    ∃ j₀ ∈ I, reduction hgp j₀ = reduction hgp j ∧
      residualRow D (reduction hgp) h i j = residualRow D (reduction hgp) h i j₀ := by
  let π := reduction hgp
  let f := residualRow D π h i
  let S := fiberStabilizer π (π j) f
  have hx : (x : Pitch) ∈ S := by
    refine ⟨kernel_x F.x_grid, fun y hy ↦ F.residual_x_period hi ?_⟩
    exact ⟨hy.symm ▸ hj.1, hy.symm ▸ hj.2⟩
  obtain ⟨n, hn, t, he⟩ := representative_mod_gcd h j x
  have hS : t • (p.gcd x : Pitch) ∈ S := S.nsmul_mem (gcd_period_mem hx) t
  have hr : π (h + n) = π j := by
    have hzero : π (t • (p.gcd x : Pitch)) = 0 := hS.1
    calc
      _ = π (h + n + t • (p.gcd x : Pitch)) := by simp only [map_add, hzero, add_zero]
      _ = _ := congrArg π he.symm
  exact ⟨h + n, F.available n hn, hr, he.symm ▸ hS.2 (h + n) hr⟩

/-- The private-pulse representatives give the same grid-column comparison for every
lift, because the residual row already has the period `gcd(p,x)`. -/
theorem FittedGrid.residual_on_two_private {hgp : g ∣ p} {D : MeanData Pitch Residue K}
    {w h T : Pitch} {I : Set Pitch} {x : ℕ} (F : FittedGrid hgp D w h T I x)
    {i j : Pitch} (hi : reduction hgp i = reduction hgp h)
    (hj : TwoPrivate (reduction hgp) h T j) :
    let π := reduction hgp
    let k := w + h + T - j - i
    residualRow D π h i j = combination D h (π j) (π k) - combination D i (π j) (π k) := by
  let π := reduction hgp
  obtain ⟨j₀, hj₀I, hr, he⟩ := F.residual_representative hi hj
  have hj₀ : TwoPrivate π h T j₀ := ⟨hr.symm ▸ hj.1, hr.symm ▸ hj.2⟩
  have hav : h ∈ I := by simpa only [Nat.cast_zero, add_zero] using F.available 0 (gcd_pos x)
  have hzero : residualRow D π h h j₀ = 0 :=
    residualRow_zero_of_products (measured_grid_products_zero F.inputs hav rfl hj₀
      (F.earlier (π j₀) hj₀.1 hj₀.2))
  have hh := measured_private_pulse_comparison F.inputs hi hj₀I hj₀
  dsimp only at hh
  rw [hzero, sub_zero] at hh
  have hthird : π (w + h + T - j₀ - i) = π (w + h + T - j - i) := by
    rw [map_sub, map_sub, map_sub, map_sub, hr]
  change residualRow D π h i j =
    combination D h (π j) (π (w + h + T - j - i)) -
      combination D i (π j) (π (w + h + T - j - i))
  rw [hr, hthird] at hh
  exact he.trans hh

/-- Fixed-row elimination now applies at an arbitrary grid lift, using the
representative comparison rather than an extra grid-pulse measurement. -/
theorem FittedGrid.two_private_products_zero {hgp : g ∣ p} {D : MeanData Pitch Residue K}
    {w h T : Pitch} {I : Set Pitch} {x : ℕ} (F : FittedGrid hgp D w h T I x)
    {i j : Pitch} (hi : reduction hgp i = reduction hgp h)
    (hj : TwoPrivate (reduction hgp) h T j) :
    ∀ u < D.count, residual D (reduction hgp) u i *
      (D.partner u j - D.partner u (j + residualShift h i u)) = 0 := by
  let π := reduction hgp
  let r := combination D h (π j) (π (w + h + T - j - i)) -
    combination D i (π j) (π (w + h + T - j - i))
  have hc (y : Pitch) (hy : π y = π j) : residualRow D π h i y = r := by
    have he := F.residual_on_two_private hi (show TwoPrivate π h T y from
      ⟨hy.symm ▸ hj.1, hy.symm ▸ hj.2⟩)
    dsimp only at he
    have hK : π (w + h + T - y - i) = π (w + h + T - j - i) := by
      rw [map_sub, map_sub, map_sub, map_sub, hy]
    rwa [hy, hK] at he
  intro u hu
  exact separate_constant_residualRow hi F.inputs.gridCost (F.earlier (π j) hj.1 hj.2)
    r hc u hu j rfl

/-- The grid-column mean agrees with the one at the initial head, including the
omitted partner residues recovered by symmetry and zero summation. -/
theorem FittedGrid.grid_combination_eq {hgp : g ∣ p} {D : MeanData Pitch Residue K}
    {w h T : Pitch} {I : Set Pitch} {x : ℕ} (F : FittedGrid hgp D w h T I x)
    {i : Pitch} (hi : reduction hgp i = reduction hgp h) {r s : Residue}
    (hsum : r + reduction hgp i + s = reduction hgp (w + h + T)) :
    combination D i r s = combination D h r s := by
  let π := reduction hgp
  let b := π (w + h + T) - π i
  let f (r : Residue) := combination D i r (b - r) - combination D h r (b - r)
  have hsym (r : Residue) : f (b - r) = f r := by
    dsimp only [f]
    rw [sub_sub_cancel, combination_symm D i (b - r), combination_symm D h (b - r)]
  have hout (r : Residue) (hr : r ≠ π h) (hs : b - r ≠ π h) : f r = 0 := by
    obtain ⟨j, hj⟩ := reduction_surjective hgp r
    have he : π (w + h + T - j - i) = b - r := by
      dsimp only [b]
      rw [map_sub, map_sub, hj]
      abel
    have hjPriv : TwoPrivate π h T j := by
      refine ⟨hj.symm ▸ hr, fun hh ↦ ?_⟩
      apply hs
      rw [← he, map_sub, map_sub, map_add, map_add, hh, hi, F.inputs.anchor]
      abel
    have hz := residualRow_zero_of_products (F.two_private_products_zero hi hjPriv)
    have hh := F.residual_on_two_private hi hjPriv
    dsimp only at hh
    rw [hz, hj, he] at hh
    exact sub_eq_zero.mpr (sub_eq_zero.mp hh.symm).symm
  have hzero : ∑ r : Residue, f r = 0 := by
    dsimp only [f]
    rw [Finset.sum_sub_distrib, sum_combination_zero D i b F.inputs.beta_sum F.inputs.mean_sum,
      sum_combination_zero D h b F.inputs.beta_sum F.inputs.mean_sum, sub_self]
  have hz := symmetric_zero_of_grid_omissions f b (π h) hsym hout hzero r
  have he : b - r = s := by dsimp only [b]; rw [← hsum]; abel
  dsimp only [f] at hz
  rw [he] at hz
  exact sub_eq_zero.mp hz

/-- Both private and gridded first arguments are now lift-independent. -/
theorem FittedGrid.combination_eq_of_lifts {hgp : g ∣ p} {D : MeanData Pitch Residue K}
    {w h T : Pitch} {I : Set Pitch} {x : ℕ} (F : FittedGrid hgp D w h T I x)
    {i i' : Pitch} (hi : reduction hgp i = reduction hgp i') {r s : Residue}
    (hr : r + reduction hgp i + s = reduction hgp (w + h + T)) :
    combination D i r s = combination D i' r s := by
  by_cases hgrid : reduction hgp i = reduction hgp h
  · exact (F.grid_combination_eq hgrid hr).trans
      (F.grid_combination_eq (hi.symm.trans hgrid) (hi ▸ hr)).symm
  · exact F.inputs.privateLift i i' hi hgrid r s hr

/-- Active grid shifts of the centered leading residual. -/
noncomputable def leadingSupport (D : MeanData Pitch Residue K) (π : Pitch →+ Residue)
    (h : Pitch) : Finset Pitch := by
  classical
  exact univ.filter (fun y ↦ residual D π 0 (h + y) ≠ 0)

/-- The divisor generated by the nonzero centered leading residuals and the pitch. -/
noncomputable def leadingDivisor (D : MeanData Pitch Residue K) (π : Pitch →+ Residue)
    (h : Pitch) : ℕ := p.gcd ((leadingSupport D π h).gcd ZMod.val)

omit [CharZero K] [NeZero g] in
private theorem leadingSupport_mem {D : MeanData Pitch Residue K} {π : Pitch →+ Residue}
    {h y : Pitch} : y ∈ leadingSupport D π h ↔ residual D π 0 (h + y) ≠ 0 := by
  classical
  simp [leadingSupport]

omit [CharZero K] [NeZero g] in
private theorem support_on_grid {D : MeanData Pitch Residue K} {π : Pitch →+ Residue}
    {h y : Pitch} (hn : 0 < D.count) (read : PrivateReads D π (π h))
    (hy : y ∈ leadingSupport D π h) : π y = 0 := by
  by_contra hne
  apply leadingSupport_mem.mp hy
  have hpriv : π (h + y) ≠ π h := by
    rw [map_add]
    intro he
    exact hne (add_left_cancel (he.trans (add_zero _).symm))
  rw [residual, read 0 hn _ hpriv, sub_self]

omit [CharZero K] [NeZero g] in
/-- The generated divisor divides every active shift. -/
theorem leadingDivisor_dvd_shift {D : MeanData Pitch Residue K} {π : Pitch →+ Residue}
    {h y : Pitch} (hy : y ∈ leadingSupport D π h) :
    leadingDivisor D π h ∣ y.val :=
  dvd_trans (Nat.gcd_dvd_right _ _) (Finset.gcd_dvd hy)

omit [CharZero K] [NeZero g] in
/-- Including an active zero phase does not alter the gcd in `eq:bounds`. -/
theorem leadingDivisor_eq_positive_support (D : MeanData Pitch Residue K)
    (π : Pitch →+ Residue) (h : Pitch) :
    leadingDivisor D π h = p.gcd (((leadingSupport D π h).erase 0).gcd ZMod.val) := by
  classical
  unfold leadingDivisor
  congr 1
  apply Nat.dvd_antisymm
  · exact Finset.dvd_gcd fun y hy ↦ Finset.gcd_dvd (Finset.mem_of_mem_erase hy)
  · apply Finset.dvd_gcd
    intro y hy
    by_cases hy₀ : y = 0
    · subst y
      simp
    · exact Finset.gcd_dvd (Finset.mem_erase.mpr ⟨hy₀, hy⟩)

omit [CharZero K] [NeZero g] in
/-- The generated divisor is itself on the residue grid. -/
theorem grid_dvd_leadingDivisor {hgp : g ∣ p} {D : MeanData Pitch Residue K} {h : Pitch}
    (hn : 0 < D.count) (read : PrivateReads D (reduction hgp) (reduction hgp h)) :
    g ∣ leadingDivisor D (reduction hgp) h := by
  apply Nat.dvd_gcd hgp
  exact Finset.dvd_gcd fun y hy ↦ (reduction_eq_zero_iff hgp y).mp (support_on_grid hn read hy)

private theorem gcd_support_mem (S : AddSubgroup Pitch) (s : Finset Pitch)
    (contained : ∀ y ∈ s, y ∈ S) : ((s.gcd ZMod.val : ℕ) : Pitch) ∈ S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.gcd_empty, Nat.cast_zero] using S.zero_mem
  | @insert y s hy ih =>
    rw [Finset.gcd_insert]
    apply gcd_cast_mem
    · rw [ZMod.natCast_zmod_val]
      exact contained y (mem_insert_self ..)
    · exact ih (fun x hx ↦ contained x (mem_insert_of_mem hx))

omit [CharZero K] [NeZero g] in
/-- Once all active leading products vanish on a fiber, the generated divisor acts
as a period on that fiber. The gcd inclusion is proved by Bézout at each insertion. -/
theorem leading_period_from_products {D : MeanData Pitch Residue K} {π : Pitch →+ Residue}
    {h j : Pitch} (hn : 0 < D.count) (read : PrivateReads D π (π h))
    (products : ∀ y : Pitch, π y = π j → ∀ m ∈ leadingSupport D π h,
      residual D π 0 (h + m) * (D.partner 0 y - D.partner 0 (y + m)) = 0) :
    D.partner 0 (j + (leadingDivisor D π h : ℕ)) = D.partner 0 j := by
  let S := fiberStabilizer π (π j) (D.partner 0)
  have contained (m : Pitch) (hm : m ∈ leadingSupport D π h) : m ∈ S := by
    refine ⟨support_on_grid hn read hm, fun y hy ↦ ?_⟩
    have he := (mul_eq_zero.mp (products y hy m hm)).resolve_left (leadingSupport_mem.mp hm)
    exact (sub_eq_zero.mp he).symm
  have hs : (leadingDivisor D π h : Pitch) ∈ S :=
    gcd_cast_mem (by simpa only [ZMod.natCast_self] using S.zero_mem)
      (gcd_support_mem S _ contained)
  exact hs.2 j rfl

/-- The current partner has the actual leading residual divisor as a period on a
two-private class. -/
theorem FittedGrid.two_private_period {hgp : g ∣ p} {D : MeanData Pitch Residue K}
    {w h T : Pitch} {I : Set Pitch} {x : ℕ} (F : FittedGrid hgp D w h T I x)
    {j : Pitch} (hj : TwoPrivate (reduction hgp) h T j) :
    D.partner 0 (j + (leadingDivisor D (reduction hgp) h : ℕ)) = D.partner 0 j := by
  apply leading_period_from_products F.nonempty F.inputs.reads
  intro y hy m hm
  have hm' := support_on_grid F.nonempty F.inputs.reads hm
  have hs : reduction hgp (h + m) = reduction hgp h := by rw [map_add, hm', add_zero]
  have hpriv : TwoPrivate (reduction hgp) h T y := ⟨hy.symm ▸ hj.1, hy.symm ▸ hj.2⟩
  have he := F.two_private_products_zero hs hpriv 0 F.nonempty
  simpa only [residualShift, Nat.cast_zero, add_zero, add_sub_cancel_left] using he

/-- For a supplied grid pulse, the actual one-ended tuples measure the symmetric
residual sum. The grid mean comparisons are supplied by the two-private proof. -/
theorem FittedGrid.measured_symmetric_residual {hgp : g ∣ p} {D : MeanData Pitch Residue K}
    {w h T : Pitch} {I : Set Pitch} {x : ℕ} (F : FittedGrid hgp D w h T I x)
    (hne : reduction hgp T ≠ reduction hgp h)
    {i j j' : Pitch} (hiI : i ∈ I) (hi : reduction hgp i = reduction hgp h)
    (hj : reduction hgp j = reduction hgp h) (hj' : reduction hgp j' = reduction hgp h) :
    residualRow D (reduction hgp) h i j + residualRow D (reduction hgp) h j i =
      residualRow D (reduction hgp) h i j' + residualRow D (reduction hgp) h j' i := by
  let π := reduction hgp
  let t := w + h + T
  let k := t - i - j
  let k' := t - i - j'
  have hk : π k = π T := by
    change π (w + h + T - i - j) = π T
    rw [third_residue hi F.inputs.anchor, hj]
    abel
  have hk' : π k' = π T := by
    change π (w + h + T - i - j') = π T
    rw [third_residue hi F.inputs.anchor, hj']
    abel
  have heJ := hj.trans hj'.symm
  have heK := hk.trans hk'.symm
  have raw := F.inputs.measured i hiI j j' heJ (Or.inr (hk.symm ▸ hne))
  change common D π i j k = common D π i j' k' at raw
  have hs : i + j + k = w + h + T := by dsimp [k, t]; abel
  have hs' : i + j' + k' = w + h + T := by dsimp [k', t]; abel
  rw [common_with_private_third D π hs F.inputs.reads F.inputs.freshSign F.inputs.reflect
      (hk.symm ▸ hne),
    common_with_private_third D π hs' F.inputs.reads F.inputs.freshSign F.inputs.reflect
      (hk'.symm ▸ hne), ← heJ, ← heK] at raw
  have hJ := F.combination_eq_of_lifts heJ (triple_sum_residues π t i j)
  have hK := F.combination_eq_of_lifts heK (r := π i) (s := π j) (by
    rw [show π i + π k + π j = π i + π j + π k by abel]
    exact triple_sum_residues π t i j)
  rw [hJ, hK] at raw
  linear_combination raw

/-- Measured grid rows: representatives below `gcd(p,x)`, together with the active `x`. -/
def measuredGrid (π : Pitch →+ Residue) (x : ℕ) : Set π.ker :=
  {m | (m : Pitch).val < p.gcd x ∨ (m : Pitch) = (x : Pitch)}

omit [CharZero K] in
private theorem FittedGrid.grid_pulse_available {hgp : g ∣ p} {D : MeanData Pitch Residue K}
    {w h T : Pitch} {I : Set Pitch} {x : ℕ} (F : FittedGrid hgp D w h T I x)
    {m : (reduction hgp).ker} (hm : m ∈ measuredGrid (reduction hgp) x) :
    h + (m : Pitch) ∈ I := by
  rcases hm with hm | hm
  · simpa only [ZMod.natCast_zmod_val] using F.available (m : Pitch).val hm
  · rw [hm]
    exact F.available_x

omit [NeZero p] in
private theorem gcd_multiple_in_pitch (x : ℕ) :
    (p.gcd x : Pitch) = Nat.gcdB p x • (x : Pitch) := by
  have he := congrArg (fun a : ℤ ↦ (a : Pitch)) (Nat.gcd_eq_gcd_ab p x)
  simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_self, zero_mul,
    zero_add] at he
  rw [zsmul_eq_mul, mul_comm]
  exact he

omit [NeZero g] in
/-- The actual measured grid meets the cosets of every subgroup containing the active
shift `x`; the representative uses `y.val mod gcd(p,x)`. -/
theorem measuredGrid_cover {hgp : g ∣ p} {x : ℕ} (hx : g ∣ x)
    (S : AddSubgroup (reduction hgp).ker) (hxS : (⟨(x : Pitch), kernel_x hx⟩ :
      (reduction hgp).ker) ∈ S) :
    ∀ y, ∃ z ∈ measuredGrid (reduction hgp) x, ∃ u ∈ S, y = z + u := by
  intro y
  let π := reduction hgp
  let d₀ := p.gcd x
  let d : π.ker := ⟨(d₀ : Pitch), kernel_x (Nat.dvd_gcd hgp hx)⟩
  let x₀ : π.ker := ⟨(x : Pitch), kernel_x hx⟩
  have hd : d = Nat.gcdB p x • x₀ := by
    apply Subtype.ext
    exact gcd_multiple_in_pitch x
  have hdS : d ∈ S := hd.symm ▸ S.zsmul_mem hxS _
  obtain ⟨n, hn, t, he⟩ := representative_mod_gcd 0 (y : Pitch) x
  rw [zero_add] at he
  have hnker : π (n : Pitch) = 0 := by
    have hh := congrArg π he
    rw [map_add, map_nsmul, show π (d₀ : Pitch) = 0 from d.2, nsmul_zero, add_zero] at hh
    exact hh.symm.trans y.2
  let z : π.ker := ⟨(n : Pitch), hnker⟩
  have hzn : z ∈ measuredGrid π x := by
    left
    exact (ZMod.val_natCast_of_lt (hn.trans_le (Nat.le_of_dvd (NeZero.pos p)
      (Nat.gcd_dvd_left p x)))).trans_lt hn
  refine ⟨z, hzn, t • d, S.nsmul_mem hdS t, ?_⟩
  exact Subtype.ext he

/-- The anchor of the residual at reverse degree `v`, the negative of the grid cost. -/
noncomputable def gridAnchor (π : Pitch →+ Residue) (h : Pitch) (u : ℕ) : π.ker :=
  -kernelShift π h h u

omit [NeZero p] [NeZero g] in
private theorem gridAnchor_zero (π : Pitch →+ Residue) (h : Pitch) : gridAnchor π h 0 = 0 := by
  have hz : residualShift h h 0 = 0 := by simp [residualShift]
  have he : kernelShift π h h 0 = 0 := by
    apply Subtype.ext
    rw [kernelShift_coe (by rw [hz, map_zero]), hz]
    rfl
  rw [gridAnchor, he, neg_zero]

omit [NeZero p] [NeZero g] in
private theorem grid_anchor_shift {π : Pitch →+ Residue} {h : Pitch} (x : π.ker) {u : ℕ}
    (hu : π (u : Pitch) = 0) : x - gridAnchor π h u = kernelShift π h (h + x) u := by
  have hh : π (h + (x : Pitch)) = π h := by rw [map_add, x.2, add_zero]
  rw [gridAnchor, sub_neg_eq_add]
  apply Subtype.ext
  rw [AddSubgroup.coe_add, kernelShift_coe (shift_in_kernel rfl hu),
    kernelShift_coe (shift_in_kernel hh hu)]
  unfold residualShift
  abel

/-- The symmetric one-ended test, in the kernel coordinate of `lem:last-partner`. -/
noncomputable def gridTensor (D : MeanData Pitch Residue K) (π : Pitch →+ Residue)
    (h : Pitch) (x y : π.ker) : K :=
  anchoredTensor D.count (fun v (m : π.ker) ↦ residual D π (reverseCost D.count v) (h + m))
    (fun v ↦ gridAnchor π h (reverseCost D.count v)) (orderedPartner D π h) x y

omit [CharZero K] [NeZero g] [NeZero p] in
theorem gridTensor_eq_residualRow (D : MeanData Pitch Residue K) (π : Pitch →+ Residue)
    (h : Pitch) (x y : π.ker) (grid : GridCosts D π) :
    gridTensor D π h x y = residualRow D π h (h + x) (h + y) := by
  have hx : π (h + (x : Pitch)) = π h := by rw [map_add, x.2, add_zero]
  rw [residualRow_ordered D π hx grid]
  unfold gridTensor anchoredTensor partnerRow
  apply Finset.sum_congr rfl
  intro v hv
  have hu := reverseCost_lt (mem_range.mp hv)
  by_cases hz : residual D π (reverseCost D.count v) (h + x) = 0
  · dsimp only
    rw [hz, zero_mul, zero_mul]
  · dsimp only
    rw [grid_anchor_shift x (grid _ hu _ hz)]

/-- The one-ended measured premise of the symmetric kernel elimination, produced from the
actual raw measurements at the prescribed grid pulses. -/
theorem FittedGrid.measured_gridTensor {hgp : g ∣ p} {D : MeanData Pitch Residue K}
    {w h T : Pitch} {I : Set Pitch} {x : ℕ} (F : FittedGrid hgp D w h T I x)
    (hne : reduction hgp T ≠ reduction hgp h) :
    ∀ m ∈ measuredGrid (reduction hgp) x, ∃ c : K, ∀ n,
      gridTensor D (reduction hgp) h m n + gridTensor D (reduction hgp) h n m = c := by
  let π := reduction hgp
  intro m hm
  refine ⟨residualRow D π h (h + m) h + residualRow D π h h (h + m), fun n ↦ ?_⟩
  rw [gridTensor_eq_residualRow _ _ _ _ _ F.inputs.gridCost,
    gridTensor_eq_residualRow _ _ _ _ _ F.inputs.gridCost]
  apply F.measured_symmetric_residual hne (F.grid_pulse_available hm)
  · rw [map_add, m.2, add_zero]
  · rw [map_add, n.2, add_zero]
  · rfl

/-- The prior one-ended period on gridded inputs, at higher reaches only. -/
def HigherGridPeriods (D : MeanData Pitch Residue K) (π : Pitch →+ Residue) (h : Pitch) : Prop :=
  ∀ u < D.count, u ≠ 0 → π (u : Pitch) = 0 → ∀ j, π j = π h →
    D.partner u (j + (leadingDivisor D π h : ℕ)) = D.partner u j

/-- The measured symmetric test separates every grid-input product when the current
reach is off the simultaneous grid. The earlier periods are used only on older partners:
the active-shift preservation supplies their triangular ordering, and the prior period
of the leading-support subgroup supplies the last-partner extension. -/
theorem FittedGrid.one_ended_products_zero {hgp : g ∣ p} {D : MeanData Pitch Residue K}
    {w h T : Pitch} {I : Set Pitch} {x : ℕ} (F : FittedGrid hgp D w h T I x)
    (hne : reduction hgp T ≠ reduction hgp h)
    (earlier : EarlierActiveOn D (reduction hgp) h (reduction hgp h))
    (old : HigherGridPeriods D (reduction hgp) h)
    {i j : Pitch} (hi : reduction hgp i = reduction hgp h)
    (hj : reduction hgp j = reduction hgp h) :
    ∀ u < D.count, residual D (reduction hgp) u i *
      (D.partner u j - D.partner u (j + residualShift h i u)) = 0 := by
  let π := reduction hgp
  let r (v : ℕ) (m : π.ker) := residual D π (reverseCost D.count v) (h + m)
  let a (v : ℕ) := gridAnchor π h (reverseCost D.count v)
  let U := orderedPartner D π h
  let J := measuredGrid π x
  let H : AddSubgroup π.ker := AddSubgroup.closure {m | residual D π 0 (h + (m : Pitch)) ≠ 0}
  let x₀ : π.ker := ⟨(x : Pitch), kernel_x F.x_grid⟩
  have hxJ : x₀ ∈ J := Or.inr rfl
  have hxH : x₀ ∈ H := AddSubgroup.subset_closure F.x_active
  have htop : reverseCost D.count (D.count - 1) = 0 := by unfold reverseCost; exact Nat.sub_self _
  have ha₀ : a (D.count - 1) = 0 := by rw [show a (D.count - 1) =
    gridAnchor π h (reverseCost D.count (D.count - 1)) from rfl, htop, gridAnchor_zero]
  have gridAdd (m : π.ker) : π (h + m) = π h := by rw [map_add, m.2, add_zero]
  have holds : ∀ v, v < D.count → ∀ m n : π.ker,
      r v m * (U v n - U v (n + (m - a v))) = 0 := by
    apply symmetric_ordered_elimination D.count r a U H J
    · intro v b hb hv m hm y
      have hu := reverseCost_lt hv
      have hgu := F.inputs.gridCost _ hu _ hm
      rw [show a v = gridAnchor π h (reverseCost D.count v) from rfl, grid_anchor_shift m hgu]
      exact ordered_preserves_active (gridAdd m) F.inputs.gridCost earlier hb hv hm y
    · intro _
      rw [ha₀]
      left
      change (0 : Pitch).val < p.gcd x
      rw [ZMod.val_zero]
      exact gcd_pos x
    · intro _ m hm
      rw [ha₀, sub_zero]
      apply AddSubgroup.subset_closure
      change residual D π (reverseCost D.count (D.count - 1)) (h + m) ≠ 0 at hm
      rwa [htop] at hm
    · intro _ v hv y s hs
      let u := reverseCost D.count v
      by_cases hu : π (u : Pitch) = 0
      · let d := leadingDivisor D π h
        let S := fiberStabilizer π (π h) (D.partner u)
        have hu₀ : u ≠ 0 := by dsimp [u, reverseCost]; omega
        have hult : u < D.count := reverseCost_lt (by omega)
        have hd : (d : Pitch) ∈ S := ⟨kernel_x
          (grid_dvd_leadingDivisor F.nonempty F.inputs.reads), old u hult hu₀ hu⟩
        have hsub : H ≤ insideStabilizer (⊤ : AddSubgroup π.ker) (U v) := by
          rw [AddSubgroup.closure_le]
          intro m hm
          have hm' : (m : Pitch) ∈ leadingSupport D π h := leadingSupport_mem.mpr hm
          obtain ⟨k, hk⟩ := leadingDivisor_dvd_shift hm'
          have hkm : k • (d : Pitch) = (m : Pitch) := by
            rw [nsmul_eq_mul, mul_comm, ← Nat.cast_mul]
            change ((leadingDivisor D π h * k : ℕ) : Pitch) = (m : Pitch)
            rw [← hk, ZMod.natCast_zmod_val]
          have hmem : (m : Pitch) ∈ S := hkm ▸ S.nsmul_mem hd k
          refine ⟨by simp, fun z _ ↦ ?_⟩
          dsimp only [U]
          rw [orderedPartner_eq hu, orderedPartner_eq hu, AddSubgroup.coe_add, ← add_assoc]
          exact hmem.2 _ (gridAdd z)
        exact (hsub hs).2 y (by simp)
      · dsimp only [U]
        rw [orderedPartner_zero hu, orderedPartner_zero hu]
    · exact F.measured_gridTensor hne
    · exact measuredGrid_cover F.x_grid H hxH
    · intro _
      right
      let H' : AddSubgroup π.ker :=
        AddSubgroup.closure {s | ∃ m ∈ J, r (D.count - 1) m ≠ 0 ∧ s = m - a (D.count - 1)}
      have hxH' : x₀ ∈ H' := by
        apply AddSubgroup.subset_closure
        refine ⟨x₀, hxJ, ?_, by rw [ha₀, sub_zero]⟩
        dsimp only [r]
        rw [htop]
        exact F.x_active
      exact measuredGrid_cover F.x_grid H' hxH'
  intro u hu
  by_cases hz : residual D π u i = 0
  · rw [hz, zero_mul]
  let m : π.ker := ⟨i - h, by change π (i - h) = 0; rw [map_sub, hi, sub_self]⟩
  let n : π.ker := ⟨j - h, by change π (j - h) = 0; rw [map_sub, hj, sub_self]⟩
  have hm : h + (m : Pitch) = i := by dsimp [m]; abel
  have hn : h + (n : Pitch) = j := by dsimp [n]; abel
  let v := reverseCost D.count u
  have he := holds v (reverseCost_lt hu) m n
  have hru : reverseCost D.count v = u := reverseCost_reverse hu
  have hgu : π (reverseCost D.count v : Pitch) = 0 := by
    rw [hru]
    exact F.inputs.gridCost u hu i hz
  dsimp only [r, a, U] at he
  rw [grid_anchor_shift m hgu, orderedPartner_eq hgu, orderedPartner_eq hgu,
    AddSubgroup.coe_add, kernelShift_coe (shift_in_kernel (gridAdd m) hgu),
    hru, ← add_assoc, hm, hn] at he
  exact he

/-- Every fitted residual product vanishes outside simultaneous grid ends. The
other one-ended class is obtained by negative or positive partner reflection. -/
theorem FittedGrid.products_zero_outside_simultaneous {hgp : g ∣ p}
    {D : MeanData Pitch Residue K} {w h T : Pitch} {I : Set Pitch} {x : ℕ}
    (F : FittedGrid hgp D w h T I x)
    (earlier : reduction hgp T ≠ reduction hgp h →
      EarlierActiveOn D (reduction hgp) h (reduction hgp h))
    (old : reduction hgp T ≠ reduction hgp h → HigherGridPeriods D (reduction hgp) h)
    (sign_sq : D.sign * D.sign = 1)
    {i j : Pitch} (hi : reduction hgp i = reduction hgp h)
    (off : reduction hgp j ≠ reduction hgp h ∨ reduction hgp j ≠ reduction hgp T) :
    ∀ u < D.count, residual D (reduction hgp) u i *
      (D.partner u j - D.partner u (j + residualShift h i u)) = 0 := by
  let π := reduction hgp
  by_cases hj : π j = π h
  · have hn : π T ≠ π h := fun hEq ↦ off.elim (fun hn ↦ hn hj)
      (fun hn ↦ hn (hj.trans hEq.symm))
    exact F.one_ended_products_zero hn (earlier hn) (old hn) hi hj
  · by_cases ht : π j = π T
    · have hn : π T ≠ π h := fun he ↦ hj (ht.trans he)
      intro u hu
      by_cases hz : residual D π u i = 0
      · rw [hz, zero_mul]
      let s := residualShift h i u
      let y := w + T + (u : Pitch) - j - s
      have hgu := F.inputs.gridCost u hu i hz
      have hs : π s = 0 := shift_in_kernel hi hgu
      have hy : π y = π h := by
        dsimp only [y]
        rw [map_sub, map_sub, map_add, map_add, F.inputs.anchor, hgu, hs, ht]
        abel
      have he := F.one_ended_products_zero hn (earlier hn) (old hn) hi hy u hu
      change residual D π u i * (D.partner u y - D.partner u (y + s)) = 0 at he
      have h₁ := F.inputs.reflect u hu (j + s)
      have h₂ := F.inputs.reflect u hu j
      rw [show w + T + (u : Pitch) - (j + s) = y by dsimp [y]; abel] at h₁
      rw [show w + T + (u : Pitch) - j = y + s by dsimp [y]; abel] at h₂
      rw [h₁, h₂] at he
      have hnε : D.sign ≠ 0 := by
        intro hh
        rw [hh, zero_mul] at sign_sq
        exact zero_ne_one sign_sq
      have hz' : D.sign * (residual D π u i * (D.partner u j - D.partner u (j + s))) = 0 := by
        linear_combination -he
      exact (mul_eq_zero.mp hz').resolve_left hnε
    · exact F.two_private_products_zero hi ⟨hj, ht⟩

/-- The generated divisor is an actual period of the current partner off simultaneous
grid ends. The input `old` concerns only higher partners. -/
theorem FittedGrid.fitted_partner_period {hgp : g ∣ p} {D : MeanData Pitch Residue K}
    {w h T : Pitch} {I : Set Pitch} {x : ℕ} (F : FittedGrid hgp D w h T I x)
    (earlier : reduction hgp T ≠ reduction hgp h →
      EarlierActiveOn D (reduction hgp) h (reduction hgp h))
    (old : reduction hgp T ≠ reduction hgp h → HigherGridPeriods D (reduction hgp) h)
    (sign_sq : D.sign * D.sign = 1) {j : Pitch}
    (off : reduction hgp j ≠ reduction hgp h ∨ reduction hgp j ≠ reduction hgp T) :
    D.partner 0 (j + (leadingDivisor D (reduction hgp) h : ℕ)) = D.partner 0 j := by
  apply leading_period_from_products F.nonempty F.inputs.reads
  intro y hy m hm
  have hi : reduction hgp (h + m) = reduction hgp h := by
    rw [map_add, support_on_grid F.nonempty F.inputs.reads hm, add_zero]
  have hyOff := hy.symm ▸ off
  have he := F.products_zero_outside_simultaneous earlier old sign_sq hi hyOff 0 F.nonempty
  simpa only [residualShift, Nat.cast_zero, add_zero, add_sub_cancel_left] using he

end FittedLiftIndependence
end SkewRestorationTensor
