/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/PrivateLiftIndependence.lean (cited tensor)
import SkewRestorationTensor.LastPartner
import SkewRestorationTensor.LeadingAverages
import Mathlib.Data.Int.GCD

/-!
# Lift independence on private inputs

The finite lift comparison and orbit argument of `lem:private` in
`shields-2026-skew-restoration-tensor.tex`, «Separation and propagation of shifts».
-/

open Finset
open scoped BigOperators

namespace SkewRestorationTensor
namespace PrivateLiftIndependence

variable {A R K : Type*} [AddCommGroup A] [AddCommGroup R] [Field K]

/-- The direct term, partner lists, and residue lists in `eq:common`. -/
structure MeanData (A R K : Type*) where
  /-- The direct list at the current fresh cost, or zero in the ordered family. -/
  fresh : A → K
  /-- The leading partner on the residue group. -/
  beta : R → K
  /-- The full direct list at each retained cost. -/
  direct : ℕ → A → K
  /-- The mean of each direct list on its residue fibers. -/
  mean : ℕ → R → K
  /-- The partner list at the reach paired with the given direct cost. -/
  partner : ℕ → A → K
  /-- The number of retained direct costs apart from the fresh term. -/
  count : ℕ
  /-- The reflection sign of the partner family. -/
  sign : K

/-- The private nonpulse combination in `eq:means`. Only its first input has a lift. -/
def combination (D : MeanData A R K) (j : A) (i k : R) : K :=
  D.fresh j * (D.beta i + D.beta k) +
    ∑ u ∈ range D.count, D.partner u j * (D.mean u i + D.mean u k)

/-- The raw cyclic or ordered expression `eq:common`, tested before reducing the lifts. -/
def common (D : MeanData A R K) (π : A →+ R) (i j k : A) : K :=
  D.fresh i * (D.beta (π j) + D.beta (π k)) + D.fresh j * (D.beta (π k) + D.beta (π i)) +
    D.fresh k * (D.beta (π i) + D.beta (π j)) +
    ∑ u ∈ range D.count,
      ((D.direct u j - D.sign * D.direct u k) * D.partner u i +
        (D.direct u i + D.direct u k) * D.partner u j -
        D.sign * (D.direct u i + D.direct u j) * D.partner u k)

/-- The pulse term for private arguments is fixed at fixed partner residues. -/
def pulsePart (D : MeanData A R K) (i : A) (j k : R) : K :=
  D.fresh i * (D.beta j + D.beta k) +
    ∑ u ∈ range D.count, (D.mean u j - D.sign * D.mean u k) * D.partner u i

/-- The raw measured identity: on each supplied pulse, the common expression is fixed
at fixed partner residues unless both partners are on the exceptional grid. -/
def Measured (π : A →+ R) (grid : R) (t : A) (I : Set A)
    (raw : A → A → A → K) : Prop :=
  ∀ i ∈ I, ∀ j j', π j = π j' → (π j ≠ grid ∨ π (t - i - j) ≠ grid) →
    raw i j (t - i - j) = raw i j' (t - i - j')

/-- Regularity identifies direct values with their residue values at private inputs. -/
def PrivateReads (D : MeanData A R K) (π : A →+ R) (grid : R) : Prop :=
  ∀ u < D.count, ∀ i, π i ≠ grid → D.direct u i = D.mean u (π i)

/-- In the cyclic family the sign is `-1`; in the ordered family the fresh term is zero. -/
def FreshSign (D : MeanData A R K) : Prop := ∀ i, D.sign * D.fresh i = -D.fresh i

private theorem split_common_private (D : MeanData A R K) (π : A →+ R) {grid : R}
    (hD : PrivateReads D π grid) (hs : FreshSign D) {i j k : A}
    (hi : π i ≠ grid) (hj : π j ≠ grid) (hk : π k ≠ grid) :
    common D π i j k =
      pulsePart D i (π j) (π k) + combination D j (π i) (π k) -
        D.sign * combination D k (π i) (π j) := by
  let P (u : ℕ) := (D.mean u (π j) - D.sign * D.mean u (π k)) * D.partner u i
  let J (u : ℕ) := D.partner u j * (D.mean u (π i) + D.mean u (π k))
  let V (u : ℕ) := D.partner u k * (D.mean u (π i) + D.mean u (π j))
  have he : (∑ u ∈ range D.count,
      ((D.direct u j - D.sign * D.direct u k) * D.partner u i +
        (D.direct u i + D.direct u k) * D.partner u j -
        D.sign * (D.direct u i + D.direct u j) * D.partner u k)) =
      ∑ u ∈ range D.count, (P u + J u - D.sign * V u) := by
    apply Finset.sum_congr rfl
    intro u hu
    have hut := mem_range.mp hu
    rw [hD u hut i hi, hD u hut j hj, hD u hut k hk]
    dsimp only [P, J, V]
    ring
  unfold common pulsePart combination
  rw [he]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, P, J, V, mul_add]
  have h := hs k
  linear_combination (D.beta (π i) + D.beta (π j)) * h

/-- Shifts in the kernel which preserve the value on a specified fiber form a subgroup. -/
def fiberStabilizer (π : A →+ R) (r : R) (f : A → K) : AddSubgroup A where
  carrier := {s | π s = 0 ∧ ∀ j, π j = r → f (j + s) = f j}
  zero_mem' := ⟨map_zero _, fun j _ ↦ by rw [add_zero]⟩
  add_mem' := by
    intro s t hs ht
    refine ⟨by rw [map_add, hs.1, ht.1, add_zero], fun j hj ↦ ?_⟩
    rw [← add_assoc, ht.2 (j + s) (by rw [map_add, hj, hs.1, add_zero]), hs.2 j hj]
  neg_mem' := by
    intro s hs
    refine ⟨by rw [map_neg, hs.1, neg_zero], fun j hj ↦ ?_⟩
    have h := (hs.2 (j + -s) (by rw [map_add, map_neg, hj, hs.1, neg_zero, add_zero])).symm
    rwa [add_assoc, neg_add_cancel, add_zero] at h

variable [Finite A] [CharZero K]

/-- Comparing two pulses from the same residue puts their difference in the stabilizer
of a private fiber. The second nonpulse bracket cancels before the finite-orbit sum. -/
theorem measured_pulse_difference (D : MeanData A R K) (π : A →+ R) {grid ri rj rk : R}
    {t : A} {I : Set A} (hr : ri + rj + rk = π t)
    (hreads : PrivateReads D π grid) (hSign : FreshSign D)
    (hM : Measured π grid t I (common D π))
    (hi : ri ≠ grid) (hj : rj ≠ grid) (hk : rk ≠ grid)
    {i i' : A} (hiI : i ∈ I) (hi'I : i' ∈ I) (hri : π i = ri) (hri' : π i' = ri) :
    i - i' ∈ fiberStabilizer π rj (fun j ↦ combination D j ri rk) := by
  let s := i - i'
  let f (j : A) := combination D j ri rk
  have hs : π s = 0 := by rw [show s = i - i' from rfl, map_sub, hri, hri', sub_self]
  have shift (j : A) (h : π j = rj) : π (j + s) = rj := by rw [map_add, h, hs, add_zero]
  have third (j : A) (h : π j = rj) : π (t - i - j) = rk := by
    rw [map_sub, map_sub, hri, h, ← hr]
    abel
  have sameThird (j : A) : t - i' - (j + s) = t - i - j := by
    dsimp only [s]
    abel
  have hconstant (j j' : A) (hj₁ : π j = rj) (hj₂ : π j' = rj) :
      f j - f (j + s) = f j' - f (j' + s) := by
    let k := t - i - j
    let k' := t - i - j'
    have hpk : π k = rk := third j hj₁
    have hpk' : π k' = rk := third j' hj₂
    have h₁ := hM i hiI j j' (hj₁.trans hj₂.symm) (Or.inl (hj₁.symm ▸ hj))
    have h₂ := hM i' hi'I (j + s) (j' + s) ((shift j hj₁).trans (shift j' hj₂).symm)
      (Or.inl ((shift j hj₁).symm ▸ hj))
    rw [sameThird j, sameThird j'] at h₂
    change common D π i j k = common D π i j' k' at h₁
    change common D π i' (j + s) k = common D π i' (j' + s) k' at h₂
    rw [split_common_private D π hreads hSign (hri.symm ▸ hi) (hj₁.symm ▸ hj) (hpk.symm ▸ hk),
      split_common_private D π hreads hSign (hri.symm ▸ hi) (hj₂.symm ▸ hj) (hpk'.symm ▸ hk),
      hri, hj₁, hj₂, hpk, hpk'] at h₁
    rw [split_common_private D π hreads hSign (hri'.symm ▸ hi) ((shift j hj₁).symm ▸ hj)
        (hpk.symm ▸ hk),
      split_common_private D π hreads hSign (hri'.symm ▸ hi) ((shift j' hj₂).symm ▸ hj)
        (hpk'.symm ▸ hk), hri', shift j hj₁, shift j' hj₂, hpk, hpk'] at h₂
    dsimp only [f]
    linear_combination h₁ - h₂
  refine ⟨hs, fun j hj' ↦ ?_⟩
  have z := difference_eq_zero_on_shift_stable f s (fun x ↦ π x = rj) shift
    (fun y hy ↦ hconstant (y + s) y (shift y hy) hy) j hj'
  exact (sub_eq_zero.mp z).symm

/-- Lift independence for a private first argument, with all allowed partner residues. -/
def LiftIndependent (D : MeanData A R K) (π : A →+ R) (grid total : R) : Prop :=
  ∀ j j', π j = π j' → π j ≠ grid → ∀ i k, i + π j + k = total →
    combination D j i k = combination D j' i k

omit [AddCommGroup A] [AddCommGroup R] [Finite A] [CharZero K] in
/-- The two partner residues of `eq:means` can be interchanged. -/
theorem combination_symm (D : MeanData A R K) (j : A) (i k : R) :
    combination D j i k = combination D j k i := by
  simp [combination, add_comm]

/-- Negative reflection forces the finite residue sum to vanish. -/
theorem sum_eq_zero_of_negative_reflection [Fintype R] (f : R → K) (s : R)
    (reflect : ∀ x, f (s - x) = -f x) : ∑ x : R, f x = 0 := by
  have hh := Equiv.sum_comp (Equiv.subLeft s) f
  change (∑ x : R, f (s - x)) = _ at hh
  simp only [reflect, Finset.sum_neg_distrib] at hh
  exact CharZero.neg_eq_self_iff.mp hh

variable [Fintype R]

omit [CharZero K] in
private theorem moving_pair_sum_zero (f : R → K) (hf : ∑ i : R, f i = 0) (s : R) :
    ∑ i : R, (f i + f (s - i)) = 0 := by
  rw [Finset.sum_add_distrib, show (∑ i : R, f (s - i)) = ∑ i : R, f i from
    Equiv.sum_comp (Equiv.subLeft s) f, hf, add_zero]

omit [AddCommGroup A] [Finite A] [CharZero K] in
/-- The mean combination sums to zero along the line of the two partner residues. -/
theorem sum_combination_zero (D : MeanData A R K) (j : A) (s : R)
    (hb : ∑ i : R, D.beta i = 0) (hm : ∀ u < D.count, ∑ i : R, D.mean u i = 0) :
    ∑ i : R, combination D j i (s - i) = 0 := by
  unfold combination
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, moving_pair_sum_zero D.beta hb, mul_zero, zero_add,
    Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro u hu
  rw [← Finset.mul_sum, moving_pair_sum_zero (D.mean u) (hm u (mem_range.mp hu)), mul_zero]

omit [CharZero K] [Fintype R] in
/-- The paired mean coefficient at a grid output is zero by negative reflection.
Here `center` is the reflection sum of the mean list. -/
theorem mean_coefficient_zero_on_grid_output (f : R → K) {center i j k total : R}
    (reflect : ∀ x, f (center - x) = -f x) (sum : i + j + k = total)
    (gridOutput : total - j = center) : f i + f k = 0 := by
  have he := reflect i
  rw [show center - i = k by rw [← gridOutput, ← sum]; abel] at he
  rw [he, add_neg_cancel]

/-- A symmetric zero-sum slice with only the two possible grid residues omitted vanishes
everywhere. This also covers coincident omissions and a residue cycle exhausted by them. -/
theorem symmetric_zero_of_grid_omissions (F : R → K) (s grid : R)
    (symmetric : ∀ i, F (s - i) = F i)
    (outside : ∀ i, i ≠ grid → s - i ≠ grid → F i = 0)
    (total : ∑ i : R, F i = 0) : ∀ i, F i = 0 := by
  classical
  let b := s - grid
  have zero_other (i : R) (hi : i ≠ grid) (hb : i ≠ b) : F i = 0 :=
    outside i hi (fun he ↦ hb (by rw [show b = s - grid from rfl, ← he, sub_sub_cancel]))
  have hg : F grid = 0 := by
    by_cases he : b = grid
    · have hs : ∑ i : R, F i = F grid :=
        Finset.sum_eq_single grid (fun i _ hi ↦ zero_other i hi (by simpa only [he] using hi))
          (by simp)
      exact hs.symm.trans total
    · have hs : (∑ i ∈ ({grid, b} : Finset R), F i) = ∑ i : R, F i := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        exact zero_other i (fun h ↦ hi (by simp [h])) (fun h ↦ hi (by simp [h]))
      rw [Finset.sum_pair (Ne.symm he), total] at hs
      have hb : F b = F grid := symmetric grid
      rw [hb] at hs
      exact add_self_eq_zero.mp hs
  intro i
  by_cases hi : i = grid
  · rwa [hi]
  · by_cases hb : i = b
    · rw [hb, show F b = F grid from symmetric grid, hg]
    · exact zero_other i hi hb

omit [Finite A] in
/-- The omitted grid partner residues are recovered from the symmetric zero-sum slice. -/
theorem extend_private_partners (D : MeanData A R K) (π : A →+ R) (grid total : R)
    (hb : ∑ i : R, D.beta i = 0) (hm : ∀ u < D.count, ∑ i : R, D.mean u i = 0)
    (private_eq : ∀ j j', π j = π j' → π j ≠ grid → ∀ i k, i + π j + k = total →
      i ≠ grid → k ≠ grid → combination D j i k = combination D j' i k) :
    LiftIndependent D π grid total := by
  intro j j' he hj i k ht
  let s := total - π j
  let F (x : R) := combination D j x (s - x) - combination D j' x (s - x)
  have hsym (x : R) : F (s - x) = F x := by
    dsimp only [F]
    rw [sub_sub_cancel, combination_symm D j (s - x), combination_symm D j' (s - x)]
  have hzero (x : R) (hx : x ≠ grid) (hx' : s - x ≠ grid) : F x = 0 := by
    exact sub_eq_zero.mpr (private_eq j j' he hj x (s - x) (by dsimp [s]; abel) hx hx')
  have htotal : ∑ x : R, F x = 0 := by
    dsimp only [F]
    rw [Finset.sum_sub_distrib, sum_combination_zero D j s hb hm, sum_combination_zero D j' s hb hm,
      sub_self]
  have hi := symmetric_zero_of_grid_omissions F s grid hsym hzero htotal i
  have hki : s - i = k := by dsimp [s]; rw [← ht]; abel
  dsimp only [F] at hi
  rw [hki] at hi
  exact sub_eq_zero.mp hi

section Cycles

open LeadingAverages (reduction reduction_eq_zero_iff reduction_natCast)

variable {p g : ℕ} [NeZero p] [NeZero g]

omit [NeZero g] in
private theorem ker_le_of_grid_step (hgp : g ∣ p) {S : AddSubgroup (ZMod p)}
    (hg : (g : ZMod p) ∈ S) : (reduction hgp).ker ≤ S := by
  intro x hx
  have he : reduction hgp x = 0 := hx
  obtain ⟨k, hk⟩ := (reduction_eq_zero_iff hgp x).mp he
  have hx' : k • (g : ZMod p) = x := by
    rw [nsmul_eq_mul, mul_comm, ← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]
  exact hx' ▸ S.nsmul_mem hg k

omit [Field K] [CharZero K] [NeZero g] in
private theorem same_of_grid_period (hgp : g ∣ p) {f : ZMod p → K} {r : ZMod g}
    (period : (g : ZMod p) ∈ fiberStabilizer (reduction hgp) r f)
    {j j' : ZMod p} (hj : reduction hgp j = r) (hj' : reduction hgp j' = r) :
    f j = f j' := by
  have hs : j' - j ∈ (reduction hgp).ker := by
    change reduction hgp (j' - j) = 0
    rw [map_sub, hj', hj, sub_self]
  have he := (ker_le_of_grid_step hgp period hs).2 j hj
  rw [show j + (j' - j) = j' by abel] at he
  exact he.symm

/-- In the first family the first `2g` pulses provide the grid step itself in each
private residue. The two missing partner residues are recovered by summation. -/
theorem first_family_lift_independence (hgp : g ∣ p) (D : MeanData (ZMod p) (ZMod g) K)
    (grid : ZMod g) (t : ZMod p) (I : Set (ZMod p))
    (available : ∀ n : ℕ, n < 2 * g → (n : ZMod p) ∈ I)
    (hread : PrivateReads D (reduction hgp) grid) (hSign : FreshSign D)
    (measured : Measured (reduction hgp) grid t I (common D (reduction hgp)))
    (hb : ∑ i : ZMod g, D.beta i = 0)
    (hm : ∀ u < D.count, ∑ i : ZMod g, D.mean u i = 0) :
    LiftIndependent D (reduction hgp) grid (reduction hgp t) := by
  apply extend_private_partners D (reduction hgp) grid (reduction hgp t) hb hm
  intro j j' he hj i k ht hi hk
  let a := i.val
  have hlt : a < g := i.val_lt
  have h₁ : reduction hgp (↑(a + g) : ZMod p) = i := by
    rw [reduction_natCast, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
  have h₂ : reduction hgp (a : ZMod p) = i := by
    rw [reduction_natCast, ZMod.natCast_zmod_val]
  have hp := measured_pulse_difference D (reduction hgp) ht hread hSign measured hi hj hk
    (available (a + g) (by omega)) (available a (by omega)) h₁ h₂
  rw [Nat.cast_add, add_comm (a : ZMod p), add_sub_cancel_right] at hp
  exact same_of_grid_period hgp hp rfl he.symm

/-- The signed forward difference of a partner. -/
def difference (Y : ZMod p → K) (x : ℕ) (j : ZMod p) : K := Y j - Y (j + x)

/-- The two-private condition in the centered input coordinate `z=j-h mod g`. -/
def TwoPrivate (hgp : g ∣ p) (h : ZMod p) (τ : ZMod g) (j : ZMod p) : Prop :=
  reduction hgp j - reduction hgp h ≠ 0 ∧ reduction hgp j - reduction hgp h - τ ≠ 0

/-- The displayed step law `eq:step`. The shifts by ordinary representatives or by `x`
are tested at the actual pulses, and only its two stated partner-residue exclusions apply. -/
def StepLaw (hgp : g ∣ p) (h : ZMod p) (τ : ZMod g) (x : ℕ)
    (a : ZMod g → K) (head : ℕ → K) (Y : ZMod p → K) : Prop :=
  ∀ n : ℕ, n < g ∨ n = x → ∀ j : ZMod p,
    let z := reduction hgp j - reduction hgp h
    z ≠ 0 → (n : ZMod g) + z - τ ≠ 0 →
      (head n - a ((n : ZMod g) + z - τ)) * difference Y x j =
        (head n + a z) * difference Y x (j + n)

private theorem necessary_values_of_motion (hgp : g ∣ p) {h : ZMod p} {τ : ZMod g} {x : ℕ}
    {a : ZMod g → K} {head : ℕ → K} {Y : ZMod p → K}
    (hx : reduction hgp (x : ZMod p) = 0) (law : StepLaw hgp h τ x a head Y)
    {j : ZMod p} (hj : TwoPrivate hgp h τ j) (moving : difference Y x j ≠ 0) :
    let z := reduction hgp j - reduction hgp h
    a (z - τ) = head x ∧ a z = -head x := by
  let z := reduction hgp j - reduction hgp h
  let v := z - τ
  have hx' : (x : ZMod g) = 0 := by simpa only [reduction_natCast] using hx
  have hz₀ : (0 : ℕ) < g := NeZero.pos g
  have h0 := law 0 (Or.inl hz₀) j hj.1 (by simpa only [Nat.cast_zero, zero_add] using hj.2)
  simp only [Nat.cast_zero, zero_add, add_zero] at h0
  have he : (a v + a z) * difference Y x j = 0 := by dsimp only [v]; linear_combination -h0
  have hva : a v = -a z := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp he).resolve_right moving)
  have hza : a z = -a v := by rw [hva, neg_neg]
  have hval : a v = head x := by
    by_contra hn
    have hd (y : ZMod p) (hy : reduction hgp y - reduction hgp h = z) :
        difference Y x (y + x) = difference Y x y := by
      have hh := law x (Or.inr rfl) y (by rw [hy]; exact hj.1)
        (by rw [hx', zero_add, hy]; exact hj.2)
      rw [hy, hx', zero_add, hza, ← sub_eq_add_neg] at hh
      exact (mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hn)) hh).symm
    have stable (y : ZMod p) (hy : reduction hgp y - reduction hgp h = z) :
        reduction hgp (y + (x : ZMod p)) - reduction hgp h = z := by
      rw [map_add, hx, add_zero, hy]
    apply moving
    exact difference_eq_zero_on_shift_stable Y (x : ZMod p)
      (fun y ↦ reduction hgp y - reduction hgp h = z) stable hd j rfl
  exact ⟨hval, hza.trans (congrArg Neg.neg hval)⟩

/-- The `x`-orbit argument of `lem:private`. The displayed step law prevents a
nonzero partner difference on any class with two private ends. -/
theorem two_private_x_invariant (hgp : g ∣ p) {h : ZMod p} {τ : ZMod g} {x : ℕ}
    {a : ZMod g → K} {head : ℕ → K} {Y : ZMod p → K}
    (hx : reduction hgp (x : ZMod p) = 0) (odd : ∀ s, a (-s) = -a s)
    (head_regular : ∀ n : ℕ, n < g → n ≠ 0 → head n = a (n : ZMod g))
    (nonzero : head x ≠ 0) (law : StepLaw hgp h τ x a head Y) :
    ∀ j, TwoPrivate hgp h τ j → difference Y x j = 0 := by
  classical
  intro j hj
  by_contra moving
  let θ := head x
  let z := reduction hgp j - reduction hgp h
  let v := z - τ
  have hθ : θ ≠ -θ := fun e ↦ nonzero (CharZero.eq_neg_self_iff.mp e)
  have ha₀ : a 0 = 0 := CharZero.eq_neg_self_iff.mp (by simpa only [neg_zero] using odd 0)
  obtain ⟨hval, hneg⟩ := necessary_values_of_motion hgp hx law hj moving
  change a v = θ at hval
  change a z = -θ at hneg
  have htau : a τ ≠ θ := by
    intro he
    have ht₀ : τ.val ≠ 0 := by
      intro hv₀
      have ht := (ZMod.val_eq_zero τ).mp hv₀
      rw [ht, ha₀] at he
      exact nonzero he.symm
    have htcast : (τ.val : ZMod g) = τ := ZMod.natCast_zmod_val τ
    have hs := law τ.val (Or.inl τ.val_lt) j hj.1 (by
      rw [htcast, show τ + z - τ = z by abel]
      exact hj.1)
    rw [head_regular _ τ.val_lt ht₀, htcast, show τ + z - τ = z by abel, he, hneg,
      add_neg_cancel, zero_mul] at hs
    exact (mul_ne_zero (sub_ne_zero.mpr hθ) moving) hs
  let S : Set (ZMod g) := {s | a s = -θ}
  have closed (s : ZMod g) (hs : s ∈ S) : s - v ∈ S := by
    change a s = -θ at hs
    let n := (s - v).val
    have hnlt : n < g := (s - v).val_lt
    have hn₀ : n ≠ 0 := by
      intro he
      have hz : s - v = 0 := (ZMod.val_eq_zero (s - v)).mp he
      rw [sub_eq_zero.mp hz, hval] at hs
      exact hθ hs
    have hncast : (n : ZMod g) = s - v := ZMod.natCast_zmod_val (s - v)
    have hs₀ : s ≠ 0 := by
      intro he
      rw [he, ha₀] at hs
      exact nonzero (neg_eq_zero.mp hs.symm)
    have hin : s + τ ≠ 0 := by
      intro he
      have hh : s = -τ := eq_neg_of_add_eq_zero_left he
      rw [hh, odd] at hs
      exact htau (neg_inj.mp hs)
    have hshift : reduction hgp (j + n) - reduction hgp h = s + τ := by
      rw [map_add, reduction_natCast, hncast]
      dsimp only [v, z]
      abel
    have hzero : difference Y x (j + n) = 0 := by
      by_contra hmoves
      have hprivate : TwoPrivate hgp h τ (j + n) := by
        unfold TwoPrivate
        rw [hshift, add_sub_cancel_right]
        exact ⟨hin, hs₀⟩
      have he := (necessary_values_of_motion hgp hx law hprivate hmoves).1
      rw [hshift, add_sub_cancel_right, hs] at he
      exact hθ he.symm
    have harg : (n : ZMod g) + z - τ = s := by rw [hncast]; dsimp only [v]; abel
    have he := law n (Or.inl hnlt) j hj.1 (by rwa [harg])
    change (head n - a ((n : ZMod g) + z - τ)) * difference Y x j =
      (head n + a z) * difference Y x (j + n) at he
    rw [harg, head_regular n hnlt hn₀, hncast, hs, hzero, mul_zero] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right moving)
  let T (s : S) : S := ⟨(s : ZMod g) - v, closed s s.2⟩
  have ht : Function.Injective T := by
    intro s s' e
    have he := congrArg Subtype.val e
    change (s : ZMod g) - v = (s' : ZMod g) - v at he
    exact Subtype.ext (sub_left_inj.mp he)
  have hv : -v ∈ S := by change a (-v) = -θ; rw [odd, hval]
  obtain ⟨s, hs⟩ := Finite.surjective_of_injective ht ⟨-v, hv⟩
  have he := congrArg Subtype.val hs
  change (s : ZMod g) - v = -v at he
  have hzero : (s : ZMod g) = 0 := by
    simpa only [sub_add_cancel, neg_add_cancel] using congrArg (· + v) he
  have hs' : a (s : ZMod g) = -θ := s.2
  rw [hzero, ha₀] at hs'
  exact nonzero (neg_eq_zero.mp hs'.symm)

omit [Field K] [CharZero K] [NeZero p] [NeZero g] in
private theorem higher_shift_x (hgp : g ∣ p) (h : ZMod p) {d x : ℕ}
    (hgd : g ∣ d) (hdx : d ∣ x) {Y : ZMod p → K}
    (period : ∀ j, reduction hgp j ≠ reduction hgp h → Y (j + d) = Y j)
    (j : ZMod p) (hj : reduction hgp j ≠ reduction hgp h) : Y (j + x) = Y j := by
  let S := fiberStabilizer (reduction hgp) (reduction hgp j) Y
  have hd : (d : ZMod p) ∈ S :=
    ⟨(reduction_natCast hgp d).trans ((ZMod.natCast_eq_zero_iff d g).mpr hgd),
      fun y hy ↦ period y (hy.symm ▸ hj)⟩
  obtain ⟨k, hk⟩ := hdx
  have he : k • (d : ZMod p) = (x : ZMod p) := by
    rw [nsmul_eq_mul, mul_comm, ← Nat.cast_mul, ← hk]
  have hs := S.nsmul_mem hd k
  rw [he] at hs
  exact hs.2 j rfl

private theorem combination_x_period (hgp : g ∣ p) (D : MeanData (ZMod p) (ZMod g) K)
    {w h T : ZMod p} {d x : ℕ} {a : ZMod g → K}
    (hn : 0 < D.count) (zero_fresh : ∀ j, D.fresh j = 0)
    (hread : PrivateReads D (reduction hgp) (reduction hgp h))
    (mean₀ : ∀ s, D.mean 0 s = a (s - reduction hgp h))
    (odd : ∀ s, a (-s) = -a s) (hanchor : reduction hgp w = reduction hgp h)
    (hgd : g ∣ d) (hdx : d ∣ x) (nonzero : D.direct 0 (h + x) ≠ 0)
    (step : StepLaw hgp h (reduction hgp T - reduction hgp h) x a
      (fun n ↦ D.direct 0 (h + n)) (D.partner 0))
    (higher : ∀ u < D.count, u ≠ 0 → ∀ j, reduction hgp j ≠ reduction hgp h →
      D.partner u (j + d) = D.partner u j) :
    ∀ j, reduction hgp j ≠ reduction hgp h → ∀ i k,
      i + reduction hgp j + k = reduction hgp (w + h + T) →
      combination D (j + x) i k = combination D j i k := by
  have hx : reduction hgp (x : ZMod p) = 0 := by
    rw [reduction_natCast, ZMod.natCast_eq_zero_iff]
    exact dvd_trans hgd hdx
  have ordinary (n : ℕ) (hn' : n < g) (hn₀ : n ≠ 0) :
      D.direct 0 (h + n) = a (n : ZMod g) := by
    have hnon : (n : ZMod g) ≠ 0 := by
      intro he
      have hv := congrArg ZMod.val he
      rw [ZMod.val_natCast_of_lt hn', ZMod.val_zero] at hv
      exact hn₀ hv
    have hpriv : reduction hgp (h + n) ≠ reduction hgp h := by
      rw [map_add, reduction_natCast]
      intro he
      exact hnon (add_left_cancel (he.trans (add_zero _).symm))
    rw [hread 0 hn (h + n) hpriv, mean₀, map_add, reduction_natCast, add_sub_cancel_left]
  have two := two_private_x_invariant hgp hx odd ordinary nonzero step
  intro j hj i k hs
  simp only [combination, zero_fresh, zero_mul, zero_add]
  apply Finset.sum_congr rfl
  intro u hu
  by_cases hu₀ : u = 0
  · subst u
    by_cases hgrid : reduction hgp j - reduction hgp h -
        (reduction hgp T - reduction hgp h) = 0
    · have he : reduction hgp j = reduction hgp T := by
        apply sub_eq_zero.mp
        rwa [show reduction hgp j - reduction hgp T = reduction hgp j - reduction hgp h -
          (reduction hgp T - reduction hgp h) by abel]
      rw [he, map_add, map_add, hanchor] at hs
      have hh : (i - reduction hgp h) + (k - reduction hgp h) = 0 := by
        linear_combination hs
      have ht := eq_neg_of_add_eq_zero_left hh
      rw [mean₀, mean₀, ht, odd, neg_add_cancel, mul_zero, mul_zero]
    · have hpi : reduction hgp j - reduction hgp h ≠ 0 := sub_ne_zero.mpr hj
      rw [(sub_eq_zero.mp (two j ⟨hpi, hgrid⟩)).symm]
  · rw [higher_shift_x hgp h hgd hdx (higher u (mem_range.mp hu) hu₀) j hj]

omit [Field K] [CharZero K] [NeZero p] [NeZero g] in
private theorem grid_mem_of_x_mem {x : ℕ} (he : p.gcd x = g) {S : AddSubgroup (ZMod p)}
    (hx : (x : ZMod p) ∈ S) : (g : ZMod p) ∈ S := by
  have hb := congrArg (fun a : ℤ ↦ (a : ZMod p)) (Nat.gcd_eq_gcd_ab p x)
  simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_self, zero_mul,
    zero_add, he] at hb
  rw [hb, mul_comm, ← zsmul_eq_mul]
  exact S.zsmul_mem hx _

private theorem two_mul_of_ne_dvd {a b : ℕ} (hpos : 0 < b) (h : a ∣ b) (hne : b ≠ a) :
    2 * a ≤ b := by
  obtain ⟨n, hn⟩ := h
  have n₂ : 2 ≤ n := by
    by_contra! hf
    have hh : n = 0 ∨ n = 1 := by omega
    rcases hh with hh | hh <;> simp [hh] at hn <;> omega
  rw [hn, mul_comm a]
  exact Nat.mul_le_mul_right a n₂

/-- The second family, starting from the displayed step law. A strict larger `d₀` window
already measures a difference of `g`; in the case `d₀=g`, Bézout makes the proved `x` shift
supply that same generator. No lift-independence or subgroup-coverage premise is used. -/
theorem second_family_of_step (hgp : g ∣ p) (D : MeanData (ZMod p) (ZMod g) K)
    (w h T : ZMod p) (I : Set (ZMod p)) {d x : ℕ} (a : ZMod g → K)
    (hn : 0 < D.count) (zero_fresh : ∀ j, D.fresh j = 0)
    (hread : PrivateReads D (reduction hgp) (reduction hgp h))
    (mean₀ : ∀ s, D.mean 0 s = a (s - reduction hgp h))
    (odd : ∀ s, a (-s) = -a s) (anchor : reduction hgp w = reduction hgp h)
    (hgd : g ∣ d) (hdx : d ∣ x) (nonzero : D.direct 0 (h + x) ≠ 0)
    (higher : ∀ u < D.count, u ≠ 0 → ∀ j, reduction hgp j ≠ reduction hgp h →
      D.partner u (j + d) = D.partner u j)
    (measured : Measured (reduction hgp) (reduction hgp h) (w + h + T) I
      (common D (reduction hgp)))
    (available : ∀ n : ℕ, n < p.gcd x → h + n ∈ I)
    (step : StepLaw hgp h (reduction hgp T - reduction hgp h) x a
      (fun n ↦ D.direct 0 (h + n)) (D.partner 0))
    (hb : ∑ i : ZMod g, D.beta i = 0)
    (hm : ∀ u < D.count, ∑ i : ZMod g, D.mean u i = 0) :
    LiftIndependent D (reduction hgp) (reduction hgp h) (reduction hgp (w + h + T)) := by
  apply extend_private_partners D (reduction hgp) (reduction hgp h) _ hb hm
  intro j j' he hj i k ht hi hk
  let π := reduction hgp
  let S := fiberStabilizer π (π j) (fun y ↦ combination D y i k)
  have hgS : (g : ZMod p) ∈ S := by
    by_cases hd₀ : p.gcd x = g
    · have hx : (x : ZMod p) ∈ S := by
        refine ⟨(reduction_natCast hgp x).trans ((ZMod.natCast_eq_zero_iff x g).mpr
          (dvd_trans hgd hdx)), fun y hy ↦ ?_⟩
        apply combination_x_period hgp D hn zero_fresh hread mean₀ odd anchor hgd hdx
          nonzero step higher y (hy.symm ▸ hj) i k
        rwa [hy]
      exact grid_mem_of_x_mem hd₀ hx
    · have h₂g := two_mul_of_ne_dvd
        (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left p x) (NeZero.pos p))
        (Nat.dvd_gcd hgp (dvd_trans hgd hdx)) hd₀
      let n := (i - π h).val
      have hnlt : n < g := (i - π h).val_lt
      have hrepr : (n : ZMod g) = i - π h := ZMod.natCast_zmod_val _
      have hleft : π (h + (↑(n + g) : ZMod p)) = i := by
        dsimp only [π] at hrepr ⊢
        rw [map_add, reduction_natCast, Nat.cast_add, ZMod.natCast_self, add_zero, hrepr]
        abel
      have hright : π (h + (n : ZMod p)) = i := by
        dsimp only [π] at hrepr ⊢
        rw [map_add, reduction_natCast, hrepr]
        abel
      have hSign : FreshSign D := fun i' ↦ by simp [zero_fresh]
      have hpulse := measured_pulse_difference D π ht hread hSign measured hi hj hk
        (available (n + g) (by omega)) (available n (by omega)) hleft hright
      rw [show h + (↑(n + g) : ZMod p) - (h + (n : ZMod p)) = (g : ZMod p) by
        rw [Nat.cast_add]; abel] at hpulse
      exact hpulse
  exact same_of_grid_period hgp hgS rfl he.symm

omit [CharZero K] [NeZero p] [NeZero g] in
/-- On the physical second-family pulses the raw common equation yields `eq:step`.
Higher partner differences vanish by their preceding period, and the reflected remaining
partner contributes the second shifted first difference. -/
theorem step_of_measured_common (hgp : g ∣ p) (D : MeanData (ZMod p) (ZMod g) K)
    (w h T : ZMod p) (I : Set (ZMod p)) {d x : ℕ} (a : ZMod g → K)
    (hnD : 0 < D.count) (zero_fresh : ∀ j, D.fresh j = 0) (sign_sq : D.sign * D.sign = 1)
    (hread : PrivateReads D (reduction hgp) (reduction hgp h))
    (mean₀ : ∀ s, D.mean 0 s = a (s - reduction hgp h))
    (odd : ∀ s, a (-s) = -a s) (anchor : reduction hgp w = reduction hgp h)
    (hgd : g ∣ d) (hdx : d ∣ x)
    (higher : ∀ u < D.count, u ≠ 0 → ∀ j, reduction hgp j ≠ reduction hgp h →
      D.partner u (j + d) = D.partner u j)
    (reflect : ∀ j, D.partner 0 (w + T - j) = D.sign * D.partner 0 j)
    (available : ∀ n : ℕ, n < g ∨ n = x → h + n ∈ I)
    (measured : Measured (reduction hgp) (reduction hgp h) (w + h + T) I
      (common D (reduction hgp))) :
    StepLaw hgp h (reduction hgp T - reduction hgp h) x a
      (fun n ↦ D.direct 0 (h + n)) (D.partner 0) := by
  intro n hn j
  dsimp only
  intro hj hkj
  let π := reduction hgp
  let s : ZMod p := x
  let b := h + (n : ZMod p)
  let k := w + h + T - b - j
  let τ := π T - π h
  let z := π j - π h
  have hπs : π s = 0 := (reduction_natCast hgp x).trans
    ((ZMod.natCast_eq_zero_iff x g).mpr (dvd_trans hgd hdx))
  have kj : π k - π h = -((n : ZMod g) + z - τ) := by
    dsimp only [k, b, z, τ, π]
    rw [map_sub, map_sub, map_add, map_add, map_add, reduction_natCast, anchor]
    abel
  have hpj : π j ≠ π h := fun e ↦ hj (sub_eq_zero.mpr e)
  have hpk : π k ≠ π h := by
    intro e
    have hh : π k - π h = 0 := sub_eq_zero.mpr e
    rw [kj] at hh
    exact hkj (neg_eq_zero.mp hh)
  have hs_j : π (j + s) = π j := by rw [map_add, hπs, add_zero]
  have hs_k : π (k - s) = π k := by rw [map_sub, hπs, sub_zero]
  have hsj (u : ℕ) (hu : u < D.count) : D.direct u (j + s) = D.direct u j := by
    rw [hread u hu (j + s) (hs_j.symm ▸ hpj), hread u hu j hpj, hs_j]
  have hsk (u : ℕ) (hu : u < D.count) : D.direct u (k - s) = D.direct u k := by
    rw [hread u hu (k - s) (hs_k.symm ▸ hpk), hread u hu k hpk, hs_k]
  have hpulse := measured b (available n hn) j (j + s) hs_j.symm (Or.inl hpj)
  change common D π b j k = common D π b (j + s) (w + h + T - b - (j + s)) at hpulse
  rw [show w + h + T - b - (j + s) = k - s by dsimp [k]; abel] at hpulse
  let E (u : ℕ) :=
    (D.direct u j - D.sign * D.direct u k) * D.partner u b +
      (D.direct u b + D.direct u k) * D.partner u j -
        D.sign * (D.direct u b + D.direct u j) * D.partner u k
  let E' (u : ℕ) :=
    (D.direct u (j + s) - D.sign * D.direct u (k - s)) * D.partner u b +
      (D.direct u b + D.direct u (k - s)) * D.partner u (j + s) -
        D.sign * (D.direct u b + D.direct u (j + s)) * D.partner u (k - s)
  have hsum : ∑ u ∈ range D.count, (E u - E' u) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    simpa only [common, zero_fresh, zero_mul, add_zero, zero_add, E, E'] using hpulse
  have tail (u : ℕ) (hu : u ∈ range D.count) (hu₀ : u ≠ 0) : E u - E' u = 0 := by
    have hlt := mem_range.mp hu
    have hyj : D.partner u (j + s) = D.partner u j :=
      higher_shift_x hgp h hgd hdx (higher u hlt hu₀) j hpj
    have hyk := higher_shift_x hgp h hgd hdx (higher u hlt hu₀) (k - s) (hs_k.symm ▸ hpk)
    change D.partner u (k - s + s) = _ at hyk
    rw [sub_add_cancel] at hyk
    dsimp only [E, E']
    rw [hsj u hlt, hsk u hlt, hyj, ← hyk, sub_self]
  rw [Finset.sum_eq_single 0 tail (by simp [hnD])] at hsum
  have hj₀ : D.direct 0 j = a z := by rw [hread 0 hnD j hpj, mean₀]
  have hk₀ : D.direct 0 k = -a ((n : ZMod g) + z - τ) := by
    rw [hread 0 hnD k hpk, mean₀, kj, odd]
  have hY₁ := reflect (j + n)
  have hY₂ := reflect (j + n + s)
  rw [show w + T - (j + n) = k by dsimp [k, b]; abel] at hY₁
  rw [show w + T - (j + n + s) = k - s by dsimp [k, b]; abel] at hY₂
  have hY : D.sign * (D.partner 0 k - D.partner 0 (k - s)) =
      difference (D.partner 0) x (j + n) := by
    rw [hY₁, hY₂, ← mul_sub, ← mul_assoc, sign_sq, one_mul]
    rfl
  change (D.direct 0 b - a ((n : ZMod g) + z - τ)) * difference (D.partner 0) x j =
    (D.direct 0 b + a z) * difference (D.partner 0) x (j + n)
  rw [← hY]
  dsimp only [E, E'] at hsum
  rw [hsj 0 hnD, hsk 0 hnD, hj₀, hk₀] at hsum
  unfold difference
  linear_combination hsum

/-- The second-family lift comparison from the raw measured common expression. The
`x`-period is produced by `eq:step`, not included in the observations. -/
theorem second_family_lift_independence (hgp : g ∣ p) (D : MeanData (ZMod p) (ZMod g) K)
    (w h T : ZMod p) (I : Set (ZMod p)) {d x : ℕ} (a : ZMod g → K)
    (hn : 0 < D.count) (zero_fresh : ∀ j, D.fresh j = 0) (sign_sq : D.sign * D.sign = 1)
    (hread : PrivateReads D (reduction hgp) (reduction hgp h))
    (mean₀ : ∀ s, D.mean 0 s = a (s - reduction hgp h))
    (odd : ∀ s, a (-s) = -a s) (anchor : reduction hgp w = reduction hgp h)
    (hgd : g ∣ d) (hdx : d ∣ x) (nonzero : D.direct 0 (h + x) ≠ 0)
    (higher : ∀ u < D.count, u ≠ 0 → ∀ j, reduction hgp j ≠ reduction hgp h →
      D.partner u (j + d) = D.partner u j)
    (reflect : ∀ j, D.partner 0 (w + T - j) = D.sign * D.partner 0 j)
    (measured : Measured (reduction hgp) (reduction hgp h) (w + h + T) I
      (common D (reduction hgp)))
    (available : ∀ n : ℕ, n < p.gcd x → h + n ∈ I) (available_x : h + x ∈ I)
    (hb : ∑ i : ZMod g, D.beta i = 0)
    (hm : ∀ u < D.count, ∑ i : ZMod g, D.mean u i = 0) :
    LiftIndependent D (reduction hgp) (reduction hgp h) (reduction hgp (w + h + T)) := by
  have hdiv : g ∣ p.gcd x := Nat.dvd_gcd hgp (dvd_trans hgd hdx)
  have hpos : 0 < p.gcd x := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left p x) (NeZero.pos p)
  have hle := Nat.le_of_dvd hpos hdiv
  have hpulse (n : ℕ) (hn' : n < g ∨ n = x) : h + n ∈ I := by
    rcases hn' with hf | rfl
    · exact available n (hf.trans_le hle)
    · exact available_x
  have step := step_of_measured_common hgp D w h T I a hn zero_fresh sign_sq hread mean₀
    odd anchor hgd hdx higher reflect hpulse measured
  exact second_family_of_step hgp D w h T I a hn zero_fresh hread mean₀ odd anchor
    hgd hdx nonzero higher measured available step hb hm

/-- If the direct lists are regular on private classes, their genuine quotient means
give the private reads used by the lift comparison. -/
theorem privateReads_of_quotient_means (hgp : g ∣ p) (D : MeanData (ZMod p) (ZMod g) K)
    (grid : ZMod g)
    (actualMeans : ∀ u < D.count, D.mean u = LeadingAverages.fiberMean hgp (D.direct u))
    (regular : ∀ u < D.count, ∀ j, reduction hgp j ≠ grid → D.direct u (j + g) = D.direct u j) :
    PrivateReads D (reduction hgp) grid := by
  intro u hu j hj
  let f := D.direct u
  let a := reduction hgp j
  have hperiod (x : ZMod p) (hx : reduction hgp x = a) : f (x + g) = f x :=
    regular u hu x (hx.symm ▸ hj)
  have same_j := LeadingAverages.eq_on_fiber_of_period hgp f hperiod (x := j) rfl
  have hsum : LeadingAverages.fiberSum hgp f a =
      ∑ _ ∈ LeadingAverages.fiber hgp a, f j := by
    apply Finset.sum_congr rfl
    intro x hx
    exact (LeadingAverages.eq_on_fiber_of_period hgp f hperiod
      ((LeadingAverages.mem_fiber hgp).mp hx)).trans same_j.symm
  have hcount : (↑(p / g) : K) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    rw [← LeadingAverages.card_fiber hgp (0 : ZMod g)]
    exact Nat.ne_of_gt (card_pos.mpr ⟨0, (LeadingAverages.mem_fiber hgp).mpr (map_zero _)⟩)
  rw [actualMeans u hu]
  change f j = LeadingAverages.fiberMean hgp f a
  rw [LeadingAverages.fiberMean, hsum, Finset.sum_const, LeadingAverages.card_fiber,
    nsmul_eq_mul, mul_div_cancel_left₀ _ hcount]

omit [CharZero K] in
/-- Means of an actual zero-sum list also sum to zero on the divisor cycle. -/
theorem sum_quotient_means_zero (hgp : g ∣ p) (f : ZMod p → K) (hzero : ∑ x : ZMod p, f x = 0) :
    ∑ i : ZMod g, LeadingAverages.fiberMean hgp f i = 0 := by
  simp only [LeadingAverages.fiberMean, div_eq_mul_inv, ← Finset.sum_mul]
  rw [LeadingAverages.sum_fiberSum, hzero, zero_mul]

omit [NeZero g] [CharZero K] in
/-- Negative reflection of a pitch list gives the corresponding residue reflection of its
actual quotient means, including when the reflection sum is not in the zero fiber. -/
theorem quotient_means_reflect (hgp : g ∣ p) (f : ZMod p → K) (s : ZMod p)
    (reflect : ∀ j, f (s - j) = -f j) (a : ZMod g) :
    LeadingAverages.fiberMean hgp f (reduction hgp s - a) =
      -LeadingAverages.fiberMean hgp f a := by
  have eq : LeadingAverages.fiberSum hgp f (reduction hgp s - a) =
      -LeadingAverages.fiberSum hgp f a := by
    unfold LeadingAverages.fiberSum
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij' (fun x _ ↦ s - x) (fun y _ ↦ s - y) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [LeadingAverages.mem_fiber, map_sub, (LeadingAverages.mem_fiber hgp).mp hx, sub_sub_cancel]
    · intro x hx
      rw [LeadingAverages.mem_fiber, map_sub, (LeadingAverages.mem_fiber hgp).mp hx]
    · intro x _
      exact sub_sub_cancel s x
    · intro y _
      exact sub_sub_cancel s y
    · intro x _
      rw [reflect, neg_neg]
  rw [LeadingAverages.fiberMean, LeadingAverages.fiberMean, eq, neg_div]

end Cycles

end PrivateLiftIndependence
end SkewRestorationTensor
