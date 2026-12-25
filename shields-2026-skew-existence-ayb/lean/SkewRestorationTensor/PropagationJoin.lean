/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/PropagationJoin.lean (cited tensor)
import SkewRestorationTensor.CyclicHorizon
import SkewRestorationTensor.CyclicMeasurement
import SkewRestorationTensor.FittedLiftIndependence
import SkewRestorationTensor.PeriodPromotion

/-!
# Propagation of the two measured list families

The signed and ordered descents in `lem:propagation`. The descending invariant records
separate residual products as well as the period of each partner already reached.
-/

open Finset
open scoped BigOperators

namespace SkewRestorationTensor
namespace PropagationJoin

open LeadingAverages PrivateLiftIndependence FittedLiftIndependence ShiftContraction PeriodPromotion

variable {K : Type*} [Field K] [CharZero K] {p g : ℕ} [NeZero p] [NeZero g]

/-- A phase is not a simultaneous grid input and output at this reach. -/
def OffGrid (π : ZMod p →+ ZMod g) (h t j : ZMod p) : Prop :=
  π j ≠ π h ∨ π j ≠ π t

/-- The direct-list regularity at cost `u`, with the input read in pitch coordinates. -/
def ListRegular (hq : g ∣ p) (h : ZMod p) (F : ℕ → ZMod p → K) (u : ℕ) : Prop :=
  ∀ j, OffGrid (reduction hq) h (h - (u : ZMod p)) j → F u (j + g) = F u j

/-- Quotient means for the full family, evaluated on actual pitch fibers. -/
noncomputable def means (hq : g ∣ p) (F : ℕ → ZMod p → K) : ℕ → ZMod g → K :=
  fun u ↦ fiberMean hq (F u)

/-- Differences of actual list entries from their quotient means. -/
noncomputable def remainder (hq : g ∣ p) (F : ℕ → ZMod p → K) (u : ℕ) : ZMod p → K :=
  fiberResidual hq (F u)

private theorem mean_eq_of_period (hq : g ∣ p) (f : ZMod p → K) {j : ZMod p}
    (period : ∀ x, reduction hq x = reduction hq j → f (x + g) = f x) :
    fiberMean hq f (reduction hq j) = f j := by
  have same (x : ZMod p) (hx : x ∈ fiber hq (reduction hq j)) : f x = f j :=
    (eq_on_fiber_of_period hq f period ((mem_fiber hq).mp hx)).trans
      (eq_on_fiber_of_period hq f period rfl).symm
  have hcount : (↑(p / g) : K) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    rw [← card_fiber hq (reduction hq j)]
    exact Nat.ne_of_gt (card_pos.mpr ⟨j, (mem_fiber hq).mpr rfl⟩)
  rw [fiberMean, fiberSum, sum_congr rfl same, sum_const, card_fiber, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hcount]

private theorem remainder_zero_offGrid (hq : g ∣ p) {h : ZMod p} {F : ℕ → ZMod p → K}
    {u : ℕ} (regular : ListRegular hq h F u) {j : ZMod p}
    (off : OffGrid (reduction hq) h (h - (u : ZMod p)) j) : remainder hq F u j = 0 := by
  unfold remainder fiberResidual
  rw [mean_eq_of_period hq _ (j := j) (fun x hx ↦ regular x (by
    unfold OffGrid at off ⊢
    rwa [hx])), sub_self]

private theorem remainder_grid_cost (hq : g ∣ p) {h : ZMod p} {F : ℕ → ZMod p → K}
    {u : ℕ} (regular : ListRegular hq h F u) {j : ZMod p}
    (active : remainder hq F u j ≠ 0) : reduction hq (u : ZMod p) = 0 := by
  have hi : reduction hq j = reduction hq h := by
    by_contra he
    exact active (remainder_zero_offGrid hq regular (Or.inl he))
  have ht : reduction hq j = reduction hq (h - (u : ZMod p)) := by
    by_contra he
    exact active (remainder_zero_offGrid hq regular (Or.inr he))
  rw [map_sub, hi, eq_comm, sub_eq_self] at ht
  exact ht

omit [CharZero K] [NeZero g] in
private theorem regular_of_decomposition (hq : g ∣ p) {h : ZMod p}
    {F : ℕ → ZMod p → K} (lead : Decomposition hq (F 0) h) : ListRegular hq h F 0 := by
  intro j off
  have hj : reduction hq j ≠ reduction hq h := by
    simpa only [OffGrid, Nat.cast_zero, sub_zero, or_self] using off
  have hx : reduction hq (j - h) ≠ 0 := by rw [map_sub, sub_ne_zero]; exact hj
  have heq : reduction hq (j + g - h) = reduction hq (j - h) := by
    simp only [map_sub, map_add, reduction_natCast, ZMod.natCast_self, add_zero]
  have hx' : reduction hq (j + g - h) ≠ 0 := heq ▸ hx
  have e := lead.reconstruct (j - h)
  have e' := lead.reconstruct (j + g - h)
  rw [show h + (j - h) = j by abel,
    not_not.mp (mt (lead.support_zero_fiber (j - h)) hx), add_zero] at e
  rw [show h + (j + g - h) = j + g by abel,
    not_not.mp (mt (lead.support_zero_fiber (j + g - h)) hx'), add_zero, heq] at e'
  exact e'.trans e.symm

/-- The measured products at a total cost, where the higher partner has the lower cost
`n-u`. The leading partner at cost zero in the signed family can be included for free. -/
def ProductsAt (hq : g ∣ p) (F Y : ℕ → ZMod p → K) (h b : ZMod p) (n : ℕ) : Prop :=
  ∀ u ≤ n, ∀ i j, reduction hq i = reduction hq h →
    OffGrid (reduction hq) h (b - (n : ZMod p)) j → remainder hq F u i *
      (Y (n - u) j - Y (n - u) (j + residualShift h i u)) = 0

omit [CharZero K] [NeZero g] in
private theorem earlier_of_products (hq : g ∣ p) {D : MeanData (ZMod p) (ZMod g) K}
    {F Y : ℕ → ZMod p → K} {h b : ZMod p} {n : ℕ}
    (hD : ∀ u, D.direct u = F u) (hμ : ∀ u, D.mean u = means hq F u)
    (hY : ∀ u, D.partner u = Y (n - u)) (hcount : D.count ≤ n + 1)
    (gridCost : GridCosts D (reduction hq))
    (previous : ∀ m < n, ProductsAt hq F Y h b m) {r : ZMod g}
    (off : r ≠ reduction hq h ∨ r ≠ reduction hq (b - (n : ZMod p))) :
    EarlierActiveOn D (reduction hq) h r := by
  intro i hi u v huv hv hvGrid active j hj
  have hu : u < D.count := huv.trans hv
  have huGrid := gridCost u hu i active
  have hV : v ≤ n := by omega
  let m := n - v + u
  have hm : m < n := by omega
  have hmU : u ≤ m := by omega
  have hmY : m - u = n - v := by omega
  have hclass : reduction hq (b - (m : ZMod p)) = reduction hq (b - (n : ZMod p)) := by
    simp only [m, Nat.cast_add, Nat.cast_sub hV, map_sub, map_add, huGrid, hvGrid, sub_zero,
      add_zero]
  have hmOff : OffGrid (reduction hq) h (b - (m : ZMod p)) j := by
    unfold OffGrid
    rw [hj, hclass]
    exact off
  have e := previous m hm u hmU i j hi hmOff
  rw [hmY] at e
  rw [hY]
  apply (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left ?_)).symm
  simpa only [FittedLiftIndependence.residual, hD, hμ, means, remainder, fiberResidual] using active

omit [CharZero K] [NeZero g] in
private theorem old_periods_of_previous (hq : g ∣ p) {D : MeanData (ZMod p) (ZMod g) K}
    {Y : ℕ → ZMod p → K} {h b : ZMod p} {n d : ℕ}
    (hY : ∀ u, D.partner u = Y (n - u)) (hcount : D.count ≤ n + 1)
    (hd : leadingDivisor D (reduction hq) h = d)
    (previous : ∀ m < n, ∀ j, OffGrid (reduction hq) h (b - (m : ZMod p)) j →
      Y m (j + d) = Y m j)
    (off : reduction hq (b - (n : ZMod p)) ≠ reduction hq h) :
    HigherGridPeriods D (reduction hq) h := by
  intro u hu hu₀ huGrid j hj
  have hu' : u ≤ n := by omega
  rw [hd, hY]
  apply previous _ (by omega)
  right
  simpa only [hj, Nat.cast_sub hu', map_sub, huGrid, sub_zero] using off.symm

omit [Field K] [CharZero K] in
private theorem least_period_of_descent (hq : g ∣ p) (f : ZMod p → K)
    (period : PitchPeriod f g) (least : ∀ m, PitchPeriod f m → g ∣ m) :
    ∀ m, PitchPeriod (periodicDescent (q := g) f) m → g ∣ m := by
  intro m hm
  apply least m
  intro j
  rw [← periodicDescent_apply hq period (j + (m : ZMod p)),
    ← periodicDescent_apply hq period j, map_add, reduction_natCast, hm]

omit [CharZero K] [NeZero p] in
private theorem fresh_regular (hq : g ∣ p) [IsFormallyReal K]
    (D : MeanData (ZMod p) (ZMod g) K) (w h b : ZMod p) (n : ℕ)
    (anchor : reduction hq w = reduction hq h)
    (reflectβ : ∀ x, D.beta (reduction hq (w + b) - x) = -D.beta x)
    (reflectX : ∀ x, D.fresh (w + h - (n : ZMod p) - x) = -D.fresh x)
    (reflectμ : ∀ u < D.count, ∀ x,
      D.mean u (reduction hq (w + h - (u : ZMod p)) - x) = -D.mean u x)
    (least : ∀ m, PitchPeriod D.beta m → g ∣ m)
    (kernel : ∀ u < D.count, cyclicConvolution D.beta (D.mean u) = 0)
    (combine : ∀ j j', reduction hq j = reduction hq j' → ∀ r s,
      r + reduction hq j + s = reduction hq (w + h + b - (n : ZMod p)) →
      combination D j r s = combination D j' r s) :
    ∀ j, OffGrid (reduction hq) h (h - (n : ZMod p)) j → D.fresh (j + g) = D.fresh j := by
  let π := reduction hq
  let t := π (w + h + b - (n : ZMod p))
  have lift (j j' : ZMod p) (he : π j = π j') (off : π j ≠ π (h - (n : ZMod p))) :
      D.fresh j' = D.fresh j := by
    let δ := π j - π (h - (n : ZMod p))
    let v (u : ℕ) := π (w + h - (u : ZMod p)) - (t - π j)
    have hδ : δ ≠ 0 := sub_ne_zero.mpr off
    refine fresh_coefficients_eq_off_exceptional (range D.count) D.beta D.mean
      (fun u ↦ D.partner u j' - D.partner u j) (fun _ ↦ 0) v
      (π (w + b)) δ (D.fresh j) (D.fresh j') reflectβ least hδ
      (fun u hu ↦ kernel u (mem_range.mp hu)) ?_
    intro y
    let k := t - y - π j
    have hs : y + π j + k = t := by dsimp [k]; abel
    have e := combine j j' he y k hs
    have reflB : D.beta k = -D.beta (y + δ) := by
      rw [← show π (w + b) - (y + δ) = k by
        simp only [δ, k, t, map_add, map_sub]; abel, reflectβ]
    have reflM (u : ℕ) (hu : u ∈ range D.count) : D.mean u k = -D.mean u (y + v u) := by
      rw [← show π (w + h - (u : ZMod p)) - (y + v u) = k by dsimp [v, k]; abel,
        reflectμ u (mem_range.mp hu) (y + v u)]
    have el : (∑ u ∈ range D.count, (D.partner u j' - D.partner u j) *
        (D.mean u (y + 0) - D.mean u (y + v u))) =
        ∑ u ∈ range D.count, (D.partner u j' * (D.mean u y + D.mean u k) -
          D.partner u j * (D.mean u y + D.mean u k)) := by
      apply sum_congr rfl
      intro u hu
      rw [reflM u hu, add_zero]
      ring
    rw [el, sum_sub_distrib]
    unfold combination at e
    rw [reflB] at e
    linear_combination -e
  intro j off
  have hshift (x : ZMod p) : π (x + g) = π x := by
    simp only [π, map_add, reduction_natCast, ZMod.natCast_self, add_zero]
  by_cases hj : π j = π (h - (n : ZMod p))
  · have hpriv := off.resolve_right (not_not_intro hj)
    let r := w + h - (n : ZMod p) - (j + g)
    have hr : π r ≠ π (h - (n : ZMod p)) := by
      dsimp only [r]
      rw [map_sub, hshift]
      intro he
      apply hpriv
      simp only [map_add, map_sub] at he
      change π w = π h at anchor
      change π j = π h
      linear_combination anchor - he
    have he := lift r (r + g) (hshift r).symm hr
    rw [show r + g = w + h - (n : ZMod p) - j by dsimp [r]; abel, reflectX,
      show r = w + h - (n : ZMod p) - (j + g) from rfl, reflectX] at he
    exact (neg_inj.mp he).symm
  · exact lift j (j + g) (hshift j).symm hj

private theorem mean_combination (hq : g ∣ p) (D : MeanData (ZMod p) (ZMod g) K)
    (j : ZMod p) (r s : ZMod g)
    (constant : ∀ i, reduction hq i = reduction hq j →
      combination D i r s = combination D j r s) :
    combination D j r s =
      fiberMean hq D.fresh (reduction hq j) * (D.beta r + D.beta s) +
      ∑ u ∈ range D.count, fiberMean hq (D.partner u) (reduction hq j) *
        (D.mean u r + D.mean u s) := by
  rw [← mean_eq_of_period hq (fun i ↦ combination D i r s) (j := j) (fun i hi ↦ by
    rw [constant i hi, constant (i + g) (by
      rw [map_add, reduction_natCast, ZMod.natCast_self, add_zero, hi])])]
  simp only [fiberMean, fiberSum, combination, sum_add_distrib, div_eq_mul_inv, add_mul, sum_mul]
  congr 1
  · apply sum_congr rfl
    intro i _
    ring
  · rw [sum_comm]
    exact sum_congr rfl (fun u _ ↦ sum_congr rfl (fun i _ ↦ by ring))

omit [CharZero K] [NeZero p] [NeZero g] in
private theorem cyclic_symm (F G : ℕ → ZMod g → K) (n : ℕ) (i j k : ZMod g) :
    cyclicContraction F G n i j k = cyclicContraction F G n j i k ∧
    cyclicContraction F G n i j k = cyclicContraction F G n j k i := by
  constructor <;> (apply sum_congr rfl; intro u hu; ring)

omit [CharZero K] in
private theorem sum_pair_complement (f : ZMod g → K) (t : ZMod g) :
    (∑ x : ZMod g, f (t - x)) = ∑ x : ZMod g, f x :=
  Equiv.sum_comp (Equiv.subLeft t) f

omit [CharZero K] [NeZero p] in
private theorem cyclic_line_sum (F G : ℕ → ZMod g → K) (n : ℕ) (t s : ZMod g)
    (hF : ∀ u ≤ n, ∑ x : ZMod g, F u x = 0)
    (hG : ∀ u ≤ n, ∑ x : ZMod g, G u x = 0) :
    (∑ i : ZMod g, cyclicContraction F G n i (s - i) (t - s)) =
      2 * ∑ u ∈ range (n + 1), cyclicConvolution (G (n - u)) (F u) s := by
  unfold cyclicContraction
  rw [sum_comm, Finset.mul_sum]
  apply sum_congr rfl
  intro u hu
  have hf := hF u (by simpa using Nat.lt_succ_iff.mp (mem_range.mp hu))
  have hg := hG (n - u) (Nat.sub_le ..)
  let f := F u
  let z := G (n - u)
  have hswap : (∑ i : ZMod g, f (s - i) * z i) =
      ∑ i : ZMod g, f i * z (s - i) := by
    simpa only [sub_sub_cancel] using sum_pair_complement (fun i ↦ f i * z (s - i)) s
  change (∑ i : ZMod g,
    (f i * (z (s - i) + z (t - s)) + f (s - i) * (z (t - s) + z i) +
      f (t - s) * (z i + z (s - i)))) = _
  simp only [mul_add, sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_pair_complement, show ∑ x : ZMod g, f x = 0 from hf,
    show ∑ x : ZMod g, z x = 0 from hg, zero_mul, mul_zero, add_zero, zero_add, hswap]
  have he : cyclicConvolution z f s = ∑ i : ZMod g, f i * z (s - i) := by
    unfold cyclicConvolution
    apply sum_congr rfl
    intro i _
    exact mul_comm ..
  rw [he]
  ring

omit [CharZero K] [NeZero p] in
private theorem cyclic_plane_sum (F G : ℕ → ZMod g → K) (n : ℕ) (t : ZMod g)
    (hF : ∀ u ≤ n, ∑ x : ZMod g, F u x = 0)
    (hG : ∀ u ≤ n, ∑ x : ZMod g, G u x = 0) :
    (∑ a : ZMod g × ZMod g, cyclicContraction F G n a.1 a.2 (t - a.1 - a.2)) = 0 := by
  classical
  let e : (ZMod g × ZMod g) ≃ (ZMod g × ZMod g) :=
    { toFun := fun a ↦ (a.2, a.1 - a.2)
      invFun := fun a ↦ (a.1 + a.2, a.1)
      left_inv := fun a ↦ Prod.ext (by simp) rfl
      right_inv := fun a ↦ Prod.ext rfl (by simp) }
  rw [← Equiv.sum_comp e]
  simp only [e, Equiv.coe_fn_mk, show ∀ s i : ZMod g, t - i - (s - i) = t - s by
    intros; abel, Fintype.sum_prod_type, cyclic_line_sum F G n t _ hF hG, ← Finset.mul_sum]
  rw [sum_comm]
  refine mul_eq_zero.mpr (Or.inr ?_)
  apply sum_eq_zero
  intro u hu
  simp only [cyclicConvolution]
  rw [sum_comm]
  apply sum_eq_zero
  intro x _
  rw [← sum_mul, show (∑ s : ZMod g, G (n - u) (s - x)) = ∑ s : ZMod g, G (n - u) s from
    Equiv.sum_comp (Equiv.subRight x) (G (n - u)), hG _ (Nat.sub_le ..), zero_mul]

omit [NeZero p] in
private theorem cyclic_zero_of_grid_omission (F G : ℕ → ZMod g → K) (n : ℕ) (t a : ZMod g)
    (hF : ∀ u ≤ n, ∑ x : ZMod g, F u x = 0)
    (hG : ∀ u ≤ n, ∑ x : ZMod g, G u x = 0)
    (observed : ∀ i j : ZMod g, t - i - j ≠ a → i ≠ a ∨ j ≠ a →
      cyclicContraction F G n i j (t - i - j) = 0) :
    ∀ i j : ZMod g, cyclicContraction F G n i j (t - i - j) = 0 := by
  classical
  let z := t - a - a
  let E (v : ZMod g × ZMod g) := cyclicContraction F G n v.1 v.2 (t - v.1 - v.2)
  let S : Finset (ZMod g × ZMod g) := {(a, a), (a, z), (z, a)}
  have zero_outside (i j : ZMod g) (notin : (i, j) ∉ S) : E (i, j) = 0 := by
    let k := t - i - j
    have hk : i + j + k = t := by dsimp [k]; abel
    change cyclicContraction F G n i j k = 0
    by_cases kin : k = a
    · by_cases hi : i = a
      · have hj : j = z := by rw [hi, kin] at hk; dsimp [z]; linear_combination hk
        exact False.elim (notin (by simp [S, hi, hj]))
      · by_cases hj : j = a
        · have hz : i = z := by rw [hj, kin] at hk; dsimp [z]; linear_combination hk
          exact False.elim (notin (by simp [S, hj, hz]))
        · rw [(cyclic_symm F G n i j k).2]
          have he : t - j - k = i := by linear_combination -hk
          simpa only [he] using observed j k (he.symm ▸ hi) (Or.inl hj)
    · apply observed i j kin
      by_contra he
      push Not at he
      exact notin (by simp [S, he.1, he.2])
  have hsum : ∑ v ∈ S, E v = 0 := by
    rw [sum_subset (subset_univ S) (fun v _ hv ↦ zero_outside v.1 v.2 hv)]
    exact cyclic_plane_sum F G n t hF hG
  have e₁ : E (a, z) = E (a, a) := by
    change cyclicContraction F G n a z (t - a - z) = cyclicContraction F G n a a z
    rw [show t - a - z = a by dsimp [z]; abel, (cyclic_symm F G n a z a).2,
      (cyclic_symm F G n z a a).2]
  have e₂ : E (z, a) = E (a, a) := by
    change cyclicContraction F G n z a (t - z - a) = cyclicContraction F G n a a z
    rw [show t - z - a = a by dsimp [z]; abel, (cyclic_symm F G n z a a).2]
  have hE : E (a, a) = 0 := by
    by_cases hz : z = a
    · have hS : S = {(a, a)} := by simp [S, hz]
      rw [hS, sum_singleton] at hsum
      exact hsum
    · rw [show ∑ v ∈ S, E v = S.card • E (a, a) by
            rw [← sum_const]; apply sum_congr rfl; simp [S, e₁, e₂]] at hsum
      exact (mul_eq_zero.mp (by rwa [nsmul_eq_mul] at hsum :
        (↑S.card : K) * E (a, a) = 0)).resolve_left
        (Nat.cast_ne_zero.mpr (card_pos.mpr ⟨(a, a), by simp [S]⟩).ne')
  intro i j
  by_cases he : (i, j) ∈ S
  · have hh : E (i, j) = E (a, a) := by
      simp only [S, mem_insert, mem_singleton] at he
      rcases he with he | he | he <;> rw [he] <;> first | rfl | exact e₁ | exact e₂
    exact hh.trans hE
  · exact zero_outside i j he

omit [NeZero p] in
private theorem fresh_convolution_zero [IsFormallyReal K] (F G : ℕ → ZMod g → K) {n : ℕ}
    (t b : ZMod g) (reflect : ∀ x, G 0 (b - x) = -G 0 x)
    (hF : ∀ u ≤ n, ∑ x : ZMod g, F u x = 0)
    (hG : ∀ u ≤ n, ∑ x : ZMod g, G u x = 0)
    (lower : ∀ u < n, cyclicConvolution (G 0) (F u) = 0)
    (zero : ∀ i j : ZMod g, cyclicContraction F G n i j (t - i - j) = 0) :
    cyclicConvolution (G 0) (F n) = 0 := by
  have hline (s : ZMod g) :
      cyclicConvolution (G 0) (F n) s + ∑ u ∈ range n,
        cyclicConvolution (G (n - u)) (F u) s = 0 := by
    have e := cyclic_line_sum F G n t s hF hG
    have ez : ∑ i : ZMod g, cyclicContraction F G n i (s - i) (t - s) = 0 := by
      apply sum_eq_zero
      intro i _
      rw [← show t - i - (s - i) = t - s by abel]
      exact zero _ _
    rw [ez, sum_range_succ, Nat.sub_self] at e
    linear_combination -e / 2
  let tail (s : ZMod g) := ∑ u ∈ range n, cyclicConvolution (G (n - u)) (F u) s
  have tail_kernel : cyclicConvolution (G 0) tail = 0 := by
    funext y
    simp only [tail, cyclicConvolution, mul_sum, Pi.zero_apply]
    rw [sum_comm]
    apply sum_eq_zero
    intro u hu
    rw [show (∑ s : ZMod g, ∑ x : ZMod g, G 0 (y - s) * (G (n - u) (s - x) * F u x)) =
        ∑ s : ZMod g, ∑ x : ZMod g, G 0 (y - s) * (G (n - u) x * F u (s - x)) by
      apply sum_congr rfl
      intro s _
      simp only [← mul_sum]
      exact congrArg (G 0 (y - s) * ·) (by
        simpa only [sub_sub_cancel] using
          (sum_pair_complement (fun x ↦ G (n - u) (s - x) * F u x) s).symm)]
    rw [sum_comm]
    apply sum_eq_zero
    intro x _
    have he := congrFun (translate_convolution_kernel (G 0) (F u) (-x)
      (lower u (mem_range.mp hu))) y
    simp only [cyclicConvolution, ← sub_eq_add_neg, Pi.zero_apply] at he
    simp only [mul_left_comm (G 0 _) (G (n - u) x), ← mul_sum, he, mul_zero]
  have ident : cyclicConvolution (G 0) (F n) + tail = 0 := funext hline
  have he : cyclicConvolution (G 0) (F n) = -tail := eq_neg_of_add_eq_zero_left ident
  have hk : cyclicConvolution (G 0) (cyclicConvolution (G 0) (F n)) = 0 := by
    rw [he, cyclic_convolution_neg, tail_kernel, neg_zero]
  exact convolution_range_inter_kernel (G 0) (F n) _ b reflect rfl hk

private theorem cyclic_mean_identity (hq : g ∣ p)
    {F G : ℕ → ZMod p → K} {w h b : ZMod p} {n x : ℕ} {I : Set (ZMod p)}
    (Fitted : FittedGrid hq
      (cyclicMeasurementData F G (means hq F) (periodicDescent (G 0)) n)
      w h (b - (n : ZMod p)) I x)
    (available : ∀ r : ZMod g, residueLift r ∈ I)
    (leading : PitchPeriod (G 0) g)
    (raw : ∀ i ∈ I, ∀ j : ZMod p,
      cyclicContraction F G n i j (w + h + b - (n : ZMod p) - i - j) = 0)
    (hF : ∀ u ≤ n, ∑ z : ZMod g, means hq F u z = 0)
    (hG : ∀ u ≤ n, ∑ z : ZMod g, means hq G u z = 0) :
    ∀ r s : ZMod g, cyclicContraction (means hq F) (means hq G) n r s
      (reduction hq (w + h + b - (n : ZMod p)) - r - s) = 0 := by
  let π := reduction hq
  let t := w + h + b - (n : ZMod p)
  let D := cyclicMeasurementData F G (means hq F) (periodicDescent (G 0)) n
  let μ := means hq F
  let ν := means hq G
  have htotal : w + h + (b - (n : ZMod p)) = t := by dsimp [t]; abel
  have hβ (z : ZMod g) : ν 0 z = D.beta z := by
    rw [show z = π (residueLift z) by rw [reduction_residueLift],
      show ν 0 (π (residueLift z)) = fiberMean hq (G 0) (π (residueLift z)) from rfl,
      mean_eq_of_period hq (G 0) (fun j _ ↦ leading j)]
    exact (periodicDescent_apply hq leading _).symm
  apply cyclic_zero_of_grid_omission μ ν n (π t) (π h) hF hG
  intro r s hkRes hpriv
  let i : ZMod p := residueLift r
  let j : ZMod p := residueLift s
  let k := t - i - j
  have hi : π i = r := reduction_residueLift hq r
  have hj : π j = s := reduction_residueLift hq s
  have hk : π k = π t - r - s := by dsimp only [k]; rw [map_sub, map_sub, hi, hj]
  have hkPriv : π k ≠ π h := hk ▸ hkRes
  have triple : i + j + k = t := by dsimp [k]; abel
  have tripleR : π i + π j + π k = π t := by rw [← map_add, ← map_add, triple]
  have rawZero : common D π i j k = 0 := by
    rw [common_eq_cyclicContraction π F G (means hq F) _ n
      (fun j ↦ (periodicDescent_apply hq leading j).symm)]
    exact raw i (available r) j
  have residual_zero {i' j' : ZMod p} (triple' : π i' + π j' + π k = π t)
      (private' : π i' ≠ π h ∨ π j' ≠ π h) : residualRow D π h i' j' = 0 := by
    by_cases hg : π i' = π h
    · have out : π j' ≠ π (b - (n : ZMod p)) := by
        intro he
        apply hkPriv
        rw [hg, he, ← htotal, map_add, map_add, Fitted.inputs.anchor] at triple'
        linear_combination triple'
      exact sum_eq_zero (fun u hu ↦ Fitted.two_private_products_zero hg
        ⟨private'.resolve_left (not_not_intro hg), out⟩ u (mem_range.mp hu))
    · exact residualRow_eq_zero_of_private D π Fitted.inputs.reads hg
  have ei := residual_zero tripleR (by rwa [hi, hj])
  have ej := residual_zero (by rw [add_comm (π j) (π i)]; exact tripleR)
    (by rwa [hj, hi, or_comm])
  have ep := common_with_private_third D π (htotal ▸ triple) Fitted.inputs.reads
    Fitted.inputs.freshSign Fitted.inputs.reflect hkPriv
  have pulse_eq : pulsePart D i (π j) (π k) = combination D i (π j) (π k) := by
    unfold pulsePart combination
    rw [show D.sign = -1 from rfl]
    simp only [neg_one_mul, sub_neg_eq_add]
    congr 1
    exact sum_congr rfl (fun u hu ↦ mul_comm ..)
  rw [rawZero, ei, ej, pulse_eq, show D.sign = -1 from rfl] at ep
  simp only [neg_one_mul, sub_neg_eq_add, add_zero] at ep
  have avg (a : ZMod p) (r s : ZMod g) (hs : r + π a + s = π t) :
      combination D a r s = μ n (π a) * (ν 0 r + ν 0 s) +
        ∑ u ∈ range n, ν (n - u) (π a) * (μ u r + μ u s) := by
    rw [mean_combination hq D a r s (fun a' he ↦
      Fitted.combination_eq_of_lifts he (by rw [he, htotal]; exact hs)), hβ, hβ]
    rfl
  rw [avg i (π j) (π k) (by rwa [add_comm (π j) (π i)]),
    avg j (π i) (π k) tripleR,
    avg k (π i) (π j) (by rwa [add_right_comm (π i) (π k)])] at ep
  rw [← hk, ← hi, ← hj]
  unfold cyclicContraction
  rw [sum_range_succ, Nat.sub_self]
  have es : (∑ u ∈ range n,
      (μ u (π i) * (ν (n - u) (π j) + ν (n - u) (π k)) +
        μ u (π j) * (ν (n - u) (π k) + ν (n - u) (π i)) +
        μ u (π k) * (ν (n - u) (π i) + ν (n - u) (π j)))) =
      ∑ u ∈ range n, (ν (n - u) (π i) * (μ u (π j) + μ u (π k)) +
        ν (n - u) (π j) * (μ u (π i) + μ u (π k)) +
        ν (n - u) (π k) * (μ u (π i) + μ u (π j))) := by
    apply sum_congr rfl
    intro u _
    ring
  rw [es, sum_add_distrib, sum_add_distrib]
  linear_combination -ep

private theorem cyclic_full_products (hq : g ∣ p)
    {F G : ℕ → ZMod p → K} {h b : ZMod p} {n : ℕ}
    (β : PitchPeriod (G 0) g) (regular : ListRegular hq h F n)
    (trunc : ∀ u < n, ∀ i j, reduction hq i = reduction hq h →
      OffGrid (reduction hq) h (b - (n : ZMod p)) j → remainder hq F u i *
        (G (n - u) j - G (n - u) (j + residualShift h i u)) = 0) :
    ProductsAt hq F G h b n := by
  intro u hu i j hi off
  by_cases he : u = n
  · subst u
    by_cases active : remainder hq F n i = 0
    · rw [active, zero_mul]
    · have hs : reduction hq (j + residualShift h i n) = reduction hq j := by
        simp only [residualShift, map_add, map_sub, remainder_grid_cost hq regular active,
          hi, sub_self, add_zero]
      rw [Nat.sub_self, ← periodicDescent_apply hq β j,
        ← periodicDescent_apply hq β (j + residualShift h i n), hs, sub_self, mul_zero]
  · exact trunc u (lt_of_le_of_ne hu he) i j hi off

/-- The signed descent produces regularity, convolution zero, and the full partner
induction invariant. Only the cyclic coefficients, leading orientation, and pulse fits
are supplied; later regularity and later periods are conclusions. -/
theorem signed_descent (hq : g ∣ p) [IsFormallyReal K]
    (F G : ℕ → ZMod p → K) (w h b : ZMod p) (L x : ℕ) (I : Set (ZMod p))
    (reflectF : ∀ u ≤ L, ∀ j, F u (w + h - (u : ZMod p) - j) = -F u j)
    (reflectG : ∀ u ≤ L, ∀ j, G u (w + b - (u : ZMod p) - j) = -G u j)
    (periodβ : PitchPeriod (G 0) g) (least : ∀ m, PitchPeriod (G 0) m → g ∣ m)
    (notPeriodic : ¬ PitchPeriod (F 0) g)
    (leading : CostZeroCyclic (F 0) (G 0) (w + h + b))
    (xActive : remainder hq F 0 (h + (x : ZMod p)) ≠ 0)
    (pulses : ∀ n : ℕ, n < 2 * g → (n : ZMod p) ∈ I)
    (pulses₀ : ∀ n : ℕ, n < p.gcd x → h + (n : ZMod p) ∈ I)
    (pulse_x : h + (x : ZMod p) ∈ I)
    (raw : ∀ n ≤ L, 0 < n → ∀ i ∈ I, ∀ j : ZMod p,
      cyclicContraction F G n i j (w + h + b - (n : ZMod p) - i - j) = 0) :
    let β := periodicDescent (q := g) (G 0)
    let d := leadingDivisor (cyclicMeasurementData F G (means hq F) β 1) (reduction hq) h
    ∀ n ≤ L, ListRegular hq h F n ∧ cyclicConvolution β (means hq F n) = 0 ∧
      ProductsAt hq F G h b n ∧
      ∀ j, OffGrid (reduction hq) h (b - (n : ZMod p)) j → G n (j + d) = G n j := by
  let π := reduction hq
  let β := periodicDescent (q := g) (G 0)
  let d := leadingDivisor (cyclicMeasurementData F G (means hq F) β 1) π h
  dsimp only
  have rf₀ : ∀ j, F 0 (w + h - j) = -F 0 j := by
    simpa only [Nat.cast_zero, sub_zero] using reflectF 0 (Nat.zero_le L)
  have rg₀ : ∀ j, G 0 (w + b - j) = -G 0 j := by
    simpa only [Nat.cast_zero, sub_zero] using reflectG 0 (Nat.zero_le L)
  have anchor : π w = π h :=
    leading_anchor_cast hq (F 0) (G 0) w h b periodβ least rg₀ rf₀ leading notPeriodic
  have conf (j : ZMod p) (moving : F 0 (j + g) ≠ F 0 j) : π j = π h :=
    leading_exceptional_cast hq (F 0) (G 0) w h b periodβ least rg₀ leading j moving
  have decomp := leading_decomposition hq (F 0) w h rf₀ anchor conf notPeriodic
  have reg₀ := regular_of_decomposition hq decomp
  have hsF (u : ℕ) (hu : u ≤ L) : ∑ r : ZMod g, means hq F u r = 0 :=
    sum_quotient_means_zero hq _ (sum_eq_zero_of_negative_reflection _ _ (reflectF u hu))
  have hsG (u : ℕ) (hu : u ≤ L) : ∑ r : ZMod g, means hq G u r = 0 :=
    sum_quotient_means_zero hq _ (sum_eq_zero_of_negative_reflection _ _ (reflectG u hu))
  have full := cost_zero_convolution_vanish (F 0) (G 0) _
    (sum_eq_zero_of_negative_reflection _ _ rf₀)
    (sum_eq_zero_of_negative_reflection _ _ rg₀) leading
  have conv₀ : cyclicConvolution β (means hq F 0) = 0 := by
    have hcenter : centered (F 0) 0 = F 0 := funext fun j ↦ by simp [centered]
    simpa only [hcenter, β, means] using leading_mean_convolution_zero hq 0 periodβ full
  have reflectβ (r : ZMod g) : β (π (w + b) - r) = -β r := by
    obtain ⟨z, rfl⟩ := reduction_surjective hq r
    dsimp only [β, π]
    rw [← map_sub, periodicDescent_apply hq periodβ, rg₀, periodicDescent_apply hq periodβ]
  have hb := sum_eq_zero_of_negative_reflection β _ reflectβ
  have gridD : g ∣ d := grid_dvd_leadingDivisor (by decide : 0 < 1)
    (privateReads_of_quotient_means hq _ (π h) (fun _ _ ↦ rfl) (fun u hu j hj ↦ by
      change u < 1 at hu
      have he : u = 0 := by omega
      exact he.symm ▸ reg₀ j (Or.inl hj)))
  have gridX : g ∣ x := by
    have h0 : π (x : ZMod p) = 0 := by
      by_contra hn
      apply xActive
      apply remainder_zero_offGrid hq reg₀
      left
      change π (h + (x : ZMod p)) ≠ π h
      rw [map_add]
      exact fun he ↦ hn (add_left_cancel (he.trans (add_zero _).symm))
    exact (ZMod.natCast_eq_zero_iff x g).mp ((reduction_natCast hq x).symm.trans h0)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases n₀ : n = 0
    · subst n
      refine ⟨reg₀, conv₀, ?_, fun j _ ↦ ?_⟩
      · intro u hu i j hi _
        have hu₀ : u = 0 := by omega
        subst u
        have e : π (j + residualShift h i 0) = π j := by
          change π i = π h at hi
          simp only [residualShift, Nat.cast_zero, add_zero, map_add, map_sub, hi, sub_self]
        rw [← periodicDescent_apply hq periodβ j,
          ← periodicDescent_apply hq periodβ (j + residualShift h i 0), e, sub_self, mul_zero]
      · rw [← periodicDescent_apply hq periodβ (j + (d : ZMod p)),
          ← periodicDescent_apply hq periodβ j, map_add, reduction_natCast,
          (ZMod.natCast_eq_zero_iff d g).mpr gridD, add_zero]
    · let D := cyclicMeasurementData F G (means hq F) β n
      let T := b - (n : ZMod p)
      have ht : w + h + T = w + h + b - (n : ZMod p) := by dsimp [T]; abel
      have n_pos : 0 < n := Nat.pos_of_ne_zero n₀
      have old (u : ℕ) (hu : u < n) := ih u hu (hu.le.trans hn)
      have reads : PrivateReads D π (π h) := privateReads_of_quotient_means hq D _
        (fun _ _ ↦ rfl) (fun u hu j hj ↦ (old u hu).1 j (Or.inl hj))
      have grid : GridCosts D π := fun u hu i active ↦
        remainder_grid_cost hq (old u hu).1 active
      have measured : Measured π (π h) (w + h + T) I (common D π) := by
        rw [ht]
        intro i hi j j' _ _
        simp only [D, common_eq_cyclicContraction π F G (means hq F) β n
          (fun j ↦ (periodicDescent_apply hq periodβ j).symm), raw n hn n_pos i hi]
      have fresh : FreshSign D := fun i ↦ neg_one_mul (F n i)
      have hm : ∀ u < D.count, ∑ r : ZMod g, D.mean u r = 0 := fun u hu ↦
        hsF u (Nat.le_trans (Nat.le_of_lt hu) hn)
      have reflect : ∀ u < D.count, ∀ j,
          D.partner u (w + T + (u : ZMod p) - j) = D.sign * D.partner u j := by
        intro u hu j
        change u < n at hu
        change G (n - u) _ = (-1 : K) * G (n - u) j
        rw [neg_one_mul, ← reflectG (n - u) ((Nat.sub_le ..).trans hn) j]
        congr 2
        rw [Nat.cast_sub hu.le]
        dsimp [T]
        abel
      have earlier {r : ZMod g} (off : r ≠ π h ∨ r ≠ π T) : EarlierActiveOn D π h r :=
        earlier_of_products hq (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
          (Nat.le_succ n) grid (fun u hu ↦ (old u hu).2.2.1) off
      let fit : FittedGrid hq D w h T I x :=
        ⟨⟨anchor, reads, fresh, reflect, measured,
            first_family_lift_independence hq D _ _ I pulses reads fresh measured hb hm,
            grid, hb, hm⟩, n_pos, gridX, xActive, pulse_x, pulses₀,
          fun _ hi hj ↦ earlier (Or.inl hi)⟩
      have products (u : ℕ) (hu : u < n) (i j : ZMod p) (hi : π i = π h)
          (off : OffGrid π h T j) :
          remainder hq F u i * (G (n - u) j - G (n - u) (j + residualShift h i u)) = 0 :=
        fit.products_zero_outside_simultaneous (fun he ↦ earlier (Or.inr he.symm))
          (old_periods_of_previous hq (fun _ ↦ rfl) (Nat.le_succ n) rfl
            (fun u hu ↦ (old u hu).2.2.2)) (by change (-1 : K) * -1 = 1; ring) hi off u hu
      have regular : ListRegular hq h F n := fresh_regular hq D w h b n anchor reflectβ
        (reflectF n hn) (fun u hu ↦ quotient_means_reflect hq (F u) _
          (reflectF u (Nat.le_trans (Nat.le_of_lt hu) hn)))
        (least_period_of_descent hq (G 0) periodβ least)
        (fun u hu ↦ (old u hu).2.1)
        (fun j j' he r s hs ↦ fit.combination_eq_of_lifts he (ht.symm ▸ hs))
      have identity := cyclic_mean_identity hq fit (fun r ↦ pulses r.val (by
        have hr := r.val_lt
        omega)) periodβ (raw n hn n_pos) (fun u hu ↦ hsF u (hu.trans hn))
          (fun u hu ↦ hsG u (hu.trans hn))
      have betaMeans : means hq G 0 = β := by
        funext z
        obtain ⟨j, rfl⟩ := reduction_surjective hq z
        exact (mean_eq_of_period hq (G 0) (fun i _ ↦ periodβ i)).trans
          (periodicDescent_apply hq periodβ j).symm
      refine ⟨regular, ?_, cyclic_full_products hq periodβ regular products, fun j off ↦ ?_⟩
      · have e := fresh_convolution_zero (means hq F) (means hq G) (π (w + h + b - n))
          (π (w + b)) (by rw [betaMeans]; exact reflectβ) (fun u hu ↦ hsF u (hu.trans hn))
          (fun u hu ↦ hsG u (hu.trans hn)) (fun u hu ↦ by rw [betaMeans]; exact (old u hu).2.1)
          identity
        rwa [betaMeans] at e
      · have e := fit.fitted_partner_period (fun he ↦ earlier (Or.inr he.symm))
          (old_periods_of_previous hq (fun _ ↦ rfl) (Nat.le_succ n) rfl
            (fun u hu ↦ (old u hu).2.2.2)) (by change (-1 : K) * -1 = 1; ring) off
        change G (n - 0) (j + (d : ZMod p)) = G (n - 0) j at e
        rwa [Nat.sub_zero] at e

/-- In the ordered family there is no fresh term, and the last direct cost is included. -/
noncomputable def orderedData (hq : g ∣ p) (F Y : ℕ → ZMod p → K) (ε : K)
    (n : ℕ) : MeanData (ZMod p) (ZMod g) K where
  fresh := 0
  beta := 0
  direct := F
  mean := means hq F
  partner := fun u ↦ Y (n - u)
  count := n + 1
  sign := ε

/-- The period needed at all descents is the divisor generated by the leading residual.
It does not depend on the partner lists, their signs, or the cost cutoff. -/
noncomputable def residualDivisor (hq : g ∣ p) (F : ℕ → ZMod p → K) (h : ZMod p) : ℕ :=
  leadingDivisor (orderedData hq F F 1 0) (reduction hq) h

private theorem ordered_descent (hq : g ∣ p)
    (F Y : ℕ → ZMod p → K) (w h b : ZMod p) (M x : ℕ) (I : Set (ZMod p)) (ε : K)
    (sign_sq : ε * ε = 1)
    (regular : ∀ n ≤ M, ListRegular hq h F n)
    (reflectF : ∀ u ≤ M, ∀ j, F u (w + h - (u : ZMod p) - j) = -F u j)
    (reflectY : ∀ u ≤ M, ∀ j, Y u (w + b - (u : ZMod p) - j) = ε * Y u j)
    (anchor : reduction hq w = reduction hq h)
    (xActive : remainder hq F 0 (h + (x : ZMod p)) ≠ 0)
    (dx : residualDivisor hq F h ∣ x)
    (available : ∀ n : ℕ, n < p.gcd x → h + (n : ZMod p) ∈ I)
    (available_x : h + (x : ZMod p) ∈ I)
    (measured : ∀ n ≤ M,
      Measured (reduction hq) (reduction hq h) (w + h + b - (n : ZMod p)) I
        (common (orderedData hq F Y ε n) (reduction hq))) :
    ∀ n ≤ M, ProductsAt hq F Y h b n ∧
      ∀ j, OffGrid (reduction hq) h (b - (n : ZMod p)) j →
        Y n (j + (residualDivisor hq F h : ℕ)) = Y n j := by
  let π := reduction hq
  let d := residualDivisor hq F h
  let a (r : ZMod g) := means hq F 0 (r + π h)
  have refl₀ (r : ZMod g) : means hq F 0 (π (w + h) - r) = - means hq F 0 r :=
    quotient_means_reflect hq (F 0) (w + h) (by
      simpa only [Nat.cast_zero, sub_zero] using reflectF 0 (Nat.zero_le M)) r
  have odd (r : ZMod g) : a (-r) = -a r := by
    change means hq F 0 (-r + π h) = - means hq F 0 (r + π h)
    rw [← refl₀]
    congr 1
    change π w = π h at anchor
    rw [map_add, anchor]
    abel
  have mean₀ (r : ZMod g) : means hq F 0 r = a (r - π h) := by
    unfold a
    rw [sub_add_cancel]
  have hdGrid : g ∣ d := grid_dvd_leadingDivisor (D := orderedData hq F F 1 0)
    (by decide : 0 < 0 + 1) (privateReads_of_quotient_means hq _ (π h)
      (fun _ _ ↦ rfl) (fun u hu j hj ↦ by
        change u < 1 at hu
        have e : u = 0 := by omega
        exact e.symm ▸ regular 0 (Nat.zero_le M) j (Or.inl hj)))
  have gx := dvd_trans hdGrid dx
  have xPhase : π (h + (x : ZMod p)) = π h := by
    simp only [π, map_add, reduction_natCast, (ZMod.natCast_eq_zero_iff x g).mpr gx, add_zero]
  have a₀ : a 0 = 0 := CharZero.eq_neg_self_iff.mp (by simpa only [neg_zero] using odd 0)
  have xHead : F 0 (h + (x : ZMod p)) ≠ 0 := by
    unfold remainder fiberResidual at xActive
    change π (h + (x : ZMod p)) = π h at xPhase
    rw [show reduction hq (h + (x : ZMod p)) = π h from xPhase,
      ← show a 0 = fiberMean hq (F 0) (π h) by simp only [a, zero_add]; rfl,
      a₀, sub_zero] at xActive
    exact xActive
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    let D := orderedData hq F Y ε n
    let T := b - (n : ZMod p)
    have ht : w + h + T = w + h + b - (n : ZMod p) := by dsimp [T]; abel
    have old (u : ℕ) (hu : u < n) := ih u hu (hu.le.trans hn)
    have reads : PrivateReads D π (π h) := privateReads_of_quotient_means hq D _
      (fun _ _ ↦ rfl) (fun u hu j hj ↦ regular u ((Nat.lt_succ_iff.mp hu).trans hn) j (Or.inl hj))
    have grid : GridCosts D π := fun u hu i active ↦
      remainder_grid_cost hq (regular u ((Nat.lt_succ_iff.mp hu).trans hn)) active
    have raw : Measured π (π h) (w + h + T) I (common D π) := ht.symm ▸ measured n hn
    have fresh : FreshSign D := by simp [FreshSign, D, orderedData]
    have hm : ∀ u < D.count, ∑ r : ZMod g, D.mean u r = 0 := fun u hu ↦
      sum_quotient_means_zero hq _ (sum_eq_zero_of_negative_reflection _ _
        (reflectF u ((Nat.lt_succ_iff.mp hu).trans hn)))
    have reflect : ∀ u < D.count, ∀ j,
        D.partner u (w + T + (u : ZMod p) - j) = D.sign * D.partner u j := by
      intro u hu j
      have hnu : u ≤ n := Nat.lt_succ_iff.mp hu
      change Y (n - u) _ = ε * Y (n - u) j
      rw [← reflectY (n - u) ((Nat.sub_le ..).trans hn) j]
      congr 2
      rw [Nat.cast_sub hnu]
      dsimp [T]
      abel
    have earlier {r : ZMod g} (off : r ≠ π h ∨ r ≠ π T) : EarlierActiveOn D π h r :=
      earlier_of_products hq (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
        (le_refl (n + 1)) grid (fun u hu ↦ (old u hu).1) off
    have count : 0 < D.count := Nat.succ_pos n
    have hLift := second_family_lift_independence hq D w h T I a count (fun _ ↦ rfl)
      sign_sq reads mean₀ odd anchor hdGrid dx xHead
      (fun u hu hu₀ j hj ↦ by
        change u < n + 1 at hu
        exact (old (n - u) (by omega)).2 j (Or.inl hj))
      (by simpa only [Nat.cast_zero, add_zero] using reflect 0 count)
      raw available available_x (by simp [D, orderedData]) hm
    let fit : FittedGrid hq D w h T I x :=
      ⟨⟨anchor, reads, fresh, reflect, raw, hLift, grid, by simp [D, orderedData], hm⟩,
        count, gx, xActive, available_x, available, fun _ hi _ ↦ earlier (Or.inl hi)⟩
    have oldP := old_periods_of_previous (D := D) hq (fun _ ↦ rfl) (le_refl (n + 1))
      (show leadingDivisor D π h = d from rfl) (fun u hu ↦ (old u hu).2)
    refine ⟨fun u hu i j hi off ↦ ?_, fun j off ↦ ?_⟩
    · exact fit.products_zero_outside_simultaneous (fun he ↦ earlier (Or.inr he.symm))
        oldP sign_sq hi off u (Nat.lt_succ_iff.mpr hu)
    · have e := fit.fitted_partner_period (fun he ↦ earlier (Or.inr he.symm)) oldP sign_sq off
      change Y (n - 0) (j + (d : ZMod p)) = Y (n - 0) j at e
      rwa [Nat.sub_zero] at e

omit [CharZero K] in
private theorem cost_reflect {N w : ℕ} {Z : Block K N} {h : ℕ} {ε : K}
    (hZ : StripRules Z p w) (hN : N = 2 * p + w) (sign : AntidiagonalSign Z ε)
    {u : ℕ} (fit : ReachFits p w ((h : ℤ) - u)) (j : ZMod p) :
    costList Z p h u ((w : ZMod p) + h - u - j) = ε * costList Z p h u j := by
  simpa only [costList, Int.cast_sub, Int.cast_natCast, add_sub_assoc] using
    reach_reflection hZ hN sign fit.1 fit.2 j

/-- Physical mixed responses at the fitted columns supply the entire signed descent. -/
theorem signed_descent_of_mixedAt (hq : g ∣ p) [IsFormallyReal K]
    {N w h b L x : ℕ} {Z B : Block K N} (I : Set (ZMod p))
    (hZ : StripRules Z p w) (hB : StripRules B p w) (hN : N = 2 * p + w) (hw : w < p)
    (leadZ : ReachBound Z p h) (leadB : ReachBound B p b)
    (signZ : AntidiagonalSign Z (-1)) (signB : AntidiagonalSign B (-1))
    (fitZ : ∀ u ≤ L, ReachFits p w ((h : ℤ) - u))
    (fitB : ∀ u ≤ L, ReachFits p w ((b : ℤ) - u))
    (periodβ : PitchPeriod (costList B p b 0) g)
    (least : ∀ m, PitchPeriod (costList B p b 0) m → g ∣ m)
    (notPeriodic : ¬ PitchPeriod (costList Z p h 0) g)
    (xActive : remainder hq (costList Z p h) 0 ((h : ZMod p) + x) ≠ 0)
    (pulses : ∀ i : ℕ, i < 2 * g → (i : ZMod p) ∈ I)
    (pulses₀ : ∀ i : ℕ, i < p.gcd x → (h : ZMod p) + i ∈ I)
    (pulse_x : (h : ZMod p) + x ∈ I)
    (fit : ∀ i ∈ I, ∀ j : ZMod p, (i.val : ℤ) + j.val - h - b + L ≤ N)
    (mixed₀ : ∀ i j : ℕ, i < p → j < p → MixedAt Z B i j)
    (mixed : ∀ i ∈ I, ∀ j : ZMod p, MixedAt Z B i.val j.val) :
    ∀ n ≤ L, ListRegular hq (h : ZMod p) (costList Z p h) n ∧
      cyclicConvolution (periodicDescent (costList B p b 0)) (means hq (costList Z p h) n) = 0 ∧
      ProductsAt hq (costList Z p h) (costList B p b) (h : ZMod p) (b : ZMod p) n ∧
      ∀ j, OffGrid (reduction hq) (h : ZMod p) ((b : ZMod p) - (n : ZMod p)) j →
        costList B p b n (j + residualDivisor hq (costList Z p h) (h : ZMod p)) =
          costList B p b n j := by
  have hhp : h < p := by have he := (fitZ 0 (Nat.zero_le L)).2; omega
  have hbp : b < p := by have he := (fitB 0 (Nat.zero_le L)).2; omega
  have lead := cost_zero_cyclic_of_mixedAt hZ hB hN hw hhp hbp leadZ leadB signZ signB mixed₀
  have eZ : costList Z p (h : ℤ) 0 = fun j ↦ reach Z p (h : ℤ) j := by
    funext j
    simp [costList]
  have eB : costList B p (b : ℤ) 0 = fun j ↦ reach B p (b : ℤ) j := by
    funext j
    simp [costList]
  apply signed_descent hq (costList Z p h) (costList B p b)
    (w : ZMod p) (h : ZMod p) (b : ZMod p) L x I
    (fun u hu j ↦ by simpa only [neg_one_mul] using cost_reflect hZ hN signZ (fitZ u hu) j)
    (fun u hu j ↦ by simpa only [neg_one_mul] using cost_reflect hB hN signB (fitB u hu) j)
    periodβ least notPeriodic (by rw [eZ, eB]; exact lead)
    xActive pulses pulses₀ pulse_x
  intro n hn _ i hi j
  have hFit := fit i hi j
  have hiN : i.val ≤ N := by have := i.val_lt; omega
  have hjN : j.val ≤ N := by have := j.val_lt; omega
  have he := cyclic_coefficient hZ hB hN hw leadZ leadB signZ signB hiN hjN n
    (by omega) (fun u hu ↦ fitZ u (hu.trans hn)) (fun u hu ↦ fitB u (hu.trans hn)) (mixed i hi j)
  simpa only [thirdPhase, Int.cast_natCast, ZMod.natCast_zmod_val] using he

omit [CharZero K] [NeZero g] in
private theorem ordered_common_eq (hq : g ∣ p) (F Y : ℕ → ZMod p → K)
    (ε : K) (n : ℕ) (i j k : ZMod p) :
    common (orderedData hq F Y ε n) (reduction hq) i j k =
      orderedContraction F Y ε n i j k := by
  simp only [common, orderedData, Pi.zero_apply, zero_add, zero_mul]
  rfl

omit [Field K] [CharZero K] in
private theorem offGrid_read_eq (hq : g ∣ p) {h : ZMod p} {F : ℕ → ZMod p → K} {u : ℕ}
    (regular : ListRegular hq h F u) {j j' : ZMod p} (he : reduction hq j = reduction hq j')
    (off : OffGrid (reduction hq) h (h - (u : ZMod p)) j) : F u j = F u j' := by
  have same (i : ZMod p) (hi : reduction hq i = reduction hq j) : F u (i + g) = F u i := by
    apply regular
    unfold OffGrid at off ⊢
    rwa [hi]
  exact (eq_on_fiber_of_period hq (F u) same rfl).trans
    (eq_on_fiber_of_period hq (F u) same he.symm).symm

/-- The exact single-coefficient readout of the ordered response: for `S` the two terms
are the pulse direction applied to the entry of `Z` and the common scalar times that entry.
For `B` both maps are zero, by `eq:mixed`. No lift identity is a field of this predicate. -/
def OrderedReadout {N : ℕ} (Z Y : Block K N) (p h b M : ℕ)
    (ε : K) (I : Set (ZMod p)) (δ : ℕ → K →+ K) (scalar : ℕ → K) : Prop :=
  ∀ n ≤ M, ∀ i ∈ I, ∀ j : ZMod p,
    let v := reach Z p ((h : ℤ) + b - n - i.val) j
    coeffAt (orderedResponse Z Y ε i.val j.val) ((i.val : ℤ) + j.val - h - b + n) =
      δ i.val v + scalar i.val * v

omit [CharZero K] in
/-- The negative ordered response is zero at every fitted mixed measurement. -/
theorem orderedReadout_of_mixedAt {N h b M : ℕ} {Z Y : Block K N}
    {I : Set (ZMod p)}
    (fit : ∀ i ∈ I, ∀ j : ZMod p, (i.val : ℤ) + j.val - h - b + M ≤ N)
    (mixed : ∀ i ∈ I, ∀ j : ZMod p, MixedAt Z Y i.val j.val) :
    OrderedReadout Z Y p h b M (-1) I 0 0 := by
  intro n hn i hi j
  have hf := fit i hi j
  simpa using orderedResponse_coefficient_zero_of_mixedAt (mixed i hi j)
    (r := (i.val : ℤ) + j.val - h - b + n) (by omega)

/-- At physical columns, the differentiated unturned response produces the positive ordered
readout. `motion` is the coefficient identity for the unturned compensations, before taking
any comparison of lifts. -/
theorem orderedReadout_of_motion {N w h b M : ℕ} {Z S : Block K N}
    {C C' E E' : Polynomial K →ₗ[K] Polynomial K} {I : Set (ZMod p)}
    (hZ : StripRules Z p w) (hN : N = 2 * p + w) (hw : w < p)
    (z : C - E = action Z) (c : C + C' = action S + action S)
    (e : E + E' = action S + action S)
    (fit : ∀ i ∈ I, ∀ j : ZMod p, (i.val : ℤ) + j.val - h - b + M ≤ N)
    (paired : ∀ i ∈ I, ∀ j : ZMod p, ∀ m : ℕ, m ≤ N →
      (responseDifference C C' E E' i.val j.val +
        responseDifference C' C E' E i.val j.val).coeff m = 0)
    (δ : ℕ → K →+ K) (scalar : ℕ → K)
    (motion : ∀ i ∈ I, ∀ j : ZMod p, ∀ n ≤ M,
      let r := (i.val : ℤ) + j.val - h - b + n
      let v := entry Z r j.val
      coeffAt (responseDifference C C' E E' i.val j.val) r = δ i.val v + scalar i.val * v) :
    OrderedReadout Z S p h b M 1 I δ scalar := by
  intro n hn i hi j
  let r := (i.val : ℤ) + j.val - h - b + n
  have fr := fit i hi j
  have hr : r ≤ N := by dsimp [r]; omega
  rw [← midpoint_response_coefficient z c e i.val j.val hr (paired i hi j), motion i hi j n hn]
  suffices entry Z r j.val = reach Z p ((h : ℤ) + b - n - i.val) j by rw [this]
  rw [entry_eq_phase hZ hN hw hr (Int.natCast_nonneg j.val)]
  simp only [phaseEntry, Int.cast_natCast, ZMod.natCast_zmod_val]
  congr 1
  dsimp [r]
  abel

omit [CharZero K] in
private theorem measured_ordered_of_readout (hq : g ∣ p) {N w h b M L : ℕ}
    {Z Y : Block K N} {ε : K} {I : Set (ZMod p)}
    (hZ : StripRules Z p w) (hY : StripRules Y p w) (hN : N = 2 * p + w) (hw : w < p)
    (leadZ : ReachBound Z p h) (leadY : ReachBound Y p b)
    (signZ : AntidiagonalSign Z (-1)) (signY : AntidiagonalSign Y ε) (sign_sq : ε * ε = 1)
    (fitZ : ∀ u ≤ M, ReachFits p w ((h : ℤ) - u))
    (fitY : ∀ u ≤ M, ReachFits p w ((b : ℤ) - u))
    (outFit : ∀ i ∈ I, ∀ j : ZMod p, (i.val : ℤ) + j.val - h - b + M ≤ N)
    (entryFit : ∀ i ∈ I, (i.val : ℤ) + M - b ≤ L)
    (regular : ∀ u ≤ L, ListRegular hq (h : ZMod p) (costList Z p h) u)
    (anchor : reduction hq (w : ZMod p) = reduction hq (h : ZMod p))
    {δ : ℕ → K →+ K} {scalar : ℕ → K} (raw : OrderedReadout Z Y p h b M ε I δ scalar) :
    ∀ n ≤ M,
      Measured (reduction hq) (reduction hq (h : ZMod p))
        ((w : ZMod p) + h + b - n) I
        (common (orderedData hq (costList Z p h) (costList Y p b) ε n) (reduction hq)) := by
  let π := reduction hq
  intro n hn i hi j j' he off
  let t : ZMod p := (w : ZMod p) + h + b - n
  let u : ℤ := (h : ℤ) + b - n - i.val
  have same : reach Z p u j = reach Z p u j' := by
    by_cases hb : (h : ℤ) < u
    · rw [leadZ u hb j, leadZ u hb j']
    · let a := ((h : ℤ) - u).toNat
      have ha : (a : ℤ) = (h : ℤ) - u := Int.toNat_of_nonneg (by omega)
      have haL : a ≤ L := by
        have hI := entryFit i hi
        dsimp [u] at ha
        omega
      have hre : ((h : ℤ) - (a : ℤ)) = u := by omega
      have hphase : (h : ZMod p) - (a : ZMod p) = (u : ZMod p) := by
        simpa only [Int.cast_sub, Int.cast_natCast] using congrArg (fun v : ℤ ↦ (v : ZMod p)) hre
      have hOff : OffGrid π (h : ZMod p) ((h : ZMod p) - (a : ZMod p)) j := by
        unfold OffGrid
        rw [hphase]
        by_contra no
        push Not at no
        rcases no with ⟨hj, htj⟩
        change π j ≠ π (h : ZMod p) ∨ π (t - i - j) ≠ π (h : ZMod p) at off
        have hki : t - i - j = (w : ZMod p) + (u : ZMod p) - j := by
          simp only [t, u, Int.cast_sub, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
          abel
        apply off.elim (fun ne ↦ ne hj)
        intro ne
        apply ne
        rw [hki, map_sub, map_add, ← htj]
        change π (w : ZMod p) = π (h : ZMod p) at anchor
        rw [anchor]
        abel
      have e := offGrid_read_eq hq (regular a haL) he hOff
      simpa only [costList, hre] using e
  have eqAt (z : ZMod p) :
      common (orderedData hq (costList Z p h) (costList Y p b) ε n) π i z (t - i - z) =
        δ i.val (reach Z p u z) + scalar i.val * reach Z p u z := by
    have hf := outFit i hi z
    have hiN : i.val ≤ N := by have := i.val_lt; omega
    have hzN : z.val ≤ N := by have := z.val_lt; omega
    have e := ordered_coefficient hZ hY hN hw leadZ leadY signZ signY sign_sq hiN hzN n
      (by omega) (fun u hu ↦ fitZ u (hu.trans hn)) (fun u hu ↦ fitY u (hu.trans hn))
    rw [raw n hn i hi z] at e
    rw [ordered_common_eq]
    simpa only [t, u, thirdPhase, Int.cast_natCast, ZMod.natCast_zmod_val] using e.symm
  rw [eqAt j, eqAt j', same]

/-- Physical ordered responses produce the fitted period, including the one-ended classes.
The initial regularity is used only for the direct family at the chosen grid. -/
theorem ordered_descent_of_readout (hq : g ∣ p) {N w h b M L x : ℕ}
    {Z Y : Block K N} {ε : K} (I : Set (ZMod p))
    (hZ : StripRules Z p w) (hY : StripRules Y p w) (hN : N = 2 * p + w) (hw : w < p)
    (leadZ : ReachBound Z p h) (leadY : ReachBound Y p b)
    (signZ : AntidiagonalSign Z (-1)) (signY : AntidiagonalSign Y ε) (sign_sq : ε * ε = 1)
    (fitZ : ∀ u ≤ L, ReachFits p w ((h : ℤ) - u))
    (fitY : ∀ u ≤ M, ReachFits p w ((b : ℤ) - u))
    (outFit : ∀ i ∈ I, ∀ j : ZMod p, (i.val : ℤ) + j.val - h - b + M ≤ N)
    (entryFit : ∀ i ∈ I, (i.val : ℤ) + M - b ≤ L)
    (hML : M ≤ L)
    (regular : ∀ u ≤ L, ListRegular hq (h : ZMod p) (costList Z p h) u)
    (anchor : reduction hq (w : ZMod p) = reduction hq (h : ZMod p))
    (active : remainder hq (costList Z p h) 0 ((h : ZMod p) + x) ≠ 0)
    (dx : residualDivisor hq (costList Z p h) (h : ZMod p) ∣ x)
    (available : ∀ n : ℕ, n < p.gcd x → (h : ZMod p) + (n : ZMod p) ∈ I)
    (available_x : (h : ZMod p) + (x : ZMod p) ∈ I)
    {δ : ℕ → K →+ K} {scalar : ℕ → K} (raw : OrderedReadout Z Y p h b M ε I δ scalar) :
    ∀ n ≤ M, ProductsAt hq (costList Z p h) (costList Y p b) (h : ZMod p) (b : ZMod p) n ∧
      ∀ j, OffGrid (reduction hq) (h : ZMod p) ((b : ZMod p) - (n : ZMod p)) j →
        costList Y p b n
          (j + residualDivisor hq (costList Z p h) (h : ZMod p)) = costList Y p b n j :=
  ordered_descent hq (costList Z p h) (costList Y p b) (w : ZMod p) (h : ZMod p) (b : ZMod p)
    M x I ε sign_sq (fun u hu ↦ regular u (hu.trans hML))
    (fun u hu j ↦ by
      simpa only [neg_one_mul] using cost_reflect hZ hN signZ (fitZ u (hu.trans hML)) j)
    (fun u hu ↦ cost_reflect hY hN signY (fitY u hu)) anchor active dx available available_x
    (measured_ordered_of_readout hq hZ hY hN hw leadZ leadY signZ signY sign_sq
      (fun u hu ↦ fitZ u (hu.trans hML)) fitY outFit entryFit regular anchor raw)

section RefineGrid

variable {q : ℕ} [NeZero q]

omit [NeZero q] [NeZero g] in
private theorem reduction_comp (hqp : q ∣ p) (hgp : g ∣ p) (hqg : q ∣ g) (j : ZMod p) :
    reduction hqg (reduction hgp j) = reduction hqp j := by
  rw [← ZMod.natCast_zmod_val j, reduction_natCast, reduction_natCast, reduction_natCast]

omit [CharZero K] [NeZero q] [NeZero g] in
private theorem active_remainder_refines (hqp : q ∣ p) (hgp : g ∣ p)
    {F : ℕ → ZMod p → K} {h j : ZMod p} (hgd : g ∣ residualDivisor hqp F h)
    (active : remainder hqp F 0 j ≠ 0) : reduction hgp j = reduction hgp h := by
  have hs : j - h ∈ leadingSupport (orderedData hqp F F 1 0) (reduction hqp) h := by
    classical
    unfold leadingSupport
    simp only [mem_filter, mem_univ, true_and, show h + (j - h) = j by abel]
    exact active
  have he := dvd_trans hgd (leadingDivisor_dvd_shift hs)
  have e := (reduction_eq_zero_iff hgp (j - h)).mpr he
  rwa [map_sub, sub_eq_zero] at e

omit [CharZero K] [NeZero q] in
/-- Reflection preserves active residuals. Since they lie in one fiber modulo the generated
divisor, the input and output grid anchors agree modulo that divisor. -/
theorem residualDivisor_anchor {F : ℕ → ZMod p → K} {w h : ℕ} (hqp : q ∣ p)
    (reflect : ∀ j, F 0 ((w : ZMod p) + h - j) = -F 0 j)
    {j : ZMod p} (active : remainder hqp F 0 j ≠ 0) :
    (residualDivisor hqp F (h : ZMod p) : ℤ) ∣ (w : ℤ) - h := by
  let d := residualDivisor hqp F (h : ZMod p)
  have hd : d ∣ p := Nat.gcd_dvd_left _ _
  let _ : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd (NeZero.pos p)).ne'⟩
  have act' : remainder hqp F 0 ((w : ZMod p) + h - j) ≠ 0 := by
    unfold remainder fiberResidual
    rw [reflect, map_sub, quotient_means_reflect hqp (F 0) _ reflect, neg_sub_neg]
    exact sub_ne_zero.mpr (sub_ne_zero.mp active).symm
  have he := active_remainder_refines hqp hd (dvd_refl d) active
  have he' := active_remainder_refines hqp hd (dvd_refl d) act'
  rw [map_sub, map_add, he, add_sub_cancel_right] at he'
  simp only [reduction_natCast] at he'
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (by simpa only [Int.cast_sub, Int.cast_natCast, sub_eq_zero] using he')

private theorem leading_remainder_refines (hqp : q ∣ p) (hgp : g ∣ p) (hqg : q ∣ g)
    {F : ℕ → ZMod p → K} {h : ZMod p} (hgd : g ∣ residualDivisor hqp F h) :
    remainder hgp F 0 = remainder hqp F 0 := by
  let R := remainder hqp F 0
  let A (j : ZMod p) := means hqp F 0 (reduction hqp j)
  have split (j : ZMod p) : F 0 j = A j + R j := by
    change F 0 j = A j + (F 0 j - A j)
    ring
  have sum_R (r : ZMod g) : fiberSum hgp R r = 0 := by
    by_cases hr : r = reduction hgp h
    · subst r
      have sub : fiber hgp (reduction hgp h) ⊆ fiber hqp (reduction hqp h) := by
        intro j hj
        rw [mem_fiber] at hj ⊢
        rw [← reduction_comp hqp hgp hqg j, ← reduction_comp hqp hgp hqg h, hj]
      unfold fiberSum
      rw [sum_subset sub]
      · exact fiberResidual_fiberSum hqp (F 0) (reduction hqp h)
      · intro j _ hj
        by_contra he
        exact hj ((mem_fiber hgp).mpr (active_remainder_refines hqp hgp hgd he))
    · apply sum_eq_zero
      intro j hj
      by_contra he
      exact hr (((mem_fiber hgp).mp hj).symm.trans (active_remainder_refines hqp hgp hgd he))
  funext j
  have hm : fiberMean hgp (F 0) (reduction hgp j) = A j := by
    have e : fiberSum hgp (F 0) (reduction hgp j) =
        fiberSum hgp A (reduction hgp j) + fiberSum hgp R (reduction hgp j) := by
      simp only [fiberSum, ← sum_add_distrib]
      exact sum_congr rfl (fun z _ ↦ split z)
    have constant (i : ZMod p) : A (i + g) = A i := by
      have hr : reduction hgp (i + g) = reduction hgp i := by
        simp only [map_add, reduction_natCast, ZMod.natCast_self, add_zero]
      simp only [A, ← reduction_comp hqp hgp hqg, hr]
    unfold fiberMean
    rw [e, sum_R, add_zero]
    exact mean_eq_of_period hgp A (fun i _ ↦ constant i)
  change F 0 j - fiberMean hgp (F 0) (reduction hgp j) = F 0 j - A j
  rw [hm]

private theorem residualDivisor_refines (hqp : q ∣ p) (hgp : g ∣ p) (hqg : q ∣ g)
    {F : ℕ → ZMod p → K} {h : ZMod p} (hgd : g ∣ residualDivisor hqp F h) :
    residualDivisor hgp F h = residualDivisor hqp F h := by
  have he := leading_remainder_refines hqp hgp hqg hgd
  unfold residualDivisor leadingDivisor
  congr 2
  unfold leadingSupport
  classical
  apply filter_congr
  intro j _
  change (remainder hgp F 0 (h + j) ≠ 0) ↔ (remainder hqp F 0 (h + j) ≠ 0)
  rw [he]

end RefineGrid

section StripJoin

variable {q : ℕ} [NeZero q]

/-- Equality of a signed-depth coefficient with the corresponding first-period physical read. -/
def ReadsThrough {N : ℕ} (p : ℕ) (D : ℤ) (A : Strip K) (M : Block K N) : Prop :=
  ∀ v ≤ D, ∀ y : ℤ, depthEntry p A v y = reach M p (-v) ((y - v : ℤ) : ZMod p)

omit [Field K] [CharZero K] [NeZero p] [NeZero g] in
private theorem reduction_intCast (hgp : g ∣ p) (z : ℤ) :
    reduction hgp (z : ZMod p) = (z : ZMod g) :=
  map_intCast (ZMod.castHom hgp (ZMod g)) z

omit [Field K] [CharZero K] [NeZero p] [NeZero g] in
private theorem phase_offGrid (hgp : g ∣ p) (h a : ℕ) (y : ℤ) :
    OffGrid (reduction hgp) (h : ZMod p) ((h : ZMod p) - (a : ZMod p))
      ((y - ((a : ℤ) - h) : ℤ) : ZMod p) ↔
      (¬ (g : ℤ) ∣ y) ∨ (¬ (g : ℤ) ∣ y - (a : ℤ)) := by
  let π := reduction hgp
  have outGrid : π ((y - ((a : ℤ) - h) : ℤ) : ZMod p) = π ((h : ZMod p) - (a : ZMod p)) ↔
      (g : ℤ) ∣ y := by
    simp only [π, reduction_intCast, map_sub, reduction_natCast, Int.cast_sub, Int.cast_natCast]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor <;> intro he <;> linear_combination he
  have inGrid : π ((y - ((a : ℤ) - h) : ℤ) : ZMod p) = π (h : ZMod p) ↔
      (g : ℤ) ∣ y - (a : ℤ) := by
    rw [show y - ((a : ℤ) - h) = y - a + h by abel]
    simp only [π, Int.cast_add, Int.cast_natCast, map_add, reduction_natCast]
    have hzero : (reduction hgp) ((y - (a : ℤ) : ℤ) : ZMod p) = 0 ↔ (g : ℤ) ∣ y - (a : ℤ) := by
      rw [reduction_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [← hzero]
    constructor <;> intro he <;> linear_combination he
  change (¬ _ = π (h : ZMod p)) ∨ (¬ _ = π ((h : ZMod p) - (a : ZMod p))) ↔ _
  rw [inGrid, outGrid, or_comm]

omit [CharZero K] [NeZero g] in
/-- The phase regularity of the direct lists is exactly `RegularThrough` on the fitted
bilateral strip. The excluded phase is characterized by the two divisibility tests. -/
theorem regularThrough_iff_list (hgp : g ∣ p) {N h L : ℕ} {A : Strip K} {Z : Block K N}
    (read : ReadsThrough p ((L : ℤ) - h) A Z) :
    RegularThrough p h L g A ↔ ∀ a ≤ L, ListRegular hgp (h : ZMod p) (costList Z p h) a := by
  constructor
  · intro reg a ha j off
    let v := (a : ℤ) - h
    let y := (j.val : ℤ) + v
    have hy : ((y - v : ℤ) : ZMod p) = j := by simp [y]
    have hy' : ((y + g - v : ℤ) : ZMod p) = j + g := by
      rw [show y + g - v = y - v + g by abel, Int.cast_add, hy, Int.cast_natCast]
    have hoff := (phase_offGrid hgp h a y).mp (hy.symm ▸ off)
    have e := reg a ha y hoff
    rw [read v (by dsimp [v]; omega), read v (by dsimp [v]; omega), hy', hy,
      show -v = (h : ℤ) - a by dsimp [v]; abel] at e
    exact e
  · intro reg a ha y off
    let v := (a : ℤ) - h
    have e := reg a ha ((y - v : ℤ) : ZMod p) ((phase_offGrid hgp h a y).mpr off)
    have hy' : ((y + g - v : ℤ) : ZMod p) = ((y - v : ℤ) : ZMod p) + g := by
      rw [show y + g - v = y - v + g by abel, Int.cast_add, Int.cast_natCast]
    rw [read v (by dsimp [v]; omega), read v (by dsimp [v]; omega), hy',
      show -v = (h : ℤ) - a by dsimp [v]; abel]
    exact e

omit [CharZero K] [NeZero p] [NeZero g] in
private theorem strip_period_of_lists (hgp : g ∣ p) {N h b M d : ℕ} {D : ℤ}
    {A : Strip K} {Y : Block K N} (read : ReadsThrough p D A Y)
    (hFit : (b : ℤ) + D ≤ M) (lead : ReachBound Y p b)
    (period : ∀ n ≤ M, ∀ j, OffGrid (reduction hgp) (h : ZMod p) ((b : ZMod p) - (n : ZMod p)) j →
      costList Y p b n (j + (d : ZMod p)) = costList Y p b n j) :
    PrivatePeriodThrough p g d D A := by
  intro v hv y hy
  have shift : ((y + d - v : ℤ) : ZMod p) = ((y - v : ℤ) : ZMod p) + d := by
    rw [show y + d - v = y - v + d by abel, Int.cast_add, Int.cast_natCast]
  rw [read v hv, read v hv, shift]
  by_cases ht : (b : ℤ) < -v
  · rw [lead _ ht, lead _ ht]
  · let n := ((b : ℤ) + v).toNat
    have hn : (n : ℤ) = (b : ℤ) + v := Int.toNat_of_nonneg (by omega)
    have hnM : n ≤ M := by omega
    have hreach : (b : ℤ) - (n : ℤ) = -v := by omega
    have hcast : (b : ZMod p) - (n : ZMod p) = ((-v : ℤ) : ZMod p) := by
      simpa only [Int.cast_sub, Int.cast_natCast] using congrArg (fun t : ℤ ↦ (t : ZMod p)) hreach
    have off : OffGrid (reduction hgp) (h : ZMod p) ((b : ZMod p) - (n : ZMod p))
        ((y - v : ℤ) : ZMod p) := by
      right
      rw [hcast, reduction_intCast, reduction_intCast, Int.cast_sub, Int.cast_neg]
      exact fun he ↦ hy ((ZMod.intCast_zmod_eq_zero_iff_dvd y g).mp (by linear_combination he))
    simpa only [costList, hreach] using period n hnM _ off

/-- The midpoint strip used for the positive ordered response. -/
noncomputable def midpointStrip (A : Comparison K) : Strip K :=
  ((2 : K)⁻¹) • (A.compensated.sourcePlus + A.compensated.sourceTurn)

/-- The crossed signed difference used for the negative ordered response. -/
def crossedStrip (A : Comparison K) : Strip K :=
  A.compensated.sourcePlus - A.compensated.mateTurn

omit [CharZero K] in
private theorem depth_add (p : ℕ) (A B : Strip K) (v y : ℤ) :
    depthEntry p (A + B) v y = depthEntry p A v y + depthEntry p B v y := by
  by_cases hv : (1 : ℤ) - p ≤ v <;> simp [depthEntry, hv]

omit [CharZero K] in
private theorem depth_sub (p : ℕ) (A B : Strip K) (v y : ℤ) :
    depthEntry p (A - B) v y = depthEntry p A v y - depthEntry p B v y := by
  by_cases hv : (1 : ℤ) - p ≤ v <;> simp [depthEntry, hv]

omit [CharZero K] in
private theorem depth_smul (p : ℕ) (a : K) (A : Strip K) (v y : ℤ) :
    depthEntry p (a • A) v y = a * depthEntry p A v y := by
  by_cases hv : (1 : ℤ) - p ≤ v <;> simp [depthEntry, hv, smul_eq_mul]

omit [NeZero p] [NeZero g] in
private theorem four_periods {A : Comparison K} {D : ℤ} {d : ℕ}
    (paired : SameThrough p D (A.compensated.sourcePlus + A.compensated.sourceTurn)
      (A.compensated.matePlus + A.compensated.mateTurn))
    (z : PrivatePeriodThrough p g d D A.diff)
    (b : PrivatePeriodThrough p g d D (crossedStrip A))
    (s : PrivatePeriodThrough p g d D (midpointStrip A)) :
    A.compensated.All (PrivatePeriodThrough p g d D) := by
  have all (v : ℤ) (hv : v ≤ D) (y : ℤ) (hy : ¬ (g : ℤ) ∣ y) :
      depthEntry p A.compensated.sourcePlus v (y + d) = depthEntry p A.compensated.sourcePlus v y ∧
      depthEntry p A.compensated.matePlus v (y + d) = depthEntry p A.compensated.matePlus v y ∧
      depthEntry p A.compensated.mateTurn v (y + d) = depthEntry p A.compensated.mateTurn v y ∧
      depthEntry p A.compensated.sourceTurn v (y + d) =
        depthEntry p A.compensated.sourceTurn v y := by
    have ez := z v hv y hy
    have eb := b v hv y hy
    have es := s v hv y hy
    have ep := paired v hv y
    have ep' := paired v hv (y + d)
    simp only [Comparison.diff, crossedStrip, depth_sub] at ez eb
    simp only [midpointStrip, depth_smul, depth_add] at es
    simp only [depth_add] at ep ep'
    have e := mul_left_cancel₀ (inv_ne_zero (two_ne_zero : (2 : K) ≠ 0)) es
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (e - ep' + ep + ez + eb) / 2
    · linear_combination (e - ep' + ep - ez + eb) / 2
    · linear_combination (e - ep' + ep + ez - eb) / 2
    · linear_combination (e + ep' - ep - ez - eb) / 2
  exact ⟨fun v hv y hy ↦ (all v hv y hy).1, fun v hv y hy ↦ (all v hv y hy).2.1,
    fun v hv y hy ↦ (all v hv y hy).2.2.1, fun v hv y hy ↦ (all v hv y hy).2.2.2⟩

/-- Numerical fits and tested pulses of the two descents. The signed family reaches cost
`L`; the ordered family has common top `U` and reaches `U-M`. -/
structure FamilyFits (p q d N w h b L U M x : ℕ) (I J : Set (ZMod p)) : Prop where
  pitchFits : N = 2 * p + w
  headFits : w < p
  directFits : ∀ u ≤ L, ReachFits p w ((h : ℤ) - u)
  signedFits : ∀ u ≤ L, ReachFits p w ((b : ℤ) - u)
  orderedFits : ∀ u ≤ M, ReachFits p w ((U : ℤ) - u)
  signedOut : ∀ i ∈ I, ∀ j : ZMod p, (i.val : ℤ) + j.val - h - b + L ≤ N
  orderedOut : ∀ i ∈ J, ∀ j : ZMod p, (i.val : ℤ) + j.val - h - U + M ≤ N
  differentiatedCost : ∀ i ∈ J, (i.val : ℤ) + M - U ≤ L
  orderedDepth : (U : ℤ) + propagationDepth q d ≤ M
  orderedCost : M ≤ L
  topDirect : h ≤ U
  topSigned : b ≤ U
  signedPulses : ∀ i : ℕ, i < 2 * q → (i : ZMod p) ∈ I
  fittedPulses : ∀ i : ℕ, i < p.gcd x → (h : ZMod p) + (i : ZMod p) ∈ I ∩ J
  activePulse : (h : ZMod p) + (x : ZMod p) ∈ I ∩ J

/-- Both fields of `PropagationLaw` follow from the physical mixed and differentiated
readouts, phase recognition through the fitted depths, and the numerical fits.
Neither the regularity through the first family nor any fitted period is assumed. -/
theorem propagationLaw_of_readouts [IsFormallyReal K]
    {N w h b L U M x : ℕ} {A : Comparison K} {Z B S : Block K N}
    (hqp : q ∣ p) (I J : Set (ZMod p))
    (periodβ : PitchPeriod (costList B p b 0) q)
    (least : ∀ m, PitchPeriod (costList B p b 0) m → q ∣ m)
    (notPeriodic : ¬ PitchPeriod (costList Z p h 0) q)
    (active : remainder hqp (costList Z p h) 0 ((h : ZMod p) + x) ≠ 0)
    (hx : x < p)
    (fits : FamilyFits p q (residualDivisor hqp (costList Z p h) (h : ZMod p)) N w h b L U M x I J)
    (hZ : StripRules Z p w) (hB : StripRules B p w) (hS : StripRules S p w)
    (leadZ : ReachBound Z p h) (leadB : ReachBound B p b) (leadS : ReachBound S p U)
    (signZ : AntidiagonalSign Z (-1)) (signB : AntidiagonalSign B (-1))
    (signS : AntidiagonalSign S 1)
    (mixed₀ : ∀ i j : ℕ, i < p → j < p → MixedAt Z B i j)
    (mixed : ∀ i ∈ I ∪ J, ∀ j : ZMod p, MixedAt Z B i.val j.val)
    {δ : ℕ → K →+ K} {scalar : ℕ → K}
    (midpoint : OrderedReadout Z S p h U M 1 J δ scalar) :
    let d := residualDivisor hqp (costList Z p h) (h : ZMod p)
    let D := propagationDepth q d
    ReadsThrough p ((L : ℤ) - h) A.diff Z →
    ReadsThrough p D (crossedStrip A) B →
    ReadsThrough p D (midpointStrip A) S →
    SameThrough p D (A.compensated.sourcePlus + A.compensated.sourceTurn)
      (A.compensated.matePlus + A.compensated.mateTurn) →
    PropagationLaw A p q d h L := by
  dsimp only
  intro zRead bRead sRead paired
  let F := costList Z p h
  let d := residualDivisor hqp F (h : ZMod p)
  let D := propagationDepth q d
  have dp : d ∣ p := Nat.gcd_dvd_left _ _
  have hd : 0 < d := Nat.pos_of_dvd_of_pos dp (NeZero.pos p)
  have dx : d ∣ x := by
    have hs : (x : ZMod p) ∈ leadingSupport (orderedData hqp F F 1 0)
        (reduction hqp) (h : ZMod p) := by
      classical
      unfold leadingSupport
      simp only [mem_filter, mem_univ, true_and]
      exact active
    have e := leadingDivisor_dvd_shift hs
    change d ∣ (x : ZMod p).val at e
    rwa [ZMod.val_natCast_of_lt hx] at e
  have anchor : (d : ℤ) ∣ (w : ℤ) - h :=
    residualDivisor_anchor hqp (fun j => by
      have e := cost_reflect hZ fits.pitchFits signZ (fits.directFits 0 (Nat.zero_le L)) j
      simpa only [F, Nat.cast_zero, sub_zero, neg_one_mul] using e) active
  have signed := signed_descent_of_mixedAt hqp I hZ hB fits.pitchFits fits.headFits
    leadZ leadB signZ signB fits.directFits fits.signedFits periodβ least notPeriodic
    active fits.signedPulses (fun i hi ↦ (fits.fittedPulses i hi).1) fits.activePulse.1
    fits.signedOut mixed₀ (fun i hi ↦ mixed i (Or.inl hi))
  refine ⟨(regularThrough_iff_list hqp zRead).mpr (fun n hn ↦ (signed n hn).1), ?_⟩
  intro c hqc hcd hreg
  change c ∣ d at hcd
  let _ : NeZero c := ⟨(Nat.pos_of_dvd_of_pos hcd hd).ne'⟩
  have hcp := dvd_trans hcd dp
  have regular := (regularThrough_iff_list hcp zRead).mp hreg
  have divEq := residualDivisor_refines hqp hcp hqc hcd
  have active' : remainder hcp F 0 ((h : ZMod p) + x) ≠ 0 := by
    rw [leading_remainder_refines hqp hcp hqc hcd]
    exact active
  have anchor' : reduction hcp (w : ZMod p) = reduction hcp (h : ZMod p) := by
    have hc : (c : ℤ) ∣ (w : ℤ) - h := dvd_trans (Int.natCast_dvd_natCast.mpr hcd) anchor
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hc
    simpa only [Int.cast_sub, Int.cast_natCast, sub_eq_zero, reduction_natCast] using e
  have leadBU : ReachBound B p U := fun t ht j ↦ leadB t (by have := fits.topSigned; omega) j
  have common (Y : Block K N) (ε : K) (hY : StripRules Y p w) (leadY : ReachBound Y p U)
      (signY : AntidiagonalSign Y ε) (sq : ε * ε = 1)
      (δ' : ℕ → K →+ K) (sc' : ℕ → K) (raw : OrderedReadout Z Y p h U M ε J δ' sc') :
      ∀ n ≤ M, ∀ j, OffGrid (reduction hcp) (h : ZMod p) ((U : ZMod p) - (n : ZMod p)) j →
        costList Y p U n (j + (d : ZMod p)) = costList Y p U n j := by
    intro n hn j hj
    have e := (ordered_descent_of_readout hcp J hZ hY fits.pitchFits fits.headFits
      leadZ leadY signZ signY sq fits.directFits fits.orderedFits fits.orderedOut
      fits.differentiatedCost fits.orderedCost regular anchor' active'
      (divEq.symm ▸ dx) (fun i hi ↦ (fits.fittedPulses i hi).2)
      fits.activePulse.2 raw n hn).2 j hj
    rwa [divEq] at e
  apply four_periods paired
  · have hZfit : (h : ℤ) + D ≤ L := by
      have h₁ := fits.orderedDepth
      have h₂ := fits.orderedCost
      have h₃ := fits.topDirect
      change (U : ℤ) + D ≤ M at h₁
      omega
    refine strip_period_of_lists hcp (D := D) (d := d) (h := h)
      (fun v hv y ↦ zRead v (by omega) y) hZfit leadZ ?_
    intro n hn j hj
    have same : reduction hcp j = reduction hcp (j + (d : ZMod p)) := by
      simp only [map_add, reduction_natCast, (ZMod.natCast_eq_zero_iff d c).mpr hcd, add_zero]
    exact (offGrid_read_eq hcp (regular n hn) same hj).symm
  · exact strip_period_of_lists hcp bRead fits.orderedDepth leadBU
      (common B (-1) hB leadBU signB (by ring) 0 0
        (orderedReadout_of_mixedAt fits.orderedOut (fun i hi ↦ mixed i (Or.inr hi))))
  · exact strip_period_of_lists hcp sRead fits.orderedDepth leadS
      (common S 1 hS leadS signS (one_mul 1) δ scalar midpoint)

omit [CharZero K] in
open PowerSeries NeutralContinuation in
/-- The coefficient-reading assumptions can be obtained by unrolling the genuine cyclic
matrix: its first-period column and translated row lie on the physical board, or below row zero. -/
theorem readsThrough_cyclicMatrixStrip {N : ℕ} (hp : 0 < p) (span : p ≤ N + 1)
    (A : Matrix (Fin p) (Fin p) K⟦X⟧) {D : ℤ} (fit : D + p - 1 ≤ N) :
    ReadsThrough p D (cyclicMatrixStrip p hp A) (unrollPhaseMatrix N hp A) := by
  intro v hv y
  let c := y - v
  let k := -(c / (p : ℤ))
  let j := (c : ZMod p).val
  let r := (j : ℤ) + v
  have hpZ : (0 : ℤ) < p := by omega
  have jc : (j : ℤ) = c + k * p := by
    have h := Int.emod_add_mul_ediv c p
    change (((c : ZMod p).val : ℕ) : ℤ) = c + k * p
    rw [ZMod.val_intCast]
    dsimp only [k]
    rw [neg_mul, mul_comm (c / (p : ℤ))]
    omega
  have rc : r = y + k * p := by dsimp [r, c] at *; omega
  have hjp : j < p := (c : ZMod p).val_lt
  have hjN : j ≤ N := by omega
  have hrN : r ≤ N := by dsimp [r]; omega
  have hrw : (j : ℤ) - -v = r := by dsimp [r]; abel
  calc
    depthEntry p (cyclicMatrixStrip p hp A) v y =
        bilateralPhaseEntry p hp A y c := by
      have e := cyclicMatrixStrip_entry p hp A y c
      unfold matrixEntry at e
      rwa [show y - c = v by dsimp [c]; abel] at e
    _ = bilateralPhaseEntry p hp A r j := by
      rw [rc, jc, bilateralPhaseEntry_shift]
    _ = reach (unrollPhaseMatrix N hp A) p (-v) (c : ZMod p) := by
      change bilateralPhaseEntry p hp A r j = entry (unrollPhaseMatrix N hp A) ((j : ℤ) - -v) j
      rw [hrw]
      by_cases hr : 0 ≤ r
      · let ri : Fin (N + 1) := ⟨r.toNat, by omega⟩
        let ci : Fin (N + 1) := ⟨j, by omega⟩
        have he := bilateralPhaseEntry_eq_unroll hp A ri ci
        rw [show (ri.val : ℤ) = r from Int.toNat_of_nonneg hr] at he
        have hrFit : 0 ≤ r ∧ r ≤ N := ⟨hr, hrN⟩
        have hjFit : 0 ≤ (j : ℤ) ∧ (j : ℤ) ≤ N := ⟨Int.natCast_nonneg j, by omega⟩
        simpa only [entry, dite_eq_left hrFit, dite_eq_left hjFit, Int.toNat_natCast, ri, ci]
          using he
      · have hc0 : (j : ℤ) / (p : ℤ) = 0 := Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by omega)
        have horder : ¬ (j : ℤ) / p ≤ r / p := by
          rw [hc0]
          intro he
          have he' := mul_nonneg (le_of_lt hpZ) he
          have hnon := Int.emod_nonneg r hpZ.ne'
          have h := Int.emod_add_mul_ediv r p
          omega
        simp [bilateralPhaseEntry, horder, entry, hr]

omit [CharZero K] [NeZero p] in
/-- The forward and crossed differences use the differences of the same physical matrices. -/
theorem ReadsThrough.sub {N : ℕ} {D : ℤ} {A B : Strip K} {C E : Block K N}
    (ca : ReadsThrough p D A C) (cb : ReadsThrough p D B E) :
    ReadsThrough p D (A - B) (C - E) := by
  intro v hv y
  rw [depth_sub, ca v hv, cb v hv]
  let j := ((y - v : ℤ) : ZMod p).val
  change entry C ((j : ℤ) - -v) j - entry E ((j : ℤ) - -v) j = entry (C - E) ((j : ℤ) - -v) j
  unfold entry
  split_ifs <;> simp

omit [CharZero K] [NeZero p] in
/-- The midpoint reads are obtained by taking the same scalar-weighted sum of the physical
and bilateral coefficients. -/
theorem ReadsThrough.smul_add {N : ℕ} {D : ℤ} {A B : Strip K} {C E : Block K N}
    (ca : ReadsThrough p D A C) (cb : ReadsThrough p D B E) (a : K) :
    ReadsThrough p D (a • (A + B)) (a • (C + E)) := by
  intro v hv y
  rw [depth_smul, depth_add, ca v hv, cb v hv]
  let j := ((y - v : ℤ) : ZMod p).val
  change a * (entry C ((j : ℤ) - -v) j + entry E ((j : ℤ) - -v) j) =
    entry (a • (C + E)) ((j : ℤ) - -v) j
  unfold entry
  split_ifs <;> simp [smul_eq_mul]

open SkewRestorationClock.Domino SkewRestorationClock.Operators NeutralContinuation in
/-- The forward difference, crossed difference, and midpoint of the actual canonical
comparison read the corresponding combinations of the actual finite compensations. -/
theorem actual_cyclic_propagation_reads {N k w : ℕ}
    (span : k + 1 ≤ N + 1) {E D : ℤ}
    (costFit : E + (k + 1 : ℕ) - 1 ≤ N) (periodFit : D + (k + 1 : ℕ) - 1 ≤ N)
    (A A' B B' : AnyStrip LambdaField (k + 1) jtSeries)
    (hA : HeadData w A) (hA' : HeadData w A') (hB : HeadData w B) (hB' : HeadData w B')
    (hmod : N % (k + 1) = w) :
    let comp := actualCyclicComparison A A' B B'
    let C := (canonicalFiniteReading A hA hmod).compensated (canonicalFiniteReading A' hA' hmod)
    let C' := (canonicalFiniteReading A' hA' hmod).compensated (canonicalFiniteReading A hA hmod)
    let E₁ := (canonicalFiniteReading B hB hmod).compensated (canonicalFiniteReading B' hB' hmod)
    let E₂ := (canonicalFiniteReading B' hB' hmod).compensated (canonicalFiniteReading B hB hmod)
    ReadsThrough (k + 1) E comp.diff (C - E₁) ∧
      ReadsThrough (k + 1) D (crossedStrip comp) (C - E₂) ∧
      ReadsThrough (k + 1) D (midpointStrip comp) ((2 : LambdaField)⁻¹ • (C + C')) := by
  dsimp only
  simp only [canonicalFiniteReading_compensated_eq_unroll, Comparison.diff, crossedStrip,
    midpointStrip, actualCyclicComparison]
  let hp : 0 < k + 1 := Nat.succ_pos k
  exact ⟨(readsThrough_cyclicMatrixStrip hp span _ costFit).sub
    (readsThrough_cyclicMatrixStrip hp span _ costFit),
    (readsThrough_cyclicMatrixStrip hp span _ periodFit).sub
      (readsThrough_cyclicMatrixStrip hp span _ periodFit),
    (readsThrough_cyclicMatrixStrip hp span _ periodFit).smul_add
      (readsThrough_cyclicMatrixStrip hp span _ periodFit) _⟩

end StripJoin

end PropagationJoin
end SkewRestorationTensor
