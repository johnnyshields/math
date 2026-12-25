/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/PeriodPromotion.lean (cited tensor)
import SkewRestorationTensor.LeadingAverages
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Find
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Promotion of the grid divisor

The finite divisor ascent of `lem:promotion` in
`shields-2026-skew-restoration-tensor.tex`, `sec:starts`.
-/

open PowerSeries
open scoped BigOperators

namespace SkewRestorationTensor
namespace PeriodPromotion

variable {K : Type*} [Field K] {p q g d c L h w N : ℕ}

/-- A bilateral matrix read by signed depth, with row series starting at depth `1-p`. -/
abbrev Strip (K : Type*) := ℤ → K⟦X⟧

/-- Depth is row minus column. Entries above the upper bandwidth are zero. -/
noncomputable def depthEntry (p : ℕ) (A : Strip K) (v y : ℤ) : K :=
  if (1 : ℤ) - p ≤ v then coeff (v - (1 - (p : ℤ))).toNat (A y) else 0

/-- Read the bilateral matrix at an output row and an input column. -/
noncomputable def matrixEntry (p : ℕ) (A : Strip K) (r c : ℤ) : K := depthEntry p A (r - c) r

/-- The row-series representation of an actual bilateral matrix with upper bandwidth. -/
noncomputable def ofMatrix (p : ℕ) (M : ℤ → ℤ → K) : Strip K :=
  fun r ↦ PowerSeries.mk (fun n ↦ M r (r - (1 - (p : ℤ) + n)))

/-- The representation preserves every matrix entry when the upper bandwidth fits. -/
theorem matrixEntry_ofMatrix (p : ℕ) (M : ℤ → ℤ → K)
    (band : ∀ r c : ℤ, r - c < 1 - (p : ℤ) → M r c = 0) (r c : ℤ) :
    matrixEntry p (ofMatrix p M) r c = M r c := by
  unfold matrixEntry depthEntry
  by_cases hr : (1 : ℤ) - p ≤ r - c
  · rw [ite_eq_left hr, ofMatrix, coeff_mk]
    congr 1
    omega
  · rw [ite_eq_right hr, band r c (by omega)]

/-- Right multiplication by a Toeplitz series is multiplication of every signed-depth row.
Each coefficient is a finite convolution; no truncation of the multiplier is assumed globally. -/
noncomputable def rightMul (A : Strip K) (u : K⟦X⟧) : Strip K := fun y ↦ A y * u

/-- At a matrix entry the row-series product is the ordinary finite upper-column
convolution. Increasing the intermediate column by `j` decreases its depth by `j`. -/
theorem matrixEntry_rightMul (p : ℕ) (A : Strip K) (u : K⟦X⟧) {r c : ℤ}
    (h : (1 : ℤ) - p ≤ r - c) :
    matrixEntry p (rightMul A u) r c =
      ∑ j ∈ Finset.range ((r - c - (1 - (p : ℤ))).toNat + 1),
        matrixEntry p A r (c + j) * coeff j u := by
  rw [matrixEntry, depthEntry, ite_eq_left h, rightMul, mul_comm, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [matrixEntry, depthEntry, ite_eq_left (show (1 : ℤ) - p ≤ r - (c + j) by omega),
    show (r - (c + j) - (1 - (p : ℤ))).toNat = (r - c - (1 - (p : ℤ))).toNat - j by omega,
    mul_comm]

private theorem rightMul_sub (A B : Strip K) (u : K⟦X⟧) :
    rightMul (A - B) u = rightMul A u - rightMul B u := by
  funext y
  exact sub_mul _ _ _

private theorem rightMul_inv (A : Strip K) {u : K⟦X⟧} (hu : constantCoeff u ≠ 0) :
    rightMul (rightMul A u) u⁻¹ = A := by
  funext y
  change A y * u * u⁻¹ = A y
  rw [mul_assoc, PowerSeries.mul_inv_cancel _ hu, mul_one]

private theorem depthEntry_sub (p : ℕ) (A B : Strip K) (v y : ℤ) :
    depthEntry p (A - B) v y = depthEntry p A v y - depthEntry p B v y := by
  by_cases hv : (1 : ℤ) - p ≤ v <;> simp [depthEntry, hv]

/-- Two bilateral readings agree on all entries through a given signed depth. -/
def SameThrough (p : ℕ) (D : ℤ) (A B : Strip K) : Prop :=
  ∀ v ≤ D, ∀ y, depthEntry p A v y = depthEntry p B v y

/-- The private rows, measured against grid `g`, are periodic by the shift `c` through `D`. -/
def PrivatePeriodThrough (p g c : ℕ) (D : ℤ) (A : Strip K) : Prop :=
  ∀ v ≤ D, ∀ y : ℤ, ¬ (g : ℤ) ∣ y → depthEntry p A v (y + c) = depthEntry p A v y

/-- The same private-row observation at every signed depth. -/
def PrivatePeriod (p g c : ℕ) (A : Strip K) : Prop :=
  ∀ v y : ℤ, ¬ (g : ℤ) ∣ y → depthEntry p A v (y + c) = depthEntry p A v y

namespace PrivatePeriodThrough

protected theorem mono {A : Strip K} {D D' : ℤ} (hA : PrivatePeriodThrough p g c D A)
    (hD : D' ≤ D) : PrivatePeriodThrough p g c D' A :=
  fun v hv ↦ hA v (hv.trans hD)

protected theorem congr {A B : Strip K} {D : ℤ} (hA : PrivatePeriodThrough p g c D A)
    (hAB : SameThrough p D A B) : PrivatePeriodThrough p g c D B := by
  intro v hv y hy
  rw [← hAB v hv, ← hAB v hv, hA v hv y hy]

protected theorem sub {A B : Strip K} {D : ℤ} (hA : PrivatePeriodThrough p g c D A)
    (hB : PrivatePeriodThrough p g c D B) : PrivatePeriodThrough p g c D (A - B) := by
  intro v hv y hy
  rw [depthEntry_sub, depthEntry_sub, hA v hv y hy, hB v hv y hy]

/-- Right Toeplitz multiplication preserves the period through the same depth: the sum
uses only depths no greater than the measured one. -/
protected theorem rightMul {A : Strip K} {D : ℤ} (hA : PrivatePeriodThrough p g c D A)
    (u : K⟦X⟧) : PrivatePeriodThrough p g c D (rightMul A u) := by
  intro v hv y hy
  by_cases hpv : (1 : ℤ) - p ≤ v
  · simp only [depthEntry, ite_eq_left hpv, rightMul, coeff_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    have hh := Finset.mem_antidiagonal.mp hij
    have hdepth : (1 : ℤ) - p + (ij.1 : ℤ) ≤ D := by omega
    have hcoef := hA _ hdepth y hy
    have he : (((1 : ℤ) - p + (ij.1 : ℤ)) - (1 - (p : ℤ))).toNat = ij.1 := by omega
    have hle : (1 : ℤ) - p ≤ (1 : ℤ) - p + (ij.1 : ℤ) := by omega
    simp only [depthEntry, ite_eq_left hle, he] at hcoef
    rw [hcoef]
  · simp only [depthEntry, ite_eq_right hpv]

private theorem private_translate {y : ℤ} (hy : ¬ (g : ℤ) ∣ y) (hgc : g ∣ c) :
    ¬ (g : ℤ) ∣ y + c := by
  intro h
  apply hy
  have he := Int.dvd_sub h (Int.natCast_dvd_natCast.mpr hgc)
  rwa [add_sub_cancel_right] at he

/-- When the step preserves the private row set, its nonnegative multiples preserve all
of the same measured lists. -/
protected theorem iterate {A : Strip K} {D : ℤ} (hA : PrivatePeriodThrough p g c D A)
    (hgc : g ∣ c) (k : ℕ) : PrivatePeriodThrough p g (k * c) D A := by
  intro v hv y hy
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.cast_add, ← add_assoc,
      hA v hv (y + (k * c : ℕ)) (private_translate hy (dvd_mul_of_dvd_right hgc k)), ih]

end PrivatePeriodThrough

namespace PrivatePeriod

protected theorem through {A : Strip K} (hA : PrivatePeriod p g c A) (D : ℤ) :
    PrivatePeriodThrough p g c D A := fun v _ ↦ hA v

protected theorem rightMul {A : Strip K} (hA : PrivatePeriod p g c A) (u : K⟦X⟧) :
    PrivatePeriod p g c (rightMul A u) := fun v y hy ↦ (hA.through v).rightMul u v le_rfl y hy

protected theorem sub {A B : Strip K} (hA : PrivatePeriod p g c A)
    (hB : PrivatePeriod p g c B) : PrivatePeriod p g c (A - B) :=
  fun v y hy ↦ ((hA.through v).sub (hB.through v)) v le_rfl y hy

end PrivatePeriod

/-- Agreement of multiplier coefficients through `N` suffices on every depth whose
right-convolution coefficient of largest possible degree is at most `N`. -/
theorem sameThrough_rightMul {A : Strip K} {u u' : K⟦X⟧} {D : ℤ}
    (hu : ∀ n ≤ N, coeff n u = coeff n u') (fit : D - (1 - (p : ℤ)) ≤ N) :
    SameThrough p D (rightMul A u) (rightMul A u') := by
  intro v hv y
  by_cases hpv : (1 : ℤ) - p ≤ v
  · simp only [depthEntry, ite_eq_left hpv, rightMul, coeff_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    have hh := Finset.mem_antidiagonal.mp hij
    rw [hu ij.2 (by omega)]
  · simp only [depthEntry, ite_eq_right hpv]

/-- An admissible period is a candidate divisor with the private-depth test through `c-1`. -/
def Admissible (p g d : ℕ) (P : Strip K) (c : ℕ) : Prop :=
  g ∣ c ∧ c ∣ d ∧ PrivatePeriodThrough p g c ((c : ℤ) - 1) P

/-- The least admissible period, measured as a natural number. -/
structure LeastAdmissible (p g d : ℕ) (P : Strip K) (c : ℕ) : Prop where
  admissible : Admissible p g d P c
  least : ∀ a, Admissible p g d P a → c ≤ a

/-- The finite-depth period `d` makes the set of admissible periods nonempty. -/
theorem exists_least_admissible {P : Strip K} (hgd : g ∣ d)
    (period : PrivatePeriodThrough p g d ((d : ℤ) - 1) P) :
    ∃ c, LeastAdmissible p g d P c := by
  classical
  have he : ∃ c, Admissible p g d P c := ⟨d, hgd, dvd_refl d, period⟩
  exact ⟨Nat.find he, Nat.find_spec he, fun _ ↦ Nat.find_min' he⟩

/-- All admissibility tests agree when the difference is already `g`-periodic through
`d-1`. The candidate is a multiple of `g`, and its test never reads greater depth. -/
theorem admissible_iff_of_difference {P Q : Strip K} (hd : 0 < d)
    (diff : PrivatePeriodThrough p g g ((d : ℤ) - 1) (P - Q)) :
    Admissible p g d P c ↔ Admissible p g d Q c := by
  constructor <;> intro h
  · obtain ⟨hgc, hcd, hp⟩ := h
    have hle : c ≤ d := Nat.le_of_dvd hd hcd
    have hgc' := hgc
    obtain ⟨k, hk⟩ := hgc'
    have e := diff.iterate (dvd_refl g) k
    rw [mul_comm k g, ← hk] at e
    refine ⟨hgc, hcd, fun v hv y hy ↦ ?_⟩
    have h' := e v (by omega) y hy
    rw [depthEntry_sub, depthEntry_sub, hp v hv y hy] at h'
    linear_combination -h'
  · obtain ⟨hgc, hcd, hq⟩ := h
    have hle : c ≤ d := Nat.le_of_dvd hd hcd
    have hgc' := hgc
    obtain ⟨k, hk⟩ := hgc'
    have e := diff.iterate (dvd_refl g) k
    rw [mul_comm k g, ← hk] at e
    refine ⟨hgc, hcd, fun v hv y hy ↦ ?_⟩
    have h' := e v (by omega) y hy
    rw [depthEntry_sub, depthEntry_sub, hq v hv y hy] at h'
    linear_combination h'

/-- A least admissible period in one reading is the same least admissible period in its mate. -/
theorem least_admissible_of_difference {P Q : Strip K} (hd : 0 < d)
    (diff : PrivatePeriodThrough p g g ((d : ℤ) - 1) (P - Q))
    (least : LeastAdmissible p g d P c) : LeastAdmissible p g d Q c :=
  ⟨(admissible_iff_of_difference hd diff).mp least.admissible,
    fun _ h ↦ least.least _ ((admissible_iff_of_difference hd diff).mpr h)⟩

/-- The four readings of the given diagram and its mate. -/
structure FourStrips (K : Type*) where
  /-- The forward strip of the source chart. -/
  sourcePlus : Strip K
  /-- The forward strip of its mate. -/
  matePlus : Strip K
  /-- The turned strip of the mate. -/
  mateTurn : Strip K
  /-- The turned strip of the source chart. -/
  sourceTurn : Strip K

/-- A common assertion on all four individual strips. -/
def FourStrips.All (C : FourStrips K) (P : Strip K → Prop) : Prop :=
  P C.sourcePlus ∧ P C.matePlus ∧ P C.mateTurn ∧ P C.sourceTurn

/-- The two diagrams have their own bilateral unit multipliers. Their common coefficients
through the physical horizon are a separate, finite observation. -/
structure Comparison (K : Type*) [Field K] where
  /-- The four strips after division by their respective weights. -/
  compensated : FourStrips K
  /-- The paired weight of the source chart. -/
  sourceWeight : K⟦X⟧
  /-- The paired weight of the mate chart. -/
  mateWeight : K⟦X⟧
  sourceUnit : constantCoeff sourceWeight ≠ 0
  mateUnit : constantCoeff mateWeight ≠ 0

/-- Undo compensation with the individual weight of each reading. -/
noncomputable def Comparison.projected (A : Comparison K) : FourStrips K where
  sourcePlus := rightMul A.compensated.sourcePlus A.sourceWeight
  matePlus := rightMul A.compensated.matePlus A.mateWeight
  mateTurn := rightMul A.compensated.mateTurn A.mateWeight
  sourceTurn := rightMul A.compensated.sourceTurn A.sourceWeight

/-- The direct difference `Z` in the forward pair. -/
def Comparison.diff (A : Comparison K) : Strip K :=
  A.compensated.sourcePlus - A.compensated.matePlus

/-- The opposite pair is ordered mate first, so it has the same signed difference. -/
def Comparison.turnDiff (A : Comparison K) : Strip K :=
  A.compensated.mateTurn - A.compensated.sourceTurn

private theorem depthEntry_add (p : ℕ) (A B : Strip K) (v y : ℤ) :
    depthEntry p (A + B) v y = depthEntry p A v y + depthEntry p B v y := by
  by_cases hv : (1 : ℤ) - p ≤ v <;> simp [depthEntry, hv]

/-- The common paired sum identifies the two differences, only at its measured depths. -/
theorem Comparison.same_difference_of_common_sum (A : Comparison K) {D : ℤ}
    (paired : SameThrough p D (A.compensated.sourcePlus + A.compensated.sourceTurn)
      (A.compensated.matePlus + A.compensated.mateTurn)) :
    SameThrough p D A.turnDiff A.diff := by
  intro v hv y
  have he := paired v hv y
  rw [depthEntry_add, depthEntry_add] at he
  dsimp only [Comparison.turnDiff, Comparison.diff]
  rw [depthEntry_sub, depthEntry_sub]
  linear_combination -he

/-- A coefficient-range equality can be restricted to a smaller depth bound. -/
theorem SameThrough.mono {A B : Strip K} {D E : ℤ}
    (hA : SameThrough p D A B) (h : E ≤ D) : SameThrough p E A B :=
  fun v hv ↦ hA v (hv.trans h)

/-- Regularity of `Z` through cost `L`. At cost `a` the depth is `a-h`; an input at row `y`
has phase `h+y-a`. Thus the two simultaneous exceptional conditions are `g ∣ y` and `g ∣ y-a`. -/
def RegularThrough (p h L g : ℕ) (Z : Strip K) : Prop :=
  ∀ (a : ℕ), a ≤ L → ∀ y : ℤ, (¬ (g : ℤ) ∣ y) ∨ (¬ (g : ℤ) ∣ y - (a : ℤ)) →
    depthEntry p Z ((a : ℤ) - h) (y + g) = depthEntry p Z ((a : ℤ) - h) y

/-- Reaches above the leading reach `h` of `Z` have zero entries. -/
def LeadingBound (p h : ℕ) (Z : Strip K) : Prop :=
  ∀ v : ℤ, v < -(h : ℤ) → ∀ y, depthEntry p Z v y = 0

/-- Negative reflection at a measured cost in row coordinates. Reflection of the column
at reach `h-a` sends the row `y` to `w+a-h-y`. -/
def NegativeReflection (p w h L : ℕ) (Z : Strip K) : Prop :=
  ∀ (a : ℕ), a ≤ L → ∀ y : ℤ,
    depthEntry p Z ((a : ℤ) - h) ((w : ℤ) + a - h - y) = -depthEntry p Z ((a : ℤ) - h) y

/-- At private rows the known regularity of the direct difference covers the full
candidate-test range. Depths above the first cost use the leading-zero bound. -/
theorem regular_private_through_candidates {Z : Strip K}
    (hreg : RegularThrough p h L g Z) (hbound : LeadingBound p h Z)
    (hfit : (h : ℤ) + d - 1 ≤ L) :
    PrivatePeriodThrough p g g ((d : ℤ) - 1) Z := by
  intro v hv y hy
  by_cases hl : v < -(h : ℤ)
  · rw [hbound v hl, hbound v hl]
  · let a := (v + (h : ℤ)).toNat
    have ha : (a : ℤ) = v + h := by dsimp [a]; omega
    have haL : a ≤ L := by omega
    have he := hreg a haL y (Or.inl hy)
    rwa [show (a : ℤ) - h = v by omega] at he

/-- Reflection fills the input-private half of the promoted grid. A private input reflects
to a private output because `w-h` is divisible by the candidate `c`. -/
theorem regular_of_private_reflection {Z : Strip K}
    (period : PrivatePeriodThrough p c c ((L : ℤ) - h) Z)
    (reflect : NegativeReflection p w h L Z) (anchor : (c : ℤ) ∣ (w : ℤ) - h) :
    RegularThrough p h L c Z := by
  intro a ha y hy
  have hv : (a : ℤ) - h ≤ (L : ℤ) - h := by omega
  rcases hy with hy | hy
  · exact period _ hv y hy
  · let r : ℤ := (w : ℤ) + a - h - y
    have hr : ¬ (c : ℤ) ∣ r := by
      intro hd
      apply hy
      have he := Int.dvd_sub anchor hd
      rwa [show (w : ℤ) - h - r = y - a by dsimp [r]; abel] at he
    have hr' : ¬ (c : ℤ) ∣ r - c := by
      intro hd
      apply hr
      have he := dvd_add hd (dvd_refl (c : ℤ))
      rwa [sub_add_cancel] at he
    have he := period _ hv (r - c) hr'
    rw [sub_add_cancel] at he
    have h₁ := reflect a ha y
    have h₂ := reflect a ha (y + c)
    change depthEntry p Z ((a : ℤ) - h) r = _ at h₁
    rw [show (w : ℤ) + a - h - (y + c) = r - c by dsimp [r]; abel] at h₂
    rw [h₁, h₂] at he
    exact (neg_inj.mp he).symm

private theorem projection_difference_period {A B : Strip K} {u u' : K⟦X⟧} {D : ℤ}
    (diff : PrivatePeriodThrough p g g D (A - B))
    (weights : ∀ n ≤ N, coeff n u = coeff n u') (fit : D - (1 - (p : ℤ)) ≤ N) :
    PrivatePeriodThrough p g g D (rightMul A u - rightMul B u') := by
  apply (diff.rightMul u).congr
  rw [rightMul_sub]
  intro v hv y
  rw [depthEntry_sub, depthEntry_sub, sameThrough_rightMul (A := B) weights fit v hv y]

private theorem compensated_period_of_rise {P : Strip K} {u : K⟦X⟧}
    (hu : constantCoeff u ≠ 0) (hP : PrivatePeriod p c c (rightMul P u)) :
    PrivatePeriod p c c P := by
  have h := hP.rightMul u⁻¹
  rwa [rightMul_inv _ hu] at h

/-- Propagation observes only nonnegative reaches when `d=q`, and otherwise through
signed depth `d-1`. -/
def propagationDepth (q d : ℕ) : ℤ := if d = q then 0 else (d : ℤ) - 1

/-- The named input from `lem:propagation`; the promoted period is not a premise. -/
structure PropagationLaw (A : Comparison K) (p q d h L : ℕ) : Prop where
  base : RegularThrough p h L q A.diff
  step : ∀ g, q ∣ g → g ∣ d → RegularThrough p h L g A.diff →
    A.compensated.All (PrivatePeriodThrough p g d (propagationDepth q d))

/-- The period clause of `lem:rise`: on the actual projected reading, a least admissible
period gives all signed depths off its own grid, after the unique-rise result. -/
def RiseLaw (p q d : ℕ) (P : Strip K) : Prop :=
  ∀ g c, q ∣ g → g < d → LeastAdmissible p g d P c → PrivatePeriod p c c P

/-- Two least periods produced separately in the paired readings agree. -/
theorem least_periods_eq_of_difference {P Q : Strip K} {c' : ℕ} (hd : 0 < d)
    (diff : PrivatePeriodThrough p g g ((d : ℤ) - 1) (P - Q))
    (hP : LeastAdmissible p g d P c) (hQ : LeastAdmissible p g d Q c') : c = c' := by
  have h := least_admissible_of_difference hd diff hP
  exact le_antisymm (h.least _ hQ.admissible) (hQ.least _ h.admissible)

/-- The promotion loop of `lem:promotion`. Candidate periods are chosen on the actual
projected readings, using only the finite-depth propagation data and the common truncated
weight. The all-depth result from `lem:rise` is recompensated with each individual weight. -/
theorem common_promoted_period (A : Comparison K) (hp : 0 < p)
    (hqd : q ∣ d) (hdp : d ∣ p) (bounded : q < d → (h : ℤ) + d - 1 ≤ L)
    (weights : ∀ n ≤ 2 * p + w, coeff n A.sourceWeight = coeff n A.mateWeight)
    (paired : SameThrough p (max ((d : ℤ) - 1) ((L : ℤ) - h))
      (A.compensated.sourcePlus + A.compensated.sourceTurn)
      (A.compensated.matePlus + A.compensated.mateTurn))
    (leading : LeadingBound p h A.diff) (reflect : NegativeReflection p w h L A.diff)
    (anchor : (d : ℤ) ∣ (w : ℤ) - h)
    (propagate : PropagationLaw A p q d h L)
    (rise : A.projected.All (RiseLaw p q d)) :
    ∃ g, q ∣ g ∧ g ∣ d ∧ A.compensated.All (PrivatePeriodThrough p g g 0) := by
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hdp hp
  have hdp' : d ≤ p := Nat.le_of_dvd hp hdp
  have fit : (d : ℤ) - 1 - (1 - (p : ℤ)) ≤ (2 * p + w : ℕ) := by omega
  have common := A.same_difference_of_common_sum paired
  have commonTest := common.mono (le_max_left ((d : ℤ) - 1) ((L : ℤ) - h))
  have commonCost := common.mono (le_max_right ((d : ℤ) - 1) ((L : ℤ) - h))
  have newAnchor (c : ℕ) (hcd : c ∣ d) : (c : ℤ) ∣ (w : ℤ) - h :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hcd) anchor
  suffices loop : ∀ n g, d - g = n → q ∣ g → g ∣ d → RegularThrough p h L g A.diff →
      ∃ k, q ∣ k ∧ k ∣ d ∧ A.compensated.All (PrivatePeriodThrough p k k 0) by
    exact loop (d - q) q rfl (dvd_refl q) hqd propagate.base
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro g hg_n hqg hgd hreg
    have hg : 0 < g := Nat.pos_of_dvd_of_pos hgd hd
    have hgd' : g ≤ d := Nat.le_of_dvd hd hgd
    have hprop := propagate.step g hqg hgd hreg
    by_cases e : g = d
    · subst g
      have hdepth : (0 : ℤ) ≤ propagationDepth q d := by
        unfold propagationDepth
        split <;> omega
      exact ⟨d, hqg, hgd, hprop.1.mono hdepth, hprop.2.1.mono hdepth,
        hprop.2.2.1.mono hdepth, hprop.2.2.2.mono hdepth⟩
    have hglt : g < d := lt_of_le_of_ne hgd' e
    have hq_lt : q < d := lt_of_le_of_lt (Nat.le_of_dvd hg hqg) hglt
    have hcprop : A.compensated.All (PrivatePeriodThrough p g d ((d : ℤ) - 1)) := by
      simpa only [propagationDepth, ite_eq_right (ne_of_gt hq_lt)] using hprop
    have hZ := regular_private_through_candidates hreg leading (bounded hq_lt)
    have hpm : PrivatePeriodThrough p g g ((d : ℤ) - 1)
        (A.projected.sourcePlus - A.projected.matePlus) :=
      projection_difference_period hZ weights fit
    have hmp : PrivatePeriodThrough p g g ((d : ℤ) - 1)
        (A.projected.mateTurn - A.projected.sourceTurn) :=
      projection_difference_period (hZ.congr (fun v hv y ↦ (commonTest v hv y).symm))
        (fun j hj ↦ (weights j hj).symm) fit
    obtain ⟨c₁, hc₁⟩ := exists_least_admissible hgd (hcprop.1.rightMul A.sourceWeight)
    obtain ⟨c₂, hc₂⟩ := exists_least_admissible hgd (hcprop.2.2.1.rightMul A.mateWeight)
    have hm₁ := least_admissible_of_difference hd hpm hc₁
    have hm₂ := least_admissible_of_difference hd hmp hc₂
    have h₁ : PrivatePeriod p c₁ c₁ A.compensated.sourcePlus :=
      compensated_period_of_rise A.sourceUnit (rise.1 g c₁ hqg hglt hc₁)
    have h₂ : PrivatePeriod p c₁ c₁ A.compensated.matePlus :=
      compensated_period_of_rise A.mateUnit (rise.2.1 g c₁ hqg hglt hm₁)
    have h₃ : PrivatePeriod p c₂ c₂ A.compensated.mateTurn :=
      compensated_period_of_rise A.mateUnit (rise.2.2.1 g c₂ hqg hglt hc₂)
    have h₄ : PrivatePeriod p c₂ c₂ A.compensated.sourceTurn :=
      compensated_period_of_rise A.sourceUnit (rise.2.2.2 g c₂ hqg hglt hm₂)
    obtain ⟨hgc₁, hc₁d, _⟩ := hc₁.admissible
    obtain ⟨hgc₂, hc₂d, _⟩ := hc₂.admissible
    by_cases hinc₁ : g < c₁
    · have hc₁_le : c₁ ≤ d := Nat.le_of_dvd hd hc₁d
      have hsmall : d - c₁ < n := by omega
      have hreg₁ := regular_of_private_reflection ((h₁.sub h₂).through ((L : ℤ) - h))
        reflect (newAnchor c₁ hc₁d)
      exact ih (d - c₁) hsmall c₁ rfl (dvd_trans hqg hgc₁) hc₁d hreg₁
    by_cases hinc₂ : g < c₂
    · have hc₂_le : c₂ ≤ d := Nat.le_of_dvd hd hc₂d
      have hsmall : d - c₂ < n := by omega
      have hprivate := ((h₃.sub h₄).through ((L : ℤ) - h)).congr commonCost
      have hreg₂ := regular_of_private_reflection hprivate reflect (newAnchor c₂ hc₂d)
      exact ih (d - c₂) hsmall c₂ rfl (dvd_trans hqg hgc₂) hc₂d hreg₂
    have hc₁g : c₁ = g := le_antisymm (Nat.le_of_not_gt hinc₁)
      (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hc₁d hd) hgc₁)
    have hc₂g : c₂ = g := le_antisymm (Nat.le_of_not_gt hinc₂)
      (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hc₂d hd) hgc₂)
    subst c₁
    subst c₂
    exact ⟨g, hqg, hgd, h₁.through 0, h₂.through 0, h₃.through 0, h₄.through 0⟩

/-- A promoted private upper period supplies the simultaneous translations used by the
finite rank blocks; the consumer may restrict the translated column to its horizon. -/
theorem promoted_matrix_entries {A : Strip K}
    (period : PrivatePeriodThrough p g g 0 A) :
    ∀ r c t : ℕ, 0 < r % g → r ≤ c →
      matrixEntry p A (r + t * g) (c + t * g) = matrixEntry p A r c := by
  intro r c t hr hc
  have hpriv : ¬ (g : ℤ) ∣ (r : ℤ) := by
    intro hh
    have he := Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mp hh)
    omega
  have h := period.iterate (dvd_refl g) t ((r : ℤ) - c) (by omega) r hpriv
  simp only [matrixEntry]
  change depthEntry p A (((r : ℤ) + (t * g : ℕ)) - ((c : ℤ) + (t * g : ℕ)))
    ((r : ℤ) + (t * g : ℕ)) = _
  rwa [show ((r : ℤ) + (t * g : ℕ)) - ((c : ℤ) + (t * g : ℕ)) = (r : ℤ) - c by abel]

omit [Field K] in
private theorem matrix_representative {M : ℤ → ℤ → K} (p : ℕ)
    (period : ∀ r c : ℤ, M (r + p) (c + p) = M r c) (r c : ℤ) :
    M r c = M (c % (p : ℤ) + (r - c)) (c % (p : ℤ)) := by
  let F (s : ℤ) := M (r + s) (c + s)
  have hF : Function.Periodic F (p : ℤ) := by
    intro s
    dsimp only [F]
    simpa only [← add_assoc] using period (r + s) (c + s)
  have he := hF.zsmul_eq (-(c / (p : ℤ)))
  have hdiv := Int.emod_add_mul_ediv c (p : ℤ)
  dsimp only [F] at he
  rw [zsmul_eq_mul] at he
  change M (r + -(c / (p : ℤ)) * p) (c + -(c / (p : ℤ)) * p) =
    M (r + 0) (c + 0) at he
  rw [neg_mul, mul_comm (c / (p : ℤ))] at he
  rw [show r + -(p * (c / (p : ℤ))) = c % (p : ℤ) + (r - c) by omega,
    show c + -(p * (c / (p : ℤ))) = c % (p : ℤ) by omega, add_zero, add_zero] at he
  exact he.symm

/-- Simultaneous pitch periodicity and the cut at zero give an upper bandwidth of `p-1`. -/
theorem upper_band_of_periodic_cut {M : ℤ → ℤ → K} (hp : 0 < p)
    (period : ∀ r c : ℤ, M (r + p) (c + p) = M r c)
    (cut : ∀ r c : ℤ, r < 0 → 0 ≤ c → M r c = 0)
    (r c : ℤ) (h : r - c < 1 - (p : ℤ)) : M r c = 0 := by
  have hpos : 0 < (p : ℤ) := by omega
  have hc := Int.emod_lt_of_pos c hpos
  rw [matrix_representative p period r c, cut _ _ (by omega) (Int.emod_nonneg _ hpos.ne')]

/-- Measured equality of actual finite entries identifies the corresponding bilateral
depth lists; entries crossing the origin cut represent zero. -/
theorem sameThrough_of_periodic_physical {M M' : ℤ → ℤ → K} {D : ℤ}
    (hp : 0 < p) (columns : p ≤ N + 1) (rows : D + (p : ℤ) - 1 ≤ N)
    (period : ∀ r c : ℤ, M (r + p) (c + p) = M r c)
    (period' : ∀ r c : ℤ, M' (r + p) (c + p) = M' r c)
    (cut : ∀ r c : ℤ, r < 0 → 0 ≤ c → M r c = 0)
    (cut' : ∀ r c : ℤ, r < 0 → 0 ≤ c → M' r c = 0)
    (agree : ∀ r c : ℤ, 0 ≤ r → r ≤ N → 0 ≤ c → c ≤ N → M r c = M' r c) :
    SameThrough p D (ofMatrix p M) (ofMatrix p M') := by
  intro v hv y
  have hpos : 0 < (p : ℤ) := by omega
  have hc₀ := Int.emod_nonneg (y - v) hpos.ne'
  have hcp := Int.emod_lt_of_pos (y - v) hpos
  have hm : depthEntry p (ofMatrix p M) v y = M y (y - v) := by
    simpa only [matrixEntry, sub_sub_cancel] using
      matrixEntry_ofMatrix p M (upper_band_of_periodic_cut hp period cut) y (y - v)
  have hm' : depthEntry p (ofMatrix p M') v y = M' y (y - v) := by
    simpa only [matrixEntry, sub_sub_cancel] using
      matrixEntry_ofMatrix p M' (upper_band_of_periodic_cut hp period' cut') y (y - v)
  rw [hm, hm', matrix_representative p period, matrix_representative p period', sub_sub_cancel]
  by_cases hs : 0 ≤ (y - v) % (p : ℤ) + v
  · exact agree _ _ hs (by omega) hc₀ (by omega)
  · rw [cut _ _ (by omega) hc₀, cut' _ _ (by omega) hc₀]

/-- The matching depths and the regularity costs fit the physical two-copy horizon.
Here `I` is the pulse bound `I_*` in `eq:bounds`, which dominates `b`. -/
theorem promotion_measurement_fits {b I : ℕ} (hd : d ≤ p) (hI : b ≤ I)
    (hL : L = p + w + 1 + h + b - I) :
    max ((d : ℤ) - 1) ((L : ℤ) - h) + (p : ℤ) - 1 ≤ (2 * p + w : ℕ) := by
  have hLbound : L ≤ p + w + 1 + h := by omega
  have hfit : max ((d : ℤ) - 1) ((L : ℤ) - h) ≤ (p : ℤ) + w + 1 :=
    max_le (by omega) (by omega)
  omega

section LeadingResidual

open LeadingAverages

private theorem reduction_factor (hqg : q ∣ g) (hgp : g ∣ p) (x : ZMod p) :
    reduction (dvd_trans hqg hgp) x = reduction hqg (reduction hgp x) := by
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective x
  change ZMod.castHom (dvd_trans hqg hgp) (ZMod q) (j : ZMod p) =
    ZMod.castHom hqg (ZMod q) (ZMod.castHom hgp (ZMod g) (j : ZMod p))
  rw [map_intCast, map_intCast, map_intCast]

/-- The leading residual is unchanged after re-averaging on any promoted grid
`q ∣ g ∣ d`. Its support remains in the zero fiber and every new fiber sum is zero. -/
theorem residual_on_promoted_grid [CharZero K] [NeZero p] [NeZero g]
    (hqg : q ∣ g) (hgp : g ∣ p) (hgd : g ∣ d)
    (α : ZMod q → K) (θ f : ZMod p → K)
    (decomp : ∀ x, f x = α (reduction (dvd_trans hqg hgp) x) + θ x)
    (support : ∀ x, θ x ≠ 0 → d ∣ x.val) (total : (∑ x : ZMod p, θ x) = 0) :
    fiberResidual hgp f = θ ∧
      (∀ x, θ x ≠ 0 → reduction hgp x = 0) ∧
      (∀ a, fiberSum hgp θ a = 0) := by
  have hs (x : ZMod p) (hx : θ x ≠ 0) : reduction hgp x = 0 :=
    (reduction_eq_zero_iff hgp x).mpr (dvd_trans hgd (support x hx))
  have zero_off (x : ZMod p) (hx : reduction hgp x ≠ 0) : θ x = 0 :=
    not_not.mp (fun h ↦ hx (hs x h))
  have hθ (a : ZMod g) : fiberSum hgp θ a = 0 := by
    unfold fiberSum
    by_cases ha : a = 0
    · subst a
      rw [← total]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      exact zero_off x (fun h ↦ hx ((mem_fiber hgp).mpr h))
    · apply Finset.sum_eq_zero
      intro x hx
      apply zero_off x
      rwa [(mem_fiber hgp).mp hx]
  have hcount : (↑(p / g) : K) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    rw [← card_fiber hgp (0 : ZMod g)]
    exact Nat.ne_of_gt (Finset.card_pos.mpr ⟨0, (mem_fiber hgp).mpr (map_zero _)⟩)
  have mean (a : ZMod g) : fiberMean hgp f a = α (reduction hqg a) := by
    have he : fiberSum hgp f a =
        (∑ _ ∈ fiber hgp a, α (reduction hqg a)) + fiberSum hgp θ a := by
      unfold fiberSum
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      rw [decomp x, reduction_factor hqg hgp, (mem_fiber hgp).mp hx]
    rw [fiberMean, he, hθ a, add_zero, Finset.sum_const, card_fiber, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hcount]
  refine ⟨?_, hs, hθ⟩
  funext x
  simp only [fiberResidual, mean, decomp x, reduction_factor hqg hgp, add_sub_cancel_left]

end LeadingResidual

end PeriodPromotion
end SkewRestorationTensor
