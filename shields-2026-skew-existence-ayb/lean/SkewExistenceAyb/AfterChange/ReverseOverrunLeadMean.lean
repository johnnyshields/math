/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.AfterChange.ReverseOverrunTransport

/-! # The old leading response at the reverse overrun

The anchor equation retains the current mixed defect.  Only after its
actual normalized value has been proved zero is the leading response isolated.
-/
namespace SkewExistenceAyb.AfterChange

open Finset SkewExistenceAyb
open SkewGluing (Diagram)
open SkewExistenceAyb.History SkewExistenceAyb.Boxes SkewExistenceAyb.Induction
open private eq_of_fitted_steps from SkewExistenceAyb.AfterChange.MeasuredPreChange

/-- Read the actual old carrier at the true anchor `H + Q`. -/
theorem overrun_anchor_read {K : Type*} [Field K] {X : ℕ → ℕ → K}
    {N H Q w : ℕ} (hH : H ≤ N) (Qm : Q ≤ N - H) :
    tabX X N H w (H + Q : ℕ) = X (N - H - Q) (Q + w) := by
  unfold tabX zent
  rw [ite_eq_left (by omega)]
  congr 1 <;> omega

/-- Positive old anchor costs outside `p` vanish by the existing normalization;
no new normalization is performed at the overrun. -/
theorem overrun_anchor_positive_off_period {X : ℕ → ℕ → HField} {N H Q p w : ℕ}
    (hH : H ≤ N) (Qm : Q ≤ N - H)
    (norm : Normalized N (N - H) Q p X)
    (w0 : 0 < w) (wH : w ≤ H) (off : ¬p ∣ w) :
    tabX X N H w (H + Q : ℕ) = 0 := by
  rw [overrun_anchor_read hH Qm]
  exact norm w w0 off (by omega)

/-- The current anchor value is also zero when the tested cost is off `p`.
This is the actual current entry, not its regular completion. -/
theorem overrun_current_anchor_zero {X : ℕ → ℕ → HField} {N H δ U r Q p : ℕ}
    (hH : H ≤ N) (hδ : δ ≤ H) (Qm : Q ≤ N - H)
    (pulse : H - δ ≤ U + r) (last : U + r ≤ H)
    (norm : Normalized N (N - H) Q p X)
    (T0 : 0 < U + r) (off : ¬p ∣ U + r) :
    tabX X N δ (U + r - (H - δ)) (H + Q : ℕ) = 0 := by
  unfold tabX zent
  rw [ite_eq_left (by omega)]
  have one : ((N : ℤ) - (H + Q : ℕ)).toNat = N - H - Q := by omega
  have two : (((H + Q : ℕ) : ℤ) + (U + r - (H - δ) : ℕ) - δ).toNat = Q + (U + r) := by omega
  rw [one, two]
  exact norm (U + r) T0 off (by omega)

/-- The non-simultaneous tested cost is also off every period divisible by `L`. -/
theorem overrun_tested_cost_off_period {L p U r : ℕ}
    (Lp : L ∣ p) (notL : ¬L ∣ U + r) : ¬p ∣ U + r :=
  fun hp => notL (Lp.trans hp)

/-- The first direct coefficient at the true anchor is genuinely nonzero. -/
theorem overrun_anchor_active
    {F G : Diagram} {N H Q t D q₀ n : ℕ} {h : Coequal F G N}
    {X Y : ℕ → ℕ → HField}
    (data : Entry h (N - H) n Q t D q₀)
    (hH : H ≤ N) (Qm : Q ≤ N - H)
    (facts : ArrayFacts N (N - H) n (ent h.xM) X Y) :
    tabX X N H 0 (H + Q : ℕ) ≠ 0 := by
  rw [overrun_anchor_read hH Qm, Nat.add_zero, facts.diag _ _ (by omega), h.ent_skew]
  exact neg_ne_zero.mpr data.activeX

/-- At the true anchor the full projected equation retains the current mixed
defect and the entire old response. Nothing is yet canceled. -/
theorem overrun_anchor_balance
    {X₀ X Y : ℕ → ℕ → HField} {N H δ U r L ρ Q j k : ℕ} [NeZero L]
    {B : ZMod L → HField}
    (facts : ArrayFacts N (N - H) N X₀ X Y)
    (hH : H ≤ N) (hδ : δ ≤ H)
    (_old : U < H - δ) (pulse : H - δ < U + r) (last : U + r < H)
    (Lm : L ∣ N - H) (LQ : L ∣ Q) (Qm : Q ≤ N - H)
    (paid : ∀ u, 0 < u → u ≤ U + r - (H - δ) → ∀ a : ℤ, tabC Y N u a = 0)
    (grid : ∀ a b, a ≤ N → b ≤ N → a + b < N - δ → X a b ≠ 0 → L ∣ a ∧ L ∣ b)
    (lift : RegularLifts L ρ (δ - (U + r - (H - δ))) N B
      (fun a => tabX X N δ (U + r - (H - δ)) a))
    (distinct : (ρ : ZMod L) ≠ ((δ - (U + r - (H - δ)) : ℕ) : ZMod L))
    (sum : H + Q + j + k = N + (δ - (U + r - (H - δ))))
    (j0 : 0 < j) (jN : j < N) (k0 : 0 < k) (kN : k < N)
    (jp : (j : ZMod L) ≠ ρ) (kp : (k : ZMod L) ≠ ρ)
    (je : (j : ZMod L) ≠ ((δ - (U + r - (H - δ)) : ℕ) : ZMod L))
    (ke : (k : ZMod L) ≠ ((δ - (U + r - (H - δ)) : ℕ) : ZMod L))
    (readBj : tabC Y N 0 j = B j) (readBk : tabC Y N 0 k = B k) :
    (tabX X N δ (U + r - (H - δ)) (H + Q : ℕ) -
        tabX X N δ (U + r - (H - δ)) ρ) * (B j + B k) +
      ∑ w ∈ range (H - δ), tabX X N H w (H + Q : ℕ) *
        (tabC Y N (U + r - w) j -
          tabC Y N (U + r - w) ((j : ℤ) + Q + w)) = 0 := by
  have sδ : U + r - (H - δ) ≤ δ := by omega
  have im : ((H + Q : ℕ) : ZMod L) = ρ := by
    have mzero : ((N - H : ℕ) : ZMod L) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 Lm
    have qzero : ((Q : ℕ) : ZMod L) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 LQ
    have nn : ((N - H : ℕ) : ZMod L) + H = N := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hH]
    rw [mzero, zero_add] at nn
    rw [Nat.cast_add, qzero, add_zero, nn, lift.center]
  have eq := overrun_one_mixed_old_balance facts hδ sδ paid lift distinct sum (by omega) im
    j0 jN k0 kN jp kp je ke readBj readBk
  have jp' : (j : ZMod L) ≠ N := by rw [lift.center]; exact jp
  have kp' : (k : ZMod L) ≠ N := by rw [lift.center]; exact kp
  rw [overrun_old_mixed_difference facts hH hδ sδ (NeZero.pos L) grid sum jN.le kN.le jp' kp'] at eq
  have grade : H - δ + (U + r - (H - δ)) = U + r := by omega
  rw [grade] at eq
  have shift : ∀ w : ℕ, (j : ℤ) + (H + Q : ℕ) - H + w = (j : ℤ) + Q + w := by
    intro w
    push_cast
    ring
  simp_rw [shift] at eq
  exact eq

/-- At the true nonzero anchor the current mixed value vanishes by the old
normalization. Earlier positive-cost comparisons then force the actual `Q`-step
at the tested grade, without assuming that step or homogeneous cancellation. -/
theorem overrun_anchor_Q_step
    {X₀ X Y : ℕ → ℕ → HField} {N H δ U r L ρ Q p j k : ℕ} [NeZero L]
    {B : ZMod L → HField}
    (facts : ArrayFacts N (N - H) N X₀ X Y)
    (hH : H ≤ N) (hδ : δ ≤ H) (δL : δ < L)
    (old : U < H - δ) (pulse : H - δ < U + r) (last : U + r < H)
    (notL : ¬L ∣ U + r) (Lp : L ∣ p)
    (Lm : L ∣ N - H) (LQ : L ∣ Q) (Qm : Q ≤ N - H)
    (norm : Normalized N (N - H) Q p X)
    (anchorActive : tabX X N H 0 (H + Q : ℕ) ≠ 0)
    (paid : ∀ u, 0 < u → u ≤ U + r - (H - δ) → ∀ a : ℤ, tabC Y N u a = 0)
    (grid : ∀ a b, a ≤ N → b ≤ N → a + b < N - δ → X a b ≠ 0 → L ∣ a ∧ L ∣ b)
    (lift : RegularLifts L ρ (δ - (U + r - (H - δ))) N B
      (fun a => tabX X N δ (U + r - (H - δ)) a))
    (distinct : (ρ : ZMod L) ≠ ((δ - (U + r - (H - δ)) : ℕ) : ZMod L))
    (sum : H + Q + j + k = N + (δ - (U + r - (H - δ))))
    (j0 : 0 < j) (jN : j < N) (k0 : 0 < k) (kN : k < N)
    (jp : (j : ZMod L) ≠ ρ) (kp : (k : ZMod L) ≠ ρ)
    (je : (j : ZMod L) ≠ ((δ - (U + r - (H - δ)) : ℕ) : ZMod L))
    (ke : (k : ZMod L) ≠ ((δ - (U + r - (H - δ)) : ℕ) : ZMod L))
    (readBj : tabC Y N 0 j = B j) (readBk : tabC Y N 0 k = B k)
    (positiveCompare : ∀ w, 0 < w → w < H - δ → p ∣ w →
      tabX X N H w (H + Q : ℕ) ≠ 0 →
      tabC Y N (U + r - w) j = tabC Y N (U + r - w) ((j : ℤ) + Q + w)) :
    tabC Y N (U + r) j = tabC Y N (U + r) ((j : ℤ) + Q) := by
  let s := U + r - (H - δ)
  have eta0 : 0 < δ - s := by dsimp [s]; omega
  have etaL : δ - s < L := by omega
  have firstZero := overrun_first_mixed_value_zero lift eta0 etaL distinct
  have currentZero : tabX X N δ s (H + Q : ℕ) = 0 :=
    overrun_current_anchor_zero hH hδ Qm (by omega) (by omega) norm (by omega)
      (overrun_tested_cost_off_period Lp notL)
  have eq := overrun_anchor_balance facts hH hδ old pulse last Lm LQ Qm paid grid lift
    distinct sum j0 jN k0 kN jp kp je ke readBj readBk
  change (tabX X N δ s (H + Q : ℕ) - tabX X N δ s ρ) * (B j + B k) + _ = 0 at eq
  change tabX X N δ s ρ = 0 at firstZero
  rw [currentZero, firstZero, sub_self, zero_mul, zero_add] at eq
  have h0 : 0 ∈ range (H - δ) := mem_range.mpr (by omega)
  rw [sum_eq_single_of_mem 0 h0] at eq
  · simp only [Nat.sub_zero, Nat.cast_zero, add_zero] at eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left anchorActive)
  · intro w hw ne
    have wold := mem_range.mp hw
    have w0 : 0 < w := Nat.pos_of_ne_zero ne
    by_cases hp : p ∣ w
    · by_cases active : tabX X N H w (H + Q : ℕ) = 0
      · rw [active, zero_mul]
      · rw [positiveCompare w w0 wold hp active, sub_self, mul_zero]
    · rw [overrun_anchor_positive_off_period hH Qm norm w0 (by omega) hp, zero_mul]

/-- On the independently measured small-grade range, the earlier positive terms
at the anchor are paid by `pre_change_period`, yielding the actual tested-grade
`Q`-step. The range and fitting assumptions are explicit. -/
theorem overrun_anchor_Q_step_from_measured_small
    {F G : Diagram} {N H δ U r d L ρ Q p P j k t D q₀ l a g : ℕ}
    {h : Coequal F G N} {X Y : ℕ → ℕ → HField} {A : ℤ → HField}
    [NeZero L] {B : ZMod L → HField}
    (data : Entry h (N - H) N Q t D q₀)
    (LD : LeadingData h (N - H) N p l A)
    (pQ : p ∣ Q) (low : 2 * Q + p ≤ N - H)
    (pre : Prepared h (N - H) Q p X Y)
    (hH : H ≤ N) (hδ : δ ≤ H) (δd : δ < d) (dL : d ≤ L)
    (old : U < H - δ) (pulse : H - δ < U + r) (last : U + r < H)
    (LU : L ∣ U) (r0 : 0 < r) (rL : r < L) (dN : d ∣ N)
    (Qm : Q ≤ N - H)
    (divisor : directPrefixDivisor X (N - H) p (H - δ) = P)
    (LP : L ∣ P) (Lm : L ∣ N - H)
    (gP : g ∣ P) (gH : g ∣ H) (ag : a ∣ g) (g0 : 0 < g) (gap : a + δ ≤ g)
    (paid : ∀ u, 0 < u → u < r → ∀ b c,
      b + c = N + u → Y b c ≠ 0 → d ∣ b ∧ d ∣ c)
    (activeMax : ∀ w < H - δ, tabX X N H w (H + Q : ℕ) ≠ 0 → w ≤ U)
    (small : ∀ w, 0 < w → w < H - δ → p ∣ w →
      tabX X N H w (H + Q : ℕ) ≠ 0 → U + r - w < a)
    (fit : ∀ w, 0 < w → w < H - δ → p ∣ w →
      tabX X N H w (H + Q : ℕ) ≠ 0 →
      (j : ℤ) + (U + r - w : ℕ) ≤ N ∧
      (j : ℤ) + Q + w + (U + r - w : ℕ) ≤ N)
    (lift : RegularLifts L ρ (δ - (U + r - (H - δ))) N B
      (fun z => tabX X N δ (U + r - (H - δ)) z))
    (distinct : (ρ : ZMod L) ≠ ((δ - (U + r - (H - δ)) : ℕ) : ZMod L))
    (sum : H + Q + j + k = N + (δ - (U + r - (H - δ))))
    (j0 : 0 < j) (jN : j < N) (k0 : 0 < k) (kN : k < N)
    (jp : (j : ZMod L) ≠ ρ) (kp : (k : ZMod L) ≠ ρ)
    (je : (j : ZMod L) ≠ ((δ - (U + r - (H - δ)) : ℕ) : ZMod L))
    (ke : (k : ZMod L) ≠ ((δ - (U + r - (H - δ)) : ℕ) : ZMod L))
    (readBj : tabC Y N 0 j = B j) (readBk : tabC Y N 0 k = B k) :
    tabC Y N (U + r) j = tabC Y N (U + r) ((j : ℤ) + Q) := by
  have facts := arrayFacts data pre
  have bounds := overrun_bounds_and_not_multiple hδ δd dL old last pulse LU r0 rL
  have Pp : P ∣ p := by rw [← divisor]; exact Nat.gcd_dvd_left _ _
  have Lp : L ∣ p := LP.trans Pp
  have LQ : L ∣ Q := Lp.trans pQ
  have grid := reverse_overrun_old_grid_of_counted hH hδ facts.X_skew divisor LP
  have paid' : ∀ u, 0 < u → u ≤ U + r - (H - δ) → ∀ z : ℤ, tabC Y N u z = 0 :=
    reverse_prefix_paid_of_grid dN bounds.2.2.1
      (fun u u0 us => paid u u0 (us.trans_lt bounds.2.2.2.2.1))
  have div' : directPrefixDivisor X (N - H) p (N - (N - H) - δ) = P := by
    simpa only [Nat.sub_sub_self hH] using divisor
  have gH' : g ∣ N - (N - H) := by simpa only [Nat.sub_sub_self hH] using gH
  apply overrun_anchor_Q_step facts hH hδ (by omega) old pulse last bounds.2.2.2.2.2.2
    Lp Lm LQ Qm pre.2 (overrun_anchor_active data hH Qm facts) paid' grid lift distinct
    sum j0 jN k0 kN jp kp je ke readBj readBk
  intro w w0 wold pw active
  have grade := overrun_positive_old_partner_bounds hδ old pulse last r0 (NeZero.pos L)
    bounds.2.2.2.1 wold w0 (activeMax w wold active) (Lp.trans pw)
  have ⟨xN, yN⟩ := fit w w0 wold pw active
  have Pd : (P : ℤ) ∣ (((j : ℤ) + Q + w) - j) := by
    have d : P ∣ Q + w := dvd_add (Pp.trans pQ) (Pp.trans pw)
    have e : (P : ℤ) ∣ ((Q + w : ℕ) : ℤ) := by exact_mod_cast d
    convert e using 1
    push_cast
    ring
  exact pre_change_period data LD pQ low (Nat.sub_le N H) pre div'
    (by simpa only [Nat.sub_sub_self hH] using (show δ < H by omega))
    gP gH' ag g0 gap (U + r - w) grade.1 (small w w0 wold pw active)
    j ((j : ℤ) + Q + w) (by omega) xN (by positivity) yN Pd

/-- A tested `Q`-step on positive natural sites gives the corresponding
integer step on a private fitted class. The literal axis is not inferred. -/
theorem overrun_Q_step_on_private_class {K : Type*} [Field K]
    {V : ℤ → K} {L Q : ℕ} {b Kmax : ℤ}
    (privateClass : ¬(L : ℤ) ∣ b)
    (measured : ∀ j : ℕ, 0 < j → (j : ℤ) + Q ≤ Kmax → (L : ℤ) ∣ (j : ℤ) - b →
      V ((j : ℤ) + Q) = V j) :
    ∀ x : ℤ, 0 ≤ x → x + Q ≤ Kmax → (L : ℤ) ∣ x - b →
      V (x + Q) = V x := by
  intro x x0 xN cls
  have xpos : 0 < x := by
    by_contra no
    have xz : x = 0 := by omega
    apply privateClass
    have h : (L : ℤ) ∣ -b := by simpa only [xz, zero_sub] using cls
    exact dvd_neg.mp h
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le xpos.le
  exact measured j (by omega) xN cls

/-- A complete fitted `L`-class of an independently established `Q=L*M`
step transports every `L`-multiple shift by a permutation of its actual
representatives. No `P`-step at the tested grade is assumed. -/
theorem overrun_leading_orbit_transport
    {Y : ℕ → ℕ → HField} {N T L M : ℕ} [NeZero M]
    (L0 : 0 < L) (b shift : ℤ)
    (step : ∀ x : ℤ, 0 ≤ x → x + (L * M : ℕ) ≤ (N : ℤ) - T →
      (L : ℤ) ∣ x - b →
      tabC Y N T (x + (L * M : ℕ)) = tabC Y N T x)
    (fit : ∀ z : ZMod M, 0 ≤ b + (L : ℤ) * z.val ∧
      b + (L : ℤ) * z.val ≤ (N : ℤ) - T ∧
      0 ≤ b + (L : ℤ) * z.val + L * shift ∧
      b + (L : ℤ) * z.val + L * shift ≤ (N : ℤ) - T) :
    ∃ f : ZMod M → HField, ∃ a : ZMod M, ∀ z,
      tabC Y N T (b + (L : ℤ) * z.val) = f z ∧
      tabC Y N T (b + (L : ℤ) * z.val + L * shift) = f (z + a) := by
  let site : ZMod M → ℤ := fun z => b + (L : ℤ) * z.val
  let f : ZMod M → HField := fun z => tabC Y N T (site z)
  let masked : ℤ → HField := fun x =>
    if (L : ℤ) ∣ x - b then tabC Y N T x else 0
  have Q0 : (0 : ℤ) < (L * M : ℕ) := by
    exact_mod_cast Nat.mul_pos L0 (NeZero.pos M)
  have period : ∀ x, 0 ≤ x → x + (L * M : ℕ) ≤ (N : ℤ) - T →
      masked (x + (L * M : ℕ)) = masked x := by
    intro x x0 xN
    have equiv : ((L : ℤ) ∣ x + (L * M : ℕ) - b) ↔ (L : ℤ) ∣ x - b := by
      have div : (L : ℤ) ∣ ((L * M : ℕ) : ℤ) := by
        exact_mod_cast (dvd_mul_right L M)
      have eq : x + (L * M : ℕ) - b = (x - b) + (L * M : ℕ) := by ring
      rw [eq]
      constructor
      · intro h
        have e := dvd_sub h div
        simpa only [add_sub_cancel_right] using e
      · intro h
        exact dvd_add h div
    dsimp only [masked]
    by_cases on : (L : ℤ) ∣ x - b
    · rw [ite_eq_left on, ite_eq_left (equiv.mpr on)]
      exact step x x0 xN on
    · rw [ite_eq_right on, ite_eq_right (fun e => on (equiv.mp e))]
  refine ⟨f, (shift : ZMod M), fun z => ⟨rfl, ?_⟩⟩
  let z' : ZMod M := z + shift
  have castzero : (((z.val : ℤ) + shift - (z'.val : ℤ) : ℤ) : ZMod M) = 0 := by
    dsimp [z']
    push_cast
    simp
  have d : (M : ℤ) ∣ (z.val : ℤ) + shift - z'.val :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp castzero
  obtain ⟨k, hk⟩ := d
  have div : ((L * M : ℕ) : ℤ) ∣ (site z + L * shift) - site z' := by
    refine ⟨k, ?_⟩
    dsimp [site]
    linear_combination (L : ℤ) * hk
  have sz := fit z
  have sz' := fit z'
  have leftOn : (L : ℤ) ∣ site z' - b := by
    dsimp [site]
    exact ⟨z'.val, by ring⟩
  have rightOn : (L : ℤ) ∣ site z + L * shift - b := by
    dsimp [site]
    exact ⟨(z.val : ℤ) + shift, by ring⟩
  have compare := eq_of_fitted_steps (f := masked) Q0 period
    sz'.1 sz'.2.1 sz.2.2.1 sz.2.2.2 div
  dsimp only [masked] at compare
  rw [ite_eq_left leftOn, ite_eq_left rightOn] at compare
  exact compare.symm

/-- The old leading response has zero mean over the whole fitted `Q`-orbit
once its actual `Q`-step on that `L`-class is known. -/
theorem overrun_leading_mean_of_Q_step
    {X Y : ℕ → ℕ → HField} {N H T L M i : ℕ} [NeZero M]
    (L0 : 0 < L) (b shift : ℤ)
    (step : ∀ x : ℤ, 0 ≤ x → x + (L * M : ℕ) ≤ (N : ℤ) - T →
      (L : ℤ) ∣ x - b →
      tabC Y N T (x + (L * M : ℕ)) = tabC Y N T x)
    (fit : ∀ z : ZMod M, 0 ≤ b + (L : ℤ) * z.val ∧
      b + (L : ℤ) * z.val ≤ (N : ℤ) - T ∧
      0 ≤ b + (L : ℤ) * z.val + L * shift ∧
      b + (L : ℤ) * z.val + L * shift ≤ (N : ℤ) - T) :
    ∑ z : ZMod M, tabX X N H 0 i *
      (tabC Y N T (b + (L : ℤ) * z.val) -
       tabC Y N T (b + (L : ℤ) * z.val + L * shift)) = 0 := by
  obtain ⟨f, a, readings⟩ := overrun_leading_orbit_transport L0 b shift step fit
  simp_rw [(readings _).1, (readings _).2, ← mul_sum]
  rw [sum_sub_distrib, show ∑ z : ZMod M, f (z + a) = ∑ z : ZMod M, f z from
    Equiv.sum_comp (Equiv.addRight a) f, sub_self, mul_zero]

/-- The anchor `Q`-steps on a positive private class pay the cost-zero mean on
that complete fitting orbit, even when the mixed carrier shift is not a
multiple of `Q`. -/
theorem overrun_leading_mean_of_anchor_steps
    {X Y : ℕ → ℕ → HField} {N H T L M i : ℕ} [NeZero M]
    (L0 : 0 < L) (b shift : ℤ) (privateClass : ¬(L : ℤ) ∣ b)
    (measured : ∀ j : ℕ, 0 < j → (j : ℤ) + (L * M : ℕ) ≤ (N : ℤ) - T →
      (L : ℤ) ∣ (j : ℤ) - b →
      tabC Y N T ((j : ℤ) + (L * M : ℕ)) = tabC Y N T j)
    (fit : ∀ z : ZMod M, 0 ≤ b + (L : ℤ) * z.val ∧
      b + (L : ℤ) * z.val ≤ (N : ℤ) - T ∧
      0 ≤ b + (L : ℤ) * z.val + L * shift ∧
      b + (L : ℤ) * z.val + L * shift ≤ (N : ℤ) - T) :
    ∑ z : ZMod M, tabX X N H 0 i *
      (tabC Y N T (b + (L : ℤ) * z.val) -
       tabC Y N T (b + (L : ℤ) * z.val + L * shift)) = 0 := by
  apply overrun_leading_mean_of_Q_step L0 b shift _ fit
  exact overrun_Q_step_on_private_class privateClass measured

end SkewExistenceAyb.AfterChange
