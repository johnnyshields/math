/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.WindowReferencePivot

/-!
# `subsec:lag-row`: the high protected choice taken in order

A post pair is counted if each of its grid exponents is a high protected argument, and `κ` is the
first counted cost (`s` if there is none).

1. Below `κ` every charge at a chosen grid argument and at a private argument is zero.
2. At `κ` the counted endpoints are a finite set of actual array positions, and all their charges
   vanish through `κ + g`.  So the profiles below `g` have period `g`, and `κ ≤ e` contradicts the
   leading period.  Hence every grade with `n + v < R s` lies below `κ`: this is the `paid` family.
3. Through `κ + g`, by induction on the grade, the charges vanish at **all** chosen arguments.
-/

namespace SkewExistenceAyb.History

open Finset

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Boxes SkewExistenceAyb.Induction

variable {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N}
  {X Y : ℕ → ℕ → HField} {W' : ℤ → HField}

/-- A high protected argument. -/
def HighArg (L R y : ℕ) : Prop := L < y ∧ (¬L ∣ y ∨ R - L < y)

/-- `κ` is at most the first counted cost: no counted pair has a cost in `(γ, κ)`. -/
def FirstCounted (X : ℕ → ℕ → HField) (N R s γ L κ : ℕ) : Prop :=
  ∀ u, γ < u → u < κ → ∀ I J, I + J = R * s + u → I ≤ N → J ≤ N →
    (s ∣ I → HighArg L R (I / s)) → (s ∣ J → HighArg L R (J / s)) → X I J = 0

/-- The counted endpoints at the cost `κ`. -/
noncomputable def countedSet (X : ℕ → ℕ → HField) (N R s L κ : ℕ) : Finset ℕ := by
  classical
  exact (range (N + 1)).filter fun I => I ≤ R * s + κ ∧ R * s + κ - I ≤ N ∧
    X I (R * s + κ - I) ≠ 0 ∧ (s ∣ I → HighArg L R (I / s)) ∧
    (s ∣ R * s + κ - I → HighArg L R ((R * s + κ - I) / s))

/-- `g`, the gcd of `s` and the counted endpoints. -/
noncomputable def countedGcd (X : ℕ → ℕ → HField) (N R s L κ : ℕ) : ℕ :=
  ((countedSet X N R s L κ).gcd id).gcd s

theorem mem_countedSet {R s L κ I : ℕ} :
    I ∈ countedSet X N R s L κ ↔ I ≤ N ∧ I ≤ R * s + κ ∧ R * s + κ - I ≤ N ∧
      X I (R * s + κ - I) ≠ 0 ∧ (s ∣ I → HighArg L R (I / s)) ∧
      (s ∣ R * s + κ - I → HighArg L R ((R * s + κ - I) / s)) := by
  classical
  unfold countedSet
  rw [mem_filter, mem_range, Nat.lt_succ_iff]

/-- **Below the first counted cost.**  `short` is the part of the rows below the lag at total
under `R s + κ`. -/
theorem charges_zero_below {R s γ L κ v : ℕ}
    (γs : γ < s) (κs : κ ≤ s) (NR : N = R * s + γ) (L0 : 0 < L)
    (first : FirstCounted X N R s γ L κ)
    (short : ∀ I J, ¬s ∣ I → I < κ → R * s + γ < I + J → I + J < R * s + κ → X I J = 0)
    (f : ℕ → ZMod s → HField) (vκ : v < κ) :
    (∀ x, L < x → x ≤ R → (¬L ∣ x ∨ R - L < x) →
        ∀ r, cycleCharge (postCoeff X R s) f γ v (x * s) r = 0) ∧
      (∀ I, ¬s ∣ I → I ≤ N → ∀ r, cycleCharge (postCoeff X R s) f γ v I r = 0) := by
  have s0 : 0 < s := by omega
  constructor
  · intro x Lx xR px r
    refine sum_eq_zero fun u hu => ?_
    have um := mem_Ioc.1 hu
    have zero : postCoeff X R s u (x * s) = 0 := by
      unfold postCoeff
      split_ifs with le
      swap
      · rfl
      have two : 2 * s ≤ x * s := Nat.mul_le_mul_right s (by omega)
      have pJ : ¬s ∣ R * s + u - x * s := fun d => by
        have d' := dvd_add d (dvd_mul_left s x)
        rw [Nat.sub_add_cancel le] at d'
        have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right (dvd_mul_left s R)).1 d')
        omega
      have xN : x * s ≤ N := by
        have := Nat.mul_le_mul_right s xR
        omega
      exact first u um.1 (by omega) _ _ (by omega) xN (by omega)
        (fun _ => by rw [Nat.mul_div_cancel x s0]; exact ⟨Lx, px⟩) (fun d => absurd d pJ)
    rw [zero, zero_mul]
  · intro I pI IN r
    refine sum_eq_zero fun u hu => ?_
    have um := mem_Ioc.1 hu
    rcases eq_or_ne (postCoeff X R s u I) 0 with c | c
    · rw [c, zero_mul]
    unfold postCoeff at c
    split_ifs at c with le
    swap
    · exact absurd rfl c
    have grid : s ∣ R * s + u - I := by
      by_contra pJ
      by_cases JN : R * s + u - I ≤ N
      · exact c (first u um.1 (by omega) _ _ (by omega) IN JN (fun d => absurd d pI)
          (fun d => absurd d pJ))
      · exact c (short _ _ pI (by omega) (by omega) (by omega))
    have shift := (ZMod.natCast_eq_zero_iff _ _).2 grid
    rw [Nat.cast_sub le, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
      sub_eq_zero] at shift
    rw [← shift, add_sub_cancel_right, sub_self, mul_zero]

/-- The divisor of the counted pairs, at a genuine counted cost. -/
theorem counted_gcd_facts (H : ArrayFacts N m n (ent h.xM) X Y) {R s L κ : ℕ}
    (κs : κ < s) (ne : (countedSet X N R s L κ).Nonempty) :
    0 < countedGcd X N R s L κ ∧ countedGcd X N R s L κ ∣ s ∧ countedGcd X N R s L κ ∣ κ ∧
      κ + countedGcd X N R s L κ ≤ s ∧
      (∀ I ∈ countedSet X N R s L κ, R * s + κ - I ∈ countedSet X N R s L κ) := by
  have mate : ∀ I ∈ countedSet X N R s L κ, R * s + κ - I ∈ countedSet X N R s L κ := by
    intro I hI
    obtain ⟨IN, Ile, JN, ne, hI, hJ⟩ := mem_countedSet.1 hI
    have back : R * s + κ - (R * s + κ - I) = I := by omega
    refine mem_countedSet.2 ⟨JN, Nat.sub_le _ _, by omega, ?_, hJ, by rwa [back]⟩
    rw [back, H.X_skew]
    exact neg_ne_zero.2 ne
  have gs : countedGcd X N R s L κ ∣ s := Nat.gcd_dvd_right _ _
  have dv : ∀ I ∈ countedSet X N R s L κ, countedGcd X N R s L κ ∣ I := fun I hI =>
    (Nat.gcd_dvd_left _ _).trans (Finset.gcd_dvd hI)
  obtain ⟨I, hI⟩ := ne
  have facts := counted_divisor (R := R) (I := I) gs (dv I hI) (dv _ (mate I hI))
    (mem_countedSet.1 hI).2.1 κs
  exact ⟨Nat.pos_of_dvd_of_pos gs (by omega), gs, facts.1, facts.2, mate⟩

/-- **The counted endpoints through the window.**  All their charges vanish below `κ + g`, and
the profiles below `g` have period `g`. -/
theorem counted_window (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {R s γ e κ : ℕ} [NeZero s] (sp : s ∣ p) (aR : m / s < R) (large : 5 ≤ R)
    (γs : γ < s) (es : e < s) (γκ : γ < κ) (κs : κ < s) (NR : N = R * s + γ) (nN : n + e = N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstCounted X N R s γ (earlierGcd X R s (p / s)) κ)
    (ne : (countedSet X N R s (earlierGcd X R s (p / s)) κ).Nonempty)
    (rows : ∀ I J, ¬s ∣ I → I < s + κ → R * s + γ < I + J →
      I + J < R * s + (κ + countedGcd X N R s (earlierGcd X R s (p / s)) κ) → X I J = 0)
    (f : ℕ → ZMod s → HField)
    (read : OffJoint Y N n R e (κ + countedGcd X N R s (earlierGcd X R s (p / s)) κ - 1) f)
    (zero : ZeroCompleted n R f) :
    (∀ I J, ¬s ∣ I → I ≤ N → R * s + γ < I + J → I + J ≤ R * s + κ → X I J ≠ 0 →
        s ∣ J ∨ (I + J = R * s + κ ∧ countedGcd X N R s (earlierGcd X R s (p / s)) κ ∣ I)) ∧
      ∀ b < countedGcd X N R s (earlierGcd X R s (p / s)) κ, Function.Periodic (f b)
        (countedGcd X N R s (earlierGcd X R s (p / s)) κ : ZMod s) := by
  have H := arrayFacts data pre
  have P0 := (leadScore_facts data LD pQ lowm mN (Nat.pos_of_ne_zero (NeZero.ne s)) sp).1
  set L := earlierGcd X R s (p / s) with hL
  have L0 : 0 < L := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right _ _) P0
  obtain ⟨g0, gs, gκ, sum_le, mate⟩ := counted_gcd_facts H κs ne
  set S := countedSet X N R s L κ with hS
  set g := countedGcd X N R s L κ with hg
  have low : ∀ I J, ¬s ∣ I → I ≤ N → R * s + γ < I + J → I + J ≤ R * s + κ → X I J ≠ 0 →
      s ∣ J ∨ (I + J = R * s + κ ∧ g ∣ I) := by
    intro I J pI IN above upto nz
    by_cases pJ : s ∣ J
    · exact Or.inl pJ
    have JN : J ≤ N := by
      by_contra c
      exact nz (rows I J pI (by omega) above (by omega))
    rcases lt_or_eq_of_le upto with lt | eq
    · exact absurd (first (I + J - R * s) (by omega) (by omega) I J (by omega) IN JN
        (fun d => absurd d pI) (fun d => absurd d pJ)) nz
    have mate : R * s + κ - I = J := by omega
    have mem : I ∈ S := mem_countedSet.2 ⟨IN, by omega, by omega, by rwa [mate],
      fun d => absurd d pI, fun d => absurd (mate ▸ d) pJ⟩
    exact Or.inr ⟨eq, (Nat.gcd_dvd_left _ _).trans (Finset.gcd_dvd mem)⟩
  refine ⟨low, ?_⟩
  have post : ∀ I ∈ S, postOnly X R s γ κ I ≠ 0 := by
    intro I hI
    obtain ⟨_, Ile, _, nz, _⟩ := mem_countedSet.1 hI
    rw [postOnly, ite_eq_left γκ]
    unfold postCoeff
    rwa [ite_eq_left Ile]
  have counted : ∀ I ∈ S, ∃ J ∈ S, I + J = R * s + κ ∧ postOnly X R s γ κ I ≠ 0 ∧
      postOnly X R s γ κ J ≠ 0 := fun I hI =>
    ⟨_, mate I hI, Nat.add_sub_cancel' (mem_countedSet.1 hI).2.1, post I hI, post _ (mate I hI)⟩
  have choice : ∀ y, y * s ∈ S → L < y ∧ (¬L ∣ y ∨ R - L < y) := by
    intro y hy
    have c := (mem_countedSet.1 hy).2.2.2.2.1 (dvd_mul_left s y)
    rwa [Nat.mul_div_cancel y (Nat.pos_of_ne_zero (NeZero.ne s))] at c
  have before : ∀ I ∈ S, ∀ u < κ, postOnly X R s γ u I ≠ 0 → (I : ZMod s) = u := by
    intro I hI u uκ nz
    have uγ : γ < u := by
      by_contra c
      exact nz (ite_eq_right c)
    rw [postOnly, ite_eq_left uγ] at nz
    unfold postCoeff at nz
    split_ifs at nz with le
    swap
    · exact absurd rfl nz
    obtain ⟨IN, _, _, _, chosen, _⟩ := mem_countedSet.1 hI
    by_cases pI : s ∣ I
    · -- a chosen grid argument has no post below `κ`
      obtain ⟨y, rfl⟩ := pI
      have s0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
      have c := chosen (dvd_mul_right s y)
      have two : 2 * s ≤ s * y := by
        rw [Nat.mul_div_cancel_left y s0] at c
        rw [mul_comm s y]
        have := c.1
        exact Nat.mul_le_mul_right s (by omega)
      have pJ : ¬s ∣ R * s + u - s * y := fun d => by
        have d' := dvd_add d (dvd_mul_right s y)
        rw [Nat.sub_add_cancel le] at d'
        have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right (dvd_mul_left s R)).1 d')
        omega
      exact absurd (first u uγ uκ _ _ (by omega) IN (by omega) chosen (fun d => absurd d pJ)) nz
    · rcases low I (R * s + u - I) pI IN (by omega) (by omega) nz with d | ⟨d, _⟩
      · have shift := (ZMod.natCast_eq_zero_iff _ _).2 d
        rw [Nat.cast_sub le, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
          sub_eq_zero] at shift
        exact shift.symm
      · omega
  have zeros := window_zero_high_joint data LD pQ lowm mN pre sp aR large γs es gs gκ sum_le γκ NR
    nN grid rows low f read zero S (fun I hI => (mem_countedSet.1 hI).1) rfl counted before choice
  refine window_period (postOnly X R s γ) f S (R := R) (γ := γ) (κ := κ) rfl
    (fun u uγ I => ite_eq_right (by omega)) counted (fun I hI v vg x => ?_)
  refine Eq.trans (sum_congr rfl fun u hu => ?_) (zeros I hI v vg x)
  rw [postOnly, ite_eq_left (mem_Ioc.1 hu).1]

/-- **`κ ≤ e` is impossible**: the window would give the leading cycle a period at most `κ`. -/
theorem first_cost_gt (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {R s γ e κ : ℕ} [NeZero s] (sp : s ∣ p) (aR : m / s < R) (large : 5 ≤ R)
    (γs : γ < s) (es : e < s) (γκ : γ < κ) (κs : κ < s) (NR : N = R * s + γ) (nN : n + e = N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstCounted X N R s γ (earlierGcd X R s (p / s)) κ)
    (ne : (countedSet X N R s (earlierGcd X R s (p / s)) κ).Nonempty)
    (rows : ∀ I J, ¬s ∣ I → I < s + κ → R * s + γ < I + J →
      I + J < R * s + (κ + countedGcd X N R s (earlierGcd X R s (p / s)) κ) → X I J = 0)
    (f : ℕ → ZMod s → HField)
    (read : OffJoint Y N n R e (κ + countedGcd X N R s (earlierGcd X R s (p / s)) κ - 1) f)
    (zero : ZeroCompleted n R f)
    (least : ∀ u : ℕ, 0 < u → Function.Periodic (f 0) (u : ZMod s) → e < u) : e < κ := by
  have H := arrayFacts data pre
  obtain ⟨g0, _, gκ, _⟩ := counted_gcd_facts H κs ne
  have period := (counted_window data LD pQ lowm mN pre sp aR large γs es γκ κs NR nN grid first ne
    rows f read zero).2 0 g0
  have := least _ g0 period
  have := Nat.le_of_dvd (by omega) gκ
  omega

/-- **The charges at every chosen argument through the window**, by induction on the grade. -/
theorem window_high_all (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {R s γ e κ : ℕ} [NeZero s] (sp : s ∣ p) (aR : m / s < R) (large : 5 ≤ R)
    (γs : γ < s) (es : e < s) (γκ : γ < κ) (κs : κ < s) (NR : N = R * s + γ) (nN : n + e = N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstCounted X N R s γ (earlierGcd X R s (p / s)) κ)
    (ne : (countedSet X N R s (earlierGcd X R s (p / s)) κ).Nonempty)
    (rows : ∀ I J, ¬s ∣ I → I < s + κ → R * s + γ < I + J →
      I + J < R * s + (κ + countedGcd X N R s (earlierGcd X R s (p / s)) κ) → X I J = 0)
    (f : ℕ → ZMod s → HField)
    (read : OffJoint Y N n R e (κ + countedGcd X N R s (earlierGcd X R s (p / s)) κ - 1) f)
    (zero : ZeroCompleted n R f) :
    ∀ v < κ + countedGcd X N R s (earlierGcd X R s (p / s)) κ,
      (∀ x, earlierGcd X R s (p / s) < x → x ≤ R →
          (¬earlierGcd X R s (p / s) ∣ x ∨ R - earlierGcd X R s (p / s) < x) →
          ∀ r, cycleCharge (postCoeff X R s) f γ v (x * s) r = 0) ∧
        (∀ I, ¬s ∣ I → I ≤ N → ∀ r, cycleCharge (postCoeff X R s) f γ v I r = 0) := by
  have s0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have H := arrayFacts data pre
  have P0 := (leadScore_facts data LD pQ lowm mN s0 sp).1
  obtain ⟨g0, gs, gκ, sum_le, _⟩ := counted_gcd_facts H κs ne
  obtain ⟨low, period⟩ := counted_window data LD pQ lowm mN pre sp aR large γs es γκ κs NR nN grid
    first ne rows f read zero
  set L := earlierGcd X R s (p / s) with hL
  have L0 : 0 < L := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right _ _) P0
  set g := countedGcd X N R s L κ with hg
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  intro vg
  by_cases vκ : v < κ
  · exact charges_zero_below γs κs.le NR L0 first
      (fun I J pI Iκ above upto => rows I J pI (by omega) above (by omega)) f vκ
  obtain ⟨β, rfl⟩ : ∃ β, v = κ + β := ⟨v - κ, by omega⟩
  have βg : β < g := by omega
  have readv : OffJoint Y N n R e (κ + β) f := fun j jv => read j (by omega)
  have rows' : ∀ I J, ¬s ∣ I → I < s + κ → R * s + γ < I + J → I + J ≤ R * s + (κ + β) →
      X I J = 0 := fun I J pI Il above upto => rows I J pI Il above (by omega)
  have private_zero : ∀ w ≤ κ + β, ∀ I, ¬s ∣ I → I ≤ N → ∀ r,
      cycleCharge (postCoeff X R s) f γ w I r = 0 := by
    intro w wv I pI IN r
    by_cases wκ : w < κ
    · exact (charges_zero_below γs κs.le NR L0 first
        (fun I J pI Iκ above upto => rows I J pI (by omega) above (by omega)) f wκ).2 I pI IN r
    obtain ⟨β', rfl⟩ : ∃ β', w = κ + β' := ⟨w - κ, by omega⟩
    exact private_charge_offJoint H large γs es gs gκ sum_le γκ (show β' < g by omega) NR nN grid
      (fun I J pI Il above upto => rows' I J pI Il above (by omega)) low f
      (fun j jβ => period j (by omega)) (fun j jv => read j (by omega)) zero pI IN r
  refine ⟨fun y Ly yR py r => ?_, private_zero _ le_rfl⟩
  have two : 2 * s ≤ y * s := Nat.mul_le_mul_right s (by omega)
  have clean := protected_clean H (earlierGcd_dvd X (R := R) (s := s) (P := p / s)) (y := y) py
  have lead : ∀ z : ZMod s, z ≠ 0 → z ≠ (n : ZMod s) + (κ + β : ℕ) →
      LeadingMean X Y N n R s e (κ + β) y z := fun z z0 zt =>
    leadingMean_of_arrays data LD pQ lowm mN pre sp aR γs es (by omega) NR nN grid Ly yR z0 zt
  by_cases acting : Y (y * s) ((R - y) * s) ≠ 0 ∧
      ∃ u ∈ Ioc γ (κ + β), n + (κ + β - u) = R * s
  · obtain ⟨J0, u, cost, joint⟩ := acting
    have um := mem_Ioc.1 cost
    refine grid_joint_charge_zero H (e := e) (by omega) γs es yR NR nN grid clean f readv zero lead
      cost joint private_zero (fun w hw wu => ?_) r
    have wm := mem_Ioc.1 hw
    -- the mixed test at the earlier grade `w + δ`
    set v := κ + β - u + w with hv
    have vlt : v < κ + β := by omega
    have total : n + v = R * s + w := by omega
    have earlier := ih v vlt (by omega)
    have private_paid : cycleCharge (postCoeff X R s) f γ v ((R - y) * s + w) 0 = 0 := by
      have pJ : ¬s ∣ (R - y) * s + w := fun d => by
        have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right (dvd_mul_left s (R - y))).1 d)
        omega
      have JN : (R - y) * s + w ≤ N := by
        have := Nat.mul_le_mul_right s (show R - y + 1 ≤ R by omega)
        rw [Nat.succ_mul] at this
        omega
      exact earlier.2 _ pJ JN 0
    have corner : ∀ a ∈ Ioc γ v, postCoeff X R s a (R * s) = 0 := by
      intro a ha
      have am := mem_Ioc.1 ha
      have pa : ¬s ∣ a := fun d => by
        have := Nat.le_of_dvd (by omega) d
        omega
      unfold postCoeff
      rw [ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left, H.X_skew,
        rows a (R * s) pa (by omega) (by omega) (by omega), neg_zero]
    have δ : γ ≤ e := by omega
    have result := mixed_joint_post H (e := e) (v := v) (u := w) (y := y) (R := R) γs es wm.1
      (by omega) δ (by omega) yR NR nN total grid clean corner f (fun j jv => read j (by omega))
      zero private_paid (earlier.1 y Ly yR py 0)
    exact (mul_eq_zero.1 result).resolve_left J0
  refine grid_cycleCharge_zero_offJoint H (e := e) (by omega) γs es yR NR nN grid clean f readv
    zero (private_zero _ le_rfl) ⊥ (fun z hz x => ?_) (fun b _ _ _ _ _ => ?_)
    (fun z _ z0 zt => lead z z0 zt) r
  · rw [AddSubgroup.mem_bot.1 hz, add_zero]
  refine sum_eq_zero fun u hu => ?_
  obtain ⟨cost, joint⟩ := mem_filter.1 hu
  have J0 : Y (y * s) ((R - y) * s) = 0 := by_contra fun c => acting ⟨c, u, cost, joint⟩
  rw [J0, zero_mul]

/-- **The reference level of `U` at a grade of the window**, with `paid`, `grid_paid` and
`private_paid` all derived. -/
theorem current_table_constant_window (pair : IsNonrotationPair F B)
    (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W') (pQ : p ∣ Q)
    (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y) (mn : m < n)
    {R s γ e κ v : ℕ} [NeZero s] (sp : s ∣ p) (aR : m / s < R) (RP : R - m / s < p / s)
    (large : 5 ≤ R) (γs : γ < s) (es : e < s) (γκ : γ < κ) (κs : κ < s) (NR : N = R * s + γ)
    (nN : n + e = N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstCounted X N R s γ (earlierGcd X R s (p / s)) κ)
    (ne : (countedSet X N R s (earlierGcd X R s (p / s)) κ).Nonempty)
    (rows : ∀ I J, ¬s ∣ I → I < s + κ → R * s + γ < I + J →
      I + J < R * s + (κ + countedGcd X N R s (earlierGcd X R s (p / s)) κ) → X I J = 0)
    (f : ℕ → ZMod s → HField)
    (read : OffJoint Y N n R e (κ + countedGcd X N R s (earlierGcd X R s (p / s)) κ - 1) f)
    (zero : ZeroCompleted n R f)
    (least : ∀ u : ℕ, 0 < u → Function.Periodic (f 0) (u : ZMod s) → e < u)
    (vg : v < κ + countedGcd X N R s (earlierGcd X R s (p / s)) κ) (regular : ¬s ∣ n + v)
    (high : D = s ∨ (earlierGcd X R s (p / s) ∣ R ∧
      ∀ y, 0 < y → y < R → ¬earlierGcd X R s (p / s) ∣ y → gridJ Y R s y = 0))
    (acting : ∃ j, 0 < j ∧ j < earlierGcd X R s (p / s) ∧ gridJ Y R s (R - j) ≠ 0) :
    D = s ∧ ∀ y, 0 < y → y ≤ R →
      cycleY Y n v ((y * s : ℕ) : ℤ) = cycleY Y n v ((R * s : ℕ) : ℤ) := by
  have s0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have H := arrayFacts data pre
  have P0 := (leadScore_facts data LD pQ lowm mN s0 sp).1
  have L0 : 0 < earlierGcd X R s (p / s) := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right _ _) P0
  obtain ⟨g0, _, _, sum_le, _⟩ := counted_gcd_facts H κs ne
  have eκ := first_cost_gt data LD pQ lowm mN pre sp aR large γs es γκ κs NR nN grid first ne rows
    f read zero least
  have all := window_high_all data LD pQ lowm mN pre sp aR large γs es γκ κs NR nN grid first ne
    rows f read zero
  -- every grade with `n + w < R s` is below `e`, hence below `κ`
  have paid : ∀ w, n + w < R * s →
      (∀ x, earlierGcd X R s (p / s) < x → x ≤ R →
        (¬earlierGcd X R s (p / s) ∣ x ∨ R - earlierGcd X R s (p / s) < x) →
        ∀ r, cycleCharge (postCoeff X R s) f γ w (x * s) r = 0) ∧
      (∀ I, ¬s ∣ I → I ≤ N → ∀ r, cycleCharge (postCoeff X R s) f γ w I r = 0) := by
    intro w early
    exact charges_zero_below γs κs.le NR L0 first
      (fun I J pI Iκ above upto => rows I J pI (by omega) above (by omega)) f (by omega)
  exact current_table_constant_high pair data LD pQ lowm mN pre mn sp aR RP γs es (by omega) NR nN
    regular grid high acting f (fun j jv => read j (by omega)) zero paid (all v vg).1 (all v vg).2

/-- **The reference level of `U` with no counted post**: `κ = s`, and every charge is zero. -/
theorem current_table_constant_uncounted (pair : IsNonrotationPair F B)
    (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W') (pQ : p ∣ Q)
    (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y) (mn : m < n)
    {R s γ e v : ℕ} [NeZero s] (sp : s ∣ p) (aR : m / s < R) (RP : R - m / s < p / s)
    (γs : γ < s) (es : e < s) (vs : v < s) (NR : N = R * s + γ) (nN : n + e = N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstCounted X N R s γ (earlierGcd X R s (p / s)) s)
    (short : ∀ I J, ¬s ∣ I → I < s → R * s + γ < I + J → I + J < R * s + s → X I J = 0)
    (f : ℕ → ZMod s → HField) (read : OffJoint Y N n R e (max v (R * s - n)) f)
    (zero : ZeroCompleted n R f) (regular : ¬s ∣ n + v)
    (high : D = s ∨ (earlierGcd X R s (p / s) ∣ R ∧
      ∀ y, 0 < y → y < R → ¬earlierGcd X R s (p / s) ∣ y → gridJ Y R s y = 0))
    (acting : ∃ j, 0 < j ∧ j < earlierGcd X R s (p / s) ∧ gridJ Y R s (R - j) ≠ 0) :
    D = s ∧ ∀ y, 0 < y → y ≤ R →
      cycleY Y n v ((y * s : ℕ) : ℤ) = cycleY Y n v ((R * s : ℕ) : ℤ) := by
  have s0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have H := arrayFacts data pre
  have P0 := (leadScore_facts data LD pQ lowm mN s0 sp).1
  have L0 : 0 < earlierGcd X R s (p / s) := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right _ _) P0
  have quiet := fun w (ws : w < s) => charges_zero_below γs le_rfl NR L0 first short f ws
  exact current_table_constant_high pair data LD pQ lowm mN pre mn sp aR RP γs es vs NR nN
    regular grid high acting f read zero (fun w early => quiet w (by omega)) (quiet v vs).1
    (quiet v vs).2

end SkewExistenceAyb.History
