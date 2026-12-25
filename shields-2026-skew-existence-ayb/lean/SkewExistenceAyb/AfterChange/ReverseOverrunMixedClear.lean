/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.AfterChange.ReverseOverrunLifts

/-! # Mixed clearance at the positive reverse overrun

The actual mixed leading value is never replaced by its completed cycle value.
-/
namespace SkewExistenceAyb.AfterChange

open Finset SkewExistenceAyb

/-- The completed regular component is invariant under its center and blank on
its short initial strip. This holds also for the identically zero completion. -/
theorem overrun_centered_completion {K : Type*} [Field K] [CharZero K]
    {L ρ η N : ℕ} [NeZero L] {B : ZMod L → K} {x : ℕ → K}
    (h : RegularLifts L ρ η N B x) :
    ∃ F : ZMod L → K,
      (∀ i : ℕ, 0 < i → i < N → (i : ZMod L) ≠ ρ → (i : ZMod L) ≠ η → F i = x i) ∧
      (∀ a, F (ρ + η - a) = -F a) ∧
      Function.Periodic F (ρ : ZMod L) ∧
      (∀ a : ℕ, a ≤ η → F a = 0) ∧
      (∀ i j k, i + j + k = (ρ : ZMod L) + η →
        F i * (B j + B k) + F j * (B k + B i) + F k * (B i + B j) = 0) := by
  obtain ⟨F, fit, odd, cycle, failure⟩ := h.first_failure
  refine ⟨F, fit, odd, ?_, ?_, cycle⟩
  · by_cases z : F = 0
    · rw [z]; intro a; rfl
    · obtain ⟨q, _, _, _, qρ, _, per, _, _⟩ := failure z
      exact (per _).2 qρ
  · by_cases z : F = 0
    · rw [z]; intro a _; rfl
    · obtain ⟨q, _, _, _, _, _, _, blank, _⟩ := failure z
      exact blank

/-- In the positive-reach case the actual first mixed representative is zero.
This uses the completed component's proper period and the genuine zero lift. -/
theorem overrun_first_mixed_value_zero {K : Type*} [Field K] [CharZero K]
    {L ρ η N : ℕ} [NeZero L] {B : ZMod L → K} {x : ℕ → K}
    (h : RegularLifts L ρ η N B x) (η0 : 0 < η) (ηL : η < L)
    (distinct : (ρ : ZMod L) ≠ η) : x ρ = 0 := by
  by_cases ρzero : (ρ : ZMod L) = 0
  · have ρeq : ρ = 0 := Nat.eq_zero_of_dvd_of_lt
      ((ZMod.natCast_eq_zero_iff ρ L).1 ρzero) h.rho_lt
    rw [ρeq]
    exact h.zero 0 (Or.inl (by omega))
  obtain ⟨F, fit, odd, Frho, eqs⟩ := h.exists_completion
  by_cases Fzero : F = 0
  · rw [Fzero] at Frho
    simpa only [Pi.zero_apply, ite_eq_right distinct] using Frho.symm
  have odd' : ∀ a, F ((ρ : ZMod L) - -(η : ZMod L) - a) = -F a := by
    intro a
    simpa only [sub_neg_eq_add] using odd a
  obtain ⟨q, _, _, _, qρ, per, _⟩ := completion_separation B F (ρ : ZMod L) (-(η : ZMod L))
    h.odd odd' Fzero h.least (fun a b c sum ha hb hc =>
      eqs a b c (by simpa only [sub_neg_eq_add] using sum) ha hb hc)
  have pρ : Function.Periodic F (ρ : ZMod L) := (per _).2 qρ
  have eta_ne : (η : ZMod L) ≠ 0 := fun e => by
    have := (ZMod.natCast_eq_zero_iff η L).1 e
    exact (not_le_of_gt ηL) (Nat.le_of_dvd η0 this)
  have xL : x L = 0 := h.x_period_zero ρzero eta_ne
  have FL : F 0 = 0 := by
    have val := fit L (NeZero.pos L) (by have := h.long; omega)
      (by rw [ZMod.natCast_self]; exact Ne.symm ρzero)
      (by rw [ZMod.natCast_self]; exact Ne.symm eta_ne)
    rwa [ZMod.natCast_self, xL] at val
  have Fρ : F ρ = 0 := by
    have e := pρ 0
    simpa only [zero_add, FL] using e
  rw [Frho, ite_eq_right distinct] at Fρ
  exact Fρ

/-- At a one-mixed triple whose two private partners avoid the other exceptional
class, they are actual opposite values. Thus any discrepancy of the true mixed
leading value from its completion has zero weighted product. -/
theorem overrun_mixed_leading_clear_regular {K : Type*} [Field K] [CharZero K]
    {L ρ η N : ℕ} [NeZero L] {B : ZMod L → K} {x : ℕ → K}
    (h : RegularLifts L ρ η N B x) {i j k : ℕ}
    (sum : i + j + k = N + η)
    (im : (i : ZMod L) = ρ)
    (j0 : 0 < j) (jN : j < N) (k0 : 0 < k) (kN : k < N)
    (jp : (j : ZMod L) ≠ ρ) (kp : (k : ZMod L) ≠ ρ)
    (je : (j : ZMod L) ≠ η) (ke : (k : ZMod L) ≠ η)
    (actualMixed : K) : (actualMixed - B i) * (x j + x k) = 0 := by
  obtain ⟨F, fit, odd, per, _, _⟩ := overrun_centered_completion h
  have sumZ : (i : ZMod L) + j + k = (ρ : ZMod L) + η := by
    have z := congrArg (fun t : ℕ => (t : ZMod L)) sum
    simpa only [Nat.cast_add, h.center] using z
  have kz : (k : ZMod L) = (η : ZMod L) - j := by
    rw [im] at sumZ
    linear_combination sumZ
  have fk : F k = -F j := by
    rw [kz]
    have e := odd j
    have p := per ((η : ZMod L) - j)
    have eq : ((η : ZMod L) - j) + ρ = ρ + η - j := by ring
    rw [eq, e] at p
    exact p.symm
  rw [← fit j j0 jN jp je, ← fit k k0 kN kp ke, fk, add_neg_cancel, mul_zero]

/-- Once all actual mixed carrier entries are cleared, the regular completion
agrees with the actual layer at both exceptional classes and at the axes. -/
theorem overrun_completion_of_mixed_zero {K : Type*} [Field K] [CharZero K]
    {L ρ η N : ℕ} [NeZero L] {B : ZMod L → K} {x : ℕ → K}
    (h : RegularLifts L ρ η N B x)
    (mixedZero : ∀ a, a ≤ N → (a : ZMod L) = ρ → x a = 0) :
    ∃ F : ZMod L → K,
      (∀ a ≤ N, F a = x a) ∧
      (∀ a, F (ρ + η - a) = -F a) ∧ Function.Periodic F (ρ : ZMod L) ∧
      (∀ a b c, a + b + c = (ρ : ZMod L) + η →
        F a * (B b + B c) + F b * (B c + B a) + F c * (B a + B b) = 0) := by
  obtain ⟨F, fit, odd, per, blank, cycle⟩ := overrun_centered_completion h
  have F0 : F 0 = 0 := by simpa using blank 0 (Nat.zero_le η)
  have Fρ : F ρ = 0 := by
    have e := per 0
    simpa only [zero_add, F0] using e
  have Fη : F η = 0 := blank η le_rfl
  refine ⟨F, ?_, odd, per, cycle⟩
  intro a aN
  by_cases az : a = 0
  · subst a
    simpa only [Nat.cast_zero, F0] using (h.zero 0 (Or.inl (Nat.zero_le η))).symm
  by_cases am : (a : ZMod L) = ρ
  · rw [am, Fρ, mixedZero a aN am]
  by_cases ae : (a : ZMod L) = η
  · have xa : x a = 0 := by
      by_cases lo : a ≤ η
      · exact h.zero a (Or.inl lo)
      have aaN : a < N := by
        by_contra no
        have eq : a = N := by omega
        subst a
        exact am h.center
      have mirror : ((N + η - a : ℕ) : ZMod L) = ρ := by
        rw [Nat.cast_sub (by omega : a ≤ N + η), Nat.cast_add, h.center, ae]
        ring
      have mz := mixedZero (N + η - a) (by omega) mirror
      have e := h.skew a (by omega) (by omega)
      rw [mz, add_zero] at e
      exact e
    rw [ae, Fη, xa]
  have a0 : 0 < a := Nat.pos_of_ne_zero az
  have aN' : a < N := by
    by_contra no
    have az : a = N := by omega
    subst a
    exact am h.center
  exact fit a a0 aN' am ae

/-- Once the mixed carrier class has been cleared, both weighted discrepancies
vanish for arbitrary fitting partners, including exceptional residues and axes. -/
theorem overrun_weighted_clearance_of_mixed_zero {K : Type*} [Field K] [CharZero K]
    {L ρ η N : ℕ} [NeZero L] {B : ZMod L → K} {x : ℕ → K}
    (h : RegularLifts L ρ η N B x)
    (mixedZero : ∀ a, a ≤ N → (a : ZMod L) = ρ → x a = 0)
    {i j k : ℕ} (sum : i + j + k = N + η)
    (iN : i ≤ N) (jN : j ≤ N) (kN : k ≤ N) (im : (i : ZMod L) = ρ)
    (actualMixed : K) :
    (x i - x ρ) * (B j + B k) = 0 ∧
      (actualMixed - B i) * (x j + x k) = 0 := by
  obtain ⟨F, actual, odd, per, _⟩ := overrun_completion_of_mixed_zero h mixedZero
  have rhoN : ρ ≤ N := by have := h.rho_lt; have := h.long; omega
  have xρ : x ρ = 0 := mixedZero ρ rhoN rfl
  have xi : x i = 0 := mixedZero i iN im
  have bc : (k : ZMod L) = (η : ZMod L) - j := by
    have e := congrArg (fun t : ℕ => (t : ZMod L)) sum
    simp only [Nat.cast_add, h.center] at e
    rw [im] at e
    linear_combination e
  have opp : F k = -F j := by
    rw [bc]
    have e := odd j
    have p := per ((η : ZMod L) - j)
    have eq : ((η : ZMod L) - j) + ρ = ρ + η - j := by ring
    rw [eq, e] at p
    exact p.symm
  have zero : x j + x k = 0 := by rw [← actual j jN, ← actual k kN, opp, add_neg_cancel]
  rw [xi, xρ, sub_self, zero_mul, zero, mul_zero]
  exact ⟨rfl, rfl⟩

/-- Clearing the actual mixed carrier class is enough for the homogeneous
equation on every fitting triple, including two or three mixed legs.
The actual leading values on that class remain unrestricted. -/
theorem overrun_all_placements_of_mixed_zero {K : Type*} [Field K] [CharZero K]
    {L ρ η N : ℕ} [NeZero L] {B : ZMod L → K} {x : ℕ → K}
    (h : RegularLifts L ρ η N B x)
    (mixedZero : ∀ a, a ≤ N → (a : ZMod L) = ρ → x a = 0)
    {Y X : ℕ → ℕ → K} {δ s i j k : ℕ}
    (sum : i + j + k = N + η) (iN : i ≤ N) (jN : j ≤ N) (kN : k ≤ N)
    (readB : ∀ a, 0 < a → a < N → (a : ZMod L) ≠ ρ → tabC Y N 0 a = B a)
    (readX : ∀ a ∈ ({i, j, k} : Finset ℕ), tabX X N δ s a = x a) :
    Terminal.cyc (fun a b c => tabC Y N 0 a *
      (tabX X N δ s b + tabX X N δ s c)) i j k = 0 := by
  obtain ⟨F, actual, odd, per, cycle⟩ := overrun_completion_of_mixed_zero h mixedZero
  have zsum : (i : ZMod L) + j + k = (ρ : ZMod L) + η := by
    have z := congrArg (fun t : ℕ => (t : ZMod L)) sum
    simpa only [Nat.cast_add, h.center] using z
  have core := cycle i j k zsum
  rw [actual i iN, actual j jN, actual k kN] at core
  have transfer {a b c : ℕ} (aN : a ≤ N) (bN : b ≤ N) (cN : c ≤ N)
      (ss : a + b + c = N + η) :
      tabC Y N 0 a * (x b + x c) = B a * (x b + x c) := by
    by_cases am : (a : ZMod L) = ρ
    · have bc : (c : ZMod L) = (η : ZMod L) - b := by
        have e := congrArg (fun t : ℕ => (t : ZMod L)) ss
        simp only [Nat.cast_add, h.center] at e
        rw [am] at e
        linear_combination e
      have opp : F c = -F b := by
        rw [bc]
        have e := odd b
        have p := per ((η : ZMod L) - b)
        have eq : ((η : ZMod L) - b) + ρ = ρ + η - b := by ring
        rw [eq, e] at p
        exact p.symm
      have zero : x b + x c = 0 := by rw [← actual b bN, ← actual c cN, opp, add_neg_cancel]
      rw [zero, mul_zero, mul_zero]
    · by_cases az : a = 0
      · subst a
        have xb : x b + x c = 0 := by
          by_cases blo : b ≤ η
          · have cN' : N ≤ c := by omega
            rw [h.zero b (Or.inl blo), h.zero c (Or.inr cN'), add_zero]
          · by_cases beq : b = N
            · have ceq : c = η := by omega
              rw [beq, ceq, h.zero N (Or.inr le_rfl), h.zero η (Or.inl le_rfl), add_zero]
            · have bN' : b < N := lt_of_le_of_ne bN beq
              have cEq : c = N + η - b := by omega
              have e := h.skew b (by omega) bN'
              rwa [← cEq] at e
        rw [xb, mul_zero, mul_zero]
      · have aN' : a < N := by
          by_contra no
          have eq : a = N := by omega
          subst a
          exact am h.center
        rw [readB a (Nat.pos_of_ne_zero az) aN' am]
  have ti := transfer iN jN kN sum
  have tj := transfer jN kN iN (by omega)
  have tk := transfer kN iN jN (by omega)
  have xi := readX i (by simp)
  have xj := readX j (by simp)
  have xk := readX k (by simp)
  dsimp only [Terminal.cyc]
  rw [xi, xj, xk, ti, tj, tk]
  linear_combination core

/-- Nonzero tested multipliers at each mixed carrier site turn the weighted
clearance into actual mixed-zero clearance, including sites at the axes. -/
theorem overrun_mixed_zero_of_weighted_tests {K : Type*} [Field K] [CharZero K]
    {L ρ η N : ℕ} [NeZero L] {B : ZMod L → K} {x : ℕ → K}
    (h : RegularLifts L ρ η N B x) (η0 : 0 < η) (ηL : η < L)
    (distinct : (ρ : ZMod L) ≠ η)
    (tests : ∀ a, a ≤ N → (a : ZMod L) = ρ →
      ∃ c : K, c ≠ 0 ∧ (x a - x ρ) * c = 0) :
    ∀ a, a ≤ N → (a : ZMod L) = ρ → x a = 0 := by
  have ρzero := overrun_first_mixed_value_zero h η0 ηL distinct
  intro a aN am
  obtain ⟨c, cn, eq⟩ := tests a aN am
  rw [ρzero, sub_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_right cn

/-- A nonzero weighted test at every mixed site extends cancellation from the
one-mixed case to all fitting triples, without equating true leading mixed values
to the completed cycle. -/
theorem overrun_all_placements_of_weighted_tests {K : Type*} [Field K] [CharZero K]
    {L ρ η N : ℕ} [NeZero L] {B : ZMod L → K} {x : ℕ → K}
    (h : RegularLifts L ρ η N B x) (η0 : 0 < η) (ηL : η < L)
    (distinct : (ρ : ZMod L) ≠ η)
    (tests : ∀ a, a ≤ N → (a : ZMod L) = ρ →
      ∃ c : K, c ≠ 0 ∧ (x a - x ρ) * c = 0)
    {Y X : ℕ → ℕ → K} {δ s i j k : ℕ}
    (sum : i + j + k = N + η) (iN : i ≤ N) (jN : j ≤ N) (kN : k ≤ N)
    (readB : ∀ a, 0 < a → a < N → (a : ZMod L) ≠ ρ → tabC Y N 0 a = B a)
    (readX : ∀ a ∈ ({i, j, k} : Finset ℕ), tabX X N δ s a = x a) :
    Terminal.cyc (fun a b c => tabC Y N 0 a *
      (tabX X N δ s b + tabX X N δ s c)) i j k = 0 :=
  overrun_all_placements_of_mixed_zero h (overrun_mixed_zero_of_weighted_tests h η0 ηL distinct tests)
    sum iN jN kN readB readX

/-- On a regular one-mixed triple, the only homogeneous defect is the actual
carrier value at that mixed lift minus its tested representative. -/
theorem overrun_one_mixed_homogeneous_defect {K : Type*} [Field K] [CharZero K]
    {L ρ η N : ℕ} [NeZero L] {B : ZMod L → K} {x : ℕ → K}
    (h : RegularLifts L ρ η N B x) (distinct : (ρ : ZMod L) ≠ η)
    {Y X : ℕ → ℕ → K} {δ s i j k : ℕ}
    (sum : i + j + k = N + η) (im : (i : ZMod L) = ρ)
    (j0 : 0 < j) (jN : j < N) (k0 : 0 < k) (kN : k < N)
    (jp : (j : ZMod L) ≠ ρ) (kp : (k : ZMod L) ≠ ρ)
    (je : (j : ZMod L) ≠ η) (ke : (k : ZMod L) ≠ η)
    (readBj : tabC Y N 0 j = B j) (readBk : tabC Y N 0 k = B k)
    (readX : ∀ a ∈ ({i, j, k} : Finset ℕ), tabX X N δ s a = x a) :
    Terminal.cyc (fun a b c => tabC Y N 0 a *
      (tabX X N δ s b + tabX X N δ s c)) i j k =
      (x i - x ρ) * (B j + B k) := by
  have clearB := overrun_mixed_leading_clear_regular h sum im j0 jN k0 kN jp kp je ke
    (tabC Y N 0 i)
  obtain ⟨F, fit, _, Frho, triple⟩ := h.exists_completion
  have zsum : (i : ZMod L) + j + k = (ρ : ZMod L) + η := by
    have eq := congrArg (fun t : ℕ => (t : ZMod L)) sum
    simpa only [Nat.cast_add, h.center] using eq
  have t := triple i j k zsum
    (by simp [im, jp]) (by simp [jp]) (by simp [im, kp])
  have fi : F i = x ρ := by rw [im, Frho, ite_eq_right distinct]
  rw [fi, fit j j0 jN jp je, fit k k0 kN kp ke] at t
  have xi := readX i (by simp)
  have xj := readX j (by simp)
  have xk := readX k (by simp)
  dsimp only [Terminal.cyc]
  rw [readBj, readBk, xi, xj, xk]
  linear_combination t + clearB

/-- With positive front grades already paid, the exact actual projected equation
balances the current homogeneous product against the untouched old prefix. -/
theorem overrun_paid_projected_balance {X₀ X Y : ℕ → ℕ → HField}
    {N H δ s i j k : ℕ} (facts : History.ArrayFacts N (N - H) N X₀ X Y)
    (hδ : δ ≤ H) (sδ : s ≤ δ)
    (paid : ∀ u, 0 < u → u ≤ s → ∀ a : ℤ, tabC Y N u a = 0)
    (sum : i + j + k = N + (δ - s))
    (iN : i ≤ N) (jN : j ≤ N) (kN : k ≤ N) :
    Terminal.cyc (fun a b c => tabC Y N 0 a *
      (tabX X N δ s b + tabX X N δ s c)) i j k +
      Terminal.cyc (oldPrefixTerm X Y N H δ s) i j k = 0 := by
  have sumZ : (i : ℤ) + j + k = (N : ℤ) + δ - s := by
    have e := congrArg (Nat.cast : ℕ → ℤ) sum
    push_cast [Nat.cast_sub sδ] at e
    omega
  have eq := Terminal.projected_full (e := 0) facts.X_skew facts.Y_skew hδ
    facts.X_below facts.Y_below
    (fun a ha b hb c hc => by simpa only [Nat.add_zero, polTerm] using facts.polarized a ha b hb c hc)
    (i := i) (j := j) (l := k) (by omega) (by exact_mod_cast iN)
    (by omega) (by exact_mod_cast jN) (by omega) (by exact_mod_cast kN) sumZ
  have front (a b c : ℤ) :
      (∑ u ∈ Finset.range (s + 1), tabC Y N u a *
        (tabX X N δ (s - u) b + tabX X N δ (s - u) c)) =
      tabC Y N 0 a * (tabX X N δ s b + tabX X N δ s c) := by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega)), Nat.sub_zero]
    intro u hu ne
    rw [paid u (Nat.pos_of_ne_zero ne) (by have := Finset.mem_range.mp hu; omega), zero_mul]
  dsimp only [Terminal.cyc] at eq ⊢
  rw [front i j k, front j k i, front k i j] at eq
  change _ + _ + _ + (_ + _ + _) = 0
  unfold oldPrefixTerm
  linear_combination eq

/-- The one-mixed defect is exactly the negative old-prefix contribution.
To deduce clearance, its vanishing must be proved by the earlier regular-period
mean on the actual fitted placements. -/
theorem overrun_one_mixed_old_balance {X₀ X Y : ℕ → ℕ → HField}
    {N H δ s L ρ i j k : ℕ} [NeZero L] {B : ZMod L → HField}
    (facts : History.ArrayFacts N (N - H) N X₀ X Y)
    (hδ : δ ≤ H) (sδ : s ≤ δ)
    (paid : ∀ u, 0 < u → u ≤ s → ∀ a : ℤ, tabC Y N u a = 0)
    (h : RegularLifts L ρ (δ - s) N B (fun a => tabX X N δ s a))
    (distinct : (ρ : ZMod L) ≠ ((δ - s : ℕ) : ZMod L))
    (sum : i + j + k = N + (δ - s)) (iN : i ≤ N)
    (im : (i : ZMod L) = ρ)
    (j0 : 0 < j) (jN : j < N) (k0 : 0 < k) (kN : k < N)
    (jp : (j : ZMod L) ≠ ρ) (kp : (k : ZMod L) ≠ ρ)
    (je : (j : ZMod L) ≠ ((δ - s : ℕ) : ZMod L))
    (ke : (k : ZMod L) ≠ ((δ - s : ℕ) : ZMod L))
    (readBj : tabC Y N 0 j = B j) (readBk : tabC Y N 0 k = B k) :
    (tabX X N δ s i - tabX X N δ s ρ) * (B j + B k) +
      Terminal.cyc (oldPrefixTerm X Y N H δ s) i j k = 0 := by
  have eq := overrun_paid_projected_balance facts hδ sδ paid sum iN jN.le kN.le
  have defect := overrun_one_mixed_homogeneous_defect h distinct sum im j0 jN k0 kN
    jp kp je ke readBj readBk (fun _ _ => rfl)
  rw [defect] at eq
  exact eq

/-- The actual opposite table is skew about its own total, including padded
negative exponents. -/
theorem reverse_tabC_skew {K : Type*} [Field K] {Y : ℕ → ℕ → K} {N v : ℕ}
    (skew : ∀ a b, Y a b = -Y b a) (z : ℤ) :
    tabC Y N v z = -tabC Y N v ((N : ℤ) - v - z) := by
  unfold tabC
  rw [zent_skew skew]
  congr 2 <;> ring

/-- Every positive old carrier cost is at least the old modulus `L`.
This concerns only the strict prefix, not the pulse or the current layer. -/
theorem overrun_old_cost_grid {X : ℕ → ℕ → HField} {N H δ L w : ℕ}
    (hH : H ≤ N) (hδ : δ ≤ H) (Lm : L ∣ N - H)
    (grid : ∀ a b, a ≤ N → b ≤ N → a + b < N - δ → X a b ≠ 0 → L ∣ a ∧ L ∣ b)
    (wold : w < H - δ) {i : ℤ} (ne : tabX X N H w i ≠ 0) : L ∣ w := by
  unfold tabX zent at ne
  split_ifs at ne with fit
  · have ntot : ((N : ℤ) - i).toNat + (i + w - H).toNat = N - H + w := by omega
    obtain ⟨da, db⟩ := grid _ _ (by omega) (by omega) (by omega) ne
    have all : L ∣ N - H + w := ntot ▸ dvd_add da db
    exact (Nat.dvd_add_right Lm).mp all
  · exact (ne rfl).elim

/-- At one mixed placement, the old cyclic sum has only the mixed leg; its
two opposite partners form the exact difference at their own actual grade. -/
theorem overrun_old_mixed_difference {X₀ X Y : ℕ → ℕ → HField}
    {N H δ L s i j k : ℕ} (facts : History.ArrayFacts N (N - H) N X₀ X Y)
    (hH : H ≤ N) (hδ : δ ≤ H) (sδ : s ≤ δ) (L0 : 0 < L)
    (grid : ∀ a b, a ≤ N → b ≤ N → a + b < N - δ → X a b ≠ 0 → L ∣ a ∧ L ∣ b)
    (sum : i + j + k = N + (δ - s)) (jN : j ≤ N) (kN : k ≤ N)
    (jp : (j : ZMod L) ≠ N) (kp : (k : ZMod L) ≠ N) :
    Terminal.cyc (oldPrefixTerm X Y N H δ s) i j k =
      ∑ w ∈ range (H - δ), tabX X N H w i *
        (tabC Y N (H - δ + s - w) j -
          tabC Y N (H - δ + s - w) ((j : ℤ) + i - H + w)) := by
  have oldzero (a : ℕ) (aN : a ≤ N) (off : (a : ZMod L) ≠ N) (b c : ℤ) :
      oldPrefixTerm X Y N H δ s a b c = 0 := by
    unfold oldPrefixTerm
    apply sum_eq_zero
    intro w hw
    rw [reverse_old_representative_zero hH hδ L0 (mem_range.mp hw) aN
      facts.X_skew facts.X_row grid (Or.inr off), zero_mul]
  unfold Terminal.cyc
  rw [oldzero j jN jp k i, oldzero k kN kp i j, add_zero, add_zero]
  unfold oldPrefixTerm
  apply sum_congr rfl
  intro w hw
  have wold := mem_range.mp hw
  have reflect := reverse_tabC_skew facts.Y_skew (N := N) (v := H - δ + s - w) k
  have eq : (N : ℤ) - (H - δ + s - w : ℕ) - k = (j : ℤ) + i - H + w := by omega
  rw [eq] at reflect
  rw [reflect]
  ring

/-- A finite fitted-class mean kills a constant mixed defect. The essential
remaining input is the vanishing of the old-product mean, not its summands. -/
theorem overrun_mixed_clear_of_mean {α : Type*} (S : Finset α)
    (nonempty : S.Nonempty) (z c : HField) (old : α → HField)
    (localEq : ∀ a ∈ S, z * c + old a = 0) (oldMean : ∑ a ∈ S, old a = 0) :
    z * c = 0 := by
  classical
  have total : ∑ a ∈ S, (z * c + old a) = 0 := sum_eq_zero fun a ha => localEq a ha
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, oldMean, add_zero] at total
  exact (mul_eq_zero.mp total).resolve_left (Nat.cast_ne_zero.mpr (card_ne_zero.mpr nonempty))

/-- Actual earlier partners whose two fitted readings are related by a
permutation have zero mean. No periodicity is asserted across an unfitted strip. -/
theorem overrun_old_mean_of_fitted_transport
    {X Y : ℕ → ℕ → HField} {N H δ s i M : ℕ} [NeZero M]
    (site : ZMod M → ℤ)
    (transport : ∀ w ∈ range (H - δ), tabX X N H w i ≠ 0 →
      ∃ f : ZMod M → HField, ∃ shift : ZMod M,
      ∀ z, tabC Y N (H - δ + s - w) (site z) = f z ∧
        tabC Y N (H - δ + s - w) (site z + i - H + w) = f (z + shift)) :
    ∑ z : ZMod M, ∑ w ∈ range (H - δ), tabX X N H w i *
      (tabC Y N (H - δ + s - w) (site z) -
        tabC Y N (H - δ + s - w) (site z + i - H + w)) = 0 := by
  classical
  rw [sum_comm]
  refine sum_eq_zero fun w hw => ?_
  by_cases zero : tabX X N H w i = 0
  · simp [zero]
  obtain ⟨f, shift, fit⟩ := transport w hw zero
  simp_rw [(fit _).1, (fit _).2, ← mul_sum]
  rw [sum_sub_distrib, show ∑ z : ZMod M, f (z + shift) = ∑ z : ZMod M, f z from
    Equiv.sum_comp (Equiv.addRight shift) f, sub_self, mul_zero]

/-- On the same old residue class, the completed multiplier is constant.
The actual mixed leading value is not used. -/
theorem overrun_mixed_multiplier_class {K : Type*} [Field K] {L η N i : ℕ}
    {B : ZMod L → K} {j k j' k' : ℕ}
    (sum : i + j + k = N + η) (sum' : i + j' + k' = N + η)
    (same : (j : ZMod L) = j') :
    B j + B k = B j' + B k' := by
  have e := congrArg (fun a : ℕ => (a : ZMod L)) sum
  have e' := congrArg (fun a : ℕ => (a : ZMod L)) sum'
  push_cast at e e'
  have kk : (k : ZMod L) = k' := by rw [same] at e; linear_combination e - e'
  rw [same, kk]

/-- The actual one-mixed carrier discrepancy is cleared by the finite mean of
the retained old differences. Every member of the mean is a true fitting
triple; the constant multiplier is the value on its selected residue class. -/
theorem overrun_mixed_carrier_clear_of_old_mean
    {X₀ X Y : ℕ → ℕ → HField} {N H δ s L ρ i : ℕ} [NeZero L]
    {B : ZMod L → HField}
    (facts : History.ArrayFacts N (N - H) N X₀ X Y)
    (hH : H ≤ N) (hδ : δ ≤ H) (sδ : s ≤ δ)
    (paid : ∀ u, 0 < u → u ≤ s → ∀ a : ℤ, tabC Y N u a = 0)
    (grid : ∀ a b, a ≤ N → b ≤ N → a + b < N - δ → X a b ≠ 0 → L ∣ a ∧ L ∣ b)
    (h : RegularLifts L ρ (δ - s) N B (fun a => tabX X N δ s a))
    (distinct : (ρ : ZMod L) ≠ ((δ - s : ℕ) : ZMod L))
    (iN : i ≤ N) (im : (i : ZMod L) = ρ)
    (S : Finset ℕ) {j₀ : ℕ} (member : j₀ ∈ S) (mate : ℕ → ℕ)
    (fit : ∀ j ∈ S, i + j + mate j = N + (δ - s) ∧
      0 < j ∧ j < N ∧ 0 < mate j ∧ mate j < N ∧
      (j : ZMod L) ≠ ρ ∧ (mate j : ZMod L) ≠ ρ ∧
      (j : ZMod L) ≠ ((δ - s : ℕ) : ZMod L) ∧
      (mate j : ZMod L) ≠ ((δ - s : ℕ) : ZMod L))
    (read : ∀ j ∈ S, tabC Y N 0 j = B j ∧ tabC Y N 0 (mate j) = B (mate j))
    (constant : ∀ j ∈ S, B j + B (mate j) = B j₀ + B (mate j₀))
    (oldMean : ∑ j ∈ S, ∑ w ∈ range (H - δ), tabX X N H w i *
      (tabC Y N (H - δ + s - w) j -
        tabC Y N (H - δ + s - w) ((j : ℤ) + i - H + w)) = 0) :
    (tabX X N δ s i - tabX X N δ s ρ) * (B j₀ + B (mate j₀)) = 0 := by
  apply overrun_mixed_clear_of_mean S ⟨j₀, member⟩ _ _
    (fun j => ∑ w ∈ range (H - δ), tabX X N H w i *
      (tabC Y N (H - δ + s - w) j -
        tabC Y N (H - δ + s - w) ((j : ℤ) + i - H + w))) _ oldMean
  intro j hj
  obtain ⟨sum, j0, jN, k0, kN, jp, kp, je, ke⟩ := fit j hj
  obtain ⟨readBj, readBk⟩ := read j hj
  have eq := overrun_one_mixed_old_balance facts hδ sδ paid h distinct sum iN im
    j0 jN k0 kN jp kp je ke readBj readBk
  have jp' : (j : ZMod L) ≠ N := by
    rw [h.center]
    exact jp
  have kp' : (mate j : ZMod L) ≠ N := by
    rw [h.center]
    exact kp
  rw [overrun_old_mixed_difference facts hH hδ sδ (NeZero.pos L) grid sum jN.le kN.le jp' kp',
    constant j hj] at eq
  exact eq

/-- At a genuine one-mixed placement, a fitted periodic transport of each retained
old partner clears both weighted discrepancies and cancels the homogeneous
product. The transport hypothesis is on actual values, not on a padded cycle. -/
theorem overrun_one_mixed_cleared_by_transport
    {X₀ X Y : ℕ → ℕ → HField} {N H δ s L ρ i M : ℕ}
    [NeZero L] [NeZero M] {B : ZMod L → HField}
    (facts : History.ArrayFacts N (N - H) N X₀ X Y)
    (hH : H ≤ N) (hδ : δ ≤ H) (sδ : s ≤ δ)
    (paid : ∀ u, 0 < u → u ≤ s → ∀ a : ℤ, tabC Y N u a = 0)
    (grid : ∀ a b, a ≤ N → b ≤ N → a + b < N - δ → X a b ≠ 0 → L ∣ a ∧ L ∣ b)
    (h : RegularLifts L ρ (δ - s) N B (fun a => tabX X N δ s a))
    (distinct : (ρ : ZMod L) ≠ ((δ - s : ℕ) : ZMod L))
    (i0 : 0 < i) (iN : i < N) (im : (i : ZMod L) = ρ)
    (site mate : ZMod M → ℕ) (z₀ : ZMod M)
    (fit : ∀ z, i + site z + mate z = N + (δ - s) ∧
      0 < site z ∧ site z < N ∧ 0 < mate z ∧ mate z < N ∧
      (site z : ZMod L) ≠ ρ ∧ (mate z : ZMod L) ≠ ρ ∧
      (site z : ZMod L) ≠ ((δ - s : ℕ) : ZMod L) ∧
      (mate z : ZMod L) ≠ ((δ - s : ℕ) : ZMod L))
    (same : ∀ z, (site z : ZMod L) = site z₀)
    (read : ∀ z, tabC Y N 0 (site z) = B (site z) ∧
      tabC Y N 0 (mate z) = B (mate z))
    (transport : ∀ w ∈ range (H - δ), tabX X N H w i ≠ 0 →
      ∃ f : ZMod M → HField, ∃ shift : ZMod M,
      ∀ z, tabC Y N (H - δ + s - w) (site z) = f z ∧
        tabC Y N (H - δ + s - w) ((site z : ℤ) + i - H + w) = f (z + shift)) :
    Terminal.cyc (fun a b c => tabC Y N 0 a *
      (tabX X N δ s b + tabX X N δ s c)) i (site z₀) (mate z₀) = 0 := by
  let old : ZMod M → HField := fun z => ∑ w ∈ range (H - δ), tabX X N H w i *
    (tabC Y N (H - δ + s - w) (site z) -
      tabC Y N (H - δ + s - w) ((site z : ℤ) + i - H + w))
  have oldMean : ∑ z ∈ (univ : Finset (ZMod M)), old z = 0 :=
    overrun_old_mean_of_fitted_transport (fun z => (site z : ℤ)) transport
  have clearX : (tabX X N δ s i - tabX X N δ s ρ) *
      (B (site z₀) + B (mate z₀)) = 0 := by
    apply overrun_mixed_clear_of_mean (univ : Finset (ZMod M)) ⟨z₀, mem_univ _⟩ _ _ old _ oldMean
    intro z _
    obtain ⟨sum, j0, jN, k0, kN, jp, kp, je, ke⟩ := fit z
    obtain ⟨readBj, readBk⟩ := read z
    have eq := overrun_one_mixed_old_balance facts hδ sδ paid h distinct sum iN.le im
      j0 jN k0 kN jp kp je ke readBj readBk
    have jp' : (site z : ZMod L) ≠ N := by rw [h.center]; exact jp
    have kp' : (mate z : ZMod L) ≠ N := by rw [h.center]; exact kp
    rw [overrun_old_mixed_difference facts hH hδ sδ (NeZero.pos L) grid sum jN.le kN.le jp' kp'] at eq
    have c := overrun_mixed_multiplier_class (B := B) sum (fit z₀).1 (same z)
    rw [c] at eq
    exact eq
  obtain ⟨sum, j0, jN, k0, kN, jp, kp, je, ke⟩ := fit z₀
  obtain ⟨readBj, readBk⟩ := read z₀
  have clearB := overrun_mixed_leading_clear_regular h sum im j0 jN k0 kN jp kp je ke
    (tabC Y N 0 i)
  exact overrun_one_mixed_of_clearance h distinct sum i0 iN j0 jN k0 kN im jp kp
    readBj readBk (fun _ _ => rfl) clearX clearB

end SkewExistenceAyb.AfterChange
