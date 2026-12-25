/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.PhaseCoords.DilationPhi
import SkewExistenceAyb.PhaseCoords.NativeStatic

/-!
# The directions of the static coefficients, and their commutation

`subsec:phase-coordinates`.  The derivative in the coefficient at age `a` of the static series of
one slot is an explicit combination `staticDir` of native partial derivatives.  The directions of
two slots, neither of them the selected one, commute on all of `ℚ(h_1, h_2, …)`.  So the two mixed
derivatives of `subsec:reverse-sort` need only the first-order rule of `eq:instantaneous`
(`retimed_mixed`).
-/

namespace SkewExistenceAyb.PhaseCoords.SortForm

open PowerSeries Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Grids
open SkewExistenceAyb.Induction

variable {A : Diagram}

/-- The derivative in the coefficient at age `a` of the static series of the slot `(l, r)`, the
selected series being that of `(l₁, r₁)`. -/
noncomputable def staticDir (hA : IsConnectedSkew A) (f L : ℕ) (l₁ : Label) (r₁ : ℕ) (l : Label)
    (r : ℕ) (a : ℕ) : IntDeriv HField :=
  dvDeriv (span A) fun k =>
    ∑ c ∈ Ico a L, coeff (c - a) (slotSeries hA f L l₁ r₁) * nativeDir hA l (c * f + r) k

theorem staticDir_apply (hA : IsConnectedSkew A) (f L : ℕ) (l₁ : Label) (r₁ : ℕ) (l : Label)
    (r a : ℕ) (x : HField) :
    staticDir hA f L l₁ r₁ l r a x
      = ∑ c ∈ Ico a L,
          coeff (c - a) (slotSeries hA f L l₁ r₁) * nativeDeriv hA l (c * f + r) x := by
  change dv (span A) (fun k => ∑ c ∈ Ico a L, coeff (c - a) (slotSeries hA f L l₁ r₁)
      * nativeDir hA l (c * f + r) k) x
    = ∑ c ∈ Ico a L, coeff (c - a) (slotSeries hA f L l₁ r₁)
      * dv (span A) (nativeDir hA l (c * f + r)) x
  simp only [dv, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

/-- There are no directions past the horizon. -/
theorem staticDir_of_le (hA : IsConnectedSkew A) {f L : ℕ} {l₁ : Label} {r₁ : ℕ} {l : Label}
    {r a : ℕ} (h : L ≤ a) (x : HField) : staticDir hA f L l₁ r₁ l r a x = 0 := by
  rw [staticDir_apply, Ico_eq_empty_of_le h, sum_empty]

variable {f : ℕ}

/-- **The directions of one static slot act as eq:instantaneous asks**: they kill every other
slot, and a derivative at age `a` of the static series of `(l, r)` is `T ^ a`, all other static
series being constants. -/
theorem staticDir_spec (hA : IsConnectedSkew A) {L r r₁ : ℕ} {l l₁ : Label}
    (hL : L * f ≤ span A) (r0 : 0 < r) (rf : r < f) (rf₁ : r₁ < f) (ne : (l, r) ≠ (l₁, r₁))
    (occ : ∀ c < L, bit A l (c * f + r) = 1) (head : signal hA l₁ r₁ ≠ 0) (L0 : 0 < L) :
    (∀ a l' r', r' < f → (l', r') ≠ (l, r) → ∀ n,
        staticDir hA f L l₁ r₁ l r a (coeff n (slotSeries hA f L l' r')) = 0) ∧
      ∀ l' r', r' < f → Retimed L (staticDir hA f L l₁ r₁ l r) (staticSlot hA f L l₁ r₁ l' r')
        (if (l', r') = (l, r) then 1 else 0) := by
  have f0 : 0 < f := by omega
  set G := slotSeries hA f L l₁ r₁ with hG
  have lt : ∀ c < L, ∀ s < f, c * f + s < span A := by
    intro c hc s hs
    have : (c + 1) * f ≤ L * f := Nat.mul_le_mul_right f hc
    rw [add_mul, one_mul] at this
    omega
  have coord : ∀ c < L, IsCoord A l (c * f + r) := fun c hc =>
    ⟨by omega, lt c hc r rf, occ c hc⟩
  set δ : ℕ → IntDeriv HField := staticDir hA f L l₁ r₁ l r with hδ
  have lin : ∀ a x, δ a x = ∑ c ∈ Ico a L, coeff (c - a) G * nativeDeriv hA l (c * f + r) x :=
    fun a x => staticDir_apply hA f L l₁ r₁ l r a x
  have act : ∀ a l' r', r' < f → ∀ n, δ a (coeff n (slotSeries hA f L l' r'))
      = if (l', r') = (l, r) ∧ a ≤ n ∧ n < L then coeff (n - a) G else 0 := by
    intro a l' r' hr' n
    rw [slotSeries, coeff_mk]
    by_cases hn : n < L
    swap
    · rw [ite_eq_right hn, map_zero, ite_eq_right (fun h => hn h.2.2)]
    rw [ite_eq_left hn]
    have each : ∀ c ∈ Ico a L,
        coeff (c - a) G * nativeDeriv hA l (c * f + r) (signal hA l' (n * f + r'))
          = if c = n then (if (l', r') = (l, r) then coeff (n - a) G else 0) else 0 := by
      intro c hc
      rw [mem_Ico] at hc
      rw [nativeDeriv_signal hA (coord c hc.2) l' (lt n hn r' hr').le]
      have key : n * f + r' = c * f + r ↔ n = c ∧ r' = r := by
        constructor
        · intro h
          have h2 := congrArg (· % f) h
          simp only [Nat.mul_add_mod', Nat.mod_eq_of_lt hr', Nat.mod_eq_of_lt rf] at h2
          subst h2
          exact ⟨Nat.eq_of_mul_eq_mul_right f0 (by omega), rfl⟩
        · rintro ⟨rfl, rfl⟩
          rfl
      simp only [key, Prod.mk.injEq]
      by_cases e : c = n
      · subst e
        by_cases e' : l' = l ∧ r' = r
        · simp [e'.1, e'.2]
        · rw [ite_eq_left rfl, ite_eq_right e', ite_eq_right fun h => e' ⟨h.1, h.2.2⟩, mul_zero]
      · rw [ite_eq_right e, ite_eq_right fun h => e h.2.1.symm, mul_zero]
    rw [lin, sum_congr rfl each, sum_ite_eq']
    by_cases e : (l', r') = (l, r)
    · by_cases e' : a ≤ n <;> simp [e, e', hn, mem_Ico]
    · simp [e]
  refine ⟨fun a l' r' hr' hne n => ?_, fun l' r' hr' a ha => ?_⟩
  · rw [act a l' r' hr', ite_eq_right fun h => hne h.1]
  have DG : D (δ a) G = 0 := by
    refine PowerSeries.ext fun n => ?_
    rw [coeff_D, hG, act a l₁ r₁ rf₁, ite_eq_right fun h => ne h.1.symm, map_zero]
  have G0 : constantCoeff G ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hG, slotSeries, coeff_mk, ite_eq_left L0,
      zero_mul, zero_add]
    exact head
  have inv : G * G⁻¹ = 1 := PowerSeries.mul_inv_cancel _ G0
  have DGi : D (δ a) G⁻¹ = 0 := by
    have h1 : D (δ a) (G * G⁻¹) = 0 := by rw [inv, D_one]
    rw [D_mul, DG, zero_mul, add_zero] at h1
    refine (mul_eq_zero.1 h1).resolve_left fun c => G0 ?_
    rw [c, map_zero]
  refine PowerSeries.ext fun n => ?_
  have rhs : coeff n (X ^ a * if (l', r') = (l, r) then (1 : HField⟦X⟧) else 0)
      = if (l', r') = (l, r) ∧ n = a then 1 else 0 := by
    by_cases e : (l', r') = (l, r)
    · rw [ite_eq_left e, mul_one, coeff_X_pow]
      simp [e]
    · rw [ite_eq_right e, mul_zero, map_zero, ite_eq_right fun h => e h.1]
  rw [rhs, coeff_D, staticSlot, coeff_mk, ← hG]
  by_cases hn : n < L
  swap
  · rw [ite_eq_right hn, map_zero, ite_eq_right fun h => hn (by rw [h.2]; exact ha)]
  rw [ite_eq_left hn, ← coeff_D, D_mul, DGi, mul_zero, zero_add]
  have DS : ∀ m < L, coeff m (D (δ a) (slotSeries hA f L l' r'))
      = coeff m (if (l', r') = (l, r) then X ^ a * G else 0) := by
    intro m hm
    rw [coeff_D, act a l' r' hr']
    by_cases e : (l', r') = (l, r)
    · rw [ite_eq_left e, coeff_X_pow_mul']
      simp [e, hm]
    · rw [ite_eq_right e, map_zero, ite_eq_right fun h => e h.1]
  have trunc : coeff n (D (δ a) (slotSeries hA f L l' r') * G⁻¹)
      = coeff n ((if (l', r') = (l, r) then X ^ a * G else 0) * G⁻¹) := by
    rw [coeff_mul, coeff_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    rw [DS p.1 (by omega)]
  rw [trunc]
  by_cases e : (l', r') = (l, r)
  · rw [ite_eq_left e, mul_assoc, inv, mul_one, coeff_X_pow]
    simp [e]
  · rw [ite_eq_right e, zero_mul, map_zero, ite_eq_right fun h => e h.1]

/-! ### The opposed coordinates -/

/-! ### Commutation -/

/-- A derivation of `ℚ(h_1, h_2, …)` which kills every letter vanishes. -/
theorem deriv_eq_zero_of_letters (E : IntDeriv HField) (h : ∀ k, E (hK k) = 0) (x : HField) :
    E x = 0 := by
  have poly : ∀ q : Lambda, E (algebraMap Lambda HField q) = 0 := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r =>
      rw [show algebraMap Lambda HField (MvPolynomial.C r) = (r : HField) from
        (RingHom.congr_fun (RingHom.ext_rat
          ((algebraMap Lambda HField).comp (MvPolynomial.C)) (Rat.castHom HField)) r)]
      exact deriv_ratCast E r
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p n hp =>
      have e : (MvPolynomial.X n : Lambda) = hPos n := by
        rw [hPos, dite_eq_left n.pos]
        congr 1
      have z : E (algebraMap Lambda HField (MvPolynomial.X n)) = 0 := by
        rw [e]
        exact h n
      rw [map_mul]
      exact deriv_mul_zero E hp z
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective Lambda x
  exact deriv_div_zero E (poly a) (poly b)

/-- **The directions of two static slots commute.** -/
theorem staticDir_comm (hA : IsConnectedSkew A) {L r r' r₁ : ℕ} {l l' l₁ : Label}
    (hL : L * f ≤ span A) (r0 : 0 < r) (rf : r < f) (r0' : 0 < r') (rf' : r' < f) (rf₁ : r₁ < f)
    (ne : (l, r) ≠ (l₁, r₁)) (ne' : (l', r') ≠ (l₁, r₁))
    (occ : ∀ c < L, bit A l (c * f + r) = 1) (occ' : ∀ c < L, bit A l' (c * f + r') = 1)
    (head : signal hA l₁ r₁ ≠ 0) (L0 : 0 < L) (a b : ℕ) (x : HField) :
    staticDir hA f L l₁ r₁ l r a (staticDir hA f L l₁ r₁ l' r' b x)
      = staticDir hA f L l₁ r₁ l' r' b (staticDir hA f L l₁ r₁ l r a x) := by
  set δ := staticDir hA f L l₁ r₁ l r a with hδ
  set δ' := staticDir hA f L l₁ r₁ l' r' b with hδ'
  have kill := (staticDir_spec hA hL r0 rf rf₁ ne occ head L0).1 a l₁ r₁ rf₁ ne.symm
  have kill' := (staticDir_spec hA hL r0' rf' rf₁ ne' occ' head L0).1 b l₁ r₁ rf₁ ne'.symm
  -- one direction applied after the other vanishes on every signal below the span
  have twice : ∀ (d e : IntDeriv HField) (s : Label) (q b' : ℕ),
      (∀ n, d (coeff n (slotSeries hA f L l₁ r₁)) = 0) →
      (∀ x, e x = ∑ c ∈ Ico b' L,
        coeff (c - b') (slotSeries hA f L l₁ r₁) * nativeDeriv hA s (c * f + q) x) →
      q < f → 0 < q → (∀ c < L, bit A s (c * f + q) = 1) →
      ∀ lab, ∀ k ≤ span A, d (e (signal hA lab k)) = 0 := by
    intro d e s q b' dG eq qf q0 occs lab k hk
    rw [eq, map_sum]
    refine sum_eq_zero fun c hc => ?_
    rw [mem_Ico] at hc
    have : (c + 1) * f ≤ L * f := Nat.mul_le_mul_right f hc.2
    rw [add_mul, one_mul] at this
    have coord : IsCoord A s (c * f + q) := ⟨by omega, by omega, occs c hc.2⟩
    rw [nativeDeriv_signal hA coord lab hk]
    refine deriv_mul_zero d (dG _) ?_
    split_ifs
    · exact deriv_one d
    · exact map_zero d
  set E : IntDeriv HField := ofLeibniz (fun y => δ (δ' y) - δ' (δ y))
    (fun u w => by simp only [map_add]; ring)
    (fun u w => by simp only [Derivation.leibniz, smul_eq_mul, map_add]; ring) with hE
  have Ev : ∀ y, E y = δ (δ' y) - δ' (δ y) := fun y => rfl
  have sig : ∀ lab, ∀ k ≤ span A, E (signal hA lab k) = 0 := fun lab k hk => by
    rw [Ev, twice δ δ' l' r' b kill (fun y => staticDir_apply ..) rf' r0' occ' lab k hk,
      twice δ' δ l r a kill' (fun y => staticDir_apply ..) rf r0 occ lab k hk, sub_self]
  have low := deriv_hK_of_signals hA E (n := span A + 1) fun lab k hk => sig lab k (by omega)
  have high : ∀ k, span A < k → E (hK k) = 0 := by
    intro k hk
    have z : ∀ (s : Label) (q b' : ℕ), staticDir hA f L l₁ r₁ s q b' (hK k) = 0 := by
      intro s q b'
      rw [staticDir_apply]
      refine sum_eq_zero fun c _ => ?_
      have : nativeDeriv hA s (c * f + q) (hK k) = 0 := by
        change dv (span A) _ _ = 0
        rw [dv]
        refine sum_eq_zero fun j hj => ?_
        rw [mem_range] at hj
        have v : (((j + 1).toPNat' : ℕ+) : ℕ) = j + 1 := by simp
        rw [dh_hK, v, ite_eq_right (by omega), mul_zero]
      rw [this, mul_zero]
    rw [Ev, hδ, hδ', z, z, map_zero, map_zero, sub_zero]
  have := deriv_eq_zero_of_letters E (fun k => ?_) x
  · rwa [Ev, sub_eq_zero] at this
  · rcases le_or_gt k (span A) with h | h
    · exact low k (by omega)
    · exact high k h

/-- **The second mixed derivative from the first-order rule.**  For commuting directions, if `Φ`
obeys `eq:instantaneous` in both families, then so does its instantaneous derivative in the first,
under the second. -/
theorem retimed_mixed {N : ℕ} (N0 : 0 < N) {δ δ' : ℕ → IntDeriv HField}
    (comm : ∀ b x, δ 0 (δ' b x) = δ' b (δ 0 x)) {Φ Φ1 Φj : HField⟦X⟧} (h : Retimed N δ Φ Φ1)
    (h' : Retimed N δ' Φ Φj) : Retimed N δ' Φ1 (D (δ 0) Φj) := by
  intro b hb
  have e : Φ1 = D (δ 0) Φ := by rw [h 0 N0, pow_zero, one_mul]
  have swap : D (δ' b) (D (δ 0) Φ) = D (δ 0) (D (δ' b) Φ) := by
    ext n
    rw [coeff_D, coeff_D, coeff_D, coeff_D, comm]
  rw [e, swap, h' b hb, D_mul, D_X_pow, zero_mul, add_zero]

end SkewExistenceAyb.PhaseCoords.SortForm
