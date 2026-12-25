/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.SortForm.InverseSort
import SkewExistenceAyb.SortForm.Normalized

/-!
# The classes whose donor runs to the last age

`subsec:reverse-sort`, "With `h = L` or `L - 1` the last age in this class".  Two lists of a class
agree at the first age, so `M_b D_{wA} - D_{wB} M_b` has no constant term and the pairing at the
age `h` reads the opposed coordinate below `h` only.  So the opposed coordinates are needed through
the age `L - 1` alone, while the donor series are needed, and retimed, through `h`.

* `staticDir_staticSlot`, `staticDir_comm_of_coords`: the static directions on a donor whose
  positions are inside the span, the last age included.
* `constant_subdiagonals_mod`: the two mixed derivatives, the opposed coordinates obeying
  `eq:instantaneous` modulo `T ^ K`.
* `donor_mod`: `eq:donor` in the same setting.
-/

namespace SkewExistenceAyb.PhaseCoords.SortForm

open PowerSeries Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Grids
open SkewExistenceAyb.Induction

/-! ### The static directions -/

section Directions

variable {A : Diagram} (hA : IsConnectedSkew A) {f L r r₁ : ℕ} {l l₁ : Label}

/-- A static direction on a signal of `A`: it sees the coordinates of its own slot only. -/
theorem staticDir_signal (coords : ∀ c < L, IsCoord A l (c * f + r)) (a : ℕ) (l' : Label)
    {k : ℕ} (hk : k ≤ span A ∨ l' = .Y) :
    staticDir hA f L l₁ r₁ l r a (signal hA l' k)
      = ∑ c ∈ Ico a L, coeff (c - a) (slotSeries hA f L l₁ r₁)
          * if l' = l ∧ k = c * f + r then 1 else 0 := by
  rw [staticDir_apply]
  refine sum_congr rfl fun c hc => ?_
  rw [mem_Ico] at hc
  congr 1
  by_cases h : k ≤ span A
  · exact nativeDeriv_signal hA (coords c hc.2) l' h
  obtain rfl := hk.resolve_left h
  have lt := (coords c hc.2).2.1
  rw [show signal hA .Y k = 0 from uA_span_le hA (by omega), map_zero,
    ite_eq_right (show ¬(Label.Y = l ∧ k = c * f + r) from fun e => h (by rw [e.2]; exact lt.le))]

/-- **The static directions on the static series**, truncated at any age `T` not past the horizon
of the direction on its own slot. -/
theorem staticDir_staticSlot (coords : ∀ c < L, IsCoord A l (c * f + r)) (r₁f : r₁ < f)
    (ne : (l, r) ≠ (l₁, r₁)) (head : signal hA l₁ r₁ ≠ 0) (rf : r < f) {a T : ℕ}
    (sel : ∀ n < max L T, n * f + r₁ ≤ span A) (l' : Label) {r' : ℕ} (r'f : r' < f)
    (inside : ∀ n < T, n * f + r' ≤ span A ∨ l' = .Y) (le : (l', r') = (l, r) → T ≤ L)
    (aL : a < L) :
    PhaseCoords.D (staticDir hA f L l₁ r₁ l r a) (staticSlot hA f T l₁ r₁ l' r')
      = if (l', r') = (l, r) ∧ a < T then X ^ a else 0 := by
  set δ := staticDir hA f L l₁ r₁ l r a with hδ
  have f0 : 0 < f := by omega
  have other : ∀ k, k < f → ∀ n m c : ℕ, k < f → (n * f + k = c * f + r ↔ n = c ∧ k = r) := by
    intro k kf n _ c _
    constructor
    · intro h
      have h2 := congrArg (· % f) h
      simp only [Nat.mul_add_mod', Nat.mod_eq_of_lt kf, Nat.mod_eq_of_lt rf] at h2
      subst h2
      exact ⟨Nat.eq_of_mul_eq_mul_right f0 (by omega), rfl⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  have act : ∀ (s : Label) (q n : ℕ), q < f → (n * f + q ≤ span A ∨ s = .Y) →
      δ (signal hA s (n * f + q))
        = if (s, q) = (l, r) ∧ a ≤ n ∧ n < L then coeff (n - a) (slotSeries hA f L l₁ r₁)
          else 0 := by
    intro s q n qf h
    rw [hδ, staticDir_signal hA coords a s h]
    by_cases e : (s, q) = (l, r) ∧ a ≤ n ∧ n < L
    · obtain ⟨es, an, nL⟩ := e
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 es
      rw [ite_eq_left ⟨es, an, nL⟩, sum_eq_single n]
      · rw [ite_eq_left ⟨rfl, rfl⟩, mul_one]
      · intro c _ cn
        rw [ite_eq_right fun h => cn ((other _ qf n 0 c qf).1 h.2).1.symm, mul_zero]
      · exact fun h => (h (mem_Ico.2 ⟨an, nL⟩)).elim
    · rw [ite_eq_right e]
      refine sum_eq_zero fun c hc => ?_
      rw [ite_eq_right, mul_zero]
      rintro ⟨es, h⟩
      obtain ⟨h1, h2⟩ := (other _ qf n 0 c qf).1 h
      rw [mem_Ico] at hc
      exact e ⟨Prod.ext es h2, h1 ▸ hc.1, h1 ▸ hc.2⟩
  have coeffG : ∀ U n, n < U → n < max L T → ∀ V, n < V →
      coeff n (slotSeries hA f U l₁ r₁) = coeff n (slotSeries hA f V l₁ r₁) := by
    intro U n h _ V hV
    rw [slotSeries, slotSeries, coeff_mk, coeff_mk, ite_eq_left h, ite_eq_left hV]
  -- the selected series is a constant
  have g0 : ∀ n < max L T, ∀ U, δ (coeff n (slotSeries hA f U l₁ r₁)) = 0 := by
    intro n hn U
    rw [slotSeries, coeff_mk]
    split_ifs
    · rw [act l₁ r₁ n r₁f (.inl (sel n hn)), ite_eq_right fun h => ne h.1.symm]
    · exact map_zero _
  set g := slotSeries hA f T l₁ r₁ with hg
  have headg : ∀ T0 : 0 < T, constantCoeff g ≠ 0 := by
    intro T0
    rw [← coeff_zero_eq_constantCoeff_apply, hg, slotSeries, coeff_mk, ite_eq_left T0, zero_mul,
      zero_add]
    exact head
  ext n
  rw [coeff_D, staticSlot, coeff_mk]
  by_cases nT : n < T
  swap
  · rw [ite_eq_right nT, map_zero]
    split_ifs with h
    · rw [coeff_X_pow, ite_eq_right (by omega)]
    · rw [map_zero]
  have T0 : 0 < T := by omega
  rw [ite_eq_left nT, ← hg]
  have inv0 : ∀ j ≤ n, δ (coeff j g⁻¹) = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      have e1 := congrArg (fun x => δ (coeff j x)) (PowerSeries.mul_inv_cancel _ (headg T0))
      beta_reduce at e1
      have z : δ (coeff j (1 : HField⟦X⟧)) = 0 := by
        rw [coeff_one]
        split_ifs <;> simp
      rw [z, coeff_mul, map_sum, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        sum_range_succ'] at e1
      have rest : ∑ i ∈ range j, δ (coeff (i + 1) g * coeff (j - (i + 1)) g⁻¹) = 0 := by
        refine sum_eq_zero fun i hi => ?_
        rw [mem_range] at hi
        refine deriv_mul_zero _ ?_ (ih _ (by omega) (by omega))
        exact g0 _ (lt_of_lt_of_le (by omega : i + 1 < T) (le_max_right _ _)) T
      have g00 : δ (coeff 0 g) = 0 := g0 0 (lt_of_lt_of_le T0 (le_max_right _ _)) T
      rw [rest, zero_add, Nat.sub_zero, deriv_mul, g00, mul_zero, add_zero, mul_eq_zero] at e1
      refine e1.resolve_left ?_
      rw [coeff_zero_eq_constantCoeff_apply]
      exact headg T0
  have slot : ∀ j ≤ n, δ (coeff j (slotSeries hA f T l' r'))
      = if (l', r') = (l, r) ∧ a ≤ j then coeff (j - a) g else 0 := by
    intro j hj
    have jT : j < T := by omega
    rw [slotSeries, coeff_mk, ite_eq_left jT, act l' r' j r'f (inside j jT)]
    by_cases h : (l', r') = (l, r) ∧ a ≤ j
    · have jL : j < L := lt_of_lt_of_le jT (le h.1)
      rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2, jL⟩]
      exact coeffG L (j - a) (by omega) (lt_of_lt_of_le (by omega : j - a < L) (le_max_left _ _))
        T (by omega)
    · rw [ite_eq_right h, ite_eq_right fun c => h ⟨c.1, c.2.1⟩]
  have prod : δ (coeff n (slotSeries hA f T l' r' * g⁻¹))
      = ∑ j ∈ range (n + 1), (if (l', r') = (l, r) ∧ a ≤ j then coeff (j - a) g else 0)
          * coeff (n - j) g⁻¹ := by
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [deriv_mul, inv0 _ (by omega), mul_zero, zero_add, slot j (by omega), mul_comm]
  rw [prod]
  by_cases es : (l', r') = (l, r)
  swap
  · simp [es]
  by_cases an : a ≤ n
  swap
  · rw [sum_eq_zero fun j hj => by
      rw [mem_range] at hj
      rw [ite_eq_right fun c => an (c.2.trans (by omega)), zero_mul]]
    split_ifs with h
    · rw [coeff_X_pow, ite_eq_right (by omega)]
    · rw [map_zero]
  have aT : a < T := by omega
  rw [ite_eq_left ⟨es, aT⟩, coeff_X_pow]
  simp only [es, true_and]
  have shift : ∑ j ∈ range (n + 1), (if a ≤ j then coeff (j - a) g else 0) * coeff (n - j) g⁻¹
      = coeff (n - a) (g * g⁻¹) := by
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      show n + 1 = a + (n - a + 1) by omega, sum_range_add,
      sum_eq_zero fun j hj => by
        rw [mem_range] at hj
        rw [ite_eq_right (by omega), zero_mul], zero_add]
    refine sum_congr rfl fun j _ => ?_
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left, Nat.sub_add_eq]
  rw [shift, PowerSeries.mul_inv_cancel _ (headg T0), coeff_one]
  exact if_congr (by omega) rfl rfl

/-- **Two static directions commute**, the coordinates of each inside the span. -/
theorem staticDir_comm_of_coords {L' r' : ℕ} {l' : Label}
    (coords : ∀ c < L, IsCoord A l (c * f + r)) (coords' : ∀ c < L', IsCoord A l' (c * f + r'))
    (r₁f : r₁ < f) (ne : (l, r) ≠ (l₁, r₁)) (ne' : (l', r') ≠ (l₁, r₁)) (rf : r < f) (r'f : r' < f)
    (sel : ∀ n < max L L', n * f + r₁ ≤ span A) (a b : ℕ) (x : HField) :
    staticDir hA f L l₁ r₁ l r a (staticDir hA f L' l₁ r₁ l' r' b x)
      = staticDir hA f L' l₁ r₁ l' r' b (staticDir hA f L l₁ r₁ l r a x) := by
  set δ := staticDir hA f L l₁ r₁ l r a with hδ
  set δ' := staticDir hA f L' l₁ r₁ l' r' b with hδ'
  have f0 : 0 < f := by omega
  have kill : ∀ (L : ℕ) (l : Label) (r : ℕ), (∀ c < L, IsCoord A l (c * f + r)) → r < f →
      (l, r) ≠ (l₁, r₁) → ∀ U a n, n * f + r₁ ≤ span A →
      staticDir hA f L l₁ r₁ l r a (coeff n (slotSeries hA f U l₁ r₁)) = 0 := by
    intro L l r co rf ne U a n hn
    rw [slotSeries, coeff_mk]
    split_ifs
    swap
    · exact map_zero _
    rw [staticDir_signal hA co a l₁ (.inl hn)]
    refine sum_eq_zero fun c _ => ?_
    rw [ite_eq_right, mul_zero]
    rintro ⟨e1, e2⟩
    have h2 := congrArg (· % f) e2
    simp only [Nat.mul_add_mod', Nat.mod_eq_of_lt r₁f, Nat.mod_eq_of_lt rf] at h2
    exact ne (by rw [e1, h2])
  have twice : ∀ (d e : IntDeriv HField) (L : ℕ) (s : Label) (q b' : ℕ),
      (∀ c < L, IsCoord A s (c * f + q)) → (∀ n < L - b', d (coeff n
        (slotSeries hA f L l₁ r₁)) = 0) →
      (∀ x, e x = ∑ c ∈ Ico b' L,
        coeff (c - b') (slotSeries hA f L l₁ r₁) * nativeDeriv hA s (c * f + q) x) →
      ∀ lab, ∀ k ≤ span A, d (e (signal hA lab k)) = 0 := by
    intro d e L s q b' co dG eq lab k hk
    rw [eq, map_sum]
    refine sum_eq_zero fun c hc => ?_
    rw [mem_Ico] at hc
    rw [nativeDeriv_signal hA (co c hc.2) lab hk]
    refine deriv_mul_zero d (dG _ (by omega)) ?_
    split_ifs
    · exact deriv_one d
    · exact map_zero d
  set E : IntDeriv HField := ofLeibniz (fun y => δ (δ' y) - δ' (δ y))
    (fun u w => by simp only [map_add]; ring)
    (fun u w => by simp only [Derivation.leibniz, smul_eq_mul, map_add]; ring) with hE
  have Ev : ∀ y, E y = δ (δ' y) - δ' (δ y) := fun y => rfl
  have sig : ∀ lab, ∀ k ≤ span A, E (signal hA lab k) = 0 := fun lab k hk => by
    rw [Ev, twice δ δ' L' l' r' b coords' (fun n hn => kill L l r coords rf ne L' a n
        (sel n (lt_of_lt_of_le (by omega : n < L') (le_max_right _ _))))
        (fun y => staticDir_apply ..) lab k hk,
      twice δ' δ L l r a coords (fun n hn => kill L' l' r' coords' r'f ne' L b n
        (sel n (lt_of_lt_of_le (by omega : n < L) (le_max_left _ _))))
        (fun y => staticDir_apply ..) lab k hk, sub_self]
  have low := deriv_hK_of_signals hA E (n := span A + 1) fun lab k hk => sig lab k (by omega)
  have high : ∀ k, span A < k → E (hK k) = 0 := by
    intro k hk
    have z : ∀ (L : ℕ) (s : Label) (q b' : ℕ), staticDir hA f L l₁ r₁ s q b' (hK k) = 0 := by
      intro L s q b'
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

end Directions

/-! ### The two mixed derivatives, modulo `T ^ K` -/

section Mixed

variable {A : Type*} [CommRing A]

theorem X_pow_dvd_D {d : Derivation ℤ A A} {n : ℕ} {φ : A⟦X⟧} (h : (X : A⟦X⟧) ^ n ∣ φ) :
    (X : A⟦X⟧) ^ n ∣ PhaseCoords.D d φ := by
  rw [X_pow_dvd_iff] at h ⊢
  intro m hm
  rw [coeff_D, h m hm, map_zero]

theorem coeff_zero_sortOp (b x : A⟦X⟧) {wA wB : ℕ → ℤ} (first : wA 0 = wB 0) :
    coeff 0 (sortOp b wA wB x) = 0 := by
  rw [coeff_sortOp]
  simp [first]

/-- With no constant term on the second factor, the coefficient at `h` of a product reads the first
factor below `h`. -/
theorem coeff_mul_of_dvd_sub {G G' x : A⟦X⟧} {K h : ℕ} (hK : h ≤ K) (x0 : coeff 0 x = 0)
    (hG : (X : A⟦X⟧) ^ K ∣ G - G') : coeff h (G * x) = coeff h (G' * x) := by
  have gj : ∀ j < h, coeff j G = coeff j G' := fun j hj => by
    rw [← sub_eq_zero, ← map_sub]
    exact X_pow_dvd_iff.1 hG j (by omega)
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  rcases Nat.eq_zero_or_pos p.2 with z | z
  · rw [z, x0, mul_zero, mul_zero]
  · rw [gj p.1 (by omega)]

variable {ι : Type*} [DecidableEq ι]

/-- **The two mixed derivatives**, with donor directions only through the actual donor age `L`.
The pairing may use a longer horizon `h γ₀`, but adjacent columns are tested only when both
donor directions exist. The opposed coordinates obey `eq:instantaneous` modulo `T ^ K`. -/
theorem constant_subdiagonals_mod_on_horizons [IsDomain A] [CharZero A] {Γ : Finset ι}
    {b P Q Φs Ps Φs1 Φs2 : A⟦X⟧} {F Φ Φ1 Φj : ι → A⟦X⟧} {Φ2 : ι → A⟦X⟧}
    {wA wB : ι → ℕ → ℤ} {h : ι → ℕ} {wAs wBs : ℕ → ℤ} {hs K L : ℕ} {γ₀ : ι} (hγ : γ₀ ∈ Γ)
    {δd δj : ℕ → Derivation ℤ A A}
    (zero : inverseSum Γ b P Q F Φ Φs Ps wA wB h wAs wBs hs = 0)
    (hK : ∀ γ ∈ Γ, h γ ≤ K) (hsK : hs ≤ K)
    (first : ∀ γ ∈ Γ, wA γ 0 = wB γ 0) (firsts : wAs 0 = wBs 0)
    (border : h γ₀ ≤ L + 1) (top : L < h γ₀ → wA γ₀ (h γ₀) = wB γ₀ (h γ₀))
    (db : ∀ a ≤ L, ∀ i, δd a (coeff i b) = 0) (jb : ∀ a ≤ h γ₀, ∀ i, δj a (coeff i b) = 0)
    (dP : ∀ a ≤ L, ∀ i, δd a (coeff i P) = 0) (jP : ∀ a ≤ h γ₀, ∀ i, δj a (coeff i P) = 0)
    (dQ : ∀ a ≤ L, ∀ i, δd a (coeff i Q) = 0) (jQ : ∀ a ≤ h γ₀, ∀ i, δj a (coeff i Q) = 0)
    (dPs : ∀ a ≤ L, ∀ i, δd a (coeff i Ps) = 0)
    (jPs : ∀ a ≤ h γ₀, ∀ i, δj a (coeff i Ps) = 0)
    (dF : ∀ γ ∈ Γ, ∀ a ≤ L, PhaseCoords.D (δd a) (F γ) = if γ = γ₀ then X ^ a else 0)
    (jF : ∀ γ ∈ Γ, ∀ a ≤ h γ₀, PhaseCoords.D (δj a) (F γ) = 0)
    (dΦ : ∀ γ ∈ Γ, ∀ a ≤ L, (X : A⟦X⟧) ^ K ∣ PhaseCoords.D (δd a) (Φ γ) - X ^ a * Φ1 γ)
    (jΦ : ∀ γ ∈ Γ, ∀ a ≤ h γ₀, (X : A⟦X⟧) ^ K ∣ PhaseCoords.D (δj a) (Φ γ) - X ^ a * Φj γ)
    (jΦ1 : ∀ γ ∈ Γ, ∀ a ≤ h γ₀, (X : A⟦X⟧) ^ K ∣ PhaseCoords.D (δj a) (Φ1 γ) - X ^ a * Φ2 γ)
    (dΦs : ∀ a ≤ L, (X : A⟦X⟧) ^ K ∣ PhaseCoords.D (δd a) Φs - X ^ a * Φs1)
    (jΦs1 : ∀ a ≤ h γ₀, (X : A⟦X⟧) ^ K ∣ PhaseCoords.D (δj a) Φs1 - X ^ a * Φs2)
    (P0 : constantCoeff P ≠ 0) (Q0 : constantCoeff Q ≠ 0) (Φ0 : constantCoeff (Φj γ₀) ≠ 0) :
    ∀ s, coeff s b ≠ 0 → ∀ a, a + 1 + s ≤ h γ₀ → a + 1 ≤ L →
      wA γ₀ (a + 1) - wB γ₀ (a + 1 + s) = wA γ₀ a - wB γ₀ (a + s) := by
  have mixed : ∀ a l, a ≤ L → l ≤ h γ₀ →
      (∑ γ ∈ Γ, coeff (h γ) (X ^ (a + l) * (Q * Φ2 γ * sortOp b (wA γ) (wB γ) (P * F γ)))) +
        coeff hs (X ^ (a + l) * (Q * Φs2 * sortOp b wAs wBs Ps)) +
        coeff (h γ₀) (Q * Φj γ₀ * (X ^ l * sortOp b (wA γ₀) (wB γ₀) (P * X ^ a))) = 0 := by
    intro a l ha hl
    have dK : ∀ u v x, PhaseCoords.D (δd a) (sortOp b u v x)
        = sortOp b u v (PhaseCoords.D (δd a) x) := fun u v => D_sortOp _ (db a ha) u v
    have jK : ∀ u v x, PhaseCoords.D (δj l) (sortOp b u v x)
        = sortOp b u v (PhaseCoords.D (δj l) x) := fun u v => D_sortOp _ (jb l hl) u v
    have dQ0 : PhaseCoords.D (δd a) Q = 0 := by ext n; simp [dQ a ha]
    have jQ0 : PhaseCoords.D (δj l) Q = 0 := by ext n; simp [jQ l hl]
    have dP0 : PhaseCoords.D (δd a) P = 0 := by ext n; simp [dP a ha]
    have jP0 : PhaseCoords.D (δj l) P = 0 := by ext n; simp [jP l hl]
    have dPs0 : PhaseCoords.D (δd a) Ps = 0 := by ext n; simp [dPs a ha]
    have jPs0 : PhaseCoords.D (δj l) Ps = 0 := by ext n; simp [jPs l hl]
    -- the second derivative of an opposed coordinate
    have second : ∀ φ φ1 φj φ2 : A⟦X⟧,
        (X : A⟦X⟧) ^ K ∣ PhaseCoords.D (δd a) φ - X ^ a * φ1 →
        (X : A⟦X⟧) ^ K ∣ PhaseCoords.D (δj l) φ1 - X ^ l * φ2 →
        (X : A⟦X⟧) ^ K ∣ PhaseCoords.D (δj l) (PhaseCoords.D (δd a) φ) - X ^ (a + l) * φ2 := by
      intro φ φ1 _ φ2 h1 h2
      have e : PhaseCoords.D (δj l) (PhaseCoords.D (δd a) φ) - X ^ (a + l) * φ2
          = PhaseCoords.D (δj l) (PhaseCoords.D (δd a) φ - X ^ a * φ1)
            + X ^ a * (PhaseCoords.D (δj l) φ1 - X ^ l * φ2) := by
        rw [D_sub, D_mul, D_X_pow, pow_add]
        ring
      rw [e]
      exact dvd_add (X_pow_dvd_D h1) (h2.mul_left _)
    have term : ∀ γ ∈ Γ, coeff (h γ) (PhaseCoords.D (δj l) (PhaseCoords.D (δd a)
          (Q * Φ γ * sortOp b (wA γ) (wB γ) (P * F γ)))) =
        coeff (h γ) (X ^ (a + l) * (Q * Φ2 γ * sortOp b (wA γ) (wB γ) (P * F γ))) +
          (if γ = γ₀ then coeff (h γ₀) (Q * Φj γ₀
            * (X ^ l * sortOp b (wA γ₀) (wB γ₀) (P * X ^ a))) else 0) := by
      intro γ hγ'
      have z1 : PhaseCoords.D (δj l) (if γ = γ₀ then (X : A⟦X⟧) ^ a else 0) = 0 := by
        split_ifs <;> simp [D_X_pow]
      have e : PhaseCoords.D (δj l) (PhaseCoords.D (δd a)
            (Q * Φ γ * sortOp b (wA γ) (wB γ) (P * F γ)))
          = Q * PhaseCoords.D (δj l) (PhaseCoords.D (δd a) (Φ γ))
              * sortOp b (wA γ) (wB γ) (P * F γ)
            + Q * PhaseCoords.D (δj l) (Φ γ)
              * sortOp b (wA γ) (wB γ) (P * if γ = γ₀ then X ^ a else 0) := by
        simp only [D_mul, D_add, dK, jK, dQ0, jQ0, dP0, jP0, dF γ hγ' a ha, jF γ hγ' l hl, z1,
          zero_mul, mul_zero, add_zero, zero_add, sortOp_zero, D_zero]
        ring
      have t1 : coeff (h γ) (Q * PhaseCoords.D (δj l) (PhaseCoords.D (δd a) (Φ γ))
            * sortOp b (wA γ) (wB γ) (P * F γ))
          = coeff (h γ) (Q * (X ^ (a + l) * Φ2 γ) * sortOp b (wA γ) (wB γ) (P * F γ)) := by
        refine coeff_mul_of_dvd_sub (hK γ hγ') (coeff_zero_sortOp _ _ (first γ hγ')) ?_
        rw [← mul_sub]
        exact (second _ _ (Φj γ) _ (dΦ γ hγ' a ha) (jΦ1 γ hγ' l hl)).mul_left _
      have t2 : coeff (h γ) (Q * PhaseCoords.D (δj l) (Φ γ)
            * sortOp b (wA γ) (wB γ) (P * if γ = γ₀ then X ^ a else 0))
          = coeff (h γ) (Q * (X ^ l * Φj γ)
            * sortOp b (wA γ) (wB γ) (P * if γ = γ₀ then X ^ a else 0)) := by
        refine coeff_mul_of_dvd_sub (hK γ hγ') (coeff_zero_sortOp _ _ (first γ hγ')) ?_
        rw [← mul_sub]
        exact (jΦ γ hγ' l hl).mul_left _
      rw [e, map_add, t1, t2]
      congr 1
      · congr 1
        ring
      split_ifs with c
      · subst c
        congr 1
        ring
      · rw [mul_zero, sortOp_zero, mul_zero, map_zero]
    have sel : coeff hs (PhaseCoords.D (δj l) (PhaseCoords.D (δd a)
          (Q * Φs * sortOp b wAs wBs Ps)))
        = coeff hs (X ^ (a + l) * (Q * Φs2 * sortOp b wAs wBs Ps)) := by
      have e : PhaseCoords.D (δj l) (PhaseCoords.D (δd a) (Q * Φs * sortOp b wAs wBs Ps))
          = Q * PhaseCoords.D (δj l) (PhaseCoords.D (δd a) Φs) * sortOp b wAs wBs Ps := by
        simp only [D_mul, D_add, dK, jK, dQ0, jQ0, dPs0, jPs0, zero_mul, mul_zero, add_zero,
          zero_add, sortOp_zero, D_zero]
      rw [e, show X ^ (a + l) * (Q * Φs2 * sortOp b wAs wBs Ps)
          = Q * (X ^ (a + l) * Φs2) * sortOp b wAs wBs Ps by ring]
      refine coeff_mul_of_dvd_sub hsK (coeff_zero_sortOp _ _ firsts) ?_
      rw [← mul_sub]
      exact (second _ _ 0 _ (dΦs a ha) (jΦs1 l hl)).mul_left _
    have h0 := congrArg (fun x => δj l (δd a x)) zero
    simp only [inverseSum, map_add, map_sum, map_zero, ← coeff_D] at h0
    rw [sum_congr rfl term, sel, sum_add_distrib, sum_ite_eq' Γ γ₀, ite_eq_left hγ] at h0
    rw [← h0]
    ring
  have diagonal_eq (step : ∀ a, a + 1 ≤ h γ₀ → a + 1 ≤ L →
      wA γ₀ (a + 1) - wB γ₀ (a + 1) = wA γ₀ a - wB γ₀ a) :
      ∀ j ≤ h γ₀, j ≤ L → wA γ₀ j = wB γ₀ j := by
    intro j
    induction j with
    | zero => exact fun _ _ => first γ₀ hγ
    | succ j ih =>
      intro hj hjL
      have eq := step j hj hjL
      have lo := ih (by omega) (by omega)
      omega
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro bs a ha hL
    obtain ⟨l, hl⟩ : ∃ l, h γ₀ = a + l + 1 + s := ⟨h γ₀ - (a + 1 + s), by omega⟩
    set W := X ^ l * sortOp b (wA γ₀) (wB γ₀) (P * X ^ (a + 1))
      - X ^ (l + 1) * sortOp b (wA γ₀) (wB γ₀) (P * X ^ a) with hW
    have diff : coeff (a + l + 1 + s) (Q * Φj γ₀ * W) = 0 := by
      rw [← hl]
      have h1 := mixed (a + 1) l (by omega) (by omega)
      have h2 := mixed a (l + 1) (by omega) (by omega)
      rw [show a + (l + 1) = a + 1 + l by omega] at h2
      rw [hW, mul_sub, map_sub]
      linear_combination h1 - h2
    have low : ∀ m ≤ a + l, coeff m W = 0 := by
      intro m hm
      rw [hW, map_sub, coeff_X_pow_mul', coeff_X_pow_mul']
      have z1 : (if l ≤ m then coeff (m - l) (sortOp b (wA γ₀) (wB γ₀) (P * X ^ (a + 1))) else 0)
          = 0 := by
        split_ifs
        · exact coeff_sortOp_shift_of_lt _ _ _ _ (by omega)
        · rfl
      have z2 : (if l + 1 ≤ m then coeff (m - (l + 1)) (sortOp b (wA γ₀) (wB γ₀) (P * X ^ a))
          else 0) = 0 := by
        split_ifs
        · rcases lt_or_ge (m - (l + 1)) a with c | c
          · exact coeff_sortOp_shift_of_lt _ _ _ _ c
          · omega
        · rfl
      rw [z1, z2, sub_zero]
    have level : ∀ t, coeff (a + l + 1 + t) W = ∑ n ∈ range (t + 1),
        coeff n P * coeff (t - n) b * ((wA γ₀ (a + n + 1) - wB γ₀ (a + 1 + t) - wA γ₀ (a + n) +
          wB γ₀ (a + t) : ℤ) : A) := by
      intro t
      rw [hW, map_sub, coeff_X_pow_mul', coeff_X_pow_mul',
        ite_eq_left (by omega : l ≤ a + l + 1 + t),
        ite_eq_left (by omega : l + 1 ≤ a + l + 1 + t),
        show a + l + 1 + t - l = a + 1 + t by omega,
        show a + l + 1 + t - (l + 1) = a + t by omega, coeff_sortOp_shift,
        coeff_sortOp_shift, ← sum_sub_distrib]
      refine sum_congr rfl fun n _ => ?_
      rw [show a + 1 + n = a + n + 1 by omega]
      push_cast
      ring
    have lower : ∀ t ≤ s, ∀ n ≤ t, t - n < s →
        coeff (t - n) b * ((wA γ₀ (a + n + 1) - wB γ₀ (a + 1 + t) - wA γ₀ (a + n) + wB γ₀ (a + t) :
            ℤ) : A)
          = 0 := by
      intro t ht n hn hlt
      by_cases c : coeff (t - n) b = 0
      · rw [c, zero_mul]
      have eq : wA γ₀ (a + n + 1) - wB γ₀ (a + 1 + t) =
          wA γ₀ (a + n) - wB γ₀ (a + t) := by
        by_cases hfit : a + n + 1 ≤ L
        · have step := ih (t - n) hlt c (a + n) (by omega) hfit
          rwa [show a + n + 1 + (t - n) = a + 1 + t by omega,
            show a + n + (t - n) = a + t by omega] at step
        -- The only missing column is the last one of the main diagonal.
        have eqh : a + n + 1 = h γ₀ := by omega
        have et : n = t := by omega
        have b0 : coeff 0 b ≠ 0 := by rwa [et, Nat.sub_self] at c
        have lower_eq := diagonal_eq (fun j hj jL => by
          simpa only [add_zero] using ih 0 (by omega) b0 j (by omega) jL) (a + n)
            (by omega) (by omega)
        rw [← et, eqh, show a + 1 + n = h γ₀ by omega, top (by omega),
          lower_eq, sub_self, sub_self]
      rw [show wA γ₀ (a + n + 1) - wB γ₀ (a + 1 + t) - wA γ₀ (a + n) + wB γ₀ (a + t) = 0 by omega,
        Int.cast_zero, mul_zero]
    have van : ∀ m < a + l + 1 + s, coeff m W = 0 := by
      intro m hm
      by_cases c : m ≤ a + l
      · exact low m c
      obtain ⟨t, rfl⟩ : ∃ t, m = a + l + 1 + t := ⟨m - (a + l + 1), by omega⟩
      rw [level]
      refine sum_eq_zero fun n hn => ?_
      rw [mem_range] at hn
      rw [mul_assoc, lower t (by omega) n (by omega) (by omega), mul_zero]
    have top : coeff (a + l + 1 + s) W =
        constantCoeff P * coeff s b * ((wA γ₀ (a + 1) - wB γ₀ (a + 1 + s) - wA γ₀ a + wB γ₀ (a + s)
            : ℤ) : A)
          := by
      have rest : ∀ n ∈ range s, coeff (n + 1) P * coeff (s - (n + 1)) b *
          ((wA γ₀ (a + (n + 1) + 1) - wB γ₀ (a + 1 + s) - wA γ₀ (a + (n + 1)) + wB γ₀ (a + s) : ℤ)
              : A)
            = 0 := fun n hn => by
        rw [mem_range] at hn
        rw [mul_assoc, lower s le_rfl (n + 1) (by omega) (by omega), mul_zero]
      rw [level, sum_range_succ', sum_eq_zero rest, zero_add,
        coeff_zero_eq_constantCoeff_apply]
      simp only [Nat.sub_zero, Nat.add_zero]
    rw [coeff_mul_of_vanishing van, top, map_mul] at diff
    have : ((wA γ₀ (a + 1) - wB γ₀ (a + 1 + s) - wA γ₀ a + wB γ₀ (a + s) : ℤ) : A) = 0 := by
      simpa only [mul_eq_zero, Q0, Φ0, P0, bs, false_or] using diff
    rw [Int.cast_eq_zero] at this
    omega

/-- The mixed derivative calculation when the donor is present through the full pairing horizon. -/
theorem constant_subdiagonals_mod [IsDomain A] [CharZero A] {Γ : Finset ι}
    {b P Q Φs Ps Φs1 Φs2 : A⟦X⟧} {F Φ Φ1 Φj : ι → A⟦X⟧} {Φ2 : ι → A⟦X⟧}
    {wA wB : ι → ℕ → ℤ} {h : ι → ℕ} {wAs wBs : ℕ → ℤ} {hs K : ℕ} {γ₀ : ι} (hγ : γ₀ ∈ Γ)
    {δd δj : ℕ → Derivation ℤ A A}
    (zero : inverseSum Γ b P Q F Φ Φs Ps wA wB h wAs wBs hs = 0)
    (hK : ∀ γ ∈ Γ, h γ ≤ K) (hsK : hs ≤ K)
    (first : ∀ γ ∈ Γ, wA γ 0 = wB γ 0) (firsts : wAs 0 = wBs 0)
    (db : ∀ a ≤ h γ₀, ∀ i, δd a (coeff i b) = 0) (jb : ∀ a ≤ h γ₀, ∀ i, δj a (coeff i b) = 0)
    (dP : ∀ a ≤ h γ₀, ∀ i, δd a (coeff i P) = 0) (jP : ∀ a ≤ h γ₀, ∀ i, δj a (coeff i P) = 0)
    (dQ : ∀ a ≤ h γ₀, ∀ i, δd a (coeff i Q) = 0) (jQ : ∀ a ≤ h γ₀, ∀ i, δj a (coeff i Q) = 0)
    (dPs : ∀ a ≤ h γ₀, ∀ i, δd a (coeff i Ps) = 0)
    (jPs : ∀ a ≤ h γ₀, ∀ i, δj a (coeff i Ps) = 0)
    (dF : ∀ γ ∈ Γ, ∀ a ≤ h γ₀, PhaseCoords.D (δd a) (F γ) = if γ = γ₀ then X ^ a else 0)
    (jF : ∀ γ ∈ Γ, ∀ a ≤ h γ₀, PhaseCoords.D (δj a) (F γ) = 0)
    (dΦ : ∀ γ ∈ Γ, ∀ a ≤ h γ₀, (X : A⟦X⟧) ^ K ∣ PhaseCoords.D (δd a) (Φ γ) - X ^ a * Φ1 γ)
    (jΦ : ∀ γ ∈ Γ, ∀ a ≤ h γ₀, (X : A⟦X⟧) ^ K ∣ PhaseCoords.D (δj a) (Φ γ) - X ^ a * Φj γ)
    (jΦ1 : ∀ γ ∈ Γ, ∀ a ≤ h γ₀, (X : A⟦X⟧) ^ K ∣ PhaseCoords.D (δj a) (Φ1 γ) - X ^ a * Φ2 γ)
    (dΦs : ∀ a ≤ h γ₀, (X : A⟦X⟧) ^ K ∣ PhaseCoords.D (δd a) Φs - X ^ a * Φs1)
    (jΦs1 : ∀ a ≤ h γ₀, (X : A⟦X⟧) ^ K ∣ PhaseCoords.D (δj a) Φs1 - X ^ a * Φs2)
    (P0 : constantCoeff P ≠ 0) (Q0 : constantCoeff Q ≠ 0) (Φ0 : constantCoeff (Φj γ₀) ≠ 0) :
    ∀ s, coeff s b ≠ 0 → ∀ a, a + 1 + s ≤ h γ₀ →
      wA γ₀ (a + 1) - wB γ₀ (a + 1 + s) = wA γ₀ a - wB γ₀ (a + s) := by
  intro s bs a ha
  exact constant_subdiagonals_mod_on_horizons hγ zero hK hsK first firsts (le_add_right le_rfl)
    (fun ht => (lt_irrefl _ ht).elim) db jb dP jP dQ jQ dPs jPs dF jF dΦ jΦ jΦ1 dΦs jΦs1
    P0 Q0 Φ0 s bs a ha (Nat.le_trans (Nat.le_add_right _ _) ha)

/-- **`eq:donor`**, the opposed coordinates obeying `eq:instantaneous` modulo `T ^ K`: once every
static term vanishes, `b D_{wA} P_* = D_{wB}(b P_*)` through the last age of the selected
class. -/
theorem donor_mod [IsDomain A] {Γ : Finset ι} {b P Q Φs Ps Φsj : A⟦X⟧}
    {F Φ Φj : ι → A⟦X⟧} {wA wB : ι → ℕ → ℤ} {h : ι → ℕ} {wAs wBs : ℕ → ℤ} {hs K : ℕ}
    {δj : ℕ → Derivation ℤ A A}
    (zero : inverseSum Γ b P Q F Φ Φs Ps wA wB h wAs wBs hs = 0) (hsK : hs ≤ K)
    (jb : ∀ a < hs, ∀ i, δj a (coeff i b) = 0) (jP : ∀ a < hs, ∀ i, δj a (coeff i P) = 0)
    (jQ : ∀ a < hs, ∀ i, δj a (coeff i Q) = 0) (jPs : ∀ a < hs, ∀ i, δj a (coeff i Ps) = 0)
    (jF : ∀ γ ∈ Γ, ∀ a < hs, PhaseCoords.D (δj a) (F γ) = 0)
    (jΦs : ∀ a < hs, (X : A⟦X⟧) ^ K ∣ PhaseCoords.D (δj a) Φs - X ^ a * Φsj)
    (static : ∀ γ ∈ Γ, ∀ m ≤ h γ, coeff m (sortOp b (wA γ) (wB γ) (P * F γ)) = 0)
    (head : wAs 0 = wBs 0) (Q0 : constantCoeff Q ≠ 0) (Φ0 : constantCoeff Φsj ≠ 0) :
    ∀ m ≤ hs, coeff m (sortOp b wAs wBs Ps) = 0 := by
  have h0 : coeff 0 (sortOp b wAs wBs Ps) = 0 := coeff_zero_sortOp _ _ head
  have eqs : ∀ l < hs, coeff (hs - l) (Q * Φsj * sortOp b wAs wBs Ps) = 0 := by
    intro l hl
    have jK : ∀ u v x, PhaseCoords.D (δj l) (sortOp b u v x)
        = sortOp b u v (PhaseCoords.D (δj l) x) := fun u v => D_sortOp _ (jb l hl) u v
    have jQ0 : PhaseCoords.D (δj l) Q = 0 := by ext n; simp [jQ l hl]
    have jP0 : PhaseCoords.D (δj l) P = 0 := by ext n; simp [jP l hl]
    have jPs0 : PhaseCoords.D (δj l) Ps = 0 := by ext n; simp [jPs l hl]
    have term : ∀ γ ∈ Γ, coeff (h γ) (PhaseCoords.D (δj l)
        (Q * Φ γ * sortOp b (wA γ) (wB γ) (P * F γ))) = 0 := by
      intro γ hγ
      have : PhaseCoords.D (δj l) (Q * Φ γ * sortOp b (wA γ) (wB γ) (P * F γ))
          = Q * PhaseCoords.D (δj l) (Φ γ) * sortOp b (wA γ) (wB γ) (P * F γ) := by
        simp only [D_mul, jK, jQ0, jP0, jF γ hγ l hl, zero_mul, mul_zero, add_zero, zero_add,
          sortOp_zero]
      rw [this, coeff_mul]
      refine sum_eq_zero fun p hp => ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      rw [static γ hγ p.2 (by omega), mul_zero]
    have sel : PhaseCoords.D (δj l) (Q * Φs * sortOp b wAs wBs Ps)
        = Q * PhaseCoords.D (δj l) Φs * sortOp b wAs wBs Ps := by
      simp only [D_mul, jK, jQ0, jPs0, zero_mul, mul_zero, add_zero, zero_add, sortOp_zero]
    have h1 := congrArg (δj l) zero
    simp only [inverseSum, map_add, map_sum, map_zero, ← coeff_D] at h1
    have e : coeff hs (Q * PhaseCoords.D (δj l) Φs * sortOp b wAs wBs Ps)
        = coeff hs (Q * (X ^ l * Φsj) * sortOp b wAs wBs Ps) := by
      refine coeff_mul_of_dvd_sub hsK h0 ?_
      rw [← mul_sub]
      exact (jΦs l hl).mul_left _
    rw [sum_eq_zero term, zero_add, sel, e, show Q * (X ^ l * Φsj) * sortOp b wAs wBs Ps
      = X ^ l * (Q * Φsj * sortOp b wAs wBs Ps) by ring, coeff_X_pow_mul', ite_eq_left hl.le] at h1
    exact h1
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.eq_zero_or_pos m with rfl | m0
    · exact h0
    have h1 := eqs (hs - m) (by omega)
    rw [Nat.sub_sub_self hm, coeff_mul_of_vanishing fun k hk => ih k hk (by omega), map_mul] at h1
    simpa only [mul_eq_zero, Q0, Φ0, false_or] using h1

end Mixed

end SkewExistenceAyb.PhaseCoords.SortForm
