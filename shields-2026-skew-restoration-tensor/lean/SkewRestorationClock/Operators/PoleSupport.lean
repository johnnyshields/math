/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/PoleSupport.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.PoleRegular

/-!
# Supports at the pole

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): "All allowed child coefficients are nonzero there, by the coframe
coordinates in smaller letters."

* `pole_value_ne_zero_iff`: a quotient of polynomials free of the pole letter `h_b` has a nonzero
  value at the pole exactly when it is nonzero.
* `adjugate_mem_supported`: the adjugate of a square over `Λ` whose entries are free of `h_b` has
  entries free of `h_b`.
* `border_coeff_quotient`: the coefficients `[s = 0] - ∑_j L_{s j} h_j` of the border vector of the
  inverse of such a square are quotients of polynomials free of `h_b` (when the `h_j` are).
* `support_transfer`: two such families with equal values at the pole have the same support.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewRestorationClock.Ribbon SkewGluing HahnSeries MvPolynomial

variable {F : Type*} [Field F] [Algebra Lambda F] [IsFractionRing Lambda F]

theorem pole_value_ne_zero_iff (ι : F →+* LaurentSeries KK) (b : ℕ+) (c : KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda F p) = expandHom b c p) (p q : Lambda)
    (hp : b ∉ p.vars) (hq : b ∉ q.vars) (hq0 : q ≠ 0) :
    (ι (algebraMap Lambda F p / algebraMap Lambda F q)).coeff 0 ≠ 0 ↔ p ≠ 0 := by
  have hq1 : expandHom b c q = HahnSeries.C (toLexHom (letterHom q)) := expandHom_free b c q hq
  have hp1 : expandHom b c p = HahnSeries.C (toLexHom (letterHom p)) := expandHom_free b c p hp
  have hne : toLexHom (letterHom q) ≠ 0 := by
    intro h
    have h2 : letterHom q = 0 := toLexHom_injective (by simpa using h)
    exact hq0 (letterHom_injective (by simpa using h2))
  have hCq : (HahnSeries.C (toLexHom (letterHom q)) : LaurentSeries KK) ≠ 0 := by
    intro h0
    have := congrArg (fun f => f.coeff 0) h0
    simp at this
    exact hne this
  have hdiv : (HahnSeries.C (toLexHom (letterHom p)) : LaurentSeries KK) /
      HahnSeries.C (toLexHom (letterHom q)) =
      HahnSeries.C (toLexHom (letterHom p) / toLexHom (letterHom q)) := by
    have hinv : (HahnSeries.C (toLexHom (letterHom q)) : LaurentSeries KK)⁻¹ =
        HahnSeries.C (toLexHom (letterHom q))⁻¹ :=
      inv_eq_of_mul_eq_one_right (by rw [← map_mul, mul_inv_cancel₀ hne, map_one])
    rw [div_eq_mul_inv, hinv, ← map_mul, ← div_eq_mul_inv]
  have hc : ∀ x : KK, (HahnSeries.C x : LaurentSeries KK).coeff 0 = x := fun x => by simp
  rw [map_div₀, hι, hι, hp1, hq1, hdiv, hc]
  rw [ne_eq, div_eq_zero_iff, not_or]
  simp only [hne, not_false_eq_true, and_true]
  constructor
  · intro h hp0
    apply h
    have : letterHom p = 0 := by rw [hp0]; simp
    rw [this]; rfl
  · intro h h0
    apply h
    have h1 : toLexHom (letterHom p) = 0 := h0
    have h2 : letterHom p = 0 := toLexHom_injective (by simpa using h1)
    exact letterHom_injective (by simpa using h2)

/-- Two quotients of polynomials free of the pole letter with equal values at the pole vanish
together. -/
theorem support_transfer (ι : F →+* LaurentSeries KK) (b : ℕ+) (c : KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda F p) = expandHom b c p) (p q p' q' : Lambda)
    (hp : b ∉ p.vars) (hq : b ∉ q.vars) (hq0 : q ≠ 0) (hp' : b ∉ p'.vars) (hq' : b ∉ q'.vars)
    (hq0' : q' ≠ 0)
    (h : (ι (algebraMap Lambda F p / algebraMap Lambda F q)).coeff 0 =
      (ι (algebraMap Lambda F p' / algebraMap Lambda F q')).coeff 0) : p = 0 ↔ p' = 0 := by
  have h1 := pole_value_ne_zero_iff ι b c hι p q hp hq hq0
  have h2 := pole_value_ne_zero_iff ι b c hι p' q' hp' hq' hq0'
  rw [h] at h1
  exact not_iff_not.mp (h1.symm.trans h2)

section Border

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem det_mem_subalgebra' (S : Subalgebra ℚ Lambda) (A : Matrix n n Lambda)
    (h : ∀ i j, A i j ∈ S) : A.det ∈ S := by
  rw [Matrix.det_apply']
  exact Subalgebra.sum_mem _ fun σ _ => Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _)
    (Subalgebra.prod_mem _ fun i _ => h _ _)

theorem adjugate_mem_subalgebra (S : Subalgebra ℚ Lambda) (A : Matrix n n Lambda)
    (h : ∀ i j, A i j ∈ S) (i j : n) : A.adjugate i j ∈ S := by
  rw [Matrix.adjugate_apply]
  refine det_mem_subalgebra' S _ fun k l => ?_
  by_cases hk : k = j
  · subst hk
    simp only [Matrix.updateRow_self, Pi.single_apply]
    split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _
  · rw [Matrix.updateRow_ne hk]; exact h k l

/-- The border coefficients of the inverse of a square over `Λ` with entries free of `h_b` are
quotients of polynomials free of `h_b`. -/
theorem border_coeff_quotient (b : ℕ+) (A : Matrix n n Lambda) (hdet : A.det ≠ 0)
    (hA : ∀ i j, b ∉ (A i j).vars) (hv : n → Lambda) (hvf : ∀ j, b ∉ (hv j).vars) (a s : n) :
    ∃ p q : Lambda, b ∉ p.vars ∧ b ∉ q.vars ∧ q ≠ 0 ∧
      ((if s = a then (1 : F) else 0) -
          ∑ j, (A.map (algebraMap Lambda F))⁻¹ s j * algebraMap Lambda F (hv j)) =
        algebraMap Lambda F p / algebraMap Lambda F q := by
  set S : Subalgebra ℚ Lambda := MvPolynomial.supported ℚ {k : ℕ+ | k ≠ b} with hS
  have hmem : ∀ p : Lambda, p ∈ S ↔ b ∉ p.vars := fun p => by
    rw [hS, MvPolynomial.mem_supported]
    constructor
    · intro h hb; exact h (Finset.mem_coe.mpr hb) rfl
    · intro h k hk hkb
      exact h (by rw [← hkb]; exact Finset.mem_coe.mp hk)
  have hAS : ∀ i j, A i j ∈ S := fun i j => (hmem _).mpr (hA i j)
  have hvS : ∀ j, hv j ∈ S := fun j => (hmem _).mpr (hvf j)
  have hdetS : A.det ∈ S := det_mem_subalgebra' S A hAS
  refine ⟨(if s = a then A.det else 0) - ∑ j, A.adjugate s j * hv j, A.det, ?_, (hmem _).mp hdetS,
    hdet, ?_⟩
  · rw [← hmem]
    refine Subalgebra.sub_mem _ ?_ (Subalgebra.sum_mem _ fun j _ =>
      Subalgebra.mul_mem _ (adjugate_mem_subalgebra S A hAS _ _) (hvS j))
    split_ifs
    · exact hdetS
    · exact Subalgebra.zero_mem _
  · have hd : (A.map (algebraMap Lambda F)).det = algebraMap Lambda F A.det := by
      have := RingHom.map_det (algebraMap Lambda F) A
      rw [RingHom.mapMatrix_apply] at this
      exact this.symm
    have hadj : (A.map (algebraMap Lambda F)).adjugate =
        (A.adjugate).map (algebraMap Lambda F) := by
      have := RingHom.map_adjugate (algebraMap Lambda F) A
      rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at this
      exact this.symm
    have hne : algebraMap Lambda F A.det ≠ 0 := by
      intro h0
      exact hdet ((IsFractionRing.injective Lambda F) (by simpa using h0))
    rw [eq_div_iff hne]
    simp only [map_sub, map_sum, map_mul, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply,
      smul_eq_mul, hd, hadj, Matrix.map_apply, sub_mul, Finset.sum_mul]
    split_ifs <;> simp [mul_comm, mul_left_comm, hne]

/-- The row-vector products `∑_j (A⁻¹)_{s j} h_j` for a square over `Λ` with entries free of `h_b`
are quotients of polynomials free of `h_b`. -/
theorem inv_dot_quotient (b : ℕ+) (A : Matrix n n Lambda) (hdet : A.det ≠ 0)
    (hA : ∀ i j, b ∉ (A i j).vars) (hv : n → Lambda) (hvf : ∀ j, b ∉ (hv j).vars) (s : n) :
    ∃ p q : Lambda, b ∉ p.vars ∧ b ∉ q.vars ∧ q ≠ 0 ∧
      (∑ j, (A.map (algebraMap Lambda F))⁻¹ s j * algebraMap Lambda F (hv j)) =
        algebraMap Lambda F p / algebraMap Lambda F q := by
  set S : Subalgebra ℚ Lambda := MvPolynomial.supported ℚ {k : ℕ+ | k ≠ b} with hS
  have hmem : ∀ p : Lambda, p ∈ S ↔ b ∉ p.vars := fun p => by
    rw [hS, MvPolynomial.mem_supported]
    constructor
    · intro h hb; exact h (Finset.mem_coe.mpr hb) rfl
    · intro h k hk hkb
      exact h (by rw [← hkb]; exact Finset.mem_coe.mp hk)
  have hAS : ∀ i j, A i j ∈ S := fun i j => (hmem _).mpr (hA i j)
  have hvS : ∀ j, hv j ∈ S := fun j => (hmem _).mpr (hvf j)
  have hdetS : A.det ∈ S := det_mem_subalgebra' S A hAS
  refine ⟨∑ j, A.adjugate s j * hv j, A.det, ?_, (hmem _).mp hdetS,
    hdet, ?_⟩
  · rw [← hmem]
    exact Subalgebra.sum_mem _ fun j _ =>
      Subalgebra.mul_mem _ (adjugate_mem_subalgebra S A hAS _ _) (hvS j)
  · have hd : (A.map (algebraMap Lambda F)).det = algebraMap Lambda F A.det := by
      have := RingHom.map_det (algebraMap Lambda F) A
      rw [RingHom.mapMatrix_apply] at this
      exact this.symm
    have hadj : (A.map (algebraMap Lambda F)).adjugate =
        (A.adjugate).map (algebraMap Lambda F) := by
      have := RingHom.map_adjugate (algebraMap Lambda F) A
      rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at this
      exact this.symm
    have hne : algebraMap Lambda F A.det ≠ 0 := by
      intro h0
      exact hdet ((IsFractionRing.injective Lambda F) (by simpa using h0))
    rw [eq_div_iff hne]
    simp only [map_sum, map_mul, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply,
      smul_eq_mul, hd, hadj, Matrix.map_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp

/-- **Support inclusion at the pole** (`lem:span-head`, the last step).  Two boards with squares `A`,
`A₀` over `Λ` whose entries are free of the pole letter `h_ℓ`; their border vectors have equal values
at the pole in every coordinate `s < ℓ`; their nonzero coordinates in `0 < s < ℓ` are exactly the
selected columns `Cc`, `Cc₀` (the coframe support lemma); the terminal seat `ℓ` is not selected.  Then
the selected columns of the first are contained in those of the second together with `0`. -/
theorem support_inclusion {n₀ : Type*} [Fintype n₀] [DecidableEq n₀]
    (ι : F →+* LaurentSeries KK) (b : ℕ+) (c : KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda F p) = expandHom b c p)
    (A : Matrix n n Lambda) (hdet : A.det ≠ 0) (hA : ∀ i j, b ∉ (A i j).vars)
    (hv : n → Lambda) (hvf : ∀ j, b ∉ (hv j).vars) (a : n)
    (A₀ : Matrix n₀ n₀ Lambda) (hdet₀ : A₀.det ≠ 0) (hA₀ : ∀ i j, b ∉ (A₀ i j).vars)
    (hv₀ : n₀ → Lambda) (hvf₀ : ∀ j, b ∉ (hv₀ j).vars) (a₀ : n₀)
    (e : ℕ → n) (e₀ : ℕ → n₀)
    (Cc Cc₀ : Set ℕ)
    (hpole : ∀ s : ℕ, 0 < s → s < (b : ℕ) →
      (ι ((if e s = a then (1 : F) else 0) -
          ∑ j, (A.map (algebraMap Lambda F))⁻¹ (e s) j * algebraMap Lambda F (hv j))).coeff 0 =
      (ι ((if e₀ s = a₀ then (1 : F) else 0) -
          ∑ j, (A₀.map (algebraMap Lambda F))⁻¹ (e₀ s) j * algebraMap Lambda F (hv₀ j))).coeff 0)
    (hsup : ∀ s : ℕ, 0 < s → s < (b : ℕ) →
      (((if e s = a then (1 : F) else 0) -
          ∑ j, (A.map (algebraMap Lambda F))⁻¹ (e s) j * algebraMap Lambda F (hv j)) ≠ 0 ↔ s ∈ Cc))
    (hsup₀ : ∀ s : ℕ, 0 < s → s < (b : ℕ) →
      (((if e₀ s = a₀ then (1 : F) else 0) -
          ∑ j, (A₀.map (algebraMap Lambda F))⁻¹ (e₀ s) j * algebraMap Lambda F (hv₀ j)) ≠ 0 ↔
        s ∈ Cc₀))
    (hle : ∀ s ∈ Cc, s ≤ (b : ℕ)) (htop : (b : ℕ) ∉ Cc) :
    ∀ s ∈ Cc, s = 0 ∨ s ∈ Cc₀ := by
  intro s hs
  by_cases h0 : s = 0
  · exact Or.inl h0
  · right
    have hpos : 0 < s := Nat.pos_of_ne_zero h0
    have hlt : s < (b : ℕ) := lt_of_le_of_ne (hle s hs) (fun h => htop (h ▸ hs))
    obtain ⟨p, q, hp, hq, hq0, hx⟩ := border_coeff_quotient (F := F) b A hdet hA hv hvf a (e s)
    obtain ⟨p', q', hp', hq', hq0', hx'⟩ :=
      border_coeff_quotient (F := F) b A₀ hdet₀ hA₀ hv₀ hvf₀ a₀ (e₀ s)
    have hpole' := hpole s hpos hlt
    rw [hx, hx'] at hpole'
    have key := support_transfer ι b c hι p q p' q' hp hq hq0 hp' hq' hq0' hpole'
    have h1 := hsup s hpos hlt
    have h2 := hsup₀ s hpos hlt
    rw [hx] at h1
    rw [hx'] at h2
    have hne : ∀ (p q : Lambda), q ≠ 0 → (algebraMap Lambda F p / algebraMap Lambda F q ≠ 0 ↔ p ≠ 0) := by
      intro p q hq0
      have hqF : algebraMap Lambda F q ≠ 0 := fun h0 =>
        hq0 ((IsFractionRing.injective Lambda F) (by simpa using h0))
      rw [ne_eq, div_eq_zero_iff, not_or]
      simp only [hqF, not_false_eq_true, and_true]
      constructor
      · intro h h0; exact h (by rw [h0]; simp)
      · intro h h0; exact h ((IsFractionRing.injective Lambda F) (by simpa using h0))
    rw [hne p q hq0] at h1
    rw [hne p' q' hq0'] at h2
    exact h2.mp (not_iff_not.mpr key |>.mp (h1.mpr hs))

end Border

end SkewRestorationClock.Operators
