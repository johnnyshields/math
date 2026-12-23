/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SignedStep1.lean (spanning ribbon head inclusions)
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# `lem:signed`, generic residues: the separation of the lift differences

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:signed`): "First let `c, d, e ≠ 0`.  Fix the lift of `e` and subtract the equations
at two consecutive low lifts of `d` spaced by `q`. ... Summing around the lift cycle makes that
constant zero.  Thus for a change `Δ` between adjacent lifts of `c`,
`(β(d) + β(e)) Δf(c) + (α(d) + α(e)) Δg(c) = 0`."

Abstract data: `f, g : ℤ → K` are `p`-periodic, `A, β : ℤ → K` are `q`-periodic, `q ∣ p`.  The
triple identity at residues all different from `w` (the simultaneous residue), for triples one of
whose entries is at most `Λ`, `2 q ≤ Λ + 1`, has the form `Y(f, β) + Y(A, g) = R(i mod q, j mod q)`,
the right side depending on residues only.

* `step_generic`: for `x, d, e` all different from `w` modulo `q` with `x + d + e ≡ s (mod q)`,
  `(f(x+q) - f(x)) (β d + β e) + (g(x+q) - g(x)) (A d + A e) = 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

variable {K : Type*} [Field K]

/-- The symmetrized product `Y(f, β) + Y(A, g)` of the triple identity at `i, j, l`. -/
def tripleE (f g A β : ℤ → K) (i j l : ℤ) : K :=
  f i * (β j + β l) + f j * (β i + β l) + f l * (β i + β j) +
    (A i * (g j + g l) + A j * (g i + g l) + A l * (g i + g j))

theorem per_add_mul {F : ℤ → K} {c : ℤ} (h : ∀ x, F (x + c) = F x) (x : ℤ) (k : ℤ) :
    F (x + k * c) = F x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have : x + ((n : ℤ) + 1) * c = (x + n * c) + c := by ring
    rw [this, h, ih]
  | pred n ih =>
    have h1 : x + (-(n : ℤ) - 1) * c + c = x + (-(n : ℤ)) * c := by ring
    have := h (x + (-(n : ℤ) - 1) * c)
    rw [h1, ih] at this
    exact this.symm

theorem per_eq_of_modEq {F : ℤ → K} {c : ℤ} (h : ∀ x, F (x + c) = F x) {x y : ℤ}
    (hxy : x ≡ y [ZMOD c]) : F x = F y := by
  obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd.mp hxy)
  have : y = x + k * c := by linarith
  rw [this, per_add_mul h]

theorem per_of_dvd {F : ℤ → K} {c d : ℤ} (hcd : c ∣ d) (h : ∀ x, F (x + c) = F x) (x : ℤ) :
    F (x + d) = F x := by
  obtain ⟨k, rfl⟩ := hcd
  have := per_add_mul h x k
  rwa [mul_comm] at this

theorem modEq_add_self (z : ℤ) (q : ℤ) : z + q ≡ z [ZMOD q] := by
  exact Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩

/-- **Generic residues.** -/
theorem step_generic [CharZero K] {p q : ℕ} (hq : 0 < q) (hqp : (q : ℤ) ∣ p)
    (hp : 0 < p) {f g A β : ℤ → K}
    (hf : ∀ x, f (x + p) = f x) (hg : ∀ x, g (x + p) = g x)
    (hA : ∀ x, A (x + q) = A x) (hβ : ∀ x, β (x + q) = β x)
    {w s Λ : ℤ} (hΛ : 2 * (q : ℤ) ≤ Λ + 1) {R : ℤ → ℤ → K}
    (hE : ∀ i j l : ℤ, 0 ≤ i → 0 ≤ j → 0 ≤ l → i + j + l ≡ s [ZMOD p] →
      ¬ i ≡ w [ZMOD q] → ¬ j ≡ w [ZMOD q] → ¬ l ≡ w [ZMOD q] → (i ≤ Λ ∨ j ≤ Λ ∨ l ≤ Λ) →
      tripleE f g A β i j l = R (i % q) (j % q))
    {x d e : ℤ} (hx : ¬ x ≡ w [ZMOD q]) (hd : ¬ d ≡ w [ZMOD q]) (he : ¬ e ≡ w [ZMOD q])
    (hs : x + d + e ≡ s [ZMOD q]) :
    (f (x + q) - f x) * (β d + β e) + (g (x + q) - g x) * (A d + A e) = 0 := by
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  have hpq : (q : ℤ) ∣ (p : ℤ) := hqp
  set d₀ : ℤ := d % q with hd₀
  have hd₀0 : 0 ≤ d₀ := Int.emod_nonneg _ hqZ.ne'
  have hd₀q : d₀ < q := Int.emod_lt_of_pos _ hqZ
  have hdd : d₀ ≡ d [ZMOD q] := Int.mod_modEq d q
  have hdw : ¬ d₀ ≡ w [ZMOD q] := fun h => hd (hdd.symm.trans h)
  have hdw' : ¬ (d₀ + q) ≡ w [ZMOD q] := fun h => hdw ((modEq_add_self d₀ q).symm.trans h)
  set Ψ : K := (f (d₀ + q) - f d₀) * (β x + β e) + (g (d₀ + q) - g d₀) * (A x + A e) with hΨ
  have key : ∀ y : ℤ, y ≡ x [ZMOD q] →
      (f (y + q) - f y) * (β d + β e) + (g (y + q) - g y) * (A d + A e) = Ψ := by
    intro y hy
    set y₂ : ℤ := y % p with hy₂
    have hy₂0 : 0 ≤ y₂ := Int.emod_nonneg _ hpZ.ne'
    have hy₂y : y₂ ≡ y [ZMOD p] := Int.mod_modEq y p
    have hy₂q : y₂ ≡ x [ZMOD q] := (Int.ModEq.of_dvd hpq hy₂y).trans hy
    have hyq : y₂ + q ≡ x [ZMOD q] := (modEq_add_self y₂ q).trans hy₂q
    set ε : ℤ := (s - d₀ - y - q) % p with hε
    have hε0 : 0 ≤ ε := Int.emod_nonneg _ hpZ.ne'
    have hεp : ε ≡ s - d₀ - y - q [ZMOD p] := Int.mod_modEq _ p
    have hεq : ε ≡ e [ZMOD q] := by
      have h1 : ε ≡ s - d₀ - y - q [ZMOD q] := Int.ModEq.of_dvd hpq hεp
      have h2 : s - d₀ - y - q ≡ (x + d + e) - d - x - 0 [ZMOD q] := by
        refine (((hs.symm).sub hdd).sub hy).sub ?_
        exact (Int.modEq_zero_iff_dvd.mpr dvd_rfl)
      have h3 : (x + d + e) - d - x - 0 = e := by ring
      rw [h3] at h2
      exact h1.trans h2
    have hεw : ¬ ε ≡ w [ZMOD q] := fun h => he (hεq.symm.trans h)
    have hT1 : (y₂ + q) + d₀ + ε ≡ s [ZMOD p] := by
      have h1 : (y₂ + q) + d₀ + ε ≡ (y + q) + d₀ + (s - d₀ - y - q) [ZMOD p] :=
        ((hy₂y.add_right _).add_right _).add hεp
      have h2 : (y + q) + d₀ + (s - d₀ - y - q) = s := by ring
      rwa [h2] at h1
    have hT2 : y₂ + (d₀ + q) + ε ≡ s [ZMOD p] := by
      have : y₂ + (d₀ + q) + ε = (y₂ + q) + d₀ + ε := by ring
      rwa [this]
    have hlow1 : d₀ ≤ Λ := by omega
    have hlow2 : d₀ + q ≤ Λ := by omega
    have e1 := hE (y₂ + q) d₀ ε (by omega) hd₀0 hε0 hT1 (fun h => hx (hyq.symm.trans h))
      hdw hεw (Or.inr (Or.inl hlow1))
    have e2 := hE y₂ (d₀ + q) ε hy₂0 (by omega) hε0 hT2 (fun h => hx (hy₂q.symm.trans h))
      hdw' hεw (Or.inr (Or.inl hlow2))
    have r1 : (y₂ + q) % q = y₂ % q := modEq_add_self y₂ q
    have r2 : (d₀ + q) % q = d₀ % q := modEq_add_self d₀ q
    rw [r1] at e1
    rw [r2] at e2
    have heq := e1.trans e2.symm
    have hfy : f y₂ = f y := per_eq_of_modEq hf hy₂y
    have hfy' : f (y₂ + q) = f (y + q) := per_eq_of_modEq hf (hy₂y.add_right _)
    have hgy : g y₂ = g y := per_eq_of_modEq hg hy₂y
    have hgy' : g (y₂ + q) = g (y + q) := per_eq_of_modEq hg (hy₂y.add_right _)
    have hβ1 : β (y₂ + q) = β x := per_eq_of_modEq hβ hyq
    have hβ2 : β y₂ = β x := per_eq_of_modEq hβ hy₂q
    have hβ3 : β d₀ = β d := per_eq_of_modEq hβ hdd
    have hβ4 : β (d₀ + q) = β d := (hβ d₀).trans hβ3
    have hβ5 : β ε = β e := per_eq_of_modEq hβ hεq
    have hA1 : A (y₂ + q) = A x := per_eq_of_modEq hA hyq
    have hA2 : A y₂ = A x := per_eq_of_modEq hA hy₂q
    have hA3 : A d₀ = A d := per_eq_of_modEq hA hdd
    have hA4 : A (d₀ + q) = A d := (hA d₀).trans hA3
    have hA5 : A ε = A e := per_eq_of_modEq hA hεq
    simp only [tripleE, hfy, hfy', hgy, hgy', hβ1, hβ2, hβ3, hβ4, hβ5, hA1, hA2, hA3, hA4, hA5]
      at heq
    rw [hΨ]
    linear_combination heq
  -- sum around the lift cycle
  obtain ⟨r', hr'⟩ : ∃ r' : ℕ, p = q * r' := by
    obtain ⟨k, hk⟩ := hpq
    refine ⟨k.toNat, ?_⟩
    have : (0 : ℤ) ≤ k := by
      by_contra h; push Not at h; nlinarith
    have h2 : (p : ℤ) = q * (k.toNat : ℤ) := by rw [Int.toNat_of_nonneg this]; exact hk
    exact_mod_cast h2
  have hr'0 : 0 < r' := by
    rcases Nat.eq_zero_or_pos r' with h | h
    · subst h; omega
    · exact h
  have hsum : ∑ m ∈ Finset.range r',
      ((f (x + q * m + q) - f (x + q * m)) * (β d + β e) +
        (g (x + q * m + q) - g (x + q * m)) * (A d + A e)) = r' * Ψ := by
    have := Finset.sum_congr rfl (s₁ := Finset.range r') (s₂ := Finset.range r')
      (f := fun m : ℕ => ((f (x + q * m + q) - f (x + q * m)) * (β d + β e) +
        (g (x + q * m + q) - g (x + q * m)) * (A d + A e))) (g := fun _ => Ψ)
      (fun m _ => key (x + q * m) (by
        have : x + q * (m : ℤ) ≡ x + 0 [ZMOD q] := Int.ModEq.add_left _ (by
          simp [Int.modEq_zero_iff_dvd])
        simpa using this))
    rw [this]; simp
  have hf0 : ∑ m ∈ Finset.range r', (f (x + q * m + q) - f (x + q * m)) = 0 := by
    have := Finset.sum_range_sub (fun m : ℕ => f (x + q * (m : ℤ))) r'
    have e1 : ∀ m : ℕ, f (x + q * ((m + 1 : ℕ) : ℤ)) = f (x + q * m + q) := by
      intro m; congr 1; push_cast; ring
    simp only [e1] at this
    rw [this]
    have : x + q * (r' : ℤ) = x + p := by rw [hr']; push_cast; ring
    simp only [Nat.cast_zero, mul_zero, add_zero]
    rw [this, hf]; ring
  have hg0 : ∑ m ∈ Finset.range r', (g (x + q * m + q) - g (x + q * m)) = 0 := by
    have := Finset.sum_range_sub (fun m : ℕ => g (x + q * (m : ℤ))) r'
    have e1 : ∀ m : ℕ, g (x + q * ((m + 1 : ℕ) : ℤ)) = g (x + q * m + q) := by
      intro m; congr 1; push_cast; ring
    simp only [e1] at this
    rw [this]
    have : x + q * (r' : ℤ) = x + p := by rw [hr']; push_cast; ring
    simp only [Nat.cast_zero, mul_zero, add_zero]
    rw [this, hg]; ring
  have hsum' : ∑ m ∈ Finset.range r',
      ((f (x + q * m + q) - f (x + q * m)) * (β d + β e) +
        (g (x + q * m + q) - g (x + q * m)) * (A d + A e)) = 0 := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hf0, hg0]; ring
  rw [hsum'] at hsum
  have hΨ0 : Ψ = 0 := by
    have : (r' : K) ≠ 0 := by exact_mod_cast hr'0.ne'
    exact (mul_eq_zero.mp hsum.symm).resolve_left this
  rw [← hΨ0]
  exact key x (Int.ModEq.refl x)

/-- The sum of a `q`-periodic function over a reflected window of `q` integers. -/
theorem sum_reflect {F : ℤ → K} {q : ℕ} (hq : 0 < q) (h : ∀ x, F (x + q) = F x) (κ : ℤ) :
    ∑ d ∈ Finset.range q, F (κ - d) = ∑ d ∈ Finset.range q, F d := by
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  have hσ : ∀ d : ℕ, (((κ - d) % q).toNat : ℤ) = (κ - d) % q := fun d =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ.ne')
  have hσq : ∀ d : ℕ, ((κ - d) % q).toNat < q := fun d => by
    have h1 := Int.emod_lt_of_pos (κ - d) hqZ
    have h2 : 0 ≤ (κ - d) % q := Int.emod_nonneg _ hqZ.ne'
    omega
  refine Finset.sum_nbij' (fun d => ((κ - d) % q).toNat) (fun d => ((κ - d) % q).toNat)
    (fun d _ => Finset.mem_range.mpr (hσq d)) (fun d _ => Finset.mem_range.mpr (hσq d))
    (fun d hd => ?_) (fun d hd => ?_) (fun d _ => ?_)
  · have hdq := Finset.mem_range.mp hd
    have e : (κ - (((κ - d) % q).toNat : ℤ)) % q = (d : ℤ) % q := by
      rw [hσ]
      have h3 : (κ - d) % q ≡ κ - d [ZMOD q] := Int.mod_modEq _ _
      have h4 : κ - (κ - d) % q ≡ κ - (κ - d) [ZMOD q] := (Int.ModEq.refl κ).sub h3
      have h5 : κ - (κ - (d : ℤ)) = d := by ring
      rw [h5] at h4
      exact h4
    have h6 : (d : ℤ) % q = d := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hdq)
    rw [h6] at e
    show ((κ - (((κ - d) % q).toNat : ℤ)) % q).toNat = d
    rw [e]; simp
  · have hdq := Finset.mem_range.mp hd
    have e : (κ - (((κ - d) % q).toNat : ℤ)) % q = (d : ℤ) % q := by
      rw [hσ]
      have h3 : (κ - d) % q ≡ κ - d [ZMOD q] := Int.mod_modEq _ _
      have h4 : κ - (κ - d) % q ≡ κ - (κ - d) [ZMOD q] := (Int.ModEq.refl κ).sub h3
      have h5 : κ - (κ - (d : ℤ)) = d := by ring
      rw [h5] at h4
      exact h4
    have h6 : (d : ℤ) % q = d := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hdq)
    rw [h6] at e
    show ((κ - (((κ - d) % q).toNat : ℤ)) % q).toNat = d
    rw [e]; simp
  · have : F (κ - d) = F (((((κ - d) % q).toNat : ℕ) : ℤ)) := by
      rw [hσ]
      exact per_eq_of_modEq h (Int.mod_modEq _ _).symm
    exact this

/-- The span of the translates and reflections of a function: the functions with Fourier support in
that of `F` (for `F` with negation-stable support). -/
def reflSpan (F : ℤ → K) : Submodule K (ℤ → K) :=
  Submodule.span K {G | ∃ t : ℤ, G = (fun d => F (t + d)) ∨ G = (fun d => F (t - d))}

/-- **Separation.**  If `a (β d + β e) + b (A d + A e) = 0` for all `d, e` different from `w`
with `d + e ≡ κ`, and the translate-reflection spans of `β` and `A` are disjoint, then both terms
vanish identically in `d`, the omitted classes included. -/
theorem separate [CharZero K] {q : ℕ} (hq : 0 < q) {A β : ℤ → K} (hA : ∀ x, A (x + q) = A x)
    (hβ : ∀ x, β (x + q) = β x) (hβsum : ∑ d ∈ Finset.range q, β d = 0)
    (hAsum : ∑ d ∈ Finset.range q, A d = 0) (hdisj : Disjoint (reflSpan β) (reflSpan A))
    {w κ : ℤ} {a b : K}
    (h : ∀ d e : ℤ, ¬ d ≡ w [ZMOD q] → ¬ e ≡ w [ZMOD q] → d + e ≡ κ [ZMOD q] →
      a * (β d + β e) + b * (A d + A e) = 0) :
    (∀ d, a * (β d + β (κ - d)) = 0) ∧ (∀ d, b * (A d + A (κ - d)) = 0) := by
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  set ρ : ℤ → K := fun d => a * (β d + β (κ - d)) + b * (A d + A (κ - d)) with hρ
  have hρper : ∀ x, ρ (x + q) = ρ x := by
    intro x
    have h1 : β (κ - (x + q)) = β (κ - x) :=
      per_eq_of_modEq hβ (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)
    have h2 : A (κ - (x + q)) = A (κ - x) :=
      per_eq_of_modEq hA (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)
    simp only [hρ, hβ, hA, h1, h2]
  have hρsym : ∀ d, ρ (κ - d) = ρ d := by
    intro d
    simp only [hρ, sub_sub_cancel]; ring
  have hρ0 : ∀ d, ¬ d ≡ w [ZMOD q] → ¬ κ - d ≡ w [ZMOD q] → ρ d = 0 := by
    intro d hd he
    have := h d (κ - d) hd he (by simpa using Int.ModEq.refl κ)
    simp only [hρ]; linear_combination this
  have hρeq : ∀ x y, x ≡ y [ZMOD q] → ρ x = ρ y := fun x y hxy => per_eq_of_modEq hρper hxy
  have hsum : ∑ d ∈ Finset.range q, ρ d = 0 := by
    simp only [hρ, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_reflect hq hβ, sum_reflect hq hA, hβsum, hAsum]
    ring
  set u : ℕ := (w % q).toNat with hu
  set v : ℕ := ((κ - w) % q).toNat with hv
  have huq : u < q := by
    have h1 := Int.emod_lt_of_pos w hqZ
    have h2 : 0 ≤ w % q := Int.emod_nonneg _ hqZ.ne'
    omega
  have hvq : v < q := by
    have h1 := Int.emod_lt_of_pos (κ - w) hqZ
    have h2 : 0 ≤ (κ - w) % q := Int.emod_nonneg _ hqZ.ne'
    omega
  have huw : (u : ℤ) ≡ w [ZMOD q] := by
    rw [hu, Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ.ne')]; exact Int.mod_modEq _ _
  have hvw : (v : ℤ) ≡ κ - w [ZMOD q] := by
    rw [hv, Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ.ne')]; exact Int.mod_modEq _ _
  have hρv : ρ v = ρ u := by
    have h1 : ρ v = ρ (κ - v) := (hρsym v).symm
    have h2 : κ - (v : ℤ) ≡ u [ZMOD q] := by
      have h2a : κ - (v : ℤ) ≡ κ - (κ - w) [ZMOD q] := (Int.ModEq.refl κ).sub hvw
      have h2b : κ - (κ - w) = w := by ring
      rw [h2b] at h2a
      exact h2a.trans huw.symm
    rw [h1]; exact hρeq _ _ h2
  have hout : ∀ d ∈ Finset.range q, d ∉ ({u, v} : Finset ℕ) → ρ d = 0 := by
    intro d hd hdn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hdn
    have hdq := Finset.mem_range.mp hd
    apply hρ0
    · intro hdw
      apply hdn.1
      have : (d : ℤ) ≡ (u : ℤ) [ZMOD q] := hdw.trans huw.symm
      have h3 := Int.emod_emod_of_dvd
      have h4 : (d : ℤ) % q = (u : ℤ) % q := this
      rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hdq),
        Int.emod_eq_of_lt (by positivity) (by exact_mod_cast huq)] at h4
      exact_mod_cast h4
    · intro hdw
      apply hdn.2
      have h5 : (d : ℤ) ≡ κ - w [ZMOD q] := by
        have : κ - (κ - (d : ℤ)) ≡ κ - w [ZMOD q] := (Int.ModEq.refl κ).sub hdw
        simpa using this
      have : (d : ℤ) ≡ (v : ℤ) [ZMOD q] := h5.trans hvw.symm
      have h4 : (d : ℤ) % q = (v : ℤ) % q := this
      rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hdq),
        Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hvq)] at h4
      exact_mod_cast h4
  have hsum2 : ∑ d ∈ ({u, v} : Finset ℕ), ρ d = 0 := by
    rw [Finset.sum_subset (fun d hd => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl <;> simp [Finset.mem_range, huq, hvq]) hout]
    exact hsum
  have hρu : ρ u = 0 := by
    by_cases huv : u = v
    · rw [huv] at hsum2 ⊢; simpa using hsum2
    · rw [Finset.sum_pair huv, hρv] at hsum2
      have : (2 : K) * ρ u = 0 := by linear_combination hsum2
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  have hall : ∀ d, ρ d = 0 := by
    intro d
    by_cases h1 : d ≡ w [ZMOD q]
    · rw [hρeq d u (h1.trans huw.symm), hρu]
    · by_cases h2 : κ - d ≡ w [ZMOD q]
      · rw [← hρsym d, hρeq _ u (h2.trans huw.symm), hρu]
      · exact hρ0 d h1 h2
  -- disjointness
  have hm1 : ∀ c : K, (fun d => c * (β d + β (κ - d))) ∈ reflSpan β := by
    intro c
    have e : (fun d => c * (β d + β (κ - d))) =
        c • (fun d => β (0 + d)) + c • (fun d => β (κ - d)) := by
      funext d; simp [mul_add]
    rw [e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, Or.inl rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨κ, Or.inr rfl⟩))
  have hm2 : ∀ c : K, (fun d => c * (A d + A (κ - d))) ∈ reflSpan A := by
    intro c
    have e : (fun d => c * (A d + A (κ - d))) =
        c • (fun d => A (0 + d)) + c • (fun d => A (κ - d)) := by
      funext d; simp [mul_add]
    rw [e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, Or.inl rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨κ, Or.inr rfl⟩))
  have hneg : (fun d => a * (β d + β (κ - d))) = fun d => -(b * (A d + A (κ - d))) := by
    funext d; have := hall d; simp only [hρ] at this; linear_combination this
  have hmem2 : (fun d => a * (β d + β (κ - d))) ∈ reflSpan A := by
    rw [hneg]
    have := Submodule.neg_mem _ (hm2 b)
    convert this using 1
  have h0 := Submodule.disjoint_def.mp hdisj _ (hm1 a) hmem2
  have h4 : ∀ d, a * (β d + β (κ - d)) = 0 := fun d => by simpa using congrFun h0 d
  refine ⟨h4, fun d => ?_⟩
  have h3 := hall d
  simp only [hρ] at h3
  linear_combination h3 - h4 d

/-- **`lem:signed`, generic residues.**  For `x` different from the simultaneous residue `w`: the red
level repeats under `q` at `x` unless `s - x ≡ λ (mod q)` (`λ` the reflection center of `β`, so the
class of `x` is the reflection of the simultaneous class), and the blue level repeats at `x` unless
`A` has period `s - x - 2 w`. -/
theorem signed_generic [CharZero K] {p q : ℕ} (hq : 0 < q) (hqp : (q : ℤ) ∣ p) (hp : 0 < p)
    {f g A β : ℤ → K} (hf : ∀ x, f (x + p) = f x) (hg : ∀ x, g (x + p) = g x)
    (hA : ∀ x, A (x + q) = A x) (hβ : ∀ x, β (x + q) = β x)
    {w s Λ : ℤ} (hΛ : 2 * (q : ℤ) ≤ Λ + 1) {R : ℤ → ℤ → K}
    (hE : ∀ i j l : ℤ, 0 ≤ i → 0 ≤ j → 0 ≤ l → i + j + l ≡ s [ZMOD p] →
      ¬ i ≡ w [ZMOD q] → ¬ j ≡ w [ZMOD q] → ¬ l ≡ w [ZMOD q] → (i ≤ Λ ∨ j ≤ Λ ∨ l ≤ Λ) →
      tripleE f g A β i j l = R (i % q) (j % q))
    (hβsum : ∑ d ∈ Finset.range q, β d = 0) (hAsum : ∑ d ∈ Finset.range q, A d = 0)
    (hdisj : Disjoint (reflSpan β) (reflSpan A))
    {lam : ℤ} (hβskew : ∀ y, β (lam - y) = -β y) (hβleast : ∀ t, (∀ y, β (y + t) = β y) → (q : ℤ) ∣ t)
    (hAodd : ∀ y, A (2 * w - y) = -A y) {x : ℤ} (hx : ¬ x ≡ w [ZMOD q]) :
    (f (x + q) = f x ∨ s - x ≡ lam [ZMOD q]) ∧
      (g (x + q) = g x ∨ ∀ y, A (y + (s - x - 2 * w)) = A y) := by
  have hsep := separate hq hA hβ hβsum hAsum hdisj (w := w) (κ := s - x)
    (a := f (x + q) - f x) (b := g (x + q) - g x) (fun d e hd he hde =>
      step_generic hq hqp hp hf hg hA hβ hΛ hE hx hd he (by
        have := (Int.ModEq.refl x).add hde
        have h2 : x + (s - x) = s := by ring
        rw [h2] at this
        simpa [add_assoc] using this))
  refine ⟨?_, ?_⟩
  · by_cases ha : f (x + q) - f x = 0
    · exact Or.inl (sub_eq_zero.mp ha)
    · right
      have h1 : ∀ d, β d + β (s - x - d) = 0 := fun d => by
        have := hsep.1 d
        exact (mul_eq_zero.mp this).resolve_left ha
      have h2 : ∀ y, β (y + (s - x - lam)) = β y := by
        intro y
        have h3 := h1 (lam - y)
        rw [hβskew y] at h3
        have h4 : s - x - (lam - y) = y + (s - x - lam) := by ring
        rw [h4] at h3
        linear_combination h3
      have h5 := hβleast _ h2
      refine Int.modEq_iff_dvd.mpr ?_
      have h6 : lam - (s - x) = -(s - x - lam) := by ring
      rw [h6]; exact dvd_neg.mpr h5
  · by_cases hb : g (x + q) - g x = 0
    · exact Or.inl (sub_eq_zero.mp hb)
    · right
      have h1 : ∀ d, A d + A (s - x - d) = 0 := fun d => by
        have := hsep.2 d
        exact (mul_eq_zero.mp this).resolve_left hb
      intro y
      have h3 := h1 (2 * w - y)
      rw [hAodd y] at h3
      have h4 : s - x - (2 * w - y) = y + (s - x - 2 * w) := by ring
      rw [h4] at h3
      linear_combination h3

end SkewRestorationClock.Domino
