/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/OrderedDiag1.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.SignedAbs2
import SkewRestorationClock.Domino.OrderedPersist

/-!
# Periodic predicates on the lift cycle

Tools for the diagonal class of `lem:ordered-step` (`eq:two-private`, the gridded row with private
column): for a predicate `P` on `ℤ` repeating under `x ↦ x + p`,

* `stable_back`: forward stability under a translation `n` by a multiple of `q ∣ p` gives
  backward stability (the cycle has finite order);
* `set_invariant`: a predicate stable under translation by every element of a set of generators
  of `q ℤ/p ℤ` (together with `p`) is stable under translation by every multiple of `q`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

variable {K : Type*} [Field K] {p q : ℕ}

theorem per_prop {P : ℤ → Prop} (hP : ∀ x, P (x + p) ↔ P x) (x k : ℤ) :
    P (x + p * k) ↔ P x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih => rw [show x + p * ((i : ℤ) + 1) = (x + p * i) + p by ring, hP, ih]
  | pred i ih =>
    have h1 := hP (x + p * (-(i : ℤ) - 1))
    rw [show x + p * (-(i : ℤ) - 1) + p = x + p * (-(i : ℤ)) by ring, ih] at h1
    exact h1.symm

/-- Forward stability under a translation by a multiple of `q ∣ p` gives backward stability. -/
theorem stable_back (hp : 0 < p) (hqp : q ∣ p) {P : ℤ → Prop} (hP : ∀ x, P (x + p) ↔ P x)
    {n : ℤ} (hn : (q : ℤ) ∣ n) (hf : ∀ x, P x → P (x + n)) : ∀ x, P (x + n) → P x := by
  obtain ⟨M, hM⟩ := hqp
  obtain ⟨a, ha⟩ := hn
  have hM1 : 1 ≤ M := by
    rcases Nat.eq_zero_or_pos M with rfl | h
    · omega
    · exact h
  intro x hx
  have iter : ∀ k : ℕ, P (x + n + k * n) := by
    intro k
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      have := hf _ ih
      rwa [show x + n + k * n + n = x + n + ((k + 1 : ℕ) : ℤ) * n by push_cast; ring] at this
  have h1 := iter (M - 1)
  have e : x + n + ((M - 1 : ℕ) : ℤ) * n = x + p * a := by
    rw [Nat.cast_sub hM1, ha, hM]
    push_cast
    ring
  rw [e] at h1
  exact (per_prop hP x a).mp h1

/-- Backward stability gives forward stability. -/
theorem stable_fwd (hp : 0 < p) (hqp : q ∣ p) {P : ℤ → Prop} (hP : ∀ x, P (x + p) ↔ P x)
    {n : ℤ} (hn : (q : ℤ) ∣ n) (hb : ∀ x, P x → P (x - n)) : ∀ x, P x → P (x + n) := by
  intro x hx
  have := stable_back hp hqp hP (n := -n) (dvd_neg.mpr hn)
    (fun y hy => by simpa [sub_eq_add_neg] using hb y hy) (x + n) (by simpa using hx)
  exact this

/-- **A predicate stable under a generating set of translations is stable under every multiple of
`q`.** -/
theorem set_invariant [CharZero K] (hp : 0 < p) (hqp : q ∣ p) {P : ℤ → Prop}
    (hP : ∀ x, P (x + p) ↔ P x) {gens : Set ℤ}
    (hgen : ∀ n ∈ gens, (q : ℤ) ∣ n ∧ ∀ x, P x → P (x + n))
    (hclo : ∀ y : ℤ, (q : ℤ) ∣ y → y ∈ AddSubgroup.closure (insert (p : ℤ) gens)) :
    ∀ y : ℤ, (q : ℤ) ∣ y → ∀ x, P x → P (x + y) := by
  classical
  let F : ℤ → K := fun x => if P x then 1 else 0
  have hFp : ∀ x, F (x + p) = F x := by
    intro x
    simp only [F]
    by_cases h : P x
    · rw [if_pos h, if_pos ((hP x).mpr h)]
    · rw [if_neg h, if_neg (fun h' => h ((hP x).mp h'))]
  have hres := closure_period (K := K) (F := F) (q := q) (p := p) hp hFp (fun _ => True)
    (fun _ _ _ _ => trivial) gens
    (fun n hn => ⟨(hgen n hn).1, fun m _ => by
      have hiff : P (m + n) ↔ P m :=
        ⟨stable_back hp hqp hP (hgen n hn).1 (hgen n hn).2 m, (hgen n hn).2 m⟩
      simp only [F]
      by_cases h : P m
      · rw [if_pos h, if_pos (hiff.mpr h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.mp h'))]⟩) hqp
  intro y hy x hx
  have := (hres y (hclo y hy)).2 x trivial
  simp only [F] at this
  by_contra hcon
  rw [if_neg hcon, if_pos hx] at this
  exact zero_ne_one this

end SkewRestorationClock.Domino
