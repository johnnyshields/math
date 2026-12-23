-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Fold/Cycles.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Fold/Cycles.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Fold/Cycles.lean (dependency closure of the cell admission)
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.Group.Basic
import Mathlib.Order.Basic
import Mathlib.Order.OrderDual
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Ring.Periodic

/-!
# From an inclusion to a full period

Formalizes `shields-2026-skew-ribbon-period.tex`, "Finite synchronization and the legal gcd chart"
(`sec:fold`, `lem:cycles`).

A word that is `p`-periodic on an interval of at least `p + q` consecutive integers and monotone
under the `q`-shift (`u (k + q) ≤ u k`, or the reverse) is `gcd p q`-periodic there.  The values
are taken in an arbitrary partial order, so the binary words of the paper are the case `Bool`.

**Differs from the paper's route.**  The paper permutes the residues modulo `p` and reads each
cycle of `+q`.  Here the word is extended to a `p`-periodic function on all of `ℤ`; the
inequalities then say `f (k + q) ≤ f k` globally, `f (k + p q) = f k` closes every chain into an
equality, and Bézout's identity moves from `q` to `gcd p q`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Function

/-- Iterating the shift inequality. -/
theorem le_of_shift_iterate {α : Type*} [PartialOrder α] {f : ℤ → α} {q : ℕ}
    (hle : ∀ k, f (k + q) ≤ f k) (k : ℤ) (m : ℕ) : f (k + m * q) ≤ f k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : k + ((m + 1 : ℕ) : ℤ) * q = k + m * q + q := by push_cast; ring
    rw [e]
    exact (hle _).trans ih

/-- A `p`-periodic function with `f (k + q) ≤ f k` everywhere is `q`-periodic (`p > 0`). -/
theorem periodic_of_antitone_shift {α : Type*} [PartialOrder α] {f : ℤ → α} {p q : ℕ}
    (hp : 0 < p) (hper : Periodic f (p : ℤ)) (hle : ∀ k, f (k + q) ≤ f k) :
    Periodic f (q : ℤ) := by
  intro k
  apply le_antisymm (hle k)
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  have hpq : f (k + ((p' + 1 : ℕ) : ℤ) * q) = f k := by
    have h := (hper.nat_mul q) k
    have e : k + (q : ℤ) * ((p' + 1 : ℕ) : ℤ) = k + ((p' + 1 : ℕ) : ℤ) * q := by ring
    rwa [e] at h
  have h2 := le_of_shift_iterate hle (k + q) p'
  have e : k + q + (p' : ℤ) * q = k + ((p' + 1 : ℕ) : ℤ) * q := by push_cast; ring
  rw [e, hpq] at h2
  exact h2

/-- Extending a word that is `p`-periodic on `Ico a (a + n)`, `n ≥ p`, to all of `ℤ`. -/
theorem exists_periodic_extension {α : Type*} {u : ℤ → α} {p : ℕ} (hp : 0 < p) {a n : ℤ}
    (hn : (p : ℤ) ≤ n) (hper : ∀ k, a ≤ k → k + p < a + n → u (k + p) = u k) :
    ∃ f : ℤ → α, Periodic f (p : ℤ) ∧ (∀ k, a ≤ k → k < a + n → f k = u k) ∧
      ∀ k, a ≤ k → k < a + p → f k = u k := by
  -- values at positions congruent mod `p` inside the interval agree
  have key : ∀ (m : ℕ) (k : ℤ), a ≤ k → k + m * p < a + n → u (k + m * p) = u k := by
    intro m
    induction m with
    | zero => intro k _ _; simp
    | succ m ih =>
      intro k hk hlt
      have e : k + ((m + 1 : ℕ) : ℤ) * p = (k + m * p) + p := by push_cast; ring
      rw [e] at hlt ⊢
      have hp' : (0 : ℤ) < p := by exact_mod_cast hp
      have hm : (0 : ℤ) ≤ m * p := by positivity
      rw [hper _ (by linarith) hlt]
      exact ih k hk (by linarith)
  let rep : ℤ → ℤ := fun k => a + (k - a) % p
  have hrep_lo : ∀ k, a ≤ rep k := fun k => by
    have := Int.emod_nonneg (k - a) (by exact_mod_cast hp.ne' : (p : ℤ) ≠ 0)
    simp only [rep]; linarith
  have hrep_hi : ∀ k, rep k < a + p := fun k => by
    have := Int.emod_lt_of_pos (k - a) (by exact_mod_cast hp : (0 : ℤ) < p)
    simp only [rep]; linarith
  have hrep_eq : ∀ k, ∃ j : ℤ, k = rep k + j * p := fun k => by
    refine ⟨(k - a) / p, ?_⟩
    have := Int.emod_add_mul_ediv (k - a) p
    simp only [rep]; linarith [this]
  -- equal values for equivalent positions in the interval
  have inI : ∀ k l, a ≤ k → k < a + n → a ≤ l → l < a + n → (p : ℤ) ∣ (l - k) →
      u l = u k := by
    intro k l hk hk' hl hl' ⟨j, hj⟩
    rcases le_total 0 j with h0 | h0
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      have : l = k + m * p := by linarith
      subst this
      exact key m k hk hl'
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr h0)
      have hj' : l - k = -((m : ℤ) * p) := by rw [hj, ← hm]; ring
      have : k = l + m * p := by linarith
      have h := key m l hl (by rw [← this]; exact hk')
      rw [← this] at h
      exact h.symm
  refine ⟨fun k => u (rep k), ?_, ?_, ?_⟩
  · intro k
    simp only [rep]
    congr 2
    have : k + p - a = (k - a) + p := by ring
    rw [this, Int.add_emod_right]
  · intro k hk hk'
    change u (rep k) = u k
    obtain ⟨j, hj⟩ := hrep_eq k
    exact inI k (rep k) hk hk' (hrep_lo k) (by have := hrep_hi k; omega) ⟨-j, by linarith⟩
  · intro k hk hk'
    change u (rep k) = u k
    obtain ⟨j, hj⟩ := hrep_eq k
    exact inI k (rep k) hk (by omega) (hrep_lo k) (by have := hrep_hi k; omega) ⟨-j, by linarith⟩

/-- **`lem:cycles`.**  Let `u` be `p`-periodic on the interval `[a, a + n)` with `n ≥ p + q`.
If `u (k + q) ≤ u k` whenever `k` and `k + q` lie in the interval, then `u` is
`gcd p q`-periodic there. -/
theorem cycles_antitone {α : Type*} [PartialOrder α] {u : ℤ → α} {p q : ℕ} (hp : 0 < p)
    {a n : ℤ} (hn : (p : ℤ) + q ≤ n)
    (hper : ∀ k, a ≤ k → k + p < a + n → u (k + p) = u k)
    (hle : ∀ k, a ≤ k → k + q < a + n → u (k + q) ≤ u k) :
    ∀ k, a ≤ k → k + (Nat.gcd p q : ℤ) < a + n → u (k + (Nat.gcd p q : ℤ)) = u k := by
  have hq0 : (0 : ℤ) ≤ q := by positivity
  obtain ⟨f, hfper, hfu, hfu'⟩ :=
    exists_periodic_extension hp (a := a) (n := n) (by linarith) hper
  have hfle : ∀ k, f (k + q) ≤ f k := by
    intro k
    have hrep : ∃ r : ℤ, a ≤ r ∧ r < a + p ∧ ∃ j : ℤ, k = r + j * p :=
      ⟨a + (k - a) % p, by
        have := Int.emod_nonneg (k - a) (by exact_mod_cast hp.ne' : (p : ℤ) ≠ 0); linarith,
        by have := Int.emod_lt_of_pos (k - a) (by exact_mod_cast hp : (0 : ℤ) < p); linarith,
        (k - a) / p, by have := Int.emod_add_mul_ediv (k - a) p; linarith⟩
    obtain ⟨r, hr1, hr2, j, rfl⟩ := hrep
    have e1 : f (r + j * p + q) = f (r + q) := by
      rw [show r + j * p + q = r + q + j * p by ring]
      exact hfper.int_mul j (r + q)
    have e2 : f (r + j * p) = f r := by
      have := hfper.int_mul j r
      exact this
    rw [e1, e2, hfu' r hr1 hr2, hfu (r + q) (by linarith) (by linarith)]
    exact hle r hr1 (by linarith)
  have hq := periodic_of_antitone_shift hp hfper hfle
  -- Bezout
  intro k hk hk'
  have hb := Nat.gcd_eq_gcd_ab p q
  have : f (k + (Nat.gcd p q : ℤ)) = f k := by
    rw [hb, show k + ((p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q) =
      (k + Nat.gcdB p q * q) + Nat.gcdA p q * p by ring]
    have h1 := hfper.int_mul (Nat.gcdA p q) (k + Nat.gcdB p q * q)
    rw [Int.cast_id] at h1
    rw [h1]
    have h2 := hq.int_mul (Nat.gcdB p q) k
    rw [Int.cast_id] at h2
    rw [mul_comm] at h2
    rw [mul_comm]
    exact h2
  have hg0 : (0 : ℤ) ≤ Nat.gcd p q := by positivity
  rw [← hfu (k + (Nat.gcd p q : ℤ)) (by linarith) hk', ← hfu k hk (by linarith)]
  exact this

/-- **`lem:cycles`**, reverse direction of the inequalities. -/
theorem cycles_monotone {α : Type*} [PartialOrder α] {u : ℤ → α} {p q : ℕ} (hp : 0 < p)
    {a n : ℤ} (hn : (p : ℤ) + q ≤ n)
    (hper : ∀ k, a ≤ k → k + p < a + n → u (k + p) = u k)
    (hle : ∀ k, a ≤ k → k + q < a + n → u k ≤ u (k + q)) :
    ∀ k, a ≤ k → k + (Nat.gcd p q : ℤ) < a + n → u (k + (Nat.gcd p q : ℤ)) = u k :=
  cycles_antitone (α := αᵒᵈ) (u := fun k => OrderDual.toDual (u k)) hp hn
    (fun k h1 h2 => congrArg OrderDual.toDual (hper k h1 h2)) hle

/-- **`lem:cycles`** for binary words: a `p`-periodic word on an interval of length at least
`p + q` that is monotone under the `q`-shift in either direction is `gcd p q`-periodic. -/
theorem cycles {α : Type*} [PartialOrder α] {u : ℤ → α} {p q : ℕ} (hp : 0 < p)
    {a n : ℤ} (hn : (p : ℤ) + q ≤ n)
    (hper : ∀ k, a ≤ k → k + p < a + n → u (k + p) = u k)
    (hle : (∀ k, a ≤ k → k + q < a + n → u (k + q) ≤ u k) ∨
      (∀ k, a ≤ k → k + q < a + n → u k ≤ u (k + q))) :
    ∀ k, a ≤ k → k + (Nat.gcd p q : ℤ) < a + n → u (k + (Nat.gcd p q : ℤ)) = u k := by
  rcases hle with h | h
  · exact cycles_antitone hp hn hper h
  · exact cycles_monotone hp hn hper h

/-- **`eq:cycle-budget`.**  The interval `c < k < N - c` of the words of a diagram of span
`N = L g + c` has at least `p + q` positions when `p = A g`, `2 A ≤ L`, and `p - q ≥ g ≥ c + 1`. -/
theorem cycle_budget {g A c L q : ℕ} (hL : 2 * A ≤ L) (hpq : A * g ≥ q + g) (hc : c + 1 ≤ g) :
    (A * g : ℕ) + q ≤ L * g - c - 1 := by
  have h1 : 2 * A * g ≤ L * g := Nat.mul_le_mul_right g hL
  have h2 : 2 * (A * g) = 2 * A * g := by ring
  omega

/-- The consequence of `lem:cycles` used in `sec:fold`, with the period `P` and the interior end `T`
as parameters: a word that is `P`-periodic and monotone under the `q`-shift on `c < k < T`, with
`2 P ≤ T`, `P ≥ q + g`, `c < g` and `gcd (P, q) = g`, is `g`-periodic there. -/
theorem gPeriodicOn_of_cycles_aux {α : Type*} [PartialOrder α] {W : ℕ → α} {g P c T q : ℕ}
    (hP : 0 < P) (hT : 2 * P ≤ T) (hpq : P ≥ q + g) (hc : c + 1 ≤ g) (hgP : g ≤ P)
    (hgcd : Nat.gcd P q = g)
    (hper : ∀ k, c < k → k + P < T → W (k + P) = W k)
    (hmono : (∀ k, c < k → k + q < T → W (k + q) ≤ W k) ∨
      (∀ k, c < k → k + q < T → W k ≤ W (k + q))) :
    ∀ k, c < k → k + g < T → W (k + g) = W k := by
  have hn : (P : ℤ) + q ≤ ((T - c - 1 : ℕ) : ℤ) := by omega
  have key := cycles (u := fun k : ℤ => W k.toNat) (p := P) (q := q) hP
    (a := (c : ℤ) + 1) (n := ((T - c - 1 : ℕ) : ℤ)) hn
    (fun k hk1 hk2 => by
      have := hper k.toNat (by omega) (by omega)
      have e : (k + (P : ℤ)).toNat = k.toNat + P := by omega
      simpa only [e] using this)
    (by
      rcases hmono with h | h
      · exact Or.inl (fun k hk1 hk2 => by
          have := h k.toNat (by omega) (by omega)
          have e : (k + (q : ℤ)).toNat = k.toNat + q := by omega
          simpa only [e] using this)
      · exact Or.inr (fun k hk1 hk2 => by
          have := h k.toNat (by omega) (by omega)
          have e : (k + (q : ℤ)).toNat = k.toNat + q := by omega
          simpa only [e] using this))
  intro k hk1 hk2
  rw [hgcd] at key
  have := key (k : ℤ) (by omega) (by omega)
  have e : ((k : ℤ) + (g : ℤ)).toNat = k + g := by omega
  simpa only [e, Int.toNat_natCast] using this

/-- **`lem:cycles` in the form used by `thm:main`**: with `P = A g`, `T = L g`. -/
theorem gPeriodicOn_of_cycles {α : Type*} [PartialOrder α] {W : ℕ → α} {g A c L q : ℕ}
    (hL : 2 * A ≤ L) (hA : 1 ≤ A) (hpq : A * g ≥ q + g) (hc : c + 1 ≤ g)
    (hgcd : Nat.gcd (A * g) q = g)
    (hper : ∀ k, c < k → k + A * g < L * g → W (k + A * g) = W k)
    (hmono : (∀ k, c < k → k + q < L * g → W (k + q) ≤ W k) ∨
      (∀ k, c < k → k + q < L * g → W k ≤ W (k + q))) :
    ∀ k, c < k → k + g < L * g → W (k + g) = W k := by
  have hg0 : 0 < g := by omega
  have hP : 0 < A * g := by positivity
  have h2 : 2 * (A * g) ≤ L * g := by
    have := Nat.mul_le_mul_right g hL
    nlinarith
  have hgP : g ≤ A * g := Nat.le_mul_of_pos_left g hA
  exact gPeriodicOn_of_cycles_aux hP h2 hpq hc hgP hgcd hper hmono

end SkewRibbonPeriod
