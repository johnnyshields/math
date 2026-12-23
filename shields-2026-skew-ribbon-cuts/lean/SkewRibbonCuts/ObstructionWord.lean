/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.Defs

/-!
# Periods of a finite sequence

Formalizes `shields-2026-skew-ribbon-cuts.tex`, the proof of `prop:obstruction`: the least cyclic
period `L` of the sequence `Z_0, …, Z_{n-1}` of internal words.

For a sequence `Z : ℕ → α` on `{0, …, n-1}`: `LinPer Z n p` says `Z_{x+p} = Z_x` whenever
`x + p < n`; `CycInv Z n p` says `Z` is invariant under the cyclic shift by `p`.  The cyclic periods
are closed under sums and differences, hence under gcds (Euclid); the least positive one `L`
divides every cyclic period, in particular `n`; two partial periods `p, L` with `p + L ≤ n`
force `L ∣ p` (`dvd_of_linPer`).
-/

namespace SkewRibbonCuts

open Finset

/-- `p` is a partial period of `Z` on `{0, …, n-1}`. -/
def LinPer {α : Type*} (Z : ℕ → α) (n p : ℕ) : Prop := ∀ x, x + p < n → Z (x + p) = Z x

/-- `Z` is invariant under the cyclic shift by `p` on `{0, …, n-1}`. -/
def CycInv {α : Type*} (Z : ℕ → α) (n p : ℕ) : Prop := ∀ x, x < n → Z x = Z ((x + p) % n)

variable {α : Type*} {Z : ℕ → α} {n : ℕ}

lemma wcyc_zero (_hn : 0 < n) : CycInv Z n 0 := fun x hx => by
  rw [Nat.add_zero, Nat.mod_eq_of_lt hx]

lemma wcyc_self : CycInv Z n n := fun x _ => by rw [Nat.add_mod_right, Nat.mod_eq_of_lt ‹_›]

lemma wcyc_add (hn : 0 < n) {p q : ℕ} (h₁ : CycInv Z n p) (h₂ : CycInv Z n q) :
    CycInv Z n (p + q) := by
  intro x hx
  have := (h₁ x hx).trans (h₂ _ (Nat.mod_lt _ hn))
  rw [Nat.mod_add_mod] at this
  rw [← Nat.add_assoc]
  exact this

lemma wcyc_mul (hn : 0 < n) {p : ℕ} (h : CycInv Z n p) : ∀ k, CycInv Z n (k * p) := by
  intro k
  induction k with
  | zero => simpa using wcyc_zero hn
  | succ k ih =>
    rw [Nat.succ_mul]
    exact wcyc_add hn ih h

lemma wcyc_sub (hn : 0 < n) {p q : ℕ} (h₁ : CycInv Z n p) (h₂ : CycInv Z n q) (hle : q ≤ p) :
    CycInv Z n (p - q) := by
  have h := wcyc_add hn h₁ (wcyc_mul hn h₂ (n - 1))
  intro x hx
  have := h x hx
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, p = q + e := ⟨p - q, by omega⟩
  have e1 : x + (q + e + (m + 1 - 1) * q) = (x + (q + e - q)) + (m + 1) * q := by
    simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel]
    ring
  rw [e1, Nat.add_mul_mod_self_left] at this
  exact this

lemma wcyc_gcd (hn : 0 < n) (a b : ℕ) :
    CycInv Z n a → CycInv Z n b → CycInv Z n (Nat.gcd a b) := by
  refine Nat.gcd.induction (P := fun a b => CycInv Z n a → CycInv Z n b →
    CycInv Z n (Nat.gcd a b)) a b ?_ ?_
  · intro m _ hm
    rwa [Nat.gcd_zero_left]
  · intro m k hm ih hmg hkg
    rw [Nat.gcd_rec]
    have hmod : CycInv Z n (k % m) := by
      have h := wcyc_sub hn hkg (wcyc_mul hn hmg (k / m)) (Nat.div_mul_le_self k m)
      have e : k - k / m * m = k % m := by
        have := Nat.mod_add_div k m
        have := Nat.mul_comm (k / m) m
        omega
      rwa [e] at h
    exact ih hmod hmg

lemma wcyc_finset_gcd (hn : 0 < n) (S : Finset ℕ) (h : ∀ s ∈ S, CycInv Z n s) :
    CycInv Z n (S.gcd id) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using wcyc_zero hn
  | insert a S ha ih =>
    rw [Finset.gcd_insert]
    exact wcyc_gcd hn _ _ (h a (Finset.mem_insert_self _ _))
      (ih fun s hs => h s (Finset.mem_insert_of_mem hs))

lemma wcyc_linPer {p : ℕ} (h : CycInv Z n p) : LinPer Z n p := by
  intro x hx
  have := h x (by omega)
  rw [Nat.mod_eq_of_lt hx] at this
  exact this.symm

/-- Two complementary partial periods give a cyclic period. -/
lemma wcyc_of_linPer_pair {x : ℕ} (hxn : x < n) (h₁ : LinPer Z n x) (h₂ : LinPer Z n (n - x)) :
    CycInv Z n x := by
  intro y hy
  by_cases h : y + x < n
  · rw [Nat.mod_eq_of_lt h]
    exact (h₁ y h).symm
  · have e : (y + x) % n = y + x - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [e]
    have := h₂ (y + x - n) (by omega)
    rw [show y + x - n + (n - x) = y by omega] at this
    exact this

/-- The least positive cyclic period divides every cyclic period. -/
lemma exists_least_cyc (hn : 0 < n) :
    ∃ L, 0 < L ∧ L ≤ n ∧ CycInv Z n L ∧ ∀ p, CycInv Z n p → L ∣ p := by
  classical
  have hex : ∃ p, 0 < p ∧ CycInv Z n p := ⟨n, hn, wcyc_self⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, Nat.find_min' hex ⟨hn, wcyc_self⟩,
    (Nat.find_spec hex).2, fun p hp => ?_⟩
  have hL := (Nat.find_spec hex).1
  have hmod : CycInv Z n (p % Nat.find hex) := by
    have h := wcyc_sub hn hp (wcyc_mul hn (Nat.find_spec hex).2 (p / Nat.find hex))
      (by rw [Nat.mul_comm]; exact Nat.mul_div_le p _)
    have e : p - p / Nat.find hex * Nat.find hex = p % Nat.find hex := by
      have := Nat.mod_add_div p (Nat.find hex)
      have := Nat.mul_comm (p / Nat.find hex) (Nat.find hex)
      omega
    rw [Nat.mul_comm] at h
    rwa [Nat.mul_comm, e] at h
  by_contra hnd
  have hpos : 0 < p % Nat.find hex := Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
  exact Nat.find_min hex (Nat.mod_lt _ hL) ⟨hpos, hmod⟩

/-- A cyclic period `L ∣ n` makes the sequence `L`-periodic. -/
lemma eq_mod_of_cyc {L : ℕ} (hL : 0 < L) (h : CycInv Z n L) :
    ∀ x, x < n → Z x = Z (x % L) := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    by_cases hxL : x < L
    · rw [Nat.mod_eq_of_lt hxL]
    · have := wcyc_linPer h (x - L) (by omega)
      rw [show x - L + L = x by omega] at this
      rw [this, ih (x - L) (by omega) (by omega), show x % L = (x - L) % L by
        conv_lhs => rw [show x = (x - L) + L by omega]
        rw [Nat.add_mod_right]]

/-- A partial period `v` with `v + L ≤ n` of a sequence whose least cyclic period is `L ∣ n` is a
multiple of `L`. -/
lemma dvd_of_linPer {L v : ℕ} (hL : 0 < L) (hLn : L ∣ n) (hn : 0 < n) (hc : CycInv Z n L)
    (hmin : ∀ p, 0 < p → CycInv Z n p → L ≤ p) (hv : LinPer Z n v) (hvn : v + L ≤ n) : L ∣ v := by
  have hmod := eq_mod_of_cyc hL hc
  have hshift : CycInv Z n (v % L) := by
    intro x hx
    have hx0 : x % L < L := Nat.mod_lt _ hL
    have h1 := hv (x % L) (by omega)
    have e1 : ((x + v % L) % n) % L = (x % L + v) % L := by
      rw [Nat.mod_mod_of_dvd _ hLn, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        Nat.add_mod x, Nat.add_mod (x % L), Nat.mod_mod]
      simp [Nat.add_mod]
    have hlt : (x + v % L) % n < n := Nat.mod_lt _ hn
    rw [hmod x hx, hmod _ hlt, e1, ← hmod (x % L + v) (by omega), h1, ← hmod]
    omega
  by_contra hnd
  have hpos : 0 < v % L := Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
  have := hmin _ hpos hshift
  have := Nat.mod_lt v hL
  omega

end SkewRibbonCuts
