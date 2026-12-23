-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/CoprimeCuts.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/CoprimeCuts.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/CoprimeCuts.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Transport.Ribbon
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Schur-equal ribbons with cut sets of coprime periods are lines

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:mark-pair`, `lem:one-coincident-entry`): "The indicator class has strict
area `L < n`, and its two actual periods `a, b` are coprime ... make both indicator natives lines
in the same orientation ... Choose any class that occurs.  Its indicator has a cut, so it is the
whole column."

A cut set `C` on the `L - 1` internal positions of an `L`-cell ribbon is `P`-periodic
(`PeriodicCuts`) when `i ∈ C ↔ i + P ∈ C` for `0 < i`, `i + P < L`.  If `C` is `A`-periodic with
`A ∣ L`, `C'` is `B`-periodic, `A, B ≥ 2` are coprime, `A + B ≤ L`, and the two ribbons have one
coarsening polynomial `ribQ`, then `C` is empty or the whole of `(0, L)`
(`ribQ_coprime_periodic`).

Differs from the paper's route.  The paper builds actual coprime charts on the two indicator
ribbons and uses the line alternative of the ribbon classification.  Here only the degree-two
component of `ribQ` is read: it is `-∑_{s ∈ C} h_{L-s} h_s` (`homogeneousComponent_two_ribQ`), so
the function `f_C(t) = [t ∈ C] + [L - t ∈ C]` is a Schur invariant.  It is `A`-periodic for `C` and
`B`-periodic for `C'`, hence constant by Bezout (`const_of_two_periods`), and its value at `t = A`
is even because `A` and `L - A` are both multiples of `A`.  So `[t ∈ C] = [A ∈ C]` throughout.  No
chart and no classification is used.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset MvPolynomial

/-- A cut set on the internal positions `(0, L)` with period `P`. -/
def PeriodicCuts (P L : ℕ) (C : Finset ℕ) : Prop :=
  ∀ i, 0 < i → i + P < L → (i ∈ C ↔ i + P ∈ C)

/-- A positive-index complete generator is homogeneous of degree one. -/
theorem complete_isHomogeneous_one {k : ℤ} (hk : 0 < k) : MvPolynomial.IsHomogeneous (complete k) 1 := by
  rw [complete_of_pos hk]; exact isHomogeneous_X _ _

/-- The block monomial of a cut set `K ⊆ (0, N)` has degree `|K| + 1`. -/
theorem ribMon_isHomogeneous (K : Finset ℕ) :
    ∀ N : ℕ, 0 < N → (∀ k ∈ K, 0 < k ∧ k < N) → MvPolynomial.IsHomogeneous (ribMon N K) (K.card + 1) := by
  induction K using Finset.induction_on_max with
  | empty =>
    intro N hN _
    rw [ribMon_empty]
    exact complete_isHomogeneous_one (by exact_mod_cast hN)
  | insert i K hlt ih =>
    intro N hN hK
    have hi : i ∉ K := fun h => lt_irrefl _ (hlt i h)
    obtain ⟨hi0, hiN⟩ := hK i (mem_insert_self _ _)
    rw [ribMon_insert N i K hlt, card_insert_of_notMem hi]
    have h1 := complete_isHomogeneous_one (k := (N : ℤ) - i) (by omega)
    have h2 := ih i hi0 fun k hk => ⟨(hK k (mem_insert_of_mem hk)).1, hlt k hk⟩
    have := h1.mul h2
    rwa [show 1 + (K.card + 1) = K.card + 1 + 1 by ring] at this

/-- **The degree-two component of the ribbon coarsening polynomial.** -/
theorem homogeneousComponent_two_ribQ (C : Finset ℕ) {L : ℕ} (hL : 0 < L) :
    homogeneousComponent 2 (ribQ C L) =
      -∑ s ∈ (Ioo 0 L).filter (· ∈ C), complete ((L : ℤ) - s) * complete (s : ℤ) := by
  unfold ribQ
  rw [map_sum]
  have hterm : ∀ K ∈ ((Ioo 0 L).filter (· ∈ C)).powerset,
      homogeneousComponent 2 ((-1 : CompleteRing) ^ K.card * ribMon L K) =
        if K.card = 1 then -ribMon L K else 0 := by
    intro K hK
    have hK' : ∀ k ∈ K, 0 < k ∧ k < L := fun k hk => by
      have := (mem_filter.mp (mem_powerset.mp hK hk)).1
      exact mem_Ioo.mp this
    have hh := ribMon_isHomogeneous K L hL hK'
    have e : (-1 : CompleteRing) ^ K.card * ribMon L K = ((-1 : ℚ) ^ K.card) • ribMon L K := by
      rw [smul_eq_C_mul, map_pow, map_neg, map_one]
    rw [e, LinearMap.map_smul, homogeneousComponent_of_mem hh]
    by_cases h1 : K.card = 1
    · rw [if_pos (by omega), if_pos h1, h1]; simp
    · rw [if_neg (by omega), if_neg h1, smul_zero]
  rw [sum_congr rfl hterm, ← sum_filter, ← powersetCard_eq_filter, powersetCard_one, sum_map,
    ← sum_neg_distrib]
  refine sum_congr rfl fun s _ => ?_
  simp only [Function.Embedding.coeFn_mk]
  rw [← insert_empty, ribMon_insert L s ∅ (by simp), ribMon_empty]

/-- The two-part reading: the number of `s ∈ C ∩ (0, L)` with `s ∈ {t, L - t}`. -/
theorem twoCount_eq {C C' : Finset ℕ} {L : ℕ} (hL : 0 < L) (h : ribQ C L = ribQ C' L) (t : ℕ) :
    ((Ioo 0 L).filter fun s => s ∈ C ∧ (s = t ∨ s = L - t)).card =
      ((Ioo 0 L).filter fun s => s ∈ C' ∧ (s = t ∨ s = L - t)).card := by
  have e := congrArg (homogeneousComponent 2) h
  rw [homogeneousComponent_two_ribQ C hL, homogeneousComponent_two_ribQ C' hL, neg_inj] at e
  let w : ℕ+ → ℚ := fun j => if (j : ℕ) = t ∨ (j : ℕ) = L - t then 1 else 0
  have ev : ∀ D : Finset ℕ, eval w (∑ s ∈ (Ioo 0 L).filter (· ∈ D),
      complete ((L : ℤ) - s) * complete (s : ℤ)) =
        (((Ioo 0 L).filter fun s => s ∈ D ∧ (s = t ∨ s = L - t)).card : ℚ) := by
    intro D
    rw [map_sum, card_eq_sum_ones, Nat.cast_sum, sum_filter, sum_filter]
    refine sum_congr rfl fun s hs => ?_
    obtain ⟨hs0, hsL⟩ := mem_Ioo.mp hs
    have e1 : complete ((L : ℤ) - s) = X (Nat.toPNat' (L - s)) := by
      rw [show ((L : ℤ) - s) = (((Nat.toPNat' (L - s)) : ℕ) : ℤ) by
        rw [Nat.toPNat'_coe, if_pos (by omega)]; push_cast [hsL.le]; ring]
      exact complete_nat _
    have e2 : complete (s : ℤ) = X (Nat.toPNat' s) := by
      rw [show (s : ℤ) = (((Nat.toPNat' s) : ℕ) : ℤ) by rw [Nat.toPNat'_coe, if_pos hs0]]
      exact complete_nat _
    rw [map_mul, e1, e2, eval_X, eval_X]
    simp only [w, Nat.toPNat'_coe, if_pos hs0, if_pos (show 0 < L - s by omega)]
    have key : (L - s = t ∨ L - s = L - t) ↔ (s = t ∨ s = L - t) := by omega
    simp only [key]
    split_ifs <;> simp_all
  have := congrArg (eval w) e
  rw [ev, ev] at this
  exact_mod_cast this

/-- The symmetrized membership `f_C(t) = [t ∈ C] + [L - t ∈ C]`. -/
def symCount (C : Finset ℕ) (L t : ℕ) : ℕ := (if t ∈ C then 1 else 0) + (if L - t ∈ C then 1 else 0)

theorem symCount_eq {C C' : Finset ℕ} {L : ℕ} (hL : 0 < L) (h : ribQ C L = ribQ C' L) {t : ℕ}
    (ht0 : 0 < t) (htL : t < L) : symCount C L t = symCount C' L t := by
  have hc := twoCount_eq hL h t
  have key : ∀ D : Finset ℕ,
      ((Ioo 0 L).filter fun s => s ∈ D ∧ (s = t ∨ s = L - t)) =
        ({t, L - t} : Finset ℕ).filter (· ∈ D) := by
    intro D; ext s
    simp only [mem_filter, mem_Ioo, mem_insert, mem_singleton]
    constructor
    · rintro ⟨-, hs, ho⟩; exact ⟨ho, hs⟩
    · rintro ⟨ho, hs⟩; exact ⟨by omega, hs, ho⟩
  rw [key, key] at hc
  unfold symCount
  by_cases he : t = L - t
  · have h' : L - t = t := he.symm
    rw [h'] at hc ⊢
    have cnt : ∀ D : Finset ℕ, (({t, t} : Finset ℕ).filter (· ∈ D)).card =
        if t ∈ D then 1 else 0 := by
      intro D
      rw [insert_eq_of_mem (mem_singleton_self t), filter_singleton]
      by_cases a : t ∈ D <;> simp [a]
    rw [cnt, cnt] at hc
    rw [hc]
  · have hn : t ∉ ({L - t} : Finset ℕ) := by simpa using he
    have cnt : ∀ D : Finset ℕ, (({t, L - t} : Finset ℕ).filter (· ∈ D)).card =
        (if t ∈ D then 1 else 0) + (if L - t ∈ D then 1 else 0) := by
      intro D
      rw [filter_insert, filter_singleton]
      by_cases a : t ∈ D <;> by_cases b : L - t ∈ D <;> simp [a, b, card_pair he]
    rw [cnt, cnt] at hc
    exact hc

/-- The representative in `[1, A]` of an integer modulo `A`. -/
def repA (A : ℕ) (x : ℤ) : ℕ := ((x - 1) % (A : ℤ)).toNat + 1

theorem repA_le {A : ℕ} (hA : 0 < A) (x : ℤ) : 1 ≤ repA A x ∧ repA A x ≤ A := by
  unfold repA
  have := Int.emod_nonneg (x - 1) (by omega : (A : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos (x - 1) (by omega : (0 : ℤ) < A)
  omega

theorem repA_add {A : ℕ} (x : ℤ) (n : ℤ) : repA A (x + n * A) = repA A x := by
  unfold repA; congr 2
  rw [show x + n * A - 1 = (x - 1) + n * A by ring, Int.add_emod, Int.mul_emod_left, add_zero,
    Int.emod_emod]

theorem repA_of_le {A : ℕ} {y : ℕ} (h0 : 0 < y) (hy : y ≤ A) : repA A y = y := by
  unfold repA
  rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega

theorem repA_congr {A : ℕ} (hA : 0 < A) (x : ℤ) : (x - repA A x) % A = 0 := by
  unfold repA
  have h1 := Int.emod_nonneg (x - 1) (by omega : (A : ℤ) ≠ 0)
  have e : ((((x - 1) % (A : ℤ)).toNat + 1 : ℕ) : ℤ) = (x - 1) % A + 1 := by omega
  rw [e, show x - ((x - 1) % A + 1) = (x - 1) - (x - 1) % A by ring, Int.sub_emod, Int.emod_emod,
    sub_self, Int.zero_emod]

theorem repA_eq_of_congr {A : ℕ} (hA : 0 < A) {x y : ℤ} (h : (x - y) % A = 0) :
    repA A x = repA A y := by
  obtain ⟨n, hn⟩ := Int.dvd_of_emod_eq_zero h
  have : x = y + n * A := by rw [mul_comm]; omega
  rw [this, repA_add]

/-- An `A`-periodic function on `(0, L)` is read off its representative in `[1, A]`. -/
theorem periodic_rep {A L : ℕ} (hA : 0 < A) (g : ℕ → ℕ)
    (pA : ∀ t, 0 < t → t + A < L → g (t + A) = g t) :
    ∀ y, 0 < y → y < L → g y = g (repA A y) := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro hy0 hyL
    by_cases hyA : y ≤ A
    · rw [repA_of_le hy0 hyA]
    · have e := pA (y - A) (by omega) (by omega)
      rw [show y - A + A = y by omega] at e
      rw [e, ih (y - A) (by omega) (by omega) (by omega)]
      congr 1
      apply repA_eq_of_congr hA
      push_cast [show A ≤ y by omega]
      rw [show (y : ℤ) - A - y = (-1) * A by ring, Int.mul_emod_left]

/-- **Two coprime periods on a long enough window make a function constant.** -/
theorem const_of_two_periods {A B L : ℕ} (hA : 0 < A) (hcop : Nat.Coprime A B)
    (hAB : A + B < L) (g : ℕ → ℕ)
    (pA : ∀ t, 0 < t → t + A < L → g (t + A) = g t)
    (pB : ∀ t, 0 < t → t + B < L → g (t + B) = g t) :
    ∀ t, 0 < t → t < L → g t = g A := by
  have hrep := periodic_rep hA g pA
  let G : ℤ → ℕ := fun x => g (repA A x)
  have GA : ∀ x : ℤ, G (x + A) = G x := fun x => by
    simp only [G]; rw [show x + A = x + 1 * A by ring, repA_add]
  have GB : ∀ x : ℤ, G (x + B) = G x := fun x => by
    obtain ⟨h1, h2⟩ := repA_le hA x
    set s := repA A x with hs
    have e1 : repA A (x + B) = repA A ((s + B : ℕ) : ℤ) := by
      apply repA_eq_of_congr hA
      have := repA_congr hA x
      rw [← hs] at this
      push_cast
      rw [show x + B - (s + B) = x - s by ring]; exact this
    simp only [G]
    rw [e1, ← hrep (s + B) (by omega) (by omega), pB s (by omega) (by omega)]
  have iter : ∀ p : ℤ, (∀ x, G (x + p) = G x) → ∀ n : ℤ, ∀ x, G (x + n * p) = G x := by
    intro p hp n
    induction n using Int.induction_on with
    | zero => intro x; simp
    | succ k ih => intro x; rw [add_mul, one_mul, ← add_assoc, hp, ih]
    | pred k ih =>
      intro x
      have := hp (x + (-(k : ℤ) - 1) * p)
      rw [show x + (-(k : ℤ) - 1) * p + p = x + -(k : ℤ) * p by ring, ih] at this
      exact this.symm
  have hbez : (A : ℤ) * Nat.gcdA A B + B * Nat.gcdB A B = 1 := by
    have := Nat.gcd_eq_gcd_ab A B; rw [hcop] at this; push_cast at this; omega
  have G1 : ∀ x, G (x + 1) = G x := fun x => by
    rw [← hbez, ← add_assoc, show (A : ℤ) * Nat.gcdA A B = Nat.gcdA A B * A by ring,
      show (B : ℤ) * Nat.gcdB A B = Nat.gcdB A B * B by ring, iter B GB, iter A GA]
  have Gc : ∀ x, G x = G 0 := fun x => by
    have := iter 1 G1 x 0; simpa using this
  intro t ht0 htL
  have e1 : g t = G t := hrep t ht0 htL
  have e2 : g A = G A := hrep A hA (by omega)
  rw [e1, e2, Gc t, Gc A]

/-- **Schur-equal ribbons with cut sets of coprime periods.**  An `A`-periodic cut set with
`A ∣ L` whose ribbon is Schur-equal to that of a `B`-periodic cut set, `A, B ≥ 2` coprime and
`A + B ≤ L`, is empty or the whole of `(0, L)`. -/
theorem ribQ_coprime_periodic {A B L : ℕ} {C C' : Finset ℕ} (hA : 2 ≤ A) (hB : 2 ≤ B)
    (hcop : Nat.Coprime A B) (hAL : A ∣ L) (hABL : A + B ≤ L) (hC : PeriodicCuts A L C)
    (hC' : PeriodicCuts B L C') (h : ribQ C L = ribQ C' L) :
    (∀ i, 0 < i → i < L → i ∉ C) ∨ (∀ i, 0 < i → i < L → i ∈ C) := by
  have hL : 0 < L := by omega
  -- `A + B = L` would put `A ∣ B`
  have hlt : A + B < L := by
    rcases hABL.lt_or_eq with h' | h'
    · exact h'
    · exfalso
      have : A ∣ B := by
        have := (Nat.dvd_add_right (dvd_refl A)).mp (h' ▸ hAL)
        exact this
      have := Nat.Coprime.eq_one_of_dvd hcop this
      omega
  -- periodicity of the symmetrized membership
  have perC : ∀ (P : ℕ) (D : Finset ℕ), PeriodicCuts P L D →
      ∀ t, 0 < t → t + P < L → symCount D L (t + P) = symCount D L t := by
    intro P D hD t ht htP
    unfold symCount
    have h1 := hD t ht htP
    have h2 := hD (L - (t + P)) (by omega) (by omega)
    rw [show L - (t + P) + P = L - t by omega] at h2
    by_cases a : t ∈ D <;> by_cases b : L - (t + P) ∈ D <;> simp_all
  have pA := perC A C hC
  have pB : ∀ t, 0 < t → t + B < L → symCount C L (t + B) = symCount C L t := by
    intro t ht htB
    rw [symCount_eq hL h (by omega) (by omega), symCount_eq hL h ht (by omega)]
    exact perC B C' hC' t ht htB
  have hconst := const_of_two_periods (by omega) hcop hlt (symCount C L) pA pB
  -- membership is read off `[1, A]`, and `L - A ≡ A`
  have hmem := periodic_rep (L := L) (by omega : 0 < A) (fun y => if y ∈ C then 1 else 0)
    (fun t ht htA => by
      show (if t + A ∈ C then 1 else 0) = (if t ∈ C then 1 else 0)
      simp only [hC t ht htA])
  have hLA : (if L - A ∈ C then 1 else 0) = (if A ∈ C then 1 else 0) := by
    have e := hmem (L - A) (by omega) (by omega)
    beta_reduce at e
    have hr : repA A ((L - A : ℕ) : ℤ) = A := by
      rw [repA_eq_of_congr (by omega) (y := (A : ℤ)) ?_, repA_of_le (by omega) le_rfl]
      obtain ⟨m, hm⟩ := hAL
      push_cast [show A ≤ L by omega]
      rw [hm]; push_cast
      rw [show (A : ℤ) * m - A - A = (m - 2) * A by ring, Int.mul_emod_left]
    rw [e, hr]
  by_cases hAC : A ∈ C
  · right
    intro i hi hiL
    have := hconst i hi hiL
    unfold symCount at this
    rw [hLA] at this
    by_contra hn
    by_cases b : L - i ∈ C <;> simp_all
  · left
    intro i hi hiL hiC
    have := hconst i hi hiL
    unfold symCount at this
    rw [hLA] at this
    by_cases b : L - i ∈ C <;> simp_all

end SkewRibbonPeriod
