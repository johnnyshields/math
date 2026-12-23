/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PrivIntExt.lean (dependency closure of the cell admission)
import SkewRestorationClock.Compensation.Comp2PrivDefs

/-!
# Translation by `p` of the integer extension

Let `P₀ : ℕ → ℕ → K` satisfy, for a period `p > 0`:

* (`E1`) `P₀(a + p, b + p) = P₀(a, b)` for `b > 0`;
* (`E2`) `P₀(a + p, p) = P₀(a, 0)` for `p ∤ a`;
* (`Ecut`) `P₀(r, c) = 0` for `r < p ≤ c` (the cut before `p`).

Then the integer extension `IntExt p P₀` is invariant under `(i, j) ↦ (i + p, j + p)` for every row
`i` that is not a multiple of `p` (`intExt_shift`), and `Cond2 p g p P₀` holds for every `g ∣ p`
(`cond2_of_period`).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

section Arithmetic

theorem shiftCount_succ {p : ℕ} (hp : 0 < p) (i j : ℤ) (hj : j < 0) :
    shiftCount p i j = shiftCount p (i + p) (j + p) + 1 := by
  unfold shiftCount
  have hmax : max (-(i + (p : ℤ))) (-(j + (p : ℤ))) = max (-i) (-j) - p := by omega
  rw [hmax]
  have hn : 1 ≤ max (-i) (-j) := by omega
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have hdiv : (max (-i) (-j) + ((p : ℤ) - 1)) / p =
      (max (-i) (-j) - p + ((p : ℤ) - 1)) / p + 1 := by
    have : max (-i) (-j) + ((p : ℤ) - 1) = (max (-i) (-j) - p + ((p : ℤ) - 1)) + p * 1 := by ring
    rw [this, Int.add_mul_ediv_left _ _ hp']
  have hnn : 0 ≤ (max (-i) (-j) - p + ((p : ℤ) - 1)) / p :=
    Int.ediv_nonneg (by omega) (by exact_mod_cast hp.le)
  rw [hdiv]
  omega

theorem shiftCount_spec {p : ℕ} (hp : 0 < p) (i j : ℤ) :
    0 ≤ i + (shiftCount p i j : ℤ) * p ∧ 0 ≤ j + (shiftCount p i j : ℤ) * p := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  unfold shiftCount
  set n := max (-i) (-j) with hn
  have hi : -i ≤ n := le_max_left _ _
  have hj : -j ≤ n := le_max_right _ _
  set q := (n + ((p : ℤ) - 1)) / p with hq
  by_cases hn0 : n ≤ 0
  · have hq' : (0 : ℤ) ≤ ((q.toNat : ℕ) : ℤ) * p := by positivity
    constructor <;> linarith
  · have hq0 : 0 ≤ q := Int.ediv_nonneg (by omega) hp'.le
    rw [Int.toNat_of_nonneg hq0]
    have h1 := Int.emod_add_mul_ediv (n + ((p : ℤ) - 1)) p
    have h2 := Int.emod_lt_of_pos (n + ((p : ℤ) - 1)) hp'
    rw [← hq] at h1
    have h3 : n ≤ q * p := by nlinarith
    constructor <;> linarith

end Arithmetic

section Shift

variable {K : Type*} [Zero K] {p : ℕ}

/-- The cut before `p` persists at every multiple `q p`. -/
theorem cut_general (hp : 0 < p) (P : ℕ → ℕ → K)
    (E1 : ∀ a b, 0 < b → P (a + p) (b + p) = P a b)
    (Ecut : ∀ r c, r < p → p ≤ c → P r c = 0) :
    ∀ q r c : ℕ, 1 ≤ q → r < q * p → q * p ≤ c → P r c = 0 := by
  intro q
  induction q with
  | zero => intro r c h; omega
  | succ q ih =>
    intro r c _ hr hc
    rw [Nat.succ_mul] at hr hc
    by_cases hrp : r < p
    · exact Ecut r c hrp (by omega)
    · obtain ⟨r', rfl⟩ : ∃ r', r = r' + p := ⟨r - p, by omega⟩
      have hq : 1 ≤ q := by
        by_contra h
        have : q = 0 := by omega
        subst this
        simp at hr
      have hqp : p ≤ q * p := Nat.le_mul_of_pos_left p hq
      obtain ⟨b, rfl⟩ : ∃ b, c = b + p := ⟨c - p, by omega⟩
      rw [E1 r' b (by omega)]
      exact ih r' b hq (by omega) (by omega)

/-- **Translation by `p` of the integer extension** on every row that is not a multiple of `p`. -/
theorem intExt_shift (hp : 0 < p) (P : ℕ → ℕ → K)
    (E1 : ∀ a b, 0 < b → P (a + p) (b + p) = P a b)
    (E2 : ∀ a, ¬ p ∣ a → P (a + p) p = P a 0)
    (Ecut : ∀ r c, r < p → p ≤ c → P r c = 0)
    (i j : ℤ) (hi : ¬ (p : ℤ) ∣ i) :
    IntExt p P (i + p) (j + p) = IntExt p P i j := by
  have G := cut_general hp P E1 Ecut
  by_cases hj : j < 0
  · have hk := shiftCount_succ hp i j hj
    have hk1 := shiftCount_spec hp i j
    rw [hk] at hk1
    set k' := shiftCount p (i + p) (j + p) with hk'
    unfold IntExt
    have hn1 : ¬ (i < 0 ∧ 0 ≤ j) := by omega
    rw [if_neg hn1, hk]
    by_cases hc : i + p < 0 ∧ 0 ≤ j + p
    · rw [if_pos hc]
      have hr : (((i + ((k' + 1 : ℕ) : ℤ) * p).toNat : ℕ) : ℤ) = i + (k' : ℤ) * p + p := by
        rw [Int.toNat_of_nonneg hk1.1]; push_cast; ring
      have hc' : (((j + ((k' + 1 : ℕ) : ℤ) * p).toNat : ℕ) : ℤ) = j + (k' : ℤ) * p + p := by
        rw [Int.toNat_of_nonneg hk1.2]; push_cast; ring
      have hk1' : 1 ≤ k' := by
        by_contra h
        have : k' = 0 := by omega
        rw [this] at hr
        have := Int.natCast_nonneg ((i + ((k' + 1 : ℕ) : ℤ) * p).toNat)
        simp at hr
        omega
      symm
      refine G k' _ _ hk1' ?_ ?_
      · have : (((i + ((k' + 1 : ℕ) : ℤ) * p).toNat : ℕ) : ℤ) < ((k' * p : ℕ) : ℤ) := by
          rw [hr]; push_cast; linarith [hc.1]
        exact_mod_cast this
      · have : ((k' * p : ℕ) : ℤ) ≤ (((j + ((k' + 1 : ℕ) : ℤ) * p).toNat : ℕ) : ℤ) := by
          rw [hc']; push_cast; linarith [hc.2]
        exact_mod_cast this
    · rw [if_neg hc]
      have e1 : i + ((k' + 1 : ℕ) : ℤ) * p = i + p + (k' : ℤ) * p := by push_cast; ring
      have e2 : j + ((k' + 1 : ℕ) : ℤ) * p = j + p + (k' : ℤ) * p := by push_cast; ring
      rw [e1, e2]
  · by_cases hi0 : i < 0
    · rw [IntExt_cut hi0 (by omega)]
      by_cases hi1 : i + p < 0
      · exact IntExt_cut hi1 (by omega)
      · rw [IntExt_nonneg hp P (by omega) (by omega)]
        apply Ecut
        · omega
        · omega
    · rw [IntExt_nonneg hp P (by omega) (by omega), IntExt_nonneg hp P (by omega) (by omega)]
      have e1 : (i + p).toNat = i.toNat + p := by omega
      have e2 : (j + p).toNat = j.toNat + p := by omega
      rw [e1, e2]
      by_cases hb : j.toNat = 0
      · rw [hb, Nat.zero_add]
        have hnd : ¬ p ∣ i.toNat := by
          intro h
          apply hi
          have : ((i.toNat : ℕ) : ℤ) = i := Int.toNat_of_nonneg (by omega)
          rw [← this]
          exact Int.natCast_dvd_natCast.mpr h
        exact E2 _ hnd
      · exact E1 _ _ (Nat.pos_of_ne_zero hb)

/-- **Period `p` of all lists** on the rows not divisible by any `g ∣ p`. -/
theorem cond2_of_period (hp : 0 < p) (P : ℕ → ℕ → K)
    (E1 : ∀ a b, 0 < b → P (a + p) (b + p) = P a b)
    (E2 : ∀ a, ¬ p ∣ a → P (a + p) p = P a 0)
    (Ecut : ∀ r c, r < p → p ≤ c → P r c = 0) (g : ℕ) (hg : g ∣ p) :
    Cond2 p g p P := by
  intro t _ i hi
  have hi' : ¬ (p : ℤ) ∣ i := fun h => hi (dvd_trans (Int.natCast_dvd_natCast.mpr hg) h)
  have := intExt_shift hp P E1 E2 Ecut i (i + t) hi'
  simp only [plist]
  rw [show i + (p : ℤ) + t = i + t + p by ring]
  exact this

end Shift

end SkewRestorationClock.Compensation
