/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Proper/RedBlueLift.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Proper.RedLift
import SkewRestorationClock.Proper.RedMean2

/-!
# `lem:red-supply`: lift independence of the pulse combination at a private first argument

Formalizes `shields-2026-skew-restoration-clock.tex`, «Active shifts in a proper subgroup»
(`lem:red-supply`, proof), the two steps preceding `eq:blue-increment`:

* on three private inputs the change of the combination `K(i; j, k)` (`Proper.Phi`) at `i` under
  `i ↦ i + q` is zero (`phi_lift_priv`, from `lift_const`);
* for a private first argument the combination is independent of its lift for every partner
  residues, gridded ones included (`phi_lift_any`): the difference sums to zero over the residue
  cycle since `β` and every `F̄_a` have zero sum, it vanishes at all private partner pairs, and the
  two remaining terms (`j ≡ w` and `k ≡ w`) coincide by the symmetry of `K` in its last two
  arguments, or there is just one.

Sorry-free.
-/

namespace SkewRestorationClock.Proper

open SkewRestorationClock.Domino

variable {K : Type*} [Field K]

/-- A sum over one period of a `q`-periodic function restricted to a residue class is the value at
that residue. -/
theorem sum_range_ite_modEq {q : ℕ} (hq : 0 < q) {f : ℤ → K} (hf : ∀ x, f (x + q) = f x) (r : ℤ) :
    ∑ y ∈ Finset.range q, (if (y : ℤ) ≡ r [ZMOD q] then f y else 0) = f r := by
  classical
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  have hr0 : (((r % q).toNat : ℕ) : ℤ) = r % q := Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ.ne')
  have hr1 : (r % q).toNat < q := by
    have := Int.emod_lt_of_pos r hqZ
    omega
  rw [Finset.sum_eq_single (r % q).toNat]
  · have hm : (((r % q).toNat : ℕ) : ℤ) ≡ r [ZMOD q] := by
      rw [hr0]; exact Int.mod_modEq r q
    rw [if_pos hm]
    exact per_eq_of_modEq hf hm
  · intro y hy hne
    rw [if_neg]
    intro hyr
    apply hne
    have hy' : (y : ℤ) < q := by exact_mod_cast Finset.mem_range.1 hy
    have : (y : ℤ) = r % q := by
      have h1 : (y : ℤ) % q = r % q := hyr
      rwa [Int.emod_eq_of_lt (by positivity) hy'] at h1
    have : (y : ℤ) = (((r % q).toNat : ℕ) : ℤ) := by rw [hr0]; exact this
    exact_mod_cast this
  · intro h
    exact absurd (Finset.mem_range.2 hr1) h

section Lift

variable {p q A : ℕ} {w S : ℤ} {f β : ℤ → K} {Fb g : ℕ → ℤ → K}

/-- **Step (1): the change at a private `i` vanishes at private partners.** -/
theorem phi_lift_priv [CharZero K] (hp0 : 0 < p) (hq : 0 < q) (hqp : q ∣ p)
    (hf : ∀ x, f (x + p) = f x) (hg : ∀ a x, g a (x + p) = g a x)
    (hβ : ∀ x, β (x + q) = β x) (hFb : ∀ a x, Fb a (x + q) = Fb a x) {Λ : ℤ}
    (hΛ : 2 * (q : ℤ) ≤ Λ + 1)
    (Hpriv : ∀ i j k : ℤ, i + j + k ≡ S [ZMOD p] → ¬ i ≡ w [ZMOD q] → ¬ j ≡ w [ZMOD q] →
      ¬ k ≡ w [ZMOD q] → (LowRep p Λ i ∨ LowRep p Λ j ∨ LowRep p Λ k) →
      Phi A f β Fb g i j k + Phi A f β Fb g j i k + Phi A f β Fb g k i j = 0)
    {x d e : ℤ} (hx : ¬ x ≡ w [ZMOD q]) (hd : ¬ d ≡ w [ZMOD q]) (he : ¬ e ≡ w [ZMOD q])
    (hs : x + d + e ≡ S [ZMOD q]) :
    Phi A f β Fb g (x + q) d e = Phi A f β Fb g x d e := by
  have hqZ : (q : ℤ) ∣ q := dvd_refl _
  refine lift_const (Φ := Phi A f β Fb g) (Good := fun y => ¬ y ≡ w [ZMOD q]) hp0 hq hqp ?_ ?_ ?_
    ?_ hΛ ?_ hx hd he hs
  · intro y hy
    refine ⟨fun h => hy ((modEq_add_self y q).symm.trans h), fun h => hy ?_⟩
    have := modEq_add_self (y - q) q
    rw [sub_add_cancel] at this
    exact this.trans h
  · intro x y z; simp only [Phi, hf, hg]
  · intro x y z; simp only [Phi, hβ, hFb]
  · intro x y z; simp only [Phi, hβ, hFb]
  · intro i j k h1 h2 h3 h4 h5
    exact Hpriv i j k h1 h2 h3 h4 h5

/-- **Step (2): a private first argument is lift independent at every partner residues.**  The
difference of the combination between `x` and `x + q` depends on the partners only through their
residues; it vanishes at private pairs by `h1`, sums to zero over the residue cycle, and the two
remaining terms (`d ≡ w` and `e ≡ w`) coincide by the symmetry of `Phi` in its last two arguments. -/
theorem phi_lift_any [CharZero K] (hq : 0 < q)
    (hβ : ∀ x, β (x + q) = β x) (hFb : ∀ a x, Fb a (x + q) = Fb a x)
    (hβsum : ∑ d ∈ Finset.range q, β d = 0) (hFbsum : ∀ a, ∑ d ∈ Finset.range q, Fb a d = 0)
    (h1 : ∀ x d e : ℤ, ¬ x ≡ w [ZMOD q] → ¬ d ≡ w [ZMOD q] → ¬ e ≡ w [ZMOD q] →
      x + d + e ≡ S [ZMOD q] → Phi A f β Fb g (x + q) d e = Phi A f β Fb g x d e)
    {x d e : ℤ} (hx : ¬ x ≡ w [ZMOD q]) (hs : x + d + e ≡ S [ZMOD q]) :
    Phi A f β Fb g (x + q) d e = Phi A f β Fb g x d e := by
  classical
  have hΦ2 : ∀ x' y y' z, y ≡ y' [ZMOD q] → Phi A f β Fb g x' y z = Phi A f β Fb g x' y' z :=
    fun x' y y' z hy => per_eq_of_modEq (F := fun t => Phi A f β Fb g x' t z) (c := q)
      (fun t => by simp only [Phi, hβ, hFb]) hy
  have hΦ3 : ∀ x' y z z', z ≡ z' [ZMOD q] → Phi A f β Fb g x' y z = Phi A f β Fb g x' y z' :=
    fun x' y z z' hz => per_eq_of_modEq (F := fun t => Phi A f β Fb g x' y t) (c := q)
      (fun t => by simp only [Phi, hβ, hFb]) hz
  set T : ℤ → K := fun y => Phi A f β Fb g (x + q) y (S - x - y) - Phi A f β Fb g x y (S - x - y)
    with hT
  have hTper : ∀ y, T (y + q) = T y := by
    intro y
    have hm : S - x - (y + q) ≡ S - x - y [ZMOD q] := by
      have := modEq_add_self (S - x - y - q) q
      rw [sub_add_cancel] at this
      rw [show S - x - (y + q) = S - x - y - q by ring]
      exact this.symm
    simp only [hT]
    rw [hΦ2 (x + q) (y + q) y _ (modEq_add_self y q), hΦ2 x (y + q) y _ (modEq_add_self y q),
      hΦ3 (x + q) y _ _ hm, hΦ3 x y _ _ hm]
  have hsumPhi : ∀ x', ∑ y ∈ Finset.range q, Phi A f β Fb g x' y (S - x - y) = 0 := by
    intro x'
    have r1 := sum_reflect (F := β) hq hβ (S - x)
    have r2 : ∀ a, ∑ y ∈ Finset.range q, Fb a (S - x - y) = ∑ y ∈ Finset.range q, Fb a y :=
      fun a => sum_reflect (F := Fb a) hq (hFb a) (S - x)
    simp only [Phi, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, r1, hβsum]
    rw [Finset.sum_comm]
    have : ∀ a ∈ Finset.range A,
        ∑ y ∈ Finset.range q, g a x' * (Fb a y + Fb a (S - x - y)) = 0 := by
      intro a _
      rw [← Finset.mul_sum, Finset.sum_add_distrib, r2 a, hFbsum a]; simp
    rw [Finset.sum_eq_zero this]; simp
  have hTsum : ∑ y ∈ Finset.range q, T y = 0 := by
    simp only [hT]
    rw [Finset.sum_sub_distrib, hsumPhi, hsumPhi, sub_zero]
  have hT0 : ∀ y, ¬ y ≡ w [ZMOD q] → ¬ (S - x - y) ≡ w [ZMOD q] → T y = 0 := by
    intro y hy hy'
    simp only [hT]
    rw [h1 x y (S - x - y) hx hy hy' (by rw [show x + y + (S - x - y) = S by ring])]
    simp
  have hTs : ∀ y, T (S - x - y) = T y := by
    intro y
    simp only [hT]
    rw [show S - x - (S - x - y) = y by ring, Phi_perm (x + q) (S - x - y) y,
      Phi_perm x (S - x - y) y]
  have hcw : ∀ y, (S - x - y) ≡ w [ZMOD q] ↔ y ≡ S - x - w [ZMOD q] := by
    intro y
    constructor
    · intro h
      have := Int.modEq_iff_dvd.1 h
      refine Int.modEq_iff_dvd.2 ?_
      rw [show S - x - w - y = -(w - (S - x - y)) by ring]
      exact dvd_neg.2 this
    · intro h
      have := Int.modEq_iff_dvd.1 h
      refine Int.modEq_iff_dvd.2 ?_
      rw [show w - (S - x - y) = -(S - x - w - y) by ring]
      exact dvd_neg.2 this
  have hTw : T w = 0 := by
    by_cases hwc : w ≡ S - x - w [ZMOD q]
    · have hall : ∀ y : ℕ, T y = if (y : ℤ) ≡ w [ZMOD q] then T y else 0 := by
        intro y
        by_cases hy : (y : ℤ) ≡ w [ZMOD q]
        · rw [if_pos hy]
        · rw [if_neg hy]
          exact hT0 _ hy fun h => hy (((hcw _).1 h).trans hwc.symm)
      have := sum_range_ite_modEq hq hTper w
      rw [← Finset.sum_congr rfl (fun y _ => hall y), hTsum] at this
      exact this.symm
    · have hall : ∀ y : ℕ, T y = (if (y : ℤ) ≡ w [ZMOD q] then T y else 0) +
          (if (y : ℤ) ≡ S - x - w [ZMOD q] then T y else 0) := by
        intro y
        by_cases hy1 : (y : ℤ) ≡ w [ZMOD q]
        · have hy2 : ¬ (y : ℤ) ≡ S - x - w [ZMOD q] := fun h => hwc (hy1.symm.trans h)
          rw [if_pos hy1, if_neg hy2, add_zero]
        · by_cases hy2 : (y : ℤ) ≡ S - x - w [ZMOD q]
          · rw [if_neg hy1, if_pos hy2, zero_add]
          · rw [if_neg hy1, if_neg hy2, add_zero]
            exact hT0 _ hy1 fun h => hy2 ((hcw _).1 h)
      have e1 := sum_range_ite_modEq hq hTper w
      have e2 := sum_range_ite_modEq hq hTper (S - x - w)
      have e3 : ∑ y ∈ Finset.range q, T y =
          ∑ y ∈ Finset.range q, (if (y : ℤ) ≡ w [ZMOD q] then T y else 0) +
            ∑ y ∈ Finset.range q, (if (y : ℤ) ≡ S - x - w [ZMOD q] then T y else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => hall y
      rw [e1, e2, hTs w, hTsum] at e3
      have : (2 : K) * T w = 0 := by linear_combination -e3
      exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  have hTd : T d = 0 := by
    by_cases hd : d ≡ w [ZMOD q]
    · rw [per_eq_of_modEq hTper hd, hTw]
    · by_cases hd' : (S - x - d) ≡ w [ZMOD q]
      · rw [← hTs d, per_eq_of_modEq hTper hd', hTw]
      · exact hT0 d hd hd'
  have he : e ≡ S - x - d [ZMOD q] := by
    refine Int.modEq_iff_dvd.2 ?_
    have := Int.modEq_iff_dvd.1 hs
    rw [show S - x - d - e = S - (x + d + e) by ring]
    exact this
  simp only [hT] at hTd
  rw [hΦ3 (x + q) d e _ he, hΦ3 x d e _ he]
  exact sub_eq_zero.1 hTd

/-- **Integer lifts**: for `x` private and `x' ≡ x (mod q)`, the combination at `x'` equals the one at
`x`, for partners with `x + d + e ≡ S`. -/
theorem phi_lift_mod
    (h2 : ∀ x d e : ℤ, ¬ x ≡ w [ZMOD q] → x + d + e ≡ S [ZMOD q] →
      Phi A f β Fb g (x + q) d e = Phi A f β Fb g x d e)
    {x x' d e : ℤ} (hx : ¬ x ≡ w [ZMOD q]) (hxx : x ≡ x' [ZMOD q])
    (hs : x + d + e ≡ S [ZMOD q]) :
    Phi A f β Fb g x' d e = Phi A f β Fb g x d e := by
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.1 hxx
  have hx' : x' = x + m * q := by linarith
  have key : ∀ m : ℤ, Phi A f β Fb g (x + m * q) d e = Phi A f β Fb g x d e := by
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have e1 : x + ((n : ℤ) + 1) * q = (x + n * q) + q := by ring
      have hmod : x + n * q ≡ x [ZMOD q] :=
        Int.modEq_iff_dvd.2 ⟨-(n : ℤ), by ring⟩
      rw [e1, h2 _ d e (fun h => hx (hmod.symm.trans h))
        ((hmod.add_right _ |>.add_right _).trans hs), ih]
    | pred n ih =>
      have e1 : x + (-(n : ℤ) - 1) * q + q = x + (-(n : ℤ)) * q := by ring
      have hmod : x + (-(n : ℤ) - 1) * q ≡ x [ZMOD q] :=
        Int.modEq_iff_dvd.2 ⟨(n : ℤ) + 1, by ring⟩
      have := h2 (x + (-(n : ℤ) - 1) * q) d e (fun h => hx (hmod.symm.trans h))
        ((hmod.add_right _ |>.add_right _).trans hs)
      rw [e1] at this
      rw [← this, ih]
  rw [hx', key]

theorem phi_arg2 (hβ : ∀ x, β (x + q) = β x) (hFb : ∀ a x, Fb a (x + q) = Fb a x)
    (x' : ℤ) {y y' : ℤ} (z : ℤ) (hy : y ≡ y' [ZMOD q]) :
    Phi A f β Fb g x' y z = Phi A f β Fb g x' y' z :=
  per_eq_of_modEq (F := fun t => Phi A f β Fb g x' t z) (c := q)
    (fun t => by simp only [Phi, hβ, hFb]) hy

theorem phi_arg3 (hβ : ∀ x, β (x + q) = β x) (hFb : ∀ a x, Fb a (x + q) = Fb a x)
    (x' y : ℤ) {z z' : ℤ} (hz : z ≡ z' [ZMOD q]) :
    Phi A f β Fb g x' y z = Phi A f β Fb g x' y z' :=
  per_eq_of_modEq (F := fun t => Phi A f β Fb g x' y t) (c := q)
    (fun t => by simp only [Phi, hβ, hFb]) hz

end Lift

end SkewRestorationClock.Proper
