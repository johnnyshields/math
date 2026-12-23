/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Joint/MidBase.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Joint.Lift

/-!
# `lem:joint-transfer`: lift independence at private triples, `S` test

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`): "Compare `(i,j,k)` and `(i+g,j-g,k)` with both pulses low. ... Thus the
increment at `j` is constant around its lift cycle, hence zero."

In the `S` test the right side `Rhs(i, j)` of the midpoint identity depends on the pulse `i` and the
input `j`, and is `g`-periodic in `j`; the difference of the identity at `(i, j + g, k - g)` and
`(i, j, k)` therefore has right side zero.  `lift_indep_mid` takes that difference, at two
consecutive lifts `i_0`, `i_0 + g` of a private pulse class, as the hypothesis `hC1`, and concludes
that `∑_a (F_a(i_0) + F_a(j))(A_a(y + g) - A_a(y)) = 0` for private `j, y` with
`i_0 + j + y ≡ s (mod g)`.

Sorry-free.
-/

namespace SkewRestorationClock.Joint

variable {K : Type*} [Field K]

theorem lift_indep_mid [CharZero K] {p g : ℕ} (hp : 0 < p) (hg : 0 < g) (hgp : g ∣ p)
    {s : ℤ} {L : ℕ} {F A : ℕ → ℤ → K} {Good : ℤ → Prop}
    (hGood : ∀ y, Good (y + g) ↔ Good y) (hF : ∀ a, a < L → ∀ y, Good y → F a (y + g) = F a y)
    (hA : ∀ a y, A a (y + p) = A a y) {i0 : ℤ}
    (hC1 : ∀ e : ℕ, e ≤ 1 → ∀ j' k' : ℤ, Good j' → Good k' → i0 + e * g + j' + k' = s →
      ∑ a ∈ Finset.range L, ((F a i0 + F a k') * (A a (j' + g) - A a j') +
        (F a i0 + F a j') * (A a k' - A a (k' - g))) = 0)
    {j y : ℤ} (hs : i0 + j + y ≡ s [ZMOD g]) (hj : Good j) (hy : Good y) :
    ∑ a ∈ Finset.range L, (F a i0 + F a j) * (A a (y + g) - A a y) = 0 := by
  have hgZ : (0 : ℤ) < g := by exact_mod_cast hg
  have hGm : ∀ (y : ℤ) (m : ℤ), Good (y + m * g) ↔ Good y := by
    intro y m
    induction m using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show y + ((n : ℤ) + 1) * g = y + n * g + g by ring, hGood, ih]
    | pred n ih =>
      rw [← ih, ← hGood (y + (-(n : ℤ) - 1) * g)]
      rw [show y + (-(n : ℤ) - 1) * g + g = y + (-(n : ℤ)) * g by ring]
  have hFm : ∀ a, a < L → ∀ y, Good y → ∀ m : ℤ, F a (y + m * g) = F a y := fun a ha y hy m =>
    per_int_mul (S := Good) (fun z => (hGood z).symm) (fun z hz => hF a ha z hz) hy m
  set B : ℤ → K := fun z => ∑ a ∈ Finset.range L, (F a i0 + F a j) * (A a (z + g) - A a z) with hB
  set z0 : ℤ := s - i0 - j - g with hz0
  -- the relation at the two pulses
  have hrel : ∀ (e : ℕ), e ≤ 1 → ∀ t : ℤ, B (z0 - (t + e) * g) = - ∑ a ∈ Finset.range L,
      (F a i0 + F a y) * (A a (j + t * g + g) - A a (j + t * g)) := by
    intro e he t
    set j' : ℤ := j + t * g with hj'
    set k' : ℤ := s - i0 - e * g - j' with hk'
    have hGj' : Good j' := (hGm j t).2 hj
    have hky : k' ≡ y [ZMOD g] := by
      have h1 : (e : ℤ) * g ≡ 0 [ZMOD g] := Int.modEq_zero_iff_dvd.2 (dvd_mul_left _ _)
      have h2 : j' ≡ j [ZMOD g] := Int.modEq_iff_dvd.2 ⟨-t, by rw [hj']; ring⟩
      have h3 : k' ≡ s - i0 - 0 - j [ZMOD g] := by
        rw [hk']
        have := (((Int.ModEq.refl s).sub (Int.ModEq.refl i0)).sub h1).sub h2
        simpa using this
      refine h3.trans ?_
      refine Int.modEq_iff_dvd.2 ?_
      have h6 := Int.modEq_iff_dvd.1 hs
      have h7 : y - (s - i0 - 0 - j) = -(s - (i0 + j + y)) := by ring
      rw [h7]; exact dvd_neg.2 h6
    obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.1 hky.symm
    have hk'y : k' = y + m * g := by linarith
    have hGk' : Good k' := by rw [hk'y]; exact (hGm y m).2 hy
    have hFk' : ∀ a, a < L → F a k' = F a y := fun a ha => by rw [hk'y]; exact hFm a ha y hy m
    have hFj' : ∀ a, a < L → F a j' = F a j := fun a ha => by rw [hj']; exact hFm a ha j hj t
    have h1 := hC1 e he j' k' hGj' hGk' (by rw [hk']; ring)
    have hGkg : Good (k' - g) := by rw [← hGood (k' - g), sub_add_cancel]; exact hGk'
    have hB' : B (k' - g) = ∑ a ∈ Finset.range L, (F a i0 + F a j) * (A a k' - A a (k' - g)) := by
      simp only [hB, sub_add_cancel]
    have hsplit : ∑ a ∈ Finset.range L, ((F a i0 + F a k') * (A a (j' + g) - A a j') +
        (F a i0 + F a j') * (A a k' - A a (k' - g))) =
        (∑ a ∈ Finset.range L, (F a i0 + F a y) * (A a (j' + g) - A a j')) +
        ∑ a ∈ Finset.range L, (F a i0 + F a j) * (A a k' - A a (k' - g)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hFk' a (Finset.mem_range.1 ha), hFj' a (Finset.mem_range.1 ha)]
    rw [hsplit] at h1
    have hz : k' - g = z0 - (t + e) * g := by rw [hk', hj', hz0]; ring
    rw [← hz, hB']
    linear_combination h1
  have hstep : ∀ n : ℤ, B (z0 + n * g) = B (z0 + (n - 1) * g) := by
    intro n
    have h0 := hrel 0 (by norm_num) (-n)
    have h1 := hrel 1 (by norm_num) (-n)
    simp only [Nat.cast_zero, add_zero, Nat.cast_one] at h0 h1
    rw [show z0 - (-n) * g = z0 + n * g by ring] at h0
    rw [show z0 - (-n + 1) * g = z0 + (n - 1) * g by ring] at h1
    rw [h0, h1]
  have hconst : ∀ m : ℤ, B (z0 + m * g) = B z0 := by
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ n ih => rw [hstep ((n : ℤ) + 1), add_sub_cancel_right, ih]
    | pred n ih =>
      have := hstep (-(n : ℤ))
      rw [← ih, this]
  obtain ⟨N, hN⟩ := hgp
  have hNpos : 0 < N := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hN; omega
  have hNg : (N : ℤ) * g = p := by rw [hN]; push_cast; ring
  have hsumZ : ∑ t ∈ Finset.range N, B (z0 + (t : ℤ) * g) = 0 := by
    simp only [hB]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← Finset.mul_sum]
    have := Finset.sum_range_sub (fun t : ℕ => A a (z0 + (t : ℤ) * g)) N
    simp only [Nat.cast_zero, zero_mul, add_zero] at this
    have e : ∀ t : ℕ, A a (z0 + (t : ℤ) * g + g) - A a (z0 + (t : ℤ) * g) =
        A a (z0 + ((t + 1 : ℕ) : ℤ) * g) - A a (z0 + (t : ℤ) * g) := fun t => by
      congr 2; push_cast; ring
    simp only [e, this]
    rw [hNg, hA, sub_self, mul_zero]
  have hB0 : B z0 = 0 := by
    have : ∑ t ∈ Finset.range N, B (z0 + (t : ℤ) * g) = (N : K) * B z0 := by
      have h3 : ∑ t ∈ Finset.range N, B (z0 + (t : ℤ) * g) = ∑ t ∈ Finset.range N, B z0 :=
        Finset.sum_congr rfl fun t _ => hconst _
      rw [h3]; simp
    rw [this] at hsumZ
    exact (mul_eq_zero.1 hsumZ).resolve_left (Nat.cast_ne_zero.2 hNpos.ne')
  -- `y` lies in the class of `z0`
  have hyz : y ≡ z0 [ZMOD g] := by
    have h6 := Int.modEq_iff_dvd.1 hs
    refine Int.modEq_iff_dvd.2 ?_
    have : z0 - y = (s - (i0 + j + y)) - g := by rw [hz0]; ring
    rw [this]; exact dvd_sub h6 (dvd_refl _)
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.1 hyz.symm
  have hy' : y = z0 + m * g := by linarith
  have := hconst m
  rw [← hy'] at this
  simp only [hB] at this hB0 ⊢
  rw [this]; exact hB0

end SkewRestorationClock.Joint
