/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Joint/Lift.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Joint.PairAlg
import SkewRestorationClock.Domino.SignedStep1

/-!
# `lem:joint-transfer`: lift independence at private triples, the unknown in the partner role

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`): "Subtract at two consecutive low lifts of `i`, keeping `k` fixed and
changing `j` by `-g`.  As the fixed lift of `k` varies, the increment of the combination at `j` is
constant, hence zero by summing around the cycle."

The red lists `F a` are `g`-periodic at the private arguments (`Good`) and the unknown lists `A a`
are `p`-periodic.  If the three-term identity
`∑_a {F_a(i)(A_a(j) + A_a(k)) + F_a(j)(A_a(i) + A_a(k)) + F_a(k)(A_a(i) + A_a(j))} = 0` holds at all
private triples `i + j + k ≡ s (mod p)` one of whose members has a low representative (`≤ Λ`, with
`2g - 1 ≤ Λ`), then the combination at a private slot does not depend on the lift of that slot:
`∑_a (F_a(j) + F_a(k))(A_a(i + g) - A_a(i)) = 0` for private `i, j, k` with `i + j + k ≡ s (mod g)`
(`lift_indep_private`).  The analogue with the unknown in the pulse role is `Proper.lift_const`.

Sorry-free.  The statement concerns private triples only: for a gridded partner class the identity
carries the remainder terms of `eq:joint-increment` and is not covered.
-/

namespace SkewRestorationClock.Joint

variable {K : Type*} [Field K]

theorem lift_indep_private [CharZero K] {p g : ℕ} (hp : 0 < p) (hg : 0 < g) (hgp : g ∣ p) {Λ s : ℤ}
    (hΛ : 2 * (g : ℤ) - 1 ≤ Λ) {L : ℕ} {F A : ℕ → ℤ → K} {Good : ℤ → Prop}
    (hGood : ∀ y, Good (y + g) ↔ Good y) (hF : ∀ a, a < L → ∀ y, Good y → F a (y + g) = F a y)
    (hA : ∀ a y, A a (y + p) = A a y)
    (hid : ∀ i j k : ℤ, i + j + k ≡ s [ZMOD p] → Good i → Good j → Good k →
      (∃ k', k ≡ k' [ZMOD p] ∧ 0 ≤ k' ∧ k' ≤ Λ) →
      ∑ a ∈ Finset.range L, (F a i * (A a j + A a k) + F a j * (A a i + A a k) +
        F a k * (A a i + A a j)) = 0)
    {i j k : ℤ} (hs : i + j + k ≡ s [ZMOD g]) (hi : Good i) (hj : Good j) (hk : Good k) :
    ∑ a ∈ Finset.range L, (F a j + F a k) * (A a (i + g) - A a i) = 0 := by
  have hgZ : (0 : ℤ) < g := by exact_mod_cast hg
  -- class predicate and periods along multiples of `g`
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
  -- the low representative of the class of `k`
  set k0 : ℤ := k % (g : ℤ) with hk0
  have hkk : k0 + (k / (g : ℤ)) * g = k := by
    have := Int.emod_add_mul_ediv k g
    rw [hk0]; linarith
  have hk0nn : 0 ≤ k0 := Int.emod_nonneg _ hgZ.ne'
  have hk0lt : k0 < g := Int.emod_lt_of_pos _ hgZ
  have hGk0 : Good k0 := by rw [← hGm k0 (k / (g : ℤ)), hkk]; exact hk
  have hFk : ∀ a, a < L → F a k = F a k0 := fun a ha => by
    rw [← hkk, hFm a ha k0 hGk0]
  have hKe : ∀ e : ℕ, Good (k0 + e * g) ∧ ∀ a, a < L → F a (k0 + e * g) = F a k := by
    intro e
    refine ⟨(hGm k0 e).2 hGk0, fun a ha => ?_⟩
    rw [hFm a ha k0 hGk0 e, hFk a ha]
  have hlow : ∀ e : ℕ, e ≤ 1 → ∃ k', k0 + e * g ≡ k' [ZMOD p] ∧ 0 ≤ k' ∧ k' ≤ Λ := by
    intro e he
    refine ⟨k0 + e * g, Int.ModEq.refl _, by positivity, ?_⟩
    have : (e : ℤ) ≤ 1 := by exact_mod_cast he
    nlinarith
  have hpg : ((g : ℤ)) ∣ p := by exact_mod_cast hgp
  have hmodg : ∀ {x y : ℤ}, x ≡ y [ZMOD p] → x ≡ y [ZMOD g] := fun h => h.of_dvd hpg
  -- coefficients
  set c : ℕ → K := fun a => F a i + F a k with hc
  set d : ℕ → K := fun a => F a j + F a k with hd
  set B : ℤ → K := fun z => ∑ a ∈ Finset.range L, c a * (A a (z + g) - A a z) with hB
  set Aa : ℤ → K := fun i' => ∑ a ∈ Finset.range L, d a * (A a (i' + g) - A a i') with hAa
  -- the identity at two consecutive pulses
  have J1 : ∀ (e : ℕ), e ≤ 1 → ∀ (t : ℤ),
      Aa (i + t * g) = B (s - i - k0 - (t + e) * g - g) := by
    intro e he t
    set i' : ℤ := i + t * g with hi'
    set y' : ℤ := s - i' - (k0 + e * g) with hy'
    have hGi' : Good i' := (hGm i t).2 hi
    have hjy : y' ≡ j [ZMOD g] := by
      have h1 : k0 ≡ k [ZMOD g] := by
        refine Int.modEq_iff_dvd.2 ⟨k / (g : ℤ), ?_⟩
        linarith
      have h2 : i' ≡ i [ZMOD g] := Int.modEq_iff_dvd.2 ⟨-t, by rw [hi']; ring⟩
      have h3 : ((e : ℤ) * g) ≡ 0 [ZMOD g] := Int.modEq_zero_iff_dvd.2 (dvd_mul_left _ _)
      have h4 : y' ≡ s - i - k [ZMOD g] := by
        rw [hy']
        have := (((Int.ModEq.refl s).sub h2).sub (h1.add h3))
        simpa using this
      have h5 : s - i - k ≡ j [ZMOD g] := by
        refine Int.modEq_iff_dvd.2 ?_
        have h6 := Int.modEq_iff_dvd.1 hs
        have h7 : j - (s - i - k) = -(s - (i + j + k)) := by ring
        rw [h7]; exact dvd_neg.2 h6
      exact h4.trans h5
    obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.1 hjy.symm
    have hy'j : y' = j + m * g := by linarith
    have hGy' : Good y' := by rw [hy'j]; exact (hGm j m).2 hj
    have hFy' : ∀ a, a < L → F a y' = F a j := fun a ha => by rw [hy'j]; exact hFm a ha j hj m
    have hGyg : Good (y' - g) := by rw [← hGood (y' - g), sub_add_cancel]; exact hGy'
    have hFyg : ∀ a, a < L → F a (y' - g) = F a y' := fun a ha => by
      have := hF a ha (y' - g) hGyg
      rw [sub_add_cancel] at this; exact this.symm
    have hsum : i' + y' + (k0 + e * g) = s := by rw [hy']; ring
    have hsum' : (i' + g) + (y' - g) + (k0 + e * g) = s := by rw [← hsum]; ring
    have h1 := hid i' y' (k0 + e * g) (by rw [hsum]) hGi' hGy' (hKe e).1 (hlow e he)
    have h2 := hid (i' + g) (y' - g) (k0 + e * g) (by rw [hsum'])
      ((hGood i').2 hGi') hGyg (hKe e).1 (hlow e he)
    have hcomb : ∑ a ∈ Finset.range L, (c a * (A a (y' - g) - A a y') +
        d a * (A a (i' + g) - A a i')) = 0 := by
      have e1 : ∑ a ∈ Finset.range L, (F a (i' + g) * (A a (y' - g) + A a (k0 + e * g)) +
          F a (y' - g) * (A a (i' + g) + A a (k0 + e * g)) +
          F a (k0 + e * g) * (A a (i' + g) + A a (y' - g))) -
          ∑ a ∈ Finset.range L, (F a i' * (A a y' + A a (k0 + e * g)) +
          F a y' * (A a i' + A a (k0 + e * g)) +
          F a (k0 + e * g) * (A a i' + A a y')) = 0 := by rw [h1, h2, sub_self]
      rw [← Finset.sum_sub_distrib] at e1
      rw [← e1]
      refine Finset.sum_congr rfl fun a ha' => ?_
      have ha := Finset.mem_range.1 ha'
      have fi : F a i' = F a i := hFm a ha i hi t
      have f1 : F a (i' + g) = F a i := by rw [hF a ha i' hGi', fi]
      have f2 : F a (y' - g) = F a j := by rw [hFyg a ha, hFy' a ha]
      have f3 : F a y' = F a j := hFy' a ha
      have f4 : F a (k0 + e * g) = F a k := (hKe e).2 a ha
      simp only [hc, hd, f1, f2, f3, f4, fi]
      ring
    have hB' : B (y' - g) = - ∑ a ∈ Finset.range L, c a * (A a (y' - g) - A a y') := by
      simp only [hB, sub_add_cancel, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    have : Aa i' = B (y' - g) := by
      rw [hB']
      simp only [hAa]
      rw [Finset.sum_add_distrib] at hcomb
      linear_combination hcomb
    rw [this, hy', hi']
    congr 1; ring
  -- `B` is constant along the class
  set z0 : ℤ := s - i - k0 with hz0
  set Z : ℤ → K := fun m => B (z0 + m * g) with hZ
  have hstep : ∀ n : ℤ, Z n = Z (n - 1) := by
    intro n
    have h0 := J1 0 (by norm_num) (-(n + 1))
    have h1 := J1 1 (by norm_num) (-(n + 1))
    have e0 : s - i - k0 - (-(n + 1) + ((0 : ℕ) : ℤ)) * g - g = z0 + n * g := by
      rw [hz0]; push_cast; ring
    have e1 : s - i - k0 - (-(n + 1) + ((1 : ℕ) : ℤ)) * g - g = z0 + (n - 1) * g := by
      rw [hz0]; push_cast; ring
    rw [e0] at h0
    rw [e1] at h1
    simp only [hZ]
    rw [← h0, ← h1]
  have hconst : ∀ m : ℤ, Z m = Z 0 := by
    intro m
    induction m using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [hstep ((n : ℤ) + 1), add_sub_cancel_right, ih]
    | pred n ih => rw [← ih, hstep (-(n : ℤ))]
  obtain ⟨N, hN⟩ := hgp
  have hNpos : 0 < N := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hN; omega
  have hNg : (N : ℤ) * g = p := by rw [hN]; push_cast; ring
  have hsumZ : ∑ t ∈ Finset.range N, Z (t : ℤ) = 0 := by
    simp only [hZ, hB]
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
  have hZ0 : Z 0 = 0 := by
    have : ∑ t ∈ Finset.range N, Z (t : ℤ) = (N : K) * Z 0 := by
      have h3 : ∑ t ∈ Finset.range N, Z (t : ℤ) = ∑ t ∈ Finset.range N, Z 0 :=
        Finset.sum_congr rfl fun t _ => hconst _
      rw [h3]; simp
    rw [this] at hsumZ
    exact (mul_eq_zero.1 hsumZ).resolve_left (Nat.cast_ne_zero.2 hNpos.ne')
  have hfin := J1 0 (by norm_num) 0
  have e : s - i - k0 - ((0 : ℤ) + ((0 : ℕ) : ℤ)) * g - g = z0 + (-1) * g := by
    rw [hz0]; push_cast; ring
  rw [e] at hfin
  have hAai : Aa i = 0 := by
    have := hfin
    rw [zero_mul, add_zero] at this
    rw [← add_zero i]
    simp only [zero_mul, add_zero] at this ⊢
    rw [this]
    have h2 := hconst (-1)
    simp only [hZ] at h2 hZ0
    rw [h2]; simpa using hZ0
  simpa [hAa, hd] using hAai

end SkewRestorationClock.Joint
