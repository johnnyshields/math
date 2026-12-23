/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonFourier.Setting

/-!
# The spectral hypotheses of the conductor lemma

Formalizes `shields-2026-skew-ribbon-fourier.tex`, sections `sec:marked-gaps`
(`prop:spectral-support`) and `sec:frequencies` (`lem:energy`, `eq:scalar`, `eq:energy`).

For odd integer functions on `ℤ/N`, the sine amplitude `sineAmp` is the imaginary part of the
discrete Fourier transform `itr`, up to the factor `N ^ (-1/2)`.  The module proves its inversion
formula and oddness, and the supports of the amplitudes of a pair `a, b` with `SpectralData`:
disjoint (the polarized correlation is `2 N A_u B_u` after the transform), unions of packets
(a coefficient polynomial vanishing at one primitive root vanishes at all, through the cyclotomic
minimal polynomial), closed under sums across the two functions, and constant along edges of the
other support (`energy_closure`, the sum of squares `eq:energy`, applied to the scalar identity
`eq:scalar`).  `spectral_hyp` assembles these into `ConductorHyp`.  `exampleA`, `exampleB` give a
pair with `SpectralData` and `a ≠ 0`, `b ≠ 0`, so the hypotheses are met.  Sorry-free.
-/

namespace SkewRibbonFourier

open Finset SkewRibbonCoarsenings

section Energy

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The sum of squares behind `lem:energy` (`eq:energy`): for real odd `A, B` on a finite abelian
group with `A x * B x = 0` and the scalar identity `eq:scalar` in transformed form, the supports
are closed under sums across the two functions, and each amplitude is constant along edges of the
other support. -/
theorem energy_closure (A B : G → ℝ) (hA : ∀ x, A (-x) = -A x) (hB : ∀ x, B (-x) = -B x)
    (hdisj : ∀ x, A x * B x = 0)
    (hs : (∑ u, A u ^ 2) * (∑ v, B v ^ 2) =
      ∑ v, B v ^ 2 * ∑ u, A u * A (u + v) + ∑ u, A u ^ 2 * ∑ v, B v * B (v + u)) :
    (∀ u v, A u ≠ 0 → B v ≠ 0 → (A (u + v) ≠ 0 ∨ B (u + v) ≠ 0)) ∧
    (∀ u u' v, A u ≠ 0 → A u' ≠ 0 → B v ≠ 0 → u' = u + v → A u = A u') ∧
    (∀ v v' u, B v ≠ 0 → B v' ≠ 0 → A u ≠ 0 → v' = v + u → B v = B v') := by
  classical
  have hA2 : ∀ x, A (-x) ^ 2 = A x ^ 2 := fun x => by rw [hA]; ring
  have hB2 : ∀ x, B (-x) ^ 2 = B x ^ 2 := fun x => by rw [hB]; ring
  let ZA : G → ℝ := fun w => if A w = 0 then 1 else 0
  let ZB : G → ℝ := fun w => if B w = 0 then 1 else 0
  let N1 : G × G → ℝ := fun p =>
    if A p.1 ≠ 0 ∧ A (p.1 + p.2) ≠ 0 then B p.2 ^ 2 * (A p.1 - A (p.1 + p.2)) ^ 2 / 2 else 0
  let N3 : G × G → ℝ := fun p =>
    if B p.2 ≠ 0 ∧ B (p.2 + p.1) ≠ 0 then A p.1 ^ 2 * (B p.2 - B (p.2 + p.1)) ^ 2 / 2 else 0
  let M : G × G → ℝ := fun p => A p.1 ^ 2 * B p.2 ^ 2 * (ZA (p.1 + p.2) * ZB (p.1 + p.2))
  let R1 : G × G → ℝ := fun p => B p.2 ^ 2 * A (p.1 + p.2) ^ 2 * ZA p.1 / 2
  let R1' : G × G → ℝ := fun p => B p.2 ^ 2 * A p.1 ^ 2 * ZA (p.1 + p.2) / 2
  let R3 : G × G → ℝ := fun p => A p.1 ^ 2 * B (p.2 + p.1) ^ 2 * ZB p.2 / 2
  let R3' : G × G → ℝ := fun p => A p.1 ^ 2 * B p.2 ^ 2 * ZB (p.1 + p.2) / 2
  -- the two completed squares, summed over all pairs
  have hQ1 : ∀ v, ∑ u, (A u - A (u + v)) ^ 2 = 2 * ∑ u, A u ^ 2 - 2 * ∑ u, A u * A (u + v) := by
    intro v
    have hsh : ∑ u, A (u + v) ^ 2 = ∑ u, A u ^ 2 :=
      Fintype.sum_equiv (Equiv.addRight v) _ _ (fun u => rfl)
    have : ∀ u, (A u - A (u + v)) ^ 2 = A u ^ 2 + A (u + v) ^ 2 - 2 * (A u * A (u + v)) :=
      fun u => by ring
    simp only [this, sum_sub_distrib, sum_add_distrib, hsh, ← mul_sum]
    ring
  have hQ3 : ∀ u, ∑ v, (B v - B (v + u)) ^ 2 = 2 * ∑ v, B v ^ 2 - 2 * ∑ v, B v * B (v + u) := by
    intro u
    have hsh : ∑ v, B (v + u) ^ 2 = ∑ v, B v ^ 2 :=
      Fintype.sum_equiv (Equiv.addRight u) _ _ (fun u => rfl)
    have : ∀ v, (B v - B (v + u)) ^ 2 = B v ^ 2 + B (v + u) ^ 2 - 2 * (B v * B (v + u)) :=
      fun v => by ring
    simp only [this, sum_sub_distrib, sum_add_distrib, hsh, ← mul_sum]
    ring
  have hall : ∑ p : G × G, (B p.2 ^ 2 * (A p.1 - A (p.1 + p.2)) ^ 2 / 2 +
      A p.1 ^ 2 * (B p.2 - B (p.2 + p.1)) ^ 2 / 2) = ∑ p : G × G, A p.1 ^ 2 * B p.2 ^ 2 := by
    rw [sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only
    rw [sum_comm (f := fun x y => B y ^ 2 * (A x - A (x + y)) ^ 2 / 2)]
    have h1 : ∀ v, ∑ u, B v ^ 2 * (A u - A (u + v)) ^ 2 / 2 =
        B v ^ 2 * ∑ u, A u ^ 2 - B v ^ 2 * ∑ u, A u * A (u + v) := by
      intro v
      rw [← sum_div, ← mul_sum, hQ1]; ring
    have h3 : ∀ u, ∑ v, A u ^ 2 * (B v - B (v + u)) ^ 2 / 2 =
        A u ^ 2 * ∑ v, B v ^ 2 - A u ^ 2 * ∑ v, B v * B (v + u) := by
      intro u
      rw [← sum_div, ← mul_sum, hQ3]; ring
    simp only [h1, h3, sum_sub_distrib, ← sum_mul, ← mul_sum]
    rw [mul_comm (∑ i, B i ^ 2)]
    linarith
  -- pointwise decomposition of the two squares
  have hp1 : ∀ p : G × G, B p.2 ^ 2 * (A p.1 - A (p.1 + p.2)) ^ 2 / 2 = N1 p + R1' p + R1 p := by
    intro p
    by_cases h1 : A p.1 = 0 <;> by_cases h2 : A (p.1 + p.2) = 0 <;>
      simp [N1, R1, R1', ZA, h1, h2]
  have hp3 : ∀ p : G × G, A p.1 ^ 2 * (B p.2 - B (p.2 + p.1)) ^ 2 / 2 = N3 p + R3' p + R3 p := by
    intro p
    by_cases h1 : B p.2 = 0 <;> by_cases h2 : B (p.2 + p.1) = 0 <;>
      simp [N3, R3, R3', ZB, h1, h2, add_comm p.1 p.2]
  let σ : G × G ≃ G × G := ⟨fun p => (p.1 + p.2, -p.2), fun p => (p.1 + p.2, -p.2),
    fun p => by simp, fun p => by simp⟩
  let τ : G × G ≃ G × G := ⟨fun p => (-p.1, p.1 + p.2), fun p => (-p.1, p.1 + p.2),
    fun p => by simp, fun p => by simp⟩
  have hR1 : ∑ p, R1 p = ∑ p, R1' p := by
    rw [← Equiv.sum_comp σ R1]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    simp only [R1, R1', σ, Equiv.coe_fn_mk, add_neg_cancel_right, hB2]
  have hR3 : ∑ p, R3 p = ∑ p, R3' p := by
    rw [← Equiv.sum_comp τ R3]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    simp only [R3, R3', τ, Equiv.coe_fn_mk, hA2]
    rw [show p.1 + p.2 + -p.1 = p.2 by abel]
  have hpm : ∀ p : G × G, 2 * R1' p + 2 * R3' p = A p.1 ^ 2 * B p.2 ^ 2 + M p := by
    intro p
    have h0 := hdisj (p.1 + p.2)
    by_cases hA' : A (p.1 + p.2) = 0
    · by_cases hB' : B (p.1 + p.2) = 0
      · simp only [R1', R3', M, ZA, ZB, hA', hB', ite_true]; ring
      · simp only [R1', R3', M, ZA, ZB, hA', hB', ite_true, ite_false]; ring
    · by_cases hB' : B (p.1 + p.2) = 0
      · simp only [R1', R3', M, ZA, ZB, hA', hB', ite_true, ite_false]; ring
      · exact absurd h0 (mul_ne_zero hA' hB')
  have s1 : ∑ p : G × G, (2 * R1' p + 2 * R3' p) = ∑ p : G × G, (A p.1 ^ 2 * B p.2 ^ 2 + M p) :=
    Finset.sum_congr rfl (fun p _ => hpm p)
  simp only [sum_add_distrib, ← mul_sum] at s1
  simp only [hp1, hp3, sum_add_distrib] at hall
  have hsum : ∑ p, (N1 p + N3 p + M p) = 0 := by
    simp only [sum_add_distrib]
    linarith
  have hN1 : ∀ p, 0 ≤ N1 p := fun p => by
    simp only [N1]; split_ifs <;> positivity
  have hN3 : ∀ p, 0 ≤ N3 p := fun p => by
    simp only [N3]; split_ifs <;> positivity
  have hM : ∀ p, 0 ≤ M p := fun p => by
    simp only [M, ZA, ZB]; split_ifs <;> positivity
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun p _ => add_nonneg (add_nonneg (hN1 p) (hN3 p)) (hM p))).1 hsum
  have hz1 : ∀ p, N1 p = 0 := fun p => by
    have := hz p (mem_univ _); linarith [hN1 p, hN3 p, hM p]
  have hz3 : ∀ p, N3 p = 0 := fun p => by
    have := hz p (mem_univ _); linarith [hN1 p, hN3 p, hM p]
  have hzM : ∀ p, M p = 0 := fun p => by
    have := hz p (mem_univ _); linarith [hN1 p, hN3 p, hM p]
  refine ⟨?_, ?_, ?_⟩
  · intro u v hu hv
    by_contra hcon
    push Not at hcon
    have := hzM (u, v)
    simp [M, ZA, ZB, hcon.1, hcon.2, hu, hv] at this
  · intro u u' v hu hu' hv h
    subst h
    have := hz1 (u, v)
    simp only [ne_eq, hu, not_false_eq_true, hu', and_self, ↓reduceIte, div_eq_zero_iff,
      mul_eq_zero, OfNat.ofNat_ne_zero, pow_eq_zero_iff, hv, false_or, or_false, N1] at this
    exact sub_eq_zero.1 this
  · intro v v' u hv hv' hu h
    subst h
    have := hz3 (u, v)
    simp only [ne_eq, hv, not_false_eq_true, hv', and_self, ↓reduceIte, div_eq_zero_iff,
      mul_eq_zero, OfNat.ofNat_ne_zero, pow_eq_zero_iff, hu, false_or, or_false, N3] at this
    exact sub_eq_zero.1 this

end Energy

section Transform

open ZMod

variable {N : ℕ} [NeZero N]

/-- The discrete Fourier transform on `ℤ/N` with kernel `e(j u)`, `e = ZMod.stdAddChar`. -/
noncomputable def ftr (f : ZMod N → ℂ) (u : ZMod N) : ℂ := ∑ j, f j * stdAddChar (j * u)

/-- Orthogonality of the standard additive character of `ℤ/N`. -/
theorem sum_stdAddChar_mul (x : ZMod N) :
    ∑ u : ZMod N, (stdAddChar (x * u) : ℂ) = if x = 0 then (N : ℂ) else 0 := by
  have := AddChar.sum_mulShift (ψ := (stdAddChar : AddChar (ZMod N) ℂ)) x
    (isPrimitive_stdAddChar N)
  simpa [mul_comm, ZMod.card] using this

/-- Fourier inversion for `ftr`. -/
theorem ftr_inversion (f : ZMod N → ℂ) (j : ZMod N) :
    ∑ u, ftr f u * stdAddChar (-(j * u)) = N * f j := by
  unfold ftr
  simp only [sum_mul]
  rw [sum_comm]
  have : ∀ k : ZMod N, ∑ u, f k * stdAddChar (k * u) * stdAddChar (-(j * u)) =
      f k * (if k - j = 0 then (N : ℂ) else 0) := by
    intro k
    rw [← sum_stdAddChar_mul (k - j), mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2; ring
  simp only [this]
  simp [sub_eq_zero, mul_comm]

/-- The transform of an integer-valued function. -/
noncomputable def itr (a : ZMod N → ℤ) : ZMod N → ℂ := ftr (fun j => ((a j : ℝ) : ℂ))

/-- The imaginary part of the kernel is the sine in the form used by `sineAmp`. -/
theorem im_stdAddChar_mul (j u : ZMod N) :
    (stdAddChar (j * u) : ℂ).im = Real.sin (2 * Real.pi * ((j.val * u.val : ℕ) : ℝ) / N) := by
  have h : j * u = ((j.val * u.val : ℕ) : ZMod N) := by push_cast; simp
  rw [h, stdAddChar_apply, toCircle_natCast]
  have : 2 * (Real.pi : ℂ) * Complex.I * ((j.val * u.val : ℕ) : ℂ) / N =
      ((2 * Real.pi * ((j.val * u.val : ℕ) : ℝ) / N : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_im]

/-- `sineAmp` is `N ^ (-1/2)` times the imaginary part of `itr`. -/
theorem sineAmp_eq (a : ZMod N → ℤ) (u : ZMod N) :
    sineAmp N a u = ((N : ℝ) ^ (-(1 : ℝ) / 2)) * (itr a u).im := by
  unfold sineAmp itr ftr
  rw [Complex.im_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [Complex.im_ofReal_mul, im_stdAddChar_mul]

/-- Reflecting the frequency conjugates the transform of a real function. -/
theorem itr_neg (a : ZMod N → ℤ) (u : ZMod N) : itr a (-u) = (starRingEnd ℂ) (itr a u) := by
  unfold itr ftr
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  change ((a j : ℝ) : ℂ) * stdAddChar (j * -u) =
    (starRingEnd ℂ) (((a j : ℝ) : ℂ) * stdAddChar (j * u))
  rw [_root_.map_mul (starRingEnd ℂ), Complex.conj_ofReal, ← AddChar.map_neg_eq_conj, mul_neg]

/-- The sine amplitude is odd in the frequency. -/
theorem sineAmp_odd (N : ℕ) [NeZero N] (a : ZMod N → ℤ) (u : ZMod N) :
    sineAmp N a (-u) = - sineAmp N a u := by
  rw [sineAmp_eq, sineAmp_eq, itr_neg, Complex.conj_im]; ring

/-- The imaginary part of `itr a`, a real multiple of the sine amplitude `sineAmp`. -/
noncomputable def sinTr (a : ZMod N → ℤ) (u : ZMod N) : ℝ := (itr a u).im

/-- `sineAmp_eq` in terms of `sinTr`. -/
theorem sineAmp_eq' (a : ZMod N → ℤ) (u : ZMod N) :
    sineAmp N a u = ((N : ℝ) ^ (-(1 : ℝ) / 2)) * sinTr a u := sineAmp_eq a u

/-- `sinTr` is odd in the frequency. -/
theorem sinTr_neg (a : ZMod N → ℤ) (u : ZMod N) : sinTr a (-u) = - sinTr a u := by
  simp only [sinTr, itr_neg, Complex.conj_im]

/-- The transform of an odd function is odd. -/
theorem itr_neg_of_odd {a : ZMod N → ℤ} (ha : IsOdd a) (u : ZMod N) :
    itr a (-u) = - itr a u := by
  unfold itr ftr
  rw [← Equiv.sum_comp (Equiv.neg (ZMod N)), ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [Equiv.neg_apply, ha j, Int.cast_neg, Complex.ofReal_neg, neg_mul, mul_neg, neg_neg]

/-- The transform of an odd function is purely imaginary. -/
theorem itr_eq_I_mul {a : ZMod N → ℤ} (ha : IsOdd a) (u : ZMod N) :
    itr a u = Complex.I * ((sinTr a u : ℝ) : ℂ) := by
  have h := itr_neg a u
  rw [itr_neg_of_odd ha] at h
  have hre := congrArg Complex.re h
  simp only [Complex.neg_re, Complex.conj_re] at hre
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_zero]
    linarith
  · simp [sinTr]

/-- Convolution theorem for `ftr`, from Fourier inversion. -/
theorem ftr_mul (f g : ZMod N → ℂ) (w : ZMod N) :
    (N : ℂ) * ftr (fun j => f j * g j) w = ∑ u, ftr f u * ftr g (w - u) := by
  calc (N : ℂ) * ftr (fun j => f j * g j) w
      = ∑ j, ((N : ℂ) * f j) * (g j * stdAddChar (j * w)) := by
        unfold ftr; rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    _ = ∑ j, (∑ u, ftr f u * stdAddChar (-(j * u))) * (g j * stdAddChar (j * w)) := by
        refine sum_congr rfl fun j _ => ?_
        rw [ftr_inversion]
    _ = ∑ j, ∑ u, ftr f u * (g j * stdAddChar (j * (w - u))) := by
        refine sum_congr rfl fun j _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun u _ => ?_
        have : stdAddChar (j * (w - u)) = stdAddChar (-(j * u)) * stdAddChar (j * w) := by
          rw [← AddChar.map_add_eq_mul]; ring_nf
        rw [this]; ring
    _ = ∑ u, ftr f u * ftr g (w - u) := by
        rw [sum_comm]
        refine sum_congr rfl fun u _ => ?_
        unfold ftr
        rw [mul_sum]

/-- Transform of the autocorrelation, from Fourier inversion. -/
theorem ftr_autocorr (f : ZMod N → ℂ) (x : ZMod N) :
    (N : ℂ) * ∑ y, f y * f (y + x) = ∑ v, ftr f v * ftr f (-v) * stdAddChar (-(x * v)) := by
  calc (N : ℂ) * ∑ y, f y * f (y + x)
      = ∑ y, f y * ((N : ℂ) * f (y + x)) := by
        rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
    _ = ∑ y, f y * ∑ v, ftr f v * stdAddChar (-((y + x) * v)) := by
        refine sum_congr rfl fun y _ => ?_
        rw [ftr_inversion]
    _ = ∑ y, ∑ v, ftr f v * stdAddChar (-(x * v)) * (f y * stdAddChar (y * (-v))) := by
        refine sum_congr rfl fun y _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun v _ => ?_
        have : stdAddChar (-((y + x) * v)) = stdAddChar (-(x * v)) * stdAddChar (y * (-v)) := by
          rw [← AddChar.map_add_eq_mul]; congr 1; ring
        rw [this]; ring
    _ = ∑ v, ftr f v * ftr f (-v) * stdAddChar (-(x * v)) := by
        rw [sum_comm]
        refine sum_congr rfl fun v _ => ?_
        rw [← mul_sum]
        change _ = ftr f v * (∑ y, f y * stdAddChar (y * -v)) * _
        ring

/-- Product of the transforms of two odd functions. -/
theorem itr_mul_itr {a b : ZMod N → ℤ} (ha : IsOdd a) (hb : IsOdd b) (u w : ZMod N) :
    itr a u * itr b w = - ((sinTr a u * sinTr b w : ℝ) : ℂ) := by
  rw [itr_eq_I_mul ha u, itr_eq_I_mul hb w]
  push_cast
  linear_combination (((sinTr a u : ℝ) : ℂ) * ((sinTr b w : ℝ) : ℂ)) * Complex.I_sq

/-- Parseval for an odd integer function. -/
theorem norm_sq_eq {a : ZMod N → ℤ} (ha : IsOdd a) :
    (N : ℝ) * ∑ j, (a j : ℝ) ^ 2 = ∑ u, sinTr a u ^ 2 := by
  apply Complex.ofReal_injective
  have h := ftr_mul (N := N) (fun j => ((a j : ℝ) : ℂ)) (fun j => ((a j : ℝ) : ℂ)) 0
  have h0 : ftr (fun j : ZMod N => ((a j : ℝ) : ℂ) * ((a j : ℝ) : ℂ)) 0 =
      ∑ j, ((a j : ℝ) : ℂ) ^ 2 := by simp [ftr, sq]
  have h1 : ∀ u, ftr (fun j : ZMod N => ((a j : ℝ) : ℂ)) u *
      ftr (fun j : ZMod N => ((a j : ℝ) : ℂ)) (0 - u) = ((sinTr a u ^ 2 : ℝ) : ℂ) := by
    intro u
    rw [zero_sub]
    change itr a u * itr a (-u) = _
    rw [itr_neg_of_odd ha, mul_neg, itr_mul_itr ha ha]
    push_cast; ring
  rw [h0] at h
  simp only [h1] at h
  push_cast at h ⊢
  exact h

/-- The weighted autocorrelation of one odd function against the squares of another, in terms of
the sine transforms. -/
theorem cross_term {a b : ZMod N → ℤ} (ha : IsOdd a) (hb : IsOdd b) :
    (N : ℝ) ^ 2 * ∑ x, (a x : ℝ) ^ 2 * ∑ y, (b y : ℝ) * b (y + x) =
      ∑ v, sinTr b v ^ 2 * ∑ u, sinTr a u * sinTr a (u + v) := by
  apply Complex.ofReal_injective
  let F : ZMod N → ℂ := fun j => ((a j : ℝ) : ℂ)
  let G : ZMod N → ℂ := fun j => ((b j : ℝ) : ℂ)
  have h1 : ∀ x, (N : ℂ) * ∑ y, G y * G (y + x) =
      ∑ v, ((sinTr b v ^ 2 : ℝ) : ℂ) * stdAddChar (-(x * v)) := by
    intro x
    rw [ftr_autocorr]
    refine sum_congr rfl fun v _ => ?_
    change itr b v * itr b (-v) * _ = _
    rw [itr_neg_of_odd hb, mul_neg, itr_mul_itr hb hb]
    push_cast; ring
  have h2 : ∀ v, (N : ℂ) * ftr (fun j => F j * F j) (-v) =
      ∑ u, ((sinTr a u * sinTr a (u + v) : ℝ) : ℂ) := by
    intro v
    rw [ftr_mul]
    refine sum_congr rfl fun u _ => ?_
    change itr a u * itr a (-v - u) = _
    rw [itr_mul_itr ha ha, show -v - u = -(u + v) by ring, sinTr_neg]
    push_cast; ring
  have key : (N : ℂ) ^ 2 * ∑ x, F x ^ 2 * ∑ y, G y * G (y + x) =
      ∑ v, ((sinTr b v ^ 2 : ℝ) : ℂ) * ∑ u, ((sinTr a u * sinTr a (u + v) : ℝ) : ℂ) := by
    calc (N : ℂ) ^ 2 * ∑ x, F x ^ 2 * ∑ y, G y * G (y + x)
        = (N : ℂ) * ∑ x, F x ^ 2 * ((N : ℂ) * ∑ y, G y * G (y + x)) := by
          rw [mul_sum, mul_sum]
          exact sum_congr rfl fun x _ => by ring
      _ = (N : ℂ) * ∑ x, F x ^ 2 * ∑ v, ((sinTr b v ^ 2 : ℝ) : ℂ) * stdAddChar (-(x * v)) := by
          simp only [h1]
      _ = ∑ v, ((sinTr b v ^ 2 : ℝ) : ℂ) * ((N : ℂ) * ftr (fun j => F j * F j) (-v)) := by
          simp only [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun v _ => ?_
          unfold ftr
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun x _ => ?_
          rw [show x * -v = -(x * v) by ring]
          ring
      _ = ∑ v, ((sinTr b v ^ 2 : ℝ) : ℂ) * ∑ u, ((sinTr a u * sinTr a (u + v) : ℝ) : ℂ) := by
          simp only [h2]
  push_cast at key ⊢
  exact key

/-- Fourier inversion for the sine transform of an odd integer function, in unnormalized form. -/
theorem sine_inversion_aux {a : ZMod N → ℤ} (ha : IsOdd a) (j : ZMod N) :
    (N : ℝ) * (a j : ℝ) =
      ∑ u, sinTr a u * Real.sin (2 * Real.pi * ((j.val * u.val : ℕ) : ℝ) / N) := by
  have h := ftr_inversion (fun i => ((a i : ℝ) : ℂ)) j
  have h2 := congrArg Complex.re h
  rw [Complex.re_sum] at h2
  have h3 : ∀ u, (ftr (fun i : ZMod N => ((a i : ℝ) : ℂ)) u * stdAddChar (-(j * u))).re =
      sinTr a u * Real.sin (2 * Real.pi * ((j.val * u.val : ℕ) : ℝ) / N) := by
    intro u
    change (itr a u * stdAddChar (-(j * u))).re = _
    rw [AddChar.map_neg_eq_conj, itr_eq_I_mul ha u, ← im_stdAddChar_mul]
    simp [Complex.mul_re, Complex.mul_im]
  simp only [h3] at h2
  have h4 : ((N : ℂ) * ((a j : ℝ) : ℂ)).re = (N : ℝ) * (a j : ℝ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [h4] at h2
  exact h2.symm

/-- The square of the normalizing factor `N ^ (-1/2)`. -/
theorem sqrt_inv_mul_self (N : ℕ) [NeZero N] :
    ((N : ℝ) ^ (-(1 : ℝ) / 2)) * ((N : ℝ) ^ (-(1 : ℝ) / 2)) = (N : ℝ)⁻¹ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [← Real.rpow_add hN]
  norm_num [Real.rpow_neg_one]

/-- The inversion formula for the sine amplitude of an odd integer function. -/
theorem sineAmp_inversion (N : ℕ) [NeZero N] (a : ZMod N → ℤ) (ha : IsOdd a) (j : ZMod N) :
    (a j : ℝ) = (N : ℝ) ^ (-(1 : ℝ) / 2) * ∑ u : ZMod N, sineAmp N a u *
      Real.sin (2 * Real.pi * ((j.val * u.val : ℕ) : ℝ) / N) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h := sine_inversion_aux ha j
  have h2 : ∑ u, sineAmp N a u * Real.sin (2 * Real.pi * ((j.val * u.val : ℕ) : ℝ) / N) =
      (N : ℝ) ^ (-(1 : ℝ) / 2) * ∑ u, sinTr a u *
        Real.sin (2 * Real.pi * ((j.val * u.val : ℕ) : ℝ) / N) := by
    rw [mul_sum]
    exact sum_congr rfl fun u _ => by rw [sineAmp_eq']; ring
  rw [h2, ← mul_assoc, sqrt_inv_mul_self, ← h]
  field_simp

/-- A nonzero odd function has a nonzero sine amplitude. -/
theorem sineAmp_ne_zero_of_ne_zero (N : ℕ) [NeZero N] (a : ZMod N → ℤ) (ha : IsOdd a)
    (h : a ≠ 0) : ∃ u, sineAmp N a u ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply h
  funext j
  have := sineAmp_inversion N a ha j
  simp only [hcon, zero_mul, sum_const_zero, mul_zero] at this
  simpa using this

/-- Transform of a cross-correlation. -/
theorem ftr_corr (f g : ZMod N → ℂ) (u : ZMod N) :
    ∑ t, (∑ i, f i * g (i + t)) * stdAddChar (t * u) = ftr f (-u) * ftr g u := by
  have h1 : ∀ i, ∑ t, g (i + t) * stdAddChar (t * u) = stdAddChar (-(i * u)) * ftr g u := by
    intro i
    calc ∑ t, g (i + t) * stdAddChar (t * u)
        = ∑ t, (fun k => g k * stdAddChar ((k - i) * u)) (Equiv.addLeft i t) := by
          refine sum_congr rfl fun t _ => ?_
          simp
      _ = ∑ k, g k * stdAddChar ((k - i) * u) :=
          Equiv.sum_comp (Equiv.addLeft i) (fun k => g k * stdAddChar ((k - i) * u))
      _ = stdAddChar (-(i * u)) * ftr g u := by
          unfold ftr
          rw [mul_sum]
          refine sum_congr rfl fun k _ => ?_
          have : stdAddChar ((k - i) * u) = stdAddChar (-(i * u)) * stdAddChar (k * u) := by
            rw [← AddChar.map_add_eq_mul]; ring_nf
          rw [this]; ring
  calc ∑ t, (∑ i, f i * g (i + t)) * stdAddChar (t * u)
      = ∑ i, f i * ∑ t, g (i + t) * stdAddChar (t * u) := by
        simp only [sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun t _ => by ring
    _ = ftr f (-u) * ftr g u := by
        simp only [h1]
        unfold ftr
        rw [sum_mul]
        exact sum_congr rfl fun i _ => by rw [mul_neg]; ring

/-- The polarized correlation vanishes only if the sine transforms have disjoint supports. -/
theorem sinTr_mul_eq_zero {a b : ZMod N → ℤ} (ha : IsOdd a) (hb : IsOdd b)
    (hc : ∀ t : ZMod N, ∑ i, (a i * b (i + t) + b i * a (i + t)) = 0) (u : ZMod N) :
    sinTr a u * sinTr b u = 0 := by
  have h0 : ∑ t, (((∑ i, (a i * b (i + t) + b i * a (i + t)) : ℤ) : ℂ)) *
      stdAddChar (t * u) = 0 := by
    simp [hc]
  have h1 : ∑ t, (((∑ i, (a i * b (i + t) + b i * a (i + t)) : ℤ) : ℂ)) *
      stdAddChar (t * u) =
      ftr (fun j : ZMod N => ((a j : ℝ) : ℂ)) (-u) * ftr (fun j : ZMod N => ((b j : ℝ) : ℂ)) u +
      ftr (fun j : ZMod N => ((b j : ℝ) : ℂ)) (-u) * ftr (fun j : ZMod N => ((a j : ℝ) : ℂ)) u := by
    rw [← ftr_corr, ← ftr_corr, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    push_cast
    rw [← add_mul, ← sum_add_distrib]
  rw [h1] at h0
  have h2 : itr a (-u) * itr b u + itr b (-u) * itr a u =
      2 * ((sinTr a u * sinTr b u : ℝ) : ℂ) := by
    rw [itr_neg_of_odd ha, itr_neg_of_odd hb, neg_mul, neg_mul, itr_mul_itr ha hb,
      itr_mul_itr hb ha]
    push_cast; ring
  have h3 : 2 * ((sinTr a u * sinTr b u : ℝ) : ℂ) = 0 := by rw [← h2]; exact h0
  have h4 := Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left two_ne_zero)
  exact h4

/-- `eq:scalar`: multiply the functional equation for the three residues `x, y, -x-y` by
`a x * b y` and sum.  The autocorrelations use positive shifts, equivalently negative shifts
by translation of the summation index.  Once the functional equation is given, only pointwise
disjointness is needed. -/
theorem scalar_int {a b : ZMod N → ℤ} (hd : ∀ x, a x * b x = 0) (fe : FEq b a) :
    (∑ x, (a x : ℝ) ^ 2) * (∑ y, (b y : ℝ) ^ 2) =
      ∑ x, (a x : ℝ) ^ 2 * ∑ y, (b y : ℝ) * b (y + x) +
        ∑ y, (b y : ℝ) ^ 2 * ∑ x, (a x : ℝ) * a (x + y) := by
  have key : ∀ x y, (a x : ℝ) ^ 2 * (b y : ℝ) ^ 2 =
      (a x : ℝ) ^ 2 * ((b y : ℝ) * b (y + x)) + (b y : ℝ) ^ 2 * ((a x : ℝ) * a (x + y)) := by
    intro x y
    have h : (b x : ℝ) * a y + a x * b y = b (x + y) * (a x + a y) + a (x + y) * (b x + b y) := by
      exact_mod_cast fe x y
    have hx : (a x : ℝ) * b x = 0 := by exact_mod_cast hd x
    have hy : (a y : ℝ) * b y = 0 := by exact_mod_cast hd y
    rw [add_comm y x]
    linear_combination ((a x : ℝ) * b y) * h + ((b y : ℝ) * a (x + y) - a y * b y) * hx +
      ((a x : ℝ) * b (x + y)) * hy
  calc (∑ x, (a x : ℝ) ^ 2) * (∑ y, (b y : ℝ) ^ 2)
      = ∑ x, ∑ y, (a x : ℝ) ^ 2 * (b y : ℝ) ^ 2 := sum_mul_sum _ _ _ _
    _ = ∑ x, ∑ y, ((a x : ℝ) ^ 2 * ((b y : ℝ) * b (y + x)) +
          (b y : ℝ) ^ 2 * ((a x : ℝ) * a (x + y))) := by simp only [key]
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum]
      rw [sum_comm (f := fun x y => (b y : ℝ) ^ 2 * ((a x : ℝ) * a (x + y)))]
      simp only [← mul_sum]

/-- `eq:scalar` in the transformed variables. -/
theorem scalar_sin {a b : ZMod N → ℤ} (ha : IsOdd a) (hb : IsOdd b) (hd : ∀ x, a x * b x = 0)
    (fe : FEq b a) :
    (∑ u, sinTr a u ^ 2) * (∑ v, sinTr b v ^ 2) =
      ∑ v, sinTr b v ^ 2 * ∑ u, sinTr a u * sinTr a (u + v) +
        ∑ u, sinTr a u ^ 2 * ∑ v, sinTr b v * sinTr b (v + u) := by
  calc (∑ u, sinTr a u ^ 2) * (∑ v, sinTr b v ^ 2)
      = ((N : ℝ) * ∑ x, (a x : ℝ) ^ 2) * ((N : ℝ) * ∑ y, (b y : ℝ) ^ 2) := by
        rw [norm_sq_eq ha, norm_sq_eq hb]
    _ = (N : ℝ) ^ 2 * ((∑ x, (a x : ℝ) ^ 2) * (∑ y, (b y : ℝ) ^ 2)) := by ring
    _ = (N : ℝ) ^ 2 * (∑ x, (a x : ℝ) ^ 2 * ∑ y, (b y : ℝ) * b (y + x)) +
        (N : ℝ) ^ 2 * (∑ y, (b y : ℝ) ^ 2 * ∑ x, (a x : ℝ) * a (x + y)) := by
        rw [scalar_int hd fe]; ring
    _ = _ := by rw [cross_term ha hb, cross_term hb ha]

/-- The polynomial with coefficient sequence `a`. -/
noncomputable def coeffPoly (a : ZMod N → ℤ) : Polynomial ℤ :=
  ∑ j : ZMod N, Polynomial.C (a j) * Polynomial.X ^ j.val

/-- The transform is the coefficient polynomial evaluated at the root of unity `e(u)`. -/
theorem itr_eq_aeval (a : ZMod N → ℤ) (u : ZMod N) :
    itr a u = Polynomial.aeval (stdAddChar u : ℂ) (coeffPoly a) := by
  unfold itr ftr coeffPoly
  simp only [map_sum, map_mul, Polynomial.aeval_X_pow]
  refine sum_congr rfl fun j _ => ?_
  have h : (stdAddChar (j * u) : ℂ) = stdAddChar u ^ j.val := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
  rw [h, Polynomial.aeval_C]
  simp

/-- `e(u)` is a primitive root of unity of order `addOrderOf u`. -/
theorem isPrimitiveRoot_stdAddChar (u : ZMod N) :
    IsPrimitiveRoot (stdAddChar u : ℂ) (addOrderOf u) := by
  refine ⟨?_, fun l hl => ?_⟩
  · rw [← AddChar.map_nsmul_eq_pow, addOrderOf_nsmul_eq_zero, AddChar.map_zero_eq_one]
  · rw [← AddChar.map_nsmul_eq_pow,
      ← AddChar.map_zero_eq_one (ψ := (stdAddChar : AddChar (ZMod N) ℂ)),
      injective_stdAddChar.eq_iff] at hl
    exact addOrderOf_dvd_of_nsmul_eq_zero hl

/-- The transform of an integer function vanishes at `u` exactly when the cyclotomic polynomial of
the order of `u` divides the polynomial of coefficients.

**Differs from the paper's route.** The paper shows prime by prime that an integer polynomial
vanishing at one primitive `n`-th root vanishes at all.  Here the minimal polynomial of a primitive
root over `ℤ` is the cyclotomic polynomial (`Polynomial.cyclotomic_eq_minpoly`). -/
theorem itr_eq_zero_iff (a : ZMod N → ℤ) (u : ZMod N) :
    itr a u = 0 ↔ Polynomial.cyclotomic (addOrderOf u) ℤ ∣ coeffPoly a := by
  have hpos : 0 < addOrderOf u := addOrderOf_pos u
  have hprim := isPrimitiveRoot_stdAddChar u
  rw [itr_eq_aeval, Polynomial.cyclotomic_eq_minpoly hprim hpos,
    ← minpoly.isIntegrallyClosed_dvd_iff (hprim.isIntegral hpos)]

/-- The support of the sine transform of an odd integer function is a union of packets: it
depends only on the additive order (`prop:spectral-support`). -/
theorem sinTr_ne_zero_iff_of_addOrderOf_eq {a : ZMod N → ℤ} (ha : IsOdd a) {u u' : ZMod N}
    (h : addOrderOf u = addOrderOf u') : sinTr a u ≠ 0 ↔ sinTr a u' ≠ 0 := by
  have key : ∀ w, sinTr a w = 0 ↔ itr a w = 0 := fun w => by
    rw [itr_eq_I_mul ha w]
    simp
  rw [Ne, Ne, key, key, itr_eq_zero_iff, itr_eq_zero_iff, h]

end Transform

/-- `prop:spectral-support` and `lem:energy`: the sine amplitudes of the two cut differences
satisfy the hypotheses of `lem:conductor`. -/
theorem spectral_hyp : SpectralHypStatement := by
  intro N _ a b hab _ _
  obtain ⟨hoa, hob, hd, hc, fe⟩ := hab
  have hk : ((N : ℝ) ^ (-(1 : ℝ) / 2)) ≠ 0 :=
    (Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)) _).ne'
  have hAB := sinTr_mul_eq_zero hoa hob hc
  obtain ⟨h1, h2, h3⟩ := energy_closure (sinTr a) (sinTr b) (sinTr_neg a) (sinTr_neg b) hAB
    (scalar_sin hoa hob hd fe)
  have hne : ∀ (f : ZMod N → ℤ) (u : ZMod N),
      sineAmp N f u ≠ 0 ↔ sinTr f u ≠ 0 := fun f u => by
    rw [sineAmp_eq']; simp [hk]
  refine ⟨sineAmp_odd N a, sineAmp_odd N b, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hne] at hx
    have := hAB x
    have hb0 : sinTr b x = 0 := (mul_eq_zero.1 this).resolve_left hx
    rw [sineAmp_eq', hb0, mul_zero]
  · intro u u' h
    rw [hne, hne]
    exact sinTr_ne_zero_iff_of_addOrderOf_eq hoa h
  · intro u u' h
    rw [hne, hne]
    exact sinTr_ne_zero_iff_of_addOrderOf_eq hob h
  · intro u v hu hv
    rw [hne] at hu hv
    rw [hne, hne]
    exact h1 u v hu hv
  · intro u u' v hu hu' hv h
    rw [hne] at hu hu' hv
    rw [sineAmp_eq', sineAmp_eq', h2 u u' v hu hu' hv h]
  · intro v v' u hv hv' hu h
    rw [hne] at hv hv' hu
    rw [sineAmp_eq', sineAmp_eq', h3 v v' u hv hv' hu h]


section Example

/-- Cut indicator of `C(α) = {1, 2, 5, 6, 11, 13}` at weight 15. -/
def exampleCut : ZMod 15 → ℤ := fun i =>
  if i.val ∈ ({1, 2, 5, 6, 11, 13} : Finset ℕ) then 1 else 0

/-- Cut indicator of `C(β) = {1, 2, 6, 10, 11, 13}` at weight 15. -/
def exampleCut' : ZMod 15 → ℤ := fun i =>
  if i.val ∈ ({1, 2, 6, 10, 11, 13} : Finset ℕ) then 1 else 0

/-- The cut difference `a = c - f` of the weight-15 ribbons of the example after
`prop:spectral-support`. -/
def exampleA : ZMod 15 → ℤ := fun i => exampleCut i - exampleCut' i

/-- The cut difference `b = c - f*` of the same example. -/
def exampleB : ZMod 15 → ℤ := fun i => exampleCut i - exampleCut' (-i)

/-- Non-vacuity: the weight-15 ribbons with cut sets `{1,2,5,6,11,13}` and `{1,2,6,10,11,13}` give
nonzero cut differences with `SpectralData`, so `spectral_hyp` has instances. -/
theorem spectralData_example : SpectralData 15 exampleA exampleB ∧ exampleA ≠ 0 ∧ exampleB ≠ 0 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · unfold IsOdd exampleA exampleCut exampleCut'; decide +kernel
  · unfold IsOdd exampleB exampleCut exampleCut'; decide +kernel
  · unfold exampleA exampleB exampleCut exampleCut'; decide +kernel
  · unfold exampleA exampleB exampleCut exampleCut'; decide +kernel
  · unfold FEq exampleA exampleB exampleCut exampleCut'; decide +kernel
  · intro h
    have := congrFun h 5
    revert this
    unfold exampleA exampleCut exampleCut'; decide +kernel
  · intro h
    have := congrFun h 1
    revert this
    unfold exampleB exampleCut exampleCut'; decide +kernel

end Example

end SkewRibbonFourier
