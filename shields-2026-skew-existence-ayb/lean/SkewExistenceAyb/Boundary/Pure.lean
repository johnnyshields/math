/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Polarization
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# A common change of variable

Formalizes `subsec:pure` of `shields-2026-skew-existence-ayb.tex`: a common substitution
`z ↦ φ(z) = z θ(z)`, `θ(0) = 1`, on every exponent preserves `eq:polarized`, is triangular with
unit diagonal, keeps the vanishing totals and the first diagonal, and the fresh coefficient of
`θ` at `r` has multiplier `Q X_{m-Q,Q}`; and `eq:pure-mixed` gives the pure equation.
-/

namespace SkewExistenceAyb

open PowerSeries (coeff X)

variable {K : Type*} [Field K]

/-- `Φ_{ip} = [z^i] φ^p`. -/
noncomputable def powC (φ : PowerSeries K) (i p : ℕ) : K := coeff i (φ ^ p)

/-- The substituted coefficients `X'(u, v) = X(φ u, φ v)`. -/
noncomputable def substXY (φ : PowerSeries K) (M : ℕ → ℕ → K) (i j : ℕ) : K :=
  ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), powC φ i p * powC φ j q * M p q

section

variable {φ : PowerSeries K} (hφ : PowerSeries.constantCoeff φ = 0)

include hφ

/-- The substitution is triangular. -/
theorem powC_of_lt {i p : ℕ} (h : i < p) : powC φ i p = 0 := by
  obtain ⟨q, hq⟩ := PowerSeries.X_dvd_iff.mpr hφ
  rw [powC, hq, mul_pow, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]

/-- With `θ(0) = 1` it has unit diagonal. -/
theorem powC_self (h1 : coeff 1 φ = 1) (i : ℕ) : powC φ i i = 1 := by
  obtain ⟨q, hq⟩ := PowerSeries.X_dvd_iff.mpr hφ
  have q0 : PowerSeries.constantCoeff q = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← h1, hq,
      PowerSeries.coeff_succ_X_mul]
  rw [powC, hq, mul_pow, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, q0, one_pow]

private theorem sum_ext {i n : ℕ} (hn : i ≤ n) (f : ℕ → K) :
    ∑ p ∈ Finset.range (i + 1), powC φ i p * f p
      = ∑ p ∈ Finset.range (n + 1), powC φ i p * f p := by
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn)) fun p _ hp => ?_
  rw [Finset.mem_range] at hp
  rw [powC_of_lt hφ (by omega), zero_mul]

omit hφ in
/-- `[z^b] φ^{q₁+q₂}` as a convolution. -/
private theorem powC_conv (b q1 q2 : ℕ) :
    ∑ s ∈ Finset.range (b + 1), powC φ s q1 * powC φ (b - s) q2 = powC φ b (q1 + q2) := by
  rw [powC, pow_add, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

/-- A product sharing one exponent commutes with the substitution. -/
private theorem subst_shared (M N : ℕ → ℕ → K) (a b c : ℕ) (f g : ℕ → ℕ → K)
    (hf : ∀ s, f a s = substXY φ M a s) (hg : ∀ s, g s c = substXY φ N s c) :
    ∑ s ∈ Finset.range (b + 1), f a s * g (b - s) c
      = ∑ p ∈ Finset.range (a + 1), ∑ r ∈ Finset.range (c + 1), powC φ a p * powC φ c r
          * ∑ q ∈ Finset.range (b + 1), powC φ b q
            * ∑ s ∈ Finset.range (q + 1), M p s * N (q - s) r := by
  have expand : ∀ s ∈ Finset.range (b + 1), f a s * g (b - s) c
      = ∑ p ∈ Finset.range (a + 1), ∑ r ∈ Finset.range (c + 1), powC φ a p * powC φ c r
          * ∑ q1 ∈ Finset.range (b + 1), ∑ q2 ∈ Finset.range (b + 1),
            (powC φ s q1 * powC φ (b - s) q2) * (M p q1 * N q2 r) := by
    intro s hs
    have hs' := Finset.mem_range.mp hs
    have e1 : f a s = ∑ p ∈ Finset.range (a + 1), powC φ a p
        * ∑ q1 ∈ Finset.range (b + 1), powC φ s q1 * M p q1 := by
      rw [hf, substXY]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← sum_ext hφ (show s ≤ b by omega), Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    have e2 : g (b - s) c = ∑ r ∈ Finset.range (c + 1), powC φ c r
        * ∑ q2 ∈ Finset.range (b + 1), powC φ (b - s) q2 * N q2 r := by
      rw [hg, substXY, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← sum_ext hφ (show b - s ≤ b by omega), Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [e1, e2, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
    rw [mul_mul_mul_comm, Finset.sum_mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun q1 _ => Finset.sum_congr rfl fun q2 _ => by ring
  rw [Finset.sum_congr rfl expand, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  -- sum the convolution and regroup by `q = q₁ + q₂`
  have inner : ∑ s ∈ Finset.range (b + 1), ∑ q1 ∈ Finset.range (b + 1),
        ∑ q2 ∈ Finset.range (b + 1), powC φ s q1 * powC φ (b - s) q2 * (M p q1 * N q2 r)
      = ∑ q1 ∈ Finset.range (b + 1), ∑ q2 ∈ Finset.range (b + 1),
          powC φ b (q1 + q2) * (M p q1 * N q2 r) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q2 _ => ?_
    rw [← Finset.sum_mul, powC_conv]
  rw [inner]
  have cut : ∀ q1 ∈ Finset.range (b + 1),
      ∑ q2 ∈ Finset.range (b + 1), powC φ b (q1 + q2) * (M p q1 * N q2 r)
        = ∑ q2 ∈ Finset.range (b + 1 - q1), powC φ b (q1 + q2) * (M p q1 * N q2 r) := by
    intro q1 _
    refine (Finset.sum_subset (Finset.range_mono (Nat.sub_le _ _)) fun q2 _ hq2 => ?_).symm
    rw [Finset.mem_range] at hq2
    rw [powC_of_lt hφ (by omega), zero_mul]
  rw [Finset.sum_congr rfl cut]
  have regroup := Finset.sum_range_diag_flip (b + 1)
    (fun q1 q2 => powC φ b (q1 + q2) * (M p q1 * N q2 r))
  rw [← regroup]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have := Finset.mem_range.mp hs
  rw [show s + (q - s) = q by omega]

/-- **One cyclic term of `eq:polarized` commutes with the substitution.** -/
theorem polTerm_subst (M N : ℕ → ℕ → K) (T : (ℕ → ℕ → K) → (ℕ → ℕ → K) → ℕ → ℕ → ℕ → K)
    (hT : ∀ X Y a b c, T X Y a b c = ∑ p ∈ Finset.range (b + 1), X a p * Y (b - p) c
      + ∑ p ∈ Finset.range (a + 1), X p b * Y c (a - p)) (a b c : ℕ) :
    T (substXY φ M) (substXY φ N) a b c
      = ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1), ∑ r ∈ Finset.range (c + 1),
          powC φ a p * powC φ b q * powC φ c r * T M N p q r := by
  have first := subst_shared hφ M N a b c (substXY φ M) (substXY φ N) (fun _ => rfl)
    (fun _ => rfl)
  -- the second product is the first one for the transposed coefficients
  have tr : ∀ (M : ℕ → ℕ → K) i j, substXY φ (fun x y => M y x) i j = substXY φ M j i := by
    intro M i j
    unfold substXY
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
  have second := subst_shared hφ (fun x y => M y x) (fun x y => N y x) b a c
    (fun x y => substXY φ M y x) (fun x y => substXY φ N y x) (fun s => (tr M b s).symm)
    (fun s => (tr N s c).symm)
  rw [hT]
  have e2 : ∑ p ∈ Finset.range (a + 1), substXY φ M p b * substXY φ N c (a - p)
      = ∑ p ∈ Finset.range (b + 1), ∑ r ∈ Finset.range (c + 1), powC φ b p * powC φ c r
          * ∑ q ∈ Finset.range (a + 1), powC φ a q
            * ∑ s ∈ Finset.range (q + 1), M s p * N r (q - s) := second
  rw [first, e2]
  have s1 : ∀ p r, ∑ q ∈ Finset.range (b + 1), powC φ a p * powC φ b q * powC φ c r * T M N p q r
      = powC φ a p * powC φ c r
          * (∑ q ∈ Finset.range (b + 1), powC φ b q
              * ∑ s ∈ Finset.range (q + 1), M p s * N (q - s) r)
        + ∑ q ∈ Finset.range (b + 1), powC φ a p * powC φ b q * powC φ c r
            * ∑ s ∈ Finset.range (p + 1), M s q * N r (p - s) := by
    intro p r
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by rw [hT]; ring
  symm
  rw [Finset.sum_congr rfl fun p (_ : p ∈ Finset.range (a + 1)) =>
    Finset.sum_comm (s := Finset.range (b + 1)) (t := Finset.range (c + 1))]
  simp only [s1, Finset.sum_add_distrib]
  congr 1
  -- reorder the second sum to `(q, r, p)`
  rw [Finset.sum_congr rfl fun p (_ : p ∈ Finset.range (a + 1)) =>
    Finset.sum_comm (s := Finset.range (c + 1)) (t := Finset.range (b + 1)), Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- **The substitution preserves `eq:polarized`.** -/
theorem polarized_subst {N : ℕ} (X Y : ℕ → ℕ → K)
    (h : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N,
      (∑ p ∈ Finset.range (b + 1), X a p * Y (b - p) c
          + ∑ p ∈ Finset.range (a + 1), X p b * Y c (a - p))
        + (∑ p ∈ Finset.range (c + 1), X b p * Y (c - p) a
          + ∑ p ∈ Finset.range (b + 1), X p c * Y a (b - p))
        + (∑ p ∈ Finset.range (a + 1), X c p * Y (a - p) b
          + ∑ p ∈ Finset.range (c + 1), X p a * Y b (c - p)) = 0)
    {a b c : ℕ} (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) :
    let X' := substXY φ X
    let Y' := substXY φ Y
    (∑ p ∈ Finset.range (b + 1), X' a p * Y' (b - p) c
        + ∑ p ∈ Finset.range (a + 1), X' p b * Y' c (a - p))
      + (∑ p ∈ Finset.range (c + 1), X' b p * Y' (c - p) a
        + ∑ p ∈ Finset.range (b + 1), X' p c * Y' a (b - p))
      + (∑ p ∈ Finset.range (a + 1), X' c p * Y' (a - p) b
        + ∑ p ∈ Finset.range (c + 1), X' p a * Y' b (c - p)) = 0 := by
  intro X' Y'
  set T : (ℕ → ℕ → K) → (ℕ → ℕ → K) → ℕ → ℕ → ℕ → K := fun X Y a b c =>
    ∑ p ∈ Finset.range (b + 1), X a p * Y (b - p) c
      + ∑ p ∈ Finset.range (a + 1), X p b * Y c (a - p) with hTd
  have hT : ∀ X Y a b c, T X Y a b c = ∑ p ∈ Finset.range (b + 1), X a p * Y (b - p) c
      + ∑ p ∈ Finset.range (a + 1), X p b * Y c (a - p) := fun _ _ _ _ _ => rfl
  change T X' Y' a b c + T X' Y' b c a + T X' Y' c a b = 0
  have e := fun a b c => polTerm_subst hφ X Y T hT a b c
  -- bring the three terms to the same summation order
  have e2 : T X' Y' b c a = ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1),
      ∑ r ∈ Finset.range (c + 1), powC φ a p * powC φ b q * powC φ c r * T X Y q r p := by
    rw [e b c a, Finset.sum_congr rfl fun q (_ : q ∈ Finset.range (b + 1)) =>
      Finset.sum_comm (s := Finset.range (c + 1)) (t := Finset.range (a + 1)), Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => by ring
  have e3 : T X' Y' c a b = ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1),
      ∑ r ∈ Finset.range (c + 1), powC φ a p * powC φ b q * powC φ c r * T X Y r p q := by
    rw [e c a b, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_congr rfl fun r (_ : r ∈ Finset.range (c + 1)) => rfl, Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by ring
  rw [e a b c, e2, e3]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq =>
    Finset.sum_eq_zero fun r hr => ?_
  have := Finset.mem_range.mp hp
  have := Finset.mem_range.mp hq
  have := Finset.mem_range.mp hr
  have z : T X Y p q r + T X Y q r p + T X Y r p q = 0 :=
    h p (by omega) q (by omega) r (by omega)
  linear_combination (powC φ a p * powC φ b q * powC φ c r) * z

omit hφ in
/-- Vanishing below total `m` is preserved. -/
theorem substXY_eq_zero {M : ℕ → ℕ → K} {m : ℕ} (h : ∀ i j, i + j < m → M i j = 0) {i j : ℕ}
    (hij : i + j < m) : substXY φ M i j = 0 := by
  refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => ?_
  have := Finset.mem_range.mp hp
  have := Finset.mem_range.mp hq
  rw [h p q (by omega), mul_zero]

/-- The first diagonal is unchanged. -/
theorem substXY_diag (h1 : coeff 1 φ = 1) {M : ℕ → ℕ → K} {m : ℕ}
    (h : ∀ i j, i + j < m → M i j = 0) {i j : ℕ} (hij : i + j = m) :
    substXY φ M i j = M i j := by
  unfold substXY
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · rw [powC_self hφ h1, powC_self hφ h1, one_mul, one_mul]
  · intro q hq hne
    have := Finset.mem_range.mp hq
    rw [h i q (by omega), mul_zero]
  · simp
  · intro p hp hne
    have := Finset.mem_range.mp hp
    refine Finset.sum_eq_zero fun q hq => ?_
    have := Finset.mem_range.mp hq
    rw [h p q (by omega), mul_zero]
  · simp

end

/-- **The multiplier of a fresh coefficient.**  Let `φ` and `ψ` agree below `z^{r+1}` and differ
there by `δ`, `r ≥ 1`.  If `X` vanishes below total `m` and `X_{m-Q-r, Q+r} = 0`, then
`X'_{m-Q, Q+r}` changes by `δ Q X_{m-Q,Q}`. -/
theorem substXY_fresh {φ ψ : PowerSeries K} (hφ : PowerSeries.constantCoeff φ = 0)
    (hψ : PowerSeries.constantCoeff ψ = 0) (h1 : coeff 1 φ = 1) (h1' : coeff 1 ψ = 1)
    {r : ℕ} (hr : 1 ≤ r) {δ : K} (hlow : ∀ k ≤ r, coeff k φ = coeff k ψ)
    (hδ : coeff (r + 1) φ = coeff (r + 1) ψ + δ) {M : ℕ → ℕ → K} {m Q : ℕ} (hQ : Q ≤ m)
    (h : ∀ i j, i + j < m → M i j = 0) (hsrc : r ≤ m - Q → M (m - Q - r) (Q + r) = 0) :
    substXY φ M (m - Q) (Q + r) - substXY ψ M (m - Q) (Q + r) = δ * Q * M (m - Q) Q := by
  obtain ⟨u, hu⟩ := PowerSeries.X_dvd_iff.mpr hφ
  obtain ⟨v, hv⟩ := PowerSeries.X_dvd_iff.mpr hψ
  have u0 : PowerSeries.constantCoeff u = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← h1, hu, PowerSeries.coeff_succ_X_mul]
  have v0 : PowerSeries.constantCoeff v = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← h1', hv, PowerSeries.coeff_succ_X_mul]
  have duv : (X : PowerSeries K) ^ r ∣ u - v := by
    refine PowerSeries.X_pow_dvd_iff.mpr fun k hk => ?_
    have e := hlow (k + 1) (by omega)
    rw [hu, hv, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul] at e
    rw [map_sub, e, sub_self]
  have dr : coeff r (u - v) = δ := by
    have e := hδ
    rw [hu, hv, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul] at e
    rw [map_sub, e, add_sub_cancel_left]
  -- the difference of the powers
  have dpow : ∀ p : ℕ, (X : PowerSeries K) ^ r ∣ u ^ p - v ^ p ∧ coeff r (u ^ p - v ^ p)
      = p * δ := by
    intro p
    induction p with
    | zero => simp
    | succ p ih =>
      have e : u ^ (p + 1) - v ^ (p + 1) = (u ^ p - v ^ p) * u + v ^ p * (u - v) := by ring
      refine ⟨e ▸ dvd_add (ih.1.mul_right _) (duv.mul_left _), ?_⟩
      have top : ∀ f g : PowerSeries K, X ^ r ∣ f →
          coeff r (f * g) = coeff r f * PowerSeries.constantCoeff g := by
        rintro f g ⟨w, rfl⟩
        rw [mul_assoc, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul',
          ite_eq_left le_rfl, ite_eq_left le_rfl, Nat.sub_self,
          PowerSeries.coeff_zero_eq_constantCoeff_apply,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
      rw [e, map_add, top _ _ ih.1, mul_comm (v ^ p), top _ _ duv, ih.2, dr, u0, map_pow, v0,
        one_pow]
      push_cast; ring
  have diff : ∀ i p : ℕ, p ≤ i → i - p ≤ r → powC φ i p - powC ψ i p
      = if i - p = r then (p : K) * δ else 0 := by
    intro i p hp hir
    have e : powC φ i p - powC ψ i p = coeff (i - p) (u ^ p - v ^ p) := by
      rw [powC, powC, hu, hv, mul_pow, mul_pow, PowerSeries.coeff_X_pow_mul',
        PowerSeries.coeff_X_pow_mul', ite_eq_left hp, ite_eq_left hp, map_sub]
    rw [e]
    split_ifs with c
    · rw [c, (dpow p).2]
    · exact PowerSeries.X_pow_dvd_iff.mp (dpow p).1 _ (by omega)
  unfold substXY
  simp only [← Finset.sum_sub_distrib]
  -- only `(p, q) = (m - Q, Q)` contributes
  have term : ∀ p ∈ Finset.range (m - Q + 1), ∀ q ∈ Finset.range (Q + r + 1),
      powC φ (m - Q) p * powC φ (Q + r) q * M p q - powC ψ (m - Q) p * powC ψ (Q + r) q * M p q
        = if p = m - Q ∧ q = Q then δ * Q * M (m - Q) Q else 0 := by
    intro p hp q hq
    have hp' := Finset.mem_range.mp hp
    have hq' := Finset.mem_range.mp hq
    by_cases hpq : p + q < m
    · rw [h p q hpq, mul_zero, mul_zero, sub_self, ite_eq_right fun c => by omega]
    have g1 : m - Q - p ≤ r := by omega
    have g2 : Q + r - q ≤ r := by omega
    have d1 := diff (m - Q) p (by omega) g1
    have d2 := diff (Q + r) q (by omega) g2
    have split : powC φ (m - Q) p * powC φ (Q + r) q * M p q
          - powC ψ (m - Q) p * powC ψ (Q + r) q * M p q
        = ((powC φ (m - Q) p - powC ψ (m - Q) p) * powC φ (Q + r) q
          + powC ψ (m - Q) p * (powC φ (Q + r) q - powC ψ (Q + r) q)) * M p q := by ring
    rw [split, d1, d2]
    by_cases c1 : m - Q - p = r
    · -- then `q = Q + r`, the excluded source
      have hq2 : q = Q + r := by omega
      have hp2 : p = m - Q - r := by omega
      rw [ite_eq_right (show ¬ (p = m - Q ∧ q = Q) from fun c => by omega), hp2, hq2,
        hsrc (by omega), mul_zero]
    rw [ite_eq_right c1, zero_mul, zero_add]
    by_cases c2 : Q + r - q = r
    · have hq2 : q = Q := by omega
      have hp2 : p = m - Q := by omega
      rw [ite_eq_left c2, ite_eq_left ⟨hp2, hq2⟩, hp2, hq2, powC_self hψ h1', one_mul]
      ring
    · rw [ite_eq_right c2, mul_zero, zero_mul, ite_eq_right]
      rintro ⟨-, c⟩
      omega
  rw [Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => term p hp q hq,
    Finset.sum_eq_single (m - Q), Finset.sum_eq_single Q]
  · rw [ite_eq_left ⟨rfl, rfl⟩]
  · intro q _ hne
    exact ite_eq_right fun c => hne c.2
  · exact fun c => absurd (Finset.mem_range.mpr (by omega)) c
  · intro p _ hne
    exact Finset.sum_eq_zero fun q _ => ite_eq_right fun c => hne c.1
  · exact fun c => absurd (Finset.mem_range.mpr (by omega)) c

/-- **`eq:pure-mixed` gives the pure equation**: with `m = N = M p`, `N - r = L p + t`,
`A_i = f_{ip}` and `W_i = w_{(M-i)p} - w_N`. -/
theorem pure_mixed_equations {N M p L t r : ℕ} (hN : N = M * p) (hr : N - r = L * p + t)
    (hrN : r ≤ N) (hp : 0 < p) (f w : ℕ → K)
    (hodd : ∀ x ≤ N, f (N - x) = -f x)
    (heq : ∀ i j l, i ≤ N → j ≤ N → f i ≠ 0 → p ∣ j → l + N = i + j → r ≤ l →
      f i * (w j - w l) + f j * (w i - w l) = 0) :
    let A := fun i => f (i * p)
    let W := fun i => w ((M - i) * p) - w N
    (∀ i, i ≤ L → A i * W i = 0) ∧
      ∀ i j, i + j ≤ L → (A i + A j) * W (i + j) = A i * W j + A j * W i := by
  intro A W
  have hLM : L ≤ M := by
    have h1 : L * p ≤ M * p := by omega
    exact Nat.le_of_mul_le_mul_right h1 hp
  have pos : ∀ i ≤ M, (M - i) * p = N - i * p ∧ i * p ≤ N := fun i hi => by
    refine ⟨by rw [Nat.sub_mul, hN], hN ▸ Nat.mul_le_mul_right p hi⟩
  have big : ∀ k, k ≤ L → r + k * p ≤ N := fun k hk => by
    have := Nat.mul_le_mul_right p hk
    omega
  have fneg : ∀ i ≤ M, f ((M - i) * p) = -A i := fun i hi => by
    rw [(pos i hi).1, hodd _ (pos i hi).2]
  have gen : ∀ i j, i + j ≤ L → A i ≠ 0 →
      (A i + A j) * W (i + j) = A i * W j + A j * W i := by
    intro i j hij hAi
    have hi : i ≤ M := by omega
    have hj : j ≤ M := by omega
    have hs : i + j ≤ M := by omega
    have e := heq ((M - i) * p) ((M - j) * p) ((M - (i + j)) * p)
      (by rw [(pos i hi).1]; omega) (by rw [(pos j hj).1]; omega)
      (by rw [fneg i hi, neg_ne_zero]; exact hAi) (dvd_mul_left _ _)
      (by
        rw [(pos i hi).1, (pos j hj).1, (pos _ hs).1]
        have := big (i + j) hij
        rw [Nat.add_mul] at this ⊢
        omega)
      (by
        rw [(pos _ hs).1]
        have := big (i + j) hij
        omega)
    rw [fneg i hi, fneg j hj] at e
    simp only [W]
    linear_combination e
  refine ⟨fun i hi => ?_, fun i j hij => ?_⟩
  · by_cases hAi : A i = 0
    · rw [hAi, zero_mul]
    have hiM : i ≤ M := by omega
    have e := heq ((M - i) * p) N ((M - i) * p) (by rw [(pos i hiM).1]; omega) le_rfl
      (by rw [fneg i hiM, neg_ne_zero]; exact hAi) (hN ▸ dvd_mul_left _ _) rfl
      (by
        rw [(pos i hiM).1]
        have := big i hi
        omega)
    rw [fneg i hiM, sub_self, mul_zero, add_zero] at e
    simp only [W]
    linear_combination e
  · by_cases hAi : A i = 0
    · by_cases hAj : A j = 0
      · rw [hAi, hAj]; ring
      have := gen j i (by omega) hAj
      rw [add_comm j i] at this
      linear_combination this
    · exact gen i j hij hAi

/-- **`eq:principal-powers`.**  Undo a substitution on the principal square: if `X = X'(ψ u, ψ v)`,
where `X'` vanishes below total `N = M p` and at the totals `N + 1, …, N + c` on exponents at most
`N - p`, and its diagonal `k` of total `N` is supported on `p ℤ`, then for `p ≤ j ≤ i ≤ N - p`
with `i - j ≤ c`,
`[X]_{ij} = ∑_{j ≤ u p ≤ i} k_{up} [z^{i - up}] T^u [z^{up - j}] T^{M - u}`, `T = (ψ/z)^p`. -/
theorem principal_powers {ψ : PowerSeries K}
    {V : PowerSeries K} (hV : ψ = X * V) {N M p c : ℕ} (hN : N = M * p) (hp : 0 < p)
    (X' : ℕ → ℕ → K) (below : ∀ a b, a + b < N → X' a b = 0)
    (above : ∀ a b, a ≤ N - p → b ≤ N - p → N < a + b → a + b ≤ N + c → X' a b = 0)
    (grid : ∀ a ≤ N, X' a (N - a) ≠ 0 → p ∣ a) {i j : ℕ} (hj : p ≤ j) (hji : j ≤ i)
    (hi : i ≤ N - p) (hc : i - j ≤ c) :
    substXY ψ X' i (N - j)
      = ∑ u ∈ (Finset.range (M + 1)).filter (fun u => j ≤ u * p ∧ u * p ≤ i),
          X' (u * p) (N - u * p) * coeff (i - u * p) ((V ^ p) ^ u)
            * coeff (u * p - j) ((V ^ p) ^ (M - u)) := by
  have pw : ∀ n q : ℕ, q ≤ n → powC ψ n q = coeff (n - q) (V ^ q) := fun n q hq => by
    rw [powC, hV, mul_pow, PowerSeries.coeff_X_pow_mul', ite_eq_left hq]
  -- only the total `N` survives
  have inner : ∀ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (N - j + 1),
        powC ψ i a * powC ψ (N - j) b * X' a b
      = if N - a ≤ N - j then powC ψ i a * powC ψ (N - j) (N - a) * X' a (N - a) else 0 := by
    intro a ha
    have ha' := Finset.mem_range.mp ha
    have zero : ∀ b ∈ Finset.range (N - j + 1), b ≠ N - a →
        powC ψ i a * powC ψ (N - j) b * X' a b = 0 := by
      intro b hb hne
      have hb' := Finset.mem_range.mp hb
      rcases lt_or_gt_of_ne (show a + b ≠ N by omega) with h | h
      · rw [below a b h, mul_zero]
      · rw [above a b (by omega) (by omega) h (by omega), mul_zero]
    split_ifs with h
    · rw [Finset.sum_eq_single (N - a)]
      · exact zero
      · exact fun c' => absurd (Finset.mem_range.mpr (by omega)) c'
    · exact Finset.sum_eq_zero fun b hb => zero b hb (by
        have := Finset.mem_range.mp hb
        omega)
  unfold substXY
  rw [Finset.sum_congr rfl inner, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij_ne_zero (fun u _ _ => u * p) (fun u hu _ => ?_)
    (fun a _ _ b _ _ h => Nat.eq_of_mul_eq_mul_right hp h) (fun a ha hne => ?_) fun u hu _ => ?_
  · have h := (Finset.mem_filter.mp hu).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
  · have h := Finset.mem_filter.mp ha
    have ha' := Finset.mem_range.mp h.1
    obtain ⟨u, rfl⟩ := grid a (by omega) (right_ne_zero_of_mul hne)
    rw [mul_comm p u] at hne h ha' ⊢
    have huM : u ≤ M := by
      have h1 : u * p ≤ M * p := by omega
      exact Nat.le_of_mul_le_mul_right h1 hp
    have e1 : N - u * p = (M - u) * p := by rw [Nat.sub_mul, hN]
    have hmem : u ∈ (Finset.range (M + 1)).filter (fun u => j ≤ u * p ∧ u * p ≤ i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
    refine ⟨u, hmem, ?_, rfl⟩
    have val : X' (u * p) (N - u * p) * coeff (i - u * p) ((V ^ p) ^ u)
          * coeff (u * p - j) ((V ^ p) ^ (M - u))
        = powC ψ i (u * p) * powC ψ (N - j) (N - u * p) * X' (u * p) (N - u * p) := by
      rw [pw i (u * p) (by omega), pw (N - j) (N - u * p) h.2, ← pow_mul, ← pow_mul,
        mul_comm p u, show N - j - (N - u * p) = u * p - j by omega,
        show p * (M - u) = N - u * p by rw [e1, mul_comm]]
      ring
    rw [val]
    exact hne
  · have h := (Finset.mem_filter.mp hu).2
    have huM := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
    have e1 : N - u * p = (M - u) * p := by rw [Nat.sub_mul, hN]
    have hle : u * p ≤ N := by omega
    rw [pw i (u * p) h.2, pw (N - j) (N - u * p) (by omega), ← pow_mul, ← pow_mul,
      mul_comm p u, show N - j - (N - u * p) = u * p - j by omega,
      show p * (M - u) = N - u * p by rw [e1, mul_comm]]
    ring

end SkewExistenceAyb
