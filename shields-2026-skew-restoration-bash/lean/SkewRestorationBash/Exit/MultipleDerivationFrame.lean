/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# Independence of the spectators from coordinate derivations

Let `E` be a field of characteristic zero, `F` a field mapping into it, and `z : σ → E` a family
with derivations `D u : E → E` (`u : σ`) that kill the image of `F` and satisfy
`D u (z k) = δ_{u k}`.  Then `z` is algebraically independent over `F`.

This is how the spectators of the residue field are shown independent over the spectator-flat
elements: the compensated spectator at the driver `u` is such a derivation.  A nonzero relation of
least total degree is differentiated by `D u`, which gives the formal partial derivative of the
relation, a relation of smaller degree; so every formal partial vanishes, and a polynomial with
vanishing partials in characteristic zero is constant.
-/

open MvPolynomial

namespace SkewRestorationBash

section

variable {F E σ : Type*} [Field F] [Field E] [Algebra F E] [CharZero E]

/-- The coordinate derivation of an evaluated polynomial is the evaluated formal partial. -/
theorem derivation_aeval {z : σ → E} (D : σ → E → E) [DecidableEq σ]
    (hadd : ∀ u a b, D u (a + b) = D u a + D u b)
    (hleib : ∀ u a b, D u (a * b) = a * D u b + b * D u a)
    (hF : ∀ u (b : F), D u (algebraMap F E b) = 0)
    (hz : ∀ u k, D u (z k) = if u = k then 1 else 0) (u : σ) (P : MvPolynomial σ F) :
    D u (aeval z P) = aeval z (pderiv u P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [hF]
  | add p q hp hq => rw [map_add, map_add, hadd, hp, hq, map_add]
  | mul_X p k hp =>
    have e : pderiv u (p * X k) = p * pderiv u (X k) + X k * pderiv u p := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [map_mul (aeval z), aeval_X, hleib, hp, hz, e, map_add, map_mul, map_mul,
      aeval_X, pderiv_X]
    simp only [smul_eq_mul, Pi.single_apply]
    by_cases h : u = k
    · simp [h]
    · simp [h]
      intro hk
      exact absurd hk.symm h

/-- The total degree of a formal partial derivative drops. -/
theorem frame_totalDegree_pderiv_lt [CharZero F] (u : σ) (P : MvPolynomial σ F) (hP : pderiv u P ≠ 0) :
    (pderiv u P).totalDegree < P.totalDegree := by
  classical
  have hle : ∀ s ∈ (pderiv u P).support, s.sum (fun _ e => e) + 1 ≤ P.totalDegree := by
    intro s hs
    rw [mem_support_iff, coeff_pderiv] at hs
    have hc : P.coeff (s + Finsupp.single u 1) ≠ 0 := fun h => hs (by rw [h, zero_mul])
    have h1 := le_totalDegree (mem_support_iff.mpr hc)
    have h2 : (s + Finsupp.single u 1).sum (fun _ e => e) = s.sum (fun _ e => e) + 1 := by
      rw [Finsupp.sum_add_index' (by simp) (by intros; rfl)]
      simp
    omega
  obtain ⟨s, hs⟩ : ∃ s, s ∈ (pderiv u P).support := by
    by_contra h
    push Not at h
    exact hP (support_eq_empty.mp (Finset.eq_empty_of_forall_notMem h))
  have : (pderiv u P).totalDegree ≤ P.totalDegree - 1 := by
    apply Finset.sup_le
    intro s hs
    have := hle s hs
    omega
  have hpos : 0 < P.totalDegree := by
    have := hle s hs
    omega
  omega

/-- A polynomial over a field of characteristic zero with every formal partial zero is constant. -/
theorem frame_eq_C_of_pderiv_eq_zero [CharZero F] (P : MvPolynomial σ F) (h : ∀ u, pderiv u P = 0) :
    P = C (P.coeff 0) := by
  classical
  ext m
  rw [coeff_C]
  by_cases hm : 0 = m
  · subst hm; simp
  · rw [if_neg hm]
    obtain ⟨u, hu⟩ : ∃ u, m u ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hm (by ext v; simp [hcon v])
    have h0 := congrArg (fun Q => Q.coeff (m - Finsupp.single u 1)) (h u)
    simp only [coeff_pderiv] at h0
    rw [show (0 : MvPolynomial σ F).coeff (m - Finsupp.single u 1) = 0 from rfl] at h0
    have hmm : m - Finsupp.single u 1 + Finsupp.single u 1 = m := by
      ext v
      by_cases hv : v = u
      · subst hv; simp; omega
      · simp [hv]
    rw [hmm] at h0
    have hnat : ((m - Finsupp.single u 1 : σ →₀ ℕ) u : ℕ) + 1 = m u := by
      simp; omega
    have hcast : (((m - Finsupp.single u 1 : σ →₀ ℕ) u : ℕ) : F) + 1 = (m u : F) := by
      exact_mod_cast hnat
    rw [hcast] at h0
    have hne : (m u : F) ≠ 0 := by exact_mod_cast hu
    exact (mul_eq_zero.mp h0).resolve_right hne

/-- **Independence from coordinate derivations.** -/
theorem algebraicIndependent_of_derivations [DecidableEq σ] {z : σ → E}
    (D : σ → E → E) (hadd : ∀ u a b, D u (a + b) = D u a + D u b)
    (hleib : ∀ u a b, D u (a * b) = a * D u b + b * D u a) (hF : ∀ u (b : F), D u (algebraMap F E b) = 0)
    (hz : ∀ u k, D u (z k) = if u = k then 1 else 0) : AlgebraicIndependent F z := by
  have : CharZero F := ⟨fun a b h => Nat.cast_injective (R := E)
    (by have := congrArg (algebraMap F E) h; simpa using this)⟩
  have hzero : ∀ u, D u 0 = 0 := fun u => by
    have h := hadd u 0 0
    simpa using h
  have key : ∀ d : ℕ, ∀ P : MvPolynomial σ F, P.totalDegree ≤ d → aeval z P = 0 → P = 0 := by
    intro d
    induction d with
    | zero =>
      intro P hd h0
      have hP : P = C (P.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hd)
      rw [hP, aeval_C] at h0
      have : P.coeff 0 = 0 := (map_eq_zero_iff _ (algebraMap F E).injective).mp h0
      rw [hP, this, map_zero]
    | succ d ih =>
      intro P hd h0
      have hder : ∀ u, pderiv u P = 0 := by
        intro u
        apply ih
        · by_cases hz0 : pderiv u P = 0
          · rw [hz0]; simp
          · have := frame_totalDegree_pderiv_lt u P hz0
            omega
        · rw [← derivation_aeval D hadd hleib hF hz, h0]
          exact hzero u
      have hP : P = C (P.coeff 0) := frame_eq_C_of_pderiv_eq_zero P hder
      rw [hP, aeval_C] at h0
      have : P.coeff 0 = 0 := (map_eq_zero_iff _ (algebraMap F E).injective).mp h0
      rw [hP, this, map_zero]
  intro P Q hPQ
  have : aeval z (P - Q) = 0 := by rw [map_sub, hPQ, sub_self]
  exact sub_eq_zero.mp (key _ (P - Q) le_rfl this)

end

end SkewRestorationBash
