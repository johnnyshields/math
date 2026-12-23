-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MatrixPowersCoeff.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MatrixPowersCoeff.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MatrixPowersCoeff.lean (dependency closure of the cell admission)
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic

/-!
# The positivity step of `ph:matrix-powers`: a free letter occurs in `Q^{p+1} C^{-p}`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`, "independent own
reflected atlas": for the series `Q = 1 + ∑_{m ∈ NR} q_m z^m` and `C = 1 + ∑_{m ∈ PC} c_m z^m` in
independent letters, and any series `T` with `C^p T = Q^{p+1}` (that is, `T = Q^{p+1} C^{-p}`), the
coefficient of `z^n` of `T` is nonzero whenever `n` is a position of a free letter of `Q` or of
`C`.  The monomial of the single letter has coefficient `p + 1` in the first case and `-p` in the
second; it is read off by the specialization of every other letter to `0`.

* `coeff_pow_one_add`, `coeff_ne_zero_of_mem_NR`, `coeff_ne_zero_of_mem_PC`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries

section Single

variable {R : Type*} [CommRing R] (t : R) (n : ℕ)

theorem coeff_pow_one_add (hn : 0 < n) (p : ℕ) :
    coeff 0 ((1 + C t * X ^ n : R⟦X⟧) ^ p) = 1 ∧
      (∀ k, 0 < k → k < n → coeff k ((1 + C t * X ^ n : R⟦X⟧) ^ p) = 0) ∧
      coeff n ((1 + C t * X ^ n : R⟦X⟧) ^ p) = p * t := by
  induction p with
  | zero =>
    refine ⟨by simp, fun k hk _ => by simp [coeff_one, hk.ne'], ?_⟩
    simp [coeff_one, hn.ne']
  | succ p ih =>
    obtain ⟨h0, hm, hn'⟩ := ih
    have key : ∀ k, coeff k ((1 + C t * X ^ n : R⟦X⟧) ^ (p + 1)) =
        coeff k ((1 + C t * X ^ n : R⟦X⟧) ^ p) +
          (if n ≤ k then t * coeff (k - n) ((1 + C t * X ^ n : R⟦X⟧) ^ p) else 0) := by
      intro k
      rw [pow_succ, mul_add, mul_one, map_add]
      congr 1
      have e : ((1 + C t * X ^ n : R⟦X⟧) ^ p) * (C t * X ^ n) =
          (C t * (1 + C t * X ^ n : R⟦X⟧) ^ p) * X ^ n := by ring
      rw [e, coeff_mul_X_pow']
      by_cases hk : n ≤ k
      · rw [if_pos hk, if_pos hk, coeff_C_mul]
      · rw [if_neg hk, if_neg hk]
    refine ⟨?_, fun k hk1 hk2 => ?_, ?_⟩
    · rw [key, h0, if_neg (by omega), add_zero]
    · rw [key, hm k hk1 hk2, if_neg (by omega), add_zero]
    · rw [key, hn', if_pos le_rfl, Nat.sub_self, h0]
      push_cast; ring

end Single

section Letters

open MvPolynomial

/-- `Q = 1 + ∑_{m ∈ NR} q_m z^m` in the independent letters `q_m` (left summand of the index). -/
noncomputable def atlasQ (NR : Finset ℕ) : (MvPolynomial (ℕ ⊕ ℕ) ℚ)⟦X⟧ :=
  1 + ∑ m ∈ NR, PowerSeries.C (MvPolynomial.X (Sum.inl m)) * PowerSeries.X ^ m

/-- `C = 1 + ∑_{m ∈ PC} c_m z^m` in the independent letters `c_m` (right summand of the index). -/
noncomputable def atlasC (PC : Finset ℕ) : (MvPolynomial (ℕ ⊕ ℕ) ℚ)⟦X⟧ :=
  1 + ∑ m ∈ PC, PowerSeries.C (MvPolynomial.X (Sum.inr m)) * PowerSeries.X ^ m

theorem map_atlasQ (NR : Finset ℕ) (a : ℕ ⊕ ℕ → ℚ) :
    PowerSeries.map (MvPolynomial.aeval (R := ℚ) a).toRingHom (atlasQ NR) =
      1 + ∑ m ∈ NR, PowerSeries.C (a (Sum.inl m)) * PowerSeries.X ^ m := by
  simp [atlasQ, map_sum]

theorem map_atlasC (PC : Finset ℕ) (a : ℕ ⊕ ℕ → ℚ) :
    PowerSeries.map (MvPolynomial.aeval (R := ℚ) a).toRingHom (atlasC PC) =
      1 + ∑ m ∈ PC, PowerSeries.C (a (Sum.inr m)) * PowerSeries.X ^ m := by
  simp [atlasC, map_sum]

/-- **A free letter of `Q` occurs in `Q^{p+1} C^{-p}`.** -/
theorem coeff_ne_zero_of_mem_NR (NR PC : Finset ℕ) (n : ℕ) (hn0 : 0 < n) (hn : n ∈ NR) (p : ℕ)
    (T : (MvPolynomial (ℕ ⊕ ℕ) ℚ)⟦X⟧) (hT : atlasC PC ^ p * T = atlasQ NR ^ (p + 1)) :
    coeff n T ≠ 0 := by
  classical
  intro h0
  set a : ℕ ⊕ ℕ → ℚ := fun i => if i = Sum.inl n then 1 else 0 with ha
  set ev : MvPolynomial (ℕ ⊕ ℕ) ℚ →+* ℚ := (MvPolynomial.aeval (R := ℚ) a).toRingHom with hev
  have hQ : PowerSeries.map ev (atlasQ NR) = 1 + PowerSeries.C (1 : ℚ) * PowerSeries.X ^ n := by
    rw [map_atlasQ]
    congr 1
    rw [Finset.sum_eq_single n]
    · simp [ha]
    · intro m _ hm; simp [ha, hm]
    · intro h; exact absurd hn h
  have hC : PowerSeries.map ev (atlasC PC) = 1 := by
    rw [map_atlasC]
    simp [ha]
  have hT' := congrArg (PowerSeries.map ev) hT
  rw [map_mul, map_pow, map_pow, hC, hQ, one_pow, one_mul] at hT'
  have := congrArg (coeff n) hT'
  rw [PowerSeries.coeff_map, h0, map_zero] at this
  have h1 := (coeff_pow_one_add (1 : ℚ) n hn0 (p + 1)).2.2
  rw [h1] at this
  norm_cast at this

/-- **A free letter of `C` occurs in `Q^{p+1} C^{-p}`.** -/
theorem coeff_ne_zero_of_mem_PC (NR PC : Finset ℕ) (n : ℕ) (hn0 : 0 < n) (hn : n ∈ PC) (p : ℕ)
    (hp : 1 ≤ p) (T : (MvPolynomial (ℕ ⊕ ℕ) ℚ)⟦X⟧)
    (hT : atlasC PC ^ p * T = atlasQ NR ^ (p + 1)) : coeff n T ≠ 0 := by
  classical
  intro h0
  set a : ℕ ⊕ ℕ → ℚ := fun i => if i = Sum.inr n then 1 else 0 with ha
  set ev : MvPolynomial (ℕ ⊕ ℕ) ℚ →+* ℚ := (MvPolynomial.aeval (R := ℚ) a).toRingHom with hev
  have hQ : PowerSeries.map ev (atlasQ NR) = 1 := by
    rw [map_atlasQ]; simp [ha]
  have hC : PowerSeries.map ev (atlasC PC) = 1 + PowerSeries.C (1 : ℚ) * PowerSeries.X ^ n := by
    rw [map_atlasC]
    congr 1
    rw [Finset.sum_eq_single n]
    · simp [ha]
    · intro m _ hm; simp [ha, hm]
    · intro h; exact absurd hn h
  have hT' := congrArg (PowerSeries.map ev) hT
  rw [map_mul, map_pow, map_pow, hC, hQ, one_pow] at hT'
  set T' := PowerSeries.map ev T with hTdef
  have hc0 : coeff 0 T' = 1 := by
    have := congrArg (coeff 0) hT'
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, map_pow] at this
    simpa [zero_pow hn0.ne'] using this
  have hn' : coeff n T' = 0 := by rw [hTdef, PowerSeries.coeff_map, h0, map_zero]
  obtain ⟨c0, cm, cn⟩ := coeff_pow_one_add (1 : ℚ) n hn0 p
  have := congrArg (coeff n) hT'
  rw [PowerSeries.coeff_one, if_neg hn0.ne', PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ] at this
  have hmid : ∑ k ∈ Finset.range n, coeff k ((1 + PowerSeries.C (1 : ℚ) * PowerSeries.X ^ n) ^ p) *
      coeff (n - k) T' = 0 := by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn0)]
    · rw [c0, Nat.sub_zero, hn']; simp
    · intro k hk hk0
      rw [cm k (Nat.pos_of_ne_zero hk0) (Finset.mem_range.mp hk), zero_mul]
  rw [hmid, zero_add, cn, Nat.sub_self, hc0] at this
  have hp' : (p : ℚ) = 0 := by linarith
  exact absurd (by exact_mod_cast hp') (by omega)

end Letters

end SkewRibbonRecognition
