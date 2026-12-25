/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/Equivariant.lean (cited clock)
import SkewRestorationClock.Domino.StripData

/-!
# Translation equivariance of the strip projections

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, `lem:period-sum`, the recovery of the scalar at output zero from the input
`z^{p+i}`).

A strip projection `P` of pitch `p` is *translation equivariant* when its entry at output `p`,
input `k + p` equals its entry at output `0`, input `k` (`1 ≤ k`, `k + p ≤ m`), and its row zero
vanishes beyond degree `m - p` (the output-zero row sees only the first `m - p + 1` inputs, as for
`K⟦t⟧`-linear operators modulo `t²`).  `coeff_p_stripPf_shift` turns this matrix statement into
the statement on inputs `f` of positive order used by `period_sum_of_translation`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators PowerSeries Matrix Finset

variable {K : Type*} [Field K] {m : ℕ}

/-- **Translation equivariance of a projection of pitch `p`.** -/
def StripEquivariant (m p : ℕ) (hpm : p ≤ m) (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    Prop :=
  (∀ k : ℕ, 1 ≤ k → ∀ hk : k + p ≤ m,
      P ⟨p, by omega⟩ ⟨k + p, by omega⟩ = P ⟨0, by omega⟩ ⟨k, by omega⟩) ∧
    (∀ k : ℕ, ∀ hk : k ≤ m, m - p < k → P ⟨0, by omega⟩ ⟨k, by omega⟩ = 0)

/-- The matrix `P` as a function on `ℕ × ℕ`, zero outside `[0,m]²`. -/
noncomputable def natEntry (m : ℕ) (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (a b : ℕ) : K :=
  if h : a < m + 1 ∧ b < m + 1 then P ⟨a, h.1⟩ ⟨b, h.2⟩ else 0

theorem coeff_ofVec_mulVec (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (g : K⟦X⟧) {a : ℕ}
    (ha : a < m + 1) :
    coeff a (ofVec m (P *ᵥ coeffVec m g)) =
      ∑ j ∈ Finset.range (m + 1), natEntry m P a j * coeff j g := by
  rw [coeff_ofVec_of_lt _ ha, mulVec, dotProduct]
  rw [← Fin.sum_univ_eq_sum_range (fun j => natEntry m P a j * coeff j g) (m + 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [natEntry, ha, j.2, coeffVec_apply]

/-- **The hypotheses `hT` of `period_sum_of_translation` from matrix equivariance.** -/
theorem coeff_p_stripPf_shift {p : ℕ} (hpm : p ≤ m) (hp : 0 < p)
    (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (hE : StripEquivariant m p hpm P)
    {f : K⟦X⟧} (hf : constantCoeff f = 0) :
    coeff p (ofVec m (P *ᵥ coeffVec m (X ^ p * f))) = coeff 0 (ofVec m (P *ᵥ coeffVec m f)) := by
  rw [coeff_ofVec_mulVec P _ (by omega), coeff_ofVec_mulVec P _ (by omega)]
  have hshift : ∀ j, coeff j (X ^ p * f : K⟦X⟧) = if p ≤ j then coeff (j - p) f else 0 := by
    intro j; rw [coeff_X_pow_mul']
  obtain ⟨r, hr⟩ : ∃ r, m + 1 = p + r := ⟨m + 1 - p, by omega⟩
  -- left side
  rw [hr, Finset.sum_range_add]
  have hL1 : ∑ x ∈ Finset.range p, natEntry m P p x * coeff x (X ^ p * f : K⟦X⟧) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [hshift, ite_eq_right_iff.mpr (fun h => absurd h (by simpa using hx)), mul_zero]
  rw [hL1, zero_add]
  -- right side
  obtain ⟨s, hs⟩ : ∃ s, m + 1 = (m + 1 - p) + p := ⟨p, by omega⟩
  rw [show p + r = (m + 1 - p) + p by omega, Finset.sum_range_add]
  have hR2 : ∑ x ∈ Finset.range p,
      natEntry m P 0 (m + 1 - p + x) * coeff (m + 1 - p + x) f = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx' : x < p := Finset.mem_range.mp hx
    have : natEntry m P 0 (m + 1 - p + x) = 0 := by
      have hk : m + 1 - p + x ≤ m := by omega
      simp only [natEntry, show 0 < m + 1 from by omega, show m + 1 - p + x < m + 1 from by omega,
        and_self, ↓reduceDIte]
      exact hE.2 _ hk (by omega)
    rw [this, zero_mul]
  rw [hR2, add_zero]
  have hr' : r = m + 1 - p := by omega
  subst hr'
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' : x < m + 1 - p := Finset.mem_range.mp hx
  rw [hshift, ite_eq_left_iff.mpr (fun h => absurd (by omega) h), Nat.add_sub_cancel_left]
  by_cases hx0 : x = 0
  · subst hx0
    simp [hf]
  · have h1 : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr hx0
    have := hE.1 x h1 (by omega)
    simp only [natEntry, show p < m + 1 from by omega, show p + x < m + 1 from by omega,
      show 0 < m + 1 from by omega, show x < m + 1 from by omega, and_self, ↓reduceDIte]
    exact congrArg (· * coeff x f)
      ((congrArg (P ⟨p, by omega⟩) (Fin.ext (add_comm p x))).trans this)

/-- **Row zero of a strip projection vanishes.**  If `0 ∉ C` the padded inverse has zero row `0`,
and `M_{1/U}` is lower triangular, so row `0` of `P = M_{1/U} L M_V` is zero.  Hence the second
condition of `StripEquivariant` always holds. -/
theorem projOpOf_row_zero {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))}
    {H : K⟦X⟧} (hL : IsPaddedInverse (mulMat m H) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (U : K⟦X⟧) (k : Fin (m + 1)) : projOpOf L H U 0 k = 0 := by
  unfold projOpOf
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Matrix.mul_apply]
  have : ∑ c, mulMat m U⁻¹ 0 c * L c j = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : c = 0
    · subst hc; rw [hL.row_eq_zero 0 h0 j, mul_zero]
    · have : mulMat m U⁻¹ 0 c = 0 := by
        have : (c : ℕ) ≠ 0 := fun h => hc (Fin.ext h)
        rw [mulMat_apply]
        exact ite_eq_right_iff.mpr fun h => absurd h (by simp only [Fin.val_zero]; omega)
      rw [this, zero_mul]
  rw [this, zero_mul]

/-- The second condition of `StripEquivariant` holds for every strip projection. -/
theorem stripEquivariant_snd {p : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))} {H : K⟦X⟧}
    (hL : IsPaddedInverse (mulMat m H) L C I) (h0 : (0 : Fin (m + 1)) ∉ C) (U : K⟦X⟧) :
    ∀ k : ℕ, ∀ hk : k ≤ m, m - p < k → projOpOf L H U ⟨0, by omega⟩ ⟨k, by omega⟩ = 0 :=
  fun k hk _ => projOpOf_row_zero hL h0 U ⟨k, by omega⟩

/-- `StripEquivariant` reduces to its first condition: the shift of entry `(0, k)` is entry
`(p, k + p)`, and row `0` is zero, so the condition says that row `p` of a strip projection has no
entries `(p, k + p)`, `1 ≤ k`, `k + p ≤ m`. -/
theorem stripEquivariant_of_fst {p : ℕ} (hpm : p ≤ m)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))} {H : K⟦X⟧}
    (hL : IsPaddedInverse (mulMat m H) L C I) (h0 : (0 : Fin (m + 1)) ∉ C) (U : K⟦X⟧)
    (h : ∀ k : ℕ, 1 ≤ k → ∀ hk : k + p ≤ m, projOpOf L H U ⟨p, by omega⟩ ⟨k + p, by omega⟩ = 0) :
    StripEquivariant m p hpm (projOpOf L H U) :=
  ⟨fun k hk hkp => (h k hk hkp).trans (projOpOf_row_zero hL h0 U ⟨k, by omega⟩).symm,
    stripEquivariant_snd hL h0 U⟩

variable {H f : K⟦X⟧}

/-- **`eq:period-sum` on positive-order inputs, in full.**  If the four strip projections are
translation equivariant (`StripEquivariant`), the defect of `period_sum_defect` vanishes:
`(P + P') f = (Q + Q') f` through degree `m`, scalar at output zero included. -/
theorem period_sum_of_equivariant (D D' : Derivation ℤ K K) {p : ℕ} (hp : 0 < p) (hpm : p ≤ m)
    {L₁ L₂ L₃ L₄ : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {C₁ C₂ C₃ C₄ I₁ I₂ I₃ I₄ : Finset (Fin (m + 1))} {u u' ũ ũ' : K⟦X⟧}
    (hD : IsVariation D m H f) (hD' : IsVariation D' m H (X ^ p * f)) (hf : constantCoeff f = 0)
    (hH : constantCoeff H ≠ 0)
    (hL₁ : IsPaddedInverse (mulMat m H) L₁ C₁ I₁) (hL₂ : IsPaddedInverse (mulMat m H) L₂ C₂ I₂)
    (hL₃ : IsPaddedInverse (mulMat m H) L₃ C₃ I₃) (hL₄ : IsPaddedInverse (mulMat m H) L₄ C₄ I₄)
    (hl₁ : Fin.last m ∉ I₁) (hl₂ : Fin.last m ∉ I₂) (hl₃ : Fin.last m ∉ I₃)
    (hl₄ : Fin.last m ∉ I₄)
    (hS₁ : IsStripSignal m C₁ I₁ H u) (hS₂ : IsStripSignal m C₂ I₂ H u')
    (hS₃ : IsStripSignal m C₃ I₃ H ũ) (hS₄ : IsStripSignal m C₄ I₄ H ũ')
    (hW : ∀ n, n ≤ m → coeff n (H * (u * u')) = coeff n (H * (ũ * ũ')))
    (hE₁ : StripEquivariant m p hpm (projOpOf L₁ H u))
    (hE₂ : StripEquivariant m p hpm (projOpOf L₂ H u'))
    (hE₃ : StripEquivariant m p hpm (projOpOf L₃ H ũ))
    (hE₄ : StripEquivariant m p hpm (projOpOf L₄ H ũ')) {n : ℕ} (hn : n ≤ m) :
    coeff n ((stripPf m L₁ H u f + stripPf m L₂ H u' f) -
        (stripPf m L₃ H ũ f + stripPf m L₄ H ũ' f)) = 0 :=
  period_sum_of_translation D D' hp hpm hD hD' hH hL₁ hL₂ hL₃ hL₄ hl₁ hl₂ hl₃ hl₄ hS₁ hS₂ hS₃ hS₄
    hW (coeff_p_stripPf_shift hpm hp _ hE₁ hf) (coeff_p_stripPf_shift hpm hp _ hE₂ hf)
    (coeff_p_stripPf_shift hpm hp _ hE₃ hf) (coeff_p_stripPf_shift hpm hp _ hE₄ hf) hn

end SkewRestorationClock.Domino
