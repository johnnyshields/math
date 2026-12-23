/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SignedLevels.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.CollectiveDefs
import SkewRestorationClock.Domino.PeriodSumAll

/-!
# Signed levels of an operator on `𝒜`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`): "For an operator `L` on `𝒜`, denote by `L_v(i)` its coefficient of signed degree `v`
at input phase `i`.  Thus in `L z^i` it is the coefficient of physical degree `i + v`, zero if that
degree is negative, with `0 ≤ i < p`.  Extend the input index cyclically."

* `sLevel P v i`: the coefficient of `z^{i%p + v}` in `P z^{i%p}`, for a matrix `P` over `K[[t]]`
  acting on `𝒜` through its phase vector (`cycApply`); `0` if that degree is negative.  It is
  periodic in `i` of period `p` (`sLevel_add_p`).  An upper reach `a` is the signed degree `-a`
  (`sLevel_neg`: the entry `(i - a, i)` of the `t = 0` matrix).
* `Simultaneous q w v i`: a simultaneous entry has input congruent to `w` and output congruent to
  zero modulo `q`.
* `RegularLevel q w P v`: the signed level `P_v` repeats under translation by `q` except on the
  simultaneous residue.
* `ysym`: the symmetrized product `𝒴(f, g)` of `eq:triple`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators PowerSeries

variable {K : Type*} [Field K] {p : ℕ}

/-- **The signed level `P_v(i)`**: the coefficient of physical degree `i % p + v` in
`P z^{i % p}`, zero if that degree is negative. -/
noncomputable def sLevel (P : Matrix (Fin p) (Fin p) K⟦X⟧) (v : ℤ) (i : ℕ) : K :=
  if 0 ≤ ((i % p : ℕ) : ℤ) + v then
    coeff ((((i % p : ℕ) : ℤ) + v).toNat) (cycApply P (X ^ (i % p)))
  else 0

theorem sLevel_add_p (P : Matrix (Fin p) (Fin p) K⟦X⟧) (v : ℤ) (i : ℕ) :
    sLevel P v (i + p) = sLevel P v i := by
  simp [sLevel]

theorem sLevel_zero_matrix (v : ℤ) (i : ℕ) : sLevel (0 : Matrix (Fin p) (Fin p) K⟦X⟧) v i = 0 := by
  unfold sLevel cycApply
  simp [ofPhases_zero]

/-- **An upper reach is a signed level at negative degree**: for `a ≤ i < p`, the level `-a` at
input `i` is the entry `(i - a, i)` of the `t = 0` matrix. -/
theorem sLevel_neg (P : Matrix (Fin p) (Fin p) K⟦X⟧) {a i : ℕ} (hai : a ≤ i) (hip : i < p) :
    sLevel P (-(a : ℤ)) i = constantCoeff (P ⟨i - a, by omega⟩ ⟨i, hip⟩) := by
  have hmod : i % p = i := Nat.mod_eq_of_lt hip
  unfold sLevel
  rw [hmod, if_pos (by omega)]
  have e : ((i : ℤ) + -(a : ℤ)).toNat = i - a := by omega
  rw [e]
  have h := congrArg (coeff 0) (show phase p (cycApply P (X ^ i)) (i - a) =
      P ⟨i - a, by omega⟩ ⟨i, hip⟩ by
    have h1 := congrFun (phaseVec_cycApply P (X ^ i)) ⟨i - a, by omega⟩
    simp only [phaseVec] at h1
    rw [h1]
    have h2 : phaseVec p (X ^ i : K⟦X⟧) = fun l => if l = ⟨i, hip⟩ then 1 else 0 := by
      funext l
      have := phase_X_pow (K := K) (p := p) ⟨i, hip⟩ l
      simpa [phaseVec] using this
    rw [h2]
    simp [Matrix.mulVec, dotProduct])
  rw [coeff_phase] at h
  simp only [zero_mul, zero_add] at h
  rw [h, coeff_zero_eq_constantCoeff_apply]

/-- **Sanity check**: the identity operator has the single signed level `0`, equal to `1`. -/
theorem sLevel_one (hp : 0 < p) (v : ℤ) (i : ℕ) :
    sLevel (1 : Matrix (Fin p) (Fin p) K⟦X⟧) v i = if v = 0 then 1 else 0 := by
  have hc : cycApply (1 : Matrix (Fin p) (Fin p) K⟦X⟧) (X ^ (i % p)) = X ^ (i % p) := by
    unfold cycApply
    rw [Matrix.one_mulVec]
    exact ofPhases_phaseVec hp _
  unfold sLevel
  rw [hc]
  generalize i % p = j
  by_cases h0 : 0 ≤ (j : ℤ) + v
  · rw [if_pos h0, coeff_X_pow]
    by_cases hv : v = 0
    · subst hv; simp
    · have : ((j : ℤ) + v).toNat ≠ j := by omega
      rw [if_neg this, if_neg hv]
  · rw [if_neg h0]
    have hv : v ≠ 0 := by omega
    rw [if_neg hv]

/-- A simultaneous entry of the signed level `v` has input congruent to `w` and output `i + v`
congruent to zero modulo `q`. -/
def Simultaneous (q w : ℕ) (v : ℤ) (i : ℕ) : Prop :=
  (i : ℤ) ≡ w [ZMOD q] ∧ (i : ℤ) + v ≡ 0 [ZMOD q]

/-- **A regular signed level** repeats under translation of the input by `q` except on the
simultaneous residue. -/
def RegularLevel (q w : ℕ) (P : Matrix (Fin p) (Fin p) K⟦X⟧) (v : ℤ) : Prop :=
  ∀ i : ℕ, ¬ Simultaneous q w v i → sLevel P v (i + q) = sLevel P v i

theorem regularLevel_zero (q w : ℕ) (v : ℤ) :
    RegularLevel q w (0 : Matrix (Fin p) (Fin p) K⟦X⟧) v := fun i _ => by
  rw [sLevel_zero_matrix, sLevel_zero_matrix]

/-- The symmetrized product `𝒴(f, g)` of `eq:triple` at the inputs `i, j, l`. -/
def ysym (f g : ℕ → K) (i j l : ℕ) : K :=
  f i * (g j + g l) + f j * (g i + g l) + f l * (g i + g j)

theorem ysym_comm_triple (f g : ℕ → K) (i j l : ℕ) : ysym f g i j l = ysym f g j i l := by
  unfold ysym; ring

end SkewRestorationClock.Domino
