/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2CycOffGrid.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2CycFold
import SkewRestorationClock.Domino.SignedLevels

/-!
# A template at `d` makes the cyclic strip projection `d`-periodic off the `d`-grid

For the cyclic projection `P = cycProj L H û` and a template at `d ∣ p`:

* `cyc_coeff_commutator`: `P (z^d f) - z^d P f` has no coefficient in a degree that is not a
  multiple of `d`;
* `sLevel_period_of_template`: `sLevel P v (i + d) = sLevel P v i` for every signed level `v` and
  every input `i` whose output row `i + v` is not a multiple of `d` (`OffGridPeriodic`).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Domino SkewRestorationClock.Operators PowerSeries Matrix

section OffGrid

variable {K : Type*} [Field K] {N d : ℕ} {A B : Finset ℕ} {H û : K⟦X⟧}
  {L : Matrix (Fin (N * d)) (Fin (N * d)) K⟦X⟧} {C I : Finset (Fin (N * d))}
  {F : Type*} [Field F] [Algebra K⟦X⟧ F]

theorem coeff_eq_phase (p : ℕ) (g : K⟦X⟧) (m : ℕ) :
    coeff m g = coeff (m / p) (phase p g (m % p)) := by
  rw [coeff_phase, Nat.div_add_mod' m p]

/-- **`P (z^d f) - z^d P f` has only grid degrees.** -/
theorem cyc_coeff_commutator (h : CycFold N d A B H û L C I) (hcount : A.card + B.card = d + 1)
    (hinj : Function.Injective (algebraMap K⟦X⟧ F)) (hN : 1 ≤ N) (f : K⟦X⟧) (m : ℕ)
    (hm : ¬ d ∣ m) :
    coeff m (cycApply (cycProj L H û) ((X : K⟦X⟧) ^ d * f)) =
      coeff m ((X : K⟦X⟧) ^ d * cycApply (cycProj L H û) f) := by
  have hd := h.hd
  have hp : 0 < N * d := Nat.mul_pos hN hd
  rw [coeff_eq_phase (N * d) _ m, coeff_eq_phase (N * d) ((X : K⟦X⟧) ^ d * _) m]
  congr 1
  have hk : (m % (N * d)) < N * d := Nat.mod_lt _ hp
  have hkd : ¬ d ∣ (m % (N * d)) := by
    intro hdv
    apply hm
    have e : m = (N * d) * (m / (N * d)) + m % (N * d) := (Nat.div_add_mod m (N * d)).symm
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left d N) _) hdv
  have h1 := cyc_commutator h hcount hinj (phaseVec (N * d) f) ⟨m % (N * d), hk⟩ hkd
  have e1 : phase (N * d) (cycApply (cycProj L H û) ((X : K⟦X⟧) ^ d * f)) (m % (N * d)) =
      (cycProj L H û *ᵥ (phaseMat (N * d) ((X : K⟦X⟧) ^ d) *ᵥ phaseVec (N * d) f))
        ⟨m % (N * d), hk⟩ := by
    have := congrFun (phaseVec_cycApply (cycProj L H û) ((X : K⟦X⟧) ^ d * f))
      ⟨m % (N * d), hk⟩
    rw [phaseVec_mul] at this
    exact this
  have e2 : phase (N * d) ((X : K⟦X⟧) ^ d * cycApply (cycProj L H û) f) (m % (N * d)) =
      (phaseMat (N * d) ((X : K⟦X⟧) ^ d) *ᵥ (cycProj L H û *ᵥ phaseVec (N * d) f))
        ⟨m % (N * d), hk⟩ := by
    have := congrFun (phaseVec_mul (p := N * d) ((X : K⟦X⟧) ^ d) (cycApply (cycProj L H û) f))
      ⟨m % (N * d), hk⟩
    rw [phaseVec_cycApply] at this
    exact this
  rw [e1, e2]
  exact h1

theorem cycApply_X_pow_p {p : ℕ} (hp : 0 < p) (P : Matrix (Fin p) (Fin p) K⟦X⟧) (g : K⟦X⟧) :
    cycApply P ((X : K⟦X⟧) ^ p * g) = (X : K⟦X⟧) ^ p * cycApply P g := by
  have h1 : phaseVec p ((X : K⟦X⟧) ^ p * g) = (X : K⟦X⟧) • phaseVec p g := by
    funext i
    exact phase_X_pow_mul g i.2
  have h2 : phaseVec p (cycApply P ((X : K⟦X⟧) ^ p * g)) =
      phaseVec p ((X : K⟦X⟧) ^ p * cycApply P g) := by
    rw [phaseVec_cycApply, h1, Matrix.mulVec_smul]
    funext i
    rw [Pi.smul_apply, smul_eq_mul]
    have := phase_X_pow_mul (p := p) (cycApply P g) i.2
    simp only [phaseVec]
    rw [this]
    congr 1
    exact (congrFun (phaseVec_cycApply P g) i).symm
  calc cycApply P ((X : K⟦X⟧) ^ p * g)
      = ofPhases p (phaseVec p (cycApply P ((X : K⟦X⟧) ^ p * g))) := (ofPhases_phaseVec hp _).symm
    _ = ofPhases p (phaseVec p ((X : K⟦X⟧) ^ p * cycApply P g)) := by rw [h2]
    _ = (X : K⟦X⟧) ^ p * cycApply P g := ofPhases_phaseVec hp _

/-- **From the coefficient commutator to the signed levels** (`OffGridPeriodic`): if `P (z^d f) -
z^d P f` has only grid degrees then `sLevel P v (i + d) = sLevel P v i` off the grid. -/
theorem sLevel_period_of_commutator {p d : ℕ} (hp : 0 < p) (hd : 0 < d) (hdp : d ∣ p)
    (Q : Matrix (Fin p) (Fin p) K⟦X⟧)
    (hcomm : ∀ (f : K⟦X⟧) (m : ℕ), ¬ d ∣ m →
      coeff m (cycApply Q ((X : K⟦X⟧) ^ d * f)) = coeff m ((X : K⟦X⟧) ^ d * cycApply Q f))
    (v : ℤ) (i : ℕ) (hi : ¬ (d : ℤ) ∣ ((i : ℤ) + v)) :
    sLevel Q v (i + d) = sLevel Q v i := by
  have hdle : d ≤ p := Nat.le_of_dvd hp hdp
  set r := i % p with hr
  have hrp : r < p := Nat.mod_lt _ hp
  have hdiv : (d : ℤ) ∣ (i : ℤ) - r := by
    have e : i = p * (i / p) + r := (Nat.div_add_mod i p).symm
    obtain ⟨q', hq'⟩ := hdp
    refine ⟨q' * ((i / p : ℕ) : ℤ), ?_⟩
    have h1 : (i : ℤ) = (p : ℤ) * ((i / p : ℕ) : ℤ) + r := by exact_mod_cast e
    have hq'' : (p : ℤ) = d * q' := by exact_mod_cast hq'
    calc (i : ℤ) - r = (p : ℤ) * ((i / p : ℕ) : ℤ) := by linarith
      _ = d * (q' * ((i / p : ℕ) : ℤ)) := by rw [hq'']; ring
  have hr' : (i + d) % p = (r + d) % p := by
    have e : i + d = (r + d) + p * (i / p) := by
      have := Nat.div_add_mod i p
      omega
    rw [e, Nat.add_mul_mod_self_left]
  -- the key coefficient identity at degree `m = r + d + v`
  have hnd : ¬ (d : ℤ) ∣ ((r : ℤ) + d + v) := by
    intro h'
    apply hi
    have h2 : (d : ℤ) ∣ (r : ℤ) + d + v + ((i : ℤ) - r) := dvd_add h' hdiv
    have e : (r : ℤ) + d + v + ((i : ℤ) - r) = ((i : ℤ) + v) + d := by ring
    rw [e] at h2
    exact (Int.dvd_add_left (dvd_refl _)).mp h2
  have K1 : ∀ mn : ℕ, (mn : ℤ) = (r : ℤ) + d + v →
      coeff mn (cycApply Q ((X : K⟦X⟧) ^ (r + d))) =
        coeff mn ((X : K⟦X⟧) ^ d * cycApply Q ((X : K⟦X⟧) ^ r)) := by
    intro mn hmn
    have hnd' : ¬ d ∣ mn := by
      intro hdv
      apply hnd
      rw [← hmn]
      exact Int.natCast_dvd_natCast.mpr hdv
    have := hcomm ((X : K⟦X⟧) ^ r) mn hnd'
    rw [← pow_add, show d + r = r + d by ring] at this
    exact this
  unfold sLevel
  rw [← hr] at *
  rw [show (i + d) % p = (r + d) % p from hr']
  by_cases hA : r + d < p
  · rw [Nat.mod_eq_of_lt hA]
    by_cases hm : 0 ≤ (r : ℤ) + d + v
    · obtain ⟨mn, hmn⟩ := Int.eq_ofNat_of_zero_le hm
      have hc : 0 ≤ ((r + d : ℕ) : ℤ) + v := by push_cast; exact hm
      rw [if_pos hc]
      have e1 : (((r + d : ℕ) : ℤ) + v).toNat = mn := by
        have : (((r + d : ℕ) : ℤ) + v) = (mn : ℤ) := by push_cast; omega
        rw [this]; simp
      rw [e1, K1 mn (by omega), coeff_X_pow_mul']
      by_cases h2 : 0 ≤ (r : ℤ) + v
      · rw [if_pos (by omega), if_pos h2]
        have e3 : mn - d = ((r : ℤ) + v).toNat := by omega
        rw [e3]
      · rw [if_neg (by omega), if_neg h2]
    · rw [if_neg (by push_cast; omega), if_neg (by omega)]
  · have hB : p ≤ r + d := by omega
    have hmod : (r + d) % p = r + d - p := by
      have e : r + d = (r + d - p) + p := by omega
      have hlt : r + d - p < p := by omega
      conv_lhs => rw [e, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt hlt
    rw [hmod]
    have hX : (X : K⟦X⟧) ^ (r + d) = (X : K⟦X⟧) ^ p * (X : K⟦X⟧) ^ (r + d - p) := by
      rw [← pow_add]; congr 1; omega
    by_cases hm : 0 ≤ (r : ℤ) + d + v - p
    · obtain ⟨mn, hmn⟩ := Int.eq_ofNat_of_zero_le hm
      have hc : 0 ≤ ((r + d - p : ℕ) : ℤ) + v := by
        have : ((r + d - p : ℕ) : ℤ) = (r : ℤ) + d - p := by omega
        rw [this]; omega
      rw [if_pos hc]
      have e1 : (((r + d - p : ℕ) : ℤ) + v).toNat = mn := by
        have : ((r + d - p : ℕ) : ℤ) = (r : ℤ) + d - p := by omega
        rw [this]; omega
      rw [e1]
      have hK := K1 (mn + p) (by omega)
      rw [hX, cycApply_X_pow_p hp, coeff_X_pow_mul', if_pos (by omega),
        coeff_X_pow_mul', if_pos (by omega)] at hK
      have e2 : mn + p - p = mn := by omega
      rw [e2] at hK
      rw [hK, if_pos (show 0 ≤ (r : ℤ) + v by omega)]
      have e3 : mn + p - d = ((r : ℤ) + v).toNat := by omega
      rw [e3]
    · have hc : ¬ (0 ≤ ((r + d - p : ℕ) : ℤ) + v) := by
        have : ((r + d - p : ℕ) : ℤ) = (r : ℤ) + d - p := by omega
        rw [this]; omega
      rw [if_neg hc]
      by_cases h2 : 0 ≤ (r : ℤ) + v
      · rw [if_pos h2]
        obtain ⟨mn, hmn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (r : ℤ) + d + v by omega)
        have hK := K1 mn hmn.symm
        rw [hX, cycApply_X_pow_p hp, coeff_X_pow_mul', if_neg (by omega),
          coeff_X_pow_mul', if_pos (by omega)] at hK
        have e : mn - d = ((r : ℤ) + v).toNat := by omega
        rw [← e]
        exact hK
      · rw [if_neg h2]

/-- **A template at `d` makes the cyclic strip projection `d`-periodic off the `d`-grid.**
For `d ∣ p = N d`, a cyclic padded inverse `L` of `phaseMat p H` on `(C, I)`, a signal `û` with
`constantCoeff û ≠ 0`, supported on the residues `A` modulo `d` with `H û` supported on the residues
`B` (`C ⊆ residues A`, `I ⊇ residues B^c`), and `|A| + |B| = d + 1`: for every signed level `v` and
every input `i` whose output row `i + v` is not a multiple of `d`,
`sLevel (cycProj L H û) v (i + d) = sLevel (cycProj L H û) v i`. -/
theorem sLevel_period_of_template (h : CycFold N d A B H û L C I)
    (hcount : A.card + B.card = d + 1) (hN : 1 ≤ N) (v : ℤ) (i : ℕ)
    (hi : ¬ (d : ℤ) ∣ ((i : ℤ) + v)) :
    sLevel (cycProj L H û) v (i + d) = sLevel (cycProj L H û) v i := by
  have hinj : Function.Injective (algebraMap K⟦X⟧ (FractionRing K⟦X⟧)) :=
    IsFractionRing.injective _ _
  exact sLevel_period_of_commutator (Nat.mul_pos hN h.hd) h.hd ⟨N, by ring⟩ _
    (fun f m hm => cyc_coeff_commutator h hcount hinj hN f m hm) v i hi

end OffGrid

end SkewRestorationClock.Compensation
