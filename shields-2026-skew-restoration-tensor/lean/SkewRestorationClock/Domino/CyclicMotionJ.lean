/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/CyclicMotionJ.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.CyclicProjMotion
import SkewRestorationClock.Domino.StripMixed

/-!
# The motion of the cyclic strip projection to a higher order in `t`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:lift-horizon`): "the error ideal ... is preserved by multiplication by
nonnegative series and by all these projections".

`DvdJ J M`: every entry of `M` is divisible by `t^J`.  `cycProj_matD_motionJ` is
`cycProj_matD_motion` with the error divisible by `t^J` when `∂𝓗 ≡ 𝓗 f` through degree `J p - 1`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {K : Type*} [Field K] {p : ℕ}

/-- Every entry is divisible by `t^J`. -/
def DvdJ (J : ℕ) (M : Matrix (Fin p) (Fin p) K⟦X⟧) : Prop := ∀ j i, (X : K⟦X⟧) ^ J ∣ M j i

theorem DvdJ.add {J : ℕ} {M N : Matrix (Fin p) (Fin p) K⟦X⟧} (hM : DvdJ J M) (hN : DvdJ J N) :
    DvdJ J (M + N) := fun j i => by rw [Matrix.add_apply]; exact dvd_add (hM j i) (hN j i)

theorem DvdJ.neg {J : ℕ} {M : Matrix (Fin p) (Fin p) K⟦X⟧} (hM : DvdJ J M) : DvdJ J (-M) :=
  fun j i => by rw [Matrix.neg_apply]; exact (dvd_neg).mpr (hM j i)

theorem DvdJ.mul_right {J : ℕ} {M : Matrix (Fin p) (Fin p) K⟦X⟧} (hM : DvdJ J M)
    (N : Matrix (Fin p) (Fin p) K⟦X⟧) : DvdJ J (M * N) := fun j i => by
  rw [Matrix.mul_apply]; exact Finset.dvd_sum fun l _ => Dvd.dvd.mul_right (hM j l) _

theorem DvdJ.mul_left {J : ℕ} {M : Matrix (Fin p) (Fin p) K⟦X⟧} (hM : DvdJ J M)
    (N : Matrix (Fin p) (Fin p) K⟦X⟧) : DvdJ J (N * M) := fun j i => by
  rw [Matrix.mul_apply]; exact Finset.dvd_sum fun l _ => Dvd.dvd.mul_left (hM l i) _

theorem dvdJ_phaseMat_of_phases (hp : 0 < p) (J : ℕ) {r : K⟦X⟧}
    (h : ∀ i : Fin p, (X : K⟦X⟧) ^ J ∣ phase p r i) : DvdJ J (phaseMat p r) := by
  intro j i
  rw [PowerSeries.X_pow_dvd_iff]
  intro n hn
  rw [coeff_phaseMat]
  split_ifs with hle
  · have hm : (n * p + j - i) % p < p := Nat.mod_lt _ hp
    have h1 := (PowerSeries.X_pow_dvd_iff.mp (h ⟨(n * p + j - i) % p, hm⟩)) ((n * p + j - i) / p)
    have hlt : (n * p + j - i) / p < J := by
      rw [Nat.div_lt_iff_lt_mul hp]
      have := j.2
      have : n * p + p ≤ (J - 1) * p + p := by
        have : n ≤ J - 1 := by omega
        nlinarith
      have hJ : (J - 1) * p + p = J * p := by
        obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
        simp [Nat.succ_mul]
      omega
    have h2 := h1 hlt
    rw [coeff_phase] at h2
    have h3 : (n * p + j - i) / p * p + (n * p + j - i) % p = n * p + j - i := by
      rw [mul_comm]; exact Nat.div_add_mod _ _
    rw [h3] at h2
    exact h2
  · rfl

theorem phases_dvdJ_of_coeff (J : ℕ) {s : K⟦X⟧} (h : ∀ n, n < J * p → coeff n s = 0)
    (i : Fin p) : (X : K⟦X⟧) ^ J ∣ phase p s i := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro j hj
  rw [coeff_phase]
  apply h
  have := i.2
  have : j * p + p ≤ (J - 1) * p + p := by
    have : j ≤ J - 1 := by omega
    nlinarith
  have hJ : (J - 1) * p + p = J * p := by
    obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
    simp [Nat.succ_mul]
  omega

/-- **`eq:period-motion` (second formula) for the cyclic strip, modulo `t^J`.** -/
theorem cycProj_matD_motionJ (hp : 0 < p) (J : ℕ) (D : Derivation ℤ K K)
    {L : Matrix (Fin p) (Fin p) K⟦X⟧}
    {C I : Finset (Fin p)} {H û f : K⟦X⟧} (hL : IsPaddedInverse (phaseMat p H) L C I)
    (hsig : IsCycSignal L H û) (hû : constantCoeff û ≠ 0)
    (hvar : ∀ n, n < J * p → coeff n (serD D H) = coeff n (H * f)) :
    ∃ Err : Matrix (Fin p) (Fin p) K⟦X⟧, DvdJ J Err ∧
      matD (serDer D) (cycProj L H û) = motMat (cycProj L H û) f + Err := by
  obtain ⟨ρ, hρ, hq⟩ := cyc_partial_log_mod D J hvar hsig
  set P := cycProj L H û with hP
  set g := cycApply P f with hg
  set q := û⁻¹ * serD D û with hqdef
  set r := q + g with hr
  have hqv : phaseVec p q = -(P *ᵥ phaseVec p f) + ρ := by
    rw [hqdef, mul_comm]; exact hq
  have hrv : phaseVec p r = ρ := by
    rw [hr, phaseVec_add, hqv, hg, phaseVec_cycApply]; abel
  have hMr : DvdJ J (phaseMat p r) := dvdJ_phaseMat_of_phases hp J fun i => by
    have := congrFun hrv i
    simp only [phaseVec] at this
    rw [this]; exact hρ i
  set E : Matrix (Fin p) (Fin p) K⟦X⟧ := phaseMat p (serD D H) - phaseMat p (H * f) with hE
  have hEd : DvdJ J E := by
    rw [hE, ← phaseMat_sub]
    exact dvdJ_phaseMat_of_phases hp J (phases_dvdJ_of_coeff J fun n hn => by
      rw [map_sub, hvar n hn, sub_self])
  have hqM : phaseMat p q = -phaseMat p g + phaseMat p r := by
    rw [← phaseMat_neg, ← phaseMat_add]
    congr 1
    rw [hr]; ring
  have hnE : phaseMat p (serD D H) = phaseMat p H * phaseMat p f + E := by
    rw [hE, phaseMat_mul]; abel
  have hmain := cycProj_matD D hL hû
  rw [← hqdef, hqM] at hmain
  set A := phaseMat p û⁻¹ with hA
  set u := phaseMat p û with hu
  set h := phaseMat p H with hh
  set fm := phaseMat p f with hfm
  have hAu : A * u = 1 := phaseMat_inv_mul hû
  have hCu : u * A = 1 := by rw [hA, hu, phaseMat_comm]; exact hAu
  have c2 : u * fm = fm * u := phaseMat_comm _ _
  have hP' : P = A * L * (h * u) := by rw [hP]; unfold cycProj; rw [phaseMat_mul]
  have hmot : P * fm * (1 - P) = A * L * (h * fm) * (1 - L * h) * u := by
    have key : P * fm * (1 - P) = A * L * (h * fm) * (1 - L * h) * u +
        (A * L * h * (u * fm - fm * u) - A * L * h * (u * fm * A - fm) * L * h * u) := by
      rw [hP']; noncomm_ring
    rw [key, c2]
    have : fm * u * A - fm = 0 := by rw [Matrix.mul_assoc, hCu, Matrix.mul_one, sub_self]
    rw [this]
    simp
  refine ⟨-(phaseMat p r * P) + P * phaseMat p r + A * L * E * (1 - L * h) * u, ?_, ?_⟩
  · exact (((hMr.mul_right P).neg).add (hMr.mul_left P)).add
      (((((hEd.mul_left (A * L)).mul_right _)).mul_right u))
  · rw [hmain, motMat, ← hg, hnE]
    have key : A * L * (h * fm + E) * (1 - L * h) * u =
        A * L * (h * fm) * (1 - L * h) * u + A * L * E * (1 - L * h) * u := by
      noncomm_ring
    rw [key, ← hmot]
    noncomm_ring

end SkewRestorationClock.Domino
