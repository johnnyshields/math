/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/CyclicProjMotion.lean (neutral strip)
import SkewRestorationClock.Domino.PeriodSumAll

/-!
# The motion of the cyclic strip projection

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, `eq:period-motion`, second formula, over `𝒜`).

For a padded inverse `L` of `phaseMat 𝓗`, a unit `û` and any derivation `∂` of the letters, with
`P = M_{1/û} L M_{𝓗 û}` and `q = û⁻¹ ∂û`,

`∂P = P M_q - M_q P + M_{1/û} L M_{∂𝓗} (1 - L M_𝓗) M_û`  (`cycProj_matD`)

as matrices over `K⟦t⟧`.  For `∂𝓗 ≡ 𝓗 f` and `û` a signal this becomes
`∂P = [M_{Pf}, P] + P M_f (1 - P)` up to a matrix with all entries divisible by `t²`
(`cycProj_matD_motion`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators PowerSeries Matrix

variable {K : Type*} [Field K] {p : ℕ}

theorem phaseMat_add (g h : K⟦X⟧) : phaseMat p (g + h) = phaseMat p g + phaseMat p h := by
  ext j i n
  simp only [Matrix.add_apply, map_add, coeff_phaseMat]
  split_ifs <;> simp

theorem phaseMat_neg (g : K⟦X⟧) : phaseMat p (-g) = -phaseMat p g := by
  ext j i n
  simp only [Matrix.neg_apply, map_neg, coeff_phaseMat]
  split_ifs <;> simp

theorem phaseMat_sub (g h : K⟦X⟧) : phaseMat p (g - h) = phaseMat p g - phaseMat p h := by
  rw [sub_eq_add_neg, phaseMat_add, phaseMat_neg, ← sub_eq_add_neg]

theorem phaseMat_comm (g h : K⟦X⟧) : phaseMat p g * phaseMat p h = phaseMat p h * phaseMat p g := by
  rw [← phaseMat_mul, ← phaseMat_mul, mul_comm]

/-- **The exact variation of the cyclic projection.** -/
theorem cycProj_matD (D : Derivation ℤ K K) {L : Matrix (Fin p) (Fin p) K⟦X⟧}
    {C I : Finset (Fin p)} {H û : K⟦X⟧} (hL : IsPaddedInverse (phaseMat p H) L C I)
    (hû : constantCoeff û ≠ 0) :
    matD (serDer D) (cycProj L H û) =
      -(phaseMat p (û⁻¹ * serD D û) * cycProj L H û) +
        cycProj L H û * phaseMat p (û⁻¹ * serD D û) +
        phaseMat p û⁻¹ * L * phaseMat p (serD D H) * (1 - L * phaseMat p H) * phaseMat p û := by
  set A := phaseMat p û⁻¹ with hA
  set u := phaseMat p û with hu
  set h := phaseMat p H with hh
  set n := phaseMat p (serD D H) with hn
  set qq := phaseMat p (û⁻¹ * serD D û) with hqq
  have dA : matD (serDer D) A = -(A * qq) := by
    rw [hA, matD_phaseMat, serD_inv D hû, phaseMat_neg, mul_assoc, phaseMat_mul]
  have dL : matD (serDer D) L = -(L * n * L) := by
    have := hL.matD_eq (serDer D)
    rwa [hh, matD_phaseMat] at this
  have hsB : serD D (H * û) = H * û * (û⁻¹ * serD D û) + û * serD D H := by
    rw [serD_mul]
    linear_combination (-(H * serD D û)) * PowerSeries.mul_inv_cancel û hû
  have dB : matD (serDer D) (h * u) = h * u * qq + u * n := by
    rw [hh, hu, ← phaseMat_mul, matD_phaseMat, hsB, phaseMat_add, phaseMat_mul (H * û),
      phaseMat_mul û (serD D H),
      phaseMat_mul H û]
  have c1 : A * qq = qq * A := phaseMat_comm _ _
  have c2 : u * n = n * u := phaseMat_comm _ _
  unfold cycProj
  rw [phaseMat_mul]
  rw [matD_mul, matD_mul, dA, dL, dB]
  have key : (-(A * qq) * L + A * -(L * n * L)) * (h * u) + A * L * (h * u * qq + u * n) =
      (-(qq * (A * L * (h * u))) + A * L * (h * u) * qq + A * L * n * (1 - L * h) * u) +
        ((qq * A - A * qq) * (L * (h * u)) + A * L * (u * n - n * u)) := by
    noncomm_ring
  rw [key, c1, c2]
  simp only [sub_self, zero_mul, mul_zero, add_zero]
  rfl

/-- Every entry is divisible by `t²`. -/
def Dvd2 (M : Matrix (Fin p) (Fin p) K⟦X⟧) : Prop := ∀ j i, (X : K⟦X⟧) ^ 2 ∣ M j i

theorem Dvd2.add {M N : Matrix (Fin p) (Fin p) K⟦X⟧} (hM : Dvd2 M) (hN : Dvd2 N) :
    Dvd2 (M + N) := fun j i => dvd_add (hM j i) (hN j i)

theorem Dvd2.neg {M : Matrix (Fin p) (Fin p) K⟦X⟧} (hM : Dvd2 M) : Dvd2 (-M) :=
  fun j i => (dvd_neg).mpr (hM j i)

theorem Dvd2.sub {M N : Matrix (Fin p) (Fin p) K⟦X⟧} (hM : Dvd2 M) (hN : Dvd2 N) :
    Dvd2 (M - N) := fun j i => dvd_sub (hM j i) (hN j i)

theorem Dvd2.mul_right {M : Matrix (Fin p) (Fin p) K⟦X⟧} (hM : Dvd2 M)
    (N : Matrix (Fin p) (Fin p) K⟦X⟧) : Dvd2 (M * N) := fun j i => by
  simp only [Matrix.mul_apply]
  exact Finset.dvd_sum fun l _ => Dvd.dvd.mul_right (hM j l) _

theorem Dvd2.mul_left {M : Matrix (Fin p) (Fin p) K⟦X⟧} (hM : Dvd2 M)
    (N : Matrix (Fin p) (Fin p) K⟦X⟧) : Dvd2 (N * M) := fun j i => by
  simp only [Matrix.mul_apply]
  exact Finset.dvd_sum fun l _ => Dvd.dvd.mul_left (hM l i) _

theorem Dvd2.zero : Dvd2 (0 : Matrix (Fin p) (Fin p) K⟦X⟧) := fun _ _ => dvd_zero _

/-- A series whose phases are all divisible by `t²` has a phase matrix with entries divisible by
`t²`. -/
theorem dvd2_phaseMat_of_phases (hp : 0 < p) {r : K⟦X⟧}
    (h : ∀ i : Fin p, (X : K⟦X⟧) ^ 2 ∣ phase p r i) : Dvd2 (phaseMat p r) := by
  intro j i
  rw [PowerSeries.X_pow_dvd_iff]
  intro n hn
  rw [coeff_phaseMat]
  split_ifs with hle
  · have hm : (n * p + j - i) % p < p := Nat.mod_lt _ hp
    have h1 := (PowerSeries.X_pow_dvd_iff.mp (h ⟨(n * p + j - i) % p, hm⟩)) ((n * p + j - i) / p)
    have hlt : (n * p + j - i) / p < 2 := by
      rw [Nat.div_lt_iff_lt_mul hp]
      have := j.2
      have : n * p + p ≤ 1 * p + p := by nlinarith
      omega
    have h2 := h1 hlt
    rw [coeff_phase] at h2
    have h3 : (n * p + j - i) / p * p + (n * p + j - i) % p = n * p + j - i := by
      rw [mul_comm]; exact Nat.div_add_mod _ _
    rw [h3] at h2
    exact h2
  · rfl

theorem phases_dvd_of_coeff {s : K⟦X⟧} (h : ∀ n, n < 2 * p → coeff n s = 0) (i : Fin p) :
    (X : K⟦X⟧) ^ 2 ∣ phase p s i := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro j hj
  rw [coeff_phase]
  apply h
  have := i.2
  have : j * p + p ≤ 1 * p + p := by nlinarith
  omega

theorem phaseVec_add (a b : K⟦X⟧) : phaseVec p (a + b) = phaseVec p a + phaseVec p b := by
  funext j
  ext n
  simp [phaseVec, coeff_phase]

/-- The motion matrix `[M_{P f}, P] + P M_f (1 - P)`. -/
noncomputable def motMat (P : Matrix (Fin p) (Fin p) K⟦X⟧) (f : K⟦X⟧) :
    Matrix (Fin p) (Fin p) K⟦X⟧ :=
  phaseMat p (cycApply P f) * P - P * phaseMat p (cycApply P f) + P * phaseMat p f * (1 - P)

/-- **`eq:period-motion` (second formula) for the cyclic strip, modulo `t²`.** -/
theorem cycProj_matD_motion (hp : 0 < p) (D : Derivation ℤ K K) {L : Matrix (Fin p) (Fin p) K⟦X⟧}
    {C I : Finset (Fin p)} {H û f : K⟦X⟧} (hL : IsPaddedInverse (phaseMat p H) L C I)
    (hsig : IsCycSignal L H û) (hû : constantCoeff û ≠ 0)
    (hvar : ∀ n, n < 2 * p → coeff n (serD D H) = coeff n (H * f)) :
    ∃ Err : Matrix (Fin p) (Fin p) K⟦X⟧, Dvd2 Err ∧
      matD (serDer D) (cycProj L H û) = motMat (cycProj L H û) f + Err := by
  obtain ⟨ρ, hρ, hq⟩ := cyc_partial_log_mod D 2 (by simpa using hvar) hsig
  set P := cycProj L H û with hP
  set g := cycApply P f with hg
  set q := û⁻¹ * serD D û with hqdef
  set r := q + g with hr
  have hqv : phaseVec p q = -(P *ᵥ phaseVec p f) + ρ := by
    rw [hqdef, mul_comm]; exact hq
  have hrv : phaseVec p r = ρ := by
    rw [hr, phaseVec_add, hqv, hg, phaseVec_cycApply]; abel
  have hMr : Dvd2 (phaseMat p r) := dvd2_phaseMat_of_phases hp fun i => by
    have := congrFun hrv i
    simp only [phaseVec] at this
    rw [this]; exact hρ i
  set E : Matrix (Fin p) (Fin p) K⟦X⟧ := phaseMat p (serD D H) - phaseMat p (H * f) with hE
  have hEd : Dvd2 E := by
    rw [hE, ← phaseMat_sub]
    exact dvd2_phaseMat_of_phases hp (phases_dvd_of_coeff fun n hn => by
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
