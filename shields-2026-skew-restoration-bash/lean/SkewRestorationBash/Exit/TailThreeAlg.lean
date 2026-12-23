/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TailThreeFlags

/-!
# The algebra of the shifted unit at `a = C + 3`

If the two bordered Schur complements `χ_P` of the common prefix and `χ_T` of the fixed tail
coincide at a common top label, and a prime `g` divides the determinant of the tail but not that of
the prefix, we reach a contradiction: cross multiplication gives
`s_P κ_T = ± s_T κ_P`, where `g ∣ κ_T`, `g ∤ κ_P`, and `g ∤ s_T` because the irreducible connected
whole `s_T` has positive degree in the top raw while `g` divides a determinant free of it.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewRibbonPeriod SkewRibbonPeriod.Response SkewGluing Polynomial MvPolynomial

/-- **The valuation contradiction.** -/
theorem shift_contradiction_alg {n m : ℕ} {Ip Cp : Fin n → ℤ} {It Ct : Fin m → ℤ}
    (hIp : StrictAnti Ip) (hCp : StrictAnti Cp) (hlep : ∀ i, Cp i ≤ Ip i) (hposp : ∀ j, 0 < Cp j)
    (hIt : StrictAnti It) (hCt : StrictAnti Ct) (hlet : ∀ i, Ct i ≤ It i) (hpost : ∀ j, 0 < Ct j)
    {c : ℤ} (hcp : ∀ i, Ip i < c) (hct : ∀ i, It i < c) (hc0 : 0 < c) {g : Lambda}
    (hg : Prime g) (hgT : g ∣ (jtMatrix It Ct).det) (hgP : ¬ g ∣ (jtMatrix Ip Cp).det)
    (heq : srcF Ip Cp c = srcF It Ct c) : False := by
  obtain ⟨sP, NP, hirrP, hNP, -, -, hP⟩ := forest_chi hIp hCp hlep hposp hcp hc0
  obtain ⟨sT, NT, hirrT, hNT, hdegT, hdegκT, hT⟩ := forest_chi hIt hCt hlet hpost hct hc0
  have hNN : NP = NT := PNat.coe_injective (by exact_mod_cast hNP.trans hNT.symm)
  subst hNN
  have hκT := jt_det_ne_zero hIt hCt hlet
  have hκP := jt_det_ne_zero hIp hCp hlep
  have hι : Function.Injective (iota : Lambda → LamK) := IsFractionRing.injective Lambda LamK
  -- cross multiplication
  have hcross : sP * ((-1) ^ m * (jtMatrix It Ct).det) = sT * ((-1) ^ n * (jtMatrix Ip Cp).det) := by
    apply hι
    have e1 : iota (sP * ((-1) ^ m * (jtMatrix It Ct).det)) =
        iota sP * iota ((-1) ^ m * (jtMatrix It Ct).det) := map_mul _ _ _
    have e2 : iota (sT * ((-1) ^ n * (jtMatrix Ip Cp).det)) =
        iota sT * iota ((-1) ^ n * (jtMatrix Ip Cp).det) := map_mul _ _ _
    rw [e1, e2, ← hP, ← hT, heq]
    ring
  have hgdvd : g ∣ sT * ((-1) ^ n * (jtMatrix Ip Cp).det) := by
    rw [← hcross]
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_left hgT _) sP
  have hunit : IsUnit ((-1 : Lambda) ^ n) := (isUnit_one.neg).pow n
  rcases hg.dvd_or_dvd hgdvd with h1 | h2
  · -- `g` divides the connected whole of the tail completion: impossible by the top degree
    have hdegg : g.degreeOf NP = 0 := by
      by_contra hne
      exact hκT (Faithful.eq_zero_of_dvd_of_degreeOf NP (Nat.one_le_iff_ne_zero.mpr hne) hdegκT hgT)
    obtain ⟨t, ht⟩ := h1
    have hsT0 : sT ≠ 0 := hirrT.ne_zero
    have ht0 : t ≠ 0 := right_ne_zero_of_mul (ht ▸ hsT0)
    rcases hirrT.isUnit_or_isUnit ht with hgu | htu
    · exact hg.not_unit hgu
    · obtain ⟨u, hu⟩ := htu.exists_right_inv
      have hu0 : u ≠ 0 := right_ne_zero_of_mul (by rw [hu]; exact one_ne_zero : t * u ≠ 0)
      have h0 : t.degreeOf NP + u.degreeOf NP = 0 := by
        rw [← degreeOf_mul_eq ht0 hu0, hu]
        simp
      have hdt : t.degreeOf NP = 0 := by omega
      have := hdegT
      rw [ht, degreeOf_mul_eq hg.ne_zero ht0, hdegg, hdt] at this
      omega
  · exact hgP ((hunit.dvd_mul_left).mp h2)

end SkewRestorationBash
