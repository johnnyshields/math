/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2QrSel.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2PositionedQr
import SkewRestorationClock.Domino.PrivateSolution
import SkewRestorationClock.Domino.PrivateCommutator
import SkewRestorationClock.Domino.OrderedMotion2

/-!
# The solution `z^r û'` with its masks and the explicit selection

`exists_Qr_strip_sel` is `exists_Qr_strip_masks` with the selection `qCols`, `qRows` of the padded inverse named;
it is `exists_Qr_strip` together with the two support statements of the
solution `X = z^r û'` of the repeated union of a strip (`û' = cycSig L' 𝓗 0` for the cyclic padded
inverse `L'` of the rotated, rise-suppressed selection): its inputs lie on the residues `A` and
`𝓗 X` on the residues `B` of `StripMasks S d`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Domino SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewGluing PowerSeries Matrix Finset

open Classical

/-- **The rotated, rise-suppressed solve `Q_r` of a strip, with the masks of the solution `z^r û'`.** -/
theorem exists_Qr_strip_sel {m : ℕ} (hp : 0 < m + 1) (S : AnyStrip LambdaField (m + 1) jtSeries)
    {g d : ℕ} (hd : 0 < d) (hgd : g ∣ d) (hdp : d ∣ m + 1)
    (hJ : PrivJoint g d (cycProj S.L jtSeries S.û) ((d : ℤ) - 2)) {r : ℕ}
    (hr : IsRise (walkW d (StripMasks S d).1 (StripMasks S d).2) r) :
    ∃ L' : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField⟦X⟧,
      IsPaddedInverse (phaseMat (m + 1) jtSeries) L'
        (qCols d (StripMasks S d).1 (StripMasks S d).2 m r (m + 1))
        (qRows d (StripMasks S d).2 m r (m + 1)) ∧
      constantCoeff (cycSig L' jtSeries ⟨0, hp⟩) = 1 ∧ g ∣ r ∧
      PrivFree g (d - 2) (cycSig L' jtSeries ⟨0, hp⟩ * S.û⁻¹) ∧
      (∀ k, coeff k (X ^ r * cycSig L' jtSeries ⟨0, hp⟩) ≠ 0 → k % d ∈ (StripMasks S d).1) ∧
      (∀ k, coeff k ((jtSeries : LambdaField⟦X⟧) * (X ^ r * cycSig L' jtSeries ⟨0, hp⟩)) ≠ 0 →
        k % d ∈ (StripMasks S d).2) := by
  classical
  set A := (StripMasks S d).1 with hA
  set B := (StripMasks S d).2 with hB
  have hdle : d ≤ m + 1 := Nat.le_of_dvd hp hdp
  have hfirst := walkW_first_pos_strip hp S hd hdle
  obtain ⟨q, hq⟩ := id hdp
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; omega
    · exact h
  have hqd : q * d = m + 1 := by rw [hq, mul_comm]
  obtain ⟨Lf, hLf⟩ := exists_Qr_inverse_period d A B hd hfirst hr (m := m) hq1 hqd.le
  rw [hqd] at hLf
  set C' := qCols d A B m r (m + 1) with hC'
  set I' := qRows d B m r (m + 1) with hI'
  have hcard := card_eq_of_paddedInverse hLf
  obtain ⟨L', hL'⟩ := exists_cyclic_of_finite hcard hLf
  refine ⟨L', hL', ?_⟩
  set s : Fin (m + 1) := ⟨0, hp⟩ with hs
  set û' := cycSig L' jtSeries s with hû'
  have hmemC : ∀ k : Fin (m + 1),
      k ∈ C' ↔ (r + k) % d ∈ A ∧ ¬ IsRise (walkW d A B) (r + k) := by
    intro k
    have hk : (k : ℕ) ≤ m := Nat.lt_succ_iff.mp k.2
    simp [hC', qCols, hk]
  have hmemI : ∀ k : Fin (m + 1), k ∈ I' ↔ (r + k) % d ∉ B := by
    intro k
    have hk : (k : ℕ) ≤ m := Nat.lt_succ_iff.mp k.2
    simp [hI', qRows, hk]
  have h0C : s ∉ C' := by rw [hmemC]; simp [hs, hr]
  have hc1 : constantCoeff û' = 1 := by
    show constantCoeff (cycSig L' jtSeries s) = 1
    rw [← coeff_zero_eq_constantCoeff_apply]
    have := coeff_cycSig_unsel hL' s h0C 0
    simpa [hs] using this
  have hmd : ∀ n, n / (m + 1) * (m + 1) + n % (m + 1) = n := fun n =>
    Nat.div_add_mod' n (m + 1)
  have hsupp : ∀ n, coeff n û' ≠ 0 →
      n = 0 ∨ (⟨n % (m + 1), Nat.mod_lt _ hp⟩ : Fin (m + 1)) ∈ C' := by
    intro n hn
    by_cases hc : (⟨n % (m + 1), Nat.mod_lt _ hp⟩ : Fin (m + 1)) ∈ C'
    · exact Or.inr hc
    · left
      have := coeff_cycSig_unsel hL' s hc (n / (m + 1))
      simp only [hmd n] at this
      by_contra hn0
      apply hn
      rw [this, if_neg]
      simpa [hs] using hn0
  have hXA : ∀ k, coeff k (X ^ r * û') ≠ 0 → k % d ∈ A := by
    intro k hk
    rw [coeff_X_pow_mul'] at hk
    split_ifs at hk with hrk
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hrk
      have hn : coeff n û' ≠ 0 := by simpa using hk
      rcases hsupp n hn with h0 | hc
      · subst h0; simpa using (isRise_walkW_mem d A B hr).1
      · have := ((hmemC _).1 hc).1
        rw [mod_add_mod_of_dvd hdp]; exact this
    · exact absurd rfl hk
  have hHB : ∀ k, coeff k ((jtSeries : LambdaField⟦X⟧) * (X ^ r * û')) ≠ 0 → k % d ∈ B := by
    intro k hk
    rw [show (jtSeries : LambdaField⟦X⟧) * (X ^ r * û') = X ^ r * (jtSeries * û') by ring,
      coeff_X_pow_mul'] at hk
    split_ifs at hk with hrk
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hrk
      have hn : coeff n (jtSeries * û') ≠ 0 := by simpa using hk
      by_contra hB'
      apply hn
      have hi : (⟨n % (m + 1), Nat.mod_lt _ hp⟩ : Fin (m + 1)) ∈ I' := by
        rw [hmemI]
        show (r + n % (m + 1)) % d ∉ B
        rwa [← mod_add_mod_of_dvd hdp]
      have := cycSig_vanish hL' s hi (n / (m + 1))
      simpa only [hmd n] using this
    · exact absurd rfl hk
  have hû0 := S.û_const_ne hp
  have hbv : ∀ i, ¬ g ∣ i → (i : ℤ) - r ≤ (d : ℤ) - 2 → coeff i ((X ^ r * û') * S.û⁻¹) = 0 := by
    intro i hi hir
    exact strip_b_vanish hp S hd hgd hdp hJ (X ^ r * û') û' rfl hXA hHB (by exact_mod_cast hi) hir
  have hG0' : constantCoeff (û' * S.û⁻¹) = (constantCoeff S.û)⁻¹ := by
    rw [map_mul, hc1, one_mul, PowerSeries.constantCoeff_inv]
  have hgr : g ∣ r := by
    by_contra hgr
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [zero_dvd_iff] at hgd
      omega
    have hg1 : g ≠ 1 := by rintro rfl; exact hgr (one_dvd _)
    have hd2 : 2 ≤ d := by have := Nat.le_of_dvd hd hgd; omega
    have := hbv r hgr (by omega)
    rw [mul_assoc, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      coeff_zero_eq_constantCoeff_apply, hG0'] at this
    exact inv_ne_zero hû0 this
  have hPF : PrivFree g (d - 2) (û' * S.û⁻¹) := by
    intro n hn hng
    have hd2 : 2 ≤ d := by
      by_contra h
      have h1 : d = 1 := by omega
      subst h1
      rw [Nat.dvd_one] at hgd
      subst hgd
      exact hng (one_dvd _)
    have := hbv (r + n) (fun h => hng ((Nat.dvd_add_right hgr).1 h)) (by omega)
    rw [mul_assoc, coeff_X_pow_mul', if_pos (by omega), show r + n - r = n by omega] at this
    exact this
  exact ⟨hc1, hgr, hPF, hXA, hHB⟩

end SkewRestorationClock.Compensation
