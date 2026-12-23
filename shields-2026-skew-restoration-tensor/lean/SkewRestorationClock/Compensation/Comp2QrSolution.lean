/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2QrSolution.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2QrSel

/-!
# The solution `z^r f` and the positioned projection for one `Q_r`

`exists_Qr_solution`: for a strip `S` and a permanent rise `r` of the union walk of its masks, one
cyclic padded inverse `L'` of the rotated, rise-suppressed selection `(qCols, qRows)` carries, with
`f = cycSig L' 𝓗 0` and `Q_r = cycProj L' 𝓗 f`:

* `f(0) = 1`, `g ∣ r`, `f / û` has no coefficient at a private degree `n ≤ d - 2`;
* the solution `z^r f` has its inputs on the residues `A` and `𝓗 z^r f` on the residues `B` of
  `StripMasks S d`;
* `f` is a cyclic signal of `L'`;
* `P` and `Q_r` agree at every private row `n ≤ d - 2` of every monomial column (`eq:positioned`).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Domino SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewGluing PowerSeries Matrix Finset

open Classical

theorem exists_Qr_solution {m : ℕ} (hp : 0 < m + 1) (S : AnyStrip LambdaField (m + 1) jtSeries)
    {g d : ℕ} (hd : 0 < d) (hgd : g ∣ d) (hdp : d ∣ m + 1)
    (hJ : PrivJoint g d (cycProj S.L jtSeries S.û) ((d : ℤ) - 2)) {r : ℕ}
    (hr : IsRise (walkW d (StripMasks S d).1 (StripMasks S d).2) r) :
    ∃ L' : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField⟦X⟧,
      IsPaddedInverse (phaseMat (m + 1) jtSeries) L'
        (qCols d (StripMasks S d).1 (StripMasks S d).2 m r (m + 1))
        (qRows d (StripMasks S d).2 m r (m + 1)) ∧
      constantCoeff (cycSig L' jtSeries ⟨0, hp⟩) = 1 ∧ g ∣ r ∧
      PrivFree g (d - 2) (cycSig L' jtSeries ⟨0, hp⟩ * S.û⁻¹) ∧
      coeff 0 (cycSig L' jtSeries ⟨0, hp⟩ * S.û⁻¹) ≠ 0 ∧
      IsCycSignal L' jtSeries (cycSig L' jtSeries ⟨0, hp⟩) ∧
      (∀ k, coeff k (X ^ r * cycSig L' jtSeries ⟨0, hp⟩) ≠ 0 → k % d ∈ (StripMasks S d).1) ∧
      (∀ k, coeff k ((jtSeries : LambdaField⟦X⟧) * (X ^ r * cycSig L' jtSeries ⟨0, hp⟩)) ≠ 0 →
        k % d ∈ (StripMasks S d).2) ∧
      ∀ (l n : ℕ), n ≤ d - 2 → ¬ g ∣ n →
        coeff n (cycApply (cycProj S.L jtSeries S.û) (X ^ l)) =
          coeff n (cycApply (cycProj L' jtSeries (cycSig L' jtSeries ⟨0, hp⟩)) (X ^ l)) := by
  obtain ⟨L', hL', hc1, hgr, hPF, hXA, hHB⟩ := exists_Qr_strip_sel hp S hd hgd hdp hJ hr
  have hû0 := S.û_const_ne hp
  have hG0' : constantCoeff (cycSig L' jtSeries ⟨0, hp⟩ * S.û⁻¹) = (constantCoeff S.û)⁻¹ := by
    rw [map_mul, hc1, one_mul, PowerSeries.constantCoeff_inv]
  have hid : ∀ (J : ℕ) (D : DerOn LambdaField) (f : LambdaField⟦X⟧),
      (∀ n, n < J * (m + 1) → coeff n (serD D jtSeries) = coeff n (jtSeries * f)) →
      ∀ n, n ≤ d - 2 → n < J * (m + 1) → ¬ g ∣ n →
        coeff n (cycApply (cycProj S.L jtSeries S.û) f) =
          coeff n (cycApply (cycProj L' jtSeries (cycSig L' jtSeries ⟨0, hp⟩)) f) := by
    intro J D f hvar n hn hnJ hng
    exact positioned_identification hp J D S.isCycSignal (cycSig_isCycSignal hL' ⟨0, hp⟩) hvar hû0
      (G := cycSig L' jtSeries ⟨0, hp⟩ * S.û⁻¹) (by rw [hG0']; exact inv_ne_zero hû0)
      (by rw [mul_assoc, PowerSeries.inv_mul_cancel _ hû0, mul_one]) g (d - 2) hPF n hn hnJ hng
  refine ⟨L', hL', hc1, hgr, hPF, ?_, cycSig_isCycSignal hL' ⟨0, hp⟩, hXA, hHB, ?_⟩
  · rw [coeff_zero_eq_constantCoeff_apply, hG0']
    exact inv_ne_zero hû0
  · intro l n hn hng
    have hdle : d ≤ m + 1 := Nat.le_of_dvd hp hdp
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · have hn0 : n ≠ 0 := fun h => hng (h ▸ dvd_zero g)
      rw [pow_zero, cycProj_cycSig_one hp hL', map_zero]
      rcases strip_P_one hp S with h | h
      · rw [h]; simp
      · rw [h, coeff_one, if_neg hn0]
    · obtain ⟨D, hD⟩ := exists_variation_series (1 * (m + 1)) (X ^ l) (by simp [hl.ne'])
      exact hid 1 D (X ^ l) hD n hn (by omega) hng

end SkewRestorationClock.Compensation
