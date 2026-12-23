/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PositionedQr.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2CycLift
import SkewRestorationClock.Compensation.Comp2CycPositioned
import SkewRestorationClock.Domino.PrivateSolution
import SkewRestorationClock.Domino.PrivateCommutator
import SkewRestorationClock.Domino.OrderedMotion2

/-!
# `eq:positioned` for the strip and the rotated, rise-suppressed solve `Q_r`

`prop:private-period`: "Prescribe the input one at one such rise `0 ≤ r < d` ... Since `[z^r] b = 1`,
the response test forces `g ∣ r`.  Hence `G = f_r/u` has only multiples of `g` through `b_*`.
Rotate the union to start at `r`, suppress the input at every permanent rise and restore the unit
input just at zero.  This weak solve has input `f_r` and a normalized projection `Q_r`."

For a strip `S` with joint period `d` (`g ∣ d ∣ p`, `b_* = d - 2`) and a permanent rise `r` of the
union walk of its masks, `positioned_strip` builds the cyclic padded inverse `L'` of the rotated,
rise-suppressed selection (`exists_Qr_inverse_period`, `exists_cyclic_of_finite`) with signal
`û' = cycSig L' 𝓗 0` and proves:

* `û'` has constant coefficient `1` and `z^r û'` is a solution of the repeated union of `S`;
* the response test: `g ∣ r` (`strip_b_vanish`);
* `G = û'/û` has no coefficient at a private degree `n ≤ d - 2`;
* the first line of `eq:positioned`: `P f` and `Q_r f` agree at every private row `n ≤ d - 2`
  (`n < J p`) for every series `f` with `∂ 𝓗 = 𝓗 f` through degree `J p - 1`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Domino SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewGluing PowerSeries Matrix Finset

section Support

variable {K : Type*} [Field K] {p : ℕ}

/-- The cyclic signal at a non-selected phase: only the seat survives. -/
theorem coeff_cycSig_unsel {H : K⟦X⟧} {L : Matrix (Fin p) (Fin p) K⟦X⟧}
    {C I : Finset (Fin p)} (hL : IsPaddedInverse (phaseMat p H) L C I) (s : Fin p) {c : Fin p}
    (hc : c ∉ C) (j : ℕ) :
    coeff (j * p + c) (cycSig L H s) = if j * p + (c : ℕ) = (s : ℕ) then 1 else 0 := by
  have h := congrFun (phaseVec_cycSig L H s) c
  have hL0 : (L *ᵥ (phaseMat p H *ᵥ phaseVec p (X ^ (s : ℕ) : K⟦X⟧))) c = 0 := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero fun i _ => by rw [hL.row_eq_zero c hc i, zero_mul]
  simp only [Pi.sub_apply, hL0, sub_zero] at h
  have h2 := congrArg (coeff j) h
  simp only [phaseVec, coeff_phase, coeff_X_pow] at h2
  exact h2

end Support

theorem mod_add_mod_of_dvd {d p r n : ℕ} (hdp : d ∣ p) :
    (r + n) % d = (r + n % p) % d := by
  obtain ⟨t, rfl⟩ := hdp
  have h := Nat.mod_add_div n (d * t)
  conv_lhs => rw [← h]
  rw [show r + (n % (d * t) + d * t * (n / (d * t))) = (r + n % (d * t)) + d * (t * (n / (d * t)))
    by ring, Nat.add_mul_mod_self_left]

/-- **The rotated, rise-suppressed solve `Q_r` of a strip at a permanent rise `r`.** -/
theorem exists_Qr_strip {m : ℕ} (hp : 0 < m + 1) (S : AnyStrip LambdaField (m + 1) jtSeries)
    {g d : ℕ} (hd : 0 < d) (hgd : g ∣ d) (hdp : d ∣ m + 1)
    (hJ : PrivJoint g d (cycProj S.L jtSeries S.û) ((d : ℤ) - 2)) {r : ℕ}
    (hr : IsRise (walkW d (StripMasks S d).1 (StripMasks S d).2) r) :
    ∃ (L' : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField⟦X⟧) (C' I' : Finset (Fin (m + 1))),
      IsPaddedInverse (phaseMat (m + 1) jtSeries) L' C' I' ∧
      constantCoeff (cycSig L' jtSeries ⟨0, hp⟩) = 1 ∧ g ∣ r ∧
      PrivFree g (d - 2) (cycSig L' jtSeries ⟨0, hp⟩ * S.û⁻¹) := by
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
  refine ⟨L', C', I', hL', ?_⟩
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
  exact ⟨hc1, hgr, hPF⟩

/-- **`eq:positioned`, first line, for a strip and the rotated solve `Q_r`.** -/
theorem positioned_strip {m : ℕ} (hp : 0 < m + 1) (S : AnyStrip LambdaField (m + 1) jtSeries)
    {g d : ℕ} (hd : 0 < d) (hgd : g ∣ d) (hdp : d ∣ m + 1)
    (hJ : PrivJoint g d (cycProj S.L jtSeries S.û) ((d : ℤ) - 2)) {r : ℕ}
    (hr : IsRise (walkW d (StripMasks S d).1 (StripMasks S d).2) r) :
    ∃ (L' : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField⟦X⟧) (C' I' : Finset (Fin (m + 1))),
      IsPaddedInverse (phaseMat (m + 1) jtSeries) L' C' I' ∧
      constantCoeff (cycSig L' jtSeries ⟨0, hp⟩) = 1 ∧ g ∣ r ∧
      PrivFree g (d - 2) (cycSig L' jtSeries ⟨0, hp⟩ * S.û⁻¹) ∧
      ∀ (J : ℕ) (D : DerOn LambdaField) (f : LambdaField⟦X⟧),
        (∀ n, n < J * (m + 1) → coeff n (serD D jtSeries) = coeff n (jtSeries * f)) →
        ∀ n, n ≤ d - 2 → n < J * (m + 1) → ¬ g ∣ n →
          coeff n (cycApply (cycProj S.L jtSeries S.û) f) =
            coeff n (cycApply (cycProj L' jtSeries (cycSig L' jtSeries ⟨0, hp⟩)) f) := by
  obtain ⟨L', C', I', hL', hc1, hgr, hPF⟩ := exists_Qr_strip hp S hd hgd hdp hJ hr
  refine ⟨L', C', I', hL', hc1, hgr, hPF, ?_⟩
  intro J D f hvar n hn hnJ hng
  have hû0 := S.û_const_ne hp
  have hG0' : constantCoeff (cycSig L' jtSeries ⟨0, hp⟩ * S.û⁻¹) = (constantCoeff S.û)⁻¹ := by
    rw [map_mul, hc1, one_mul, PowerSeries.constantCoeff_inv]
  exact positioned_identification hp J D S.isCycSignal (cycSig_isCycSignal hL' ⟨0, hp⟩) hvar hû0
    (G := cycSig L' jtSeries ⟨0, hp⟩ * S.û⁻¹) (by rw [hG0']; exact inv_ne_zero hû0)
    (by rw [mul_assoc, PowerSeries.inv_mul_cancel _ hû0, mul_one]) g (d - 2) hPF n hn hnJ hng

/-- The scalar property of an input-seat strip: `P 1 = 0`. -/
theorem cycProj_cycSig_one {m : ℕ} (hp : 0 < m + 1)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField⟦X⟧} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (phaseMat (m + 1) jtSeries) L C I) (s : Fin (m + 1)) :
    cycApply (cycProj L jtSeries (cycSig L jtSeries s)) 1 = 0 := by
  rw [cycApply_cycProj hp, mul_one]
  have hu : cycSig L jtSeries s = X ^ (s : ℕ) - cycApply L (jtSeries * X ^ (s : ℕ)) := rfl
  have h1 : cycApply L (jtSeries * cycSig L jtSeries s) = 0 := by
    rw [hu, mul_sub]
    have := cycApply_LML hp hL (jtSeries * X ^ (s : ℕ))
    calc cycApply L (jtSeries * X ^ (s : ℕ) -
          jtSeries * cycApply L (jtSeries * X ^ (s : ℕ)))
        = cycApply L (jtSeries * X ^ (s : ℕ)) -
          cycApply L (jtSeries * cycApply L (jtSeries * X ^ (s : ℕ))) :=
          map_sub (cycHom L) _ _
      _ = 0 := by rw [this, sub_self]
  rw [h1, mul_zero]

/-- **`eq:positioned`, first line, on every column.**  The strip `P` and the rotated solve `Q_r`
agree at every private row `n ≤ d - 2` of every monomial column `z^l`, `l ≥ 0`. -/
theorem positioned_strip_columns {m : ℕ} (hp : 0 < m + 1)
    (S : AnyStrip LambdaField (m + 1) jtSeries)
    {g d : ℕ} (hd : 0 < d) (hgd : g ∣ d) (hdp : d ∣ m + 1)
    (hJ : PrivJoint g d (cycProj S.L jtSeries S.û) ((d : ℤ) - 2)) {r : ℕ}
    (hr : IsRise (walkW d (StripMasks S d).1 (StripMasks S d).2) r) :
    ∃ (L' : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField⟦X⟧) (C' I' : Finset (Fin (m + 1))),
      IsPaddedInverse (phaseMat (m + 1) jtSeries) L' C' I' ∧ g ∣ r ∧
      PrivFree g (d - 2) (cycSig L' jtSeries ⟨0, hp⟩ * S.û⁻¹) ∧
      ∀ (l n : ℕ), n ≤ d - 2 → ¬ g ∣ n →
        coeff n (cycApply (cycProj S.L jtSeries S.û) (X ^ l)) =
          coeff n (cycApply (cycProj L' jtSeries (cycSig L' jtSeries ⟨0, hp⟩)) (X ^ l)) := by
  obtain ⟨L', C', I', hL', hc1, hgr, hPF, hid⟩ := positioned_strip hp S hd hgd hdp hJ hr
  refine ⟨L', C', I', hL', hgr, hPF, ?_⟩
  intro l n hn hng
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
