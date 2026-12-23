/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrivateAssemble.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2QrSolution
import SkewRestorationClock.Domino.PrivateGPres
import SkewRestorationClock.Domino.PrivateStripBracket

/-!
# `prop:private-period`: the closing cases for a strip, from the rotated solve

The cases `e(0) = d` and `d ≥ 3m` of the closing proof, with the rise data (the solution
`z^r û'`, its masks, `PrivFree`, `Positioned`) taken from `Compensation.exists_Qr_solution`; and the
`Λ`-vanishing of `lem:two-input` for that same `L'`.

* `bracketData_of_Qr`: `BracketData` for `P` against `Q_r` from `Positioned` and the padded inverse.
* `e0_ne_of_rise`: a rise `0 < r < d` excludes `e(0) = d`.
* `no_second_rise_three_sol`: for `d ≥ 3m`, a rise `0 < r < d` is impossible.  The Euler weights of
  `S.û` (`strip_hat_hom`) and of `û'` (`cycSig_zero_hom`) give the weight of `G` (`gweight_of`).
* `strip_lam_zero_sol`: for the `L'` of `exists_Qr_solution`, `Λ(k, j) = 0` for `0 < k ≤ j < M` and
  the preservation for every `j > 0`, in both cases of `eq:private-square`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix
  SkewRestorationClock.Compensation

theorem bracketData_of_Qr {m : ℕ} (hp : 0 < m + 1) (S : AnyStrip LambdaField (m + 1) jtSeries)
    {g d : ℕ} (hdle : d ≤ m + 1)
    {L' : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField⟦X⟧} {C' I' : Finset (Fin (m + 1))}
    (hL' : IsPaddedInverse (phaseMat (m + 1) jtSeries) L' C' I')
    (hc1 : constantCoeff (cycSig L' jtSeries ⟨0, hp⟩) = 1)
    (hpos : Positioned (cycProj S.L jtSeries S.û)
      (cycProj L' jtSeries (cycSig L' jtSeries ⟨0, hp⟩)) g (d - 2)) :
    BracketData (cycProj S.L jtSeries S.û)
      (cycProj L' jtSeries (cycSig L' jtSeries ⟨0, hp⟩)) g (d - 2) := by
  have hû0 := S.û_const_ne hp
  have hc1' : constantCoeff (cycSig L' jtSeries ⟨0, hp⟩) ≠ 0 := by rw [hc1]; exact one_ne_zero
  have hSL : ∃ C I : Finset (Fin (m + 1)), IsPaddedInverse (phaseMat (m + 1) jtSeries) S.L C I := by
    cases S with
    | inp S => exact ⟨_, _, S.hL⟩
    | out S => exact ⟨_, _, S.hL⟩
  obtain ⟨C, I, hL⟩ := hSL
  refine bracketData_of_motion hp hpos ?_
    (motMat_one (cycProj_idem hL hû0) (strip_P_one hp S))
    (motMat_one (cycProj_idem hL' hc1') (Or.inl (cycProj_cycSig_one hp hL' ⟨0, hp⟩)))
  intro j hj
  obtain ⟨D, hD⟩ := exists_variation_series (1 * (m + 1)) (X ^ j) (by simp [hj.ne'])
  obtain ⟨EP, hEPd, hEP⟩ := cycProj_matD_motionJ hp 1 D hL S.isCycSignal hû0 hD
  obtain ⟨EQ, hEQd, hEQ⟩ := cycProj_matD_motionJ hp 1 D hL' (cycSig_isCycSignal hL' ⟨0, hp⟩) hc1' hD
  exact ⟨D, EP, EQ, hEP, hEQ, fun i' hi' x => coeff_cycApply_dvdJ_all hp hEPd (by omega) x,
    fun i' hi' x => coeff_cycApply_dvdJ_all hp hEQd (by omega) x⟩

/-- **`e(0) = d` is impossible when a second rise exists.** -/
theorem e0_ne_of_rise {m : ℕ} (hp : 0 < m + 1) (S : AnyStrip LambdaField (m + 1) jtSeries)
    {g d r : ℕ} (hd : 0 < d) (hgd : g ∣ d) (hdp : d ∣ m + 1)
    (hJ : PrivJoint g d (cycProj S.L jtSeries S.û) ((d : ℤ) - 2))
    (hr : IsRise (walkW d (StripMasks S d).1 (StripMasks S d).2) r) (hg2 : 2 ≤ g) (hr0 : 0 < r)
    (hrd : r < d) : eN g (cycProj S.L jtSeries S.û) 0 ≠ d := by
  obtain ⟨L', hL', hc1, hgr, hPF, hG0, hsig, hXA, hHB, hpos⟩ :=
    exists_Qr_solution hp S hd hgd hdp hJ hr
  have hdle : d ≤ m + 1 := Nat.le_of_dvd hp hdp
  exact eN_zero_ne hp S hd hgd hdp (by omega) hgr hJ _ hXA hHB hPF hG0 hg2 hr0 hrd

/-- **No second rise for `d ≥ 3m`.** -/
theorem no_second_rise_three_sol {m : ℕ} (hp : 0 < m + 1)
    (S : AnyStrip LambdaField (m + 1) jtSeries)
    {g d r : ℕ} (hd : 0 < d) (hgd : g ∣ d) (hdp : d ∣ m + 1)
    (hJ : PrivJoint g d (cycProj S.L jtSeries S.û) ((d : ℤ) - 2))
    (hr : IsRise (walkW d (StripMasks S d).1 (StripMasks S d).2) r) (hr0 : 0 < r) (hrd : r < d)
    {T vs μ : ℕ} (hT : T + 1 = vs) (hvm : vs + 1 < μ) (hmd : μ ∣ d) (h3 : 3 * μ ≤ d)
    (hM : eLev g (cycProj S.L jtSeries S.û) (T : ℤ) = μ)
    (hV : eLev g (cycProj S.L jtSeries S.û) (vs : ℤ) = d) : False := by
  obtain ⟨L', hL', hc1, hgr, hPF, hG0, hsig, hXA, hHB, hpos⟩ :=
    exists_Qr_solution hp S hd hgd hdp hJ hr
  have hdle : d ≤ m + 1 := Nat.le_of_dvd hp hdp
  have hpos' : Positioned (cycProj S.L jtSeries S.û)
      (cycProj L' jtSeries (cycSig L' jtSeries ⟨0, hp⟩)) g (d - 2) :=
    fun k i hig hib => hpos k i hib hig
  have hbr := bracketData_of_Qr hp S hdle
    (C' := qCols d (StripMasks S d).1 (StripMasks S d).2 m r (m + 1))
    (I' := qRows d (StripMasks S d).2 m r (m + 1)) hL' hc1 hpos'
  exact no_second_rise_three_final hp S hd hgd hdp (by omega) hgr hr0 hrd hJ hL' _ rfl hc1 hpos'
    hbr hXA hHB hPF hG0 hT hvm hmd h3 hM hV
    (fun n hn1 hnd => gweight_of hp S (cycSig_zero_hom hp hL') n (by omega))

/-- **`lem:two-input` for the `L'` of `exists_Qr_solution`** (`T + 2 ≤ M`, `M = e(T)`), in either case
of `eq:private-square`: `Λ(k, j) = 0` for `0 < k ≤ j < M`, and for every `j > 0` a retained nonzero
`Λ(k, j)` preserves every private level `v ≤ T` with `k + v ≤ T + 1`. -/
theorem strip_lam_zero_sol {m : ℕ} (hp : 0 < m + 1) (S : AnyStrip LambdaField (m + 1) jtSeries)
    {g d r : ℕ} (hd : 0 < d) (hgd : g ∣ d) (hdp : d ∣ m + 1)
    (hJ : PrivJoint g d (cycProj S.L jtSeries S.û) ((d : ℤ) - 2))
    (hr : IsRise (walkW d (StripMasks S d).1 (StripMasks S d).2) r) {T M : ℕ}
    (hTd : (T : ℤ) ≤ (d : ℤ) - 2) (hTM : T + 2 ≤ M)
    (hM : eLev g (cycProj S.L jtSeries S.û) (T : ℤ) = M)
    (hcase : 2 * M - 2 + T ≤ d - 2 ∨ (1 ≤ T ∧ ∃ f : ℕ,
      eLev g (cycProj S.L jtSeries S.û) ((T : ℤ) - 1) = f ∧ T < f ∧ f < M ∧ 2 * M - 2 ≤ d - 2)) :
    ∃ L' : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField⟦X⟧,
      IsPaddedInverse (phaseMat (m + 1) jtSeries) L'
        (qCols d (StripMasks S d).1 (StripMasks S d).2 m r (m + 1))
        (qRows d (StripMasks S d).2 m r (m + 1)) ∧ g ∣ r ∧
      (∀ k j : ℕ, 0 < k → k ≤ j → j < M →
        lamEnt (cycProj S.L jtSeries S.û) (cycProj L' jtSeries (cycSig L' jtSeries ⟨0, hp⟩)) k j
          = 0) ∧
      ∀ (j k : ℕ), 0 < j → g ∣ k → k ≤ d - 2 →
        lamEnt (cycProj S.L jtSeries S.û) (cycProj L' jtSeries (cycSig L' jtSeries ⟨0, hp⟩)) k j
          ≠ 0 → ∀ v : ℤ, v ≤ T → (k : ℤ) + v ≤ T + 1 →
        LevelPer g (cycProj S.L jtSeries S.û) v k := by
  obtain ⟨L', hL', hc1, hgr, hPF, hG0, hsig, hXA, hHB, hpos⟩ :=
    exists_Qr_solution hp S hd hgd hdp hJ hr
  have hdle : d ≤ m + 1 := Nat.le_of_dvd hp hdp
  have hpos' : Positioned (cycProj S.L jtSeries S.û)
      (cycProj L' jtSeries (cycSig L' jtSeries ⟨0, hp⟩)) g (d - 2) :=
    fun k i hig hib => hpos k i hib hig
  have hbr := bracketData_of_Qr hp S hdle
    (C' := qCols d (StripMasks S d).1 (StripMasks S d).2 m r (m + 1))
    (I' := qRows d (StripMasks S d).2 m r (m + 1)) hL' hc1 hpos'
  have hne : ∃ c, IsJoint g (cycProj S.L jtSeries S.û) (T : ℤ) c :=
    ⟨d, hd, hgd, privJoint_mono hTd hJ⟩
  have hL := leastJoint_of_eLev hne
  rw [hM] at hL
  have hstep := Compensation.costStep_fourier (P := cycProj S.L jtSeries S.û)
    (Q := cycProj L' jtSeries (cycSig L' jtSeries ⟨0, hp⟩)) (g := g) (m := M) (T := T)
    (b := d - 2) hp hL
  have hIH : CostIH (cycProj S.L jtSeries S.û) (cycProj L' jtSeries (cycSig L' jtSeries ⟨0, hp⟩))
      g M T (d - 2) ((T : ℤ) + 1) := by
    rcases hcase with hb | ⟨hT1, f, hfe, hTf, hfM, hb⟩
    · exact cost_induction hp hL hpos' hbr hb hstep
    · exact cost_induction_case2 hp hL hpos' hbr hT1 hfe hTf hfM hb hstep
  have hMb : M + T ≤ d - 2 := by
    rcases hcase with hb | ⟨hT1, f, hfe, hTf, hfM, hb⟩ <;> omega
  refine ⟨L', hL', hgr, fun k j hk0 hkj hj => lam_zero_of_le hL hpos' (by omega) hIH hk0 hkj hj, ?_⟩
  intro j k hj0 hgk hkb hne' v hv hkv
  exact lam_preserves_all hp hL hpos' hbr hTM hMb hIH hj0 hgk hkb hne' hv hkv

/-- **The weight of `G` for every cyclic padded inverse** (the shape `hW` of the final assembly). -/
theorem gweight_all {p : ℕ} (hp0 : 0 < p) (S : AnyStrip LambdaField p jtSeries) :
    ∀ (d : ℕ) (hp : 0 < p) (L' : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (C' I' : Finset (Fin p)),
      IsPaddedInverse (phaseMat p jtSeries) L' C' I' → d ≤ p →
      GWeight p d (cycSig L' jtSeries ⟨0, hp⟩ * S.û⁻¹) := by
  intro d hp L' C' I' hL' hdp n hn1 hnd
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  exact gweight_of hp S (cycSig_zero_hom hp hL') n (by omega)

/-- **The closing case split for a second rise.**  At the minimal fixed point (`e(d - 2) = d`, no
proper `g ∣ c ∣ d` with `e(c - 2) ∣ c`), a second rise `0 < r < d` forces `e(0) ≠ d` and, with
`v_*`, `m = e(v_* - 1)`, `u_*` of `closing_arith`, `d = 2m`: the cases `e(0) = d` and `d ≥ 3m` are
excluded. -/
theorem second_rise_d2m {m : ℕ} (hp : 0 < m + 1) (S : AnyStrip LambdaField (m + 1) jtSeries)
    {g d r : ℕ} (hd : 0 < d) (hgd : g ∣ d) (hdp : d ∣ m + 1) (hg2 : 2 ≤ g)
    (hJ : PrivJoint g d (cycProj S.L jtSeries S.û) ((d : ℤ) - 2))
    (hfix : eN g (cycProj S.L jtSeries S.û) (d - 2) = d)
    (hmin : ∀ c : ℕ, g ∣ c → c ∣ d → c < d → ¬ eN g (cycProj S.L jtSeries S.û) (c - 2) ∣ c)
    (hr : IsRise (walkW d (StripMasks S d).1 (StripMasks S d).2) r) (hr0 : 0 < r) (hrd : r < d) :
    ∃ vs μ us : ℕ, 1 ≤ vs ∧ eN g (cycProj S.L jtSeries S.û) vs = d ∧
      (∀ v < vs, eN g (cycProj S.L jtSeries S.û) v ≠ d) ∧
      μ = eN g (cycProj S.L jtSeries S.û) (vs - 1) ∧ μ ∣ d ∧ μ < d ∧ g ∣ μ ∧
      eN g (cycProj S.L jtSeries S.û) us = μ ∧
      (∀ v < us, eN g (cycProj S.L jtSeries S.û) v ≠ μ) ∧ us < vs ∧ vs + 1 < μ ∧
      (0 < us → us < eN g (cycProj S.L jtSeries S.û) (us - 1)) ∧ d = 2 * μ := by
  have h0 := e0_ne_of_rise hp S hd hgd hdp hJ hr hg2 hr0 hrd
  obtain ⟨vs, μ, us, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    closing_arith hd hgd hg2 hJ hfix hmin h0
  refine ⟨vs, μ, us, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ?_⟩
  by_contra hne
  obtain ⟨c, hc⟩ := h5
  have hc2 : 2 ≤ c := by
    rcases Nat.lt_or_ge c 2 with h | h
    · interval_cases c <;> omega
    · exact h
  have h3m : 3 * μ ≤ d := by
    rcases Nat.lt_or_ge c 3 with h | h
    · have : c = 2 := by omega
      exact absurd (by rw [hc, this]; ring) hne
    · rw [hc]; nlinarith
  exact no_second_rise_three_sol hp S hd hgd hdp hJ hr hr0 hrd (T := vs - 1) (vs := vs) (μ := μ)
    (by omega) h11 ⟨c, hc⟩ h3m (by rw [h4]; rfl) h2

end SkewRestorationClock.Domino
