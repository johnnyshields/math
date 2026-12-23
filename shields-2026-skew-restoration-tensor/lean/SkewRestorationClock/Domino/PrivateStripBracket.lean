/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrivateStripBracket.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2PositionedQr
import SkewRestorationClock.Domino.PrivateRows
import SkewRestorationClock.Domino.PrivateCost
import SkewRestorationClock.Domino.PrivateCost2
import SkewRestorationClock.Domino.PrivateWide
import SkewRestorationClock.Domino.StripMixed
import SkewRestorationClock.Compensation.Comp2CostFinal

/-!
# `lem:two-input`: the bracket identity for a strip and its rotated inverse

The interface between the positioned identification (`eq:positioned`) and the bracket identity.
For a strip `S` with a joint period `d` (a multiple of `g`) at the levels `v ≤ d - 2` and a permanent
rise `r`, the rotated strip `Q_r = cycProj L' (cycSig L' 0)` of `Compensation.positioned_strip`
and `P = cycProj S.L S.û` satisfy `Positioned` and `BracketData` with `b = d - 2` (`strip_bracketData`):
the bracket identity on every private row `i ≤ d - 2`, for every pair of columns, the pulse zero
included (`motMat P 1 = 0`).

* `coeff_cycApply_dvdJ_all`: a matrix divisible by `z^J` entrywise has no output below degree
  `J p` for any input series.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix
  SkewRestorationClock.Compensation

theorem coeff_cycApply_dvdJ_all {p : ℕ} (hp : 0 < p) {E : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    {J : ℕ} (hE : DvdJ J E) {m : ℕ} (hm : m < J * p) (x : LambdaField⟦X⟧) :
    coeff m (cycApply E x) = 0 := by
  rw [show cycApply E x = cycApply E (x * 1) by rw [mul_one], coeff_cycApply_sum hp]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hx : (X : LambdaField⟦X⟧) ^ k = X ^ (p * (k / p)) * X ^ (k % p) := by
    rw [← pow_add, Nat.div_add_mod]
  rw [mul_one, hx, cycApply_X_pow_mul_pow hp, coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_cycApply_dvdJ hp hE (Nat.mod_lt _ hp) (by omega), mul_zero]
  · rw [mul_zero]

/-- **`Positioned` and `BracketData` for a strip against its rotated inverse** `Q_r` (private rows
`≤ d - 2`): the positioned identification, and the bracket identity for every pair of columns, the
pulse zero included. -/
theorem strip_bracketData {m : ℕ} (hp : 0 < m + 1) (S : AnyStrip LambdaField (m + 1) jtSeries)
    {g d : ℕ} (hd : 0 < d) (hgd : g ∣ d) (hdp : d ∣ m + 1)
    (hJ : PrivJoint g d (cycProj S.L jtSeries S.û) ((d : ℤ) - 2)) {r : ℕ}
    (hr : IsRise (walkW d (StripMasks S d).1 (StripMasks S d).2) r) :
    ∃ (L' : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField⟦X⟧) (C' I' : Finset (Fin (m + 1))),
      IsPaddedInverse (phaseMat (m + 1) jtSeries) L' C' I' ∧ g ∣ r ∧
      Positioned (cycProj S.L jtSeries S.û)
        (cycProj L' jtSeries (cycSig L' jtSeries ⟨0, hp⟩)) g (d - 2) ∧
      BracketData (cycProj S.L jtSeries S.û)
        (cycProj L' jtSeries (cycSig L' jtSeries ⟨0, hp⟩)) g (d - 2) := by
  obtain ⟨L', C', I', hL', hc1, hgr, hPF, hid⟩ := positioned_strip hp S hd hgd hdp hJ hr
  refine ⟨L', C', I', hL', hgr, ?_⟩
  have hdle : d ≤ m + 1 := Nat.le_of_dvd hp hdp
  have hû0 := S.û_const_ne hp
  have hc1' : constantCoeff (cycSig L' jtSeries ⟨0, hp⟩) ≠ 0 := by rw [hc1]; exact one_ne_zero
  have hSL : ∃ C I : Finset (Fin (m + 1)), IsPaddedInverse (phaseMat (m + 1) jtSeries) S.L C I := by
    cases S with
    | inp S => exact ⟨_, _, S.hL⟩
    | out S => exact ⟨_, _, S.hL⟩
  obtain ⟨C, I, hL⟩ := hSL
  have hpos : Positioned (cycProj S.L jtSeries S.û)
      (cycProj L' jtSeries (cycSig L' jtSeries ⟨0, hp⟩)) g (d - 2) := by
    intro k n hng hn
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hn0 : n ≠ 0 := fun h => hng (h ▸ dvd_zero g)
      rw [pow_zero, cycProj_cycSig_one hp hL', map_zero]
      rcases strip_P_one hp S with h | h
      · rw [h]; simp
      · rw [h, coeff_one, if_neg hn0]
    · obtain ⟨D, hD⟩ := exists_variation_series (1 * (m + 1)) (X ^ k) (by simp [hk.ne'])
      exact hid 1 D (X ^ k) hD n hn (by omega) hng
  refine ⟨hpos, ?_⟩
  refine bracketData_of_motion hp hpos ?_
    (motMat_one (cycProj_idem hL hû0) (strip_P_one hp S))
    (motMat_one (cycProj_idem hL' hc1') (Or.inl (cycProj_cycSig_one hp hL' ⟨0, hp⟩)))
  intro j hj
  obtain ⟨D, hD⟩ := exists_variation_series (1 * (m + 1)) (X ^ j) (by simp [hj.ne'])
  obtain ⟨EP, hEPd, hEP⟩ := cycProj_matD_motionJ hp 1 D hL S.isCycSignal hû0 hD
  obtain ⟨EQ, hEQd, hEQ⟩ := cycProj_matD_motionJ hp 1 D hL' (cycSig_isCycSignal hL' ⟨0, hp⟩) hc1' hD
  exact ⟨D, EP, EQ, hEP, hEQ, fun i' hi' x => coeff_cycApply_dvdJ_all hp hEPd (by omega) x,
    fun i' hi' x => coeff_cycApply_dvdJ_all hp hEQd (by omega) x⟩

/-- **`lem:two-input` for a strip, modulo the tensor step.**  For `m = e(T)` (the least joint period of
the private levels `v ≤ T`) with `2m - 2 + T ≤ d - 2` (first case of `eq:private-square` for
`b_* = d - 2`), the tensor step `CostStep` gives the cost induction hypothesis through cost `T + 1` and
`Λ(k, j) = 0` for `0 < k ≤ j < m`. -/
theorem strip_two_input {m : ℕ} (hp : 0 < m + 1) (S : AnyStrip LambdaField (m + 1) jtSeries)
    {g d : ℕ} (hd : 0 < d) (hgd : g ∣ d) (hdp : d ∣ m + 1)
    (hJ : PrivJoint g d (cycProj S.L jtSeries S.û) ((d : ℤ) - 2)) {r : ℕ}
    (hr : IsRise (walkW d (StripMasks S d).1 (StripMasks S d).2) r) {T M : ℕ}
    (hTd : (T : ℤ) ≤ (d : ℤ) - 2)
    (hM : eLev g (cycProj S.L jtSeries S.û) (T : ℤ) = M) (hb : 2 * M - 2 + T ≤ d - 2) :
    ∃ (L' : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField⟦X⟧) (C' I' : Finset (Fin (m + 1))),
      IsPaddedInverse (phaseMat (m + 1) jtSeries) L' C' I' ∧ g ∣ r ∧
      (CostStep (cycProj S.L jtSeries S.û) (cycProj L' jtSeries (cycSig L' jtSeries ⟨0, hp⟩))
          g M T (d - 2) →
        CostIH (cycProj S.L jtSeries S.û) (cycProj L' jtSeries (cycSig L' jtSeries ⟨0, hp⟩))
          g M T (d - 2) ((T : ℤ) + 1) ∧
        ∀ k j : ℕ, 0 < k → k ≤ j → j < M →
          lamEnt (cycProj S.L jtSeries S.û) (cycProj L' jtSeries (cycSig L' jtSeries ⟨0, hp⟩)) k j
            = 0) := by
  obtain ⟨L', C', I', hL', hgr, hpos, hbr⟩ := strip_bracketData hp S hd hgd hdp hJ hr
  refine ⟨L', C', I', hL', hgr, fun hstep => ?_⟩
  have hne : ∃ c, IsJoint g (cycProj S.L jtSeries S.û) (T : ℤ) c :=
    ⟨d, hd, hgd, privJoint_mono hTd hJ⟩
  have hL := leastJoint_of_eLev hne
  rw [hM] at hL
  have hIH := cost_induction hp hL hpos hbr hb hstep
  exact ⟨hIH, fun k j hk0 hkj hj => lam_zero_of_le hL hpos (by omega) hIH hk0 hkj hj⟩

/-- **`lem:two-input` for a strip, second case of `eq:private-square`** (`T ≥ 1`, `f = e(T - 1) < M`,
`T < f`, `2M - 2 ≤ d - 2`): modulo `CostStep`, as in `strip_two_input`. -/
theorem strip_two_input_case2 {m : ℕ} (hp : 0 < m + 1) (S : AnyStrip LambdaField (m + 1) jtSeries)
    {g d : ℕ} (hd : 0 < d) (hgd : g ∣ d) (hdp : d ∣ m + 1)
    (hJ : PrivJoint g d (cycProj S.L jtSeries S.û) ((d : ℤ) - 2)) {r : ℕ}
    (hr : IsRise (walkW d (StripMasks S d).1 (StripMasks S d).2) r) {T M f : ℕ}
    (hTd : (T : ℤ) ≤ (d : ℤ) - 2)
    (hM : eLev g (cycProj S.L jtSeries S.û) (T : ℤ) = M) (hT1 : 1 ≤ T)
    (hfe : eLev g (cycProj S.L jtSeries S.û) ((T : ℤ) - 1) = f) (hTf : T < f) (hfM : f < M)
    (hb : 2 * M - 2 ≤ d - 2) :
    ∃ (L' : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField⟦X⟧) (C' I' : Finset (Fin (m + 1))),
      IsPaddedInverse (phaseMat (m + 1) jtSeries) L' C' I' ∧ g ∣ r ∧
      (CostStep (cycProj S.L jtSeries S.û) (cycProj L' jtSeries (cycSig L' jtSeries ⟨0, hp⟩))
          g M T (d - 2) →
        CostIH (cycProj S.L jtSeries S.û) (cycProj L' jtSeries (cycSig L' jtSeries ⟨0, hp⟩))
          g M T (d - 2) ((T : ℤ) + 1) ∧
        ∀ k j : ℕ, 0 < k → k ≤ j → j < M →
          lamEnt (cycProj S.L jtSeries S.û) (cycProj L' jtSeries (cycSig L' jtSeries ⟨0, hp⟩)) k j
            = 0) := by
  obtain ⟨L', C', I', hL', hgr, hpos, hbr⟩ := strip_bracketData hp S hd hgd hdp hJ hr
  refine ⟨L', C', I', hL', hgr, fun hstep => ?_⟩
  have hne : ∃ c, IsJoint g (cycProj S.L jtSeries S.û) (T : ℤ) c :=
    ⟨d, hd, hgd, privJoint_mono hTd hJ⟩
  have hL := leastJoint_of_eLev hne
  rw [hM] at hL
  have hIH := cost_induction_case2 hp hL hpos hbr hT1 hfe hTf hfM hb hstep
  exact ⟨hIH, fun k j hk0 hkj hj => lam_zero_of_le hL hpos (by omega) hIH hk0 hkj hj⟩

/-- **`lem:two-input` for a strip, first case, unconditional**: `CostStep` is
`Compensation.costStep_fourier`. -/
theorem strip_two_input_final {m : ℕ} (hp : 0 < m + 1) (S : AnyStrip LambdaField (m + 1) jtSeries)
    {g d : ℕ} (hd : 0 < d) (hgd : g ∣ d) (hdp : d ∣ m + 1)
    (hJ : PrivJoint g d (cycProj S.L jtSeries S.û) ((d : ℤ) - 2)) {r : ℕ}
    (hr : IsRise (walkW d (StripMasks S d).1 (StripMasks S d).2) r) {T M : ℕ}
    (hTd : (T : ℤ) ≤ (d : ℤ) - 2)
    (hM : eLev g (cycProj S.L jtSeries S.û) (T : ℤ) = M) (hb : 2 * M - 2 + T ≤ d - 2) :
    ∃ (L' : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField⟦X⟧) (C' I' : Finset (Fin (m + 1))),
      IsPaddedInverse (phaseMat (m + 1) jtSeries) L' C' I' ∧ g ∣ r ∧
      CostIH (cycProj S.L jtSeries S.û) (cycProj L' jtSeries (cycSig L' jtSeries ⟨0, hp⟩))
          g M T (d - 2) ((T : ℤ) + 1) ∧
        ∀ k j : ℕ, 0 < k → k ≤ j → j < M →
          lamEnt (cycProj S.L jtSeries S.û) (cycProj L' jtSeries (cycSig L' jtSeries ⟨0, hp⟩)) k j
            = 0 := by
  obtain ⟨L', C', I', hL', hgr, himp⟩ := strip_two_input hp S hd hgd hdp hJ hr hTd hM hb
  have hne : ∃ c, IsJoint g (cycProj S.L jtSeries S.û) (T : ℤ) c :=
    ⟨d, hd, hgd, privJoint_mono hTd hJ⟩
  have hL := leastJoint_of_eLev hne
  rw [hM] at hL
  exact ⟨L', C', I', hL', hgr, himp (Compensation.costStep_fourier hp hL)⟩

/-- **`lem:two-input` for a strip, second case, unconditional.** -/
theorem strip_two_input_case2_final {m : ℕ} (hp : 0 < m + 1)
    (S : AnyStrip LambdaField (m + 1) jtSeries)
    {g d : ℕ} (hd : 0 < d) (hgd : g ∣ d) (hdp : d ∣ m + 1)
    (hJ : PrivJoint g d (cycProj S.L jtSeries S.û) ((d : ℤ) - 2)) {r : ℕ}
    (hr : IsRise (walkW d (StripMasks S d).1 (StripMasks S d).2) r) {T M f : ℕ}
    (hTd : (T : ℤ) ≤ (d : ℤ) - 2)
    (hM : eLev g (cycProj S.L jtSeries S.û) (T : ℤ) = M) (hT1 : 1 ≤ T)
    (hfe : eLev g (cycProj S.L jtSeries S.û) ((T : ℤ) - 1) = f) (hTf : T < f) (hfM : f < M)
    (hb : 2 * M - 2 ≤ d - 2) :
    ∃ (L' : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField⟦X⟧) (C' I' : Finset (Fin (m + 1))),
      IsPaddedInverse (phaseMat (m + 1) jtSeries) L' C' I' ∧ g ∣ r ∧
      CostIH (cycProj S.L jtSeries S.û) (cycProj L' jtSeries (cycSig L' jtSeries ⟨0, hp⟩))
          g M T (d - 2) ((T : ℤ) + 1) ∧
        ∀ k j : ℕ, 0 < k → k ≤ j → j < M →
          lamEnt (cycProj S.L jtSeries S.û) (cycProj L' jtSeries (cycSig L' jtSeries ⟨0, hp⟩)) k j
            = 0 := by
  obtain ⟨L', C', I', hL', hgr, himp⟩ :=
    strip_two_input_case2 hp S hd hgd hdp hJ hr hTd hM hT1 hfe hTf hfM hb
  have hne : ∃ c, IsJoint g (cycProj S.L jtSeries S.û) (T : ℤ) c :=
    ⟨d, hd, hgd, privJoint_mono hTd hJ⟩
  have hL := leastJoint_of_eLev hne
  rw [hM] at hL
  exact ⟨L', C', I', hL', hgr, himp (Compensation.costStep_fourier hp hL)⟩

/-- **`lem:two-input` for a strip** (`T + 2 ≤ M`, `M = e(T)`, `b_* = d - 2`), unconditional, in
either case of `eq:private-square`: `Λ(k, j) = 0` for `0 < k ≤ j < M`, and for every `j > 0` a
retained nonzero `Λ(k, j)` preserves every private level `v ≤ T` with `k + v ≤ T + 1`. -/
theorem strip_two_input_all {m : ℕ} (hp : 0 < m + 1) (S : AnyStrip LambdaField (m + 1) jtSeries)
    {g d : ℕ} (hd : 0 < d) (hgd : g ∣ d) (hdp : d ∣ m + 1)
    (hJ : PrivJoint g d (cycProj S.L jtSeries S.û) ((d : ℤ) - 2)) {r : ℕ}
    (hr : IsRise (walkW d (StripMasks S d).1 (StripMasks S d).2) r) {T M : ℕ}
    (hTd : (T : ℤ) ≤ (d : ℤ) - 2) (hTM : T + 2 ≤ M)
    (hM : eLev g (cycProj S.L jtSeries S.û) (T : ℤ) = M)
    (hcase : 2 * M - 2 + T ≤ d - 2 ∨ (1 ≤ T ∧ ∃ f : ℕ,
      eLev g (cycProj S.L jtSeries S.û) ((T : ℤ) - 1) = f ∧ T < f ∧ f < M ∧ 2 * M - 2 ≤ d - 2)) :
    ∃ (L' : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField⟦X⟧) (C' I' : Finset (Fin (m + 1))),
      IsPaddedInverse (phaseMat (m + 1) jtSeries) L' C' I' ∧ g ∣ r ∧
      (∀ k j : ℕ, 0 < k → k ≤ j → j < M →
        lamEnt (cycProj S.L jtSeries S.û) (cycProj L' jtSeries (cycSig L' jtSeries ⟨0, hp⟩)) k j
          = 0) ∧
      ∀ (j k : ℕ), 0 < j → g ∣ k → k ≤ d - 2 →
        lamEnt (cycProj S.L jtSeries S.û) (cycProj L' jtSeries (cycSig L' jtSeries ⟨0, hp⟩)) k j
          ≠ 0 → ∀ v : ℤ, v ≤ T → (k : ℤ) + v ≤ T + 1 →
        LevelPer g (cycProj S.L jtSeries S.û) v k := by
  obtain ⟨L', C', I', hL', hgr, hpos, hbr⟩ := strip_bracketData hp S hd hgd hdp hJ hr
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
    · exact cost_induction hp hL hpos hbr hb hstep
    · exact cost_induction_case2 hp hL hpos hbr hT1 hfe hTf hfM hb hstep
  have hMb : M + T ≤ d - 2 := by
    rcases hcase with hb | ⟨hT1, f, hfe, hTf, hfM, hb⟩ <;> omega
  refine ⟨L', C', I', hL', hgr, fun k j hk0 hkj hj => lam_zero_of_le hL hpos (by omega) hIH hk0 hkj hj, ?_⟩
  intro j k hj0 hgk hkb hne' v hv hkv
  exact lam_preserves_all hp hL hpos hbr hTM hMb hIH hj0 hgk hkb hne' hv hkv

end SkewRestorationClock.Domino
