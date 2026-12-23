/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.NativeActualWeight

/-!
# The all-`M` reference series and `Γ` as a response gap

* `allM_series_eq_inv`: the series of the all-`M` exterior is `(1 - C^M)⁻¹`, the reference series
  `A` with constant term one; for the labeled exterior over a parent's baseline its coefficients are
  the coefficients of the forward coframe of the all-`M` virtual exterior at the grid seats
  (`allM_reference`).
* `gamma_gap`: the coefficient `Γ_n` of `A (C^Φ - C^M)` is the difference of the series coefficients
  at the grid `n` of the exteriors with the labels `M^{n-1} Φ` and `M^n`, i.e. the gap of the two
  responses at the first variable band (`gamma_gap_response`).

Sorry-free.
-/

namespace SkewRestorationBash

namespace Recurrence

open SkewGluing SkewRibbonPeriod SkewRibbonPeriod.Response SkewAreaInduction PeriodBand
  BandUnion PowerSeries

/-- **The all-`M` series is the inverse of `1 - C^M`.** -/
theorem allM_series_eq_inv (p : ℕ) (h γ : ℕ → LamK) (labM : Band) :
    gridSeries p h γ (fun _ => labM) = PowerSeries.inv (1 - kernSeries p h γ labM) := by
  have hCM0 : constantCoeff (kernSeries p h γ labM) = 0 := kernSeries_const _ _ _ _
  have hne : constantCoeff (1 - kernSeries p h γ labM) ≠ 0 := by simp [hCM0]
  have hU : (1 - kernSeries p h γ labM) * gridSeries p h γ (fun _ => labM) = 1 := by
    ext j
    rw [sub_mul, one_mul, map_sub, coeff_mul_range _ _ hCM0 j]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [gridSeries, gridU]
    · rw [gridSeries_recurrence p h γ (fun _ => labM) j hj, sub_self]
      simp [PowerSeries.coeff_one, Nat.pos_iff_ne_zero.mp hj]
  exact (PowerSeries.eq_inv_iff_mul_eq_one hne).mpr (by rw [mul_comm]; exact hU)

/-- **`A` is the all-`M` reference series of the actual parent.** For a parent with admitted bands
and a native label `M` valid over its baseline, the coefficients of `A = (1 - C^M)⁻¹` are the
coefficients, at the grid seats, of the forward coframe of the all-`M` virtual exterior over the
baseline of the parent, and `A` has constant term one. -/
theorem allM_reference {p k : ℕ} (hp : 0 < p) {H : Diagram} (hadm : BandsAdmitted p H k)
    (hk : 0 < k) {labM : Band}
    (hM : labM.Valid p (baselineBoard p H).1 (baselineBoard p H).2) :
    ∃ hext : ExtOK p (baselineBoard p H).1 (baselineBoard p H).2 (fun _ => labM) k,
      coeff 0 (PowerSeries.inv (1 - kernSeries p iotaLetters (actualBase hp hadm hk) labM)) = 1 ∧
      ∀ j, j < k →
        coeff j (PowerSeries.inv (1 - kernSeries p iotaLetters (actualBase hp hadm hk) labM)) =
          (profileForwardCoframe (extProfile hext hk)).coeff (j * p) := by
  have hbase := exists_labeled_exterior hp hadm
  have hext : ExtOK p (baselineBoard p H).1 (baselineBoard p H).2 (fun _ => labM) k :=
    ⟨hbase.1.hp, hbase.1.hI, hbase.1.hC, hbase.1.hcard, hbase.1.hbase,
      fun _ _ _ => hM⟩
  refine ⟨hext, ?_, fun j hj => ?_⟩
  · rw [← allM_series_eq_inv]; simp [gridSeries, gridU]
  · have hnv := ext_nonvanishing hext hk
    have hb : baseCoframe hext hk = actualBase hp hadm hk :=
      baseCoframe_congr hext hbase.1 rfl rfl hk
    rw [extCoframe_grid_coeff hext hk hnv hj, hb, ← allM_series_eq_inv]
    simp [gridSeries]

/-- **`Γ_n` is the gap of the series coefficients of the exteriors `M^{n-1} Φ` and `M^n`.** -/
theorem gamma_gap (p : ℕ) (h γ : ℕ → LamK) (labΦ labM : Band) {n : ℕ} (hn : 1 ≤ n) :
    coeff n (PowerSeries.inv (1 - kernSeries p h γ labM) *
        (kernSeries p h γ labΦ - kernSeries p h γ labM)) =
      gridU p h γ (relabel (fun _ => labM) n labΦ) n - gridU p h γ (fun _ => labM) n := by
  have hCM0 : constantCoeff (kernSeries p h γ labM) = 0 := kernSeries_const _ _ _ _
  have hΦ0 : constantCoeff (kernSeries p h γ labΦ) = 0 := kernSeries_const _ _ _ _
  have hd : constantCoeff (kernSeries p h γ labΦ - kernSeries p h γ labM) = 0 := by
    simp [hΦ0, hCM0]
  rw [← allM_series_eq_inv, gridU_relabel_at p h γ _ (by omega) _]
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [gridU_succ p h γ (fun _ => labM) n', mul_comm, coeff_mul_range _ _ hd,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  simp only [map_sub, kernSeries, coeff_mk, gridSeries]
  have hne : ¬ (n'.succ - i = 0) := by omega
  simp only [hne, if_false, Nat.succ_eq_add_one]
  ring

/-- **`Γ_n` is the response gap of the forward coframes of the exteriors `M^{n-1} Φ` and `M^n`**
over the baseline of a parent. -/
theorem gamma_gap_response {p k : ℕ} (hp : 0 < p) {H : Diagram} (hadm : BandsAdmitted p H k)
    (hk : 0 < k) {labΦ labM : Band}
    (hΦ : labΦ.Valid p (baselineBoard p H).1 (baselineBoard p H).2)
    (hM : labM.Valid p (baselineBoard p H).1 (baselineBoard p H).2) {n : ℕ} (hn : 1 ≤ n)
    (hnk : n < k) :
    ∃ (hΦ' : ExtOK p (baselineBoard p H).1 (baselineBoard p H).2
        (relabel (fun _ => labM) n labΦ) k)
      (hM' : ExtOK p (baselineBoard p H).1 (baselineBoard p H).2 (fun _ => labM) k),
      coeff n (PowerSeries.inv (1 - kernSeries p iotaLetters (actualBase hp hadm hk) labM) *
          (kernSeries p iotaLetters (actualBase hp hadm hk) labΦ -
            kernSeries p iotaLetters (actualBase hp hadm hk) labM)) =
        (profileForwardCoframe (extProfile hΦ' hk)).coeff (n * p) -
          (profileForwardCoframe (extProfile hM' hk)).coeff (n * p) := by
  have hbase := exists_labeled_exterior hp hadm
  have hM' : ExtOK p (baselineBoard p H).1 (baselineBoard p H).2 (fun _ => labM) k :=
    ⟨hbase.1.hp, hbase.1.hI, hbase.1.hC, hbase.1.hcard, hbase.1.hbase, fun _ _ _ => hM⟩
  have hΦ' := hM'.relabeled (j := n) hΦ
  refine ⟨hΦ', hM', ?_⟩
  have hb : ∀ {lab : ℕ → Band} (h : ExtOK p (baselineBoard p H).1 (baselineBoard p H).2 lab k),
      baseCoframe h hk = actualBase hp hadm hk := fun h => baseCoframe_congr h hbase.1 rfl rfl hk
  rw [extCoframe_grid_coeff hΦ' hk (ext_nonvanishing hΦ' hk) hnk,
    extCoframe_grid_coeff hM' hk (ext_nonvanishing hM' hk) hnk, hb hΦ', hb hM']
  exact gamma_gap p _ _ labΦ labM hn

end Recurrence

end SkewRestorationBash
