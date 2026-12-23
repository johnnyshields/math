/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.NativeActualSeries
import SkewRestorationBash.Exit.SingleRecurrenceRelative
import SkewRestorationBash.Exit.WholeProductEquivalence

/-!
# The actual coframe is `U(z^p) γ(z)` modulo `z^{k p}`

For a connected parent `D` whose first `k` bands are admitted, the forward coframe of `D` is the
product of the expanded grid series `U(z^p)` of its coefficients at the grid seats `j p` and the
baseline coframe `γ`, modulo `z^{k p}` (`actual_mod`).

Sorry-free.
-/

namespace SkewRestorationBash

namespace Recurrence

open SkewGluing SkewRibbonPeriod SkewRibbonPeriod.Response SkewCoframeRigidity
  SkewCofactorIndependence SkewAreaInduction Bridge PeriodBand BandUnion Hprod HeadCoeff
  PowerSeries

/-- The forward coframe of a parent, as a power series. -/
noncomputable def actualPS (D : Diagram) : PowerSeries LamK :=
  PowerSeries.mk fun c => (profileForwardCoframe (cellProfile D).2).coeff c

/-- The grid series of a parent: its coefficients at the grid seats `j p`. -/
noncomputable def actualGrid (p : ℕ) (D : Diagram) : PowerSeries LamK :=
  PowerSeries.mk fun j => (profileForwardCoframe (cellProfile D).2).coeff (j * p)

/-- The expanded product series has the coefficients of the grid series below `k p`. -/
theorem coeff_expand_mul_eq {p k : ℕ} (hp : 0 < p) (U Γ : PowerSeries LamK) {c : ℕ}
    (hc : c < k * p) :
    coeff c (expand p hp.ne' U * Γ) =
      extSeries p k (fun m => coeff m U) (fun c => coeff c Γ) c := by
  classical
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => coeff a (expand p hp.ne' U) * coeff b Γ)]
  unfold extSeries
  have himg : Finset.image (fun m => m * p) (Finset.range (c / p + 1)) ⊆ Finset.range c.succ := by
    intro a ha
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ha
    have := Finset.mem_range.mp hm
    have h2 : m * p ≤ c := by
      have := (Nat.le_div_iff_mul_le hp).mp (Nat.lt_succ_iff.mp this)
      exact this
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_subset himg]
  · rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hp h)]
    have hfilt : (Finset.range k).filter (fun m => m * p ≤ c) = Finset.range (c / p + 1) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range]
      rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hp]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        by_contra hmk
        have : k * p ≤ m * p := Nat.mul_le_mul_right _ (by omega)
        omega
    rw [← Finset.sum_filter, hfilt]
    refine Finset.sum_congr rfl fun m hm => ?_
    have h2 : m * p ≤ c := (Nat.le_div_iff_mul_le hp).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
    rw [PowerSeries.coeff_expand]
    simp only [dvd_mul_left, if_true, Nat.mul_div_cancel _ hp]
  · intro a ha hna
    have hnd : ¬ p ∣ a := by
      rintro ⟨m, rfl⟩
      apply hna
      refine Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr ?_, by ring⟩
      have : p * m ≤ c := by have := Finset.mem_range.mp ha; omega
      have := (Nat.le_div_iff_mul_le hp).mpr (by linarith : m * p ≤ c)
      omega
    rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hnd, zero_mul]

/-- The actual coefficients below `k p` are the series of the exterior. -/
theorem actual_coeff_eq_extSeries {p k : ℕ} (hp : 0 < p) {H : Diagram} (hD : IsConnectedSkew H)
    (hadm : BandsAdmitted p H k) (hk : 0 < k) {N0 : ℕ}
    (hN : (cellProfile H).2.xi 0 = ((N0 + 1 : ℕ) : ℤ)) (hkN : k * p ≤ N0 + 1) {c : ℕ}
    (hc : c < k * p) :
    (profileForwardCoframe (cellProfile H).2).coeff c =
      extSeries p k (gridU p iotaLetters (actualBase hp hadm hk) (labelOf p H))
        (actualBase hp hadm hk) c := by
  obtain ⟨hext, hb⟩ := exists_labeled_exterior hp hadm
  have hnv := ext_nonvanishing hext hk
  exact weakCoframe_eq_series hext.hp
    (fun x hx => by have := Finset.mem_Icc.mp (hext.hI hx); omega)
    (fun x hx => by have := Finset.mem_Icc.mp (hext.hC hx); omega)
    (extProfile_isWeakCoframe hext.baseline hk) hext.hlab hnv.1 hnv.2 hk
    (fun G G' hG hG' c hc =>
      (extProfile_unique hext hk G hG c hc).trans (extProfile_unique hext hk G' hG' c hc).symm)
    _ (actual_isWeakCoframe hD hN hkN hext.hp hb) c hc

/-- **The actual coframe is `U(z^p) γ(z)` modulo `z^{k p}`.** -/
theorem actual_mod {p k : ℕ} (hp : 0 < p) {H : Diagram} (hD : IsConnectedSkew H)
    (hadm : BandsAdmitted p H k) (hk : 0 < k) {N0 : ℕ}
    (hN : (cellProfile H).2.xi 0 = ((N0 + 1 : ℕ) : ℤ)) (hkN : k * p ≤ N0 + 1) :
    (X : PowerSeries LamK) ^ (k * p) ∣
      actualPS H - expand p hp.ne' (actualGrid p H) *
        PowerSeries.mk (actualBase hp hadm hk) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro c hc
  rw [map_sub, coeff_expand_mul_eq hp _ _ hc, actualPS, coeff_mk,
    actual_coeff_eq_extSeries hp hD hadm hk hN hkN hc, sub_eq_zero]
  unfold extSeries
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := Finset.mem_range.mp hm
  simp only [actualGrid, coeff_mk]
  rw [actual_u_eq_gridU hp hD hadm hk hN hkN hm']

/-- The baseline coframe depends only on the baseline board. -/
theorem baseCoframe_congr {p k : ℕ} {I C I' C' : Finset ℕ} {lab lab' : ℕ → Band}
    (h : ExtOK p I C lab k) (h' : ExtOK p I' C' lab' k) (hI : I = I') (hC : C = C')
    (hk : 0 < k) : baseCoframe h hk = baseCoframe h' hk := by
  subst hI; subst hC; rfl

/-- Parents with the same baseline board have the same baseline coframe. -/
theorem actualBase_congr {p k : ℕ} (hp : 0 < p) {H F : Diagram} (aH : BandsAdmitted p H k)
    (aF : BandsAdmitted p F k) (hk : 0 < k) (hbase : baselineBoard p F = baselineBoard p H) :
    actualBase hp aF hk = actualBase hp aH hk :=
  baseCoframe_congr _ _ (congrArg Prod.fst hbase) (congrArg Prod.snd hbase) hk

theorem actualPS_eq_coe (D : Diagram) :
    actualPS D = ((profileForwardCoframe (cellProfile D).2 : Polynomial LamK) : PowerSeries LamK) := by
  ext c
  simp [actualPS, Polynomial.coeff_coe]

/-- **The actual cap product is the product of the two end coframes.** -/
theorem actualPS_mul_rotate {D : Diagram} (hD : IsConnectedSkew D) :
    actualPS D * actualPS (rotate D) = ((wholeCapProduct D : Polynomial LamK) : PowerSeries LamK) := by
  rw [wholeCapProduct, Polynomial.coe_mul, actualPS_eq_coe, actualPS_eq_coe, cellProfile_rotate hD]
  rfl

theorem isUnit_mk_base {p k : ℕ} (hp : 0 < p) {H : Diagram} (aH : BandsAdmitted p H k)
    (hk : 0 < k) : IsUnit (PowerSeries.mk (actualBase hp aH hk)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have : (PowerSeries.mk (actualBase hp aH hk)) =
      ((profileForwardCoframe (extProfile (exists_labeled_exterior hp aH).1.baseline hk) :
        Polynomial LamK) : PowerSeries LamK) := by
    ext c; simp [actualBase, baseCoframe, Polynomial.coeff_coe]
  rw [this, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
    forward_coeff_zero]
  exact isUnit_one

/-- **The grid series of two parents with equal cap products have equal products.**  If two parents
share the baseline boards of both ends and their original whole cap products agree below `k p`
(`a7setup:paired`), the products of their grid series agree modulo `x^k`. -/
theorem actual_grid_product {p k : ℕ} (hp : 0 < p) (hk : 0 < k) {H F : Diagram}
    (hH : IsConnectedSkew H) (hF : IsConnectedSkew F)
    (aH : BandsAdmitted p H k) (aF : BandsAdmitted p F k)
    (aHr : BandsAdmitted p (rotate H) k) (aFr : BandsAdmitted p (rotate F) k)
    {NH NF NHr NFr : ℕ}
    (hNH : (cellProfile H).2.xi 0 = ((NH + 1 : ℕ) : ℤ)) (hkH : k * p ≤ NH + 1)
    (hNF : (cellProfile F).2.xi 0 = ((NF + 1 : ℕ) : ℤ)) (hkF : k * p ≤ NF + 1)
    (hNHr : (cellProfile (rotate H)).2.xi 0 = ((NHr + 1 : ℕ) : ℤ)) (hkHr : k * p ≤ NHr + 1)
    (hNFr : (cellProfile (rotate F)).2.xi 0 = ((NFr + 1 : ℕ) : ℤ)) (hkFr : k * p ≤ NFr + 1)
    (hbase : baselineBoard p F = baselineBoard p H)
    (hbaseR : baselineBoard p (rotate F) = baselineBoard p (rotate H))
    (hpair : ∀ c < k * p, (wholeCapProduct H).coeff c = (wholeCapProduct F).coeff c) :
    (X : PowerSeries LamK) ^ k ∣
      actualGrid p H * actualGrid p (rotate H) - actualGrid p F * actualGrid p (rotate F) := by
  have hHr := isConnectedSkew_rotate hH
  have hFr := isConnectedSkew_rotate hF
  set Γ := PowerSeries.mk (actualBase hp aH hk) with hΓ
  set Γr := PowerSeries.mk (actualBase hp aHr hk) with hΓr
  have mH := actual_mod hp hH aH hk hNH hkH
  have mHr := actual_mod hp hHr aHr hk hNHr hkHr
  have mF := actual_mod hp hF aF hk hNF hkF
  have mFr := actual_mod hp hFr aFr hk hNFr hkFr
  rw [actualBase_congr hp aH aF hk hbase] at mF
  rw [actualBase_congr hp aHr aFr hk hbaseR] at mFr
  have hprod : (X : PowerSeries LamK) ^ (k * p) ∣
      actualPS H * actualPS (rotate H) - actualPS F * actualPS (rotate F) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro c hc
    rw [map_sub, actualPS_mul_rotate hH, actualPS_mul_rotate hF, Polynomial.coeff_coe,
      Polynomial.coeff_coe, hpair c hc, sub_self]
  obtain ⟨t, ht⟩ := hprod
  obtain ⟨a1, ha1⟩ := mH
  obtain ⟨a2, ha2⟩ := mHr
  obtain ⟨a3, ha3⟩ := mF
  obtain ⟨a4, ha4⟩ := mFr
  set eH := expand p hp.ne' (actualGrid p H)
  set eHr := expand p hp.ne' (actualGrid p (rotate H))
  set eF := expand p hp.ne' (actualGrid p F)
  set eFr := expand p hp.ne' (actualGrid p (rotate F))
  have hA : actualPS H = eH * Γ + X ^ (k * p) * a1 := by linear_combination ha1
  have hB : actualPS (rotate H) = eHr * Γr + X ^ (k * p) * a2 := by linear_combination ha2
  have hC : actualPS F = eF * Γ + X ^ (k * p) * a3 := by linear_combination ha3
  have hD : actualPS (rotate F) = eFr * Γr + X ^ (k * p) * a4 := by linear_combination ha4
  rw [hA, hB, hC, hD] at ht
  have hkey : (eH * eHr - eF * eFr) * (Γ * Γr) = X ^ (k * p) *
      (t - (a1 * (eHr * Γr) + a2 * (eH * Γ) + X ^ (k * p) * a1 * a2) +
        (a3 * (eFr * Γr) + a4 * (eF * Γ) + X ^ (k * p) * a3 * a4)) := by
    linear_combination ht
  have hdvd : (X : PowerSeries LamK) ^ (k * p) ∣ (eH * eHr - eF * eFr) * (Γ * Γr) :=
    ⟨_, hkey⟩
  have hu : IsUnit (Γ * Γr) := (isUnit_mk_base hp aH hk).mul (isUnit_mk_base hp aHr hk)
  have hdvd2 := (IsUnit.dvd_mul_right hu).mp hdvd
  have e : eH * eHr - eF * eFr = expand p hp.ne'
      (actualGrid p H * actualGrid p (rotate H) - actualGrid p F * actualGrid p (rotate F)) := by
    simp only [eH, eHr, eF, eFr, map_sub, map_mul]
  rw [e] at hdvd2
  rw [PowerSeries.X_pow_dvd_iff] at hdvd2 ⊢
  intro n hn
  have := hdvd2 (p * n) (by nlinarith)
  rwa [coeff_expand_mul] at this

/-- **The paired product of the native series, for actual parents** (`a7kernels:paired`).  For two
connected parents `H` (the specified mate) and `F` (the source) with the same baseline boards at
both ends and equal original whole cap products below `k p`, and any native `M` labels at the two
ends, the products of `V = (1 - C^M) U` at the two ends agree modulo `x^k`. -/
theorem actual_paired_product {p k : ℕ} (hp : 0 < p) (hk : 0 < k) {H F : Diagram}
    (hH : IsConnectedSkew H) (hF : IsConnectedSkew F)
    (aH : BandsAdmitted p H k) (aF : BandsAdmitted p F k)
    (aHr : BandsAdmitted p (rotate H) k) (aFr : BandsAdmitted p (rotate F) k)
    {NH NF NHr NFr : ℕ}
    (hNH : (cellProfile H).2.xi 0 = ((NH + 1 : ℕ) : ℤ)) (hkH : k * p ≤ NH + 1)
    (hNF : (cellProfile F).2.xi 0 = ((NF + 1 : ℕ) : ℤ)) (hkF : k * p ≤ NF + 1)
    (hNHr : (cellProfile (rotate H)).2.xi 0 = ((NHr + 1 : ℕ) : ℤ)) (hkHr : k * p ≤ NHr + 1)
    (hNFr : (cellProfile (rotate F)).2.xi 0 = ((NFr + 1 : ℕ) : ℤ)) (hkFr : k * p ≤ NFr + 1)
    (hbase : baselineBoard p F = baselineBoard p H)
    (hbaseR : baselineBoard p (rotate F) = baselineBoard p (rotate H))
    (hpair : ∀ c < k * p, (wholeCapProduct H).coeff c = (wholeCapProduct F).coeff c)
    (labM labP : Band) :
    (X : PowerSeries LamK) ^ k ∣
      ((1 - kernSeries p iotaLetters (actualBase hp aH hk) labM) * actualGrid p H) *
          ((1 - kernSeries p iotaLetters (actualBase hp aHr hk) labP) *
            actualGrid p (rotate H)) -
        ((1 - kernSeries p iotaLetters (actualBase hp aH hk) labM) * actualGrid p F) *
          ((1 - kernSeries p iotaLetters (actualBase hp aHr hk) labP) *
            actualGrid p (rotate F)) := by
  have hg := actual_grid_product hp hk hH hF aH aF aHr aFr hNH hkH hNF hkF hNHr hkHr hNFr hkFr
    hbase hbaseR hpair
  set CMm := kernSeries p iotaLetters (actualBase hp aH hk) labM
  set CMp := kernSeries p iotaLetters (actualBase hp aHr hk) labP
  have h1 : constantCoeff (1 - CMm) ≠ 0 := by simp [CMm, kernSeries_const]
  have h2 : constantCoeff (1 - CMp) ≠ 0 := by simp [CMp, kernSeries_const]
  exact native_paired_product k 1 1 CMm CMp (PowerSeries.inv (1 - CMm))
    (PowerSeries.inv (1 - CMp)) (actualGrid p H) (actualGrid p (rotate H))
    (actualGrid p F) (actualGrid p (rotate F)) isUnit_one isUnit_one
    (PowerSeries.inv_mul_cancel _ h1) (PowerSeries.inv_mul_cancel _ h2)
    (by simpa only [one_mul] using hg)

/-- **The paired product from the original whole equality.**  Two connected parents of one span with
equal skew Schur functions have equal cap products below the span, so the products of the native
series agree modulo `x^k` as soon as the first `k` bands are admitted at both ends and the baseline
boards are shared. -/
theorem actual_paired_product_of_whole {p k : ℕ} (hp : 0 < p) (hk : 0 < k) {H F : Diagram}
    (hH : IsConnectedSkew H) (hF : IsConnectedSkew F) (hspan : span H = span F)
    (hschur : cellSchur H = cellSchur F)
    (aH : BandsAdmitted p H k) (aF : BandsAdmitted p F k)
    (aHr : BandsAdmitted p (rotate H) k) (aFr : BandsAdmitted p (rotate F) k)
    {NH NF NHr NFr : ℕ}
    (hNH : (cellProfile H).2.xi 0 = ((NH + 1 : ℕ) : ℤ)) (hkH : k * p ≤ NH + 1)
    (hNF : (cellProfile F).2.xi 0 = ((NF + 1 : ℕ) : ℤ)) (hkF : k * p ≤ NF + 1)
    (hNHr : (cellProfile (rotate H)).2.xi 0 = ((NHr + 1 : ℕ) : ℤ)) (hkHr : k * p ≤ NHr + 1)
    (hNFr : (cellProfile (rotate F)).2.xi 0 = ((NFr + 1 : ℕ) : ℤ)) (hkFr : k * p ≤ NFr + 1)
    (hbase : baselineBoard p F = baselineBoard p H)
    (hbaseR : baselineBoard p (rotate F) = baselineBoard p (rotate H))
    (labM labP : Band) :
    (X : PowerSeries LamK) ^ k ∣
      ((1 - kernSeries p iotaLetters (actualBase hp aH hk) labM) * actualGrid p H) *
          ((1 - kernSeries p iotaLetters (actualBase hp aHr hk) labP) *
            actualGrid p (rotate H)) -
        ((1 - kernSeries p iotaLetters (actualBase hp aH hk) labM) * actualGrid p F) *
          ((1 - kernSeries p iotaLetters (actualBase hp aHr hk) labP) *
            actualGrid p (rotate F)) := by
  refine actual_paired_product hp hk hH hF aH aF aHr aFr hNH hkH hNF hkF hNHr hkHr hNFr hkFr
    hbase hbaseR ?_ labM labP
  intro c hc
  refine whole_cap_product_eq_of_cellSchur_eq hH hF hspan hschur c ?_
  have h1 := SkewRibbonPeriod.span_eq_xi_zero hH
  rw [hNH] at h1
  have : span H = NH + 1 := by exact_mod_cast h1
  omega

end Recurrence

end SkewRestorationBash
