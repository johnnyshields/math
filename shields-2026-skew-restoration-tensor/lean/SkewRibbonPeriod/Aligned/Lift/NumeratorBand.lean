-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorBand.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorBand.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorBand.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Lift.NumeratorData
import SkewRibbonPeriod.Aligned.Lift.NumeratorKappa
import SkewRibbonPeriod.Aligned.Lift.NumeratorCuts
import SkewRibbonPeriod.Aligned.Lift.EndNumeratorCuts
import SkewRibbonPeriod.Aligned.Lift.NumeratorCorner

/-!
# The proper coefficient of a numerator is fixed on its band

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): "For an
actual endpoint or consecutive numerator of span `jq+u`, its complete proper coefficient is the
product of the intervening regular component determinants and one or two repeated-component proper
corners. ... The proper coefficient of each actual link numerator is fixed on its corresponding
band `(j-1)q+u < s < jq+u`."

The proper corner of a numerator is block triangular along the separated cuts at the ends of the
occurrences, so it is a product of windows of the proper matrix of the parent.  A window uses only
the variables up to its largest entry label, and every factor of the corner is bounded by the top
label of the numerator minus the period: the corners of the occurrences by their own top label
less two, and the regular windows between them by separation.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial Response

/-- Polynomials in the variables of index at most `B`. -/
noncomputable abbrev LowVars (B : ℕ) : Subalgebra ℚ Lambda := supported ℚ {k : ℕ+ | (k : ℕ) ≤ B}

theorem hh_mem_lowVars {z : ℤ} {B : ℕ} (hz : z ≤ B) : hh z ∈ LowVars B := by
  by_cases hneg : z < 0
  · rw [hh_of_neg hneg]; exact Subalgebra.zero_mem _
  · simp only [hh, hneg, ite_false, hPos]
    split_ifs with h
    · refine (X_mem_supported (R := ℚ)).2 ?_
      show ((⟨z.toNat, h⟩ : ℕ+) : ℕ) ≤ B
      show z.toNat ≤ B
      omega
    · exact Subalgebra.one_mem _

theorem win_mem_lowVars {B : ℕ} (g : ℕ → ℕ → Lambda) (r c k : ℕ)
    (h : ∀ i j, i < k → j < k → g (r + i) (c + j) ∈ LowVars B) :
    Chain.win g r c k ∈ LowVars B := by
  unfold Chain.win
  rw [Matrix.det_apply]
  refine Subalgebra.sum_mem _ fun σ _ => ?_
  rw [Units.smul_def]
  refine Subalgebra.zsmul_mem _ (Subalgebra.prod_mem _ fun i _ => ?_) _
  have := h (σ i) i (σ i).2 i.2
  simpa [Matrix.of_apply] using this

theorem jtFun_mem_lowVars {n : ℕ} (P : Profile n) {a b a0 c1 : ℕ} {B : ℕ} (ha : a0 ≤ a)
    (han : a ≤ n) (hb : b ≤ c1) (hc1 : c1 ≤ n) (hB : xN P a0 - zN P c1 ≤ B) :
    jtFun P a b ∈ LowVars B := by
  rw [jtFun_eq_xN P han (by omega)]
  refine hh_mem_lowVars ?_
  have h1 : xN P a ≤ xN P a0 := by
    rcases eq_or_lt_of_le ha with rfl | h
    · exact le_rfl
    · exact (xN_lt P h han).le
  have h2 : zN P c1 ≤ zN P b := by
    rcases eq_or_lt_of_le hb with rfl | h
    · exact le_rfl
    · exact (zN_lt P h hc1).le
  omega

/-- **The proper corner of the first numerator is low.**  With the occurrence `s'..e'` of top label
`VU ≥ q` and the numerator of top label `TU ≥ VU + q`, every factor of the corner uses only
variables of index at most `TU - q`. -/
theorem first_corner_low {n : ℕ} (P : Profile n) {s' e' : Fin n}
    (hb' : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s' e') {q VU TU : ℕ} (hq : q ≤ VU)
    (hVT : VU + q ≤ TU) (hG : xN P ((s' : ℕ) + 1) - zN P e' = VU)
    (hT : xN P 0 - zN P e' = TU) (Pr : Profile e')
    (h1 : ∀ i : Fin (e' + 1), Pr.xi i =
      xN P (Chain.skip (s' + 1) 0 i) - zN P (Chain.skip (e' + 1) 0 e'))
    (h2 : ∀ i : Fin (e' + 1), Pr.zeta i =
      zN P (Chain.skip (e' + 1) 0 i) - zN P (Chain.skip (e' + 1) 0 e')) :
    betaDet (fun i : Fin e' => Pr.xi i.succ) (fun i : Fin e' => Pr.zeta i.castSucc) ∈
      LowVars (TU - q) := by
  have hle := hb'.le
  have he := e'.2
  rw [betaDet_skip P Pr ((s' : ℕ) + 1) 0 ((e' : ℕ) + 1) 0 _
    (by unfold Chain.skip; split_ifs <;> omega) (by unfold Chain.skip; split_ifs <;> omega) h1 h2]
  have key := Chain.win_split (fun a b => jtFun P (Chain.skip ((s' : ℕ) + 1) 0 (a + 1))
      (Chain.skip ((e' : ℕ) + 1) 0 b)) 0 0 s' ((e' : ℕ) - s') (fun i j hi hid hj => by
    simp only [zero_add]
    refine jtFun_zero_of_sep P hb'.top ?_ ?_
    · unfold Chain.skip; split_ifs <;> omega
    · unfold Chain.skip; split_ifs <;> omega)
  rw [show (s' : ℕ) + ((e' : ℕ) - s') = e' by omega] at key
  rw [key]
  refine Subalgebra.mul_mem _ (win_mem_lowVars _ _ _ _ fun i j hi hj => ?_)
    (win_mem_lowVars _ _ _ _ fun i j hi hj => ?_)
  · have hs : (s' : ℕ) - 1 < s' := by omega
    have hsep := xN_lt_zN_of_sep P hb'.top (a := (s' : ℕ) + 1) (b := (s' : ℕ) - 1) hs le_rfl
      (by omega)
    have hx : xN P 1 < xN P 0 := xN_lt P (by omega) (by omega)
    refine jtFun_mem_lowVars P (a0 := 1) (c1 := (s' : ℕ) - 1) ?_ ?_ ?_ ?_ ?_
    · unfold Chain.skip; split_ifs <;> omega
    · unfold Chain.skip; split_ifs <;> omega
    · unfold Chain.skip; split_ifs <;> omega
    · omega
    · omega
  · have hx : xN P ((s' : ℕ) + 2) < xN P ((s' : ℕ) + 1) := xN_lt P (by omega) (by omega)
    have hz : zN P e' < zN P ((e' : ℕ) - 1) := zN_lt P (by omega) (by omega)
    refine jtFun_mem_lowVars P (a0 := (s' : ℕ) + 2) (c1 := (e' : ℕ) - 1) ?_ ?_ ?_ ?_ ?_
    · unfold Chain.skip; split_ifs <;> omega
    · unfold Chain.skip; split_ifs <;> omega
    · unfold Chain.skip; split_ifs <;> omega
    · omega
    · omega

/-- **The proper corner of a middle numerator is low.** -/
theorem mid_corner_low {n : ℕ} (P : Profile n) {s e s' e' : Fin n}
    (hb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e)
    (hb' : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s' e') (hlt : (e : ℕ) < s')
    {q VU TU : ℕ} (hq : q ≤ VU) (hVT : VU + q ≤ TU)
    (hG : xN P ((s : ℕ) + 1) - zN P e = VU) (hG' : xN P ((s' : ℕ) + 1) - zN P e' = VU)
    (hT : xN P ((s : ℕ) + 1) - zN P e' = TU) (Pr : Profile (e' - s - 1))
    (h1 : ∀ i : Fin (e' - s - 1 + 1), Pr.xi i =
      xN P (Chain.skip (s' + 1) (s + 1) i) - zN P (Chain.skip e s (e' - s - 1)))
    (h2 : ∀ i : Fin (e' - s - 1 + 1), Pr.zeta i =
      zN P (Chain.skip e s i) - zN P (Chain.skip e s (e' - s - 1))) :
    betaDet (fun i : Fin (e' - s - 1) => Pr.xi i.succ)
        (fun i : Fin (e' - s - 1) => Pr.zeta i.castSucc) ∈ LowVars (TU - q) := by
  have hle := hb.le
  have hle' := hb'.le
  have he' := e'.2
  rw [betaDet_skip P Pr ((s' : ℕ) + 1) ((s : ℕ) + 1) e s _
    (by unfold Chain.skip; split_ifs <;> omega) (by unfold Chain.skip; split_ifs <;> omega) h1 h2]
  set g : ℕ → ℕ → Lambda := fun a b => jtFun P (Chain.skip ((s' : ℕ) + 1) ((s : ℕ) + 1) (a + 1))
      (Chain.skip (e : ℕ) s b) with hg
  have key1 := Chain.win_split g 0 0 ((e : ℕ) - s) (((s' : ℕ) - e - 1) + ((e' : ℕ) - s'))
    (fun i j hi hid hj => by
      simp only [zero_add, hg]
      refine jtFun_zero_of_sep P hb.bot ?_ ?_
      · unfold Chain.skip; split_ifs <;> omega
      · unfold Chain.skip; split_ifs <;> omega)
  rw [show (e : ℕ) - s + (((s' : ℕ) - e - 1) + ((e' : ℕ) - s')) = (e' : ℕ) - s - 1 by omega]
    at key1
  have key2 := Chain.win_split g (0 + ((e : ℕ) - s)) (0 + ((e : ℕ) - s)) ((s' : ℕ) - e - 1)
    ((e' : ℕ) - s') (fun i j hi hid hj => by
      simp only [zero_add, hg]
      refine jtFun_zero_of_sep P hb'.top ?_ ?_
      · unfold Chain.skip; split_ifs <;> omega
      · unfold Chain.skip; split_ifs <;> omega)
  rw [key1, key2]
  refine Subalgebra.mul_mem _ (win_mem_lowVars _ _ _ _ fun i j hi hj => ?_)
    (Subalgebra.mul_mem _ (win_mem_lowVars _ _ _ _ fun i j hi hj => ?_)
      (win_mem_lowVars _ _ _ _ fun i j hi hj => ?_))
  · have hx : xN P ((s : ℕ) + 2) < xN P ((s : ℕ) + 1) := xN_lt P (by omega) (by omega)
    have hz : zN P e < zN P ((e : ℕ) - 1) := zN_lt P (by omega) (by omega)
    simp only [hg]
    refine jtFun_mem_lowVars P (a0 := (s : ℕ) + 2) (c1 := (e : ℕ) - 1) ?_ ?_ ?_ ?_ ?_
    · unfold Chain.skip; split_ifs <;> omega
    · unfold Chain.skip; split_ifs <;> omega
    · unfold Chain.skip; split_ifs <;> omega
    · omega
    · omega
  · have hsep := xN_lt_zN_of_sep P hb.bot (a := (e : ℕ) + 2) (b := (e : ℕ)) (by omega)
      le_rfl (by omega)
    have hz : zN P e' ≤ zN P ((s' : ℕ) - 1) := by
      rcases eq_or_lt_of_le (show (s' : ℕ) - 1 ≤ e' by omega) with h | h
      · rw [← h]
      · exact (zN_lt P h (by omega)).le
    simp only [hg]
    refine jtFun_mem_lowVars P (a0 := (e : ℕ) + 2) (c1 := (s' : ℕ) - 1) ?_ ?_ ?_ ?_ ?_
    · unfold Chain.skip; split_ifs <;> omega
    · unfold Chain.skip; split_ifs <;> omega
    · unfold Chain.skip; split_ifs <;> omega
    · omega
    · omega
  · have hx : xN P ((s' : ℕ) + 2) < xN P ((s' : ℕ) + 1) := xN_lt P (by omega) (by omega)
    have hz : zN P e' < zN P ((e' : ℕ) - 1) := zN_lt P (by omega) (by omega)
    simp only [hg]
    refine jtFun_mem_lowVars P (a0 := (s' : ℕ) + 2) (c1 := (e' : ℕ) - 1) ?_ ?_ ?_ ?_ ?_
    · unfold Chain.skip; split_ifs <;> omega
    · unfold Chain.skip; split_ifs <;> omega
    · unfold Chain.skip; split_ifs <;> omega
    · omega
    · omega

/-- **The proper corner of the last numerator is low.** -/
theorem last_corner_low {n : ℕ} (P : Profile n) {s e : Fin n}
    (hb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e) {q VU TU : ℕ} (hq : q ≤ VU)
    (hVT : VU + q ≤ TU) (hG : xN P ((s : ℕ) + 1) - zN P e = VU)
    (hT : xN P ((s : ℕ) + 1) - zN P n = TU) (Pr : Profile (n - s - 1))
    (h1 : ∀ i : Fin (n - s - 1 + 1), Pr.xi i =
      xN P (Chain.skip (n + 1) (s + 1) i) - zN P (Chain.skip e s (n - s - 1)))
    (h2 : ∀ i : Fin (n - s - 1 + 1), Pr.zeta i =
      zN P (Chain.skip e s i) - zN P (Chain.skip e s (n - s - 1))) :
    betaDet (fun i : Fin (n - s - 1) => Pr.xi i.succ)
        (fun i : Fin (n - s - 1) => Pr.zeta i.castSucc) ∈ LowVars (TU - q) := by
  have hle := hb.le
  have he := e.2
  rw [betaDet_skip P Pr (n + 1) ((s : ℕ) + 1) e s _
    (by unfold Chain.skip; split_ifs <;> omega) (by unfold Chain.skip; split_ifs <;> omega) h1 h2]
  set g : ℕ → ℕ → Lambda := fun a b => jtFun P (Chain.skip (n + 1) ((s : ℕ) + 1) (a + 1))
      (Chain.skip (e : ℕ) s b) with hg
  have key1 := Chain.win_split g 0 0 ((e : ℕ) - s) (n - e - 1) (fun i j hi hid hj => by
      simp only [zero_add, hg]
      refine jtFun_zero_of_sep P hb.bot ?_ ?_
      · unfold Chain.skip; split_ifs <;> omega
      · unfold Chain.skip; split_ifs <;> omega)
  rw [show (e : ℕ) - s + (n - e - 1) = n - s - 1 by omega] at key1
  rw [key1]
  refine Subalgebra.mul_mem _ (win_mem_lowVars _ _ _ _ fun i j hi hj => ?_)
    (win_mem_lowVars _ _ _ _ fun i j hi hj => ?_)
  · have hx : xN P ((s : ℕ) + 2) < xN P ((s : ℕ) + 1) := xN_lt P (by omega) (by omega)
    have hz : zN P e < zN P ((e : ℕ) - 1) := zN_lt P (by omega) (by omega)
    simp only [hg]
    refine jtFun_mem_lowVars P (a0 := (s : ℕ) + 2) (c1 := (e : ℕ) - 1) ?_ ?_ ?_ ?_ ?_
    · unfold Chain.skip; split_ifs <;> omega
    · unfold Chain.skip; split_ifs <;> omega
    · unfold Chain.skip; split_ifs <;> omega
    · omega
    · omega
  · have hsep := xN_lt_zN_of_sep P hb.bot (a := (e : ℕ) + 2) (b := (e : ℕ)) (by omega)
      le_rfl (by omega)
    have hz : zN P n < zN P (n - 1) := zN_lt P (by omega) le_rfl
    simp only [hg]
    refine jtFun_mem_lowVars P (a0 := (e : ℕ) + 2) (c1 := n - 1) ?_ ?_ ?_ ?_ ?_
    · unfold Chain.skip; split_ifs <;> omega
    · unfold Chain.skip; split_ifs <;> omega
    · unfold Chain.skip; split_ifs <;> omega
    · omega
    · omega

/-- **A signed profile function is flat when its multiple is.** -/
theorem Dlt_mem_primeExt_of_signed (P : PivotSystem) {Q : Lambda} {s : ℕ+} {J : ℕ} {f : Lambda}
    (ε : ℤˣ) (h : P.Dlt s J (((ε : ℤ) : Lambda) * f) ∈ P.primeExt Q) :
    P.Dlt s J f ∈ P.primeExt Q := by
  have hC : P.Dlt s J (((ε : ℤ) : Lambda) * f) = iota (((ε : ℤ) : Lambda)) * P.Dlt s J f := by
    rw [PivotSystem.Dlt_mul, show (((ε : ℤ) : Lambda)) = C (((ε : ℤ) : ℚ)) by simp, P.Dlt_C]
    simp
  rw [hC] at h
  have h2 := PivotSystem.lowLoc_mul_primeExt (P := P) (P.iota_mem_lowLoc (((ε : ℤ) : Lambda))) h
  have hsq : iota (((ε : ℤ) : Lambda)) * iota (((ε : ℤ) : Lambda)) = 1 := by
    rw [← map_mul, ← Int.cast_mul]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  rw [← mul_assoc, hsq, one_mul] at h2
  exact h2

/-- **The derivative of the top cofactor vanishes above the band of the corner.** -/
theorem pderiv_top_eq_zero_of_corner_low {m : ℕ} (Pn : Profile m) {top : ℕ+}
    (hR : ((top : ℕ) : ℤ) = Pn.xi 0 - Pn.zeta (Fin.last m)) {B : ℕ}
    (hlow : betaDet (fun i : Fin m => Pn.xi i.succ) (fun i : Fin m => Pn.zeta i.castSucc) ∈
      LowVars B) {s : ℕ+} (hs : B < (s : ℕ)) : pderiv s (pderiv top Pn.schur) = 0 := by
  rw [pderiv_schur_top Pn top hR, Derivation.leibniz]
  have h1 : pderiv s ((-1 : Lambda) ^ m) = 0 := by
    have : (-1 : Lambda) ^ m = C ((-1 : ℚ) ^ m) := by simp
    rw [this]; exact pderiv_C
  have h2 : pderiv s
      (betaDet (fun i : Fin m => Pn.xi i.succ) (fun i : Fin m => Pn.zeta i.castSucc)) = 0 :=
    pderiv_eq_zero_of_mem_below (s := B + 1)
      (supported_mono (fun k hk => by simp only [Set.mem_ofPred_eq] at hk ⊢; omega) hlow)
      (by omega)
  simp [h1, h2]

/-- **The band hypothesis of `link_trunc`.**  A signed profile function of top label `jq + u`, whose
proper corner is low and whose signed multiple is flat modulo the prime, has its top cofactor
fixed and is itself flat on the band `(j - 1) q + u < s < j q + u`. -/
theorem numerator_band {η : MarkedInner} (hη : η.IsLegal) {j J : ℕ} (hj : 2 ≤ j) {Q : Lambda}
    {m : ℕ} (Pn : Profile m) (ε : ℤˣ)
    (htop : ((j * η.period.toNat + η.width : ℕ) : ℤ) = Pn.xi 0)
    (hlow : betaDet (fun i : Fin m => Pn.xi i.succ) (fun i : Fin m => Pn.zeta i.castSucc) ∈
      LowVars ((j - 1) * η.period.toNat + η.width))
    (hflat : ∀ s : ℕ+, η.period.toNat ≤ (s : ℕ) → (∀ i, 1 ≤ i → s ≠ (pivotSystemOfMark hη).x i) →
      (pivotSystemOfMark hη).Dlt s J (((ε : ℤ) : Lambda) * Pn.schur) ∈
        (pivotSystemOfMark hη).primeExt Q) :
    ∀ s : ℕ+, (j - 1) * η.period.toNat + η.width < s → (s : ℕ) < j * η.period.toNat + η.width →
      pderiv s (pderiv ((pivotSystemOfMark hη).x j) Pn.schur) = 0 ∧
        (pivotSystemOfMark hη).Dlt s J Pn.schur ∈ (pivotSystemOfMark hη).primeExt Q := by
  intro s hs1 hs2
  have hq0 : 0 < η.period.toNat := by have := hη.period_pos; omega
  have hR : ((((pivotSystemOfMark hη).x j : ℕ+) : ℕ) : ℤ) = Pn.xi 0 - Pn.zeta (Fin.last m) := by
    rw [pivotSystemOfMark_x hη (by omega), ← htop, Pn.zeta_last]; ring
  refine ⟨pderiv_top_eq_zero_of_corner_low Pn hR hlow hs1, ?_⟩
  have hjq : η.period.toNat ≤ (j - 1) * η.period.toNat := Nat.le_mul_of_pos_left _ (by omega)
  refine Dlt_mem_primeExt_of_signed _ ε (hflat s (by omega) fun i hi hsi => ?_)
  have hx := pivotSystemOfMark_x hη hi
  rw [← hsi] at hx
  have h1 : (j - 1) * η.period.toNat < i * η.period.toNat := by omega
  have h2 : i * η.period.toNat < j * η.period.toNat := by omega
  have := Nat.lt_of_mul_lt_mul_right h1
  have := Nat.lt_of_mul_lt_mul_right h2
  omega

end SkewRibbonPeriod
