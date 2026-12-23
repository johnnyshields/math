-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Clock/SelfLimitEx.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Clock/SelfLimitEx.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Clock/SelfLimitEx.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Contacts.Leading.SelfLimitFull

/-!
# The cross kernel and the balanced current at one generator with prescribed boards nonvanishing

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "`K_c = K_core + O(ν⁻¹)`, `B_c = O(ν⁻¹)`,
`K_core ≠ 0`", read from the contact calculation (`app:contacts`, `lem:contact-self-limit`).

`contact_self_limit_ex` is `contact_self_limit` for one generator function at which finitely many
further prescribed feasible sorted boards are also nonvanishing: the cross kernel `K(E, F)` has
order `ν^e` with nonzero leading coefficient, the balanced current has no coefficient of order
`ν^e` or above, and it vanishes exactly when the restored sets agree.

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Finset HahnSeries

variable {X Y ZE ZF : Finset ℤ} {m r t : ℤ}

theorem RigidSetup.currentSeries_coeff_zero {h : ℤ → HahnSeries ℤ ℝ} {RE LE RF LF : ℤ → HahnSeries ℤ ℝ}
    {A G : ℤ → ℝ} {εr εt : ℤ}
    (s : RigidSetup h X Y ZE ZF r t RE LE RF LF A G εr εt) (a b : ℤ → ℤ) (n : ℤ)
    (hn : n < 1 - (εr + εt)) :
    (currentSeries (rightImage h (RigidSetup.cols Y ZE ZF) RE)
      (leftImage h (RigidSetup.rows X ZE ZF) LF) LF RE (ZF \ ZE) (ZE \ ZF) a b).coeff n = 0 := by
  unfold currentSeries
  rw [coeff_add, coeff_sum_series, coeff_sum_series]
  have h1 : ∀ z ∈ ZF \ ZE,
      (((a z : ℤ) : HahnSeries ℤ ℝ) * (LF z * rightImage h (RigidSetup.cols Y ZE ZF) RE z)).coeff n
        = 0 := by
    intro z hz
    have hL := s.leading.own_L z hz
    have hw := s.leading.abs_w z hz
    rw [coeff_intCast_mul]
    have hp : (LF z * rightImage h (RigidSetup.cols Y ZE ZF) RE z).order =
        -(εr - 1) + -εt := by
      rw [order_mul_of_ne_zero, hL.2.1, hw.2.1]
      rw [hL.2.2, hw.2.2]
      exact mul_ne_zero (by simpa using hL.1) hw.1
    have := coeff_eq_zero_of_lt_order
      (x := LF z * rightImage h (RigidSetup.cols Y ZE ZF) RE z) (i := n) (by rw [hp]; omega)
    simp only [this, mul_zero]
  have h2 : ∀ z ∈ ZE \ ZF,
      (((b z : ℤ) : HahnSeries ℤ ℝ) * (leftImage h (RigidSetup.rows X ZE ZF) LF z * RE z)).coeff n
        = 0 := by
    intro z hz
    have hv := s.leading.abs_v z hz
    have hR := s.leading.own_R z hz
    rw [coeff_intCast_mul]
    have hp : (leftImage h (RigidSetup.rows X ZE ZF) LF z * RE z).order =
        -εr + -(εt - 1) := by
      rw [order_mul_of_ne_zero, hv.2.1, hR.2.1]
      rw [hv.2.2, hR.2.2]
      exact mul_ne_zero hv.1 (by simpa using hR.1)
    have := coeff_eq_zero_of_lt_order
      (x := leftImage h (RigidSetup.rows X ZE ZF) LF z * RE z) (i := n) (by rw [hp]; omega)
    simp only [this, mul_zero]
  rw [sum_eq_zero h1, sum_eq_zero h2, add_zero]

theorem contact_self_limit_ex (S : StandingF X Y ZE ZF m r t)
    (hint : ∀ z ∈ ZE \ ZF ∪ ZF \ ZE, t < z ∧ z < r)
    (Ex0 : Finset (Finset ℤ × Finset ℤ)) (hEx0 : ∀ q ∈ Ex0, Feas q.1 q.2) :
    ∃ hr : ℤ → ℝ, (∀ k < 0, hr k = 0) ∧ (∀ q ∈ Ex0, sdet hr q.1 q.2 ≠ 0) ∧
      ∃ Φ : ℝ, Φ ≠ 0 ∧
      ∀ RE LE RF LF : ℤ → HahnSeries ℤ ℝ,
        ContactData (hSeries hr) (X ∪ ZE) (X ∪ ZF) (Y ∪ ZE) (Y ∪ ZF) r t RE LE RF LF →
        HasLead (pairing (hSeries hr) (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) LF RE)
            ((if r ∈ X then 0 else 1) + (if t ∈ Y then 0 else 1)) Φ ∧
          (∀ n : ℤ, n < 1 - ((if r ∈ X then 0 else 1) + (if t ∈ Y then 0 else 1)) →
            (balanced (hSeries hr) (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) r t LF RE).coeff n
              = 0) ∧
          (balanced (hSeries hr) (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) r t LF RE = 0
            ↔ ZE = ZF) := by
  classical
  set I0 := anchorI X Y r t with hI0
  set C0 := anchorC X Y r t with hC0
  have eI : I0s X ZE r t = I0 := S.I0s_eq
  have eC : C0s Y ZE r t = C0 := S.C0s_eq
  have hr0 : 0 ≤ r := by have := S.t0; have := S.tr; omega
  have hrI : r ∉ I0 := by have := S.r_notin_I0s; rwa [eI] at this
  have htC : t ∉ C0 := by have := S.t_notin_C0s; rwa [eC] at this
  have fD : Feas I0 C0 := by have := S.feas_D; rwa [eI, eC] at this
  have fA : Feas (numA I0 C0 t r).1 (numA I0 C0 t r).2 := by
    have := S.feas_numA' hr0 (by rw [eI]; exact hrI)
    rwa [eI, eC] at this
  have fG : Feas (numG I0 C0 r t).1 (numG I0 C0 r t).2 := by
    have := S.feas_numG' (m := m) (z := t) (by have := S.tr; have := S.rm; omega)
      (by rw [eC]; exact htC)
    rwa [eI, eC] at this
  have fXY : Feas X Y := ⟨S.H.card_eq.symm, fun x => S.H.le x⟩
  set Ex : Finset (Finset ℤ × Finset ℤ) :=
    {(I0, C0), numA I0 C0 t r, numG I0 C0 r t, (X, Y)} ∪ Ex0 with hEx
  have hExF : ∀ q ∈ Ex, Feas q.1 q.2 := by
    intro q hq
    simp only [hEx, mem_union, mem_insert, mem_singleton] at hq
    rcases hq with (rfl | rfl | rfl | rfl) | hq
    exacts [fD, fA, fG, fXY, hEx0 q hq]
  haveI : Nonempty Unit := ⟨()⟩
  obtain ⟨hr, hneg, hExnz, H⟩ := contact_setup_family_ex (ι := Unit) (ZE := fun _ => ZE)
    (ZF := fun _ => ZF) (fun _ => S) (fun _ => hint) Ex hExF
  have nzI : sdet hr I0 C0 ≠ 0 := hExnz (I0, C0) (by simp [hEx])
  have nzA : sdet hr (numA I0 C0 t r).1 (numA I0 C0 t r).2 ≠ 0 :=
    hExnz (numA I0 C0 t r) (by simp [hEx])
  have nzG : sdet hr (numG I0 C0 r t).1 (numG I0 C0 r t).2 ≠ 0 :=
    hExnz (numG I0 C0 r t) (by simp [hEx])
  have nzXY : sdet hr X Y ≠ 0 := hExnz (X, Y) (by simp [hEx])
  set d := sdet hr I0 C0 with hd
  set Φ : ℝ := if r ∈ X then (-1) ^ pA I0 C0 t r *
        sdet hr (numA I0 C0 t r).1 (numA I0 C0 t r).2 / d
      else if t ∈ Y then (-1) ^ pG I0 C0 r t *
        sdet hr (numG I0 C0 r t).1 (numG I0 C0 r t).2 / d
      else -((-1) ^ (cG C0 r + cG I0 t) * sdet hr (I0.erase t) (C0.erase r)) / d with hΦ
  have hΦne : Φ ≠ 0 := by
    simp only [hΦ]
    split_ifs with h1 h2
    · exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) nzA) nzI
    · exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) nzG) nzI
    · have hrX : r ∉ X := h1
      have htY : t ∉ Y := h2
      have htX : t ∉ X := by
        rcases S.t_cases with ⟨a, b⟩ | ⟨a, b⟩
        · exact absurd a htY
        · exact S.ZE_not_X b
      have hrY : r ∉ Y := by
        rcases S.r_cases with ⟨a, b⟩ | ⟨a, b⟩
        · exact absurd a hrX
        · exact S.ZE_not_Y b
      have e1 : I0.erase t = X := by
        simp only [hI0, anchorI, htY, if_false, Finset.erase_eq_of_notMem hrX]
        simp [Finset.erase_insert htX]
      have e2 : C0.erase r = Y := by
        simp only [hC0, anchorC, hrX, if_false, Finset.erase_eq_of_notMem htY]
        simp [Finset.erase_insert hrY]
      rw [e1, e2]
      exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by norm_num)) nzXY)) nzI
  refine ⟨hr, hneg, fun q hq => hExnz q (by simp [hEx, hq]), Φ, hΦne, fun RE LE RF LF c => ?_⟩
  obtain ⟨A, G, εr, εt, hεr, hεt, hs, -⟩ := H (fun _ => RE) (fun _ => LE) (fun _ => RF)
    (fun _ => LF) (fun _ => c)
  have hself : HasLead (pairing (hSeries hr) (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF)
      LE RE) (εr + εt) Φ := by
    have hrt : r ≠ t := S.tr.ne'
    have rE : anchorRows (X ∪ ZE) (Y ∪ ZE) r t = I0 := S.rowsE.trans eI
    have cE : anchorCols (X ∪ ZE) (Y ∪ ZE) r t = C0 := S.colsE.trans eC
    have hcard : C0.card = I0.card := by have := S.card_diff_D; rwa [eI, eC] at this
    have hAE : (anchorRows (X ∪ ZE) (Y ∪ ZE) r t).card = I0.card := by rw [rE]
    have hBE : (anchorCols (X ∪ ZE) (Y ∪ ZE) r t).card = I0.card := by rw [cE]; exact hcard
    have detE : (anchorFin (fun a b => hr (a - b)) (X ∪ ZE) (Y ∪ ZE) r t hAE hBE).det = d :=
      anchorFin_det_eq rE cE
    have hdetE : (anchorFin (fun a b => hr (a - b)) (X ∪ ZE) (Y ∪ ZE) r t hAE hBE).det ≠ 0 := by
      rw [detE]; exact nzI
    have hDE := anchorDinv_mul (fun a b => hr (a - b)) (X ∪ ZE) (Y ∪ ZE) r t hAE hBE hdetE
    have hxE : ∀ a ∈ X ∪ ZE, a ≠ r →
        ∑ b ∈ Y ∪ ZE, ent (fun a b => hr (a - b)) a b * RE b = 0 := by
      intro a ha har
      have := c.RE_row a ha har
      unfold rightImage at this
      rw [← this]
      exact sum_congr rfl fun b _ => by rw [hSeries_ent]
    have hfE : pairing (hSeries hr) (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) LE RE =
        ∑ b ∈ Y ∪ ZE, ent (fun a b => hr (a - b)) r b * RE b := by
      show pairing (hSeries hr) ((X ∪ ZE) ∪ (X ∪ ZF)) ((Y ∪ ZE) ∪ (Y ∪ ZF)) LE RE = _
      rw [pairing_self_right c]
      unfold rightImage
      exact sum_congr rfl fun b _ => by rw [hSeries_ent]
    have hεr' : (if r ∈ C0 then (1 : ℤ) else 0) = εr := by
      rw [hεr]
      simp only [hC0, anchorC]
      by_cases hrX : r ∈ X
      · have hrY : r ∉ Y := Finset.disjoint_left.mp S.dXY hrX
        simp [hrX, hrY, mem_erase]
      · simp [hrX]
    have hεt' : (if t ∈ I0 then (1 : ℤ) else 0) = εt := by
      rw [hεt]
      simp only [hI0, anchorI]
      by_cases htY : t ∈ Y
      · have htX : t ∉ X := fun h => Finset.disjoint_left.mp S.dXY h htY
        simp [htY, htX, mem_erase]
      · simp [htY]
    by_cases hrX : r ∈ X
    · have hrY : r ∉ Y := Finset.disjoint_left.mp S.dXY hrX
      have hrE : r ∉ ZE := fun h => S.ZE_not_X h hrX
      have ha0 : r ∉ Y ∪ ZE := by simp [hrY, hrE]
      have hlf : labelForcing (fun a b => hr (a - b)) (X ∪ ZE) (Y ∪ ZE) r t
          (anchorDinv (fun a b => hr (a - b)) (X ∪ ZE) (Y ∪ ZE) r t hAE hBE) r = Φ := by
        have h1 := forcing_mul_det' (hr := hr) (hA := hAE) (hB := hBE) rE cE hdetE hrI
        rw [detE] at h1
        simp only [hΦ, hrX, if_true]
        rw [eq_div_iff nzI]
        exact h1
      have key := (label_leading (fun a b => hr (a - b)) c.r_mem_E c.t_mem_E RE c.RE_t hxE _ hDE r
        ha0).2 (by rw [hlf]; exact hΦne)
      have e1 : labelEps (X ∪ ZE) (Y ∪ ZE) r t = εr + εt := by
        simp only [labelEps, rE]
        rw [hεt', hεr]
        simp [hrX]
      rw [e1, hlf] at key
      rw [hfE]
      exact key
    · by_cases htY : t ∈ Y
      · have htX : t ∉ X := fun h => Finset.disjoint_left.mp S.dXY h htY
        have htE : t ∉ ZE := by
          rcases S.t_cases with ⟨a, b⟩ | ⟨a, b⟩
          · exact b
          · exact absurd htY a
        let S' : StandingF X Y ZE ZE m r t := ⟨S.toStanding, S.dE, S.rmem, S.tmem⟩
        have rF : anchorRows (Y ∪ ZE) (X ∪ ZE) t r = C0 := S'.rowsF.trans eC
        have cF : anchorCols (Y ∪ ZE) (X ∪ ZE) t r = I0 := S'.colsF.trans eI
        have hAT : (anchorRows (Y ∪ ZE) (X ∪ ZE) t r).card = I0.card := by rw [rF]; exact hcard
        have hBT : (anchorCols (Y ∪ ZE) (X ∪ ZE) t r).card = I0.card := by rw [cF]
        have detT : (anchorFin (fun a b => hr (b - a)) (Y ∪ ZE) (X ∪ ZE) t r hAT hBT).det = d :=
          anchorFin_det_eq_T cF rF
        have hdetT : (anchorFin (fun a b => hr (b - a)) (Y ∪ ZE) (X ∪ ZE) t r hAT hBT).det ≠ 0 := by
          rw [detT]; exact nzI
        have hDT := anchorDinv_mul (fun a b => hr (b - a)) (Y ∪ ZE) (X ∪ ZE) t r hAT hBT hdetT
        have hxT : ∀ a ∈ Y ∪ ZE, a ≠ t →
            ∑ b ∈ X ∪ ZE, ent (fun a b => hr (b - a)) a b * LE b = 0 := by
          intro a ha hat
          have := c.LE_col a ha hat
          unfold leftImage at this
          rw [← this]
          exact sum_congr rfl fun b _ => by rw [hSeries_ent', mul_comm]
        have hfE' : pairing (hSeries hr) (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) LE RE =
            ∑ b ∈ X ∪ ZE, ent (fun a b => hr (b - a)) t b * LE b := by
          show pairing (hSeries hr) ((X ∪ ZE) ∪ (X ∪ ZF)) ((Y ∪ ZE) ∪ (Y ∪ ZF)) LE RE = _
          rw [pairing_self_left c]
          unfold leftImage
          exact sum_congr rfl fun b _ => by rw [hSeries_ent', mul_comm]
        have ha0 : t ∉ X ∪ ZE := by simp [htX, htE]
        have hlf : labelForcing (fun a b => hr (b - a)) (Y ∪ ZE) (X ∪ ZE) t r
            (anchorDinv (fun a b => hr (b - a)) (Y ∪ ZE) (X ∪ ZE) t r hAT hBT) t = Φ := by
          have h1 := forcing_mul_det_T' (hr := hr) (hA := hAT) (hB := hBT) cF rF hdetT htC
          rw [detT] at h1
          simp only [hΦ, hrX, htY, if_true, if_false]
          rw [eq_div_iff nzI]
          exact h1
        have key := (label_leading (fun a b => hr (b - a)) c.t_mem_E c.r_mem_E LE c.LE_r hxT _ hDT t
          ha0).2 (by rw [hlf]; exact hΦne)
        have e1 : labelEps (Y ∪ ZE) (X ∪ ZE) t r = εr + εt := by
          simp only [labelEps, rF]
          rw [hεr', hεt]
          simp [htY]
        rw [e1, hlf] at key
        rw [hfE']
        exact key
      · have htX : t ∉ X := by
          rcases S.t_cases with ⟨a, b⟩ | ⟨a, b⟩
          · exact absurd a htY
          · exact S.ZE_not_X b
        have hρA : r ∈ anchorCols (X ∪ ZE) (Y ∪ ZE) r t := by
          rw [cE]; simp [hC0, anchorC, hrX]
        have hτI : t ∈ anchorRows (X ∪ ZE) (Y ∪ ZE) r t := by
          rw [rE]; simp [hI0, anchorI, htY]
        have hent := anchorDinv_entry_mul_det (hr := hr) (hA := hAE) (hB := hBE) rE cE hρA hτI
          hdetE
        rw [detE] at hent
        have hΦeq : -(anchorDinv (fun a b => hr (a - b)) (X ∪ ZE) (Y ∪ ZE) r t hAE hBE
            ⟨r, hρA⟩ ⟨t, hτI⟩) = Φ := by
          have : anchorDinv (fun a b => hr (a - b)) (X ∪ ZE) (Y ∪ ZE) r t hAE hBE
              ⟨r, hρA⟩ ⟨t, hτI⟩ = (-1) ^ (cG C0 r + cG I0 t) * sdet hr (I0.erase t) (C0.erase r) / d :=
            by rw [eq_div_iff nzI]; exact hent
          simp only [hΦ, hrX, htY, if_false]
          rw [this, neg_div]
        have key := label_self_one (fun a b => hr (a - b)) c.r_mem_E c.t_mem_E hrt hρA RE c.RE_t hxE
          hτI _ hDE (by rw [hΦeq]; exact hΦne)
        rw [hΦeq] at key
        have e1 : εr + εt = 2 := by rw [hεr, hεt]; simp [hrX, htY]
        rw [e1, hfE]
        exact key
  have hcross := (hs ()).crossK_hasLead hself
  rw [hεr, hεt] at hself hcross
  refine ⟨hcross, fun n hn => ?_, (hs ()).balanced_eq_zero_iff⟩
  rw [RigidSetup.current_of_B (hs ())]
  exact (hs ()).currentSeries_coeff_zero _ _ n (by rw [hεr, hεt] at *; exact hn)

end Contacts

end SkewRibbonPeriod
