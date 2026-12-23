-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastFinal.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastFinal.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastFinal.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.MixedEmptyProofsLastLettersZ
import SkewRibbonRecognition.Boundary.MixedEmptyReader

/-!
# The recovery of the outer at an empty upper over a mixed inner

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the end of the proof.

* `reader_core`: equal row-domino parents of `E = V ∘_μ J` and `U = V' ∘_μ J` give equal
  first-row cofactors `C_y` of `V` and `V'` at every column `y ≤ M - 2`.
* `mixedEmptyReader_proved`: the hypothesis `MixedEmptyReader` of the appendix.
* `mixedEmptyCore_proved`, `mixedEmptyUpper_proved`: its consequences `MixedEmptyCore` and
  `MixedEmptyUpper`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries Matrix Finset SkewGluing Comparison

theorem beta_inj {b b' v r : ℤ} (hb : 1 ≤ b) (hbr : b < r) (hb' : 1 ≤ b') (hbr' : b' < r)
    (hv : 1 ≤ v) (hvr : v < r) (h : (b + v) % r = (b' + v) % r) : b = b' := by
  rcases mod_cases b v r hb hbr hv hvr with ⟨-, e⟩ | ⟨-, e⟩ <;>
    rcases mod_cases b' v r hb' hbr' hv hvr with ⟨-, e'⟩ | ⟨-, e'⟩ <;> omega

theorem coeff_split {K : Type*} [Field K] (d : ℕ) (F Z a Tst : K⟦X⟧) (c : Prop) [Decidable c]
    (m : ℕ) :
    coeff m (X ^ d * (F + if c then X * Z else 0) + a * Tst) =
      coeff m (X ^ d * F + a * Tst) + if c then coeff m (X ^ (d + 1) * Z) else 0 := by
  by_cases hc : c
  · simp only [hc, if_true]
    have : X ^ d * (F + X * Z) + a * Tst = (X ^ d * F + a * Tst) + X ^ (d + 1) * Z := by ring
    rw [this, map_add]
  · simp [hc]

theorem sign_step {n : ℕ} (PV PV' : Profile n) (hxi0 : PV.xi 0 = PV'.xi 0)
    (hsch : PV.schur = PV'.schur) (εV εV' : ℤˣ) (M : ℕ) (hM : 3 ≤ M)
    (hcfin : ∀ c : ℤ, 0 ≤ c → c ≤ (M : ℤ) - 2 →
      ((εV : ℤ) : Lambda) * topCof PV c = ((εV' : ℤ) : Lambda) * topCof PV' c) :
    ∀ c : ℤ, 0 ≤ c → c ≤ (M : ℤ) - 2 → topCof PV c = topCof PV' c := by
  have hx0 : topCof PV 0 ≠ 0 := (topCof_ne_zero_iff PV 0).mpr ⟨Fin.last n, PV.zeta_last⟩
  have hz := hcfin 0 le_rfl (by omega)
  rw [← topCof_zero_eq hxi0 hsch] at hz
  have hz' : ((εV : ℤ) : Lambda) = ((εV' : ℤ) : Lambda) := mul_right_cancel₀ hx0 hz
  intro c hc0' hc1
  have := hcfin c hc0' hc1
  rw [← hz'] at this
  exact mul_left_cancel₀ (Int.cast_ne_zero.mpr εV.ne_zero) this

set_option maxHeartbeats 3200000 in
theorem reader_core (L : LandingData) (hd : L.μ.case = .d)
    (hrowS : cellSchur (emptyRow L.E) = cellSchur (emptyRow L.U))
    {n : ℕ} {PV PV' : Profile n} (hV : cellProfile L.V = ⟨n, PV⟩)
    (hV' : cellProfile L.V' = ⟨n, PV'⟩) :
    ∀ c : ℤ, 0 ≤ c → c ≤ (span L.V : ℤ) - 2 → topCof PV c = topCof PV' c := by
  classical
  have hl0 := L.legal
  have hV0 := L.connV
  have hV0' := L.connV'
  have hsp3 := L.span_ge
  have hspan := L.span_eq
  have hl := legalNonempty_of_d hl0 hd
  have hE := hl0.isConnectedSkew_compose hV0
  have hE' := hl0.isConnectedSkew_compose hV0'
  have hS : cellSchur (L.μ.compose L.V) = cellSchur (L.μ.compose L.V') := cellSchur_E_eq_U L
  obtain ⟨s, t, hph⟩ := phases_of_d hl0 hd
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl0 hd hph
  have hnar := hl0.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hv := width_mem_markRows hl0 hd hph
  -- the profiles of `E` and `U`
  obtain ⟨nE, PE, hPE⟩ : ∃ nE, ∃ PE : Profile nE,
      cellProfile (L.μ.compose L.V) = ⟨nE, PE⟩ := ⟨_, _, rfl⟩
  obtain ⟨nU, PU, hPU⟩ : ∃ nU, ∃ PU : Profile nU,
      cellProfile (L.μ.compose L.V') = ⟨nU, PU⟩ := ⟨_, _, rfl⟩
  obtain rfl : nU = nE := by
    have := cellProfile_fst_eq hE hE' hS
    rw [hPE, hPU] at this; exact this.symm
  obtain ⟨W, hW, hid⟩ := obs_identity hl0 hd hV0 hV0' hsp3 hspan hPE hPU hrowS hS
  -- the enumerations of the fixed phases
  obtain ⟨n0, q, bph, cph, xlow0, ycol0, σ0, αkD, αrD, hbi, hci, hbph, hcph, -, -, -, -⟩ :=
    exists_elim_data hl0 hd hph hV0 hv
  obtain ⟨εV, hrV⟩ := reader_gen hl0 hd hph hV0 hv bph cph hbi hci hbph hcph αkD αrD
  obtain ⟨εV', hrV'⟩ := reader_gen hl0 hd hph hV0' hv bph cph hbi hci hbph hcph αkD αrD
  rw [hPE, hV] at hrV
  rw [hPU, hV'] at hrV'
  have hb0 : ∀ i, 0 ≤ bph i ∧ bph i < L.μ.period := fun i => by
    rcases (hbph (bph i)).mp ⟨i, rfl⟩ with ⟨h1, -⟩ | h1
    · have := markRows_bounds (μ := L.μ) _ h1; omega
    · have := privRows_bounds (μ := L.μ) _ h1; omega
  have hc0 : ∀ i, 0 ≤ cph i ∧ cph i < L.μ.period := fun i => by
    rcases (hcph (cph i)).mp ⟨i, rfl⟩ with ⟨h1, -⟩ | h1
    · have := markCols_bounds (μ := L.μ) (t := t) _ h1; omega
    · have := privCols_bounds (μ := L.μ) _ h1; omega
  have hcne : ∀ j, cph j ≠ t ∧ cph j ≠ s := fun j => by
    rcases (hcph (cph j)).mp ⟨j, rfl⟩ with ⟨h1, h2⟩ | h1
    · refine ⟨fun e => ?_, h2⟩
      rw [e] at h1
      simp [markCols] at h1
    · have := privCols_bounds (μ := L.μ) _ h1
      exact ⟨by omega, by omega⟩
  have hcon : ∀ (β : ℤ) (d : ℕ),
      (constBlock hF bph cph).det ≠ 0 ∧
      coeff 0 (elimSchur hF L.μ.period bph cph L.μ.width t s β d 0 1) ≠ 0 ∧
      coeff 0 (elimSchur hF L.μ.period bph cph L.μ.width t s β d 0 0) ≠ 0 :=
    fun β d => mixed_consts_ne_zero hl0 hd hph bph cph hbi hci hbph hcph β d
  -- the level `I` and the chosen index `b0`
  obtain ⟨b0, hb0I⟩ := obsI_nonempty hl0 hd
  obtain ⟨hb01, hb0r, hb0B, hb0m, -, -⟩ := obsI_props hl0 hb0I
  have hβB : ∀ b ∈ obsI L.μ, (∀ i, bph i ≠ (b + L.μ.width) % L.μ.period) ∧
      (L.μ.width : ℤ) ≠ (b + L.μ.width) % L.μ.period := fun b hb => by
    obtain ⟨-, -, -, hbm, -, -⟩ := obsI_props hl0 hb
    refine ⟨fun i e => hbm ?_, fun e => hbm ?_⟩
    · rw [← e]
      exact (nativeRows_iff hl0 hd hph _).mpr (by
        rcases (hbph (bph i)).mp ⟨i, rfl⟩ with ⟨h1, -⟩ | h1
        · exact Or.inl h1
        · exact Or.inr h1)
    · rw [← e]; exact width_mem_nativeRows hl0 hd
  have hpiv : t = 0 ∨ ∃ j0, cph j0 = 0 ∧
      (Matrix.of fun (i k : Fin q ⊕ Unit) =>
        hF (Sum.elim bph (fun _ => (L.μ.width : ℤ)) i -
          Sum.elim (fun j => if j = j0 then t else cph j) (fun _ => s) k)).det ≠ 0 := by
    by_cases ht : t = 0
    · exact Or.inl ht
    · right
      have ht' : 0 < t := by omega
      have h0 : ∃ i, cph i = 0 := by
        rw [hcph 0]
        left
        refine ⟨?_, by omega⟩
        simp only [markCols, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨by omega, ⟨by omega, by omega⟩, Yw_zero _⟩
      obtain ⟨j0, hj0⟩ := h0
      exact ⟨j0, hj0, cramer_pivot_ne_zero hl0 hd hph bph cph hbi hci hbph hcph ht' j0 hj0⟩
  obtain ⟨Fs, hFs⟩ := exists_letters_Z hl0.period_pos hF (fun m hm => hF_neg hm) bph cph
    (fun i => (hb0 i).1) (fun i => (hc0 i).1) L.μ.width t s ht0 hts (fun i => (hb0 i).2)
    (fun i => (hc0 i).2) hnar.2 (by omega) (hcon 0 0).1
    (fun β' _ _ => ⟨(hcon β' 0).2.1, (hcon β' 0).2.2⟩) hci hcne hpiv
    (β := (b0 + L.μ.width) % L.μ.period) (Int.emod_nonneg _ hl0.period_pos.ne')
    (Int.emod_lt_of_pos _ hl0.period_pos) (hβB b0 hb0I)
  -- the data of the readable rows
  have hMr : (span (L.μ.compose L.V) : ℤ) = (span L.V : ℤ) * L.μ.period + L.μ.width :=
    mixedG_E_span hl0 hV0 hsp3 hd
  obtain ⟨cc, hcc⟩ : ∃ cc : ℤ → FractionRing Lambda, ∀ b, cc b =
      (constBlock hF bph cph).det ^ (span L.V) * (capBlock hF L.μ.width bph cph αkD).det *
      (coeff 0 (elimSchur hF L.μ.period bph cph L.μ.width t s ((b + L.μ.width) % L.μ.period)
        (dOf b L.μ.width L.μ.period) 0 1)) ^ (span L.V) *
      (tauOf (elimSchur hF L.μ.period bph cph L.μ.width t s ((b + L.μ.width) % L.μ.period)
        (dOf b L.μ.width L.μ.period))) ^ n := ⟨_, fun _ => rfl⟩
  obtain ⟨base, hbase⟩ : ∃ base : ℤ → (FractionRing Lambda)⟦X⟧ → ℕ → FractionRing Lambda,
      ∀ b Tst m, base b Tst m = coeff m (X ^ (dOf b L.μ.width L.μ.period) *
        Fs ((b + L.μ.width) % L.μ.period) +
        C (tauOf (elimSchur hF L.μ.period bph cph L.μ.width t s ((b + L.μ.width) % L.μ.period) 0) *
          coeff 0 (X ^ (dOf b L.μ.width L.μ.period) *
            elimSchur hF L.μ.period bph cph L.μ.width t s ((b + L.μ.width) % L.μ.period) 0 1 1)) *
          Tst) := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨sh, hsh⟩ : ∃ sh : ℤ → (FractionRing Lambda)⟦X⟧ → ℕ → FractionRing Lambda,
      ∀ b Z m, sh b Z m = if (b + L.μ.width) % L.μ.period = (b0 + L.μ.width) % L.μ.period then
        coeff m (X ^ (dOf b L.μ.width L.μ.period + 1) * Z) else 0 := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℤ → FractionRing Lambda, ∀ b, w b = algebraMap Lambda _ (W b) :=
    ⟨_, fun _ => rfl⟩
  have key : ∀ (Tst : (FractionRing Lambda)⟦X⟧), coeff 0 Tst = 1 → ∀ Z : (FractionRing Lambda)⟦X⟧,
      ∑ b ∈ obsI L.μ, w b * cc b *
        ((εV : FractionRing Lambda) * ∑ j : Fin (n + 1),
            (base b Tst (span L.V - (PV.zeta j).toNat) + sh b Z (span L.V - (PV.zeta j).toNat)) *
              evalT Tst (topCof PV (PV.zeta j)) -
          (εV' : FractionRing Lambda) * ∑ j : Fin (n + 1),
            (base b Tst (span L.V - (PV'.zeta j).toNat) + sh b Z (span L.V - (PV'.zeta j).toNat)) *
              evalT Tst (topCof PV' (PV'.zeta j))) = 0 := by
    intro Tst hT Z
    obtain ⟨h', hneg', hag, hconst, htT, hres⟩ := hFs Tst hT Z
    have h0' : h' 0 = 1 := by rw [hag 0 hl0.period_pos]; exact hF_zero
    have hcb : constBlock h' bph cph = constBlock hF bph cph := by
      ext i j
      simp only [constBlock, Matrix.of_apply]
      exact hag _ (by have := (hb0 i).2; have := (hc0 j).1; omega)
    have hcap : capBlock h' L.μ.width bph cph αkD = capBlock hF L.μ.width bph cph αkD := by
      unfold capBlock; rw [hcb]
    have hco : ∀ (β : ℤ) (d : ℕ), 0 ≤ β → β < L.μ.period → ∀ i j,
        coeff 0 (elimSchur h' L.μ.period bph cph L.μ.width t s β d i j) =
          coeff 0 (elimSchur hF L.μ.period bph cph L.μ.width t s β d i j) :=
      fun β d h1 h2 i j => by
        have := congrFun (congrFun (hconst β h1 h2 d) i) j
        simpa [constMat, coeff_zero_eq_constantCoeff] using this
    have hagree : ∀ m, m < L.μ.period →
        evalH h' (hh m) = algebraMap Lambda (FractionRing Lambda) (hh m) := fun m hm => by
      rw [evalH_hh hneg' h0']; exact hag m hm
    have hid' := congrArg (evalH h') hid
    rw [map_sum, map_zero] at hid'
    have hterm : ∀ b ∈ obsI L.μ, evalH h' (W b * (rowRep PE ((span (L.μ.compose L.V) : ℤ) + b -
        L.μ.period) - rowRep PU ((span (L.μ.compose L.V) : ℤ) + b - L.μ.period))) =
        w b * cc b *
        ((εV : FractionRing Lambda) * ∑ j : Fin (n + 1),
            (base b Tst (span L.V - (PV.zeta j).toNat) + sh b Z (span L.V - (PV.zeta j).toNat)) *
              evalT Tst (topCof PV (PV.zeta j)) -
          (εV' : FractionRing Lambda) * ∑ j : Fin (n + 1),
            (base b Tst (span L.V - (PV'.zeta j).toNat) + sh b Z (span L.V - (PV'.zeta j).toNat)) *
              evalT Tst (topCof PV' (PV'.zeta j))) := by
      intro b hb
      obtain ⟨hb1, hbr, hbB, hbm, -, -⟩ := obsI_props hl0 hb
      obtain ⟨hd1, heq, hβ0, hβr, hdβ⟩ := beta_data b L.μ.width L.μ.period (span L.V) hb1 hbr
        (by omega) hnar.2
      have hrowarg : (span (L.μ.compose L.V) : ℤ) + b - L.μ.period =
          L.μ.period * (((span L.V : ℕ) : ℤ) - dOf b L.μ.width L.μ.period) +
            (b + L.μ.width) % L.μ.period := by rw [heq, hMr]
      have hD' : (constBlock h' bph cph).det ≠ 0 := by rw [hcb]; exact (hcon 0 0).1
      have hG' : coeff 0 (elimSchur h' L.μ.period bph cph L.μ.width t s
          ((b + L.μ.width) % L.μ.period) (dOf b L.μ.width L.μ.period) 0 1) ≠ 0 := by
        rw [hco _ _ hβ0 hβr 0 1]; exact (hcon ((b + L.μ.width) % L.μ.period) (dOf b L.μ.width L.μ.period)).2.1
      have hA' : coeff 0 (elimSchur h' L.μ.period bph cph L.μ.width t s
          ((b + L.μ.width) % L.μ.period) (dOf b L.μ.width L.μ.period) 0 0) ≠ 0 := by
        rw [hco _ _ hβ0 hβr 0 0]; exact (hcon ((b + L.μ.width) % L.μ.period) (dOf b L.μ.width L.μ.period)).2.2
      have htau : tauOf (elimSchur h' L.μ.period bph cph L.μ.width t s
          ((b + L.μ.width) % L.μ.period) (dOf b L.μ.width L.μ.period)) =
          tauOf (elimSchur hF L.μ.period bph cph L.μ.width t s
          ((b + L.μ.width) % L.μ.period) (dOf b L.μ.width L.μ.period)) := by
        unfold tauOf; rw [hco _ _ hβ0 hβr 0 0, hco _ _ hβ0 hβr 0 1]
      have hQE := hrV h' hneg' h0' ((b + L.μ.width) % L.μ.period) (dOf b L.μ.width L.μ.period)
        hβr hdβ hD' hG' hA'
      have hQU := hrV' h' hneg' h0' ((b + L.μ.width) % L.μ.period) (dOf b L.μ.width L.μ.period)
        hβr hdβ hD' hG' hA'
      rw [← hspan] at hQU
      rw [hcb, hcap, hco _ _ hβ0 hβr 0 1, htau] at hQE hQU
      simp only [htT _ hβ0 hβr (dOf b L.μ.width L.μ.period),
        hres _ hβ0 hβr (dOf b L.μ.width L.μ.period)] at hQE hQU
      rw [map_mul, map_sub, hrowarg, (hW b hb).2 (evalH h') (algebraMap Lambda _) hagree, ← hw,
        hQE, hQU, hcc b]
      simp only [hbase, hsh, coeff_split]
      ring
    rw [Finset.sum_congr rfl hterm] at hid'
    exact hid'
  -- the nonvanishing factors
  have hw0 : w b0 ≠ 0 := by
    rw [hw]
    intro h0
    exact (hW b0 hb0I).1 ((IsFractionRing.injective Lambda (FractionRing Lambda))
      (by rw [h0, map_zero]))
  have hcc0 : cc b0 ≠ 0 := by
    rw [hcc]
    obtain ⟨hD0, hG0, hA0⟩ := hcon ((b0 + L.μ.width) % L.μ.period)
      (dOf b0 L.μ.width L.μ.period)
    have hcap0 := capBlock_det_ne_zero hF (fun m hm => hF_neg hm) L.μ.width bph cph αkD αrD hD0
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hD0) hcap0) (pow_ne_zero _ hG0))
      (pow_ne_zero _ (by unfold tauOf; exact div_ne_zero hA0 hG0))
  obtain ⟨TB, hTB⟩ : ∃ TB : (FractionRing Lambda)⟦X⟧ → ℤ → (FractionRing Lambda)⟦X⟧ →
      FractionRing Lambda, ∀ Tst b Z, TB Tst b Z = w b * cc b *
        ((εV : FractionRing Lambda) * ∑ j : Fin (n + 1),
            (base b Tst (span L.V - (PV.zeta j).toNat) + sh b Z (span L.V - (PV.zeta j).toNat)) *
              evalT Tst (topCof PV (PV.zeta j)) -
          (εV' : FractionRing Lambda) * ∑ j : Fin (n + 1),
            (base b Tst (span L.V - (PV'.zeta j).toNat) + sh b Z (span L.V - (PV'.zeta j).toNat)) *
              evalT Tst (topCof PV' (PV'.zeta j))) := ⟨_, fun _ _ _ => rfl⟩
  have key' : ∀ Tst, coeff 0 Tst = 1 → ∀ Z, ∑ b ∈ obsI L.μ, TB Tst b Z = 0 := fun Tst hT Z => by
    rw [Finset.sum_congr rfl (fun b _ => hTB Tst b Z)]; exact key Tst hT Z
  have hMV : (PV.xi 0) = (span L.V : ℤ) := (xi_zero_profile hV0 hV).symm
  have hMV' : (PV'.xi 0) = (span L.V : ℤ) := by
    rw [hspan]; exact (xi_zero_profile hV0' hV').symm
  have hcfin : ∀ c : ℤ, 0 ≤ c → c ≤ (span L.V : ℤ) - 2 →
      ((εV : ℤ) : Lambda) * topCof PV c = ((εV' : ℤ) : Lambda) * topCof PV' c := by
    intro c hc0' hc1
    apply lambda_ext
    intro Tst hT
    obtain ⟨hd1, -⟩ := beta_data b0 L.μ.width L.μ.period (span L.V) hb01 hb0r (by omega) hnar.2
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = (span L.V : ℤ) - dOf b0 L.μ.width L.μ.period - 1 - c :=
      ⟨((span L.V : ℤ) - dOf b0 L.μ.width L.μ.period - 1 - c).toNat, by omega⟩
    have hk1 := key' Tst hT (X ^ k)
    have hk0 := key' Tst hT 0
    have hdiff : ∑ b ∈ obsI L.μ, (TB Tst b (X ^ k) - TB Tst b 0) =
        TB Tst b0 (X ^ k) - TB Tst b0 0 := by
      refine Finset.sum_eq_single b0 (fun b hb hne => ?_) (fun h => absurd hb0I h)
      obtain ⟨hb1, hbr, -⟩ := obsI_props hl0 hb
      have hne' : (b + L.μ.width) % L.μ.period ≠ (b0 + L.μ.width) % L.μ.period := fun h =>
        hne (beta_inj hb1 hbr hb01 hb0r (by omega) hnar.2 h)
      rw [sub_eq_zero, hTB, hTB]
      simp only [hsh, if_neg hne']
    rw [Finset.sum_sub_distrib, hk1, hk0, sub_zero] at hdiff
    have hsum : ∀ (P : Profile n), P.xi 0 = (span L.V : ℤ) →
        ∑ j : Fin (n + 1), coeff (span L.V - (P.zeta j).toNat)
          (X ^ (dOf b0 L.μ.width L.μ.period + 1) * X ^ k : (FractionRing Lambda)⟦X⟧) *
          evalT Tst (topCof P (P.zeta j)) = evalT Tst (topCof P c) := fun P hP => by
      have e1 : ∀ m, coeff m (X ^ (dOf b0 L.μ.width L.μ.period + 1) * X ^ k :
          (FractionRing Lambda)⟦X⟧) = if m = dOf b0 L.μ.width L.μ.period + 1 + k then 1 else 0 :=
        fun m => by rw [← pow_add, coeff_X_pow]
      simp only [e1, ite_mul, one_mul, zero_mul]
      rw [sum_ite_topCof P hP Tst (e := dOf b0 L.μ.width L.μ.period + 1 + k) (by omega)]
      congr 2
      push_cast
      omega
    have hfin : TB Tst b0 (X ^ k) - TB Tst b0 0 =
        w b0 * cc b0 * ((εV : FractionRing Lambda) * evalT Tst (topCof PV c) -
          (εV' : FractionRing Lambda) * evalT Tst (topCof PV' c)) := by
      rw [hTB, hTB]
      simp only [hsh, if_true, mul_zero, map_zero, add_mul, Finset.sum_add_distrib, add_zero]
      rw [hsum PV hMV, hsum PV' hMV']
      ring
    rw [hfin] at hdiff
    have h0 := hdiff.symm
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd h1 (mul_ne_zero hw0 hcc0)
    · rw [map_mul, map_mul, map_intCast, map_intCast]
      exact sub_eq_zero.mp h1
  -- the sign
  have hxi0 : PV.xi 0 = PV'.xi 0 := by rw [hMV, hMV']
  have hsch : PV.schur = PV'.schur := by
    have := L.schur_eq
    rw [cellSchur_of_isConnectedSkew hV0, cellSchur_of_isConnectedSkew hV0', hV, hV'] at this
    exact this
  exact sign_step PV PV' hxi0 hsch εV εV' (span L.V) hsp3 hcfin

theorem mixedEmptyReader_proved : MixedEmptyReader := by
  intro L hd hline hrow n P P' hV hV' y hy
  have hMV : P.xi 0 = (span L.V : ℤ) := (xi_zero_profile L.connV hV).symm
  by_cases hy0 : y < 0
  · have hz : ∀ (Q : Profile n), topCof Q y = 0 := fun Q => topCof_eq_zero Q fun j e => by
      have := Q.zeta_strictAnti.antitone (Fin.le_last j)
      rw [Q.zeta_last] at this
      omega
    rw [hz P, hz P']
  · exact reader_core L hd hrow hV hV' y (not_lt.mp hy0) (by omega)

/-- **`rt:mixed-empty`, the recovery.**  Equal row-domino parents on a type-(d) finer force
`V' = V` up to translation. -/
theorem mixedEmptyCore_proved : MixedEmptyCore := mixedEmptyCore_of_reader mixedEmptyReader_proved

/-- **`rt:mixed-empty`.**  At a mixed finer with empty upper, the prescribed fiber. -/
theorem mixedEmptyUpper_proved : MixedEmptyUpper := mixedEmptyUpper_of_core mixedEmptyCore_proved

end SkewRibbonRecognition
