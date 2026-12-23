-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SelfEmptyChain.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SelfEmptyChain.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SelfEmptyChain.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SelfEmptyInst

/-!
# The chain's kernel and Schur complement at an empty self-rotational finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The empty finer": the
chain's restoration kernel `eKernelH` of the raised matrix `K_Q`, `Q = M r - w`, is `C_{x, M-y}` of
the chart of `J` (`chain_kerC`), and its Schur complement `eZ` over the coarse ports is the chart
alphabet `Z_{xy} = φ_{x-y}` (`chain_Z`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section chain

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) (hph : μ.HasPhases 0 0)
  {V : Diagram}

set_option maxHeartbeats 1600000 in
theorem chain_kerC (hW : μ.W = ∅) (hV : IsConnectedSkew V) {t : ℤ × ℤ}
    (ht : μ.E = translate t (rotate μ.E)) {L w : ℕ} (hw0 : 0 < w) (hw : w < span μ.E)
    {g q : ℕ → ℕ → FractionRing Lambda} {φ : ℕ → FractionRing Lambda}
    (hrec : ChartRecurrence (span μ.E) L (chartC μ.E) (chartD μ.E) (fun n => hΛ (n : ℤ)) φ g q)
    (hML : span V ≤ L + 1) (x y : Fin (betaX V).card) (hx1 : 1 ≤ portXs V x)
    (hy1 : portYs V y < span V) (hnm : portXs V x + (span V - portYs V y) ≤ L + 1) :
    eKernelH hl hc hph (V := V) (eRaisedH hl hc hph (V := V)
        ((span V : ℤ) * μ.period - w)) x y =
      kerC (span μ.E) w (chartD μ.E) (chartC μ.E) (chartPhi φ) q g (portXs V x)
        (span V - portYs V y) := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  have hper := empty_period_eq hW hl hc
  have hr : 0 < span μ.E := by
    have := (period_span hl).1; omega
  have hdisj : ∀ i ∈ chartI μ.E, i ∉ chartD μ.E := fun i hi hd => (Finset.mem_sdiff.mp hd).2 hi
  have hDb : ∀ d ∈ chartD μ.E, 0 < d ∧ d < span μ.E := fun d hd => by
    have := Finset.mem_Ioo.mp (Finset.mem_sdiff.mp hd).1; exact this
  have hh0 : (fun n : ℕ => hΛ (n : ℤ)) 0 = 1 := by simp [hΛ, hh]
  have hrow := chartR_I_zero hr (chartI_bounds hJ) hdisj hrec hML
  have hN : IsUnit (jtMat hΛ (eIM μ V) (eCM μ 0 V) rfl (eCM_cardH hl hc hph V)).det := by
    refine isUnit_iff_ne_zero.mpr ?_
    exact nat_det_ne (ordinaryNativeDataH hl hc hph) hΛ (fun _ hn => hΛ_of_neg hn) (span V) rfl
      (eCM_cardH hl hc hph V) (eHBH hl hc hph) (eHCH hl hc hph)
  have hR : ∀ e, e ∈ eIM μ V ↔ ∃ j < span V, ∃ i ∈ chartI μ.E, e = (i : ℤ) + j * ((span μ.E : ℕ) : ℤ) := by
    intro e; rw [eIM_iff hW hl hc, ← hper]
  have hCl : ∀ e, e ∈ eCM μ 0 V ↔ ∃ j < span V, ∃ c ∈ chartC μ.E, e = (c : ℤ) + j * ((span μ.E : ℕ) : ℤ) := by
    intro e; rw [eCM_iff hW hl hc, ← hper]
  have key := restore_ports_kerC_gen (r := span μ.E) (M := span V) (k := (eIM μ V).card) (L := L)
    (w := w) hr hw0 hw (chartI_bounds hJ) (chartC_bounds hJ) hDb
    (chartI_of_chartC hJ ht) (chartC_of_chartI hJ ht) hR hCl rfl (eCM_cardH hl hc hph V)
    (portXs V) (portYs V) hrec hh0 hrow hΛ_eq_Hl (ρ := μ.period) (Q := (span V : ℤ) * μ.period - w)
    hper rfl hN x y hx1 (portXs_le hV x) hy1 hnm
  have eQ0 : natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) 0 =
      Matrix.of fun (a : Fin (eIM μ V).card) (y : Fin (betaX V).card) =>
        hΛ ((eIM μ V).orderEmbOfFin rfl a - μ.period * (portYs V y : ℤ)) := by
    ext a y; simp [natQ0]
  have eP : natP hΛ μ.period (cutCp μ 0) (cutCm μ) (span V) (eCM_cardH hl hc hph V) (portXs V) 0 =
      Matrix.of fun (x : Fin (betaX V).card) (b : Fin (eIM μ V).card) =>
        hΛ (μ.period * (portXs V x : ℤ) - (eCM μ 0 V).orderEmbOfFin (eCM_cardH hl hc hph V) b) := by
    ext x b; simp [natP]
  have eK : eRaisedH hl hc hph (V := V) ((span V : ℤ) * μ.period - w) =
      Matrix.of fun (a b : Fin (eIM μ V).card ⊕ Fin (betaX V).card) =>
        hΛ (((span V : ℤ) * μ.period - w) +
          Sum.elim ((eIM μ V).orderEmbOfFin rfl) (fun x => μ.period * (portXs V x : ℤ)) a -
          Sum.elim ((eCM μ 0 V).orderEmbOfFin (eCM_cardH hl hc hph V))
            (fun y => μ.period * (portYs V y : ℤ)) b) := by
    ext a b
    rcases a with a | a <;> rcases b with b | b <;>
      simp [eRaisedH, eRows, eColsH]
  unfold eKernelH
  rw [eQ0, eP, eK]
  exact key

set_option maxHeartbeats 1600000 in
theorem chain_Z (hW : μ.W = ∅) (hV : IsConnectedSkew V) {t : ℤ × ℤ}
    (ht : μ.E = translate t (rotate μ.E)) {L : ℕ}
    {g q : ℕ → ℕ → FractionRing Lambda} {φ : ℕ → FractionRing Lambda}
    (hrec : ChartRecurrence (span μ.E) L (chartC μ.E) (chartD μ.E) (fun n => hΛ (n : ℤ)) φ g q)
    (hML : span V ≤ L + 1) (x y : Fin (betaX V).card) (hxL : portXs V x ≤ L)
    (hyx : portYs V y ≤ portXs V x) :
    eZ hl hc hph (V := V) x y = chartPhi φ (portXs V x - portYs V y) := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  have hper := empty_period_eq hW hl hc
  have hr : 0 < span μ.E := by
    have := (period_span hl).1; omega
  have hdisj : ∀ i ∈ chartI μ.E, i ∉ chartD μ.E := fun i hi hd => (Finset.mem_sdiff.mp hd).2 hi
  have hh0 : (fun n : ℕ => hΛ (n : ℤ)) 0 = 1 := by simp [hΛ, hh]
  have hrow := chartR_I_zero hr (chartI_bounds hJ) hdisj hrec hML
  have hN : IsUnit (jtMat hΛ (eIM μ V) (eCM μ 0 V) rfl (eCM_cardH hl hc hph V)).det := by
    refine isUnit_iff_ne_zero.mpr ?_
    exact nat_det_ne (ordinaryNativeDataH hl hc hph) hΛ (fun _ hn => hΛ_of_neg hn) (span V) rfl
      (eCM_cardH hl hc hph V) (eHBH hl hc hph) (eHCH hl hc hph)
  have hR : ∀ e, e ∈ eIM μ V ↔ ∃ j < span V, ∃ i ∈ chartI μ.E, e = (i : ℤ) + j * ((span μ.E : ℕ) : ℤ) := by
    intro e; rw [eIM_iff hW hl hc, ← hper]
  have hCl : ∀ e, e ∈ eCM μ 0 V ↔ ∃ j < span V, ∃ c ∈ chartC μ.E, e = (c : ℤ) + j * ((span μ.E : ℕ) : ℤ) := by
    intro e; rw [eCM_iff hW hl hc, ← hper]
  have key := schurZ_entry_gen (r := span μ.E) (M := span V) (k := (eIM μ V).card) (L := L)
    hr (chartI_bounds hJ) (chartC_bounds hJ)
    (chartI_of_chartC hJ ht) (chartC_of_chartI hJ ht) hR hCl rfl (eCM_cardH hl hc hph V)
    (portXs V) (portYs V) hrec hh0 hrow hΛ_eq_Hl (ρ := μ.period) hper hN x y (portXs_le hV x)
    hxL hyx
  have eQ0 : natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) 0 =
      Matrix.of fun (a : Fin (eIM μ V).card) (y : Fin (betaX V).card) =>
        hΛ ((eIM μ V).orderEmbOfFin rfl a - μ.period * (portYs V y : ℤ)) := by
    ext a y; simp [natQ0]
  have eP : natP hΛ μ.period (cutCp μ 0) (cutCm μ) (span V) (eCM_cardH hl hc hph V) (portXs V) 0 =
      Matrix.of fun (x : Fin (betaX V).card) (b : Fin (eIM μ V).card) =>
        hΛ (μ.period * (portXs V x : ℤ) - (eCM μ 0 V).orderEmbOfFin (eCM_cardH hl hc hph V) b) := by
    ext x b; simp [natP]
  have eH : natH hΛ μ.period (portXs V) (portYs V) 0 0 =
      Matrix.of fun (x y : Fin (betaX V).card) =>
        hΛ (μ.period * (portXs V x : ℤ) - μ.period * (portYs V y : ℤ)) := by
    ext x y; simp [natH]
  unfold eZ
  rw [eQ0, eP, eH]
  exact key

set_option maxHeartbeats 1600000 in
theorem chain_Z_neg (hW : μ.W = ∅) (hV : IsConnectedSkew V) {t : ℤ × ℤ}
    (ht : μ.E = translate t (rotate μ.E)) {L : ℕ}
    {g q : ℕ → ℕ → FractionRing Lambda} {φ : ℕ → FractionRing Lambda}
    (hrec : ChartRecurrence (span μ.E) L (chartC μ.E) (chartD μ.E) (fun n => hΛ (n : ℤ)) φ g q)
    (hML : span V ≤ L + 1) (x y : Fin (betaX V).card)
    (hyx : portXs V x < portYs V y) :
    eZ hl hc hph (V := V) x y = 0 := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  have hper := empty_period_eq hW hl hc
  have hr : 0 < span μ.E := by
    have := (period_span hl).1; omega
  have hdisj : ∀ i ∈ chartI μ.E, i ∉ chartD μ.E := fun i hi hd => (Finset.mem_sdiff.mp hd).2 hi
  have hh0 : (fun n : ℕ => hΛ (n : ℤ)) 0 = 1 := by simp [hΛ, hh]
  have hrow := chartR_I_zero hr (chartI_bounds hJ) hdisj hrec hML
  have hN : IsUnit (jtMat hΛ (eIM μ V) (eCM μ 0 V) rfl (eCM_cardH hl hc hph V)).det := by
    refine isUnit_iff_ne_zero.mpr ?_
    exact nat_det_ne (ordinaryNativeDataH hl hc hph) hΛ (fun _ hn => hΛ_of_neg hn) (span V) rfl
      (eCM_cardH hl hc hph V) (eHBH hl hc hph) (eHCH hl hc hph)
  have hR : ∀ e, e ∈ eIM μ V ↔ ∃ j < span V, ∃ i ∈ chartI μ.E, e = (i : ℤ) + j * ((span μ.E : ℕ) : ℤ) := by
    intro e; rw [eIM_iff hW hl hc, ← hper]
  have hCl : ∀ e, e ∈ eCM μ 0 V ↔ ∃ j < span V, ∃ c ∈ chartC μ.E, e = (c : ℤ) + j * ((span μ.E : ℕ) : ℤ) := by
    intro e; rw [eCM_iff hW hl hc, ← hper]
  have key := schurZ_entry_neg_gen (r := span μ.E) (M := span V) (k := (eIM μ V).card)
    hr (chartI_bounds hJ) (chartC_bounds hJ)
    (chartI_of_chartC hJ ht) (chartC_of_chartI hJ ht) hR hCl rfl (eCM_cardH hl hc hph V)
    (portXs V) (portYs V) hrow hΛ_eq_Hl (ρ := μ.period) hper hN x y (portXs_le hV x)
    hyx
  have eQ0 : natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) 0 =
      Matrix.of fun (a : Fin (eIM μ V).card) (y : Fin (betaX V).card) =>
        hΛ ((eIM μ V).orderEmbOfFin rfl a - μ.period * (portYs V y : ℤ)) := by
    ext a y; simp [natQ0]
  have eP : natP hΛ μ.period (cutCp μ 0) (cutCm μ) (span V) (eCM_cardH hl hc hph V) (portXs V) 0 =
      Matrix.of fun (x : Fin (betaX V).card) (b : Fin (eIM μ V).card) =>
        hΛ (μ.period * (portXs V x : ℤ) - (eCM μ 0 V).orderEmbOfFin (eCM_cardH hl hc hph V) b) := by
    ext x b; simp [natP]
  have eH : natH hΛ μ.period (portXs V) (portYs V) 0 0 =
      Matrix.of fun (x y : Fin (betaX V).card) =>
        hΛ (μ.period * (portXs V x : ℤ) - μ.period * (portYs V y : ℤ)) := by
    ext x y; simp [natH]
  unfold eZ
  rw [eQ0, eP, eH]
  exact key

end chain

end SkewRibbonRecognition
