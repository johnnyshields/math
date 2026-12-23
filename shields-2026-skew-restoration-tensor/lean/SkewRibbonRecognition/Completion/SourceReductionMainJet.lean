-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionMainJet.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionMainJet.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionMainJet.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionMainClear
import SkewRibbonRecognition.Completion.SourceReductionJetTop
import SkewRibbonRecognition.Completion.SourceReductionTopStruct
import SkewRibbonRecognition.Completion.SourceReductionPivotCoeffRow

/-!
# The cleared main-channel coefficients as weight jets

`shields-2026-skew-ribbon-recognition.tex`, proof of `rt:principal-star` ("The normalized mask
budget" and "All four channels and the tail observation"): the local factors `B`, `C` are fixed by
`∂_{t_*}`, because every label of a marked or private determinant is below the tag label.  So the
diagonal weights `eRl`, `eSl` are jets of weight `0` and every loss (`eRl_jet`, `eSl_jet`), and the
coarse coefficient of the port pair `(x, y)` is a jet of weight
`(2 Σ xs - 2 Σ ys - 2 xs x + 2 ys y₀) + (2 Σ xs - 2 Σ ys - 2 xs x₀ + 2 ys y)` and loss `2 L₀ + 2`
(`e_coarse_pair_jet`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset Matrix SkewGluing SkewRibbonRecognition.Comparison

section dhZero

variable {r v : ℤ} {Bp Bm Cp Cm : Finset ℤ}

/-- **The local determinants are fixed by the tag derivative.** -/
theorem dh_jtDet_native_zero (d : NativeData r v Bp Bm Cp Cm) (n : ℕ+) (hn : r ≤ (n : ℤ)) :
    dh n (jtDet hh Bp Cp) = 0 ∧ dh n (jtDet hh Bm Cm) = 0 := by
  constructor
  · refine dh_jtDet_zero n _ _ fun i hi c hc => ?_
    have := d.hp i hi; have := d.hp' c hc; have := d.hv
    omega
  · refine dh_jtDet_zero n _ _ fun i hi c hc => ?_
    have := d.hm i hi; have := d.hm' c hc; have := d.hv0
    omega

end dhZero

section mainJet

theorem Jet.of_dh_zero {w : ℕ+ → ℕ} {D : Derivation ℚ Lambda Lambda} {a δ : ℤ} {p : Lambda}
    (hp : ZDeg w a p) (hd : D p = 0) : Jet w D a δ p := ⟨hp, by rw [hd]; exact ZDeg.zero _⟩

theorem Jet.pow {w : ℕ+ → ℕ} {D : Derivation ℚ Lambda Lambda} {a δ : ℤ} {p : Lambda}
    (hp : Jet w D a δ p) (k : ℕ) : Jet w D (a * k) δ (p ^ k) := by
  induction k with
  | zero => simpa using Jet.one (w := w) (D := D) δ
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, mul_add, mul_one]
    exact ih.mul hp

theorem Jet.negOnePow {w : ℕ+ → ℕ} {D : Derivation ℚ Lambda Lambda} (δ : ℤ) (k : ℕ) :
    Jet w D 0 δ ((-1 : Lambda) ^ k) := by
  rcases neg_one_pow_eq_or Lambda k with h | h <;> rw [h]
  · exact Jet.one δ
  · exact (Jet.one δ).neg

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)

include hl hc hph hW in
/-- **`B C` is a jet of weight `0`** for every loss. -/
theorem eBC_jet {w : ℤ} (hw0 : 0 ≤ w) (hwv : w < μ.width) {L0 : ℤ} (hL : 0 < L0) (n : ℕ+)
    (hn : (n : ℤ) = μ.period * L0 + 2 * μ.width - w) (δ : ℤ) :
    Jet (pivW μ.period μ.width) (dh n) 0 δ (eBC μ t) := by
  obtain ⟨hr, hv0, hv⟩ := ord_bounds hl hc hph hW
  have hd := ordinaryNativeData hl hc hph hW
  have hnr : μ.period ≤ (n : ℤ) := by rw [hn]; nlinarith
  obtain ⟨h1, h2⟩ := dh_jtDet_native_zero hd n hnr
  refine Jet.of_dh_zero ?_ ?_
  · have a1 := jtDet_zdeg_zero hr hv0 hv (pot_bp hd hr) (pot_cp hd hr)
    have a2 := jtDet_zdeg_zero hr hv0 hv (pot_bm hd hr) (pot_cm hd hr)
    have := a1.mul a2
    simpa [eBC] using this
  · unfold eBC
    rw [Derivation.leibniz, h1, h2]; simp

include hl hc hph hW in
theorem eRl_jet {w : ℤ} (hw0 : 0 ≤ w) (hwv : w < μ.width) {L0 : ℤ} (hL : 0 < L0) (n : ℕ+)
    (hn : (n : ℤ) = μ.period * L0 + 2 * μ.width - w) (δ : ℤ) (a : Fin (betaX V).card) :
    Jet (pivW μ.period μ.width) (dh n) 0 δ (eRl μ t V a) := by
  have := (Jet.negOnePow (w := pivW μ.period μ.width) (D := dh n) δ
    (portXs V a * ((cutBp μ).card + (cutBm μ).card))).mul
    ((eBC_jet hl hc hph hW hw0 hwv hL n hn δ).pow (portXs V a))
  simpa [eRl] using this

include hl hc hph hW in
theorem eSl_jet {w : ℤ} (hw0 : 0 ≤ w) (hwv : w < μ.width) {L0 : ℤ} (hL : 0 < L0) (n : ℕ+)
    (hn : (n : ℤ) = μ.period * L0 + 2 * μ.width - w) (δ : ℤ) (b : Fin (betaX V).card) :
    Jet (pivW μ.period μ.width) (dh n) 0 δ (eSl μ t V b) := by
  have := (Jet.negOnePow (w := pivW μ.period μ.width) (D := dh n) δ
    (portYs V b * ((cutCp μ t).card + (cutCm μ).card))).mul
    ((eBC_jet hl hc hph hW hw0 hwv hL n hn δ).pow (span V - portYs V b))
  simpa [eSl] using this

include hl hc hph hW in
/-- **The coarse coefficient of a port pair is a jet.** -/
theorem e_coarse_pair_jet {w : ℤ} (hw0 : 0 ≤ w) (hwv : w < μ.width) {L0 : ℤ} (hL : 0 < L0)
    (n : ℕ+) (hn : (n : ℤ) = μ.period * L0 + 2 * μ.width - w)
    (y0 x0 x y : Fin (betaX V).card) :
    Jet (pivW μ.period μ.width) (dh n)
      (0 + 0 + ((∑ a, 2 * (portXs V a : ℤ) - 2 * (portXs V x : ℤ)) -
          (∑ b, 2 * (portYs V b : ℤ) - 2 * (portYs V y0 : ℤ))) +
        ((∑ a, 2 * (portXs V a : ℤ) - 2 * (portXs V x0 : ℤ)) -
          (∑ b, 2 * (portYs V b : ℤ) - 2 * (portYs V y : ℤ)))) (2 * L0 + 2)
      (eRl μ t V x * eSl μ t V y *
        (adjugate (coarseGm μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t
          (portXs V) (portYs V))) y0 x *
        (adjugate (coarseGm μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t
          (portXs V) (portYs V))) y x0) := by
  obtain ⟨hr, hv0, hv⟩ := ord_bounds hl hc hph hW
  obtain ⟨hs0, hs, hsp, ht0, ht, htp⟩ := eHyps hl hc hph hW
  have hd := ordinaryNativeData hl hc hph hW
  have hM : ∀ a b, Jet (pivW μ.period μ.width) (dh n) (2 * (portXs V a : ℤ) - 2 * (portYs V b : ℤ))
      (2 * L0 + 2) (coarseGm μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t
        (portXs V) (portYs V) a b) := fun a b =>
    coarseGm_jet hd hs0 hs hsp ht0 ht htp (portXs V) (portYs V) hL
      (e := 2 * (μ.width : ℤ) - w) (by omega) n (by rw [hn]; ring) a b
  have h1 := Jet.adjugate _ (fun a => 2 * (portXs V a : ℤ)) (fun b => 2 * (portYs V b : ℤ)) hM y0 x
  have h2 := Jet.adjugate _ (fun a => 2 * (portXs V a : ℤ)) (fun b => 2 * (portYs V b : ℤ)) hM y x0
  exact (((eRl_jet hl hc hph hW hw0 hwv hL n hn _ x).mul
    (eSl_jet hl hc hph hW hw0 hwv hL n hn _ y)).mul h1).mul h2

end mainJet

end SkewRibbonRecognition
