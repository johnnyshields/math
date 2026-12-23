-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Clock/Splice.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Clock/Splice.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Clock/Splice.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.WindowMatch

/-!
# The clocked Witt sum of a parent as a balanced current at arbitrary contacts

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "The full gradient gives `δ_{Bg} Q_S / κ(S) = K_c`,
`𝔇_{Bg}(λ) Q_S / κ(S) = -B_c + (r g - λ) K_c`."

For the parent labels `rowsH`, `colsH` (top `N`, bottom `0`) and a shift `s`, the observer of
clock `c` applies `ψ_c(z) = (z - c) h_{z-s}` to the Schur complement.  `wSum` is the observer for an
arbitrary weight `ψ` vanishing below `s`; `wSum_eq_pairing` writes it as a double sum of the
shifted restricted coframes `restL` and `restR`.  Two specializations:

* `clockSum_eq_neg_balanced`: for any contact row `r` and contact column `t` with
  `r - t = c - s`, the clock-`c` observer is minus the balanced current at `(r, t)` of the
  restricted coframes (`fourSum_eq_neg_balanced` is the case `c = N`, `r = N - s`, `t = 0`);
* `hallSum_eq_pairing`: the Hall observer is the pairing `K` of the restricted coframes.

Hence the clock-`c` observer is `-B + (r - t - (r_0 - t_0)) K` for any other split of the same
difference, which is the form `-B_c + (r g - λ) K_c`.

**Differs from the paper's route.**  The weight is carried as a function, not as a derivation of
the Schur function.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset Contacts Response HahnSeries

section Core

variable {n : ℕ} (I C : Fin n → ℤ) (N : ℤ) {K : Type*} [Field K] (hL : ℤ → K)

/-- The observer with weight `ψ` applied to the Schur complement `h_N - w A⁻¹ b`. -/
noncomputable def wSum (ψ : ℤ → K) : K :=
  ψ N - ∑ j, ψ (N - C j) * lU I C hL j - ∑ i, lV I C N hL i * ψ (I i)
    + ∑ i, ∑ j, lV I C N hL i * ψ (I i - C j) * lU I C hL j

theorem fourSum_eq_wSum (s : ℕ) : fourSum I C N s hL = wSum I C N hL (lPsi N s hL) := rfl

/-- The observer as a double sum over the full label sets. -/
theorem wSum_eq_double (ψ : ℤ → K) (hI : Function.Injective I) (hIN : ∀ i, I i ≠ N)
    (hC : Function.Injective C) (hC0 : ∀ j, C j ≠ 0) :
    wSum I C N hL ψ = ∑ x ∈ insert N (univ.image I), ∑ y ∈ insert 0 (univ.image C),
      coframeL I C N hL x * coframeR I C hL y * ψ (x - y) := by
  rw [sum_rows hL hI hIN (fun x c => ∑ y ∈ insert 0 (univ.image C),
    c * coframeR I C hL y * ψ (x - y))]
  rw [sum_cols hL hC hC0 (fun y c => 1 * c * ψ (N - y))]
  rw [Finset.sum_congr rfl fun i _ =>
    sum_cols hL hC hC0 (fun y c => -lV I C N hL i * c * ψ (I i - y))]
  unfold wSum
  simp only [sub_zero, Finset.sum_add_distrib]
  have e1 : ∑ i, -lV I C N hL i * 1 * ψ (I i) = -∑ i, lV I C N hL i * ψ (I i) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ j, 1 * -lU I C hL j * ψ (N - C j) = -∑ j, ψ (N - C j) * lU I C hL j := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  have e3 : ∑ i, ∑ j, -lV I C N hL i * -lU I C hL j * ψ (I i - C j) =
      ∑ i, ∑ j, lV I C N hL i * ψ (I i - C j) * lU I C hL j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2, e3]
  ring

end Core

section Transfer

open SkewGluing Matrix

variable {n : ℕ} (I C : Fin n → ℤ) (N : ℤ)

theorem lU_smul {K : Type*} [Field K] (hL : ℤ → K) {c : K} (hc : c ≠ 0) :
    lU I C (fun z => c * hL z) = lU I C hL := by
  have hM : lMat I C (fun z => c * hL z) = c • lMat I C hL := by
    ext i j; simp [lMat]
  unfold lU
  rw [hM, inv_smul_field hc]
  ext i
  simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  have : (fun i => c * hL (I i)) = c • fun i => hL (I i) := by ext; simp
  rw [this, Matrix.mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

theorem lV_smul {K : Type*} [Field K] (hL : ℤ → K) {c : K} (hc : c ≠ 0) :
    lV I C N (fun z => c * hL z) = lV I C N hL := by
  have hM : lMat I C (fun z => c * hL z) = c • lMat I C hL := by
    ext i j; simp [lMat]
  unfold lV
  rw [hM, inv_smul_field hc]
  have : (fun j => c * hL (N - C j)) = c • fun j => hL (N - C j) := by ext; simp
  rw [this, Matrix.vecMul_smul, Matrix.smul_vecMul]
  ext j
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

/-- Homogeneity: scaling the letters and the weight by `c` scales the observer by `c`. -/
theorem wSum_smul {K : Type*} [Field K] (hL : ℤ → K) (ψ : ℤ → K) {c : K} (hc : c ≠ 0) :
    wSum I C N (fun z => c * hL z) (fun z => c * ψ z) = c * wSum I C N hL ψ := by
  unfold wSum
  simp only [lU_smul I C hL hc, lV_smul I C N hL hc, mul_sub, mul_add, Finset.mul_sum]
  congr 1
  · congr 1
    · congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The observer of a weight `ψ : ℤ → Λ`, cleared by the adjugate. -/
noncomputable def clearedW (ψ : ℤ → Lambda) : Lambda :=
  (jtMatrix I C).det ^ 2 * ψ N
    - (jtMatrix I C).det * ∑ j, ψ (N - C j) * adjU I C j
    - (jtMatrix I C).det * ∑ i, adjV I C N i * ψ (I i)
    + ∑ i, ∑ j, adjV I C N i * ψ (I i - C j) * adjU I C j

/-- The evaluated observer is `(e det)⁻²` times the image of the cleared polynomial. -/
theorem wSum_comp {K : Type*} [Field K] (e : Lambda →+* K) (ψ : ℤ → Lambda)
    (hd : e (jtMatrix I C).det ≠ 0) :
    wSum I C N (fun z => e (hh z)) (fun z => e (ψ z)) =
      ((e (jtMatrix I C).det)⁻¹) ^ 2 * e (clearedW I C N ψ) := by
  set δ := (e (jtMatrix I C).det)⁻¹ with hδ
  have hδd : δ * e (jtMatrix I C).det = 1 := inv_mul_cancel₀ hd
  unfold wSum
  simp only [lU_comp, lV_comp, evU_eq I C e hd, evV_eq I C N e hd]
  unfold clearedW
  simp only [map_add, map_sub, map_mul, map_pow, map_sum, mul_add, mul_sub, Finset.mul_sum]
  rw [← hδ]
  have e1 : δ ^ 2 * (e (jtMatrix I C).det ^ 2 * e (ψ N)) = e (ψ N) := by
    linear_combination (δ * e (jtMatrix I C).det + 1) * e (ψ N) * hδd
  rw [e1]
  congr 1
  · congr 1
    · congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      linear_combination (-(δ * e (ψ (N - C j)) * e (adjU I C j))) * hδd
    · refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (-(δ * e (adjV I C N i) * e (ψ (I i)))) * hδd
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

/-- **Transfer of a derivation zero.**  A derivation `D` with `D (ι h_z) = ι (ψ z)` that kills the
normalized function `f_S` makes the observer of weight `ψ` vanish at the images of the `h_z` under
every ring homomorphism into a field not killing `det A`. -/
theorem wSum_eq_zero_of_der (D : @Derivation ℚ LamK LamK _ _ _ OreLocalization.instAlgebra _ _) (ψ : ℤ → Lambda)
    (hD : ∀ z, D (iota (hh z)) = iota (ψ z)) (hDz : D (srcF I C N) = 0)
    {K : Type*} [Field K] (e : Lambda →+* K) (hd : e (jtMatrix I C).det ≠ 0) :
    wSum I C N (fun z => e (hh z)) (fun z => e (ψ z)) = 0 := by
  have hκ : (jtMatrix I C).det ≠ 0 := fun h => hd (by rw [h, map_zero])
  have hdι : iota (jtMatrix I C).det ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda LamK)).mpr hκ
  have h1 := derivation_srcF I C N D (fun z => iota (ψ z)) hD hκ
  rw [hDz] at h1
  have hU : srcU I C = lU I C (fun z => iota (hh z)) := by rw [lU_comp]; rfl
  have hV : srcV I C N = lV I C N (fun z => iota (hh z)) := by rw [lV_comp]; rfl
  have h2 : wSum I C N (fun z => iota (hh z)) (fun z => iota (ψ z)) = 0 := by
    unfold wSum
    rw [← hU, ← hV]
    exact h1.symm
  rw [wSum_comp I C N iota ψ hdι] at h2
  have h3 : iota (clearedW I C N ψ) = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) (inv_ne_zero hdι)
    · exact h
  have h4 : clearedW I C N ψ = 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective Lambda LamK)).mp h3
  rw [wSum_comp I C N e ψ hd, h4, map_zero, mul_zero]

/-- **The coherent extension of a weighted annihilator.**  At the contact generators
`h_0 = ν`, `h_k = hr k`, a derivation zero `D f_S = 0` with `D (ι h_z) = (W z) ι h_{z-s}` gives
`wSum = 0` for the weight `z ↦ W z · h_{z-s}` on the letters `hSeries hr`. -/
theorem wSum_hSeries_eq_zero {hr : ℤ → ℝ} (hneg : ∀ k < 0, hr k = 0) (s : ℕ) (W : ℤ → ℤ)
    (D : @Derivation ℚ LamK LamK _ _ _ OreLocalization.instAlgebra _ _)
    (hD : ∀ z, D (iota (hh z)) = iota (((W z : ℤ) : Lambda) * hh (z - s)))
    (hDz : D (srcF I C N) = 0) (hdet : (lMat I C (hSeries hr)).det ≠ 0) :
    wSum I C N (hSeries hr) (fun z => ((W z : ℤ) : HahnSeries ℤ ℝ) * hSeries hr (z - s)) = 0 := by
  have hcomp : (fun z => nuEval hr (hh z)) = fun z => nuInv * hSeries hr z :=
    funext (nuEval_hh hneg)
  have hd : nuEval hr (jtMatrix I C).det ≠ 0 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← lMat_comp, hcomp]
    have : lMat I C (fun z => nuInv * hSeries hr z) = nuInv • lMat I C (hSeries hr) := by
      ext i j; simp [lMat]
    rw [this, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ nuInv_ne_zero) hdet
  have h := wSum_eq_zero_of_der I C N D (fun z => ((W z : ℤ) : Lambda) * hh (z - s)) hD hDz
    (nuEval hr) hd
  have hψ : (fun z => nuEval hr (((W z : ℤ) : Lambda) * hh (z - s))) =
      fun z => nuInv * (((W z : ℤ) : HahnSeries ℤ ℝ) * hSeries hr (z - s)) := by
    funext z
    rw [map_mul, map_intCast, nuEval_hh hneg]; ring
  rw [hψ, hcomp, wSum_smul I C N _ _ nuInv_ne_zero] at h
  exact (mul_eq_zero.mp h).resolve_left nuInv_ne_zero

end Transfer

section Clocks

open SkewGluing

variable {n : ℕ} (I C : Fin n → ℤ) (N : ℤ)

/-- **The clock-`lam` zero on the normalized function as a vanishing observer.**  The clock
`𝔇_s(lam)` with `lam` an integer kills `f_S` exactly when the observer of weight
`(z - s - lam) h_{z-s}` vanishes at the contact generators. -/
theorem clock_wSum_eq_zero {hr : ℤ → ℝ} (hneg : ∀ k < 0, hr k = 0) {s : ℕ} (hs : 1 ≤ s)
    (lam : ℤ) (hDz : fracDer (clockDer s (lam : ℚ)) (srcF I C N) = 0)
    (hdet : (lMat I C (hSeries hr)).det ≠ 0) :
    wSum I C N (hSeries hr)
      (fun z => ((z - s - lam : ℤ) : HahnSeries ℤ ℝ) * hSeries hr (z - s)) = 0 := by
  refine wSum_hSeries_eq_zero I C N hneg s (fun z => z - s - lam) (fracDer (clockDer s (lam : ℚ)))
    (fun z => ?_) hDz hdet
  have h := wittK_iota_hh (lam + s) hs z
  unfold wittK at h
  rw [show (((lam + s : ℤ) - s : ℤ) : ℚ) = (lam : ℚ) by push_cast; ring] at h
  rw [h, map_mul, map_intCast]
  have e : ((z - (lam + s : ℤ) : ℤ) : ℚ) = ((z - s - lam : ℤ) : ℚ) := by push_cast; ring
  rw [e]
  exact (@Algebra.smul_def ℚ LamK _ _ OreLocalization.instAlgebra _ _).trans
    (by congr 1; exact map_intCast (@algebraMap ℚ LamK _ _ OreLocalization.instAlgebra) _)

/-- **The Hall zero on the normalized function as a vanishing observer.** -/
theorem hall_wSum_eq_zero {hr : ℤ → ℝ} (hneg : ∀ k < 0, hr k = 0) {s : ℕ} (hs : 1 ≤ s)
    (hDz : fracDer (hallDer s) (srcF I C N) = 0) (hdet : (lMat I C (hSeries hr)).det ≠ 0) :
    wSum I C N (hSeries hr) (fun z => hSeries hr (z - s)) = 0 := by
  have h := wSum_hSeries_eq_zero I C N hneg s (fun _ => 1) (fracDer (hallDer s))
    (fun z => by rw [fracDer_algebraMap, hallDer_hh hs]; simp) hDz hdet
  simpa using h

end Clocks

section Match

variable {rowsH colsH : Finset ℤ} {N : ℤ} {s : ℕ} (hr : ℤ → ℝ) (hneg : ∀ k < 0, hr k = 0)
  (hN : N ∈ rowsH) (h0 : 0 ∈ colsH) (hrowsH : ∀ x ∈ rowsH, x ≤ N)
  (hcolsH : ∀ y ∈ colsH, 0 ≤ y)
  (hc : (colsH.erase 0).card = (rowsH.erase N).card)

include hN h0 hrowsH hcolsH in
/-- **The observer of any weight vanishing below `s` as a double sum of restricted coframes.** -/
theorem wSum_eq_pairing (ψ : ℤ → HahnSeries ℤ ℝ) (hψ : ∀ z < (s : ℤ), ψ z = 0)
    {rowsU colsU : Finset ℤ} (hRU : rowsF rowsH s ⊆ rowsU)
    (hCU : colsE colsH (N - s) ⊆ colsU) :
    wSum (desc (rowsH.erase N) rfl) (desc (colsH.erase 0) hc) N (hSeries hr) ψ =
      ∑ x ∈ rowsU, ∑ y ∈ colsU,
        restL (Lh hr hc) s x * ψ (x + s - y) * restR (Rh hr hc) (N - s) y := by
  classical
  rw [wSum_eq_double _ _ _ _ ψ (I_facts (rowsH := rowsH) (N := N)).1
    (I_facts (rowsH := rowsH) (N := N)).2 (C_facts hc).1 (C_facts hc).2,
    insert_image_desc hN, insert_image_desc h0]
  rw [← sum_subset hRU (fun x _ hx => by
    rw [restL_supp hr hN hc hx]; simp)]
  rw [sum_congr rfl fun x _ => (sum_subset hCU (fun y _ hy => by
    rw [restR_supp hr h0 hc hy]; simp)).symm]
  unfold rowsF
  rw [sum_image (fun a _ b _ e => by simpa using e)]
  rw [← sum_filter_add_sum_filter_not rowsH ((s : ℤ) ≤ ·)]
  rw [sum_eq_zero (s := rowsH.filter fun x => ¬ (s : ℤ) ≤ x), add_zero]
  · refine sum_congr rfl fun x hx => ?_
    rw [mem_filter] at hx
    unfold colsE
    rw [← sum_filter_add_sum_filter_not colsH (· ≤ N - s)]
    rw [sum_eq_zero (s := colsH.filter fun y => ¬ y ≤ N - s), add_zero]
    · refine sum_congr rfl fun y hy => ?_
      rw [mem_filter] at hy
      simp only [restL, restR, if_pos (by omega : (0 : ℤ) ≤ x - s), if_pos hy.2, sub_add_cancel]
      rw [Lh, Rh]; ring
    · intro y hy
      rw [mem_filter] at hy
      have := hrowsH x hx.1
      rw [hψ _ (by omega)]
      simp
  · intro x hx
    rw [mem_filter] at hx
    refine sum_eq_zero fun y hy => ?_
    have := hcolsH y hy
    rw [hψ _ (by omega)]
    simp

include hneg hN h0 hrowsH hcolsH in
/-- **The clock-`c` observer is minus a balanced current at any contacts `(r, t)` with
`r - t = c - s`.** -/
theorem clockSum_eq_neg_balanced (c r t : ℤ) (hrt : r - t = c - s)
    {rowsU colsU : Finset ℤ} (hRU : rowsF rowsH s ⊆ rowsU)
    (hCU : colsE colsH (N - s) ⊆ colsU) :
    wSum (desc (rowsH.erase N) rfl) (desc (colsH.erase 0) hc) N (hSeries hr)
        (fun z => ((z - c : ℤ) : HahnSeries ℤ ℝ) * hSeries hr (z - s)) =
      -balanced (hSeries hr) rowsU colsU r t (restL (Lh hr hc) s)
        (restR (Rh hr hc) (N - s)) := by
  rw [wSum_eq_pairing hr hN h0 hrowsH hcolsH hc _ (fun z hz => by
    rw [hSeries_neg hneg (by omega), mul_zero]) hRU hCU]
  unfold balanced
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun y _ => ?_
  have e : x + s - y - s = x - y := by ring
  have e2 : ((x + s - y - c : ℤ) : HahnSeries ℤ ℝ) = -((r - t - x + y : ℤ) : HahnSeries ℤ ℝ) := by
    rw [← Int.cast_neg]; congr 1; omega
  simp only [e, e2]
  ring

include hneg hN h0 hrowsH hcolsH in
/-- **The Hall observer is the pairing of the restricted coframes.** -/
theorem hallSum_eq_pairing {rowsU colsU : Finset ℤ} (hRU : rowsF rowsH s ⊆ rowsU)
    (hCU : colsE colsH (N - s) ⊆ colsU) :
    wSum (desc (rowsH.erase N) rfl) (desc (colsH.erase 0) hc) N (hSeries hr)
        (fun z => hSeries hr (z - s)) =
      pairing (hSeries hr) rowsU colsU (restL (Lh hr hc) s) (restR (Rh hr hc) (N - s)) := by
  rw [wSum_eq_pairing hr hN h0 hrowsH hcolsH hc _ (fun z hz => by
    rw [hSeries_neg hneg (by omega)]) hRU hCU]
  unfold pairing
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have e : x + s - y - s = x - y := by ring
  simp only [e]

end Match

end SkewRibbonPeriod
