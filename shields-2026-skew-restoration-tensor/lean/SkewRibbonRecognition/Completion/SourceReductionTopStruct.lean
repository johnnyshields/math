-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionTopStruct.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionTopStruct.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionTopStruct.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionTopDvd

/-!
# The top part of `G_k`: `Top_k G_k = C^k Ψ_k`

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "Moving pivots and their
weighted budget"): for the pivot weight, `Top_k G_k = C^k Ψ_k(Z_1, …, Z_k)` with
`Ψ_k = ε_k B^{k-1} 𝒲 Z_k + Ψ_k^<`, where `Ψ_k^<` is homogeneous of weight `k` and involves only the
earlier pivots and the spectators.  With the doubled weights of `pivW` (`2 j` on `h_{r j + v}`):

* `ZDeg.pderiv`, `pderiv_ztop`: a partial derivative lowers weights by the weight of its letter and
  commutes with the homogeneous component;
* `jtDet_zdeg_zero`: a Jacobi--Trudi determinant over labels of one potential has weight zero, so
  `B`, `C`, `A`, `𝒲` and the coefficient `a_k` have weight zero (`pivotCoeff_zdeg`);
* `top_insG`: `ztop (2 k) G_k = a_k h_{r k + v} + C^k Ψ_k^<`, where `Ψ_k^<` is homogeneous of
  weight `2 k` (`ztop (2 k) Ψ_k^< = Ψ_k^<`) and is annihilated by `∂_{h_{r j + v}}` for every
  `j ≥ k`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset SkewGluing SkewRibbonRecognition.Comparison

section deriv

variable {σ : Type*} {K : Type*} [CommRing K] {w : σ → ℕ}

theorem ZDeg.pderiv [DecidableEq σ] {k : ℤ} {p : MvPolynomial σ K} (hp : ZDeg w k p) (i : σ) :
    ZDeg w (k - w i) (MvPolynomial.pderiv i p) := by
  intro d hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hd
  have hne : p.coeff (d + Finsupp.single i 1) ≠ 0 := fun h => hd (by simp [h])
  have := hp _ (MvPolynomial.mem_support_iff.2 hne)
  have h2 : Finsupp.weight w (Finsupp.single i 1) = w i := by
    simp [Finsupp.weight_apply, Finsupp.sum_single_index]
  have e : (Finsupp.weight w d : ℤ) + w i ≤ k := by
    rw [map_add, h2] at this; push_cast at this; linarith
  omega

theorem pderiv_ztop (i : σ) (κ : ℤ) (p : MvPolynomial σ K) :
    MvPolynomial.pderiv i (ztop w κ p) = ztop w (κ - w i) (MvPolynomial.pderiv i p) := by
  classical
  ext d
  rw [MvPolynomial.coeff_pderiv, coeff_ztop, coeff_ztop, MvPolynomial.coeff_pderiv]
  have h2 : Finsupp.weight w (Finsupp.single i 1) = w i := by
    simp [Finsupp.weight_apply, Finsupp.sum_single_index]
  have e : (Finsupp.weight w (d + Finsupp.single i 1) : ℤ) = Finsupp.weight w d + w i := by
    rw [map_add, h2]; push_cast; ring
  rw [e]
  by_cases h : (Finsupp.weight w d : ℤ) + w i = κ
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]; simp

theorem ztop_ztop (κ : ℤ) (p : MvPolynomial σ K) : ztop w κ (ztop w κ p) = ztop w κ p := by
  ext d
  rw [coeff_ztop, coeff_ztop]
  split_ifs <;> rfl

theorem ztop_mul_zero {c : MvPolynomial σ K} (hc : ZDeg w 0 c) (κ : ℤ) (p : MvPolynomial σ K) :
    ztop w κ (c * p) = c * ztop w κ p := by
  classical
  ext d
  rw [coeff_ztop, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  by_cases hd : (Finsupp.weight w d : ℤ) = κ
  · rw [if_pos hd]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeff_ztop]
    by_cases h1 : c.coeff x.1 = 0
    · simp [h1]
    have a1 := hc x.1 (MvPolynomial.mem_support_iff.2 h1)
    have hw : (Finsupp.weight w x.1 : ℤ) + Finsupp.weight w x.2 = Finsupp.weight w d := by
      rw [← hx, map_add]; push_cast; ring
    rw [if_pos (by omega)]
  · rw [if_neg hd]
    symm
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeff_ztop]
    by_cases h1 : c.coeff x.1 = 0
    · simp [h1]
    have a1 := hc x.1 (MvPolynomial.mem_support_iff.2 h1)
    have hw : (Finsupp.weight w x.1 : ℤ) + Finsupp.weight w x.2 = Finsupp.weight w d := by
      rw [← hx, map_add]; push_cast; ring
    rw [if_neg (by omega)]; simp

end deriv

section zero

variable {r v : ℤ}

theorem pot_zero_of_le (hr : 0 < r) {x : ℤ} (h0 : 0 ≤ x) (hv : x ≤ v) (hvr : v < r) :
    pot r v x = 0 := by
  unfold pot
  rw [Int.ediv_eq_zero_of_lt h0 (by omega), Int.emod_eq_of_lt h0 (by omega), if_pos hv]; ring

theorem pot_one_of_mem (hr : 0 < r) {x : ℤ} (h0 : v < x) (hv : x ≤ r - 1) (hv0 : 0 ≤ v) :
    pot r v x = 1 := by
  unfold pot
  rw [Int.ediv_eq_zero_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega),
    if_neg (by omega)]; ring

theorem jtDet_zdeg_zero (hr : 0 < r) (hv0 : 0 ≤ v) (hv : v < r) {S T : Finset ℤ} {a : ℤ}
    (hS : ∀ x ∈ S, pot r v x = a) (hT : ∀ x ∈ T, pot r v x = a) :
    ZDeg (pivW r v) 0 (jtDet hh S T) := by
  unfold jtDet
  split_ifs with hc
  · unfold jtDetK
    have := ZDeg.det (w := pivW r v) (Matrix.of fun i j : Fin S.card =>
        hh (S.orderEmbOfFin rfl i - T.orderEmbOfFin hc.symm j)) (fun _ => a) (fun _ => a)
      (fun i j => by
        have := entry_zdeg hr hv0 hv (S.orderEmbOfFin rfl i) (T.orderEmbOfFin hc.symm j)
        rwa [hS _ (S.orderEmbOfFin_mem rfl i), hT _ (T.orderEmbOfFin_mem hc.symm j)] at this)
    simpa using this
  · exact ZDeg.zero _

theorem ZDeg.pow_zero' {σ : Type*} {K : Type*} [CommRing K] {w : σ → ℕ} {p : MvPolynomial σ K}
    (hp : ZDeg w 0 p) (n : ℕ) : ZDeg w 0 (p ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ZDeg.of_wdeg (by rw [← map_one (MvPolynomial.C (σ := σ) (R := K))]; exact WDeg.const 1)
  | succ n ih =>
    rw [pow_succ]
    simpa using ih.mul hp

theorem ZDeg.negOnePow {σ : Type*} {K : Type*} [CommRing K] {w : σ → ℕ} (n : ℕ) :
    ZDeg w 0 ((-1 : MvPolynomial σ K) ^ n) := by
  have : ((-1 : MvPolynomial σ K) ^ n) = 1 ∨ ((-1 : MvPolynomial σ K) ^ n) = -1 :=
    neg_one_pow_eq_or _ _
  have h1 : ZDeg w 0 (1 : MvPolynomial σ K) :=
    ZDeg.of_wdeg (by rw [← map_one (MvPolynomial.C (σ := σ) (R := K))]; exact WDeg.const 1)
  rcases this with h | h <;> rw [h]
  · exact h1
  · exact h1.neg

end zero

section struct

variable {r v : ℤ} {Bp Bm Cp Cm : Finset ℤ} (d : NativeData r v Bp Bm Cp Cm)
  {s t : ℤ} (hs0 : 0 ≤ s) (hs : s ≤ v) (hsp : s ∉ Bp) (ht0 : 0 ≤ t) (ht : t ≤ v) (htp : t ∉ Cp)

include d

theorem pot_cp (hr : 0 < r) : ∀ x ∈ Cp, pot r v x = 0 := fun x hx =>
  pot_zero_of_le hr (d.hp' x hx).1 (d.hp' x hx).2 d.hv

theorem pot_bp (hr : 0 < r) : ∀ x ∈ Bp, pot r v x = 0 := fun x hx =>
  pot_zero_of_le hr (d.hp x hx).1 (d.hp x hx).2 d.hv

theorem pot_bm (hr : 0 < r) : ∀ x ∈ Bm, pot r v x = 1 := fun x hx =>
  pot_one_of_mem hr (d.hm x hx).1 (d.hm x hx).2 d.hv0

theorem pot_cm (hr : 0 < r) : ∀ x ∈ Cm, pot r v x = 1 := fun x hx =>
  pot_one_of_mem hr (d.hm' x hx).1 (d.hm' x hx).2 d.hv0

/-- **The pivot coefficient has weight zero.** -/
theorem pivotCoeff_zdeg (hs0 : 0 ≤ s) (hs : s ≤ v) (ht0 : 0 ≤ t) (ht : t ≤ v) (w : ℕ+)
    (hw : (w : ℤ) = v) (k : ℕ) :
    ZDeg (pivW r v) 0 (pivotCoeff Bp Bm Cp Cm s t w k) := by
  classical
  have hr : 0 < r := by have := d.hv; have := d.hv0; omega
  have hB : ZDeg (pivW r v) 0 (jtDet hh Bp Cp) := jtDet_zdeg_zero hr d.hv0 d.hv (pot_bp d hr)
    (pot_cp d hr)
  have hC : ZDeg (pivW r v) 0 (jtDet hh Bm Cm) := jtDet_zdeg_zero hr d.hv0 d.hv (pot_bm d hr)
    (pot_cm d hr)
  have hA : ZDeg (pivW r v) 0 (jtDet hh (insert s Bp) (insert t Cp)) :=
    jtDet_zdeg_zero hr d.hv0 d.hv (a := 0)
      (fun x hx => by
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact pot_zero_of_le hr hs0 hs d.hv
        · exact pot_bp d hr x hx)
      (fun x hx => by
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact pot_zero_of_le hr ht0 ht d.hv
        · exact pot_cp d hr x hx)
  have hw0 : pivW r v w = 0 := by
    unfold pivW; rw [if_neg]; rintro ⟨-, h⟩; omega
  have hdA : ZDeg (pivW r v) 0 (dh w (jtDet hh (insert s Bp) (insert t Cp))) := by
    have := ZDeg.pderiv hA w
    rw [hw0] at this; simp at this; exact this
  have hdB : ZDeg (pivW r v) 0 (dh w (jtDet hh Bp Cp)) := by
    have := ZDeg.pderiv hB w
    rw [hw0] at this; simp at this; exact this
  have hW : ZDeg (pivW r v) 0 (jtDet hh Bp Cp * dh w (jtDet hh (insert s Bp) (insert t Cp)) -
      jtDet hh (insert s Bp) (insert t Cp) * dh w (jtDet hh Bp Cp)) := by
    rw [sub_eq_add_neg]
    simpa using (hB.mul hdA).add (hA.mul hdB).neg
  unfold pivotCoeff
  simpa using (((ZDeg.negOnePow (w := pivW r v) (K := ℚ) (k * (Bp.card + Bm.card))).mul
    (hB.pow_zero' (k - 1))).mul (hC.pow_zero' k)).mul hW

omit d in
theorem ztop_pivot {r v : ℤ} (hr : 0 < r) (hv0 : 0 ≤ v) (hv : v < r) (k : ℕ) (hk : 1 ≤ k)
    (n : ℕ+) (hn : (n : ℤ) = r * k + v) :
    ztop (pivW r v) (2 * k) (hh n) = hh n := by
  have hp : pivW r v n = 2 * k := by
    unfold pivW
    have h1 : (n : ℤ) % r = v := by
      rw [hn, show r * (k : ℤ) + v = v + r * k by ring, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt hv0 hv
    have h2 : (n : ℤ) / r = k := by
      rw [hn]; rw [show r * (k : ℤ) + v = v + r * k by ring, Int.add_mul_ediv_left _ _ hr.ne',
        Int.ediv_eq_zero_of_lt hv0 hv]; simp
    have h3 : v < (n : ℤ) := by
      rw [hn]; nlinarith
    rw [if_pos ⟨h1, h3⟩, h2]; simp
  rw [hh_pnat, ztop_X, if_pos (by exact_mod_cast hp)]

include d

/-- **The top part of `G_k`.**  `Top G_k = a_k z_k + C^k Ψ_k^<`, `z_k = h_{r k + v}`, where
`Ψ_k^<` is homogeneous of weight `2 k` and does not involve the pivots `z_j`, `j ≥ k`. -/
theorem top_insG (hsp : s ∉ Bp) (htp : t ∉ Cp) (hs0 : 0 ≤ s) (hs : s ≤ v)
    (ht0 : 0 ≤ t) (ht : t ≤ v) (k : ℕ) (hk : 1 ≤ k) (w : ℕ+) (hw : (w : ℤ) = v)
    (hvs : v ∈ Bp ∨ s = v) (h0t : 0 ∈ Cp ∨ t = 0)
    (hB : jtDet hΛ Bp Cp ≠ 0) (hC' : jtDet hΛ Bm Cm ≠ 0) (n : ℕ+) (hn : (n : ℤ) = r * k + v) :
    ∃ Ψl : Lambda,
      ztop (pivW r v) (2 * k) (insG hh r Bp Bm Cp Cm s t k) =
        pivotCoeff Bp Bm Cp Cm s t w k * hh n + jtDet hh Bm Cm ^ k * Ψl ∧
      ztop (pivW r v) (2 * k) Ψl = Ψl ∧
      ∀ j : ℕ, k ≤ j → ∀ m : ℕ+, (m : ℤ) = r * j + v → dh m Ψl = 0 := by
  classical
  have hr : 0 < r := by have := d.hv; have := d.hv0; omega
  set C := jtDet hh Bm Cm with hCdef
  set a := pivotCoeff Bp Bm Cp Cm s t w k with ha
  have hCne : C ≠ 0 := by
    intro h0
    apply hC'
    rw [jtDet_hΛ_eq, ← hCdef, h0, map_zero]
  have haz : ZDeg (pivW r v) 0 a := pivotCoeff_zdeg d hs0 hs ht0 ht w hw k
  have hCz : ZDeg (pivW r v) 0 C := jtDet_zdeg_zero hr d.hv0 d.hv (pot_bm d hr) (pot_cm d hr)
  have hCk : ZDeg (pivW r v) 0 (C ^ k) := hCz.pow_zero' k
  have hCa : C ^ k ∣ a := ⟨(-1) ^ (k * (Bp.card + Bm.card)) * jtDet hh Bp Cp ^ (k - 1) *
    (jtDet hh Bp Cp * dh w (jtDet hh (insert s Bp) (insert t Cp)) -
      jtDet hh (insert s Bp) (insert t Cp) * dh w (jtDet hh Bp Cp)), by rw [ha, pivotCoeff]; ring⟩
  have hdvd := C_pow_dvd_ztop_insG d hs0 hs hsp ht0 ht htp k
  set R := insG hh r Bp Bm Cp Cm s t k - a * hh n with hR
  have hGR : insG hh r Bp Bm Cp Cm s t k = a * hh n + R := by rw [hR]; ring
  have hTop : ztop (pivW r v) (2 * k) (a * hh n) = a * hh n := by
    rw [ztop_mul_zero haz, ztop_pivot hr d.hv0 d.hv k hk n hn]
  have hsplit : ztop (pivW r v) (2 * k) (insG hh r Bp Bm Cp Cm s t k) =
      a * hh n + ztop (pivW r v) (2 * k) R := by
    rw [hGR, ztop_add, hTop]
  have hdR : C ^ k ∣ ztop (pivW r v) (2 * k) R := by
    have : ztop (pivW r v) (2 * k) R =
        ztop (pivW r v) (2 * k) (insG hh r Bp Bm Cp Cm s t k) - a * hh n := by
      rw [hsplit]; ring
    rw [this]
    exact dvd_sub hdvd (hCa.mul_right _)
  obtain ⟨Ψl, hΨ⟩ := hdR
  refine ⟨Ψl, by rw [hsplit, hΨ], ?_, ?_⟩
  · have h1 : C ^ k * ztop (pivW r v) (2 * k) Ψl = C ^ k * Ψl := by
      rw [← ztop_mul_zero hCk, ← hΨ, ztop_ztop]
    exact mul_left_cancel₀ (pow_ne_zero k hCne) h1
  · intro j hj m hm
    have hR0 : dh m R = 0 :=
      pivot_remainder_zero d hs0 hs hsp ht0 ht htp k hk w hw hvs h0t hB hC' n hn j hj m hm
    have h1 : dh m (ztop (pivW r v) (2 * k) R) = 0 := by
      have := pderiv_ztop (w := pivW r v) m (2 * k) R
      have h2 : MvPolynomial.pderiv m R = 0 := hR0
      rw [h2, ztop_zero] at this
      exact this
    have hCm : dh m C = 0 := by
      refine dh_jtDet_zero m Bm Cm fun b hb c hc => ?_
      have := d.hm b hb; have := d.hm' c hc; have := d.hv0
      have h1 : r * 1 ≤ r * (j : ℤ) := mul_le_mul_of_nonneg_left (by exact_mod_cast (hk.trans hj))
        hr.le
      omega
    rw [hΨ, (dh m).leibniz, (dh m).leibniz_pow, hCm] at h1
    simp only [smul_eq_mul, smul_zero, mul_zero, add_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero k hCne)

end struct

end SkewRibbonRecognition
