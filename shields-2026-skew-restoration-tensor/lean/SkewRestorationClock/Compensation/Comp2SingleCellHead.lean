/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2SingleCellHead.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2SpanningCorner
import SkewRestorationClock.Compensation.Comp2NativePairTensor

/-!
# A single-cell spanning head has residue `e e_w^t`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, proof): "For one occurrence the last column and first row of
\(e e_w^{\mathsf t}\) give the two series separately, both equal to one", at a head whose flags
are the single cell \(\{0\}\), \(\{w\}\).

* `gauge_coeff_single_input`: if the board has no input flag in \([0, w)\) and the cut after its
  first window, then \(\operatorname{coeff}_n U = b\,h_w\) with \(b\) in the lower field,
  \(1 \le n \le w\).
* `single_cell_head_residue`: the head \(M_{1/U} L M_U\) with \(L = h_w^{-1} E_{0,w}\) has the
  cleared residue \(-e e_w^{\mathsf t}\) at the pole \(h_w = 0\).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewAreaInduction SkewRestorationClock.Operators PowerSeries

section Gauge

/-- **The exterior gauge of a board with no input flag below `w`.**  For `1 ≤ n ≤ w`, the
coefficient of degree `n` is a lower-field multiple of the top letter. -/
theorem gauge_coeff_single_input {m w : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) PhysicalCoframeField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hw : w + 1 ≤ m + 1) (hc : IsCut L (w + 1))
    (hI : ∀ x y : Fin (m + 1), (x : ℕ) ≤ w → (y : ℕ) < w → L x y = 0)
    {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ w) :
    ∃ b : PhysicalCoframeField, b ∈ markedCapLowerField w ∧
      coeff n (unitU m L jtSeries) = b * physicalCoframeLetters w := by
  classical
  have hn1' : n < m + 1 := by omega
  have hc' : IsCut L (0 + (w + 1)) := by rw [zero_add]; exact hc
  have hw' : 0 + (w + 1) ≤ m + 1 := by omega
  have hblk := isPaddedInverse_blk hL hw' (fun k l hk _ => absurd hk (Nat.not_lt_zero _)) hc'
  have h0w : (0 : Fin (w + 1)) ∉ Finset.univ.filter fun j => winEmb 0 w hw' j ∈ C := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h
    apply h0
    have : winEmb 0 w hw' 0 = (0 : Fin (m + 1)) := Fin.ext (by simp [winEmb])
    rw [this] at h; exact h
  have hmem := window_inverse_mem_lower hblk h0w
  set nn : Fin (m + 1) := ⟨n, hn1'⟩ with hnn
  set nw : Fin (w + 1) := ⟨n, by omega⟩ with hnw
  have hnE : winEmb 0 w hw' nw = nn := Fin.ext (by simp [winEmb, nw, nn])
  have hcoef : coeff n (unitU m L jtSeries) =
      coeff n (1 : PhysicalCoframeField⟦X⟧) -
        ∑ j : Fin (m + 1), L nn j * coeff (j : ℕ) jtSeries := by
    unfold unitU
    rw [map_sub, coeff_ofVec_of_lt _ hn1']
    simp [Matrix.mulVec, dotProduct, coeffVec]
    rfl
  let f : Fin (m + 1) → PhysicalCoframeField := fun j => L nn j * coeff (j : ℕ) jtSeries
  have hzero : ∀ x ∈ (Finset.univ : Finset (Fin (m + 1))),
      x ∉ Finset.univ.image (winEmb 0 w hw') → f x = 0 := by
    intro x _ hx
    have hxw : w + 1 ≤ (x : ℕ) := by
      by_contra hlt
      apply hx
      refine Finset.mem_image.mpr ⟨⟨x, by omega⟩, Finset.mem_univ _, ?_⟩
      exact Fin.ext (by simp [winEmb])
    have h1 := hc n x (by omega) hxw
    have h2 := ext_fin L nn x
    rw [show ((nn : Fin (m + 1)) : ℕ) = n from rfl] at h2
    rw [h1] at h2
    simp only [f, ← h2, zero_mul]
  have hsum : ∑ j : Fin (m + 1), f j =
      ∑ j : Fin (w + 1), (blk L 0 0 (w + 1)) nw j * coeff (j : ℕ) jtSeries := by
    calc ∑ j : Fin (m + 1), f j
        = ∑ x ∈ Finset.univ.image (winEmb 0 w hw'), f x :=
          (Finset.sum_subset (Finset.subset_univ _) hzero).symm
      _ = ∑ j : Fin (w + 1), f (winEmb 0 w hw' j) :=
          Finset.sum_image fun a _ b _ h => winEmb_injective 0 w hw' h
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [blk_apply_win L hw' nw j, hnE]
          simp [f, winEmb]
  have hn0 : n ≠ 0 := by omega
  rw [hcoef, hsum, Fin.sum_univ_castSucc, coeff_one]
  simp only [hn0, ↓reduceIte]
  refine ⟨-(blk L 0 0 (w + 1)) nw (Fin.last w), neg_mem (hmem _ _), ?_⟩
  have hz : ∀ j : Fin w, (blk L 0 0 (w + 1)) nw j.castSucc *
      coeff (j.castSucc : ℕ) jtSeries = 0 := by
    intro j
    rw [blk_apply_win L hw' nw j.castSucc, hnE]
    rw [hI nn _ hn (by simp [winEmb])]
    exact zero_mul _
  rw [Finset.sum_eq_zero fun j _ => hz j]
  simp only [Fin.val_last, coeff_jtSeries_eq_letter]
  ring

end Gauge

section Residue

open Polynomial

/-- **A unit series over the polynomial ring that agrees with `U` through degree `w` gives the
physical gauge `M_U`.** -/
theorem liveGauge_eq_of_coeffs {w : ℕ} {U : PhysicalCoframeField⟦X⟧}
    (hU : PowerSeries.constantCoeff U ≠ 0)
    (g : (PowerSeries (Polynomial (markedCapLowerField w)))ˣ)
    (hg : ∀ n ≤ w, markedCapRawEval w (PowerSeries.coeff n (g : PowerSeries _)) =
      PowerSeries.coeff n U) :
    ((liveGauge w (markedCapRawEval w) g : (Matrix (Fin (w + 1)) (Fin (w + 1))
        PhysicalCoframeField)ˣ) : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField) =
        mulMat w U ∧
      (((liveGauge w (markedCapRawEval w) g)⁻¹ : (Matrix (Fin (w + 1)) (Fin (w + 1))
        PhysicalCoframeField)ˣ) : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField) =
        mulMat w U⁻¹ := by
  have hG : ((liveGauge w (markedCapRawEval w) g : (Matrix (Fin (w + 1)) (Fin (w + 1))
      PhysicalCoframeField)ˣ) : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField) =
      mulMat w U := by
    ext i j
    change markedCapRawEval w (powerSeriesToeplitz w (g : PowerSeries _) i j) = _
    rw [powerSeriesToeplitz_apply', mulMat_apply]
    by_cases hij : (j : ℕ) ≤ i
    · simp only [hij, ↓reduceIte]
      exact hg _ (by have := i.isLt; omega)
    · simp only [hij, ↓reduceIte]
      exact map_zero _
  exact ⟨hG, Units.inv_eq_of_mul_eq_one_right (by rw [hG]; exact mulMat_mul_inv hU)⟩

/-- **A single-cell spanning head has the cleared residue `-e e_w^t` at the pole `h_w = 0`.**
The window inverse `Lwin` has the flags `{0}`, `{w}`; the board has no input flag in `[0, w)`, the
cut after its first window, and column `0` omitted.  The head is `twoSided w U Lwin`, `U` the
exterior gauge of the board. -/
theorem single_cell_head_residue {w : ℕ}
    {Lwin : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    (hL : IsPaddedInverse (mulMat w jtSeries) Lwin {0} {Fin.last w})
    {m : ℕ} {Lb : Matrix (Fin (m + 1)) (Fin (m + 1)) PhysicalCoframeField}
    {C I : Finset (Fin (m + 1))} (hLb : IsPaddedInverse (mulMat m jtSeries) Lb C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) (hwm : w + 1 ≤ m + 1) (hcut : IsCut Lb (w + 1))
    (hI : ∀ x y : Fin (m + 1), (x : ℕ) ≤ w → (y : ℕ) < w → Lb x y = 0) :
    HasClearedLiveMatrix (markedCapRawEval w) (0 : markedCapLowerField w)
      (-twoSided w (unitU m Lb jtSeries) Lwin) (-coframeTensor w 1 1) := by
  classical
  let S := markedCapLowerField w
  let e := markedCapRawEval w
  have hX : e Polynomial.X = physicalCoframeLetters w := by simp [e, markedCapRawEval]
  have hCe : ∀ x : S, e (Polynomial.C x) = (x : PhysicalCoframeField) := by
    intro x; simp [e, markedCapRawEval]
  have hU0 : PowerSeries.constantCoeff (unitU m Lb jtSeries) = 1 := unitU_const hLb h0
  have hUc : PowerSeries.constantCoeff (unitU m Lb jtSeries) ≠ 0 := by rw [hU0]; exact one_ne_zero
  -- the top coefficients of the gauge
  have hb : ∀ n : ℕ, ∃ b : S, 1 ≤ n → n ≤ w →
      PowerSeries.coeff n (unitU m Lb jtSeries) = (b : PhysicalCoframeField) *
        physicalCoframeLetters w := by
    intro n
    by_cases hn : 1 ≤ n ∧ n ≤ w
    · obtain ⟨b, hbm, hbe⟩ := gauge_coeff_single_input hLb h0 hwm hcut hI hn.1 hn.2
      exact ⟨⟨b, hbm⟩, fun _ _ => hbe⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hn⟩
  choose bn hbn using hb
  let pn : ℕ → Polynomial S := fun n =>
    if n = 0 then 1 else if n ≤ w then Polynomial.C (bn n) * Polynomial.X else 0
  let g0 : PowerSeries (Polynomial S) := PowerSeries.mk pn
  have hg00 : PowerSeries.constantCoeff g0 = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [g0, pn]
  have hunit : IsUnit g0 :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hg00]; exact isUnit_one)
  let g : (PowerSeries (Polynomial S))ˣ := hunit.unit
  have hgc : ∀ n, PowerSeries.coeff n (g : PowerSeries (Polynomial S)) = pn n := fun n => by
    change PowerSeries.coeff n g0 = _
    simp [g0]
  have hge : ∀ n ≤ w, e (PowerSeries.coeff n (g : PowerSeries (Polynomial S))) =
      PowerSeries.coeff n (unitU m Lb jtSeries) := by
    intro n hn
    rw [hgc]
    by_cases h : n = 0
    · subst h
      simp only [pn, ↓reduceIte, map_one]
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hU0]
    · simp only [pn, h, ↓reduceIte, hn, map_mul, hCe, hX]
      exact (hbn n (by omega) hn).symm
  obtain ⟨hG, hGinv⟩ := liveGauge_eq_of_coeffs hUc g hge
  have hGm : (powerSeriesToeplitz w (g : PowerSeries (Polynomial S))).map e =
      mulMat w (unitU m Lb jtSeries) := hG
  have hGim : (powerSeriesToeplitz w (↑g⁻¹ : PowerSeries (Polynomial S))).map e =
      mulMat w (unitU m Lb jtSeries)⁻¹ := hGinv
  -- evaluation at the pole `0`
  let ρ := Polynomial.evalRingHom (0 : S)
  have hρg : ∀ n, ρ (PowerSeries.coeff n (g : PowerSeries (Polynomial S))) =
      PowerSeries.coeff n (1 : PowerSeries S) := by
    intro n
    rw [hgc, PowerSeries.coeff_one]
    by_cases h : n = 0
    · simp [pn, h, ρ]
    · by_cases hn : n ≤ w <;> simp [pn, h, hn, ρ]
  have hTg : (powerSeriesToeplitz w (g : PowerSeries (Polynomial S))).map ρ = 1 := by
    ext i j
    rw [Matrix.map_apply, powerSeriesToeplitz_apply']
    by_cases hij : (j : ℕ) ≤ i
    · simp only [hij, ↓reduceIte]
      rw [hρg, PowerSeries.coeff_one, Matrix.one_apply]
      by_cases h : i = j
      · subst h; simp
      · have : (i : ℕ) - j ≠ 0 := fun h' => h (Fin.ext (by omega))
        simp [this, h]
    · simp only [hij, ↓reduceIte, map_zero]
      rw [Matrix.one_apply_ne]
      exact fun h => hij (by rw [h])
  have hTgi : (powerSeriesToeplitz w (↑g⁻¹ : PowerSeries (Polynomial S))).map ρ = 1 := by
    have hmul : powerSeriesToeplitz w (g : PowerSeries (Polynomial S)) *
        powerSeriesToeplitz w (↑g⁻¹ : PowerSeries (Polynomial S)) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have := congrArg (fun M => M.map ρ) hmul
    simp only [Matrix.map_mul, hTg, one_mul, Matrix.map_one _ (map_zero ρ) (map_one ρ)] at this
    exact this
  -- the window inverse
  have hcc : mulMat w jtSeries (Fin.last w) 0 = physicalCoframeLetters w := by
    rw [mulMat_apply]; simp [coeff_jtSeries_eq_letter]
  have hone := hL.right (Fin.last w) (by simp) (Fin.last w) (by simp)
  simp only [Finset.sum_singleton, ite_true] at hone
  rw [hcc] at hone
  have hc0 : physicalCoframeLetters w ≠ 0 := left_ne_zero_of_mul_eq_one hone
  have hLw : Lwin = (physicalCoframeLetters w)⁻¹ •
      (Matrix.of fun i j : Fin (w + 1) => if i = 0 ∧ j = Fin.last w then (1 : S) else 0).map
        (algebraMap S PhysicalCoframeField) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
    by_cases hi : i = 0
    · by_cases hj : j = Fin.last w
      · subst hi; subst hj
        simp only [and_self, ↓reduceIte, map_one, mul_one]
        exact eq_inv_of_mul_eq_one_right hone
      · simp only [hi, hj, and_false, ↓reduceIte, map_zero, mul_zero]
        exact hL.col_eq_zero _ _ (by simpa using hj)
    · simp only [hi, false_and, ↓reduceIte, map_zero, mul_zero]
      exact hL.row_eq_zero _ (by simpa using hi) _
  let E' : Matrix (Fin (w + 1)) (Fin (w + 1)) (Polynomial S) :=
    Matrix.of fun i j => if i = 0 ∧ j = Fin.last w then 1 else 0
  have hE'e : E'.map e = (Matrix.of fun i j : Fin (w + 1) =>
      if i = 0 ∧ j = Fin.last w then (1 : S) else 0).map (algebraMap S PhysicalCoframeField) := by
    ext i j
    simp only [E', Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp
  have hE'ρ : E'.map ρ = coframeTensor w 1 1 := by
    ext i j
    rw [coframeTensor_one]
    simp only [E', Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp
  refine hasClearedLiveMatrix_of_exact e 0
    (-(powerSeriesToeplitz w (↑g⁻¹ : PowerSeries (Polynomial S)) * E' *
      powerSeriesToeplitz w (g : PowerSeries (Polynomial S)))) ?_ ?_
  · change e.mapMatrix (-(powerSeriesToeplitz w (↑g⁻¹ : PowerSeries (Polynomial S)) * E' *
      powerSeriesToeplitz w (g : PowerSeries (Polynomial S)))) = _
    rw [map_neg, map_mul, map_mul]
    simp only [RingHom.mapMatrix_apply, hGm, hGim]
    rw [hE'e]
    simp only [twoSided, Polynomial.C_0, sub_zero, hX]
    rw [hLw, Matrix.mul_smul, Matrix.smul_mul, smul_neg, smul_smul, mul_inv_cancel₀ hc0,
      one_smul]
  · change ρ.mapMatrix (-(powerSeriesToeplitz w (↑g⁻¹ : PowerSeries (Polynomial S)) * E' *
      powerSeriesToeplitz w (g : PowerSeries (Polynomial S)))) = _
    rw [map_neg, map_mul, map_mul]
    simp only [RingHom.mapMatrix_apply, hTg, hTgi, hE'ρ, one_mul, mul_one]

end Residue

end SkewRestorationClock.Compensation
