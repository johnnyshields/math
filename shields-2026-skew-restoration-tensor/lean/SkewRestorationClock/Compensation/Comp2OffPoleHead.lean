/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2OffPoleHead.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2SpanningCorner

/-!
# A nonspanning head has no residue at a pole

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, proof): "A head with a different monic is regular there."

* `exists_gauge_unit`: the exterior gauge `U` of a board with the cut after its first window is
  `liveGauge w e g` for a unit series `g` over the polynomial ring (`Comp2GaugeRegular`).
* `affineHeadRaw_map_submatrix`: the affine head over the lower letters maps to the raw matrix.
* `nonspanning_head_residue_zero`: a head whose flags omit the corner seat or carry a square cut
  has the cleared residue `0` at every `α`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewAreaInduction SkewRestorationClock.Operators PowerSeries Polynomial

section Gauge

variable {w : ℕ}

/-- **The exterior gauge as a physical gauge.** -/
theorem exists_gauge_unit (hw : 0 < w) {m : ℕ}
    {Lb : Matrix (Fin (m + 1)) (Fin (m + 1)) PhysicalCoframeField} {C I : Finset (Fin (m + 1))}
    (hLb : IsPaddedInverse (mulMat m jtSeries) Lb C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hwm : w + 1 ≤ m + 1) (hcut : IsCut Lb (w + 1)) :
    ∃ g : (PowerSeries (Polynomial (markedCapLowerField w)))ˣ,
      PowerSeries.constantCoeff (g : PowerSeries (Polynomial (markedCapLowerField w))) = 1 ∧
      ((liveGauge w (markedCapRawEval w) g : (Matrix (Fin (w + 1)) (Fin (w + 1))
        PhysicalCoframeField)ˣ) : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField) =
        mulMat w (unitU m Lb jtSeries) ∧
      (((liveGauge w (markedCapRawEval w) g)⁻¹ : (Matrix (Fin (w + 1)) (Fin (w + 1))
        PhysicalCoframeField)ˣ) : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField) =
        mulMat w (unitU m Lb jtSeries)⁻¹ := by
  classical
  let S := markedCapLowerField w
  let e := markedCapRawEval w
  have he : Function.Injective e := marked_cap_raw_eval_injective hw
  have hgp : ∀ n, n ≤ w → ∃ p : Polynomial S, e p = PowerSeries.coeff n (unitU m Lb jtSeries) :=
    fun n hn => by
      obtain ⟨p, -, hp⟩ := gauge_coeff_polynomial hLb h0 hwm hcut hn
      exact ⟨p, hp⟩
  choose! pn hpn using hgp
  have hU0 : PowerSeries.constantCoeff (unitU m Lb jtSeries) = 1 := unitU_const hLb h0
  let g0 : PowerSeries (Polynomial S) := PowerSeries.mk fun n => if n ≤ w then pn n else 0
  have hg00 : PowerSeries.constantCoeff g0 = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [g0, PowerSeries.coeff_mk, Nat.zero_le, ite_true]
    apply he
    rw [hpn 0 (Nat.zero_le _), PowerSeries.coeff_zero_eq_constantCoeff_apply, hU0, map_one]
  have hunit : IsUnit g0 :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hg00]; exact isUnit_one)
  let g : (PowerSeries (Polynomial S))ˣ := hunit.unit
  have hUc : PowerSeries.constantCoeff (unitU m Lb jtSeries) ≠ 0 := by rw [hU0]; exact one_ne_zero
  have hG : ((liveGauge w e g : (Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)ˣ) :
      Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField) =
      mulMat w (unitU m Lb jtSeries) := by
    ext i j
    change e (powerSeriesToeplitz w g0 i j) = _
    rw [powerSeriesToeplitz_apply', mulMat_apply]
    by_cases hij : (j : ℕ) ≤ i
    · simp only [hij, ↓reduceIte]
      have hk : (i : ℕ) - j ≤ w := by have := i.isLt; omega
      simp only [g0, PowerSeries.coeff_mk, hk, ↓reduceIte]
      exact hpn _ hk
    · simp only [hij, ↓reduceIte]
      exact map_zero e
  exact ⟨g, hg00, hG, Units.inv_eq_of_mul_eq_one_right (by rw [hG]; exact mulMat_mul_inv hUc)⟩

/-- **The raw matrix of the affine head over the lower letters, mapped to the physical field.** -/
theorem affineHeadRaw_map_submatrix {J : Type*} (rows cols : J → Fin (w + 1)) :
    (((affineHeadRaw w (lowerLetters w)).submatrix rows cols).map (markedCapRawEval w)) =
      (mulMat w jtSeries).submatrix rows cols := by
  have hX : markedCapRawEval w Polynomial.X = physicalCoframeLetters w := by
    simp [markedCapRawEval]
  have hCe : ∀ x : markedCapLowerField w,
      markedCapRawEval w (Polynomial.C x) = (x : PhysicalCoframeField) := by
    intro x; simp [markedCapRawEval]
  ext r c
  simp only [Matrix.map_apply, Matrix.submatrix_apply, affineHeadRaw,
    Shields.toeplitzLower_apply, mulMat_apply]
  by_cases hle : (cols c : ℕ) ≤ (rows r : ℕ)
  · simp only [hle, ↓reduceIte]
    have hk : (rows r : ℕ) - (cols c : ℕ) ≤ w := by have := (rows r).isLt; omega
    by_cases hkw : (rows r : ℕ) - (cols c : ℕ) = w
    · simp only [hkw, ↓reduceIte]
      rw [hX, coeff_jtSeries_eq_letter]
    · simp only [hkw, ↓reduceIte]
      rw [hCe]
      exact coe_lowerLetters (by omega)
  · simp only [hle, ↓reduceIte]
    exact map_zero _

end Gauge

section Nonspanning

variable {w : ℕ}

/-- **A nonspanning head has zero residue at every pole.**  `rows`, `cols` are the window flags
of the head (`hrows`, `hcols`); `hnon` says that the flags omit the corner seat or carry a square
cut inside the window, and `hproper` is the invertibility of the flag block.  The head is
`twoSided w U Lwin` with the exterior gauge `U` of a board with the cut after its first window. -/
theorem nonspanning_head_residue_zero (hw : 0 < w) {J : Type*} [Fintype J] [DecidableEq J]
    (rows cols : J ↪ Fin (w + 1))
    (hnon : (0 : Fin (w + 1)) ∉ Set.range cols ∨ Fin.last w ∉ Set.range rows ∨
      ∃ c, 0 < c ∧ c ≤ w ∧ HasSquareCutBefore (fun i => (rows i).val) (fun j => (cols j).val) c)
    {Lwin : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    {Cset Iset : Finset (Fin (w + 1))}
    (hL : IsPaddedInverse (mulMat w jtSeries) Lwin Cset Iset)
    (hrows : Iset = Finset.univ.map rows) (hcols : Cset = Finset.univ.map cols)
    (hproper : ((mulMat w jtSeries).submatrix rows cols).det ≠ 0)
    {m : ℕ} {Lb : Matrix (Fin (m + 1)) (Fin (m + 1)) PhysicalCoframeField}
    {C I : Finset (Fin (m + 1))} (hLb : IsPaddedInverse (mulMat m jtSeries) Lb C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) (hwm : w + 1 ≤ m + 1) (hcut : IsCut Lb (w + 1))
    (α : markedCapLowerField w) :
    HasClearedLiveMatrix (markedCapRawEval w) α (-twoSided w (unitU m Lb jtSeries) Lwin) 0 := by
  classical
  obtain ⟨g, -, hG, hGinv⟩ := exists_gauge_unit hw hLb h0 hwm hcut
  have he : Function.Injective (markedCapRawEval w) := marked_cap_raw_eval_injective hw
  have hHm := affineHeadRaw_map_submatrix (w := w) rows cols
  have hdet : markedCapRawEval w
      (((affineHeadRaw w (lowerLetters w)).submatrix rows cols).det) ≠ 0 := by
    rw [RingHom.map_det]
    have : (markedCapRawEval w).mapMatrix ((affineHeadRaw w (lowerLetters w)).submatrix rows cols)
        = (mulMat w jtSeries).submatrix rows cols := hHm
    rw [this]; exact hproper
  have key := nonspanning_head_cleared_live_matrix (markedCapRawEval w) he α (lowerLetters w)
    rows cols g hnon hdet
  rw [hHm, embeddedNeg_inv_eq rows cols hL hrows hcols] at key
  unfold normalizedInverse at key
  rw [hGinv, hG] at key
  simpa only [twoSided, Matrix.mul_neg, Matrix.neg_mul] using key

end Nonspanning

end SkewRestorationClock.Compensation
