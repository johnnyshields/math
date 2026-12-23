/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairZeroCorner.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2NonspanFlags
import SkewRestorationClock.Compensation.Comp2PairAssembly

/-!
# `lem:native-pair`: a head with zero corner has no pole in `K`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, proof): "A head with a different monic is regular there."  For a head whose
window flags carry both anchor seats (column `0`, row `w`), the top letter `h_w` enters the flag
block `P` only through the entry `(w, 0)`.  The determinant is affine in that entry with slope the
cofactor, which is `det P` times the corner `L[0, w]` of the padded inverse.  A zero corner
therefore makes the determinant independent of `h_w`, and the inverse (adjugate over `det P`) a
polynomial in `h_w`: no pole.

* `det_eq_of_adjugate_zero`, `affineHead_det_const_of_cofactor_zero`: the determinant of the affine
  head is a constant when the cofactor of the `(w, 0)` entry vanishes.
* `corner_zero_head_residue_zero`: the cleared residue of the two-sided matrix is zero at every `α`.
* `nonspanning_flags_residue_zero'`, `nonspanning_K_residue_zero'`: a head whose corner is zero or
  whose flags omit a corner seat has no pole in `-twoSided` or in `-K`.
* `pole_dichotomy_K'`: every head has no pole or one unit pole in `-K`, with no hypothesis on its
  flags (the pole classification of `lem:native-pair` for all four heads).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction

section Det

/-- **Linearity in one row**: a determinant whose `(i₀, j₀)` cofactor vanishes does not change when
the `(i₀, j₀)` entry is replaced by zero. -/
theorem det_eq_of_adjugate_zero {R : Type*} [CommRing R] {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I R) (i0 j0 : I) (h : A.adjugate j0 i0 = 0) :
    A.det = (A.updateRow i0 (Function.update (A i0) j0 0)).det := by
  have hrow : A i0 =
      Function.update (A i0) j0 0 + A i0 j0 • (Pi.single j0 1 : I → R) := by
    ext j
    by_cases hj : j = j0
    · subst hj; simp
    · simp [Function.update_of_ne hj, Pi.single_apply, hj]
  calc A.det = (A.updateRow i0 (Function.update (A i0) j0 0 +
        A i0 j0 • (Pi.single j0 1 : I → R))).det := by
          rw [← hrow, Matrix.updateRow_eq_self]
    _ = _ := by
          rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, ← Matrix.adjugate_apply, h]
          simp

variable {L : Type*} [Field L] {w : ℕ}

theorem affineHeadRaw_entry_const (a : ℕ → L) (i j : Fin (w + 1)) (h : i.val < w ∨ 0 < j.val) :
    affineHeadRaw w a i j = Polynomial.C (Shields.toeplitzLower a (w + 1) i j) := by
  by_cases hij : j.val ≤ i.val
  · have hi := i.isLt
    have hne : i.val - j.val ≠ w := by rcases h with h | h <;> omega
    simp [affineHeadRaw, hij, hne]
  · simp [affineHeadRaw, hij]

/-- **The determinant of the affine head is constant in the top letter when the cofactor of its
entry vanishes.** -/
theorem affineHead_det_const_of_cofactor_zero (a : ℕ → L) {J : Type*} [Fintype J] [DecidableEq J]
    (rows cols : J ↪ Fin (w + 1)) (i0 j0 : J) (hi0 : rows i0 = Fin.last w) (hj0 : cols j0 = 0)
    (hcof : ((affineHeadRaw w a).submatrix rows cols).adjugate j0 i0 = 0) :
    ∃ c : L, ((affineHeadRaw w a).submatrix rows cols).det = Polynomial.C c := by
  set A := (affineHeadRaw w a).submatrix rows cols with hA
  rw [det_eq_of_adjugate_zero A i0 j0 hcof]
  let B : Matrix J J L := fun i j =>
    if i = i0 ∧ j = j0 then 0 else Shields.toeplitzLower a (w + 1) (rows i) (cols j)
  have hmap : A.updateRow i0 (Function.update (A i0) j0 0) =
      (Polynomial.C : L →+* L[X]).mapMatrix B := by
    refine Matrix.ext fun i j => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
    by_cases hij : i = i0 ∧ j = j0
    · obtain ⟨rfl, rfl⟩ := hij
      simp [B]
    · have hB : B i j = Shields.toeplitzLower a (w + 1) (rows i) (cols j) := by simp [B, hij]
      rw [hB]
      have hne : (rows i).val < w ∨ 0 < (cols j).val := by
        by_contra hcon
        push Not at hcon
        obtain ⟨hh1, hh2⟩ := hcon
        apply hij
        have h1 : rows i = Fin.last w := Fin.ext (by have := (rows i).isLt; simp; omega)
        have h2 : cols j = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
        exact ⟨rows.injective (h1.trans hi0.symm), cols.injective (h2.trans hj0.symm)⟩
      by_cases hi : i = i0
      · subst hi
        have hj : j ≠ j0 := fun h => hij ⟨rfl, h⟩
        rw [Matrix.updateRow_self, Function.update_of_ne hj]
        exact affineHeadRaw_entry_const a _ _ hne
      · rw [Matrix.updateRow_ne hi]
        exact affineHeadRaw_entry_const a _ _ hne
  refine ⟨B.det, ?_⟩
  rw [hmap, ← RingHom.map_det]

end Det

section Residue

variable {w : ℕ}

/-- **A head with both anchors and zero corner has the cleared residue zero at every `α`.** -/
theorem corner_zero_head_residue_zero (hw : 0 < w) {J : Type*} [Fintype J] [DecidableEq J]
    (rows cols : J ↪ Fin (w + 1)) (i0 j0 : J) (hi0 : rows i0 = Fin.last w) (hj0 : cols j0 = 0)
    {Lwin : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    {Cset Iset : Finset (Fin (w + 1))}
    (hL : IsPaddedInverse (mulMat w jtSeries) Lwin Cset Iset)
    (hrows : Iset = Finset.univ.map rows) (hcols : Cset = Finset.univ.map cols)
    (hproper : ((mulMat w jtSeries).submatrix rows cols).det ≠ 0)
    (hcz : Lwin 0 (Fin.last w) = 0)
    {m : ℕ} {Lb : Matrix (Fin (m + 1)) (Fin (m + 1)) PhysicalCoframeField}
    {C I : Finset (Fin (m + 1))} (hLb : IsPaddedInverse (mulMat m jtSeries) Lb C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) (hwm : w + 1 ≤ m + 1) (hcut : IsCut Lb (w + 1))
    (α : markedCapLowerField w) :
    HasClearedLiveMatrix (markedCapRawEval w) α (-twoSided w (unitU m Lb jtSeries) Lwin) 0 := by
  classical
  obtain ⟨g, -, hG, hGinv⟩ := exists_gauge_unit hw hLb h0 hwm hcut
  have he : Function.Injective (markedCapRawEval w) := marked_cap_raw_eval_injective hw
  have hHm := affineHeadRaw_map_submatrix (w := w) rows cols
  set A := (affineHeadRaw w (lowerLetters w)).submatrix rows cols with hA
  have hAm : A.map (markedCapRawEval w) = (mulMat w jtSeries).submatrix rows cols := hHm
  -- the corner of the padded inverse is an entry of the inverse of the flag block
  have hinv := embeddedNeg_inv_eq rows cols hL hrows hcols
  have hentry := congrFun (congrFun hinv (cols j0)) (rows i0)
  rw [embedded_entry_at_flags, hj0, hi0] at hentry
  have hPinv : (((mulMat w jtSeries).submatrix rows cols)⁻¹) j0 i0 = 0 := by
    have : -(((mulMat w jtSeries).submatrix rows cols)⁻¹) j0 i0 = 0 := by
      rw [hentry, Matrix.neg_apply, hcz, neg_zero]
    exact neg_eq_zero.mp this
  have hadjP : (((mulMat w jtSeries).submatrix rows cols)).adjugate j0 i0 = 0 := by
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul] at hPinv
    exact (mul_eq_zero.mp hPinv).resolve_left (inv_ne_zero hproper)
  have hadj : A.adjugate.map (markedCapRawEval w) = (A.map (markedCapRawEval w)).adjugate :=
    (markedCapRawEval w).map_adjugate A
  have hcof : A.adjugate j0 i0 = 0 := by
    apply he
    have := congrFun (congrFun hadj j0) i0
    rw [hAm] at this
    simp only [Matrix.map_apply] at this
    rw [this, hadjP, map_zero]
  obtain ⟨c, hc⟩ := affineHead_det_const_of_cofactor_zero (lowerLetters w) rows cols i0 j0 hi0 hj0
    hcof
  have hdet : markedCapRawEval w A.det ≠ 0 := by
    rw [RingHom.map_det]
    have : (markedCapRawEval w).mapMatrix A = (mulMat w jtSeries).submatrix rows cols := hAm
    rw [this]; exact hproper
  have hcne : c ≠ 0 := by
    intro h0c
    apply hdet
    rw [hc, h0c, map_zero, map_zero]
  have key := regular_head_cleared_live_matrix (markedCapRawEval w) he α
    (affineHeadRaw w (lowerLetters w)) rows cols g (by rw [hc, Polynomial.eval_C]; exact hcne)
  rw [hHm, embeddedNeg_inv_eq rows cols hL hrows hcols] at key
  unfold normalizedInverse at key
  rw [hGinv, hG] at key
  simpa only [twoSided, Matrix.mul_neg, Matrix.neg_mul] using key

/-- **A head with zero corner or omitting a corner seat has the cleared residue zero.** -/
theorem nonspanning_flags_residue_zero' (hw : 0 < w)
    {Lwin : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    {Cset Iset : Finset (Fin (w + 1))}
    (hL : IsPaddedInverse (mulMat w jtSeries) Lwin Cset Iset)
    (hfl : Lwin 0 (Fin.last w) = 0 ∨ (0 : Fin (w + 1)) ∉ Cset ∨ Fin.last w ∉ Iset)
    {m : ℕ} {Lb : Matrix (Fin (m + 1)) (Fin (m + 1)) PhysicalCoframeField}
    {C I : Finset (Fin (m + 1))} (hLb : IsPaddedInverse (mulMat m jtSeries) Lb C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) (hwm : w + 1 ≤ m + 1) (hcut : IsCut Lb (w + 1))
    (α : markedCapLowerField w) :
    HasClearedLiveMatrix (markedCapRawEval w) α (-twoSided w (unitU m Lb jtSeries) Lwin) 0 := by
  classical
  by_cases ho : (0 : Fin (w + 1)) ∉ Cset ∨ Fin.last w ∉ Iset
  · exact nonspanning_flags_residue_zero hw hL ho hLb h0 hwm hcut α
  · have hcz : Lwin 0 (Fin.last w) = 0 := by
      rcases hfl with h | h
      · exact h
      · exact absurd h ho
    rw [not_or, not_not, not_not] at ho
    obtain ⟨k, rows, cols, hrows, hcols⟩ :=
      exists_flag_embeddings (Domino.IsPaddedInverse.card_eq hL)
    have hi : Fin.last w ∈ Finset.univ.map rows := hrows ▸ ho.2
    have hj : (0 : Fin (w + 1)) ∈ Finset.univ.map cols := hcols ▸ ho.1
    obtain ⟨i0, -, hi0⟩ := Finset.mem_map.mp hi
    obtain ⟨j0, -, hj0⟩ := Finset.mem_map.mp hj
    exact corner_zero_head_residue_zero hw rows cols i0 j0 hi0 hj0 hL hrows hcols
      (det_flag_block_ne_zero rows cols hL hrows hcols) hcz hLb h0 hwm hcut α

/-- **The same for `-K`.** -/
theorem nonspanning_K_residue_zero' {w : ℕ} (hw : 0 < w)
    {Lwin : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    {Cset Iset : Finset (Fin (w + 1))}
    (hL : IsPaddedInverse (mulMat w jtSeries) Lwin Cset Iset)
    (hfl : Lwin 0 (Fin.last w) = 0 ∨ (0 : Fin (w + 1)) ∉ Cset ∨ Fin.last w ∉ Iset)
    {m : ℕ} {Lb : Matrix (Fin (m + 1)) (Fin (m + 1)) PhysicalCoframeField}
    {C I : Finset (Fin (m + 1))} (hLb : IsPaddedInverse (mulMat m jtSeries) Lb C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) (hwm : w + 1 ≤ m + 1) (hcut : IsCut Lb (w + 1))
    {m' : ℕ} {Lb' : Matrix (Fin (m' + 1)) (Fin (m' + 1)) PhysicalCoframeField}
    {C' I' : Finset (Fin (m' + 1))} (hLb' : IsPaddedInverse (mulMat m' jtSeries) Lb' C' I')
    (h0' : (0 : Fin (m' + 1)) ∉ C') (hwm' : w + 1 ≤ m' + 1) (hcut' : IsCut Lb' (w + 1))
    (α : markedCapLowerField w) :
    HasClearedLiveMatrix (markedCapRawEval w) α
      (-(twoSided w (unitU m Lb jtSeries) Lwin *
        (mulMat w (unitU m Lb jtSeries)⁻¹ * mulMat w (unitU m' Lb' jtSeries)⁻¹))) 0 := by
  classical
  obtain ⟨g, hg1, hg⟩ := exists_gauge_lift hw hLb h0 hwm hcut
  obtain ⟨g', hg'1, hg'⟩ := exists_gauge_lift hw hLb' h0' hwm' hcut'
  have hU0 : PowerSeries.constantCoeff (unitU m Lb jtSeries) ≠ 0 := by
    rw [unitU_const hLb h0]; exact one_ne_zero
  have hU' : PowerSeries.constantCoeff (unitU m' Lb' jtSeries) ≠ 0 := by
    rw [unitU_const hLb' h0']; exact one_ne_zero
  have h := nonspanning_flags_residue_zero' hw hL hfl hLb h0 hwm hcut α
  let e := markedCapRawEval w
  let c : PowerSeries (markedCapLowerField w)[X] := (↑g⁻¹ : PowerSeries _) * (↑g'⁻¹ : PowerSeries _)
  have hmat : (powerSeriesToeplitz w c).map e =
      mulMat w (unitU m Lb jtSeries)⁻¹ * mulMat w (unitU m' Lb' jtSeries)⁻¹ := by
    have hg1' := (liveGauge_eq_of_coeffs hU0 g hg).2
    have hg2' := (liveGauge_eq_of_coeffs hU' g' hg').2
    rw [coe_liveGauge_inv] at hg1' hg2'
    change (powerSeriesToeplitz w ((↑g⁻¹ : PowerSeries _) * (↑g'⁻¹ : PowerSeries _))).map e = _
    rw [map_mul, Matrix.map_mul, hg1', hg2']
  have h1 := hasClearedLiveMatrix_mul_right e α h (powerSeriesToeplitz w c)
  rw [hmat, Matrix.neg_mul, zero_mul] at h1
  exact h1

/-- **Every head has no pole or one unit pole in `-K`**, with no hypothesis on its flags. -/
theorem pole_dichotomy_K' (hw : 0 < w)
    {Lwin : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    {Cset Iset : Finset (Fin (w + 1))}
    (hL : IsPaddedInverse (mulMat w jtSeries) Lwin Cset Iset)
    {m : ℕ} {Lb : Matrix (Fin (m + 1)) (Fin (m + 1)) PhysicalCoframeField}
    {C I : Finset (Fin (m + 1))} (hLb : IsPaddedInverse (mulMat m jtSeries) Lb C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) (hwm : w + 1 ≤ m + 1) (hcut : IsCut Lb (w + 1))
    {m' : ℕ} {Lb' : Matrix (Fin (m' + 1)) (Fin (m' + 1)) PhysicalCoframeField}
    {C' I' : Finset (Fin (m' + 1))} (hLb' : IsPaddedInverse (mulMat m' jtSeries) Lb' C' I')
    (h0' : (0 : Fin (m' + 1)) ∉ C') (hwm' : w + 1 ≤ m' + 1) (hcut' : IsCut Lb' (w + 1)) :
    NoPole w (-(twoSided w (unitU m Lb jtSeries) Lwin *
        (mulMat w (unitU m Lb jtSeries)⁻¹ * mulMat w (unitU m' Lb' jtSeries)⁻¹))) ∨
      UnitPole w (-(twoSided w (unitU m Lb jtSeries) Lwin *
        (mulMat w (unitU m Lb jtSeries)⁻¹ * mulMat w (unitU m' Lb' jtSeries)⁻¹))) := by
  by_cases hc : Lwin 0 (Fin.last w) = 0
  · exact Or.inl fun α => nonspanning_K_residue_zero' hw hL (Or.inl hc) hLb h0 hwm hcut hLb' h0'
      hwm' hcut' α
  · exact Or.inr (unitPole_K hw hL hc hLb h0 hwm hcut hLb' h0' hwm' hcut')

end Residue

end SkewRestorationClock.Compensation
