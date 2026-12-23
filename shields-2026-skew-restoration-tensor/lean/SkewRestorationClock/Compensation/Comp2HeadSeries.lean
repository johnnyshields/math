/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2HeadSeries.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairKBridge
import SkewRestorationClock.Compensation.Comp2SpanningHead

/-!
# The residue series of a spanning head, with their formulas

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, proof): "By \eqref{eq:border} each occurrence \(C\) in reading \(\sigma\)
contributes the column \(U_C/U_{H^\sigma}\) times the reversed row of \(U_{C^*}/U_{H^{-\sigma}}\),
evaluated at the pole through degree \(w\)."

`spanning_head_residue` (`Comp2SpanningHead`) gives the cleared residue `-coframeTensor w u v` of
a spanning head with `u`, `v` of constant coefficient one, without saying what they are.  Here they
are named: with `g` a unit series over the polynomial ring that agrees with the actual gauge `U`
through degree `w`, `ρ` the specialization at the pole,

* `headCreation a rows cols B`: the creation column of the head, the series whose coefficients are
  the placed anchor output, supported on the column seats `cols`;
* `headTerminal a rows cols B`: the reversed terminal row, supported on the reversed row seats;
* `u = ρ(g⁻¹ · headCreation)`, `v = ρ(headTerminal · g)`.

`spanning_head_residue_series` has the conclusion of `spanning_head_residue` with these formulas,
the agreement of `g` with `U`, and the proper block with its inverse over the lower field.

* `headCreation_coeff_inl`, `headCreation_coeff_anchor`, `headCreation_coeff_of_not_mem`: the
  coefficient of the creation column at the seat `cols (inl i)` is `-(B b)_i`, at the anchor seat
  `0` it is `1`, at a seat outside `cols` it is zero.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction

section Pole

variable {L K : Type*} [Field L] [Field K]

private theorem eval_monic_ne_zero' (e : L[X] →+* K) (he : Function.Injective e) (β : L) :
    e (Polynomial.X - Polynomial.C β) ≠ 0 := by
  apply (map_ne_zero_iff e he).mpr
  intro h
  have h1 := congrArg (fun p : L[X] => p.coeff 1) h
  simp at h1

/-- **The creation column of a head**: the placed anchor output of its proper inverse, as a series
over the polynomial ring. -/
noncomputable def headCreation {w : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (a : ℕ → L) (rows cols : (I ⊕ Unit) ↪ Fin (w + 1)) (B : Matrix I I L) : PowerSeries L[X] :=
  windowSeries (placedAnchorOutput cols (B.map (C : L →+* L[X]))
    (fun i => (affineHeadRaw w a) (rows (Sum.inl i)) (cols (Sum.inr ()))))

/-- **The reversed terminal row of a head**: the placed anchor input of its proper inverse, as a
series over the polynomial ring. -/
noncomputable def headTerminal {w : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (a : ℕ → L) (rows cols : (I ⊕ Unit) ↪ Fin (w + 1)) (B : Matrix I I L) : PowerSeries L[X] :=
  windowSeries (fun j : Fin (w + 1) =>
    placedAnchorInput rows (B.map (C : L →+* L[X]))
      (fun i => (affineHeadRaw w a) (rows (Sum.inr ())) (cols (Sum.inl i))) j.rev)

/-- **The residue of a spanning head at its pole, with its two series named**: the full normalized
matrix has the cleared residue `-coframeTensor w u v`, `u = ρ(g⁻¹ · headCreation)`,
`v = ρ(headTerminal · g)`. -/
theorem spanning_live_pole_series {w : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (e : L[X] →+* K) (he : Function.Injective e) (α : L)
    (g : (PowerSeries L[X])ˣ) (hg : PowerSeries.constantCoeff (g : PowerSeries L[X]) = 1)
    (a : ℕ → L) (rows cols : (I ⊕ Unit) ↪ Fin (w + 1))
    (hr : rows (Sum.inr ()) = Fin.last w) (hc : cols (Sum.inr ()) = 0)
    (B : Matrix I I L)
    (hAB : (Shields.toeplitzLower a (w + 1)).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) * B = 1)
    (hroot : liveSchurRoot a rows cols B = α) :
    ∃ M : Matrix (Fin (w + 1)) (Fin (w + 1)) L[X],
      M.map e = e (Polynomial.X - Polynomial.C α) • normalizedInverse (liveGauge w e g)
        (embeddedNegativeInverse rows cols (((affineHeadRaw w a).submatrix rows cols).map e)⁻¹) ∧
      M.map (evalRingHom α) = -coframeTensor w
        (PowerSeries.map (evalRingHom α) ((↑g⁻¹ : PowerSeries L[X]) * headCreation a rows cols B))
        (PowerSeries.map (evalRingHom α) (headTerminal a rows cols B * (g : PowerSeries L[X]))) ∧
      PowerSeries.constantCoeff
        (PowerSeries.map (evalRingHom α) ((↑g⁻¹ : PowerSeries L[X]) *
          headCreation a rows cols B)) = 1 ∧
      PowerSeries.constantCoeff
        (PowerSeries.map (evalRingHom α) (headTerminal a rows cols B *
          (g : PowerSeries L[X]))) = 1 := by
  let H := affineHeadRaw w a
  let ρ := evalRingHom α
  obtain ⟨hAB', hχ⟩ := affine_head_data a rows cols hr hc B hAB
  have hdet : e (H.submatrix rows cols).det ≠ 0 := by
    intro h
    exact eval_monic_ne_zero' e he _
      ((affine_head_det_map_eq_zero_iff e a rows cols hr hc B hAB).mp h)
  have hres : ρ (H.submatrix rows cols).det = 0 := by
    apply (affine_head_det_map_eq_zero_iff ρ a rows cols hr hc B hAB).mpr
    change (Polynomial.X - Polynomial.C (liveSchurRoot a rows cols B)).eval α = 0
    simp [hroot]
  obtain ⟨M, hMe, hMρ, hu, hv, -⟩ := physical_anchor_normalized_residue w e ρ H rows cols
    hr hc (B.map (C : L →+* L[X])) hAB' g hg hdet hres
  refine ⟨M, ?_, hMρ, hu, hv⟩
  exact hMe.trans (congrArg (fun x : L[X] => e x • normalizedInverse (liveGauge w e g)
    (embeddedNegativeInverse rows cols ((H.submatrix rows cols).map e)⁻¹))
    (hχ.trans (congrArg (fun z => Polynomial.X - Polynomial.C z) hroot)))

end Pole

section Head

open Polynomial

/-- **The residue of a spanning head with its two series named.**  The hypotheses are those of
`spanning_head_residue`.  The gauge lift `g` agrees with the actual gauge `U` through degree `w`;
`B` is the inverse of the proper block over the lower field and `α` the root of the monic Schur
scalar; the residue of `-twoSided w U Lwin` at `α` is `-coframeTensor w u v` with
`u = ρ(g⁻¹ · headCreation)`, `v = ρ(headTerminal · g)`. -/
theorem spanning_head_residue_series {w : ℕ} (hw : 0 < w) {J : Type*} [Fintype J] [DecidableEq J]
    (rows cols : (J ⊕ Unit) ↪ Fin (w + 1)) (hr : rows (Sum.inr ()) = Fin.last w)
    (hc : cols (Sum.inr ()) = 0)
    {Lwin : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    {Cset Iset : Finset (Fin (w + 1))}
    (hL : IsPaddedInverse (mulMat w jtSeries) Lwin Cset Iset)
    (hrows : Iset = Finset.univ.map rows) (hcols : Cset = Finset.univ.map cols)
    (hproper : ((mulMat w jtSeries).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl)).det ≠ 0)
    {m : ℕ} {Lb : Matrix (Fin (m + 1)) (Fin (m + 1)) PhysicalCoframeField}
    {C I : Finset (Fin (m + 1))} (hLb : IsPaddedInverse (mulMat m jtSeries) Lb C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) (hwm : w + 1 ≤ m + 1) (hcut : IsCut Lb (w + 1)) :
    ∃ (α : markedCapLowerField w) (B : Matrix J J (markedCapLowerField w))
      (g : (PowerSeries (markedCapLowerField w)[X])ˣ),
      (∀ n ≤ w, markedCapRawEval w (PowerSeries.coeff n (g : PowerSeries _)) =
        PowerSeries.coeff n (unitU m Lb jtSeries)) ∧
      PowerSeries.constantCoeff (g : PowerSeries (markedCapLowerField w)[X]) = 1 ∧
      (Shields.toeplitzLower (lowerLetters w) (w + 1)).submatrix (rows ∘ Sum.inl)
        (cols ∘ Sum.inl) * B = 1 ∧
      α = liveSchurRoot (lowerLetters w) rows cols B ∧
      HasClearedLiveMatrix (markedCapRawEval w) α
        (-twoSided w (unitU m Lb jtSeries) Lwin)
        (-coframeTensor w
          (PowerSeries.map (evalRingHom α) ((↑g⁻¹ : PowerSeries (markedCapLowerField w)[X]) *
            headCreation (lowerLetters w) rows cols B))
          (PowerSeries.map (evalRingHom α) (headTerminal (lowerLetters w) rows cols B *
            (g : PowerSeries (markedCapLowerField w)[X])))) ∧
      PowerSeries.constantCoeff
        (PowerSeries.map (evalRingHom α) ((↑g⁻¹ : PowerSeries (markedCapLowerField w)[X]) *
          headCreation (lowerLetters w) rows cols B)) = 1 ∧
      PowerSeries.constantCoeff
        (PowerSeries.map (evalRingHom α) (headTerminal (lowerLetters w) rows cols B *
          (g : PowerSeries (markedCapLowerField w)[X]))) = 1 := by
  classical
  let S := markedCapLowerField w
  let a : ℕ → S := lowerLetters w
  let e := markedCapRawEval w
  have he : Function.Injective e := marked_cap_raw_eval_injective hw
  let Ak : Matrix J J PhysicalCoframeField :=
    (mulMat w jtSeries).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl)
  have hcne : ∀ j : J, ((cols (Sum.inl j) : Fin (w + 1)) : ℕ) ≠ 0 := by
    intro j h
    have h' : cols (Sum.inl j) = cols (Sum.inr ()) := by rw [hc]; exact Fin.ext h
    exact Sum.inl_ne_inr (cols.injective h')
  have hTcast : ∀ i j : J, ((Shields.toeplitzLower a (w + 1)).submatrix (rows ∘ Sum.inl)
      (cols ∘ Sum.inl) i j : PhysicalCoframeField) = Ak i j := fun i j =>
    toeplitz_lower_cast _ _ (hcne j)
  have hAk_mem : ∀ i j, Ak i j ∈ S.toSubfield := fun i j => by
    rw [← hTcast]; exact (Shields.toeplitzLower a (w + 1) _ _).2
  have hAkB : Ak * Ak⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hproper)
  have hBmem := inv_entries_mem S.toSubfield hAk_mem hAkB
  let B : Matrix J J S := Matrix.of fun i j => ⟨Ak⁻¹ i j, hBmem i j⟩
  have hAB : (Shields.toeplitzLower a (w + 1)).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) * B =
      1 := by
    apply Matrix.map_injective (f := (algebraMap S PhysicalCoframeField))
      (algebraMap S PhysicalCoframeField).injective
    dsimp only
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    have h1 : ((Shields.toeplitzLower a (w + 1)).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl)).map
        (algebraMap S PhysicalCoframeField) = Ak := by
      ext i j; exact hTcast i j
    have h2 : B.map (algebraMap S PhysicalCoframeField) = Ak⁻¹ := by ext i j; rfl
    rw [h1, h2]; exact hAkB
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
  have hg : PowerSeries.constantCoeff (g : PowerSeries (Polynomial S)) = 1 := hg00
  have hUc : PowerSeries.constantCoeff (unitU m Lb jtSeries) ≠ 0 := by rw [hU0]; exact one_ne_zero
  have hG : ((liveGauge w e g : (Matrix (Fin (w + 1)) (Fin (w + 1))
      PhysicalCoframeField)ˣ) : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField) =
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
  have hGinv : (((liveGauge w e g)⁻¹ : (Matrix (Fin (w + 1)) (Fin (w + 1))
      PhysicalCoframeField)ˣ) : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField) =
      mulMat w (unitU m Lb jtSeries)⁻¹ :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hG]; exact mulMat_mul_inv hUc)
  obtain ⟨M, hMe, hMρ, hu, hv⟩ := spanning_live_pole_series e he (liveSchurRoot a rows cols B) g hg
    a rows cols hr hc B hAB rfl
  have hHm : (((affineHeadRaw w a).submatrix rows cols).map e) =
      (mulMat w jtSeries).submatrix rows cols := by
    have hX : e Polynomial.X = physicalCoframeLetters w := by simp [e, markedCapRawEval]
    have hCe : ∀ x : S, e (Polynomial.C x) = (x : PhysicalCoframeField) := by
      intro x; simp [e, markedCapRawEval]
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
      exact map_zero e
  rw [hHm, embeddedNeg_inv_eq rows cols hL hrows hcols] at hMe
  unfold normalizedInverse at hMe
  rw [hGinv, hG] at hMe
  refine ⟨liveSchurRoot a rows cols B, B, g, fun n hn => ?_, hg, hAB, rfl,
    hasClearedLiveMatrix_of_exact e _ M ?_ hMρ, hu, hv⟩
  · change e (PowerSeries.coeff n g0) = _
    simp only [g0, PowerSeries.coeff_mk, hn, ↓reduceIte]
    exact hpn n hn
  · rw [hMe]
    simp only [twoSided, Matrix.mul_neg, Matrix.neg_mul, smul_neg]

end Head

end SkewRestorationClock.Compensation
