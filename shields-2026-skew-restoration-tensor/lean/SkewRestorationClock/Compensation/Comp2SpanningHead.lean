/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2SpanningHead.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2GaugeRegular
import SkewRestorationClock.Compensation.Comp2HeadTwoSided
import SkewRestorationClock.LiveCapAssembly

/-!
# The residue of a spanning head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, proof): "By \eqref{eq:border} the contribution of \(C\) is the outer product of
\(U_C/U^+\) and the reversed \(U_{C^*}/U^-\)."

`embeddedNeg_inv_eq`: for a padded inverse `L` of `mulMat w jtSeries` whose column and row sets are
the images of two embeddings `cols`, `rows` of one index type, the embedded negative inverse of the
inverse of the flag submatrix is `-L`.

`spanning_head_residue`: the head `twoSided w U Lwin`, `U` the exterior gauge of a board with the
cut after its first window (`Comp2GaugeRegular`), has the cleared residue `-coframeTensor w u v`
at the root of its monic Schur scalar, `u`, `v` of constant coefficient one.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewAreaInduction SkewRestorationClock.Operators PowerSeries

section Embedded

variable {w : ℕ} {J : Type*} [Fintype J] [DecidableEq J]

/-- **The embedded negative inverse of the flag submatrix is `-L`.** -/
theorem embeddedNeg_inv_eq (rows cols : J ↪ Fin (w + 1))
    {L : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    {Cset Iset : Finset (Fin (w + 1))}
    (hL : IsPaddedInverse (mulMat w jtSeries) L Cset Iset)
    (hrows : Iset = Finset.univ.map rows) (hcols : Cset = Finset.univ.map cols) :
    embeddedNegativeInverse rows cols (((mulMat w jtSeries).submatrix rows cols)⁻¹) = -L := by
  classical
  have hNL : (mulMat w jtSeries).submatrix rows cols * L.submatrix cols rows = 1 := by
    ext i i'
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
    have h1 := hL.right (rows i) (by rw [hrows]; simp) (rows i') (by rw [hrows]; simp)
    rw [hcols, Finset.sum_map] at h1
    rw [h1]
    exact if_congr rows.inj'.eq_iff rfl rfl
  have hinv : ((mulMat w jtSeries).submatrix rows cols)⁻¹ = L.submatrix cols rows :=
    Matrix.inv_eq_right_inv hNL
  rw [hinv]
  ext c i
  by_cases hc : c ∈ Set.range cols
  · by_cases hi : i ∈ Set.range rows
    · obtain ⟨a, rfl⟩ := hc
      obtain ⟨b, rfl⟩ := hi
      rw [embedded_entry_at_flags]
      simp
    · rw [embedded_entry_zero rows cols _ c i (Or.inr hi)]
      have : i ∉ Iset := by rw [hrows]; simpa using hi
      simp [hL.col_eq_zero c i this]
  · rw [embedded_entry_zero rows cols _ c i (Or.inl hc)]
    have : c ∉ Cset := by rw [hcols]; simpa using hc
    simp [hL.row_eq_zero c this i]

end Embedded


section Spanning

open Polynomial

/-- The lower letters as elements of the lower field. -/
noncomputable def lowerLetters (w : ℕ) : ℕ → markedCapLowerField w :=
  fun j => if h : j < w then ⟨physicalCoframeLetters j, letter_mem_lower h⟩ else 0

theorem coe_lowerLetters {w j : ℕ} (hj : j < w) :
    ((lowerLetters w j : markedCapLowerField w) : PhysicalCoframeField) =
      PowerSeries.coeff j jtSeries := by
  simp [lowerLetters, hj, coeff_jtSeries_eq_letter]

/-- The lower block of the raw matrix over the lower field, cast back. -/
theorem toeplitz_lower_cast {w : ℕ} (r c : Fin (w + 1)) (hc : (c : ℕ) ≠ 0) :
    ((Shields.toeplitzLower (lowerLetters w) (w + 1) r c : markedCapLowerField w) :
      PhysicalCoframeField) = mulMat w jtSeries r c := by
  simp only [Shields.toeplitzLower_apply, mulMat_apply]
  split_ifs with h
  · have : (r : ℕ) - c < w := by have := r.isLt; omega
    exact coe_lowerLetters this
  · rfl

theorem powerSeriesToeplitz_apply' {R : Type*} [CommRing R] (w : ℕ) (p : PowerSeries R)
    (i j : Fin (w + 1)) :
    powerSeriesToeplitz w p i j = if (j : ℕ) ≤ i then PowerSeries.coeff ((i : ℕ) - j) p else 0 :=
  rfl

/-- **The residue of a spanning head at its pole is the tensor of its two coframe series**, with the
actual exterior gauge `U = unitU m Lb jtSeries` of a board with the cut after its first window.
`rows`, `cols` are the window flags with the anchor seats `w` and `0` last; `hproper` is the
invertibility of the proper part (the bordered minor is linear in `h_w` with that leading
coefficient).  The head is the two-sided matrix `twoSided w U Lwin`; its cleared residue at the
root of its monic Schur scalar is `-coframeTensor w u v`, `u`, `v` of constant coefficient one. -/
theorem spanning_head_residue {w : ℕ} (hw : 0 < w) {J : Type*} [Fintype J] [DecidableEq J]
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
    ∃ (α : markedCapLowerField w) (u v : PowerSeries (markedCapLowerField w)),
      PowerSeries.constantCoeff u = 1 ∧ PowerSeries.constantCoeff v = 1 ∧
      HasClearedLiveMatrix (markedCapRawEval w) α
        (-twoSided w (unitU m Lb jtSeries) Lwin) (-coframeTensor w u v) := by
  classical
  let S := markedCapLowerField w
  let a : ℕ → S := lowerLetters w
  let e := markedCapRawEval w
  have he : Function.Injective e := marked_cap_raw_eval_injective hw
  -- the proper block and its inverse over the lower field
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
  -- the exterior gauge as a unit series over the polynomial ring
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
  have hGinv : (((liveGauge w e g)⁻¹ : (Matrix (Fin (w + 1)) (Fin (w + 1))
      PhysicalCoframeField)ˣ) : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField) =
      mulMat w (unitU m Lb jtSeries)⁻¹ :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hG]; exact mulMat_mul_inv hUc)
  -- the pole tensor
  have key := spanning_live_pole_tensor (L := S) (K := PhysicalCoframeField) e he
    (liveSchurRoot a rows cols B) g hg a rows cols hr hc B hAB rfl
  dsimp only at key
  obtain ⟨M, u, v, hMe, hMρ, hu, hv, -⟩ := key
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
  refine ⟨liveSchurRoot a rows cols B, u, v, hu, hv, hasClearedLiveMatrix_of_exact e _ M ?_ hMρ⟩
  rw [hMe]
  simp only [twoSided, Matrix.mul_neg, Matrix.neg_mul, smul_neg]

end Spanning

end SkewRestorationClock.Compensation
