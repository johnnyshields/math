/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2SpanningDistinct.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2OffPoleHead
import SkewRestorationClock.Compensation.Comp2SpanningCorner

/-!
# A spanning head is regular at every other pole

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, proof): "A head with a different monic is regular there."

`spanning_head_residue_regular`: for a spanning head with the data of `spanning_head_residue`
(flags with the anchors `w`, `0` last, invertible proper block), the two-sided matrix
`twoSided w U Lwin` has the cleared residue zero at every `α` different from the root of its monic
Schur scalar.  The root is the one supplied by `spanning_head_residue`, whose residue is the
tensor of two coframe series of constant coefficient one.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewAreaInduction SkewRestorationClock.Operators PowerSeries

theorem spanning_head_residue_regular {w : ℕ} (hw : 0 < w) {J : Type*} [Fintype J] [DecidableEq J]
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
    ∃ (α₀ : markedCapLowerField w) (u v : PowerSeries (markedCapLowerField w)),
      PowerSeries.constantCoeff u = 1 ∧ PowerSeries.constantCoeff v = 1 ∧
      HasClearedLiveMatrix (markedCapRawEval w) α₀
        (-twoSided w (unitU m Lb jtSeries) Lwin) (-coframeTensor w u v) ∧
      ∀ α : markedCapLowerField w, α ≠ α₀ →
        HasClearedLiveMatrix (markedCapRawEval w) α
          (-twoSided w (unitU m Lb jtSeries) Lwin) 0 := by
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
  obtain ⟨g, hg, hG, hGinv⟩ := exists_gauge_unit hw hLb h0 hwm hcut
  have hconv : ∀ {V : Matrix (Fin (w + 1)) (Fin (w + 1)) S}
      {x : S},
      HasClearedLiveMatrix e x (normalizedInverse (liveGauge w e g)
        (embeddedNegativeInverse rows cols
          (((affineHeadRaw w a).submatrix rows cols).map e)⁻¹)) V →
      HasClearedLiveMatrix e x (-twoSided w (unitU m Lb jtSeries) Lwin) V := by
    intro V x hx
    rw [affineHeadRaw_map_submatrix, embeddedNeg_inv_eq rows cols hL hrows hcols] at hx
    unfold normalizedInverse at hx
    rw [hGinv, hG] at hx
    simpa only [twoSided, Matrix.mul_neg, Matrix.neg_mul] using hx
  have key := spanning_live_pole_tensor e he (liveSchurRoot a rows cols B) g hg a rows cols hr hc B
    hAB rfl
  dsimp only at key
  obtain ⟨M, u, v, hMe, hMρ, hu, hv, -⟩ := key
  refine ⟨liveSchurRoot a rows cols B, u, v, hu, hv, ?_, fun α hne => ?_⟩
  · have := hasClearedLiveMatrix_of_exact e _ M hMe hMρ
    exact hconv this
  · exact hconv (distinct_head_cleared_live_matrix e he α a rows cols hr hc B hAB hne g)

/-- **The same from the nonzero corner alone.** -/
theorem spanning_head_residue_regular_of_corner {w : ℕ} (hw : 0 < w)
    {Lwin : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    {Cset Iset : Finset (Fin (w + 1))}
    (hL : IsPaddedInverse (mulMat w jtSeries) Lwin Cset Iset) (hcorner : Lwin 0 (Fin.last w) ≠ 0)
    {m : ℕ} {Lb : Matrix (Fin (m + 1)) (Fin (m + 1)) PhysicalCoframeField}
    {C I : Finset (Fin (m + 1))} (hLb : IsPaddedInverse (mulMat m jtSeries) Lb C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) (hwm : w + 1 ≤ m + 1) (hcut : IsCut Lb (w + 1)) :
    ∃ (α₀ : markedCapLowerField w) (u v : PowerSeries (markedCapLowerField w)),
      PowerSeries.constantCoeff u = 1 ∧ PowerSeries.constantCoeff v = 1 ∧
      HasClearedLiveMatrix (markedCapRawEval w) α₀
        (-twoSided w (unitU m Lb jtSeries) Lwin) (-coframeTensor w u v) ∧
      ∀ α : markedCapLowerField w, α ≠ α₀ →
        HasClearedLiveMatrix (markedCapRawEval w) α
          (-twoSided w (unitU m Lb jtSeries) Lwin) 0 := by
  obtain ⟨h0C, hlI⟩ := mem_of_corner_ne_zero hL hcorner
  obtain ⟨J, hF, hD, rows, cols, hr, hc, hrows, hcols⟩ :=
    flagEmbeddings h0C hlI (Domino.IsPaddedInverse.card_eq hL)
  exact spanning_head_residue_regular hw rows cols hr hc hL hrows hcols
    (det_proper_ne_zero_of_corner rows cols hr hc hL hrows hcols hcorner) hLb h0 hwm hcut

end SkewRestorationClock.Compensation
