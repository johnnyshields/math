/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairProdCond.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairProd
import SkewRestorationClock.Compensation.Comp2SpanningDistinct
import SkewRestorationClock.Compensation.Comp2PairKBridge
import SkewRestorationClock.Compensation.Comp2PairAssembly
import SkewRestorationClock.Compensation.Comp2PairIncl
import SkewRestorationClock.Compensation.Comp2PairNativeFinal
import SkewRestorationClock.Compensation.Comp2PairFreeOne

/-!
# `hprod` for two spanning readings

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, proof): "For `k = 2` the tensor argument of `lem:span-head` makes one factor
common to the two occurrences.  The products of the two series agree, being the same intrinsic
product divided by the common exterior product."

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction SkewGluing

/-- **The residue of a spanning head with its product series.** -/
theorem spanning_head_residue_prod {w : ℕ} (hw : 0 < w) {J : Type*} [Fintype J] [DecidableEq J]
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
    ∃ (α₀ : markedCapLowerField w) (B : Matrix J J (markedCapLowerField w))
      (u v : PowerSeries (markedCapLowerField w)),
      (Shields.toeplitzLower (lowerLetters w) (w + 1)).submatrix (rows ∘ Sum.inl)
        (cols ∘ Sum.inl) * B = 1 ∧
      α₀ = liveSchurRoot (lowerLetters w) rows cols B ∧
      PowerSeries.constantCoeff u = 1 ∧ PowerSeries.constantCoeff v = 1 ∧
      HasClearedLiveMatrix (markedCapRawEval w) α₀
        (-twoSided w (unitU m Lb jtSeries) Lwin) (-coframeTensor w u v) ∧
      (∀ α : markedCapLowerField w, α ≠ α₀ →
        HasClearedLiveMatrix (markedCapRawEval w) α
          (-twoSided w (unitU m Lb jtSeries) Lwin) 0) ∧
      u * v = PowerSeries.map (evalRingHom α₀) (headCreation (lowerLetters w) rows cols B *
        headTerminal (lowerLetters w) rows cols B) := by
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
  obtain ⟨M, u, v, hMe, hMρ, hu, hv, huv⟩ := key
  refine ⟨liveSchurRoot a rows cols B, B, u, v, hAB, rfl, hu, hv, ?_, fun α hne => ?_, huv⟩
  · have := hasClearedLiveMatrix_of_exact e _ M hMe hMρ
    exact hconv this
  · exact hconv (distinct_head_cleared_live_matrix e he α a rows cols hr hc B hAB hne g)

/-- **The residue of a spanning head, with the gradient of its root.**  From the nonzero corner: the
cleared residue `-coframeTensor w u v` at the root `α₀`, regular at every other root, and for every
derivation `D` of the physical field taking the letter `h_j` to `[j = j₀]`, `0 < j₀ < w`, the
coefficient of `z^{w - j₀}` in `u v` is minus the derivative of the root. -/
theorem spanning_head_residue_grad {w : ℕ} (hw : 0 < w)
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
      (∀ α : markedCapLowerField w, α ≠ α₀ →
        HasClearedLiveMatrix (markedCapRawEval w) α
          (-twoSided w (unitU m Lb jtSeries) Lwin) 0) ∧
      PowerSeries.coeff w (u * v) = -α₀ - ∑ j ∈ Finset.Ico 1 w, lowerLetters w j *
        PowerSeries.coeff (w - j) (u * v) ∧
      ∀ (D : SkewRestorationClock.Ribbon.DerOn PhysicalCoframeField) (j0 : ℕ), 0 < j0 → j0 < w →
        (∀ j, D (algebraMap (markedCapLowerField w) PhysicalCoframeField (lowerLetters w j)) =
          if j = j0 then 1 else 0) →
        algebraMap (markedCapLowerField w) PhysicalCoframeField
            (PowerSeries.coeff (w - j0) (u * v)) =
          -D (algebraMap (markedCapLowerField w) PhysicalCoframeField α₀) := by
  classical
  obtain ⟨h0C, hlI⟩ := mem_of_corner_ne_zero hL hcorner
  obtain ⟨J, hF, hD, rows, cols, hr, hc, hrows, hcols⟩ :=
    flagEmbeddings h0C hlI (Domino.IsPaddedInverse.card_eq hL)
  obtain ⟨α₀, B, u, v, hAB, hroot, hu, hv, hres, hreg, huv⟩ :=
    spanning_head_residue_prod hw rows cols hr hc hL hrows hcols
      (det_proper_ne_zero_of_corner rows cols hr hc hL hrows hcols hcorner) hLb h0 hwm hcut
  have ha0 : lowerLetters w 0 = 1 := by
    apply Subtype.ext
    simp [lowerLetters, hw]
  have haw : lowerLetters w w = 0 := by simp [lowerLetters]
  have htop := coeff_top_head_prod hw (lowerLetters w) ha0 haw rows cols hr hc B hAB α₀
  rw [← hroot] at htop
  refine ⟨α₀, u, v, hu, hv, hres, hreg, ?_, fun D j0 hj0 hjw hDl => ?_⟩
  · rw [huv, (PowerSeries.map (evalRingHom α₀)).map_mul]
    exact htop
  have h2 := coeff_head_prod_deriv (algebraMap (markedCapLowerField w) PhysicalCoframeField)
    D (lowerLetters w) j0 hj0 hjw hDl rows cols hr hc B hAB α₀
  rw [← hroot] at h2
  rw [huv, (PowerSeries.map (evalRingHom α₀)).map_mul]
  exact h2


/-- **The letter derivation on the physical field.** -/
theorem exists_letter_der (w j0 : ℕ) (hj0 : 0 < j0) (hjw : j0 < w) :
    ∃ D : SkewRestorationClock.Ribbon.DerOn PhysicalCoframeField,
      ∀ j, D (algebraMap (markedCapLowerField w) PhysicalCoframeField (lowerLetters w j)) =
        if j = j0 then 1 else 0 := by
  refine ⟨SkewRestorationClock.Ribbon.extendDer (SkewRestorationClock.Ribbon.letterDer j0), fun j => ?_⟩
  by_cases hj : j < w
  · have e : algebraMap (markedCapLowerField w) PhysicalCoframeField (lowerLetters w j) =
        algebraMap SkewGluing.Lambda PhysicalCoframeField (SkewGluing.hPos j) := by
      simp [lowerLetters, hj, physicalCoframeLetters]
    rw [e, SkewRestorationClock.Ribbon.extendDer_algebraMap,
      SkewRestorationClock.Ribbon.letterDer_hPos j j0 hj0]
    by_cases h : j = j0 <;> simp [h]
  · have e : algebraMap (markedCapLowerField w) PhysicalCoframeField (lowerLetters w j) = 0 := by
      simp [lowerLetters, hj]
    rw [e, if_neg (by omega)]
    exact map_zero _


section Final

variable {w : ℕ}

/-- The cleared residue of `kHead` from that of the two-sided matrix and a gauge product. -/
theorem kHead_cleared {U U' : PowerSeries PhysicalCoframeField}
    {Lwin : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    (c : PowerSeries (markedCapLowerField w)[X])
    (hmat : (powerSeriesToeplitz w c).map (markedCapRawEval w) =
      mulMat w U⁻¹ * mulMat w U'⁻¹) {α₁ : markedCapLowerField w}
    {p q : PowerSeries (markedCapLowerField w)}
    (hres : HasClearedLiveMatrix (markedCapRawEval w) α₁ (-twoSided w U Lwin)
      (-coframeTensor w p q))
    (hreg : ∀ α : markedCapLowerField w, α ≠ α₁ →
      HasClearedLiveMatrix (markedCapRawEval w) α (-twoSided w U Lwin) 0) :
    HasClearedLiveMatrix (markedCapRawEval w) α₁ (kHead w U U' Lwin)
        (-coframeTensor w p (q * PowerSeries.map (evalRingHom α₁) c)) ∧
      ∀ α : markedCapLowerField w, α ≠ α₁ →
        HasClearedLiveMatrix (markedCapRawEval w) α (kHead w U U' Lwin) 0 := by
  have hk : kHead w U U' Lwin = (-twoSided w U Lwin) *
      (powerSeriesToeplitz w c).map (markedCapRawEval w) := by
    rw [hmat, kHead, Matrix.neg_mul]
  rw [hk]
  refine ⟨cleared_tensor_mul_right _ α₁ hres c, fun α hα => ?_⟩
  have h1 := hasClearedLiveMatrix_mul_right (markedCapRawEval w) α (hreg α hα)
    (powerSeriesToeplitz w c)
  rwa [zero_mul] at h1

theorem trunc_mul_congr_two {R : Type*} [CommRing R] {n : ℕ} {a b c d : PowerSeries R}
    (h1 : PowerSeries.trunc n a = PowerSeries.trunc n b)
    (h2 : PowerSeries.trunc n c = PowerSeries.trunc n d) :
    PowerSeries.trunc n (a * c) = PowerSeries.trunc n (b * d) := by
  rw [← PowerSeries.trunc_trunc_mul_trunc, h1, h2, PowerSeries.trunc_trunc_mul_trunc]

end Final

section Main

variable {w : ℕ}

/-- A cleared residue of the same matrix at a root `α` is one of the residue at the pole. -/
theorem match_residue {K : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    (hw : 0 < w) {α₁ α : markedCapLowerField w} {p q u v : PowerSeries (markedCapLowerField w)}
    (hp : PowerSeries.constantCoeff p = 1) (hq : PowerSeries.constantCoeff q = 1)
    (hu : PowerSeries.constantCoeff u = 1) (hv : PowerSeries.constantCoeff v = 1)
    (hres : HasClearedLiveMatrix (markedCapRawEval w) α₁ K (-coframeTensor w p q))
    (hreg : ∀ α : markedCapLowerField w, α ≠ α₁ → HasClearedLiveMatrix (markedCapRawEval w) α K 0)
    (h : HasClearedLiveMatrix (markedCapRawEval w) α K (-coframeTensor w u v)) :
    α = α₁ ∧ PowerSeries.trunc (w + 1) u = PowerSeries.trunc (w + 1) p ∧
      PowerSeries.trunc (w + 1) v = PowerSeries.trunc (w + 1) q := by
  have he := marked_cap_raw_eval_injective hw
  have hα : α = α₁ := by
    by_contra hne
    have h0 := cleared_live_matrix_unique (markedCapRawEval w) he α h (hreg α hne)
    exact coframeTensor_ne_zero hu hv (neg_eq_zero.mp h0)
  subst hα
  have h2 := cleared_live_matrix_unique (markedCapRawEval w) he α h hres
  exact ⟨rfl, trunc_factors_of_normalized_coframe_tensor_eq w hu hv hp hq (neg_injective h2)⟩

end Main

section ProdMain

/-- **Two product series with equal roots agree modulo `z^{w+1}`**: the coefficient `0` is one, the
coefficients `1, …, w - 1` are the gradient of the common root, the coefficient `w` follows from
the homogeneity of the root. -/
theorem trunc_prod_eq {w : ℕ} (hw : 0 < w) {α : markedCapLowerField w}
    {p₁ q₁ p₂ q₂ : PowerSeries (markedCapLowerField w)}
    (hp₁ : PowerSeries.constantCoeff p₁ = 1) (hq₁ : PowerSeries.constantCoeff q₁ = 1)
    (hp₂ : PowerSeries.constantCoeff p₂ = 1) (hq₂ : PowerSeries.constantCoeff q₂ = 1)
    (htop₁ : PowerSeries.coeff w (p₁ * q₁) = -α - ∑ j ∈ Finset.Ico 1 w, lowerLetters w j *
      PowerSeries.coeff (w - j) (p₁ * q₁))
    (htop₂ : PowerSeries.coeff w (p₂ * q₂) = -α - ∑ j ∈ Finset.Ico 1 w, lowerLetters w j *
      PowerSeries.coeff (w - j) (p₂ * q₂))
    (hder₁ : ∀ (D : SkewRestorationClock.Ribbon.DerOn PhysicalCoframeField) (j0 : ℕ), 0 < j0 →
      j0 < w → (∀ j, D (algebraMap (markedCapLowerField w) PhysicalCoframeField
        (lowerLetters w j)) = if j = j0 then 1 else 0) →
      algebraMap (markedCapLowerField w) PhysicalCoframeField
          (PowerSeries.coeff (w - j0) (p₁ * q₁)) =
        -D (algebraMap (markedCapLowerField w) PhysicalCoframeField α))
    (hder₂ : ∀ (D : SkewRestorationClock.Ribbon.DerOn PhysicalCoframeField) (j0 : ℕ), 0 < j0 →
      j0 < w → (∀ j, D (algebraMap (markedCapLowerField w) PhysicalCoframeField
        (lowerLetters w j)) = if j = j0 then 1 else 0) →
      algebraMap (markedCapLowerField w) PhysicalCoframeField
          (PowerSeries.coeff (w - j0) (p₂ * q₂)) =
        -D (algebraMap (markedCapLowerField w) PhysicalCoframeField α)) :
    PowerSeries.trunc (w + 1) (p₁ * q₁) = PowerSeries.trunc (w + 1) (p₂ * q₂) := by
  have hmid : ∀ k, 1 ≤ k → k < w → PowerSeries.coeff k (p₁ * q₁) = PowerSeries.coeff k (p₂ * q₂) := by
    intro k hk1 hkw
    obtain ⟨D, hD⟩ := exists_letter_der w (w - k) (by omega) (by omega)
    have e1 := hder₁ D (w - k) (by omega) (by omega) hD
    have e2 := hder₂ D (w - k) (by omega) (by omega) hD
    rw [Nat.sub_sub_self hkw.le] at e1 e2
    exact (algebraMap (markedCapLowerField w) PhysicalCoframeField).injective (e1.trans e2.symm)
  refine Polynomial.ext fun k => ?_
  rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
  by_cases hk : k < w + 1
  · rw [if_pos hk, if_pos hk]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hp₁, hq₁, hp₂, hq₂]
    · rcases Nat.lt_or_ge k w with hkw | hkw
      · exact hmid k hk0 hkw
      · have hkw' : k = w := by omega
        subst hkw'
        rw [htop₁, htop₂]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_Ico.mp hj
        rw [hmid (k - j) (by omega) (by omega)]
  · rw [if_neg hk, if_neg hk]

end ProdMain

section ProdFinal

/-- **`hprod` for two spanning readings** (`lem:native-pair`, `k = 2`).  At a window of a mate board
cut in both readings, with the cuts of the two boards at `w + 1` and a nonzero corner in each
reading, two readings with a pole at one root have equal products of their residue series modulo
`z^{w+1}`: the product of the two series of a head is the gradient of its root, and equal roots have
equal gradients and equal homogeneity defect. -/
theorem prodCondition_of_spanning {r : ℕ} (PH : Profile (r + 1)) {a w : ℕ} (hw : 0 < w)
    (hwin : a + (w + 1) ≤ Prof.span PH + 1)
    (cH : IsCut (Prof.properPaddedInverse PH) a)
    (cH' : IsCut (Prof.properPaddedInverse PH) (a + (w + 1)))
    (cHa : IsCut (antiT (Prof.properPaddedInverse PH)) a)
    (cHa' : IsCut (antiT (Prof.properPaddedInverse PH)) (a + (w + 1)))
    (c0H : IsCut (Prof.properPaddedInverse PH) (w + 1))
    (c0Ha : IsCut (antiT (Prof.properPaddedInverse PH)) (w + 1))
    (hcorner : blk (Prof.properPaddedInverse PH) a a (w + 1) 0 (Fin.last w) ≠ 0)
    (hcorner2 : blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1) 0 (Fin.last w) ≠ 0) :
    ProdCondition PH a w := by
  classical
  intro α u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ h1 h2
  have hwm : w + 1 ≤ Prof.span PH + 1 := by omega
  have hH1 := isPaddedInverse_blk (properBoardPair PH).hL hwin cH cH'
  have hH2 := isPaddedInverse_blk (properBoardPair PH).turn.hL hwin cHa cHa'
  obtain ⟨α₁, p₁, q₁, hp₁, hq₁, hres₁, hreg₁, htop₁, hder₁⟩ :=
    spanning_head_residue_grad hw hH1 hcorner (properBoardPair PH).hL (properBoardPair PH).h0
      hwm c0H
  obtain ⟨α₂, p₂, q₂, hp₂, hq₂, hres₂, hreg₂, htop₂, hder₂⟩ :=
    spanning_head_residue_grad hw hH2 hcorner2 (properBoardPair PH).turn.hL
      (properBoardPair PH).turn.h0 hwm c0Ha
  obtain ⟨g, hg1, hg⟩ := exists_gauge_lift hw (properBoardPair PH).hL (properBoardPair PH).h0 hwm
    c0H
  obtain ⟨g', hg'1, hg'⟩ := exists_gauge_lift hw (properBoardPair PH).turn.hL
    (properBoardPair PH).turn.h0 hwm c0Ha
  let e := markedCapRawEval w
  have hU0 : PowerSeries.constantCoeff (unitU (Prof.span PH) (Prof.properPaddedInverse PH)
      jtSeries) ≠ 0 := by
    rw [unitU_const (properBoardPair PH).hL (properBoardPair PH).h0]; exact one_ne_zero
  have hU' : PowerSeries.constantCoeff (unitU (Prof.span PH)
      (antiT (Prof.properPaddedInverse PH)) jtSeries) ≠ 0 := by
    rw [unitU_const (properBoardPair PH).turn.hL (properBoardPair PH).turn.h0]; exact one_ne_zero
  let c : PowerSeries (markedCapLowerField w)[X] := (↑g⁻¹ : PowerSeries _) * (↑g'⁻¹ : PowerSeries _)
  have hmat : (powerSeriesToeplitz w c).map e =
      mulMat w (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)⁻¹ *
        mulMat w (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)⁻¹ := by
    have hg1' := (liveGauge_eq_of_coeffs hU0 g hg).2
    have hg2' := (liveGauge_eq_of_coeffs hU' g' hg').2
    rw [coe_liveGauge_inv] at hg1' hg2'
    change (powerSeriesToeplitz w ((↑g⁻¹ : PowerSeries _) * (↑g'⁻¹ : PowerSeries _))).map e = _
    rw [map_mul, Matrix.map_mul, hg1', hg2']
  have hmat2 := hmat.trans (mulMat_comm _ _)
  have hcc : ∀ β : markedCapLowerField w,
      PowerSeries.constantCoeff (PowerSeries.map (evalRingHom β) c) = 1 := by
    intro β
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [c, map_mul, const_inv_unit g hg1, const_inv_unit g' hg'1, mul_one, map_one]
  obtain ⟨hk1, hkr1⟩ := kHead_cleared c hmat hres₁ hreg₁
  obtain ⟨hk2, hkr2⟩ := kHead_cleared c hmat2 hres₂ hreg₂
  obtain ⟨hα1, t1u, t1v⟩ := match_residue hw hp₁ (by rw [map_mul, hq₁, hcc, mul_one]) hu₁ hv₁
    hk1 hkr1 h1
  obtain ⟨hα2, t2u, t2v⟩ := match_residue hw hp₂ (by rw [map_mul, hq₂, hcc, mul_one]) hu₂ hv₂
    hk2 hkr2 h2
  have hαα : α₁ = α₂ := hα1.symm.trans hα2
  subst hαα
  have hPQ := trunc_prod_eq hw hp₁ hq₁ hp₂ hq₂ htop₁ htop₂ hder₁ hder₂
  have e1 : PowerSeries.trunc (w + 1) (u₁ * v₁) = PowerSeries.trunc (w + 1)
      ((p₁ * q₁) * PowerSeries.map (evalRingHom α₁) c) := by
    rw [mul_assoc]; exact trunc_mul_congr_two t1u t1v
  have e2 : PowerSeries.trunc (w + 1) (u₂ * v₂) = PowerSeries.trunc (w + 1)
      ((p₂ * q₂) * PowerSeries.map (evalRingHom α₁) c) := by
    have := hα2
    subst this
    rw [mul_assoc]; exact trunc_mul_congr_two t2u t2v
  rw [e1, e2]
  exact trunc_mul_congr_two hPQ rfl

end ProdFinal

end SkewRestorationClock.Compensation
