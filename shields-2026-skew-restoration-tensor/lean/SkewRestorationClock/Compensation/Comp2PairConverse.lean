/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairConverse.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairNative
import SkewRestorationClock.Compensation.Comp2SpanningDistinct

/-!
# `lem:native-pair`: the native residue is equivalent to the evaluated-coframe equalities

`pair_residue_series_eq` derives the equalities `ρ(headCreation) ≡ ρ(g)`, `ρ(headTerminal) ≡ ρ(g')`
from `HeadResidueNative`.  `headResidueNative_of_series_eq` is the converse: if the two equalities
hold at the pole of the head, then `-K` has the native residue `-coframeTensor w 1 1` at its pole
and no other nonzero residue (`spanning_head_residue_regular`), that is `HeadResidueNative`.

So `HeadResidueNative` is exactly the statement that the creation column and terminal row of the
head, evaluated at its pole, equal the evaluated exterior gauges of the two readings through
degree `w`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction

theorem trunc_mul_congr {R : Type*} [CommRing R] (n : ℕ) (F : PowerSeries R) {a b : PowerSeries R}
    (h : PowerSeries.trunc n a = PowerSeries.trunc n b) :
    PowerSeries.trunc n (F * a) = PowerSeries.trunc n (F * b) := by
  rw [← PowerSeries.trunc_mul_trunc, h, PowerSeries.trunc_mul_trunc]

theorem coframeTensor_congr_trunc {R : Type*} [CommRing R] {w : ℕ} {a a' b b' : PowerSeries R}
    (ha : PowerSeries.trunc (w + 1) a = PowerSeries.trunc (w + 1) a')
    (hb : PowerSeries.trunc (w + 1) b = PowerSeries.trunc (w + 1) b') :
    coframeTensor w a b = coframeTensor w a' b' := by
  ext i j
  have h1 := congrArg (fun p : Polynomial R => p.coeff i.val) ha
  have h2 := congrArg (fun p : Polynomial R => p.coeff j.rev.val) hb
  simp only [PowerSeries.coeff_trunc, ite_eq_left i.isLt, ite_eq_left j.rev.isLt] at h1 h2
  simp only [coframeTensor, Matrix.vecMulVec_apply, coframeRow, coframeColumn, h1, h2]

/-- **The native residue from the evaluated-coframe equalities.**  The hypotheses are those of
`pair_residue_series_eq` without `hK`; `hEq` says that for the actual proper inverse `B` and unit
lift `g` of the gauge, the creation column and terminal row evaluated at the pole of the head equal
the evaluated gauges `g`, `g'` through degree `w`. -/
theorem headResidueNative_of_series_eq {w : ℕ} (hw : 0 < w) {J : Type*} [Fintype J]
    [DecidableEq J]
    (rows cols : (J ⊕ Unit) ↪ Fin (w + 1)) (hr : rows (Sum.inr ()) = Fin.last w)
    (hc : cols (Sum.inr ()) = 0)
    {Lwin : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    {Cset Iset : Finset (Fin (w + 1))}
    (hL : IsPaddedInverse (mulMat w jtSeries) Lwin Cset Iset)
    (hrows : Iset = Finset.univ.map rows) (hcols : Cset = Finset.univ.map cols)
    (hproper : ((mulMat w jtSeries).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl)).det ≠ 0)
    {m : ℕ} {Lb : Matrix (Fin (m + 1)) (Fin (m + 1)) PhysicalCoframeField}
    {C I : Finset (Fin (m + 1))} (hLb : IsPaddedInverse (mulMat m jtSeries) Lb C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) (hwm : w + 1 ≤ m + 1) (hcut : IsCut Lb (w + 1))
    {U' : PhysicalCoframeField⟦X⟧} (hU' : PowerSeries.constantCoeff U' ≠ 0)
    (g' : (PowerSeries (markedCapLowerField w)[X])ˣ)
    (hg'1 : PowerSeries.constantCoeff (g' : PowerSeries (markedCapLowerField w)[X]) = 1)
    (hg' : ∀ n ≤ w, markedCapRawEval w (PowerSeries.coeff n (g' : PowerSeries _)) =
      PowerSeries.coeff n U')
    (hEq : ∀ (B : Matrix J J (markedCapLowerField w))
      (g : (PowerSeries (markedCapLowerField w)[X])ˣ),
      (∀ n ≤ w, markedCapRawEval w (PowerSeries.coeff n (g : PowerSeries _)) =
        PowerSeries.coeff n (unitU m Lb jtSeries)) →
      (Shields.toeplitzLower (lowerLetters w) (w + 1)).submatrix (rows ∘ Sum.inl)
        (cols ∘ Sum.inl) * B = 1 →
      PowerSeries.trunc (w + 1) (PowerSeries.map
        (evalRingHom (liveSchurRoot (lowerLetters w) rows cols B))
        (headCreation (lowerLetters w) rows cols B)) =
        PowerSeries.trunc (w + 1) (PowerSeries.map
          (evalRingHom (liveSchurRoot (lowerLetters w) rows cols B))
          (g : PowerSeries (markedCapLowerField w)[X])) ∧
      PowerSeries.trunc (w + 1) (PowerSeries.map
        (evalRingHom (liveSchurRoot (lowerLetters w) rows cols B))
        (headTerminal (lowerLetters w) rows cols B)) =
        PowerSeries.trunc (w + 1) (PowerSeries.map
          (evalRingHom (liveSchurRoot (lowerLetters w) rows cols B))
          (g' : PowerSeries (markedCapLowerField w)[X]))) :
    HeadResidueNative w
      (-(twoSided w (unitU m Lb jtSeries) Lwin *
        (mulMat w (unitU m Lb jtSeries)⁻¹ * mulMat w U'⁻¹))) := by
  classical
  intro α V hV hVne
  have he : Function.Injective (markedCapRawEval w) := marked_cap_raw_eval_injective hw
  obtain ⟨α1, B, g, hgag, hg1, hAB, hα1, hres, hu, hv⟩ :=
    spanning_head_residue_series hw rows cols hr hc hL hrows hcols hproper hLb h0 hwm hcut
  obtain ⟨α0, u0, v0, hu0, hv0, hres0, hreg⟩ :=
    spanning_head_residue_regular hw rows cols hr hc hL hrows hcols hproper hLb h0 hwm hcut
  subst hα1
  obtain ⟨hc1, hc2⟩ := hEq B g hgag hAB
  let e := markedCapRawEval w
  let ρ := evalRingHom (liveSchurRoot (lowerLetters w) rows cols B)
  let U := unitU m Lb jtSeries
  have hU0 : PowerSeries.constantCoeff U ≠ 0 := by
    rw [unitU_const hLb h0]; exact one_ne_zero
  let c : PowerSeries (markedCapLowerField w)[X] := (↑g⁻¹ : PowerSeries _) * (↑g'⁻¹ : PowerSeries _)
  have hmat : (powerSeriesToeplitz w c).map e = mulMat w U⁻¹ * mulMat w U'⁻¹ := by
    have hg1' := (liveGauge_eq_of_coeffs hU0 g hgag).2
    have hg2' := (liveGauge_eq_of_coeffs hU' g' hg').2
    rw [coe_liveGauge_inv] at hg1' hg2'
    change (powerSeriesToeplitz w ((↑g⁻¹ : PowerSeries _) * (↑g'⁻¹ : PowerSeries _))).map e = _
    rw [map_mul, Matrix.map_mul, hg1', hg2']
  have hGG : PowerSeries.map ρ (↑g⁻¹ : PowerSeries _) *
      PowerSeries.map ρ (g : PowerSeries _) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have hGG' : PowerSeries.map ρ (↑g'⁻¹ : PowerSeries _) *
      PowerSeries.map ρ (g' : PowerSeries _) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  -- the K residue at the pole of the head is the native one
  have hKres := cleared_tensor_mul_right e _ hres c
  rw [hmat, Matrix.neg_mul] at hKres
  have hcc : PowerSeries.constantCoeff (PowerSeries.map ρ c) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [c, map_mul, const_inv_unit g hg1, const_inv_unit g' hg'1, mul_one, map_one]
  have hnat : coframeTensor w (PowerSeries.map ρ ((↑g⁻¹ : PowerSeries _) *
      headCreation (lowerLetters w) rows cols B))
      (PowerSeries.map ρ (headTerminal (lowerLetters w) rows cols B * (g : PowerSeries _)) *
        PowerSeries.map ρ c) = coframeTensor w 1 1 := by
    apply coframeTensor_congr_trunc
    · rw [map_mul]
      have := trunc_mul_congr (w + 1) (PowerSeries.map ρ (↑g⁻¹ : PowerSeries _)) hc1
      rw [this, hGG]
    · have e1 : PowerSeries.map ρ (headTerminal (lowerLetters w) rows cols B *
          (g : PowerSeries _)) * PowerSeries.map ρ c =
          PowerSeries.map ρ (↑g'⁻¹ : PowerSeries _) *
            PowerSeries.map ρ (headTerminal (lowerLetters w) rows cols B) := by
        simp only [c, map_mul]
        calc _ = (PowerSeries.map ρ (↑g⁻¹ : PowerSeries _) *
              PowerSeries.map ρ (g : PowerSeries _)) *
              (PowerSeries.map ρ (headTerminal (lowerLetters w) rows cols B) *
                PowerSeries.map ρ (↑g'⁻¹ : PowerSeries _)) := by ring
          _ = _ := by rw [hGG]; ring
      rw [e1, trunc_mul_congr (w + 1) _ hc2, hGG']
  rw [hnat] at hKres
  -- the pole of the head is the unique pole
  have hα : liveSchurRoot (lowerLetters w) rows cols B = α0 := by
    by_contra hne
    have h0' := hreg _ hne
    have := cleared_live_matrix_unique e he _ hres h0'
    exact coframeTensor_ne_zero hu hv (neg_eq_zero.mp this)
  by_cases hαeq : α = liveSchurRoot (lowerLetters w) rows cols B
  · subst hαeq
    exact cleared_live_matrix_unique e he _ hV hKres
  · exfalso
    have h0' := hreg α (by rw [← hα]; exact hαeq)
    have h1 := hasClearedLiveMatrix_mul_right e α h0' (powerSeriesToeplitz w c)
    rw [hmat, Matrix.neg_mul, zero_mul] at h1
    exact hVne (cleared_live_matrix_unique e he α hV h1)

end SkewRestorationClock.Compensation
