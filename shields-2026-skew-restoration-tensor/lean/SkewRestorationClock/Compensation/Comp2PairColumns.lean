/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairColumns.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2HeadSupport

/-!
# `lem:native-pair`: the evaluated coframes of a spanning head equal the exterior gauges

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, proof): "By \eqref{eq:border} each occurrence \(C\) in reading \(\sigma\)
contributes the column \(U_C/U_{H^\sigma}\) times the reversed row of \(U_{C^*}/U_{H^{-\sigma}}\),
evaluated at the pole through degree \(w\).  Both series have constant one.  [...] the sum again
gives both series equal to one."

`HeadResidueNative Q`: at every pole where the cleared residue of `Q` is nonzero, that residue is
`-coframeTensor w 1 1`, the unit \(e\,e_w^{\mathsf t}\).  Here `Q = -K`, `K = M_{1/U} L M_{1/U'}`
the matrix of the head with the exterior gauges `U`, `U'` of the two readings.  `twoSided w U L`
carries `U` on both sides (`Comp2HeadTwoSided`), so `K = twoSided w U L * (M_{1/U} * M_{1/U'})`.

`pair_residue_series_eq`: for a spanning head, if `-K` has the native residue at its pole, then
`ρ(headCreation) ≡ ρ(g)` and `ρ(headTerminal) ≡ ρ(g')` modulo `z^{w+1}`: the creation column of the
head evaluated at the pole is the evaluated exterior gauge of its own reading, and its terminal row
that of the other reading.  `g`, `g'` are unit series over the polynomial ring that agree with `U`,
`U'` through degree `w`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction

/-- **The native residue at the poles of a head matrix.**  At every pole where the cleared residue
of `Q` is nonzero it is `-coframeTensor w 1 1`. -/
def HeadResidueNative (w : ℕ)
    (Q : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField) : Prop :=
  ∀ (α : markedCapLowerField w) (V : Matrix (Fin (w + 1)) (Fin (w + 1)) (markedCapLowerField w)),
    HasClearedLiveMatrix (markedCapRawEval w) α Q V → V ≠ 0 → V = -coframeTensor w 1 1

theorem const_inv_unit {R : Type*} [CommRing R] (g : (PowerSeries R)ˣ)
    (hg : PowerSeries.constantCoeff (g : PowerSeries R) = 1) :
    PowerSeries.constantCoeff (↑g⁻¹ : PowerSeries R) = 1 := by
  simpa only [map_mul, map_one, hg, mul_one] using
    congrArg (fun p : PowerSeries R => PowerSeries.constantCoeff p) (Units.inv_mul g)

theorem coe_liveGauge_inv {w : ℕ} {R K : Type*} [CommRing R] [Field K] (e : R →+* K)
    (g : (PowerSeries R)ˣ) :
    (((liveGauge w e g)⁻¹ : (Matrix (Fin (w + 1)) (Fin (w + 1)) K)ˣ) :
        Matrix (Fin (w + 1)) (Fin (w + 1)) K) =
      (powerSeriesToeplitz w (↑g⁻¹ : PowerSeries R)).map e := by
  simp [liveGauge, Units.coe_map_inv]

/-- **The evaluated coframes of a spanning head equal the evaluated exterior gauges.**  The
hypotheses are those of `spanning_head_residue_series`, a second gauge `U'` (that of the other
reading) with a unit lift `g'` agreeing with it through degree `w`, and `HeadResidueNative` for
`-K`.  Then the creation column evaluated at the pole equals the evaluated gauge `g` of the head's
own reading through degree `w`, and the terminal row evaluated at the pole equals the evaluated
gauge `g'` of the other reading. -/
theorem pair_residue_series_eq {w : ℕ} (hw : 0 < w) {J : Type*} [Fintype J] [DecidableEq J]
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
    (hK : HeadResidueNative w
      (-(twoSided w (unitU m Lb jtSeries) Lwin *
        (mulMat w (unitU m Lb jtSeries)⁻¹ * mulMat w U'⁻¹)))) :
    ∃ (α : markedCapLowerField w) (B : Matrix J J (markedCapLowerField w))
      (g : (PowerSeries (markedCapLowerField w)[X])ˣ),
      (∀ n ≤ w, markedCapRawEval w (PowerSeries.coeff n (g : PowerSeries _)) =
        PowerSeries.coeff n (unitU m Lb jtSeries)) ∧
      (Shields.toeplitzLower (lowerLetters w) (w + 1)).submatrix (rows ∘ Sum.inl)
        (cols ∘ Sum.inl) * B = 1 ∧
      α = liveSchurRoot (lowerLetters w) rows cols B ∧
      PowerSeries.trunc (w + 1) (PowerSeries.map (evalRingHom α)
        (headCreation (lowerLetters w) rows cols B)) =
        PowerSeries.trunc (w + 1) (PowerSeries.map (evalRingHom α)
          (g : PowerSeries (markedCapLowerField w)[X])) ∧
      PowerSeries.trunc (w + 1) (PowerSeries.map (evalRingHom α)
        (headTerminal (lowerLetters w) rows cols B)) =
        PowerSeries.trunc (w + 1) (PowerSeries.map (evalRingHom α)
          (g' : PowerSeries (markedCapLowerField w)[X])) := by
  classical
  obtain ⟨α, B, g, hgag, hg1, hAB, hα, hres, hu, hv⟩ :=
    spanning_head_residue_series hw rows cols hr hc hL hrows hcols hproper hLb h0 hwm hcut
  refine ⟨α, B, g, hgag, hAB, hα, ?_⟩
  let e := markedCapRawEval w
  let ρ := evalRingHom α
  let U := unitU m Lb jtSeries
  have hU0 : PowerSeries.constantCoeff U ≠ 0 := by
    rw [unitU_const hLb h0]; exact one_ne_zero
  set cr := headCreation (lowerLetters w) rows cols B with hcr
  set ct := headTerminal (lowerLetters w) rows cols B with hct
  let c : PowerSeries (markedCapLowerField w)[X] := (↑g⁻¹ : PowerSeries _) * (↑g'⁻¹ : PowerSeries _)
  have h1 := cleared_tensor_mul_right e α hres c
  have hmat : (powerSeriesToeplitz w c).map e = mulMat w U⁻¹ * mulMat w U'⁻¹ := by
    have hg1' := (liveGauge_eq_of_coeffs hU0 g hgag).2
    have hg2' := (liveGauge_eq_of_coeffs hU' g' hg').2
    rw [coe_liveGauge_inv] at hg1' hg2'
    change (powerSeriesToeplitz w ((↑g⁻¹ : PowerSeries _) * (↑g'⁻¹ : PowerSeries _))).map e = _
    rw [map_mul, Matrix.map_mul, hg1', hg2']
  rw [hmat, Matrix.neg_mul] at h1
  have hcc : PowerSeries.constantCoeff (PowerSeries.map ρ c) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [c, map_mul, const_inv_unit g hg1, const_inv_unit g' hg'1, mul_one, map_one]
  have hv' : PowerSeries.constantCoeff
      (PowerSeries.map ρ (ct * (g : PowerSeries _)) * PowerSeries.map ρ c) = 1 := by
    rw [map_mul, hv, hcc, mul_one]
  have hne : -coframeTensor w (PowerSeries.map ρ ((↑g⁻¹ : PowerSeries _) * cr))
      (PowerSeries.map ρ (ct * (g : PowerSeries _)) * PowerSeries.map ρ c) ≠ 0 :=
    neg_ne_zero.mpr (coframeTensor_ne_zero hu hv')
  have hV := hK α _ h1 hne
  have hT := neg_inj.mp hV
  obtain ⟨ha, hb⟩ := trunc_factors_of_normalized_coframe_tensor_eq w hu hv' (by simp) (by simp)
    hT
  -- the column
  constructor
  · have hGG : (PowerSeries.map ρ (↑g⁻¹ : PowerSeries _)) * PowerSeries.map ρ (g : PowerSeries _)
        = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    rw [map_mul] at ha
    exact (trunc_eq_of_inv_mul (w + 1) hGG ha).symm
  · have hGG : (PowerSeries.map ρ (↑g'⁻¹ : PowerSeries _)) * PowerSeries.map ρ
        (g' : PowerSeries _) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have e1 : PowerSeries.map ρ (ct * (g : PowerSeries _)) * PowerSeries.map ρ c =
        PowerSeries.map ρ (↑g'⁻¹ : PowerSeries _) * PowerSeries.map ρ ct := by
      simp only [c, map_mul]
      have : PowerSeries.map ρ (↑g⁻¹ : PowerSeries _) *
          PowerSeries.map ρ (g : PowerSeries _) = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      calc _ = (PowerSeries.map ρ (↑g⁻¹ : PowerSeries _) * PowerSeries.map ρ (g : PowerSeries _)) *
            (PowerSeries.map ρ ct * PowerSeries.map ρ (↑g'⁻¹ : PowerSeries _)) := by ring
        _ = _ := by rw [this]; ring
    rw [e1] at hb
    exact (trunc_eq_of_inv_mul (w + 1) hGG hb).symm

end SkewRestorationClock.Compensation
