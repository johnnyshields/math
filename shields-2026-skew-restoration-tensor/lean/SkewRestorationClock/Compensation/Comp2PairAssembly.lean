/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairAssembly.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairFirstRow

/-!
# `lem:native-pair`: the native residue of a mate head from the native sum

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, proof): "For \(k=1,2\) actual occurrences at this pole the residue sum is thus
\(k e e_w^{\mathsf t}\) [...].  For \(k=1\) the last column and first row of \(e e_w^{\mathsf t}\)
therefore give the two series separately, both equal to one.  For \(k=2\) the tensor argument of
`lem:span-head` makes one factor common to the two occurrences.  The products of the two series
agree [...].  Hence the other factor is common too, and the sum again gives both series equal to
one."

* `NoPole`, `UnitPole`: a matrix with no pole, or with exactly one pole whose cleared residue is a
  residue tensor of series of constant coefficient one.
* `headResidueNative_of_native_sum`: if the paired sum of two heads equals the sum of two heads
  with the native residue, the first has a unit pole, the other three have at most a unit pole,
  and two occurrences at one pole have equal products of series, then the first head has the
  native residue.
* `spanning_head_native`: a spanning head with the native residue of `-K` and the cap-table
  identification has the flags of a neutral choice (`pair_head_native` with the flag embeddings
  and the four coframe nonvanishing statements supplied).

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction
  SkewRestorationClock.Ribbon

section Poles

variable {w : ℕ}

/-- **A matrix with no pole at any root.** -/
def NoPole (w : ℕ) (Q : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField) : Prop :=
  ∀ α : markedCapLowerField w, HasClearedLiveMatrix (markedCapRawEval w) α Q 0

/-- **A matrix with exactly one pole, with a unit residue tensor.** -/
def UnitPole (w : ℕ) (Q : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField) : Prop :=
  ∃ α₀ : markedCapLowerField w,
    (∃ u v : PowerSeries (markedCapLowerField w),
      PowerSeries.constantCoeff u = 1 ∧ PowerSeries.constantCoeff v = 1 ∧
      HasClearedLiveMatrix (markedCapRawEval w) α₀ Q (-coframeTensor w u v)) ∧
    ∀ α : markedCapLowerField w, α ≠ α₀ → HasClearedLiveMatrix (markedCapRawEval w) α Q 0

/-- At every root a matrix with no pole or one unit pole has a cleared residue, zero or a unit
residue tensor. -/
theorem residue_at {Q : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    (h : NoPole w Q ∨ UnitPole w Q) (α : markedCapLowerField w) :
    ∃ W, HasClearedLiveMatrix (markedCapRawEval w) α Q W ∧
      (W = 0 ∨ ∃ u v : PowerSeries (markedCapLowerField w),
        PowerSeries.constantCoeff u = 1 ∧ PowerSeries.constantCoeff v = 1 ∧
        W = -coframeTensor w u v) := by
  rcases h with h | ⟨α₀, ⟨u, v, hu, hv, hres⟩, hreg⟩
  · exact ⟨0, h α, Or.inl rfl⟩
  · by_cases hα : α = α₀
    · subst hα
      exact ⟨_, hres, Or.inr ⟨u, v, hu, hv, rfl⟩⟩
    · exact ⟨0, hreg α hα, Or.inl rfl⟩

theorem coframeTensor_corner' {u v : PowerSeries (markedCapLowerField w)}
    (hu : PowerSeries.constantCoeff u = 1) (hv : PowerSeries.constantCoeff v = 1) :
    coframeTensor w u v 0 (Fin.last w) = 1 := by
  rw [coframeTensor_corner, hu, hv, mul_one]

/-- **The native residue of a head from the native residue of the paired sum.**  `Q₁`, `Q₂` are the
matrices `-K` of the two readings of the mate at a window, `F₁`, `F₂` those of the source, each of
the source with the native residue.  If the first reading is spanning (it has a unit pole) and the
sums agree, the first reading has the native residue; when both readings of the mate have the
same pole, `hprod` is the equality of the products of their two series. -/
theorem headResidueNative_of_native_sum (hw : 0 < w)
    {Q₁ Q₂ F₁ F₂ : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    (hsum : Q₁ + Q₂ = F₁ + F₂) (h₁ : UnitPole w Q₁) (h₂ : NoPole w Q₂ ∨ UnitPole w Q₂)
    (hf₁ : NoPole w F₁ ∨ UnitPole w F₁) (hf₂ : NoPole w F₂ ∨ UnitPole w F₂)
    (hN₁ : HeadResidueNative w F₁) (hN₂ : HeadResidueNative w F₂)
    (hprod : ∀ (α : markedCapLowerField w) (u₁ v₁ u₂ v₂ : PowerSeries (markedCapLowerField w)),
      PowerSeries.constantCoeff u₁ = 1 → PowerSeries.constantCoeff v₁ = 1 →
      PowerSeries.constantCoeff u₂ = 1 → PowerSeries.constantCoeff v₂ = 1 →
      HasClearedLiveMatrix (markedCapRawEval w) α Q₁ (-coframeTensor w u₁ v₁) →
      HasClearedLiveMatrix (markedCapRawEval w) α Q₂ (-coframeTensor w u₂ v₂) →
      PowerSeries.trunc (w + 1) (u₁ * v₁) = PowerSeries.trunc (w + 1) (u₂ * v₂)) :
    HeadResidueNative w Q₁ := by
  classical
  intro α V hV hVne
  have he : Function.Injective (markedCapRawEval w) := marked_cap_raw_eval_injective hw
  obtain ⟨α₀, ⟨u₁, v₁, hu₁, hv₁, hres₁⟩, hreg₁⟩ := h₁
  have hα : α = α₀ := by
    by_contra hne
    exact hVne (cleared_live_matrix_unique _ he α hV (hreg₁ α hne))
  subst hα
  have hVeq : V = -coframeTensor w u₁ v₁ := cleared_live_matrix_unique _ he α hV hres₁
  obtain ⟨W₂, hW₂, hW₂c⟩ := residue_at h₂ α
  obtain ⟨f₁, hf₁r, hf₁c⟩ := residue_at hf₁ α
  obtain ⟨f₂, hf₂r, hf₂c⟩ := residue_at hf₂ α
  have hspec := paired_live_matrix_specialize (markedCapRawEval w) he α hV hW₂ hf₁r hf₂r hsum
  have hnat : ∀ {F : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
      {f : Matrix (Fin (w + 1)) (Fin (w + 1)) (markedCapLowerField w)},
      HeadResidueNative w F → HasClearedLiveMatrix (markedCapRawEval w) α F f →
      f = 0 ∨ f = -coframeTensor w 1 1 := by
    intro F f hN hr
    by_cases hf0 : f = 0
    · exact Or.inl hf0
    · exact Or.inr (hN α f hr hf0)
  have hE : coframeTensor w (1 : PowerSeries (markedCapLowerField w)) 1 0 (Fin.last w) = 1 :=
    coframeTensor_corner' (map_one _) (map_one _)
  have hV0 : V 0 (Fin.last w) = -1 := by
    rw [hVeq, Matrix.neg_apply, coframeTensor_corner' hu₁ hv₁]
  have hcorner := congrArg (fun M : Matrix (Fin (w + 1)) (Fin (w + 1)) (markedCapLowerField w) =>
    M 0 (Fin.last w)) hspec
  simp only [Matrix.add_apply] at hcorner
  have h2 : (2 : markedCapLowerField w) ≠ 0 := two_ne_zero
  have hneg1 : (-1 : markedCapLowerField w) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rcases hW₂c with rfl | ⟨u₂, v₂, hu₂, hv₂, rfl⟩
  · -- one occurrence
    rcases hnat hN₁ hf₁r with rfl | rfl <;> rcases hnat hN₂ hf₂r with rfl | rfl
    · exact (hVne (by simpa using hspec)).elim
    · simpa using hspec
    · simpa using hspec
    · exfalso
      simp only [Matrix.neg_apply, Matrix.zero_apply, hV0, hE] at hcorner
      exact hneg1 (by linear_combination (-1 : markedCapLowerField w) * hcorner)
  · -- two occurrences
    have hW0 : (-coframeTensor w u₂ v₂) 0 (Fin.last w) = -1 := by
      rw [Matrix.neg_apply, coframeTensor_corner' hu₂ hv₂]
    rcases hnat hN₁ hf₁r with rfl | rfl <;> rcases hnat hN₂ hf₂r with rfl | rfl
    · exfalso
      have hc := hcorner
      rw [hV0, hW0, Matrix.zero_apply] at hc
      exact h2 (by linear_combination (-1 : markedCapLowerField w) * hc)
    · exfalso
      have hc := hcorner
      rw [hV0, hW0, Matrix.zero_apply, Matrix.neg_apply, hE] at hc
      exact one_ne_zero (by linear_combination (-1 : markedCapLowerField w) * hc)
    · exfalso
      have hc := hcorner
      rw [hV0, hW0, Matrix.zero_apply, Matrix.neg_apply, hE] at hc
      exact one_ne_zero (by linear_combination (-1 : markedCapLowerField w) * hc)
    · have hT : coframeTensor w u₁ v₁ + coframeTensor w u₂ v₂ =
          2 • coframeTensor w (1 : PowerSeries (markedCapLowerField w)) 1 := by
        rw [hVeq] at hspec
        calc coframeTensor w u₁ v₁ + coframeTensor w u₂ v₂
            = -((-coframeTensor w u₁ v₁) + (-coframeTensor w u₂ v₂)) := by abel
          _ = -((-coframeTensor w (1 : PowerSeries (markedCapLowerField w)) 1) +
              (-coframeTensor w (1 : PowerSeries (markedCapLowerField w)) 1)) := by rw [hspec]
          _ = _ := by rw [two_nsmul]; abel
      obtain ⟨⟨ha, hb⟩, -⟩ := residue_factors_two w hu₁ hu₂ hv₁ hv₂ h2 hT
        (hprod α u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ hres₁ hW₂)
      rw [hVeq, coframeTensor_congr_trunc ha hb]

end Poles

section KForm

variable {w : ℕ}

/-- **The `K` matrix of a spanning head has one unit pole.**  The right factor
`M_{1/U} M_{1/U'}` is the image of a series over the polynomial ring (the two gauge lifts), so it
carries the residue tensor `coframeTensor w u v` of the two-sided matrix to
`coframeTensor w u (v ρ(c))`, with `ρ(c)` of constant coefficient one. -/
theorem unitPole_K (hw : 0 < w)
    {Lwin : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    {Cset Iset : Finset (Fin (w + 1))}
    (hL : IsPaddedInverse (mulMat w jtSeries) Lwin Cset Iset) (hcorner : Lwin 0 (Fin.last w) ≠ 0)
    {m : ℕ} {Lb : Matrix (Fin (m + 1)) (Fin (m + 1)) PhysicalCoframeField}
    {C I : Finset (Fin (m + 1))} (hLb : IsPaddedInverse (mulMat m jtSeries) Lb C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) (hwm : w + 1 ≤ m + 1) (hcut : IsCut Lb (w + 1))
    {m' : ℕ} {Lb' : Matrix (Fin (m' + 1)) (Fin (m' + 1)) PhysicalCoframeField}
    {C' I' : Finset (Fin (m' + 1))} (hLb' : IsPaddedInverse (mulMat m' jtSeries) Lb' C' I')
    (h0' : (0 : Fin (m' + 1)) ∉ C') (hwm' : w + 1 ≤ m' + 1) (hcut' : IsCut Lb' (w + 1)) :
    UnitPole w (-(twoSided w (unitU m Lb jtSeries) Lwin *
      (mulMat w (unitU m Lb jtSeries)⁻¹ * mulMat w (unitU m' Lb' jtSeries)⁻¹))) := by
  classical
  obtain ⟨α₀, u, v, hu, hv, hres, hreg⟩ :=
    spanning_head_residue_regular_of_corner hw hL hcorner hLb h0 hwm hcut
  obtain ⟨g, hg1, hg⟩ := exists_gauge_lift hw hLb h0 hwm hcut
  obtain ⟨g', hg'1, hg'⟩ := exists_gauge_lift hw hLb' h0' hwm' hcut'
  let e := markedCapRawEval w
  have hU0 : PowerSeries.constantCoeff (unitU m Lb jtSeries) ≠ 0 := by
    rw [unitU_const hLb h0]; exact one_ne_zero
  have hU' : PowerSeries.constantCoeff (unitU m' Lb' jtSeries) ≠ 0 := by
    rw [unitU_const hLb' h0']; exact one_ne_zero
  let c : PowerSeries (markedCapLowerField w)[X] := (↑g⁻¹ : PowerSeries _) * (↑g'⁻¹ : PowerSeries _)
  have hmat : (powerSeriesToeplitz w c).map e =
      mulMat w (unitU m Lb jtSeries)⁻¹ * mulMat w (unitU m' Lb' jtSeries)⁻¹ := by
    have hg1' := (liveGauge_eq_of_coeffs hU0 g hg).2
    have hg2' := (liveGauge_eq_of_coeffs hU' g' hg').2
    rw [coe_liveGauge_inv] at hg1' hg2'
    change (powerSeriesToeplitz w ((↑g⁻¹ : PowerSeries _) * (↑g'⁻¹ : PowerSeries _))).map e = _
    rw [map_mul, Matrix.map_mul, hg1', hg2']
  refine ⟨α₀, ⟨u, v * PowerSeries.map (evalRingHom α₀) c, hu, ?_, ?_⟩, fun α hα => ?_⟩
  · have hcc : PowerSeries.constantCoeff (PowerSeries.map (evalRingHom α₀) c) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp only [c, map_mul, const_inv_unit g hg1, const_inv_unit g' hg'1, mul_one, map_one]
    rw [map_mul, hv, hcc, mul_one]
  · have := cleared_tensor_mul_right e α₀ hres c
    rwa [hmat, Matrix.neg_mul] at this
  · have h1 := hasClearedLiveMatrix_mul_right e α (hreg α hα) (powerSeriesToeplitz w c)
    rw [hmat, Matrix.neg_mul, zero_mul] at h1
    exact h1

/-- **A head that is spanning or omits a corner seat has at most one unit pole in `K`.** -/
theorem pole_dichotomy_K (hw : 0 < w)
    {Lwin : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    {Cset Iset : Finset (Fin (w + 1))}
    (hL : IsPaddedInverse (mulMat w jtSeries) Lwin Cset Iset)
    (hfl : Lwin 0 (Fin.last w) ≠ 0 ∨ (0 : Fin (w + 1)) ∉ Cset ∨ Fin.last w ∉ Iset)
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
  by_cases hc : Lwin 0 (Fin.last w) ≠ 0
  · exact Or.inr (unitPole_K hw hL hc hLb h0 hwm hcut hLb' h0' hwm' hcut')
  · refine Or.inl fun α => ?_
    rcases hfl with h | h
    · exact absurd h hc
    · exact nonspanning_K_residue_zero hw hL h hLb h0 hwm hcut hLb' h0' hwm' hcut' α

end KForm

section Neutral

variable {w : ℕ}

/-- **A spanning head with the native residue is a neutral choice** (`lem:native-pair`, first
sentence, for the spanning member).  The flag embeddings of the head, the invertibility of its
proper block and the four coframe nonvanishing statements are supplied by the nonzero corner;
the remaining hypotheses are those of `pair_head_native`: the native residue of `-K`, the
unselected column `0` of the two boards, and the cap-table identification of their first
windows. -/
theorem spanning_head_native (hw : 0 < w)
    {Lwin : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    {Cset Iset : Finset (Fin (w + 1))}
    (hL : IsPaddedInverse (mulMat w jtSeries) Lwin Cset Iset) (hcorner : Lwin 0 (Fin.last w) ≠ 0)
    {m : ℕ} {Lb : Matrix (Fin (m + 1)) (Fin (m + 1)) PhysicalCoframeField}
    {C I : Finset (Fin (m + 1))} (hLb : IsPaddedInverse (mulMat m jtSeries) Lb C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) (hwm : w + 1 ≤ m + 1) (hcut : IsCut Lb (w + 1))
    {m' : ℕ} {Lb' : Matrix (Fin (m' + 1)) (Fin (m' + 1)) PhysicalCoframeField}
    {C' I' : Finset (Fin (m' + 1))} (hLb' : IsPaddedInverse (mulMat m' jtSeries) Lb' C' I')
    (h0' : (0 : Fin (m' + 1)) ∉ C') (hwm' : w + 1 ≤ m' + 1) (hcut' : IsCut Lb' (w + 1))
    (hK : HeadResidueNative w
      (-(twoSided w (unitU m Lb jtSeries) Lwin *
        (mulMat w (unitU m Lb jtSeries)⁻¹ * mulMat w (unitU m' Lb' jtSeries)⁻¹))))
    {CA IA CJ IJ : Finset (Fin (w + 1))}
    (hCA : ∀ k : Fin (w + 1), k ∈ CA ↔ (⟨k, by omega⟩ : Fin (m + 1)) ∈ C)
    (hIA : ∀ k : Fin (w + 1), k ∈ IA ↔ (⟨k, by omega⟩ : Fin (m + 1)) ∈ I)
    (hCJ : ∀ k : Fin (w + 1), k ∈ CJ ↔ (⟨k, by omega⟩ : Fin (m' + 1)) ∈ C')
    (hIJ : ∀ k : Fin (w + 1), k ∈ IJ ↔ (⟨k, by omega⟩ : Fin (m' + 1)) ∈ I')
    {cs : SkewGluing.AttachCase} {s t : ℕ} {R Cb : Finset ℕ} (hbase : IsBase cs s t R Cb)
    (hbal : R.card = Cb.card)
    (hI : slotHead cs s t R Cb 0 1 = (IA.image Fin.val, insert 0 (CA.image Fin.val)))
    (hT : slotHead cs s t R Cb 1 0 =
      turnFlags w (IJ.image Fin.val, insert 0 (CJ.image Fin.val))) :
    ∃ e : ℤ, (e = 0 ∨ e = 1) ∧
      (Iset.image Fin.val, Cset.image Fin.val) = slotHead cs s t R Cb e e ∧
      ∀ (Ln : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
        (Cn In : Finset (Fin (w + 1))),
        IsPaddedInverse (mulMat w jtSeries) Ln Cn In →
        In.image Fin.val = (slotHead cs s t R Cb e e).1 →
        Cn.image Fin.val = (slotHead cs s t R Cb e e).2 →
        Lwin = Ln ∧ ∀ a : PhysicalCoframeField⟦X⟧,
          gaugedHead jtSeries a Lwin = gaugedHead jtSeries a Ln := by
  obtain ⟨r, rows, cols, hr, hc, hIr, hCc, hproper, hnz⟩ := head_flags_nonvanishing hw hL hcorner
  subst hIr hCc
  exact pair_head_native hw rows cols hr hc hL hproper hLb h0 hwm hcut hLb' h0' hwm' hcut' hK
    hnz.1 hnz.2.1 hnz.2.2.1 hnz.2.2.2 hCA hIA hCJ hIJ hbase hbal hI hT

end Neutral

end SkewRestorationClock.Compensation
