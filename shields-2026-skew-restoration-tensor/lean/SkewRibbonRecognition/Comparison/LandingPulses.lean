-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingPulses.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingPulses.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingPulses.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.KeyedWaves
import SkewRibbonRecognition.Cofaces.ReturnedAlphabet
import SkewRibbonRecognition.Comparison.ActualSupport
import SkewRibbonRecognition.Endpoints.BitsBetas

/-!
# The pulses of the actual landing chart

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart`, and the pulses in the proof of
`ph:finite-block`): "a numerator pulse of cutoff `a` meets row `(k - a) r + i - δ`".

On the rational coordinate field of the landing chart `(landingP, landingG)`, the partial
derivation along a numerator wave `α_{a,i}` moves exactly the coefficient of `z^{(M-a) r + i}` of
the numerator and no coefficient of the denominator, and the partial derivation along an outside
numerator coordinate `P'_i` moves exactly the coefficient of `z^i` of the numerator.  These are
the pulse premises `hP`, `hG`, `hP₀` of `actual_keyed_one_wave` and `actual_keyed_two_wave`.

* `landingWaveDer_P`, `landingWaveDer_G`: the numerator wave pulse.
* `landingOutDer_P`, `landingOutDer_G`: the outside numerator pulse.
* `coeff_zero_landingBaseG`: the denominator, normalized at `G'_t = 1`, has constant term `1` when
  `t = 0` and the coordinate `G'_0` otherwise; either way it is nonzero, so the power-series
  inverses `landingGinv`, `landingBaseGinv` invert `landingG`, `landingBaseG`.
* The same pulses on the wave-free chart `(landingBaseP, landingBaseG)`.
* `chartAlphabet_eq_alphabet`: the chart alphabet is the alphabet of `P G⁻¹`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial SkewGluing

variable (L : LandingData)

/-- The derivative of a coordinate: `∂_c x_{c'} = [c = c']`. -/
theorem partialField_landingX (c c' : LandingCoords L) :
    partialField c (landingX L c') = if c = c' then 1 else 0 := by
  classical
  unfold landingX
  convert partialField_coordElt c c'

/-- The coefficient of a sum of coordinate monomials. -/
theorem coeff_sum_C_mul_X_pow {ι : Type*} (S : Finset ι) (f : ι → CoordField (LandingCoords L))
    (e : ι → ℕ) (n : ℕ) :
    (∑ j ∈ S, C (f j) * X ^ e j).coeff n = ∑ j ∈ S, if n = e j then f j else 0 := by
  rw [finset_sum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_C_mul_X_pow]

theorem landingWaves_eq {ιO : Type} [Fintype ιO] (pos : ιO → ℤ)
    (emb : ιO → OutsideP L.μ.E L.μ.width ⊕ OutsideG L.μ.E L.μ.width) :
    landingWaves L pos emb = ∑ q ∈ (Finset.univ.filter fun a : Fin L.M => 1 ≤ a.val) ×ˢ
      (Finset.univ : Finset ιO), C (landingX L (.inr (.inl (q.1, emb q.2)))) *
        X ^ ((L.M - q.1.val) * L.μ.period.toNat + (pos q.2).toNat) := by
  unfold landingWaves
  rw [Finset.sum_product, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

/-- The derivative of a coefficient of a sum of coordinate monomials, against a coordinate that
does not occur. -/
theorem der_coeff_sum_eq_zero {ι : Type*} (S : Finset ι) (f : ι → LandingCoords L)
    (e : ι → ℕ) (c : LandingCoords L) (hc : ∀ j ∈ S, f j ≠ c) (n : ℕ) :
    partialField c ((∑ j ∈ S, C (landingX L (f j)) * X ^ e j).coeff n) = 0 := by
  rw [coeff_sum_C_mul_X_pow, map_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  split_ifs
  · rw [partialField_landingX, if_neg (Ne.symm (hc j hj))]
  · exact map_zero _

/-- The derivative of a coefficient of a sum of coordinate monomials, against a coordinate that
occurs exactly once, at the exponent `e j₀`. -/
theorem der_coeff_sum_single {ι : Type*} (S : Finset ι) (f : ι → LandingCoords L)
    (e : ι → ℕ) (j₀ : ι) (hj₀ : j₀ ∈ S) (hf : ∀ j ∈ S, f j = f j₀ → j = j₀) (n : ℕ) :
    partialField (f j₀) ((∑ j ∈ S, C (landingX L (f j)) * X ^ e j).coeff n)
      = if n = e j₀ then 1 else 0 := by
  classical
  rw [coeff_sum_C_mul_X_pow, map_sum, Finset.sum_eq_single j₀]
  · split_ifs <;> simp [partialField_landingX]
  · intro j hj hne
    split_ifs
    · rw [partialField_landingX, if_neg fun h => hne (hf j hj h.symm)]
    · exact map_zero _
  · intro h; exact absurd hj₀ h

/-- The constant `1` and the returned shift are coordinate-free or carry returned coordinates
only. -/
theorem der_coeff_returnedShift (s : ℕ) (c : LandingCoords L)
    (hc : ∀ m, c ≠ .inr (.inr (.inr m))) (n : ℕ) :
    partialField c ((returnedShift L.M L.μ.period.toNat s (landingR L)).coeff n) = 0 := by
  unfold returnedShift landingR
  exact der_coeff_sum_eq_zero L _ _ _ c (fun m _ h => hc m h.symm) n

section Pulses

variable {L}

/-- The low numerator sum carries only low numerator coordinates. -/
theorem der_coeff_lowP (c : LandingCoords L) (hc : ∀ k, c ≠ .inr (.inr (.inl (.inl k)))) (n : ℕ) :
    partialField c ((∑ k ∈ lowPPositions L,
      C (landingX L (.inr (.inr (.inl (.inl k))))) * X ^ k).coeff n) = 0 :=
  der_coeff_sum_eq_zero L _ (fun k => .inr (.inr (.inl (.inl k)))) _ c
    (fun k _ h => hc k h.symm) n

/-- The low denominator sum carries only low denominator coordinates. -/
theorem der_coeff_lowG (t : ℕ) (c : LandingCoords L) (hc : ∀ k, c ≠ .inr (.inr (.inl (.inr k))))
    (n : ℕ) :
    partialField c ((∑ k ∈ lowGPositions L t,
      C (landingX L (.inr (.inr (.inl (.inr k))))) * X ^ k).coeff n) = 0 :=
  der_coeff_sum_eq_zero L _ (fun k => .inr (.inr (.inl (.inr k)))) _ c
    (fun k _ h => hc k h.symm) n

/-- The outside denominator sum carries only outside denominator coordinates. -/
theorem der_coeff_outG (c : LandingCoords L) (hc : ∀ g, c ≠ landingGC L g) (n : ℕ) :
    partialField c ((∑ g : OutsideG L.μ.E L.μ.width,
      C (landingX L (landingGC L g)) * X ^ g.val.toNat).coeff n) = 0 :=
  der_coeff_sum_eq_zero L _ (landingGC L) _ c (fun g _ h => hc g h.symm) n

/-- The outside numerator sum carries only outside numerator coordinates. -/
theorem der_coeff_outP (c : LandingCoords L) (hc : ∀ p, c ≠ landingPC L p) (n : ℕ) :
    partialField c ((∑ p : OutsideP L.μ.E L.μ.width,
      C (landingX L (landingPC L p)) * X ^ p.val.toNat).coeff n) = 0 :=
  der_coeff_sum_eq_zero L _ (landingPC L) _ c (fun p _ h => hc p h.symm) n

/-- The waves of either kind carry only wave coordinates. -/
theorem der_coeff_waves {ιO : Type} [Fintype ιO] (pos : ιO → ℤ)
    (emb : ιO → OutsideP L.μ.E L.μ.width ⊕ OutsideG L.μ.E L.μ.width) (c : LandingCoords L)
    (hc : ∀ a o, c ≠ .inr (.inl (a, emb o))) (n : ℕ) :
    partialField c ((landingWaves L pos emb).coeff n) = 0 := by
  rw [landingWaves_eq]
  exact der_coeff_sum_eq_zero L _ _ _ c (fun q _ h => hc q.1 q.2 h.symm) n

/-- A coordinate other than a returned one does not move the returned shift. -/
theorem der_coeff_retP (s : ℕ) (c : LandingCoords L) (hc : ∀ m, c ≠ .inr (.inr (.inr m)))
    (n : ℕ) :
    partialField c ((if L.μ.case.IsMixed then 0 else
      returnedShift L.M L.μ.period.toNat s (landingR L)).coeff n) = 0 := by
  split_ifs
  · simp
  · exact der_coeff_returnedShift L s c hc n

theorem der_coeff_retG (s : ℕ) (c : LandingCoords L) (hc : ∀ m, c ≠ .inr (.inr (.inr m)))
    (n : ℕ) :
    partialField c ((if L.μ.case.IsMixed then
      returnedShift L.M L.μ.period.toNat s (landingR L) else 0).coeff n) = 0 := by
  split_ifs
  · exact der_coeff_returnedShift L s c hc n
  · simp

/-- A coordinate that is neither low, outside of the given kind, nor returned does not move the
wave-free numerator. -/
theorem der_coeff_landingBaseP (s : ℕ) (c : LandingCoords L)
    (hl : ∀ k, c ≠ .inr (.inr (.inl (.inl k)))) (hp : ∀ p, c ≠ landingPC L p)
    (hr : ∀ m, c ≠ .inr (.inr (.inr m))) (n : ℕ) :
    partialField c ((landingBaseP L s).coeff n) = 0 := by
  unfold landingBaseP
  rw [coeff_add, coeff_add, map_add, map_add, der_coeff_lowP c hl, der_coeff_outP c hp,
    der_coeff_retP s c hr]
  ring

/-- A coordinate that is neither low, outside of the denominator kind, nor returned does not move
the wave-free denominator. -/
theorem der_coeff_landingBaseG (s t : ℕ) (c : LandingCoords L)
    (hl : ∀ k, c ≠ .inr (.inr (.inl (.inr k)))) (hg : ∀ g, c ≠ landingGC L g)
    (hr : ∀ m, c ≠ .inr (.inr (.inr m))) (n : ℕ) :
    partialField c ((landingBaseG L s t).coeff n) = 0 := by
  unfold landingBaseG
  rw [coeff_sub, coeff_add, coeff_add, map_sub, map_add, map_add, der_coeff_lowG t c hl,
    der_coeff_outG c hg, der_coeff_retG s c hr, coeff_X_pow]
  split_ifs <;> simp

/-- **The numerator wave pulse moves the numerator at `(M - a) r + i`.** -/
theorem landingWaveDer_P (s : ℕ) (a : Fin L.M) (ha : 1 ≤ a.val) (p : OutsideP L.μ.E L.μ.width)
    (n : ℕ) :
    partialField (.inr (.inl (a, .inl p)) : LandingCoords L) ((landingP L s).coeff n)
      = if n = (L.M - a.val) * L.μ.period.toNat + p.val.toNat then 1 else 0 := by
  classical
  unfold landingP
  rw [coeff_add, map_add, der_coeff_landingBaseP s _ (fun _ h => by simp at h)
    (fun _ h => by simp [landingPC] at h) (fun _ h => by simp at h), zero_add, landingWaves_eq]
  have := der_coeff_sum_single L ((Finset.univ.filter fun a : Fin L.M => 1 ≤ a.val) ×ˢ
      (Finset.univ : Finset (OutsideP L.μ.E L.μ.width)))
    (fun q => .inr (.inl (q.1, Sum.inl q.2)))
    (fun q => (L.M - q.1.val) * L.μ.period.toNat + (outsidePosP L.μ.E L.μ.width q.2).toNat)
    (a, p) (by simp [ha]) (fun q _ h => by
      simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2) n
  simp only [outsidePosP] at this ⊢
  rw [this]
  congr 1

/-- **The numerator wave pulse does not move the denominator.** -/
theorem landingWaveDer_G (s t : ℕ) (a : Fin L.M) (p : OutsideP L.μ.E L.μ.width) (n : ℕ) :
    partialField (.inr (.inl (a, .inl p)) : LandingCoords L) ((landingG L s t).coeff n) = 0 := by
  unfold landingG
  rw [coeff_add, map_add, der_coeff_landingBaseG s t _ (fun _ h => by simp at h)
    (fun _ h => by simp [landingGC] at h) (fun _ h => by simp at h),
    der_coeff_waves _ _ _ (fun _ _ h => by simp at h), add_zero]

/-- **The outside numerator pulse moves the wave-free numerator at `i`.** -/
theorem landingOutDer_baseP (s : ℕ) (p : OutsideP L.μ.E L.μ.width) (n : ℕ) :
    partialField (landingPC L p) ((landingBaseP L s).coeff n)
      = if n = p.val.toNat then 1 else 0 := by
  classical
  unfold landingBaseP
  rw [coeff_add, coeff_add, map_add, map_add,
    der_coeff_lowP _ (fun _ h => by simp [landingPC] at h),
    der_coeff_retP s _ (fun _ h => by simp [landingPC] at h)]
  have h2 := der_coeff_sum_single L (Finset.univ : Finset (OutsideP L.μ.E L.μ.width))
    (landingPC L) (fun q => q.val.toNat) p (Finset.mem_univ _)
    (fun q _ h => by simpa [landingPC] using h) n
  rw [h2]
  ring

/-- **The outside numerator pulse moves the numerator at `i`.** -/
theorem landingOutDer_P (s : ℕ) (p : OutsideP L.μ.E L.μ.width) (n : ℕ) :
    partialField (landingPC L p) ((landingP L s).coeff n)
      = if n = p.val.toNat then 1 else 0 := by
  unfold landingP
  rw [coeff_add, map_add, landingOutDer_baseP,
    der_coeff_waves _ _ _ (fun _ _ h => by simp [landingPC] at h), add_zero]

/-- **The outside numerator pulse does not move the wave-free denominator.** -/
theorem landingOutDer_baseG (s t : ℕ) (p : OutsideP L.μ.E L.μ.width) (n : ℕ) :
    partialField (landingPC L p) ((landingBaseG L s t).coeff n) = 0 :=
  der_coeff_landingBaseG s t _ (fun _ h => by simp [landingPC] at h)
    (fun _ h => by simp [landingPC, landingGC] at h) (fun _ h => by simp [landingPC] at h) n

/-- **The outside numerator pulse does not move the denominator.** -/
theorem landingOutDer_G (s t : ℕ) (p : OutsideP L.μ.E L.μ.width) (n : ℕ) :
    partialField (landingPC L p) ((landingG L s t).coeff n) = 0 := by
  unfold landingG
  rw [coeff_add, map_add, landingOutDer_baseG,
    der_coeff_waves _ _ _ (fun _ _ h => by simp [landingPC] at h), add_zero]

end Pulses

/-! ### The denominator inverse and the alphabet -/

section Inverse

variable {L}

theorem coeff_zero_sum_C_mul_X_pow {ι : Type*} (S : Finset ι)
    (f : ι → CoordField (LandingCoords L)) (e : ι → ℕ) (he : ∀ j ∈ S, 0 < e j) :
    (∑ j ∈ S, C (f j) * X ^ e j).coeff 0 = 0 := by
  rw [coeff_sum_C_mul_X_pow]
  exact Finset.sum_eq_zero fun j hj => if_neg (by have := he j hj; omega)

/-- A coordinate is a nonzero element of the coordinate field. -/
theorem landingX_ne_zero (c : LandingCoords L) : landingX L c ≠ 0 := by
  classical
  intro h
  have := partialField_landingX L c c
  rw [h, map_zero, if_pos rfl] at this
  exact zero_ne_one this

theorem period_pos : 0 < L.μ.period.toNat := by
  have := (period_span L.legal).1
  omega

/-- The waves have no constant term. -/
theorem coeff_zero_landingWaves {ιO : Type} [Fintype ιO] (pos : ιO → ℤ)
    (emb : ιO → OutsideP L.μ.E L.μ.width ⊕ OutsideG L.μ.E L.μ.width) :
    (landingWaves L pos emb).coeff 0 = 0 := by
  have hr := period_pos (L := L)
  rw [landingWaves_eq]
  refine coeff_zero_sum_C_mul_X_pow _ _ _ fun q hq => ?_
  have ha := (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2
  have hlt := q.1.isLt
  have : 1 ≤ L.M - q.1.val := by omega
  have : 1 * L.μ.period.toNat ≤ (L.M - q.1.val) * L.μ.period.toNat :=
    Nat.mul_le_mul_right _ this
  omega

/-- The constant term of the wave-free denominator: `1` when `t = 0`, and the low coordinate
`G'_0` otherwise. -/
theorem coeff_zero_landingBaseG (s t : ℕ) :
    (landingBaseG L s t).coeff 0
      = if t = 0 then 1 else landingX L (.inr (.inr (.inl (.inr 0)))) := by
  classical
  have hr := period_pos (L := L)
  have h3 : (if L.μ.case.IsMixed then
      returnedShift L.M L.μ.period.toNat s (landingR L) else 0).coeff 0 = 0 := by
    split_ifs
    · unfold returnedShift
      exact coeff_zero_sum_C_mul_X_pow _ _ _ fun j hj => by
        have := (Finset.mem_Icc.mp hj).1
        have : 1 * L.μ.period.toNat ≤ j * L.μ.period.toNat := Nat.mul_le_mul_right _ this
        omega
    · simp
  have h2 : (∑ g : OutsideG L.μ.E L.μ.width,
      C (landingX L (landingGC L g)) * X ^ g.val.toNat).coeff 0 = 0 := by
    refine coeff_zero_sum_C_mul_X_pow _ _ _ fun g _ => ?_
    have hg := g.2
    simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo] at hg
    omega
  unfold landingBaseG
  rw [coeff_sub, coeff_add, coeff_add, coeff_X_pow, h2, h3, coeff_sum_C_mul_X_pow]
  by_cases ht : t = 0
  · subst ht
    rw [Finset.sum_eq_zero fun k hk => if_neg fun h => (Finset.mem_filter.mp hk).2.1 h.symm]
    simp
  · have h0 : (0 : ℕ) ∈ lowGPositions L t :=
      Finset.mem_filter.mpr ⟨by simp, Ne.symm ht, by
        exact_mod_cast Endpoints.mem_betaY_iff.mpr ⟨Fin.last _, Profile.zeta_last _⟩⟩
    rw [Finset.sum_eq_single 0 (fun k _ hk => if_neg (Ne.symm hk)) (fun h => absurd h0 h)]
    simp [ht, Ne.symm ht]

/-- The denominator of the landing chart has a nonzero constant term. -/
theorem coeff_zero_landingG (s t : ℕ) :
    (landingG L s t).coeff 0 = (landingBaseG L s t).coeff 0 := by
  unfold landingG
  rw [coeff_add, coeff_zero_landingWaves, add_zero]

theorem coeff_zero_landingBaseG_ne_zero (s t : ℕ) : (landingBaseG L s t).coeff 0 ≠ 0 := by
  rw [coeff_zero_landingBaseG]
  split_ifs
  · exact one_ne_zero
  · exact landingX_ne_zero _

/-- The power-series inverse of the landing denominator. -/
noncomputable def landingGinv (s t : ℕ) : PowerSeries (CoordField (LandingCoords L)) :=
  ((landingG L s t : (CoordField (LandingCoords L))[X]) :
    PowerSeries (CoordField (LandingCoords L)))⁻¹

theorem landingGinv_mul (s t : ℕ) :
    landingGinv (L := L) s t * (landingG L s t : PowerSeries (CoordField (LandingCoords L)))
      = 1 := by
  unfold landingGinv
  refine PowerSeries.inv_mul_cancel _ ?_
  rw [Polynomial.constantCoeff_coe, coeff_zero_landingG]
  exact coeff_zero_landingBaseG_ne_zero s t

/-- The power-series inverse of the wave-free landing denominator. -/
noncomputable def landingBaseGinv (s t : ℕ) : PowerSeries (CoordField (LandingCoords L)) :=
  ((landingBaseG L s t : (CoordField (LandingCoords L))[X]) :
    PowerSeries (CoordField (LandingCoords L)))⁻¹

theorem landingBaseGinv_mul (s t : ℕ) :
    landingBaseGinv (L := L) s t *
      (landingBaseG L s t : PowerSeries (CoordField (LandingCoords L))) = 1 := by
  unfold landingBaseGinv
  refine PowerSeries.inv_mul_cancel _ ?_
  rw [Polynomial.constantCoeff_coe]
  exact coeff_zero_landingBaseG_ne_zero s t

end Inverse

/-- **The chart alphabet is the alphabet of `P G⁻¹`.** -/
theorem chartAlphabet_eq_alphabet {ι : Type*} (P G : (CoordField ι)[X]) :
    chartAlphabet P G = alphabet ((P : PowerSeries (CoordField ι)) *
      (G : PowerSeries (CoordField ι))⁻¹) := by
  funext n
  unfold chartAlphabet alphabet
  by_cases h : n < 0
  · simp [h, show ¬ (0 ≤ n) by omega]
  · simp [h, show 0 ≤ n by omega]

/-- The landing alphabet is the alphabet of `landingP · landingGinv`. -/
theorem landingAlphabet_eq (s t : ℕ) :
    landingAlphabet L s t = alphabet ((landingP L s : PowerSeries (CoordField (LandingCoords L)))
      * landingGinv (L := L) s t) :=
  chartAlphabet_eq_alphabet _ _

end SkewRibbonRecognition.Comparison
