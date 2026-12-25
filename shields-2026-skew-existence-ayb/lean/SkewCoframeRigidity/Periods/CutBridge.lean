/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Periods/CutBridge.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.LastCut.Main
import SkewCoframeRigidity.Periods.PeriodicGcd

/-!
# From the physical coframe to the coframe at a point of the graph

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Periodic refinements of coframe exchange»
(`sc:coequal-cut-window`, its use of `sc:last-common-cut`).

The physical coframe of a diagram in the fraction field `K` of the polynomial ring `ℚ[h₁, h₂, …]`
is the image of its coframe at the generic point of the graph under the field embedding
`ℚ(h₁, …, h_{M-1}) → K`.  Consequently the order of `U_B / U_A - 1` is the same at the generic
point and in `K`, and equals `q = min Σ`.

Sorry-free.
-/

namespace SkewCoframeRigidity.Periods

open SkewCofactorIndependence SkewCoframeRigidity.Coframe SkewCoframeRigidity.Exchange
  SkewCoframeRigidity.RowCap SkewCoframeRigidity.LastCut

variable {n : ℕ} {S : Setting n}

/-- The ring map `ℚ[h₁, …, h_{M-1}] → ℚ[h₁, h₂, …]`. -/
noncomputable def genToComplete (S : Setting n) : GenRing S →+* CompleteRing :=
  (MvPolynomial.rename (fun k : Set.Ioo 0 S.M => (⟨k.val, k.2.1⟩ : ℕ+))).toRingHom

theorem genToComplete_injective (S : Setting n) : Function.Injective (genToComplete S) :=
  MvPolynomial.rename_injective _ (fun a b h => Subtype.ext (by simpa using congrArg PNat.val h))

/-- The field embedding of the function field of the graph into the physical fraction field. -/
noncomputable def genToK (S : Setting n) : GenField S →+* K :=
  IsFractionRing.lift (A := GenRing S) (K := GenField S)
    (g := toFrac.comp (genToComplete S))
    ((IsFractionRing.injective CompleteRing K).comp (genToComplete_injective S))

theorem genToK_letters (S : Setting n) {k : ℕ} (hk : k < S.M) :
    genToK S (genLetters S k) = hh k := by
  rw [genLetters_low S hk]
  unfold lowLetters
  by_cases h1 : 0 < k
  · rw [dite_eq_left ⟨h1, hk⟩, genToK, IsFractionRing.lift_algebraMap]
    show toFrac (MvPolynomial.rename (fun k : Set.Ioo 0 S.M => (⟨k.val, k.2.1⟩ : ℕ+))
      (MvPolynomial.X (⟨k, ⟨h1, hk⟩⟩ : Set.Ioo 0 S.M))) = hh k
    rw [MvPolynomial.rename_X, hh]
    exact congrArg toFrac (complete_nat (⟨k, h1⟩ : ℕ+)).symm
  · have : k = 0 := by omega
    subst this
    simp

/-- The physical coframe of a member of the comparison is the image of its coframe at the
generic point. -/
theorem physCoframe_eq_map {D : BetaDiagram (n + 1)} (hD : S.IsMember D) :
    physCoframe D = ((genericPoint S).U D).map (genToK S) := by
  unfold physCoframe Point.U
  rw [← coframeOf_map (genToK S) (genericPoint S).h D ((genericPoint S).properDet_ne_zero hD)]
  apply coframeOf_congr
  intro k hk
  rw [hD.span_eq] at hk
  show physLetters k = genToK S (genLetters S k)
  rw [genToK_letters S hk]
  rfl

theorem order_map_of_injective {F F' : Type*} [Field F] [Field F'] (φ : F →+* F')
    (f : PowerSeries F) : PowerSeries.order (PowerSeries.map φ f) = PowerSeries.order f := by
  have hinj : Function.Injective φ := φ.injective
  cases h : PowerSeries.order f using ENat.recTopCoe with
  | top =>
    rw [PowerSeries.order_eq_top] at h ⊢
    subst h; simp
  | coe m =>
    have h' := PowerSeries.order_eq_nat.1 h
    rw [PowerSeries.order_eq_nat]
    refine ⟨?_, fun i hi => ?_⟩
    · rw [PowerSeries.coeff_map]; exact fun h0 => h'.1 (hinj (by rw [h0, map_zero]))
    · rw [PowerSeries.coeff_map, h'.2 i hi, map_zero]

theorem map_inv_series {F F' : Type*} [Field F] [Field F'] (φ : F →+* F') (f : PowerSeries F)
    (hf : PowerSeries.constantCoeff f ≠ 0) :
    PowerSeries.map φ f⁻¹ = (PowerSeries.map φ f)⁻¹ := by
  have hc : PowerSeries.constantCoeff (PowerSeries.map φ f) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact fun h => hf (φ.injective (by rw [h, map_zero]))
  rw [PowerSeries.eq_inv_iff_mul_eq_one hc, ← map_mul, PowerSeries.inv_mul_cancel _ hf, map_one]

/-- The order of `U_B / U_A - 1` in the physical fraction field is its order at the generic
point of the graph. -/
theorem order_phys_eq_order_beta :
    PowerSeries.order ((physCoframe S.B : PowerSeries K) * (physCoframe S.A : PowerSeries K)⁻¹ - 1) =
      PowerSeries.order ((genericPoint S).beta - 1) := by
  rw [physCoframe_eq_map (S := S) (Or.inr rfl), physCoframe_eq_map (S := S) (Or.inl rfl),
    Polynomial.polynomial_map_coe, Polynomial.polynomial_map_coe,
    ← map_inv_series (genToK S) _ ((genericPoint S).constantCoeff_ne_zero_U S.A),
    ← map_mul, show (1 : PowerSeries K) = PowerSeries.map (genToK S) 1 from (map_one _).symm,
    ← map_sub, order_map_of_injective]
  rfl

end SkewCoframeRigidity.Periods
