-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/LandingBasePoint.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/LandingBasePoint.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/LandingBasePoint.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.LambdaPointOrd

/-!
# A point of the wave-free ordinary chart with the letters of an arbitrary field up to `N_J`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart`, `ph:ordinary-source-chart`): the outside
waves of the source chart begin strictly above `N_J = r + v` in the ordinary case, so the
wave-free numerator and denominator `P'`, `G'` (low, outside and returned coefficients) agree with
the full chart `P_full`, `G_full` through the coefficient of `z^{N_J}`.  Hence the point of
`lambda_point_ord` gives the wave-free alphabet the letters `hk n` for every `n ≤ N_J`.

* `chartBaseP`, `chartBaseG`: the wave-free chart at an assignment `c`, over any ring.
* `lambda_point_base`: a point `c` over `K` with nonzero constant denominator coefficient whose
  wave-free alphabet is `hk` on `[0, N_J]`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison

section Base

variable (L : LandingData)

/-- The wave-free numerator `P'` of the landing chart at an assignment `c`. -/
noncomputable def chartBaseP {A : Type*} [CommRing A] (c : LandingCoords L → A) (s : ℕ) : A[X] :=
  ∑ k ∈ lowPPositions L, C (c (.inr (.inr (.inl (.inl k))))) * X ^ k +
    ∑ p : OutsideP L.μ.E L.μ.width, C (c (landingPC L p)) * X ^ p.val.toNat +
    (if L.μ.case.IsMixed then 0 else returnedShift L.M L.μ.period.toNat s
      (fun m => c (.inr (.inr (.inr m)))))

/-- The wave-free denominator `G'` of the landing chart at an assignment `c`. -/
noncomputable def chartBaseG {A : Type*} [CommRing A] (c : LandingCoords L → A) (s t : ℕ) : A[X] :=
  X ^ t + ∑ k ∈ lowGPositions L t, C (c (.inr (.inr (.inl (.inr k))))) * X ^ k +
    ∑ g : OutsideG L.μ.E L.μ.width, C (c (landingGC L g)) * X ^ g.val.toNat -
    (if L.μ.case.IsMixed then returnedShift L.M L.μ.period.toNat s
      (fun m => c (.inr (.inr (.inr m)))) else 0)

/-- The outside waves of the numerator. -/
noncomputable def chartWavesP {A : Type*} [CommRing A] (c : LandingCoords L → A) : A[X] :=
  ∑ a : Fin L.M, ∑ o : OutsideP L.μ.E L.μ.width, if 1 ≤ a.val then
    C (c (.inr (.inl (a, Sum.inl o)))) *
      X ^ ((L.M - a.val) * L.μ.period.toNat + (outsidePosP L.μ.E L.μ.width o).toNat)
  else 0

/-- The outside waves of the denominator. -/
noncomputable def chartWavesG {A : Type*} [CommRing A] (c : LandingCoords L → A) : A[X] :=
  ∑ a : Fin L.M, ∑ o : OutsideG L.μ.E L.μ.width, if 1 ≤ a.val then
    C (c (.inr (.inl (a, Sum.inr o)))) *
      X ^ ((L.M - a.val) * L.μ.period.toNat + (outsidePosG L.μ.E L.μ.width o).toNat)
  else 0

theorem chartP_eq_base_add {A : Type*} [CommRing A] (c : LandingCoords L → A) (s : ℕ) :
    chartP L c s = chartBaseP L c s + chartWavesP L c := rfl

theorem chartG_eq_base_add {A : Type*} [CommRing A] (c : LandingCoords L → A) (s t : ℕ) :
    chartG L c s t = chartBaseG L c s t + chartWavesG L c := rfl

theorem landingBaseP_eq_chartBaseP (s : ℕ) :
    landingBaseP L s = chartBaseP L (landingX L) s := rfl

theorem landingBaseG_eq_chartBaseG (s t : ℕ) :
    landingBaseG L s t = chartBaseG L (landingX L) s t := rfl

theorem map_chartBaseP {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (c : LandingCoords L → A) (s : ℕ) :
    (chartBaseP L c s).map g = chartBaseP L (g ∘ c) s := by
  unfold chartBaseP returnedShift
  split_ifs <;> simp [Polynomial.map_sum, Polynomial.map_add]

theorem map_chartBaseG {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (c : LandingCoords L → A) (s t : ℕ) :
    (chartBaseG L c s t).map g = chartBaseG L (g ∘ c) s t := by
  unfold chartBaseG returnedShift
  split_ifs <;> simp [Polynomial.map_sum, Polynomial.map_add, Polynomial.map_sub]

variable {L}

/-- **The waves of an ordinary landing begin above `N_J`.** -/
theorem coeff_chartWavesP_le {A : Type*} [CommRing A] (c : LandingCoords L → A) {e : ℕ}
    (hsp : (span L.μ.E : ℤ) = L.μ.period + L.μ.width) (he : (e : ℤ) ≤ span L.μ.E)
    (hr : 1 ≤ L.μ.period) : (chartWavesP L c).coeff e = 0 := by
  classical
  unfold chartWavesP
  rw [Polynomial.finset_sum_coeff]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Polynomial.finset_sum_coeff]
  refine Finset.sum_eq_zero fun o _ => ?_
  split_ifs with h1
  · rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    have hmem := Finset.mem_Ioo.mp (Finset.mem_filter.mp o.2).1
    have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
    have hM : 1 ≤ L.M - a.val := by have := a.2; omega
    have h2 : L.μ.period.toNat ≤ (L.M - a.val) * L.μ.period.toNat := by nlinarith
    simp only [outsidePosP]
    have h3 : (L.μ.width : ℤ) < ((o.val.toNat : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg (by omega)]; omega
    intro h
    omega
  · simp

theorem coeff_chartWavesG_le {A : Type*} [CommRing A] (c : LandingCoords L → A) {e : ℕ}
    (hsp : (span L.μ.E : ℤ) = L.μ.period + L.μ.width) (he : (e : ℤ) ≤ span L.μ.E)
    (hr : 1 ≤ L.μ.period) : (chartWavesG L c).coeff e = 0 := by
  classical
  unfold chartWavesG
  rw [Polynomial.finset_sum_coeff]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Polynomial.finset_sum_coeff]
  refine Finset.sum_eq_zero fun o _ => ?_
  split_ifs with h1
  · rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    have hmem := Finset.mem_Ioo.mp (Finset.mem_filter.mp o.2).1
    have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
    have hM : 1 ≤ L.M - a.val := by have := a.2; omega
    have h2 : L.μ.period.toNat ≤ (L.M - a.val) * L.μ.period.toNat := by nlinarith
    simp only [outsidePosG]
    have h3 : (L.μ.width : ℤ) < ((o.val.toNat : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg (by omega)]; omega
    intro h
    omega
  · simp

end Base

section Point

variable {K : Type*} [Field K] (hk : ℤ → K) (hneg : ∀ m < 0, hk m = 0)
  (hdetK : ∀ {k : ℕ} {ξ ζ : Fin k → ℤ}, StrictAnti ξ → StrictAnti ζ → (∀ i, ζ i ≤ ξ i) →
    (jtK hk ξ ζ).det ≠ 0)
variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℤ}
  (hph : L.μ.IsPhases s t)
include hneg hdetK hc hW hph

/-- **A point of the wave-free ordinary chart** whose denominator has a nonzero constant
coefficient and whose alphabet `P' / G'` is `hk` on `[0, N_J]`. -/
theorem lambda_point_base :
    ∃ c : LandingCoords L → K,
      (chartBaseG L c s.toNat t.toNat).coeff 0 ≠ 0 ∧ ∀ n : ℕ, (n : ℤ) ≤ span L.μ.E →
      PowerSeries.coeff n ((chartBaseP L c s.toNat : PowerSeries K) *
        (chartBaseG L c s.toNat t.toNat : PowerSeries K)⁻¹) = hk n := by
  obtain ⟨c, hc0, hcpt⟩ := lambda_point_ord hk hneg hdetK hc hW hph
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨-, -, -, -, -, hvr, hsp, -⟩ := ordWords hl hW hc hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hPe : ∀ e : ℕ, (e : ℤ) ≤ span L.μ.E →
      (chartBaseP L c s.toNat).coeff e = (chartP L c s.toNat).coeff e := fun e he => by
    rw [chartP_eq_base_add, Polynomial.coeff_add, coeff_chartWavesP_le c hsp he (by omega),
      add_zero]
  have hGe : ∀ e : ℕ, (e : ℤ) ≤ span L.μ.E →
      (chartBaseG L c s.toNat t.toNat).coeff e = (chartG L c s.toNat t.toNat).coeff e :=
    fun e he => by
    rw [chartG_eq_base_add, Polynomial.coeff_add, coeff_chartWavesG_le c hsp he (by omega),
      add_zero]
  refine ⟨c, ?_, fun n hn => ?_⟩
  · rw [hGe 0 (by omega)]; exact hc0
  · rw [coeff_mul_inv_congr (m := n + 1) (P₂ := (chartP L c s.toNat : PowerSeries K))
      (G₂ := (chartG L c s.toNat t.toNat : PowerSeries K))
      (fun e he => by
        rw [Polynomial.coeff_coe, Polynomial.coeff_coe]; exact hPe e (by omega))
      (fun e he => by
        rw [Polynomial.coeff_coe, Polynomial.coeff_coe]; exact hGe e (by omega)) n (by omega)]
    exact hcpt n (by rw [hsp] at hn; omega)

end Point

end SkewRibbonRecognition
