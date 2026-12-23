-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/CurrentTools.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/CurrentTools.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/CurrentTools.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.DerivativeStock
import SkewRibbonPeriod.Aligned.NormalBridge
import SkewRibbonPeriod.Aligned.RibbonHall
import SkewRibbonPeriod.Aligned.CellOnlyRealization
import SkewRibbonPeriod.Empty.WeightedPeeling

/-!
# Tools for the two current identities

Supports the cell-only branch of `prop:aligned-reconstruction` in
`shields-2026-skew-ribbon-period.tex`, "Application to the original aligned comparison"
(`app:cell-cut`).

* `eq_C_mul_of_image_ratio`: if `ℓ₁ Φ_η(X) = ℓ₂ Φ_η(W)` with `ℓ₁ ≠ 0`, `ℓ₂` below the fine period
  and `W ≠ 0`, then `X` is a rational multiple of `W` ("injectivity in the independent fine
  pivots").
* `readoutOffset_eq_zero`, `isOrdinary_of_not_distinct`: a fine mark without distinct phases is
  ordinary and has zero offset (the zero-offset fine convention).
* the integrality of `V_s`, `δ_s` and `∂_{h_R}`, and the Hall bridge `pDeriv = hallDer`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial

/-- **Injectivity in the independent fine pivots.**  A low ratio of two fine images forces a
rational ratio of the coarse polynomials. -/
theorem eq_C_mul_of_image_ratio {η : MarkedInner} (hη : η.IsLegal) {X W ℓ₁ ℓ₂ : Lambda}
    (hW : W ≠ 0) (hℓ₁ : ℓ₁ ≠ 0)
    (hl₁ : ℓ₁ ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η.period.toNat})
    (hl₂ : ℓ₂ ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η.period.toNat})
    (h : ℓ₁ * compositionMap η X = ℓ₂ * compositionMap η W) : ∃ r : ℚ, X = C r * W := by
  have hinj := compositionMap_injective hη
  by_cases hℓ₂ : ℓ₂ = 0
  · rw [hℓ₂, zero_mul] at h
    have hX : compositionMap η X = 0 := (mul_eq_zero.1 h).resolve_left hℓ₁
    exact ⟨0, by rw [C_0, zero_mul]; exact hinj (hX.trans (map_zero _).symm)⟩
  have hΦW : compositionMap η W ≠ 0 := fun h0 => hW (hinj (h0.trans (map_zero _).symm))
  have hX : X ≠ 0 := by
    rintro rfl
    rw [map_zero, mul_zero] at h
    exact mul_ne_zero hℓ₂ hΦW h.symm
  have h1 : W ∣ X := dvd_of_image_dvd hη hX hℓ₁ (degreeOf_pv_eq_zero_of_low hη hl₁)
    ⟨ℓ₂, by rw [h]; ring⟩
  have h2 : X ∣ W := dvd_of_image_dvd hη hW hℓ₂ (degreeOf_pv_eq_zero_of_low hη hl₂)
    ⟨ℓ₁, by rw [← h]; ring⟩
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd h1 h2
  obtain ⟨r, -, hr⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 u.isUnit
  exact ⟨r, by rw [← hu, hr, mul_comm]⟩

/-- A legal fine mark without distinct phases is ordinary. -/
theorem isOrdinary_of_not_distinct {η : MarkedInner} (hη : η.IsLegal) (hd : ¬ DistinctPhases η) :
    η.IsOrdinary := by
  intro hm
  by_cases hW : η.W = ∅
  · have := (SkewGluing.MarkedInner.IsLegalEmpty.isEmptyMark ⟨hη, hW⟩).2.2
    unfold AttachCase.IsMixed at hm
    rw [this] at hm
    rcases hm with h | h <;> cases h
  · have hn : η.IsLegalNonempty := ⟨hη, Finset.nonempty_iff_ne_empty.2 hW⟩
    obtain ⟨s, t, hph⟩ := hn.exists_phases
    exact hd ⟨s, t, hph, (hn.phases_lt hm hph).ne'⟩

/-- **The zero-offset fine convention.**  A legal fine mark without distinct phases has offset
`θ = 0`. -/
theorem readoutOffset_eq_zero {η : MarkedInner} (hη : η.IsLegal) (hd : ¬ DistinctPhases η) :
    readoutOffset η = 0 := by
  unfold readoutOffset
  split_ifs with hb
  · have hW := SkewGluing.MarkedInner.W_nonempty_of_case_b hη hb
    have hn : η.IsLegalNonempty := ⟨hη, hW⟩
    obtain ⟨s, t, hph⟩ := hn.exists_phases
    have hst : s = t := by by_contra h; exact hd ⟨s, t, hph, h⟩
    have hna : η.anti.IsLegalNonempty :=
      ⟨SkewGluing.MarkedInner.isLegal_anti hη hW, by
        rw [SkewGluing.MarkedInner.anti_W]; exact hW.image _⟩
    rw [ordTheta_eq_phases hna (hn.isPhases_anti hph), hst]; simp
  · by_cases hW : η.W = ∅
    · exact ordTheta_eq_zero_empty ⟨hη, hW⟩
    · have hn : η.IsLegalNonempty := ⟨hη, Finset.nonempty_iff_ne_empty.2 hW⟩
      obtain ⟨s, t, hph⟩ := hn.exists_phases
      have hst : s = t := by by_contra h; exact hd ⟨s, t, hph, h⟩
      rw [ordTheta_eq_phases hn hph, hst, sub_self]

/-- A `ℚ`-derivation with integral values on the generators preserves integrality. -/
theorem IsInt.derivation (D : Derivation ℚ Lambda Lambda) (hD : ∀ k, IsInt (D (X k)))
    {f : Lambda} (hf : IsInt f) : IsInt (D f) := by
  obtain ⟨F, rfl⟩ := hf
  induction F using MvPolynomial.induction_on with
  | C a => rw [map_C]; exact ⟨0, by rw [map_zero]; exact (D.map_algebraMap _).symm⟩
  | add p q hp hq => rw [map_add, map_add]; exact hp.add hq
  | mul_X p k hp =>
    rw [map_mul, map_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have h1 : IsInt (map (Int.castRingHom ℚ) p) := ⟨p, rfl⟩
    have h2 : IsInt (X k : Lambda) := ⟨X k, by simp⟩
    exact (h1.mul (hD k)).add (h2.mul hp)

theorem isInt_of_integral {f : Lambda} (hf : IntegralPolynomial f) : IsInt f :=
  ⟨liftZ f, map_liftZ hf⟩

theorem IsInt.coeff {f : Lambda} (hf : IsInt f) (m : ℕ+ →₀ ℕ) : ∃ z : ℤ, f.coeff m = z := by
  obtain ⟨F, rfl⟩ := hf
  exact ⟨F.coeff m, by rw [coeff_map]; rfl⟩

theorem IsInt.smul_int {f : Lambda} (hf : IsInt f) (z : ℤ) : IsInt ((z : ℚ) • f) := by
  obtain ⟨F, rfl⟩ := hf
  exact ⟨C z * F, by rw [map_mul, map_C, smul_eq_C_mul]; rfl⟩

theorem isInt_weightDer {s : ℕ} {f : Lambda} (hf : IsInt f) : IsInt (weightDer s f) := by
  refine IsInt.derivation (weightDer s) (fun k => ?_) hf
  rw [weightDer_X]
  exact (isInt_complete _).smul_int _

theorem isInt_hallDer {s : ℕ} {f : Lambda} (hf : IsInt f) : IsInt (hallDer s f) := by
  refine IsInt.derivation (hallDer s) (fun k => ?_) hf
  rw [hallDer_X]
  exact isInt_complete _

theorem isInt_pderiv (i : ℕ+) {f : Lambda} (hf : IsInt f) : IsInt (pderiv i f) := by
  classical
  refine IsInt.derivation (pderiv i) (fun k => ?_) hf
  rw [pderiv_X]
  by_cases h : i = k
  · subst h; rw [Pi.single_eq_same]; exact ⟨1, by simp⟩
  · rw [Pi.single_eq_of_ne' h]; exact IsInt.zero

/-- The Hall derivation of the skew-gluing library is `hallDer`. -/
theorem pDeriv_eq_hallDer (k : ℕ) :
    (SkewGluing.Plan.pDeriv k : Derivation ℚ Lambda Lambda) =
      (hallDer k : Derivation ℚ SkewJacobiNegative.CompleteRing
        SkewJacobiNegative.CompleteRing) := by
  apply MvPolynomial.derivation_ext
  intro j
  rw [SkewGluing.Plan.pDeriv_X, hallDer_X, hh_eq_complete]

/-- A ribbon in the sense of `card = span` has no `2 × 2` square. -/
theorem gaugeRibbon_of_plan {D : Diagram} (hD : Plan.IsRibbon D) : GaugeExample.IsRibbon D := by
  refine ⟨hD.1, fun x hx ⟨_, _, h3⟩ => ?_⟩
  have hinj : Set.InjOn content (D : Set (ℤ × ℤ)) := by
    have : (D.image content).card = D.card := by
      have h := hD.2; unfold span contents at h; omega
    exact Finset.card_image_iff.mp this
  have := hinj (Finset.mem_coe.2 h3) (Finset.mem_coe.2 hx) (by simp [content])
  simp [Prod.ext_iff] at this

end SkewRibbonPeriod
