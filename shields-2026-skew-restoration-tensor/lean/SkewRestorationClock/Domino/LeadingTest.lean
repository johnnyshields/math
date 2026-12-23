/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/LeadingTest.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.LeadingFinal
import SkewRestorationClock.Statements.Domino

/-!
# `eq:split-leading` and the domino test data

Formalizes `shields-2026-skew-restoration-clock.tex`, «The leading levels on the pitch cycle»
(`sec:shifts`, `lem:leading`, `eq:split-leading`).

`split_leading_of_leadHyp`: for the normalized leading levels, with `Θ_r = Z(0)_{r, r+h}` and
`α(r) = p⁻¹ Σ_{u ∈ G} f_h(u) ζ^{-ur}` (`G` the blue-generated subgroup, of order `q`), `Θ_r = α(r)`
for `q ∤ r`, and `α` is `q`-periodic, odd, zero at multiples of `q`.  So `θ_r := Θ_r` at
multiples of `q` and `0` elsewhere is the simultaneous row list.  `dominoTestData` packages `q`
and `θ` in the `DominoTestData` of `Statements.Headline`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open PowerSeries

variable {σ : Type*} {L : Type*} [Field L] [Algebra (FractionRing (MvPolynomial σ ℚ)) L]
  {ζ : L} {p : ℕ} [NeZero p]

theorem split_leading_of_leadHyp (hζ : IsPrimitiveRoot ζ p) (hpL : (p : L) ≠ 0)
    (hL2 : (2 : L) ≠ 0)
    {D B : Fin p → Fin p → (FractionRing (MvPolynomial σ ℚ))⟦X⟧} {h b w : ℕ}
    (H : LeadHyp ζ D B h b (fun i : Fin p => (HahnSeries.C ((ζ ^ ((i : ℕ) * w))⁻¹) :
      LaurentSeries L)))
    (hh : h < p) (hb : b < p) (hBne : levelPoly (constMat B) p b ≠ 0) {m₀ : ℕ}
    (hm₀ : ∃ x ∈ levelSupport ζ (constMat D) p h, addOrderOf x = m₀ ∧
      ∀ y ∈ levelSupport ζ (constMat D) p h ∪ levelSupport ζ (constMat B) p b,
        addOrderOf y ≤ m₀) :
    let cd := colorDataOfLeadHyp hζ hpL H hh hb hBne
    let α : ℤ → L := fun r => (p : L)⁻¹ * sumIn ζ (levelCoeff ζ D h) (AddSubgroup.closure cd.blue) r
    (∀ r : ℕ, r < p → ¬ (blueOrder cd : ℤ) ∣ (r : ℤ) →
        algebraMap _ L (constMat D r (r + h)) = α r) ∧
      (∀ r : ℤ, α (r + blueOrder cd) = α r) ∧ (∀ r : ℤ, α (-r) = -α r) ∧
      (∀ r : ℤ, (blueOrder cd : ℤ) ∣ r → α r = 0) := by
  intro cd α
  obtain ⟨h1, h2, h3, h4⟩ := split_leading hL2 hζ hpL cd (levelCoeff ζ D h) (levelCoeff ζ B b)
    ((h : ℤ) - w) ((b : ℤ) - w) (fun u => Iff.rfl) (fun u => Iff.rfl)
    (fun u hu => neg_levelSupport_D hζ hpL H hu)
    (fun u hu => neg_levelSupport_B hζ hpL H hu)
    (fun u => levelCoeff_twist hζ hpL H u) (fun u => levelCoeff_twist_B hζ hpL H u)
    (fun u v hu hv huv => levelCoeff_red_step hζ hpL H hh hb hu hv huv)
    (fun u v hu hv huv => levelCoeff_blue_step hζ hpL H hh hb hu hv huv) hm₀
    (fun r => algebraMap _ L (constMat D r (r + h)))
    (fun u => levelCoeff_eq_fourierCoeff D h u)
  refine ⟨h1, h2, h3, fun r hr => ?_⟩
  simp only [α, h4 r hr, mul_zero]

/-- **The skew relation of the row list** `Θ_r = -Θ_{(w-h-r) mod p}`, for the normalized leading
level. -/
theorem row_skew_of_leadHyp (hζ : IsPrimitiveRoot ζ p) (hpL : (p : L) ≠ 0)
    {D B : Fin p → Fin p → (FractionRing (MvPolynomial σ ℚ))⟦X⟧} {h b w : ℕ}
    (H : LeadHyp ζ D B h b (fun i : Fin p => (HahnSeries.C ((ζ ^ ((i : ℕ) * w))⁻¹) :
      LaurentSeries L))) {r : ℕ} (hr : r < p) :
    algebraMap _ L (constMat D r (r + h)) =
      -algebraMap _ L (constMat D ((-(r : ℤ) - ((h : ℤ) - w)) % (p : ℤ)).toNat
        (((-(r : ℤ) - ((h : ℤ) - w)) % (p : ℤ)).toNat + h)) := by
  have := row_skew hζ hpL (fun r => algebraMap _ L (constMat D r (r + h))) ((h : ℤ) - w)
    (fun u => by
      rw [← levelCoeff_eq_fourierCoeff D h, ← levelCoeff_eq_fourierCoeff D h]
      exact levelCoeff_twist hζ hpL H u) hr
  exact this

/-- **`θ_x = -θ_{w-h-x}` and `θ_x = 0` for `p - h ≤ x < p`** (`eq:split-leading`), for the row list
`θ_x = Θ_x` at multiples of `q` and `0` elsewhere, when `q ∣ p` and `q ∣ h - w`. -/
theorem theta_skew {K : Type*} [Field K] {q h w : ℕ} (hqp : q ∣ p) (hqd : (q : ℤ) ∣ (h : ℤ) - w)
    (Θ : ℕ → K) (hskew : ∀ r : ℕ, r < p →
      Θ r = -Θ ((-(r : ℤ) - ((h : ℤ) - w)) % (p : ℤ)).toNat)
    {x : ℕ} (hx : x < p) :
    (if q ∣ x then Θ x else 0) =
      -(if q ∣ ((-(x : ℤ) - ((h : ℤ) - w)) % (p : ℤ)).toNat then
        Θ ((-(x : ℤ) - ((h : ℤ) - w)) % (p : ℤ)).toNat else 0) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  set t := ((-(x : ℤ) - ((h : ℤ) - w)) % (p : ℤ)).toNat with ht
  have htz : (t : ℤ) = (-(x : ℤ) - ((h : ℤ) - w)) % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne'))
  have hq : ((q : ℤ) ∣ (t : ℤ)) ↔ (q : ℤ) ∣ -(x : ℤ) := by
    rw [htz]
    have h1 : ((-(x : ℤ) - ((h : ℤ) - w)) % (p : ℤ)) % (q : ℤ) =
        (-(x : ℤ) - ((h : ℤ) - w)) % (q : ℤ) :=
      Int.emod_emod_of_dvd _ (Int.natCast_dvd_natCast.mpr hqp)
    rw [Int.dvd_iff_emod_eq_zero, h1, ← Int.dvd_iff_emod_eq_zero]
    constructor
    · intro h2
      have := dvd_add h2 hqd
      convert this using 1; ring
    · intro h2
      have := dvd_sub h2 hqd
      convert this using 1
  have hq' : q ∣ t ↔ q ∣ x := by
    rw [← Int.natCast_dvd_natCast, hq, Int.dvd_neg, Int.natCast_dvd_natCast]
  by_cases hqx : q ∣ x
  · simp only [hqx, hq'.mpr hqx, ite_true]
    exact hskew x hx
  · have hnt : ¬ q ∣ t := fun h => hqx (hq'.mp h)
    simp [hqx, hnt]

/-- **The generation test data of a domino comparison.**  `q` is the order of the subgroup
generated by the leading blue support, `θ_x = Z(0)_{x, x+h}` for `q ∣ x` and `0` otherwise (the
simultaneous row list of `eq:split-leading`), and `upperSupportEmpty` says that one of the two
upper Fourier supports is empty. -/
noncomputable def dominoTestData {K : Type*} [Field K] {p : ℕ} (Z B : Fin p → Fin p → K⟦X⟧)
    (q h : ℕ) : DominoTestData K where
  upperSupportEmpty := (¬ ∃ a < p, levelPoly (constMat Z) p a ≠ 0) ∨
    (¬ ∃ a < p, levelPoly (constMat B) p a ≠ 0)
  q := q
  θ := fun x => if q ∣ x then constMat Z x (x + h) else 0

end SkewRestorationClock.Domino
