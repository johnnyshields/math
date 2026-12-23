-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedRowResidual.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedRowResidual.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedRowResidual.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedValueRow
import SkewRibbonRecognition.Cofaces.MixedPointSystem

/-!
# The residual of the one-period row at `t` is the returned coordinate

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:zero-matrix`): at a point of the wave-free mixed chart
whose alphabet is the coherent letters on `[0, N_J]`, the residual
`∑_{x ∈ X_J} λ_x h_{x - t}` of the one-period row at the missing column `t` equals the returned
coordinate `R_1`.  The point system `H G' = P'` on the rows `X_J` read against `λ` leaves only the
column `t` and the returned column `r + s`; `λ` kills the others, and
`∑_x λ_x h_{x - r - s} = (ℓ_0 D_0)_σ = 1`.

* `leftRow_residual`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe
open SkewCoframeRigidity.FixedCap

/-- **The residual of the row at `t` is `R_1`.** -/
theorem leftRow_residual {L : LandingData} (hc : L.μ.case = .d) {s t : ℤ}
    (hph : L.μ.HasPhases s t) (c : LandingCoords L → CohField)
    (hG0 : (chartBaseG L c s.toNat t.toNat).coeff 0 ≠ 0)
    (hal : ∀ n : ℕ, (n : ℤ) ≤ span L.μ.E →
      PowerSeries.coeff n ((chartBaseP L c s.toNat : PowerSeries CohField) *
        (chartBaseG L c s.toNat t.toNat : PowerSeries CohField)⁻¹) = cohH n)
    {σ : Fin (landingRows L).card}
    (hσ : listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card σ = s) :
    ∑ x ∈ betaX L.μ.E, ellResp (pointAlphabet c s.toNat t.toNat) L.μ.period.toNat
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card) σ x * cohH (x - t) =
      c (.inr (.inr (.inr 1))) := by
  classical
  obtain ⟨hρi, hκi, hρ, hκ⟩ := landing_listing_facts hc hph
  set h := pointAlphabet c s.toNat t.toNat with hhdef
  have hh : ∀ n : ℤ, n ≤ (span L.μ.E : ℤ) → h n = cohH n := fun n hn =>
    pointAlphabet_eq_cohH c hal n hn
  set lam : ℤ → CohField := ellResp h L.μ.period.toNat
    (listOf (landingRows L) (landingRows L).card)
    (listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card) σ with hlam
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  have htY : t ∈ betaY L.μ.E :=
    (mem_betaY_iff_Yw hJ t).2 ⟨ht0, by omega, (mixed_slots hl hc hph).2.1⟩
  -- the sum against the column `r + s`
  have hS : ∑ x ∈ betaX L.μ.E, lam x * cohH (x - (L.μ.period + s)) = 1 := by
    rw [hlam, sum_betaX_leftRow hc hph _ _ hρi hκi hρ hκ h hh hσ
      (fun x => cohH (x - (L.μ.period + s)))]
    obtain ⟨hb1, hb2⟩ := listing_bounds hc hph _ _ hρi hκi hρ hκ h hh hσ
    have hdet := jtG_h_det_ne_zero hc hph _ _ hρi hκi hρ hκ h hh hσ
    have := ell_zero_rel h L.μ.period.toNat _ _ σ hdet σ
    rw [if_pos rfl] at this
    rw [← this]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [cohH_neg _ (by have := (hb1 b).2; omega), mul_zero, zero_add, hσ,
      hh _ (by have := (hb1 b).2; omega)]
    congr 2 <;> ring
  -- the point system, summed against the row
  have hsys := fun x hx => point_system_mixed hc hph c cohH cohH_neg hG0 hal x hx
  have hsum : ∑ x ∈ betaX L.μ.E, lam x *
      (∑ y ∈ (betaY L.μ.E).erase t, (chartBaseG L c s.toNat t.toNat).coeff y.toNat *
          cohH (x - y) + cohH (x - t) -
        c (.inr (.inr (.inr 1))) * cohH (x - (L.μ.period + s))) = 0 :=
    Finset.sum_eq_zero fun x hx => by rw [hsys x hx, mul_zero]
  have hker : ∀ y ∈ (betaY L.μ.E).erase t, ∑ x ∈ betaX L.μ.E, lam x * cohH (x - y) = 0 :=
    fun y hy => leftRow_kernel hc hph _ _ hρi hκi hρ hκ h hh hσ (Finset.mem_of_mem_erase hy)
      (Finset.ne_of_mem_erase hy)
  have e1 : ∑ x ∈ betaX L.μ.E, lam x *
      (∑ y ∈ (betaY L.μ.E).erase t, (chartBaseG L c s.toNat t.toNat).coeff y.toNat *
          cohH (x - y) + cohH (x - t) -
        c (.inr (.inr (.inr 1))) * cohH (x - (L.μ.period + s))) =
      ∑ y ∈ (betaY L.μ.E).erase t, (chartBaseG L c s.toNat t.toNat).coeff y.toNat *
          (∑ x ∈ betaX L.μ.E, lam x * cohH (x - y)) +
        ∑ x ∈ betaX L.μ.E, lam x * cohH (x - t) -
        c (.inr (.inr (.inr 1))) * ∑ x ∈ betaX L.μ.E, lam x * cohH (x - (L.μ.period + s)) := by
    have h1 : ∀ x ∈ betaX L.μ.E, lam x *
        (∑ y ∈ (betaY L.μ.E).erase t, (chartBaseG L c s.toNat t.toNat).coeff y.toNat *
            cohH (x - y) + cohH (x - t) -
          c (.inr (.inr (.inr 1))) * cohH (x - (L.μ.period + s))) =
        (∑ y ∈ (betaY L.μ.E).erase t, (chartBaseG L c s.toNat t.toNat).coeff y.toNat *
            (lam x * cohH (x - y))) + lam x * cohH (x - t) -
          c (.inr (.inr (.inr 1))) * (lam x * cohH (x - (L.μ.period + s))) := by
      intro x _
      rw [mul_sub, mul_add, Finset.mul_sum]
      have : ∑ y ∈ (betaY L.μ.E).erase t, lam x *
          ((chartBaseG L c s.toNat t.toNat).coeff y.toNat * cohH (x - y)) =
          ∑ y ∈ (betaY L.μ.E).erase t, (chartBaseG L c s.toNat t.toNat).coeff y.toNat *
            (lam x * cohH (x - y)) := Finset.sum_congr rfl fun y _ => by ring
      rw [this]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_comm, ← Finset.mul_sum]
    simp only [← Finset.mul_sum]
  have hz : ∑ y ∈ (betaY L.μ.E).erase t, (chartBaseG L c s.toNat t.toNat).coeff y.toNat *
      (∑ x ∈ betaX L.μ.E, lam x * cohH (x - y)) = 0 :=
    Finset.sum_eq_zero fun y hy => by rw [hker y hy, mul_zero]
  rw [e1, hz, hS] at hsum
  linear_combination hsum

end SkewRibbonRecognition
