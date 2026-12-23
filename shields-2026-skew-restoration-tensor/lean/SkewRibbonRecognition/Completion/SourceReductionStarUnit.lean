-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionStarUnit.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionStarUnit.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionStarUnit.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionPivotPrime
import SkewRibbonRecognition.Completion.SourceReductionBudgetLocal
import SkewRibbonRecognition.Completion.SourceReductionStarMark

/-!
# The surviving extreme multiplier is an `A`-unit

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "All four channels and the
tail observation"): the coefficient that survives the reduction at `A` is
`ε_{xy} 𝒲 / B^{d+2}`, "a nonzero `A`-unit".  With `rt:mark-wronskian`,
`𝒲 = ε B² L_W R_W`, so this is a sign times `L_W R_W / B^d`; since `A ∤ 𝒲` and `A ∤ B`
(`pivot_not_dvd_wronskian`, `pivot_not_dvd_B`), it and its inverse lie in the local ring
`𝒪_A = localAtPrime A` (`ordinary_extreme_unit`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

section generic

variable {P : Lambda} (hP : Prime P)

/-- A fraction whose numerator and denominator are both prime to `P` is a unit of `𝒪_P`. -/
theorem local_unit_div {a s : Lambda} (ha : ¬ P ∣ a) (hs : ¬ P ∣ s) :
    algebraMap Lambda (FractionRing Lambda) a / algebraMap Lambda (FractionRing Lambda) s ∈
        localAtPrime P hP ∧
      (algebraMap Lambda (FractionRing Lambda) a /
        algebraMap Lambda (FractionRing Lambda) s)⁻¹ ∈ localAtPrime P hP :=
  ⟨⟨a, s, hs, rfl⟩, ⟨s, a, ha, by rw [inv_div]⟩⟩

/-- `ε W / B^{n+2}` is an `𝒪_P`-unit when `P ∤ W`, `P ∤ B` and `ε` is a unit. -/
theorem extreme_coeff_unit {W B ε : Lambda} (hW : ¬ P ∣ W) (hB : ¬ P ∣ B) (hε : IsUnit ε)
    (n : ℕ) :
    algebraMap Lambda (FractionRing Lambda) (ε * W) /
        algebraMap Lambda (FractionRing Lambda) (B ^ (n + 2)) ∈ localAtPrime P hP ∧
      (algebraMap Lambda (FractionRing Lambda) (ε * W) /
        algebraMap Lambda (FractionRing Lambda) (B ^ (n + 2)))⁻¹ ∈ localAtPrime P hP := by
  refine local_unit_div hP ?_ ?_
  · intro h
    rcases hP.dvd_or_dvd h with h | h
    · exact hP.not_unit (isUnit_of_dvd_unit h hε)
    · exact hW h
  · intro h
    exact hB (hP.dvd_of_dvd_pow h)

/-- The algebra of the surviving extreme: from `𝒲 = ε B² L R` and `ε² = 1`, the coefficient
`e L R / B^n` is `ε e 𝒲 / B^{n+2}`, a unit of `𝒪_P` when `P ∤ 𝒲` and `P ∤ B`. -/
theorem extreme_core {Bd Wr ε e : Lambda} {L R : FractionRing Lambda} (hBd : ¬ P ∣ Bd)
    (hWr : ¬ P ∣ Wr) (hB0 : algebraMap Lambda (FractionRing Lambda) Bd ≠ 0) (hε : ε * ε = 1)
    (he : IsUnit e)
    (hwr : algebraMap Lambda (FractionRing Lambda) Wr =
      algebraMap Lambda (FractionRing Lambda) ε * algebraMap Lambda (FractionRing Lambda) Bd ^ 2 *
        L * R) (n : ℕ) :
    algebraMap Lambda (FractionRing Lambda) e * L * R /
        algebraMap Lambda (FractionRing Lambda) (Bd ^ n) ∈ localAtPrime P hP ∧
      (algebraMap Lambda (FractionRing Lambda) e * L * R /
        algebraMap Lambda (FractionRing Lambda) (Bd ^ n))⁻¹ ∈ localAtPrime P hP := by
  have hεu : IsUnit ε := isUnit_iff_exists_inv.2 ⟨ε, hε⟩
  have hsq : algebraMap Lambda (FractionRing Lambda) ε *
      algebraMap Lambda (FractionRing Lambda) ε = 1 := by
    rw [← map_mul, hε, map_one]
  have key : algebraMap Lambda (FractionRing Lambda) e * L * R /
      algebraMap Lambda (FractionRing Lambda) (Bd ^ n) =
      algebraMap Lambda (FractionRing Lambda) (e * ε * Wr) /
        algebraMap Lambda (FractionRing Lambda) (Bd ^ (n + 2)) := by
    simp only [map_mul, map_pow]
    rw [hwr]
    generalize algebraMap Lambda (FractionRing Lambda) ε = E at hsq
    generalize algebraMap Lambda (FractionRing Lambda) Bd = B at hB0
    generalize algebraMap Lambda (FractionRing Lambda) e = F
    field_simp
    linear_combination (-(F * L * R * B ^ (n + 2))) * hsq
  rw [key]
  exact extreme_coeff_unit hP (W := Wr) (B := Bd) (ε := e * ε) hWr hBd (he.mul hεu) n

end generic

section ordinary

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty)

include hl hc hph hW

/-- **The extreme multiplier is an `A`-unit** (`rt:principal-star`).  At the ordinary finer there
are labels `p`, `q` of the values `v` and `0` such that, for every unit sign `e` of `Λ` and
every `n`, the coefficient `e L_W R_W / B^n` of the surviving extreme (with `e` standing for the
insertion sign times the sign in front of the local pair) is a unit of `𝒪_A`, `A = s_W`. -/
theorem ordinary_extreme_unit (e : Lambda) (he : IsUnit e) (n : ℕ) :
    ∃ p q : Fin (cutBp μ).card ⊕ Unit,
      markRowLab (Bp := cutBp μ) s p = μ.width ∧
      markColLab (ordinaryNativeData hl hc hph hW).hcp t q = 0 ∧
      algebraMap Lambda (FractionRing Lambda) e *
          markLW (ordinaryNativeData hl hc hph hW).hcp (s := s) p *
          markRW (ordinaryNativeData hl hc hph hW).hcp (t := t) q /
        algebraMap Lambda (FractionRing Lambda) (jtDet hh (cutBp μ) (cutCp μ t) ^ n) ∈
        localAtPrime (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)))
          (pivot_A_prime hl hc hph hW) ∧
      (algebraMap Lambda (FractionRing Lambda) e *
          markLW (ordinaryNativeData hl hc hph hW).hcp (s := s) p *
          markRW (ordinaryNativeData hl hc hph hW).hcp (t := t) q /
        algebraMap Lambda (FractionRing Lambda) (jtDet hh (cutBp μ) (cutCp μ t) ^ n))⁻¹ ∈
        localAtPrime (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)))
          (pivot_A_prime hl hc hph hW) := by
  obtain ⟨p, q, hp, hq, hwr, -⟩ := ordinary_mark_wronskian hl hc hph hW
  refine ⟨p, q, hp, hq, ?_⟩
  have hinj := IsFractionRing.injective Lambda (FractionRing Lambda)
  have hBne : jtDet hh (cutBp μ) (cutCp μ t) ≠ 0 := fun h => by
    have := ordinary_B_ne_zero hl hc hph hW
    rw [jtDet_hΛ_eq, h, map_zero] at this
    exact this rfl
  exact extreme_core (pivot_A_prime hl hc hph hW) (pivot_not_dvd_B hl hc hph hW)
    (pivot_not_dvd_wronskian hl hc hph hW) ((map_ne_zero_iff _ hinj).2 hBne)
    (by simpa using markSign_sq (cutBp μ) (cutCp μ t) s t) he (by simpa [map_sub, map_mul] using hwr) n

end ordinary

end SkewRibbonRecognition
