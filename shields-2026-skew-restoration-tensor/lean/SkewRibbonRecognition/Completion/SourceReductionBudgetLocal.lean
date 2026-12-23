-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionBudgetLocal.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionBudgetLocal.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionBudgetLocal.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionBudgetOrd

/-!
# The local ring at the prime `A` and the unconditional pivot budget

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "Moving pivots and their
weighted budget"): `𝒪_A` is the local ring of the spectator polynomial ring at the prime `A`; only
polynomials not divisible by `A` are units.  `localAtPrime P` is the subring of the fraction field of
`Λ` of fractions with denominator not divisible by the prime `P`.  The coefficient of `Z_k` in
`rt:principal-pivot-budget` is `ε_k B^{k-1} 𝒲`, which `A` does not divide
(`pivot_not_dvd_B`, `pivot_not_dvd_wronskian`), so it is a unit of `𝒪_A` and the first bound holds
with no further hypothesis (`ord_pivot_top_good_local`).  No relation between `A` and `C` is used,
so the bound stands when `A ∣ C` with any multiplicity.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp SkewGluing SkewRibbonRecognition.Comparison

section localRing

/-- The local ring at a prime `P` of `Λ`, inside the fraction field. -/
noncomputable def localAtPrime (P : Lambda) (hP : Prime P) : Subring (FractionRing Lambda) where
  carrier := {x | ∃ a s : Lambda, ¬ P ∣ s ∧
    x = algebraMap Lambda (FractionRing Lambda) a / algebraMap Lambda (FractionRing Lambda) s}
  mul_mem' := by
    rintro _ _ ⟨a, s, hs, rfl⟩ ⟨a', s', hs', rfl⟩
    refine ⟨a * a', s * s', fun h => ?_, by rw [map_mul, map_mul]; field_simp⟩
    rcases hP.dvd_or_dvd h with h | h
    · exact hs h
    · exact hs' h
  one_mem' := ⟨1, 1, fun h => hP.not_unit (isUnit_of_dvd_one h), by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, s, hs, rfl⟩ ⟨a', s', hs', rfl⟩
    have h0 : s ≠ 0 := fun h => hs (h ▸ dvd_zero P)
    have h0' : s' ≠ 0 := fun h => hs' (h ▸ dvd_zero P)
    have n0 : algebraMap Lambda (FractionRing Lambda) s ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective Lambda (FractionRing Lambda))).2 h0
    have n0' : algebraMap Lambda (FractionRing Lambda) s' ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective Lambda (FractionRing Lambda))).2 h0'
    refine ⟨a * s' + a' * s, s * s', fun h => ?_, ?_⟩
    · rcases hP.dvd_or_dvd h with h | h
      · exact hs h
      · exact hs' h
    · simp only [map_add, map_mul]; field_simp
  zero_mem' := ⟨0, 1, fun h => hP.not_unit (isUnit_of_dvd_one h), by simp⟩
  neg_mem' := by
    rintro _ ⟨a, s, hs, rfl⟩
    exact ⟨-a, s, hs, by rw [map_neg, neg_div]⟩

variable {P : Lambda} (hP : Prime P)

theorem alg_mem_localAtPrime (a : Lambda) :
    algebraMap Lambda (FractionRing Lambda) a ∈ localAtPrime P hP :=
  ⟨a, 1, fun h => hP.not_unit (isUnit_of_dvd_one h), by simp⟩

theorem alg_inv_mem_localAtPrime {s : Lambda} (hs : ¬ P ∣ s) :
    (algebraMap Lambda (FractionRing Lambda) s)⁻¹ ∈ localAtPrime P hP :=
  ⟨1, s, hs, by simp⟩

end localRing

section ordLocal

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty)

include hl hc hph hW in
/-- **The first bound of `rt:principal-pivot-budget`**, with `𝒪_A` the local ring at the prime
`A = s_W`. -/
theorem ord_pivot_top_good_local [CharZero (FractionRing Lambda)] {M : ℕ}
    (q : Fin M → MvPolynomial (Fin M) (FractionRing Lambda))
    (hqw : ∀ k : Fin M, WDeg (wPiv (M := M)) (wPiv k) (q k))
    (hqe : ∀ k : Fin M, MvPolynomial.aeval q
      (coord (fun j : Fin M => pivIdx μ.period μ.width j)
        (insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t ((k : ℕ) + 1))) =
      MvPolynomial.C (algebraMap Lambda (FractionRing Lambda)
        (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)))) * MvPolynomial.X k) :
    ∀ k : Fin M, GoodAt
      (localAtPrime (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)))
        (pivot_A_prime hl hc hph hW))
      (algebraMap Lambda (FractionRing Lambda)
        (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))))
      (algebraMap Lambda (FractionRing Lambda) (jtDet hh (cutBm μ) (cutCm μ))) ((k : ℕ) + 1)
      (MvPolynomial.rename (fun i : Fin M => (i : ℕ) + 1)
        (ztop (wPiv (M := M)) (wPiv k) (q k))) := by
  set Ap := jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)) with hAp
  have hPr : Prime Ap := pivot_A_prime hl hc hph hW
  have hCne : jtDet hh (cutBm μ) (cutCm μ) ≠ 0 := by
    intro h
    apply eHC hl hc hph hW
    rw [jtDet_hΛ_eq, h, map_zero]
  refine ord_pivot_top_good hl hc hph hW (O := localAtPrime Ap hPr) ?_ ?_ ?_ q hqw hqe
  · intro x
    have : (x : FractionRing Lambda) = algebraMap Lambda (FractionRing Lambda) (MvPolynomial.C x) := by
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℚ Lambda (FractionRing Lambda)]
      exact (eq_ratCast (algebraMap ℚ (FractionRing Lambda)) x).symm
    rw [this]
    exact alg_mem_localAtPrime hPr _
  · intro n _
    exact alg_mem_localAtPrime hPr _
  · intro k
    set Bd := jtDet hh (cutBp μ) (cutCp μ t)
    set W := Bd * dh (ordWidth hl hc hph hW) Ap - Ap * dh (ordWidth hl hc hph hW) Bd
    set Cd := jtDet hh (cutBm μ) (cutCm μ)
    have hpc : pivotCoeff (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t (ordWidth hl hc hph hW)
        ((k : ℕ) + 1) = Cd ^ ((k : ℕ) + 1) *
          ((-1) ^ (((k : ℕ) + 1) * ((cutBp μ).card + (cutBm μ).card)) * Bd ^ (k : ℕ) * W) := by
      unfold pivotCoeff; simp only [Nat.add_sub_cancel]; ring
    set u : Lambda := (-1) ^ (((k : ℕ) + 1) * ((cutBp μ).card + (cutBm μ).card)) * Bd ^ (k : ℕ) * W
      with hu
    have hnd : ¬ Ap ∣ u := by
      intro h
      rcases hPr.dvd_or_dvd h with h | h
      · rcases hPr.dvd_or_dvd h with h | h
        · exact hPr.not_isUnit (isUnit_of_dvd_unit h (IsUnit.pow _ isUnit_one.neg))
        · exact pivot_not_dvd_B hl hc hph hW (hPr.dvd_of_dvd_pow h)
      · exact pivot_not_dvd_wronskian hl hc hph hW h
    have hCn : algebraMap Lambda (FractionRing Lambda) Cd ^ ((k : ℕ) + 1) ≠ 0 :=
      pow_ne_zero _ ((map_ne_zero_iff _ (IsFractionRing.injective Lambda (FractionRing Lambda))).2
        hCne)
    have hdiv : algebraMap Lambda (FractionRing Lambda)
        (pivotCoeff (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t (ordWidth hl hc hph hW)
          ((k : ℕ) + 1)) /
        algebraMap Lambda (FractionRing Lambda) Cd ^ ((k : ℕ) + 1) =
        algebraMap Lambda (FractionRing Lambda) u := by
      rw [hpc, map_mul, map_pow]
      field_simp
    rw [hdiv]
    exact ⟨alg_mem_localAtPrime hPr u, alg_inv_mem_localAtPrime hPr hnd⟩

end ordLocal

end SkewRibbonRecognition
