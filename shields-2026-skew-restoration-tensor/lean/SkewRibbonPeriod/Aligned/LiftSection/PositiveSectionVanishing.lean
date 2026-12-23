-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveSectionVanishing.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveSectionVanishing.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveSectionVanishing.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveSectionSeries
import SkewRibbonPeriod.Aligned.LiftSection.SectionVanishing

/-!
# The source vanishes at the positive section

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:positive-section`): "Every source row is solved
except the true contact row `Rq + τ`, whose residual is `l_τ Q_J/κ(J)`."

For a source profile `P_E` whose rows below `q` are solved by the lower native cap
(`[z^x] l = 0` for the rows of `E` in `(0, q)`), whose rows at and above `q` in the residue class
`τ mod q` are `q` times the rows of a diagram `J` plus `τ`, and whose columns include `q` times the
columns of `J` plus `τ`, the series `G† = g + g_τ z^τ (S(z^q) - 1)` has the residual series
`H† G† = l + l_τ z^τ (Y(z^q) S(z^q) - 1)` and solves every row of the source matrix, the contact row
`R q + τ` included, whenever `S` is a coframe of `J` at the raw labels `Y` solving all its rows.
The source matrix then has a null vector with last coordinate one, so the source Schur function
vanishes at `ψ = [z^m] H†`.

**Differs from the paper's route.** The paper reads the contact row as the one unsolved row, with
residual `l_τ Q_J/κ(J)`, and passes to `Q_J` by adjugate multiplication.  Here `φ` kills the Schur
function of `J`, so the top row of `J` is solved and the residual at the contact row vanishes; the
null vector is the kernel certificate and no adjugate is needed.

Sorry-free.
-/

namespace SkewRibbonPeriod

open PowerSeries SkewGluing MvPolynomial

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- **The source vanishes at the positive section.** -/
theorem positive_source_vanishing {mE nJ : ℕ} (PE : Profile mE) (PJ : Profile nJ) {q τ : ℕ}
    (hq : 0 < q) (hτ : 0 < τ) (hτq : τ < q) (φ : Lambda →+* K) (cJ : Fin (nJ + 1) → K)
    (hlastJ : cJ (Fin.last nJ) = 1)
    (hallJ : ∀ i : Fin (nJ + 1), ∑ j, cJ j * φ (hh (PJ.xi i - PJ.zeta j)) = 0)
    {g l : K⟦X⟧} (hg1 : constantCoeff g = 1) (hl1 : constantCoeff l = 1)
    (hldeg : ∀ k, q ≤ k → coeff k l = 0)
    (hgsupp : ∀ k : ℕ, k ≠ 0 → coeff k g ≠ 0 → (k : ℤ) ∈ Finset.univ.image PE.zeta)
    (hlrows : ∀ x ∈ Finset.univ.image PE.xi, 0 < x → x < q → coeff x.toNat l = 0)
    (hτX : (τ : ℤ) ∉ Finset.univ.image PE.xi)
    (hresX : ∀ x ∈ Finset.univ.image PE.xi, (q : ℤ) ≤ x → (q : ℤ) ∣ x - τ →
      (x - τ) / q ∈ Finset.univ.image PJ.xi)
    (hresY : ∀ y ∈ Finset.univ.image PJ.zeta, (q : ℤ) * y + τ ∈ Finset.univ.image PE.zeta) :
    evalSeries (positiveSectionH q hq.ne' τ g l (rawSeries φ) (coframeSeries PJ cJ))
      PE.schur = 0 := by
  have hq' : q ≠ 0 := hq.ne'
  have hτ' : τ ≠ 0 := hτ.ne'
  set Y := rawSeries φ with hYdef
  set S := coframeSeries PJ cJ with hSdef
  have hY1 : constantCoeff Y = 1 := constantCoeff_rawSeries φ
  have hS1 : constantCoeff S = 1 := constantCoeff_coframeSeries PJ cJ hlastJ
  have hYS1 : constantCoeff (Y * S) = 1 := by rw [map_mul, hY1, hS1, one_mul]
  set H := positiveSectionH q hq' τ g l Y S with hHdef
  set G := positiveSectionG q hq' τ g S with hGdef
  have hH0 : constantCoeff H = 1 := constantCoeff_positiveSectionH hq' hg1 hl1 hτ'
  have hG0 : constantCoeff G = 1 := constantCoeff_positiveSectionG hq' hg1 hτ'
  have hHG : H * G = positiveSectionNum q hq' τ l Y S :=
    positiveSectionH_mul_G hg1 τ (fun h => hτ' h)
  have hGsupp : ∀ k : ℕ, k ≠ 0 → coeff k G ≠ 0 → (k : ℤ) ∈ Finset.univ.image PE.zeta := by
    intro k hk hne
    rw [hGdef, coeff_positiveSectionG hq' hS1 τ k] at hne
    by_cases hg : coeff k g = 0
    · rw [hg, zero_add] at hne
      by_cases h1 : τ ≤ k
      · rw [if_pos h1] at hne
        by_cases h2 : k - τ = 0
        · rw [if_pos h2, mul_zero] at hne; exact absurd rfl hne
        · rw [if_neg h2] at hne
          by_cases h3 : q ∣ k - τ
          · rw [if_pos h3] at hne
            have h4 := exists_zeta_of_coeff_coframeSeries PJ cJ (right_ne_zero_of_mul hne)
            have h5 := hresY _ h4
            obtain ⟨m, hm⟩ := h3
            have hk' : k = τ + q * m := by omega
            have hdiv : (k - τ) / q = m := by rw [hm]; exact Nat.mul_div_cancel_left m hq
            rw [hdiv] at h4
            have : (q : ℤ) * (m : ℤ) + τ = k := by exact_mod_cast (by omega : q * m + τ = k)
            rw [hdiv] at h5
            rwa [show ((m : ℕ) : ℤ) = (m : ℤ) from rfl, this] at h5
          · rw [if_neg h3] at hne; simp at hne
      · rw [if_neg h1] at hne; exact absurd rfl hne
    · exact hgsupp k hk hg
  set c : Fin (mE + 1) → K := fun i => coeff (PE.zeta i).toNat G with hcdef
  have hGc : G = coframeSeries PE c := eq_coframeSeries_of_support PE G hGsupp
  have hlast : c (Fin.last mE) = 1 := by
    simp only [hcdef, PE.zeta_last, Int.toNat_zero]
    rw [coeff_zero_eq_constantCoeff_apply, hG0]
  have hψ : ∀ k : ℕ, evalSeries H (hh (k : ℤ)) = coeff k H := evalSeries_hh_nat hH0
  have hφ : ∀ k : ℕ, φ (hh (k : ℤ)) = coeff k Y := fun k => (coeff_rawSeries φ k).symm
  have hJcoeff : ∀ m : ℕ, coeff m (Y * S) = ∑ j, cJ j * φ (hh ((m : ℤ) - PJ.zeta j)) := by
    intro m
    have := sum_hh_eq_coeff PJ cJ φ Y hφ (m : ℤ) (by positivity)
    rw [this, Int.toNat_natCast]
  have hrow : ∀ i : Fin (mE + 1),
      ∑ j, c j * evalSeries H (hh (PE.xi i - PE.zeta j)) = 0 := by
    intro i
    have hxpos := PE.xi_pos i
    have hmem : PE.xi i ∈ Finset.univ.image PE.xi := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [sum_hh_eq_coeff PE c (evalSeries H) H hψ _ hxpos.le, ← hGc, hHG,
      coeff_positiveSectionNum hq' hYS1]
    set n := (PE.xi i).toNat with hn
    have hnx : (n : ℤ) = PE.xi i := by omega
    by_cases hnq : n < q
    · rw [hlrows _ hmem hxpos (by omega), zero_add]
      by_cases h1 : τ ≤ n
      · rw [if_pos h1]
        have h2 : n - τ ≠ 0 := by
          intro h
          apply hτX
          have : (τ : ℤ) = PE.xi i := by omega
          rw [this]
          exact hmem
        rw [if_neg h2, if_neg (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))]
        simp
      · rw [if_neg h1]
    · rw [hldeg n (by omega), zero_add]
      have h1 : τ ≤ n := by omega
      rw [if_pos h1]
      by_cases hdv : q ∣ n - τ
      · have h2 : n - τ ≠ 0 := by omega
        rw [if_neg h2, if_pos hdv, hJcoeff]
        have hdvZ : (q : ℤ) ∣ PE.xi i - τ := by
          rw [← hnx]
          exact_mod_cast hdv
        have hqx : (q : ℤ) ≤ PE.xi i := by omega
        obtain ⟨i1, -, hi1⟩ := Finset.mem_image.1 (hresX _ hmem hqx hdvZ)
        have hdiv : (((n - τ) / q : ℕ) : ℤ) = (PE.xi i - τ) / q := by
          rw [← hnx]; push_cast [Nat.cast_sub h1]; rfl
        rw [hdiv, ← hi1, hallJ i1, mul_zero]
      · rw [if_neg hdv]
        by_cases h2 : n - τ = 0
        · rw [if_pos h2]; simp
        · rw [if_neg h2]; simp
  have hM : evalSeries H PE.schur = ((jtMatrix PE.xi PE.zeta).map (evalSeries H)).det := by
    rw [schur_eq_det_jtMatrix, RingHom.map_det]; rfl
  rw [hM, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨c, fun h => ?_, ?_⟩
  · have := congrFun h (Fin.last mE)
    simp [hlast] at this
  · ext i
    have := hrow i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, jtMatrix, Matrix.of_apply,
      Pi.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end SkewRibbonPeriod
