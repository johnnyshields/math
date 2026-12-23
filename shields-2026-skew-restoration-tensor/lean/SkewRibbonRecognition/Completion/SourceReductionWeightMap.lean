-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionWeightMap.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionWeightMap.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionWeightMap.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionWeightCoord

/-!
# The coordinate map `Λ → K[z]`

For an injective family `π : Fin M → ℕ+` of pivot letters, `coord π` is the `ℚ`-algebra map from
`Λ` to the polynomial ring in the variables `z_k` over the fraction field `K` of `Λ`, sending the
pivot letter `h_{π k}` to `z_k` and every other letter `h_n` to the constant `h_n`.  The weight
`wsig π wf` gives the letter `h_{π k}` the weight `wf k` and every other letter weight zero.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial SkewGluing Finsupp

section map

variable {M : ℕ} (π : Fin M → ℕ+) (hπ : Function.Injective π)

/-- The image of the letter `h_n`. -/
noncomputable def coordFun (n : ℕ+) : MvPolynomial (Fin M) (FractionRing Lambda) := by
  classical exact if h : ∃ k, π k = n then MvPolynomial.X h.choose
    else MvPolynomial.C (algebraMap Lambda (FractionRing Lambda) (MvPolynomial.X n))

/-- **The coordinate map**: pivot letters become variables, all other letters constants. -/
noncomputable def coord : Lambda →ₐ[ℚ] MvPolynomial (Fin M) (FractionRing Lambda) :=
  MvPolynomial.aeval (coordFun π)

/-- The constant embedding `Λ → K ⊆ K[z]`. -/
noncomputable def cst : Lambda →ₐ[ℚ] MvPolynomial (Fin M) (FractionRing Lambda) :=
  (IsScalarTower.toAlgHom ℚ (FractionRing Lambda) (MvPolynomial (Fin M) (FractionRing Lambda))).comp
    (IsScalarTower.toAlgHom ℚ Lambda (FractionRing Lambda))

theorem cst_apply (p : Lambda) :
    cst (M := M) p = MvPolynomial.C (algebraMap Lambda (FractionRing Lambda) p) := by
  simp [cst, MvPolynomial.algebraMap_eq]

/-- The weight of the letter `h_n`: `wf k` on the pivot `π k`, zero elsewhere. -/
noncomputable def wsig (wf : Fin M → ℕ) (n : ℕ+) : ℕ := by
  classical exact if h : ∃ k, π k = n then wf h.choose else 0

include hπ

theorem coordFun_pi (k : Fin M) : coordFun π (π k) = MvPolynomial.X k := by
  have h : ∃ j, π j = π k := ⟨k, rfl⟩
  unfold coordFun
  rw [dif_pos h, hπ h.choose_spec]

theorem coordFun_other {n : ℕ+} (h : ∀ k, π k ≠ n) :
    coordFun π n = cst (MvPolynomial.X n) := by
  have h' : ¬ ∃ k, π k = n := fun ⟨k, hk⟩ => h k hk
  unfold coordFun
  rw [dif_neg h', cst_apply]

theorem wsig_pi (wf : Fin M → ℕ) (k : Fin M) : wsig π wf (π k) = wf k := by
  have h : ∃ j, π j = π k := ⟨k, rfl⟩
  unfold wsig
  rw [dif_pos h, hπ h.choose_spec]

theorem wsig_other (wf : Fin M → ℕ) {n : ℕ+} (h : ∀ k, π k ≠ n) : wsig π wf n = 0 := by
  have h' : ¬ ∃ k, π k = n := fun ⟨k, hk⟩ => h k hk
  unfold wsig
  rw [dif_neg h']

omit hπ in
theorem aeval_congr_support {T : Type*} [CommRing T] [Algebra ℚ T] (g g' : ℕ+ → T) {p : Lambda}
    (h : ∀ d ∈ p.support, ∀ n ∈ d.support, g n = g' n) :
    MvPolynomial.aeval g p = MvPolynomial.aeval g' p := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq]
  refine Finset.sum_congr rfl fun d hd => ?_
  congr 1
  exact Finset.prod_congr rfl fun n hn => by rw [h d hd n hn]

/-- A polynomial without pivot letters has constant image. -/
theorem coord_eq_cst {p : Lambda} (hp : ∀ d ∈ p.support, ∀ k, d (π k) = 0) :
    coord π p = cst p := by
  have hc : cst (M := M) = MvPolynomial.aeval (fun n => cst (M := M) (MvPolynomial.X n)) :=
    MvPolynomial.aeval_unique _
  conv_rhs => rw [hc]
  unfold coord
  refine aeval_congr_support _ _ fun d hd n hn => ?_
  apply coordFun_other π hπ
  intro k hk
  subst hk
  exact (Finsupp.mem_support_iff.1 hn) (hp d hd k)

/-- A polynomial without pivot letters of index at least `n` has an image involving only the
variables of index below `n`. -/
theorem coord_varsLt {p : Lambda} {n : ℕ}
    (hp : ∀ d ∈ p.support, ∀ k : Fin M, n ≤ (k : ℕ) → d (π k) = 0) :
    VarsLt n (coord π p) := by
  classical
  unfold coord
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine VarsLt.sum _ _ fun d hd => ?_
  refine VarsLt.mul ?_ (VarsLt.prod _ _ fun m hm => VarsLt.pow ?_ _)
  · rw [IsScalarTower.algebraMap_apply ℚ (FractionRing Lambda), MvPolynomial.algebraMap_eq]
    exact VarsLt.const _ _
  · by_cases h : ∃ k, π k = m
    · unfold coordFun
      rw [dif_pos h]
      refine VarsLt.X _ ?_
      by_contra hlt
      push Not at hlt
      have := hp d hd h.choose hlt
      rw [h.choose_spec] at this
      exact (Finsupp.mem_support_iff.1 hm) this
    · unfold coordFun
      rw [dif_neg h]; exact VarsLt.const _ _

/-- A polynomial of weight at most `k` for `wsig` has an image of weight at most `k` for `wf`. -/
theorem coord_wdeg (wf : Fin M → ℕ) {p : Lambda} {k : ℕ} (hp : WDeg (wsig π wf) k p) :
    WDeg wf k (coord π p) := by
  have hq : ∀ n, WDeg wf (wsig π wf n) (coordFun π n) := by
    intro n
    by_cases h : ∃ j, π j = n
    · have h1 : coordFun π n = MvPolynomial.X h.choose := by
        unfold coordFun; rw [dif_pos h]
      have h2 : wsig π wf n = wf h.choose := by
        unfold wsig; rw [dif_pos h]
      rw [h1, h2]
      exact WDeg.var _
    · have h1 : coordFun π n =
          MvPolynomial.C (algebraMap Lambda (FractionRing Lambda) (MvPolynomial.X n)) := by
        unfold coordFun; rw [dif_neg h]
      have h2 : wsig π wf n = 0 := by
        unfold wsig; rw [dif_neg h]
      rw [h1, h2]
      exact WDeg.const _

  have := WDeg.aeval_alg hp (coordFun π) hq
  exact this

end map

end SkewRibbonRecognition
