-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineDeckBridge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineDeckBridge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineDeckBridge.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineDodgson
import SkewRibbonRecognition.Endpoints.FirstGradeStatement

/-!
# The coherent adjugate deck against the Jacobi--Trudi deck

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, the paragraph beginning
"Suppose now that all `K_a = 0`": the grouped cofactors `C_q(V) = ∑_{j-k=q} A_V(j,k)` of the
coherent Jacobi--Trudi matrix are, under an evaluation with `R_0 = c` and `h_ℓ = R_ℓ / c`, the
Jacobi--Trudi grouped decks `deckC` times `c^{n}`.

* `evalAdj`: the adjugate entry of the coherent matrix evaluates to `c^n` times the image of the
  Jacobi--Trudi adjugate entry.
* `groupC`: the grouped coherent cofactor at the label `q`.
* `eval_groupC`: its evaluation is `c^n` times the image of `deckC P q`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Endpoints Matrix

namespace LineTail

variable {F : Type*} [Field F] (f : GradedRing →+* F) (ψ : Lambda →+* F) (c : F)

/-- The grouped coherent cofactor `C_q = ∑_{j-k=q} A(j,k)` of a profile. -/
noncomputable def groupC {n : ℕ} (P : Profile n) (q : ℤ) : GradedRing :=
  ∑ i, ∑ j, if P.xi i - P.zeta j = q then absAdj P (P.xi i) (P.zeta j) else 0

theorem map_coherentMatrix {n : ℕ} (P : Profile n)
    (hc : ∀ ℓ : ℤ, f (coherentLetter ℓ) = c * ψ (hh ℓ)) :
    f.mapMatrix (coherentMatrix P) = c • ψ.mapMatrix (jt P) := by
  ext i j
  simp [coherentMatrix, jt, hc]

/-- The adjugate entry of the coherent matrix evaluates to `c^n` times the image of the
Jacobi--Trudi adjugate entry. -/
theorem evalAdj {n : ℕ} (P : Profile n)
    (hc : ∀ ℓ : ℤ, f (coherentLetter ℓ) = c * ψ (hh ℓ)) (a b : Fin (n + 1)) :
    f (adjugate (coherentMatrix P) a b) = c ^ n * ψ (adjugate (jt P) a b) := by
  have h1 : f (adjugate (coherentMatrix P) a b) =
      adjugate (f.mapMatrix (coherentMatrix P)) a b := by
    have := congrFun (congrFun (RingHom.map_adjugate f (coherentMatrix P)) a) b
    exact this
  rw [h1, map_coherentMatrix f ψ c P hc, adjugate_smul, ← RingHom.map_adjugate]
  simp

theorem absAdj_xi_zeta {n : ℕ} (P : Profile n) (i j : Fin (n + 1)) :
    absAdj P (P.xi i) (P.zeta j) = adjugate (coherentMatrix P) j i := by
  classical
  have hx : ∃ i', P.xi i' = P.xi i := ⟨i, rfl⟩
  have hy : ∃ l, P.zeta l = P.zeta j := ⟨j, rfl⟩
  unfold absAdj
  rw [dif_pos hx, dif_pos hy]
  have e1 : hx.choose = i := P.xi_strictAnti.injective hx.choose_spec
  have e2 : hy.choose = j := P.zeta_strictAnti.injective hy.choose_spec
  rw [e1, e2]

/-- The evaluation of the grouped coherent cofactor at `q`. -/
theorem eval_groupC {n : ℕ} (P : Profile n)
    (hc : ∀ ℓ : ℤ, f (coherentLetter ℓ) = c * ψ (hh ℓ)) (q : ℤ) :
    f (groupC P q) = c ^ n * ψ (deckC P q) := by
  unfold groupC deckC
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : P.xi i - P.zeta j = q
  · rw [if_pos h, if_pos h, absAdj_xi_zeta, evalAdj f ψ c P hc]
  · rw [if_neg h, if_neg h]; simp

/-- **The substitution `h_ℓ ↦ R_ℓ / R_0`.**  An evaluation `f` of the coherent letters with
`f ρ = c ≠ 0` factors through a ring map `ψ : Λ → F` with `f R_ℓ = c ψ(h_ℓ)` for every `ℓ`. -/
theorem exists_psi [CharZero F] (hc0 : c ≠ 0) (hρ : f (Polynomial.C (MvPolynomial.X none)) = c) :
    ∃ ψ : Lambda →+* F, ∀ ℓ : ℤ, f (coherentLetter ℓ) = c * ψ (hh ℓ) := by
  refine ⟨MvPolynomial.eval₂Hom (Rat.castHom F)
    (fun k : ℕ+ => f (Polynomial.X * Polynomial.C (MvPolynomial.X (some k))) / c), fun ℓ => ?_⟩
  by_cases hneg : ℓ < 0
  · simp [coherentLetter, hneg]
  by_cases h0 : ℓ = 0
  · subst h0; simp [coherentLetter, hρ]
  · have hpos : 0 < ℓ := by omega
    obtain ⟨k, rfl⟩ : ∃ k : ℕ+, ℓ = (k : ℤ) := ⟨⟨ℓ.toNat, by omega⟩, by simp; omega⟩
    rw [hh_pnat]
    simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    rw [mul_div_cancel₀ _ hc0]
    simp only [coherentLetter, hneg, h0, dite_false, map_mul]
    have : (⟨(((k : ℕ) : ℤ)).toNat, by omega⟩ : ℕ+) = k := PNat.eq (by simp)
    rw [this]

end LineTail

end SkewRibbonRecognition
