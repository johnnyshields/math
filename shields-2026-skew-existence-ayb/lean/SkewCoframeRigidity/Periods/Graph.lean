/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Periods/Graph.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.Exchange.Setting
import SkewCoframeRigidity.Periods.OrdSchur
import SkewCoframeRigidity.Periods.KerEval

/-!
# Restriction of the ordinary ring to a point of the graph

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The periods measured by strict row
replacements» (`thm:periodic-gcd`): restriction of `ℚ[h₁, …, h_M]` to the graph `s = 0`.

For a point `p` of the physical graph, `restrictAt p` evaluates the ordinary letters
`h₁, …, h_M` at `p.h`.  It sends the ordinary Jacobi–Trudi determinant of a member of the
comparison to the Jacobi–Trudi determinant at `p`, and its kernel on `ℚ[h₁, …, h_M]` is the
ideal `(s)`: a polynomial vanishing at `p` is divisible by `s`.

Sorry-free.
-/

namespace SkewCoframeRigidity.Periods

open SkewCofactorIndependence SkewCoframeRigidity.Coframe SkewCoframeRigidity.Exchange
  MvPolynomial

variable {n : ℕ} {S : Setting n} {E : Type*} [Field E] [CharZero E]

/-- Restriction of `ℚ[h₁, …, h_M]` to the point `p` of the graph: `h_k ↦ p.h k`. -/
noncomputable def restrictAt (p : Point S E) : OrdRing S.M →ₐ[ℚ] E :=
  MvPolynomial.aeval fun i : Fin S.M => p.h (i.val + 1)

theorem restrictAt_ordLetters (p : Point S E) {k : ℕ} (hk : k ≤ S.M) :
    restrictAt p (ordLetters S.M k) = p.h k := by
  by_cases h0 : k = 0
  · subst h0; rw [ordLetters_zero, map_one, p.h_zero]
  · rw [ordLetters_of_le (by omega) hk]
    simp only [restrictAt, MvPolynomial.aeval_X]
    congr 1
    omega

theorem restrictAt_letterOf (p : Point S E) {e : ℤ} (he : e ≤ S.M) :
    restrictAt p (letterOf (ordLetters S.M) e) = letterOf p.h e := by
  by_cases hn : e < 0
  · rw [letterOf_of_neg _ hn, letterOf_of_neg _ hn, map_zero]
  · simp only [letterOf, hn, ite_false]
    exact restrictAt_ordLetters p (by omega)

/-- The restriction of the ordinary Schur polynomial of a member of the comparison is its value
at `p`. -/
theorem restrictAt_schurOf (p : Point S E) {D : BetaDiagram (n + 1)} (hD : S.IsMember D) :
    restrictAt p (schurOf (ordLetters S.M) D) = schurOf p.h D := by
  unfold schurOf
  rw [show restrictAt p (fullMatrixOf (ordLetters S.M) D).det =
    (restrictAt p : OrdRing S.M →+* E) (fullMatrixOf (ordLetters S.M) D).det from rfl,
    RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [fullMatrixOf, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  apply restrictAt_letterOf
  have := row_sub_col_le_largestLabel D i j
  have h2 := hD.span_eq
  have h3 := D.largestLabel_pos
  unfold span at h2
  omega

theorem span_pos_setting (S : Setting n) : 0 < S.M := span_pos S.A

/-- Restriction is injective on polynomials not involving `h_M`: the letters `h₁, …, h_{M-1}`
are independent at a point. -/
theorem restrictAt_injOn_top (p : Point S E) (r : OrdRing S.M)
    (hr : topVar S.M (span_pos_setting S) ∉ r.vars) (h0 : restrictAt p r = 0) : r = 0 := by
  have hinj := algebraicIndependent_iff_injective_aeval.mp p.indep
  obtain ⟨r', hr'⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range r
    (fun k : Set.Ioo 0 S.M => (⟨k.val - 1, by have := k.2.2; have := k.2.1; omega⟩ : Fin S.M))
    (fun a b hab => Subtype.ext (by
      have := congrArg Fin.val hab
      have := a.2.1; have := b.2.1; simp at *; omega))
    (fun i hi => by
      have hne : i ≠ topVar S.M (span_pos_setting S) := fun h => hr (h ▸ hi)
      refine ⟨⟨i.val + 1, ?_, ?_⟩, ?_⟩
      · omega
      · have : i.val ≠ S.M - 1 := fun h => hne (Fin.ext h)
        have := i.2
        omega
      · simp)
  rw [← hr'] at h0 ⊢
  have : MvPolynomial.aeval (fun k : Set.Ioo 0 S.M => p.h k) r' = 0 := by
    rw [← h0]
    simp only [restrictAt, MvPolynomial.aeval_rename]
    have hfun : (fun k : Set.Ioo 0 S.M => p.h k.val) =
        (fun i : Fin S.M => p.h (i.val + 1)) ∘
          (fun k : Set.Ioo 0 S.M => (⟨k.val - 1, by have := k.2.2; have := k.2.1; omega⟩ : Fin S.M)) := by
      funext k
      simp only [Function.comp_apply]
      congr 1
      have := k.2.1
      omega
    rw [hfun]
  rw [hinj (this.trans (map_zero _).symm), map_zero]

/-- A polynomial in `ℚ[h₁, …, h_M]` vanishing at a point of the graph is divisible by the
ordinary Schur polynomial `s` of `A`: the kernel of restriction to the graph is `(s)`. -/
theorem schur_dvd_of_restrictAt_eq_zero (p : Point S E) {f : OrdRing S.M}
    (hf : restrictAt p f = 0) : schurOf (ordLetters S.M) S.A ∣ f := by
  have hM : S.A.largestLabel = S.M := by
    have h1 := S.A.largestLabel_pos
    have h2 : S.M = S.A.largestLabel.toNat := rfl
    omega
  exact ker_eval_dvd (topVar S.M (span_pos_setting S)) (restrictAt p : OrdRing S.M →+* E)
    (fun r hr h0 => restrictAt_injOn_top p r hr h0)
    (schurOf_ordLetters_irreducible S.connected_A hM.le)
    (degreeOf_top_schurOf S.connected_A hM (span_pos_setting S))
    (by rw [show (restrictAt p : OrdRing S.M →+* E) _ = restrictAt p _ from rfl,
      restrictAt_schurOf p (Or.inl rfl)]; exact p.graph)
    (by exact hf)

end SkewCoframeRigidity.Periods
