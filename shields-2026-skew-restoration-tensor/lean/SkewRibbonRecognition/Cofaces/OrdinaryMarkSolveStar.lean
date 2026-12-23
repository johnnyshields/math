-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryMarkSolveStar.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryMarkSolveStar.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryMarkSolveStar.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryMarkSolveActual
import SkewRibbonRecognition.Comparison.LandingGradient4Phases

/-!
# The opposite-end returned normalization

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:coface-data`, `ph:transpose`): the normalization
`g_t^* = Γ / A_{v,t}(W)` of the opposite field, `Γ = A_{s,t}(W)`.

The opposite field of an ordinary finer `J = μ.E` is the finer `J* = μ.rotate.E` of the half-turn,
a legal case-(a) mark with phases `(v - t, v - s)` (`s* = v - t`).  A half-turn exchanges rows and
columns and reverses both, so the signed cofactor of the half-turn at `(x, y)` is that of the
original at `(N - y, N - x)` (`keyedAdj_rotate`).  Applying the one-period mark solve to the
half-turn then gives the coordinate `G*_{v-s}` of `J*` as `Γ / A_{v,t}(W)`
(`ordinary_mark_solve_star`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing SkewRibbonRecognition.Comparison

/-- **The cofactor of a half-turn.**  The signed cofactor of `P*` at the beta values `(x, y)` is
that of `P` at `(N - y, N - x)`. -/
theorem keyedAdj_rotate {n : ℕ} (P : Profile n) (x y : ℤ) :
    keyedAdj P.rotate x y = keyedAdj P (P.xi 0 - y) (P.xi 0 - x) := by
  classical
  have hmat : jtMatrix P.rotate 0 = ((jtMatrix P 0).transpose).submatrix
      (Fin.revPerm : Equiv.Perm (Fin (n + 1)))
      (Fin.revPerm : Equiv.Perm (Fin (n + 1))) := by
    ext i j
    simp [Comparison.jtMatrix, Profile.xi_rotate, Profile.zeta_rotate]
  have hadj : ∀ a b : Fin (n + 1), adjugate (jtMatrix P.rotate 0) a b =
      adjugate (jtMatrix P 0) b.rev a.rev := by
    intro a b
    rw [hmat, adjugate_submatrix_equiv_self (Fin.revPerm : Fin (n + 1) ≃ Fin (n + 1)),
      ← adjugate_transpose]
    rfl
  unfold keyedAdj
  have hxr : (∃ i, P.rotate.xi i = x) ↔ ∃ j, P.zeta j = P.xi 0 - x := by
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i.rev, by rw [Profile.xi_rotate] at hi; omega⟩
    · rintro ⟨j, hj⟩
      exact ⟨j.rev, by rw [Profile.xi_rotate, Fin.rev_rev]; omega⟩
  have hyr : (∃ j, P.rotate.zeta j = y) ↔ ∃ i, P.xi i = P.xi 0 - y := by
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i.rev, by rw [Profile.zeta_rotate] at hi; omega⟩
    · rintro ⟨j, hj⟩
      exact ⟨j.rev, by rw [Profile.zeta_rotate, Fin.rev_rev]; omega⟩
  by_cases hx : ∃ i, P.rotate.xi i = x
  · by_cases hy : ∃ j, P.rotate.zeta j = y
    · have hx' := hxr.mp hx
      have hy' := hyr.mp hy
      rw [dite_eq_left hx, dite_eq_left hy, dite_eq_left hy', dite_eq_left hx', hadj]
      have e1 : hx.choose.rev = hx'.choose := P.zeta_strictAnti.injective (by
        have h := hx.choose_spec
        rw [Profile.xi_rotate] at h
        rw [hx'.choose_spec]; omega)
      have e2 : hy.choose.rev = hy'.choose := P.xi_strictAnti.injective (by
        have h := hy.choose_spec
        rw [Profile.zeta_rotate] at h
        rw [hy'.choose_spec]; omega)
      rw [e1, e2]
    · have hy' := mt hyr.mpr hy
      rw [dite_eq_left hx, dite_eq_right hy, dite_eq_right hy']
  · have hx' := mt hxr.mpr hx
    by_cases hy : ∃ j, P.rotate.zeta j = y
    · rw [dite_eq_right hx, dite_eq_left (hyr.mp hy), dite_eq_right hx']
    · rw [dite_eq_right hx, dite_eq_right (mt hyr.mpr hy)]

/-- The signed cofactor of a diagram is unchanged by translation. -/
theorem diagramAdj_translate {D : Diagram} (hD : IsConnectedSkew D) (v : ℤ × ℤ) (x y : ℤ) :
    diagramAdj (translate v D) x y = diagramAdj D x y := by
  unfold diagramAdj
  rw [cellProfile_translate hD]

/-- The signed cofactor of the half-turn of a connected diagram. -/
theorem diagramAdj_rotate {D : Diagram} (hD : IsConnectedSkew D) (x y : ℤ) :
    diagramAdj (rotate D) x y = diagramAdj D (span D - y) (span D - x) := by
  unfold diagramAdj
  rw [cellProfile_rotate hD, span_eq_xi_zero hD]
  exact keyedAdj_rotate _ x y

section Actual

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty)
include hl hc hph hW

/-- **The opposite-end returned normalization.**  The coordinate of the half-turn `J* = μ.rotate.E`
at its column `v - s` is `g_t^* = Γ / A_{v,t}(W)`, with `A_{v,t}(W) ≠ 0`. -/
theorem ordinary_mark_solve_star :
    markCofactor μ.W μ.width t ≠ 0 ∧
      mixedGt μ.rotate.E (μ.widthZ - s) = upperNormalizer μ.W s t μ.width := by
  have hWc := pivot_connected_W hl hc hph hW
  have hl' : μ.rotate.IsLegal := MarkedInner.isLegal_rotate hl
  have hc' : μ.rotate.case = .a := by
    change μ.case.rotate = .a
    rw [hc]; rfl
  have hph' := isPhases_rotate (⟨hl, hW⟩ : μ.IsLegalNonempty) hph
  have hW' : μ.rotate.W.Nonempty := MarkedInner.rotate_W_nonempty hW
  obtain ⟨hA, hG, -⟩ := ordinary_mark_solve hl' hc' hph' hW'
  have hspanU : span μ.upper = μ.width := by
    change span (translate μ.v μ.W) = span μ.W
    exact span_translate _
  have hcof : ∀ x y : ℤ, markCofactor μ.rotate.W x y = markCofactor μ.W (μ.widthZ - y)
      (μ.widthZ - x) := by
    intro x y
    change diagramAdj (rotate μ.upper) x y = _
    have hU : IsConnectedSkew μ.upper := isConnectedSkew_translate _ hWc
    rw [diagramAdj_rotate hU, hspanU]
    change diagramAdj (translate μ.v μ.W) _ _ = _
    rw [diagramAdj_translate hWc]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hcof] at hA
    have h : markCofactor μ.W μ.widthZ t ≠ 0 := by simpa using hA
    exact h
  · rw [hG]
    unfold lowerNormalizer upperNormalizer markGamma
    rw [hcof, hcof]
    simp
    rfl

end Actual

end SkewRibbonRecognition
