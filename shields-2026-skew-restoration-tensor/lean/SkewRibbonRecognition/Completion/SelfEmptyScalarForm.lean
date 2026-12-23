-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SelfEmptyScalarForm.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SelfEmptyScalarForm.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SelfEmptyScalarForm.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SelfEmptySum
import SkewRibbonRecognition.Endpoints.CofactorDuality

/-!
# The global scalar of an empty self-rotational finer in the chart alphabet

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-empty-scalar`: with `M = span V` and
`Q = M r - w`,

`𝒢_Q(V ∘ J) = (det N)² ∑_{i,j < M} ψ(𝒜_V(M - i, 0)) C_{M-i, M-j} ψ(𝒜_V(M, j))`

in the chart alphabet, where `C_{nm}` is the chart kernel `kerC` and `ψ : Λ → F` sends `h_n` to
`φ_n`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix Finset

section scalar

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) (hph : μ.HasPhases 0 0)
  {V : Diagram}

set_option maxHeartbeats 1600000 in
theorem scalar_phi_form (hW : μ.W = ∅) (hV : IsConnectedSkew V) {t : ℤ × ℤ}
    (ht : μ.E = translate t (rotate μ.E)) {L w : ℕ} (hw0 : 0 < w) (hw : w < span μ.E)
    {g q : ℕ → ℕ → FractionRing Lambda} {φ : ℕ → FractionRing Lambda}
    (hrec : ChartRecurrence (span μ.E) L (chartC μ.E) (chartD μ.E) (fun n => hΛ (n : ℤ)) φ g q)
    (hML : 2 * span V ≤ L + 1) :
    algebraMap Lambda (FractionRing Lambda)
        (diagramGlobalScalar (μ.compose V) ((span V : ℤ) * μ.period - w)) =
      (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ 0) (cutCm μ) (span V) rfl
          (eCM_cardH hl hc hph V)).det ^ 2 *
        ∑ i ∈ range (span V), ∑ j ∈ range (span V),
          psiOf (chartPhi φ) (diagramAdj V ((span V : ℤ) - i) 0) *
            kerC (span μ.E) w (chartD μ.E) (chartC μ.E) (chartPhi φ) q g (span V - i)
              (span V - j) *
            psiOf (chartPhi φ) (diagramAdj V (span V) j) := by
  obtain ⟨y0, hy0⟩ := exists_port_y0 hV
  obtain ⟨x0, hx0⟩ := exists_port_x0 hV
  rw [e_globalScalar_adjZ hl hc hph hW hV _ y0 hy0 x0 hx0]
  congr 1
  have hsL : span V ≤ L := by omega
  have h1 : ∀ x y : Fin (betaX V).card,
      adjugate (eZ hl hc hph (V := V)) y0 x *
        eKernelH hl hc hph (V := V) (eRaisedH hl hc hph (V := V)
          ((span V : ℤ) * μ.period - w)) x y *
        adjugate (eZ hl hc hph (V := V)) y x0 =
      psiOf (chartPhi φ) (diagramAdj V (portXs V x) 0) *
        kerC (span μ.E) w (chartD μ.E) (chartC μ.E) (chartPhi φ) q g (portXs V x)
          (span V - portYs V y) *
        psiOf (chartPhi φ) (diagramAdj V (span V) (portYs V y)) := by
    intro x y
    rw [adjZ_left hl hc hph hW hV ht hrec hsL y0 x hy0,
      adjZ_right hl hc hph hW hV ht hrec hsL x0 y hx0,
      chain_kerC hl hc hph hW hV ht hw0 hw hrec (by omega) x y (portXs_pos hV x)
        (portYs_lt hV y) (by have := portXs_le hV x; omega)]
  simp only [h1]
  rw [sum_portsX hV (fun e => ∑ y : Fin (betaX V).card,
      psiOf (chartPhi φ) (diagramAdj V e 0) *
        kerC (span μ.E) w (chartD μ.E) (chartC μ.E) (chartPhi φ) q g e (span V - portYs V y) *
        psiOf (chartPhi φ) (diagramAdj V (span V) (portYs V y)))]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [sum_portsY hV (fun e' =>
      psiOf (chartPhi φ) (diagramAdj V ((span V - i : ℕ) : ℤ) 0) *
        kerC (span μ.E) w (chartD μ.E) (chartC μ.E) (chartPhi φ) q g (span V - i)
          (span V - e') * psiOf (chartPhi φ) (diagramAdj V (span V) e'))]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have : ((span V - i : ℕ) : ℤ) = (span V : ℤ) - i := by
        have := Finset.mem_range.mp hi; omega
      rw [this]
    · intro e he
      rw [show diagramAdj V (span V) e = 0 from
        keyedAdj_eq_zero_of_not_col _ (fun ⟨j, hj⟩ => he (Finset.mem_image.mpr
          ⟨j, Finset.mem_univ _, hj⟩))]
      simp
  · intro e he
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [show diagramAdj V e 0 = 0 from
      keyedAdj_eq_zero_of_not_row _ (fun ⟨j, hj⟩ => he (Finset.mem_image.mpr
        ⟨j, Finset.mem_univ _, hj⟩))]
    simp

end scalar

end SkewRibbonRecognition
