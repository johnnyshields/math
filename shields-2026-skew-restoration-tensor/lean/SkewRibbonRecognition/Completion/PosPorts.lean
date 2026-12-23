-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosPorts.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosPorts.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosPorts.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosAdjPsi
import SkewRibbonRecognition.Completion.PosGlobal2

/-!
# Sums over the ports as sums over `i, j < M`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width": the double sum over the coarse ports of a function of the port positions is the
sum over `i, j < M` of `f (M - i) (M - j)`, because the keyed adjugate vanishes off the beta lists
(`ports_double_sum`, `ports_single_sumX`, `ports_single_sumY`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Finset

section ports2

variable {V : Diagram} (hV : IsConnectedSkew V)

include hV

theorem adj_row_zero (e : ℕ) (he : (e : ℤ) ∉ betaX V) : diagramAdj V (e : ℤ) 0 = 0 := by
  exact keyedAdj_eq_zero_of_not_row _ (fun ⟨j, hj⟩ => he (Finset.mem_image.mpr
    ⟨j, Finset.mem_univ _, hj⟩))

theorem adj_col_zero (e : ℕ) (he : (e : ℤ) ∉ betaY V) : diagramAdj V (span V) e = 0 := by
  exact keyedAdj_eq_zero_of_not_col _ (fun ⟨j, hj⟩ => he (Finset.mem_image.mpr
    ⟨j, Finset.mem_univ _, hj⟩))

theorem ports_double_sum {F : Type} [Field F] {ψ : Lambda → F} (hψ0 : ψ 0 = 0)
    (ker : ℕ → ℕ → F) :
    ∑ x : Fin (betaX V).card, ∑ y : Fin (betaX V).card,
        ψ (diagramAdj V (portXs V x) 0) * ker (portXs V x) (span V - portYs V y) *
          ψ (diagramAdj V (span V) (portYs V y)) =
      ∑ i ∈ range (span V), ∑ j ∈ range (span V),
        ψ (diagramAdj V ((span V : ℤ) - i) 0) * ker (span V - i) (span V - j) *
          ψ (diagramAdj V (span V) j) := by
  rw [sum_portsX hV (fun e => ∑ y : Fin (betaX V).card, ψ (diagramAdj V e 0) *
      ker e (span V - portYs V y) * ψ (diagramAdj V (span V) (portYs V y)))]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [sum_portsY hV (fun e' => ψ (diagramAdj V ((span V - i : ℕ) : ℤ) 0) *
      ker (span V - i) (span V - e') * ψ (diagramAdj V (span V) e'))]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have : ((span V - i : ℕ) : ℤ) = (span V : ℤ) - i := by
        have := Finset.mem_range.mp hi; omega
      rw [this]
    · intro e he
      rw [adj_col_zero hV e he, hψ0]; simp
  · intro e he
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [adj_row_zero hV e he, hψ0]; simp

theorem ports_single_sumY {F : Type} [Field F] {ψ : Lambda → F} (hψ0 : ψ 0 = 0)
    (cap : ℕ → F) :
    ∑ y : Fin (betaX V).card, cap (span V - portYs V y) * ψ (diagramAdj V (span V) (portYs V y)) =
      ∑ j ∈ range (span V), cap (span V - j) * ψ (diagramAdj V (span V) j) := by
  rw [sum_portsY hV (fun e => cap (span V - e) * ψ (diagramAdj V (span V) e))]
  intro e he
  rw [adj_col_zero hV e he, hψ0]; simp

theorem ports_single_sumX {F : Type} [Field F] {ψ : Lambda → F} (hψ0 : ψ 0 = 0)
    (cap : ℕ → F) :
    ∑ x : Fin (betaX V).card, ψ (diagramAdj V (portXs V x) 0) * cap (portXs V x) =
      ∑ i ∈ range (span V), ψ (diagramAdj V ((span V : ℤ) - i) 0) * cap (span V - i) := by
  rw [sum_portsX hV (fun e => ψ (diagramAdj V e 0) * cap e)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have : ((span V - i : ℕ) : ℤ) = (span V : ℤ) - i := by
      have := Finset.mem_range.mp hi; omega
    rw [this]
  · intro e he
    rw [adj_row_zero hV e he, hψ0]; simp

end ports2

end SkewRibbonRecognition
