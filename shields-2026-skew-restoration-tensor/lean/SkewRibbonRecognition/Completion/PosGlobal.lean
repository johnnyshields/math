-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosGlobal.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosGlobal.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosGlobal.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosRotBridgeEZ
import SkewRibbonRecognition.Completion.PosRotBridgeSets
import SkewRibbonRecognition.Completion.PosScale
import SkewRibbonRecognition.Completion.PosCap
import SkewRibbonRecognition.Completion.PosPhaseSum
import SkewRibbonRecognition.Completion.SourceReductionChannelFlags

/-!
# The bordered matrix of the source as the labeled native system

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width": the bordered matrix `eBordered` and the raised matrix `eRaised` of the actual
source `E = V ∘_μ J` are the labeled native-plus-port matrices `fromBlocks N Q₀ P H` and `K_Q` of
`PosSandwich` (`pos_bordered_eq`, `pos_raised_eq`), in the letters `h_n = hΛK n`, so the global
scalar is the adjugate sandwich at the two native flags (`pos_global_sandwich`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section posGlobal

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)

include hl hc hph hW

theorem hpt_eq : ∀ m : ℤ, hΛ m = Hl (fun n : ℕ => hΛK (n : ℤ)) m :=
  fun m => congrFun hΛ_eq_Hl m

theorem pos_bordered_eq :
    eBordered hl hc hph hW V =
      fromBlocks (jtMat (Hl (fun n : ℕ => hΛK (n : ℤ))) (eIM μ V) (eCM μ t V) rfl
          (eCM_card hl hc hph hW V))
        (posQ0 μ.period.toNat t.toNat (eIM μ V) rfl (portYs V) (fun n : ℕ => hΛK (n : ℤ)))
        (posP μ.period.toNat s.toNat (eCM μ t V) (eCM_card hl hc hph hW V) (portXs V)
          (fun n : ℕ => hΛK (n : ℤ)))
        (posHh μ.period.toNat s.toNat t.toNat (portXs V) (portYs V) (fun n : ℕ => hΛK (n : ℤ))) := by
  obtain ⟨hr, hsp⟩ := period_span hl
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  have hrn : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  have hsn : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg (by omega)
  have htn : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht0
  have hpt := hpt_eq hl hc hph hW
  unfold eBordered natN natQ0 natP natH
  congr 1
  · congr 1; exact hΛ_eq_Hl
  · ext i y
    simp only [Matrix.of_apply, posQ0, hpt, hrn, htn]
  · ext x b
    simp only [Matrix.of_apply, posP, hpt, hrn, hsn]
  · ext x y
    simp only [Matrix.of_apply, posHh, hpt, hrn, hsn, htn]

theorem pos_raised_eq (Q : ℤ) :
    eRaised hl hc hph hW (V := V) Q =
      posK μ.period.toNat s.toNat t.toNat (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)
        (portXs V) (portYs V) (fun n : ℕ => hΛK (n : ℤ)) Q := by
  obtain ⟨hr, hsp⟩ := period_span hl
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  have hrn : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  have hsn : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg (by omega)
  have htn : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht0
  have hpt := hpt_eq hl hc hph hW
  ext a b
  simp only [eRaised, posK, Matrix.of_apply, hpt]
  rcases a with a | a <;> rcases b with b | b <;>
    simp [eRows, eCols, hrn, hsn, htn]

include hV in
/-- **The global scalar as the adjugate sandwich at the two native flags.** -/
theorem pos_global_sandwich (Q : ℤ) (hsv : s ≠ μ.width) (ht : t ≠ 0) :
    ∃ (pi qi : Fin (eIM μ V).card),
      (eCM μ t V).orderEmbOfFin (eCM_card hl hc hph hW V) pi = 0 ∧
      (eIM μ V).orderEmbOfFin rfl qi = ((μ.period.toNat * span V + μ.width : ℕ) : ℤ) ∧
      algebraMap Lambda (FractionRing Lambda) (diagramGlobalScalar (μ.compose V) Q) =
        ∑ a, ∑ b, adjugate (fromBlocks (jtMat (Hl (fun n : ℕ => hΛK (n : ℤ))) (eIM μ V)
              (eCM μ t V) rfl (eCM_card hl hc hph hW V))
            (posQ0 μ.period.toNat t.toNat (eIM μ V) rfl (portYs V) (fun n : ℕ => hΛK (n : ℤ)))
            (posP μ.period.toNat s.toNat (eCM μ t V) (eCM_card hl hc hph hW V) (portXs V)
              (fun n : ℕ => hΛK (n : ℤ)))
            (posHh μ.period.toNat s.toNat t.toNat (portXs V) (portYs V)
              (fun n : ℕ => hΛK (n : ℤ)))) (Sum.inl pi) a *
          posK μ.period.toNat s.toNat t.toNat (eIM μ V) (eCM μ t V) rfl
            (eCM_card hl hc hph hW V) (portXs V) (portYs V) (fun n : ℕ => hΛK (n : ℤ)) Q a b *
          adjugate (fromBlocks (jtMat (Hl (fun n : ℕ => hΛK (n : ℤ))) (eIM μ V)
              (eCM μ t V) rfl (eCM_card hl hc hph hW V))
            (posQ0 μ.period.toNat t.toNat (eIM μ V) rfl (portYs V) (fun n : ℕ => hΛK (n : ℤ)))
            (posP μ.period.toNat s.toNat (eCM μ t V) (eCM_card hl hc hph hW V) (portXs V)
              (fun n : ℕ => hΛK (n : ℤ)))
            (posHh μ.period.toNat s.toNat t.toNat (portXs V) (portYs V)
              (fun n : ℕ => hΛK (n : ℤ)))) b (Sum.inl qi) := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hrn : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  obtain ⟨i0, p, hp, hpflag⟩ := exists_flag_left hl hc hph hW hV ht
  obtain ⟨q', qq, hq, hqflag⟩ := exists_flag_right hl hc hph hW hV hsv
  refine ⟨p, qq, hpflag, ?_, ?_⟩
  · rw [hqflag]; push_cast; rw [hrn]
  · rw [e_globalScalar_sandwich hl hc hph hW hV Q (Sum.inl qq) (Sum.inl p)
      (eRows_flag_xi hl hV qq hqflag) (eCols_flag_zeta hl hc hph hW p hpflag),
      pos_raised_eq hl hc hph hW Q, pos_bordered_eq hl hc hph hW (V := V)]
    exact (sum_sandwich _ _ _ _ _).symm

end posGlobal

end SkewRibbonRecognition
