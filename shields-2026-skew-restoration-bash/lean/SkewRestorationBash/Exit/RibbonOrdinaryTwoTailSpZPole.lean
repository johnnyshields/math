/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryBalancedSecondPole
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpWindow

/-!
# The residue at a selected root of an actual window

At any root \(\beta\), an actual window of an original read is regular there, with corner
different from the pole of \(\beta\), or occupied there with the pole of \(\beta\) as corner and a
residue whose \((0,w)\) entry is \(-1\).  The residues of a sum are the sum of the residues, so the
number of occupied heads at \(\beta\) is read from the corner of the sum.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section ZPole

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "inc" => positiveRawEmbedding

/-- A regular head has corner different from the pole of the root. -/
theorem tts_regular_not_corner {β : Low} {Q : Matrix Seat Seat CohField} (hw : 0 < w)
    (h : HasClearedLiveMatrix (noTailTopEval w) β Q 0) :
    Q 0 (Fin.last w) ≠ -(noTailTopEval w (X - C β))⁻¹ := by
  intro hc
  let e := noTailTopEval w
  let δ : Low[X] := X - C β
  have he : Function.Injective e :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)
  have hδ : e δ ≠ 0 := (map_ne_zero_iff e he).mpr (Polynomial.X_sub_C_ne_zero β)
  obtain ⟨N, d, hd, hN, hρ⟩ := h
  have hP := congrArg (fun X : Matrix Seat Seat CohField => X 0 (Fin.last w)) hN
  change e (N 0 (Fin.last w)) = e d * (e δ * Q 0 (Fin.last w)) at hP
  change Q 0 (Fin.last w) = -(e δ)⁻¹ at hc
  have hn : N 0 (Fin.last w) = -d := by
    apply he
    rw [hP, hc, mul_neg, mul_inv_cancel₀ hδ, mul_neg, mul_one, map_neg]
  have hr := congrArg (fun X : Matrix Seat Seat Low => X 0 (Fin.last w)) hρ
  change (N 0 (Fin.last w)).eval β = d.eval β * 0 at hr
  rw [hn, eval_neg, mul_zero, neg_eq_zero] at hr
  exact hd hr

/-- The coframe tensor of two normalized series has `(0,w)` entry one. -/
theorem tts_tensor_corner (u v : PowerSeries Low) (hu : PowerSeries.constantCoeff u = 1)
    (hv : PowerSeries.constantCoeff v = 1) : coframeTensor w u v 0 (Fin.last w) = 1 := by
  simp [coframeTensor, Matrix.vecMulVec_apply, coframeColumn, coframeRow,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hu, hv]

/-- **Regular or occupied at a root.** -/
theorem tts_head_dichotomy {N M p : ℕ} (D : NoTailRead N) (hN : N + 1 = M * p + w) (hw : 0 < w)
    (hp : w < p) (cuts : OrdinaryRibbonGridCuts D.diagram M p w) {j : ℕ} (hj : 0 < j)
    (hjM : j < M) (A : OneTailActualCap D.diagram w) (β : Low)
    (hJ : j * p + (w + 1) ≤ N + 1) :
    ∃ (P : Matrix Seat Seat PhysicalCoframeField) (V : Matrix Seat Seat Low),
      P.map inc = oneTailBand D p w j ∧
      HasClearedLiveMatrix (markedCapRawEval w) β P V ∧
      ((V = 0 ∧ oneTailBand D p w j 0 (Fin.last w) ≠ -(noTailTopEval w (X - C β))⁻¹) ∨
        (V 0 (Fin.last w) = -1 ∧
          oneTailBand D p w j 0 (Fin.last w) = -(noTailTopEval w (X - C β))⁻¹)) := by
  obtain ⟨P, hP, obs, -⟩ :=
    ordinary_second_pole_actual_window_with_incidence D hN hw hp cuts hj hjM A β hJ
  refine ⟨P, ?_⟩
  cases obs with
  | regular hReg hPhys => exact ⟨0, hP, hPhys, Or.inl ⟨rfl, tts_regular_not_corner hw hReg⟩⟩
  | occupied r l _ hPhys hColOne hRowOne hCorner _ =>
    refine ⟨_, hP, hPhys, Or.inr ⟨?_, hCorner⟩⟩
    simp [tts_tensor_corner _ _ hColOne hRowOne]

/-- **The occupied count at a root, from the sum.**  If two pairs of heads have equal sums and every
head is regular or occupied at the root, the numbers of occupied heads agree. -/
theorem tts_occupied_count {P₁ P₂ S₁ S₂ : Matrix Seat Seat PhysicalCoframeField}
    (V₁ V₂ W₁ W₂ : Matrix Seat Seat Low) (β : Low) (hw : 0 < w)
    (hsum : P₁ + P₂ = S₁ + S₂)
    (h₁ : HasClearedLiveMatrix (markedCapRawEval w) β P₁ V₁)
    (h₂ : HasClearedLiveMatrix (markedCapRawEval w) β P₂ V₂)
    (g₁ : HasClearedLiveMatrix (markedCapRawEval w) β S₁ W₁)
    (g₂ : HasClearedLiveMatrix (markedCapRawEval w) β S₂ W₂)
    (a₁ : V₁ = 0 ∨ V₁ 0 (Fin.last w) = -1) (a₂ : V₂ = 0 ∨ V₂ 0 (Fin.last w) = -1)
    (b₁ : W₁ = 0 ∨ W₁ 0 (Fin.last w) = -1) (b₂ : W₂ = 0 ∨ W₂ 0 (Fin.last w) = -1) :
    ((if V₁ = 0 then 0 else 1) + (if V₂ = 0 then 0 else 1) : ℕ) =
      (if W₁ = 0 then 0 else 1) + (if W₂ = 0 then 0 else 1) := by
  have hinj := marked_cap_raw_eval_injective hw
  have e1 := cleared_live_matrix_add (markedCapRawEval w) β h₁ h₂
  have e2 := cleared_live_matrix_add (markedCapRawEval w) β g₁ g₂
  rw [hsum] at e1
  have hVW : V₁ + V₂ = W₁ + W₂ := cleared_live_matrix_unique (markedCapRawEval w) hinj β e1 e2
  have hc := congrArg (fun M : Matrix Seat Seat Low => M 0 (Fin.last w)) hVW
  simp only [Matrix.add_apply] at hc
  have key (V : Matrix Seat Seat Low) (a : V = 0 ∨ V 0 (Fin.last w) = -1) :
      V 0 (Fin.last w) = -((if V = 0 then 0 else 1 : ℕ) : Low) := by
    rcases a with h | h
    · simp [h]
    · by_cases hz : V = 0
      · rw [hz] at h; simp at h
      · simp [hz, h]
  rw [key V₁ a₁, key V₂ a₂, key W₁ b₁, key W₂ b₂] at hc
  have : (((if V₁ = 0 then 0 else 1 : ℕ) + (if V₂ = 0 then 0 else 1 : ℕ) : ℕ) : Low) =
      (((if W₁ = 0 then 0 else 1 : ℕ) + (if W₂ = 0 then 0 else 1 : ℕ) : ℕ) : Low) := by
    rw [Nat.cast_add, Nat.cast_add]; linear_combination -hc
  exact_mod_cast this

end ZPole

end SkewRestorationBash
