/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsFirstEdge.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Operators.HeadsSelf

/-!
# The first-edge identity

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `prop:spanning`): "At the first edge apply `eq:self` with arbitrary driver `x` to the
fixed `u`; the multiple of `E_0` kills `u`.  As a map of `x` the result is
`X_1 U_u + [D, M_{X_1 u}] + 2 X_1 M_{X_1 u} = 0`."

Reading.  `eq:self` for the driver `x` is `X U_x + V_x X + 2 X M_x X ≡ 0` modulo `K E_0` for every
series `x` (`hself`, the conclusion of `self_identity` for each driver).  For `u ∈ R_0` applying it
to `u` removes the multiple of `E_0`.  The two sides agree termwise after the commutativity of
multiplication of series.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ}

/-- Matrices agreeing on every coefficient vector are equal. -/
theorem matrix_eq_of_forall_series {A B : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    (h : ∀ x : K⟦X⟧, A *ᵥ coeffVec w x = B *ᵥ coeffVec w x) : A = B := by
  ext i j
  have := congrFun (h (ofVec w (Pi.single j 1))) i
  simpa [coeffVec_ofVec, Matrix.mulVec_single_one] using this

/-- **The first-edge identity.** -/
theorem first_edge_identity {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M) (i : ℕ) (u : K⟦X⟧)
    (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0)
    (hself : ∀ x : K⟦X⟧, ∃ c : K, S.X i * S.U x + S.V x * S.X i +
      (2 : K) • (S.X i * mulMat w x * S.X i) = c • E0 w W) :
    S.X i * S.U u + (S.D * mulMat w (act (S.X i) u) - mulMat w (act (S.X i) u) * S.D) +
      (2 : K) • (S.X i * mulMat w (act (S.X i) u)) = 0 := by
  rw [← sub_eq_zero]
  refine matrix_eq_of_forall_series fun x => ?_
  obtain ⟨c, hc⟩ := hself x
  have h := congrArg (fun N => N *ᵥ coeffVec w u) hc
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, E0_mulVec, rhoLin_apply, hu, zero_smul,
    smul_zero] at h
  have hB : ∀ (B : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (y : K⟦X⟧),
      B *ᵥ coeffVec w y = coeffVec w (act B y) := fun B y => (coeffVec_act B y).symm
  have hm : ∀ a b : K⟦X⟧, mulMat w a *ᵥ coeffVec w b = coeffVec w (a * b) := mulMat_mulVec
  rw [sub_zero, zero_mulVec]
  simp only [HeadSplit.U, HeadSplit.V, Matrix.mul_add, Matrix.sub_mul] at h ⊢
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec] at h ⊢
  have hX : ∀ y : K⟦X⟧, S.X i *ᵥ coeffVec w y = coeffVec w (act (S.X i) y) := hB _
  have hD : ∀ y : K⟦X⟧, S.D *ᵥ coeffVec w y = coeffVec w (act S.D y) := hB _
  simp only [hX, hD, hm, mul_comm] at h ⊢
  rw [← h]
  abel

end SkewRestorationClock.Operators
