/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsSumUnit.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.HeadsSumDeriv
import SkewRestorationClock.Operators.EnterPaired

/-!
# The self-sum comparison for a driver with constant term

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:transverse`): "For the actual `C` this is the low derivative, with the constant
part interpreted by idempotence."

`SelfEq` is the self-sum comparison `hself` of `transverse_of_sums` at a driver `u`: the paired self
expressions of the references of the mate and of the source heads agree modulo `K E_0`.

* `selfEq_split`: `SelfEq` is linear in the driver (both sides are linear in `u`), so a driver
  `a · 1 + v` satisfies it as soon as `1` and `v` do.
* `selfEq_unit`: at the driver `1` (`T = 1`) the expression of a matrix `X = Y + μ E_0` whose
  multiplier `M_{Y 1}` is scalar (`Y e = q e`) is `X - X^2`; it is a multiple of `E_0` when `X` is
  idempotent modulo `K E_0`.  So `SelfEq` at `1` follows from the idempotence of the four matrices
  and the first columns of their references.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ}

/-- `act (c E_0) u` is the scalar `c ρ(u)`. -/
theorem act_E0_smul_scalar {W : K⟦X⟧} (c : K) (u : K⟦X⟧) :
    act (c • E0 w W) u = (c * (rhoRow w W ⬝ᵥ coeffVec w u)) • (1 : K⟦X⟧) := by
  refine act_eq_smul_one _ u _ ?_
  rw [Matrix.smul_mulVec, E0_mulVec, rhoLin_apply, smul_smul]

/-- **The self-sum comparison at a driver `u`.** -/
def SelfEq {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M) (j : ℕ)
    (As : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (α β : K) (u : K⟦X⟧) : Prop :=
  ∃ c : K,
    edgeBlock (S.A + S.lamP j • E0 w W) (S.A + S.lamP j • E0 w W) (mulMat w (act S.A u))
        (mulMat w u) +
      edgeBlock (S.B + S.lamM j • E0 w W) (S.B + S.lamM j • E0 w W) (mulMat w (act S.B u))
        (mulMat w u) =
    edgeBlock (As + α • E0 w W) (As + α • E0 w W) (mulMat w (act As u)) (mulMat w u) +
      edgeBlock (adj (gram w W) As + β • E0 w W) (adj (gram w W) As + β • E0 w W)
        (mulMat w (act (adj (gram w W) As) u)) (mulMat w u) + c • E0 w W

/-- The edge expression is linear in the driver. -/
theorem edgeSelf_lin (X Y : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (a : K) (u v : K⟦X⟧) :
    edgeBlock X X (mulMat w (act Y (a • u + v))) (mulMat w (a • u + v)) =
      a • edgeBlock X X (mulMat w (act Y u)) (mulMat w u) +
        edgeBlock X X (mulMat w (act Y v)) (mulMat w v) := by
  rw [act_add_right, act_smul_right, mulMat_add, mulMat_add, mulMat_smul, mulMat_smul]
  unfold edgeBlock
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
    Matrix.sub_mul, smul_add, smul_sub]
  module

/-- **`SelfEq` is linear in the driver.** -/
theorem selfEq_split {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M) (j : ℕ)
    (As : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (α β : K) (a : K) (u v : K⟦X⟧)
    (hu : SelfEq S j As α β u) (hv : SelfEq S j As α β v) : SelfEq S j As α β (a • u + v) := by
  obtain ⟨c1, h1⟩ := hu
  obtain ⟨c2, h2⟩ := hv
  refine ⟨a * c1 + c2, ?_⟩
  simp only [edgeSelf_lin]
  have h1' := congrArg (fun Z => a • Z) h1
  simp only [smul_add, smul_smul] at h1'
  linear_combination (norm := module) h1' + h2

/-- **The expression at the driver `1` of a matrix whose first column is scalar.** -/
theorem edgeSelf_unit {W : K⟦X⟧} (Y : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (μ q : K)
    (hq : Y *ᵥ e0 w = q • e0 w)
    (hidem : ∃ c' : K, (Y + μ • E0 w W) * (Y + μ • E0 w W) = (Y + μ • E0 w W) + c' • E0 w W) :
    ∃ c : K, edgeBlock (Y + μ • E0 w W) (Y + μ • E0 w W) (mulMat w (act Y (1 : K⟦X⟧)))
      (mulMat w (1 : K⟦X⟧)) = c • E0 w W := by
  obtain ⟨c', hc'⟩ := hidem
  have h1 : act Y (1 : K⟦X⟧) = q • (1 : K⟦X⟧) := act_eq_smul_one Y 1 q (by rw [← e0_eq_coeffVec]; exact hq)
  rw [h1, mulMat_smul, mulMat_one]
  refine ⟨-c', ?_⟩
  unfold edgeBlock
  simp only [Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_sub,
    Matrix.mul_add, Matrix.add_mul, smul_add, smul_sub, smul_smul] at hc' ⊢
  linear_combination (norm := module) (-1 : K) • hc'

/-- **`SelfEq` at the driver `1`.** -/
theorem selfEq_unit {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M) (j : ℕ)
    (As : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (α β : K) (q1 q2 q3 q4 : K)
    (hA : S.A *ᵥ e0 w = q1 • e0 w) (hB : S.B *ᵥ e0 w = q2 • e0 w)
    (hAs : As *ᵥ e0 w = q3 • e0 w) (hBs : adj (gram w W) As *ᵥ e0 w = q4 • e0 w)
    (i1 : ∃ c' : K, (S.A + S.lamP j • E0 w W) * (S.A + S.lamP j • E0 w W) =
      (S.A + S.lamP j • E0 w W) + c' • E0 w W)
    (i2 : ∃ c' : K, (S.B + S.lamM j • E0 w W) * (S.B + S.lamM j • E0 w W) =
      (S.B + S.lamM j • E0 w W) + c' • E0 w W)
    (i3 : ∃ c' : K, (As + α • E0 w W) * (As + α • E0 w W) = (As + α • E0 w W) + c' • E0 w W)
    (i4 : ∃ c' : K, (adj (gram w W) As + β • E0 w W) * (adj (gram w W) As + β • E0 w W) =
      (adj (gram w W) As + β • E0 w W) + c' • E0 w W) :
    SelfEq S j As α β (1 : K⟦X⟧) := by
  obtain ⟨c1, e1⟩ := edgeSelf_unit S.A (S.lamP j) q1 hA i1
  obtain ⟨c2, e2⟩ := edgeSelf_unit S.B (S.lamM j) q2 hB i2
  obtain ⟨c3, e3⟩ := edgeSelf_unit As α q3 hAs i3
  obtain ⟨c4, e4⟩ := edgeSelf_unit (adj (gram w W) As) β q4 hBs i4
  refine ⟨c1 + c2 - c3 - c4, ?_⟩
  rw [e1, e2, e3, e4]
  module

end SkewRestorationClock.Operators
