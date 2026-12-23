/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2Outgoing.lean (dependency closure of the cell admission)
import SkewRestorationClock.Compensation.Comp2RealSelf
import SkewRestorationClock.Compensation.RunPropagate
import SkewRestorationClock.Operators.HeadsTransverse

/-!
# The outgoing identity and the run data

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`sec:compensation`, `eq:real-self`, `eq:outgoing`, `lem:last-column`): "For an unreturned sender
`i` and a next internal head `i + 1`, take `f_{1,u}`, `u ∈ R_0`.  On every input column of the
sender, with receiver output modulo constants, `π (X_{i+1} U_u + V_u X_i + 2 X_{i+1} M_u X_i) = 0`,
where the target deviation is set to zero on the tested rows if the pair is native or a covered
stop."

The edge block from the sender `l` to the receiver `l + 1` with the driver head `d` is `B_{l+1} T (1
- B_l) + Z B_l - B_{l+1} Z`, `Z = M_{B_d u}`; its paired value minus the paired value of the
references `A`, `B` is, by `transverse_identity` (the algebra of `eq:head-split`), the left side of
`eq:outgoing` plus the terms of the driver deviation `X_d u` and of the corner differences. For a
driver head whose deviation vanishes on `R_0` (`lem:free-action`: the free head `J_1` has the action
of the native one) and an unreturned sender (`δ_l = 0`), only the receiver's corner term `δ_{l+1}
E_0 T X_l` remains, whose image lies in `K e`. Hence `outgoing_modConst`: the vector `(X_{l+1} U_u +
V_u X_l + 2 X_{l+1} M_u X_l) e_w` is a constant.

`EdgePairMod` is the named input of the paired edge value (mate and source share it and the
reference pair depends only on the sums of references and corners).  `runData_of_inputs` assembles
`RunData` for the deviations `S.X` from the zero corners, the inputs of `self_identity` at every
index of the run (through `real_self_of_hyps`), `EdgePairMod` at every edge of the run, the
vanishing of the driver deviation on `R_0`, and the vanishing of the stop deviation
(`stop_deviation_of_native`).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K] {w : ℕ}

theorem mulMat_zero_series : mulMat w (0 : K⟦X⟧) = 0 := by
  ext i j
  simp [mulMat_apply]

theorem act_eq_zero_of_vanish {W : K⟦X⟧} (Q : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hQ : ∀ v : Fin (w + 1) → K, rhoRow w W ⬝ᵥ v = 0 → Q *ᵥ v = 0) (u : K⟦X⟧)
    (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) : act Q u = 0 := by
  ext n
  unfold act
  by_cases hn : n < w + 1
  · rw [coeff_ofVec_of_lt _ hn, hQ _ hu]; simp
  · rw [coeff_ofVec_of_not_lt _ hn]; simp

/-- **The paired edge value.**  For the edge block of `eq:edge` from the head `j` to the head `k`
with the driver head `d`, the paired actual value equals the paired reference value modulo
`K E_0`: the input of `transverse_identity` (common to mate and source by `lem:paired`; the
reference value depends only on the sums of the references and of the corners). -/
def EdgePairMod {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M) (u : K⟦X⟧) (j d k : ℕ) : Prop :=
  ∃ c : K,
    edgeBlock (S.Bp k) (S.Bp j) (mulMat w (act (S.Bp d) u)) (mulMat w u) +
        edgeBlock (S.Bm k) (S.Bm j) (mulMat w (act (S.Bm d) u)) (mulMat w u) =
      edgeBlock (S.A + S.lamP k • E0 w W) (S.A + S.lamP j • E0 w W) (mulMat w (act S.A u))
          (mulMat w u) +
        edgeBlock (S.B + S.lamM k • E0 w W) (S.B + S.lamM j • E0 w W) (mulMat w (act S.B u))
          (mulMat w u) + c • E0 w W

/-- **`eq:outgoing`.**  With a driver head whose deviation vanishes on `R_0` and an unreturned
sender `j` (`δ_j = 0`), the output of `X_k U_u + V_u X_j + 2 X_k M_u X_j` on the column `e_w` is a
constant. -/
theorem outgoing_modConst {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M) (u : K⟦X⟧)
    (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) (j d k : ℕ) (hPair : EdgePairMod S u j d k)
    (hXd : ∀ v : Fin (w + 1) → K, rhoRow w W ⬝ᵥ v = 0 → S.X d *ᵥ v = 0)
    (hδj : S.delta j = 0) :
    ModConst w ((S.X k * S.U u + S.V u * S.X j + (2 : K) • (S.X k * mulMat w u * S.X j)) *ᵥ
      lastVec w) := by
  obtain ⟨c, hc⟩ := transverse_identity S u hu j d k hPair
  rw [act_eq_zero_of_vanish (S.X d) hXd u hu, mulMat_zero_series, hδj] at hc
  simp only [Matrix.mul_zero, Matrix.zero_mul, sub_self, add_zero, smul_zero, sub_zero,
    zero_smul, mul_zero, zero_add] at hc
  have h1 := congrArg (fun N => N *ᵥ lastVec w) hc
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, E0_mulVec,
    rhoLin_apply] at h1
  refine ⟨c * (rhoRow w W ⬝ᵥ lastVec w) -
    S.delta k * (rhoRow w W ⬝ᵥ (mulMat w u *ᵥ (S.X j *ᵥ lastVec w))), ?_⟩
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  rw [sub_smul, mul_smul, mul_smul, eq_sub_iff_add_eq]
  exact h1

/-- **The stop is native.**  A head equal to a native neutral projection `A + λ E_0` has zero
deviation. -/
theorem stop_deviation_of_native {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M) (k : ℕ)
    (hnative : S.Bp k = S.A + S.lamP k • E0 w W) : S.X k = 0 := by
  have h := S.plus k
  rw [hnative] at h
  have h2 := congrArg (fun N => N - (S.A + S.lamP k • E0 w W)) h
  simpa using h2.symm

/-- The inputs of `self_identity` at the index `l` for every driver `u`: the low derivatives of the
actual heads and of the references modulo `K E_0`, and the first-row form of `D u`.  The drivers `u`
range over all of `R = K[z]/z^{w+1}` (every series; only its first `w + 1` coefficients enter).
The derivation `D` is chosen for each `u`: one derivation cannot serve every `u`, since the
right-hand sides depend on `u` and the left-hand sides do not.  The paper's choice is `D_u` with
`D h_j = (H u_+)_j` for the low letters `j ≤ w`, `u_+` the positive-order part of `u`, and zero on
the constant part (`lem:transverse`, `eq:self`).  At the heads `1` of `n17Partner` and `1`, `5` of
`b20Mate` (zero corners, zero deviation) the identities hold for `u = 1, z, z^2` with this `D_u`,
hence for every `u ∈ R` by linearity (`selflow_all.py`). -/
def SelfLowInputs {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M) (l : ℕ) : Prop :=
  ∀ u : K⟦X⟧, ∃ D : Derivation ℤ K K, ∃ Ap Am : Matrix (Fin (w + 1)) (Fin (w + 1)) K,
    (∃ c : K, matD D (S.Bp l) = S.Bp l * mulMat w u * (1 - S.Bp l) +
      (mulMat w (act Ap u) * S.Bp l - S.Bp l * mulMat w (act Ap u)) + c • E0 w W) ∧
    (∃ c : K, matD D (S.Bm l) = S.Bm l * mulMat w u * (1 - S.Bm l) +
      (mulMat w (act Am u) * S.Bm l - S.Bm l * mulMat w (act Am u)) + c • E0 w W) ∧
    (∃ c : K, matD D S.A = S.A * mulMat w u * (1 - S.A) +
      (mulMat w (act Ap u) * S.A - S.A * mulMat w (act Ap u)) + c • E0 w W) ∧
    (∃ c : K, matD D S.B = S.B * mulMat w u * (1 - S.B) +
      (mulMat w (act Am u) * S.B - S.B * mulMat w (act Am u)) + c • E0 w W) ∧
    (∃ s : K, act S.D u = act Ap u - act Am u + s • (1 : K⟦X⟧))

/-- **The run data from the board inputs.**  `hself` is `SelfLowInputs` for every driver `u ∈ R` (a
derivation `D` per `u`).  For the run of unreturned pairs `i, …, i + m - 1`
(both corners zero, `λ_l^+ = λ_l^- = 0`), the deviations `S.X` satisfy `RunData` given the inputs
of `self_identity` at every index of the run, the paired edge value at every edge of the run with a
driver head `d` whose deviation vanishes on `R_0`, and a stop with zero deviation. -/
theorem runData_of_inputs {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M)
    (i m d : ℕ)
    (hlam : ∀ l, i ≤ l → l < i + m → S.lamP l = 0 ∧ S.lamM l = 0)
    (hself : ∀ l, i ≤ l → l < i + m → SelfLowInputs S l)
    (hPair : ∀ l, i ≤ l → l < i + m → ∀ u : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 →
      EdgePairMod S u l d (l + 1))
    (hXd : ∀ v : Fin (w + 1) → K, rhoRow w W ⬝ᵥ v = 0 → S.X d *ᵥ v = 0)
    (hstop : S.X (i + m) = 0) : RunData S S.X i m where
  corner_zero l _ _ := S.corner_X l
  self_id l hl1 hl2 u :=
    real_self_of_hyps hW S l (hlam l hl1 hl2).1 (hlam l hl1 hl2).2 (hself l hl1 hl2) u
  outgoing l hl1 hl2 u hu :=
    outgoing_modConst S u hu l d (l + 1) (hPair l hl1 hl2 u hu) hXd (by
      rw [HeadSplit.delta, (hlam l hl1 hl2).1, (hlam l hl1 hl2).2, sub_zero])
  stop := hstop

end SkewRestorationClock.Compensation
