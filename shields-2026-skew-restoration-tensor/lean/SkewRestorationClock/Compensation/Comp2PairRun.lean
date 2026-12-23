/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairRun.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2PairStop

/-!
# The entrance at the start of a run, assembled

Formalizes `shields-2026-skew-restoration-clock.tex`, «The entering edge» and «Transport of the last
column».

`entrance_of_run`: the entrance `X_k U_u x = 0` on `R_0` at the start `k` of a run, from

* the source heads being the references of the mate modulo `E_0` (`source_refs_of_initial`: common initial
  blocks, star duality of both families, source heads first-row-only against the initial blocks, the stop
  `s₀` of the mate);
* the paired sums of source and mate at the two heads of the entering edge (Schur equality);
* the paired edge value common to mate and source (`edge_pair_common`, `hcommon`);
* `X_j = 0` at the predecessor and the vanishing of `X_d` on `R_0`.

Every other step is a theorem (`hsrc_of_source_references`, `enteringEdgeEntrance_of_pair`).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators

theorem entrance_of_run {w : ℕ} {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0) {M : ℕ}
    (S : HeadSplit w W M) (Fp Fm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (P0 T0 : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) {s₀ : ℕ} (hs1 : 1 ≤ s₀) (hs2 : s₀ < M) (c : LambdaField)
    (hSA : S.A = S.Bp s₀ - c • E0 w W)
    (hstarF : ∀ i, 1 ≤ i → i < M → Fm (M - i) = adj (gram w W) (Fp i))
    (hstarS : ∀ i, 1 ≤ i → i < M → S.Bm (M - i) = adj (gram w W) (S.Bp i))
    (hFrowP : ∀ i, 1 ≤ i → i < M → ∃ r : Fin (w + 1) → LambdaField, Fp i - P0 = Matrix.vecMulVec (e0 w) r)
    (hFrowM : ∀ i, 1 ≤ i → i < M → ∃ r : Fin (w + 1) → LambdaField, Fm i - T0 = Matrix.vecMulVec (e0 w) r)
    (hC : ∃ r : Fin (w + 1) → LambdaField, S.Bp s₀ - P0 = Matrix.vecMulVec (e0 w) r)
    (hD : ∃ r : Fin (w + 1) → LambdaField, S.Bm (M - s₀) - T0 = Matrix.vecMulVec (e0 w) r)
    (j d k : ℕ) (hj : 1 ≤ j ∧ j < M) (hd : 1 ≤ d ∧ d < M) (hk : 1 ≤ k ∧ k < M)
    (hsum : ∀ i, i = j ∨ i = k → Fp i + Fm i = S.Bp i + S.Bm i)
    (hcommon : ∀ u : LambdaField⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 →
      edgeBlockU (S.Bp k) (S.Bp j) (S.Bp d) u + edgeBlockU (S.Bm k) (S.Bm j) (S.Bm d) u =
        edgeBlockU (Fp k) (Fp j) (Fp d) u + edgeBlockU (Fm k) (Fm j) (Fm d) u)
    (hXj : S.X j = 0)
    (hXd : ∀ v : Fin (w + 1) → LambdaField, rhoRow w W ⬝ᵥ v = 0 → S.X d *ᵥ v = 0) :
    EnteringEdgeEntrance S k := by
  have hrefs := source_refs_of_initial hW S Fp Fm P0 T0 hs1 hs2 c hSA hstarF hstarS hFrowP hFrowM hC hD
  refine enteringEdgeEntrance_of_pair S j d k hXj hXd ?_
  intro u hu
  refine ⟨0, ?_⟩
  have hs := hsrc_of_source_references hW S hu j d k Fp Fm
    (fun i hi => (hrefs i (by rcases hi with rfl | rfl | rfl <;> omega)
      (by rcases hi with rfl | rfl | rfl <;> omega)).1)
    (fun i hi => (hrefs i (by rcases hi with rfl | rfl | rfl <;> omega)
      (by rcases hi with rfl | rfl | rfl <;> omega)).2) hsum
  have h := hcommon u hu
  rw [hs] at h
  rw [zero_smul, add_zero]
  exact h

end SkewRestorationClock.Compensation
