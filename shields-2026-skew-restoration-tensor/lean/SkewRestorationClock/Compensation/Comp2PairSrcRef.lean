/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairSrcRef.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2PairHsrcBoards
import SkewRestorationClock.Operators.HeadsXZero
import SkewRestorationClock.Operators.HeadsReflect

/-!
# The source heads are the references of the mate modulo `E_0`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers» (`eq:head-split`:
"Any included head whose reflection is included differs from its reference by a multiple of `E_0`") and the
source references «The source has its own references with all deviations zero».

`source_refs_of_initial`: let `P_0`, `T_0` be the initial plus and minus blocks (common to the source and the
mate), `F_i^+`, `F_i^-` the source heads and `S` the head split of the mate with the stop `s₀`, with

* the star duality of both families, `F_{M-i}^- = (F_i^+)^*`, `B_{M-i}^- = (B_i^+)^*`;
* every source head differs from the initial block in the first row only (`source_headDev_zero`);
* the mate's plus head at `s₀` and minus head at `M - s₀` differ from the initial blocks in the first row only
  (the stop), and the reference `A = B_{s₀}^+ - c E_0`.

Then every internal source head is `A + ν E_0` (plus) and `B + ν' E_0` (minus).  The step is
`ref_congruence` (the source and mate heads at `s₀` differ by a multiple of `E_0`) and `xzero_of_first_row`
for the source with the reference `F_{s₀}^+`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators

theorem source_refs_of_initial {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧}
    (hW : constantCoeff W ≠ 0) {M : ℕ} (S : HeadSplit w W M)
    (Fp Fm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (P0 T0 : Matrix (Fin (w + 1)) (Fin (w + 1)) K) {s₀ : ℕ} (hs1 : 1 ≤ s₀) (hs2 : s₀ < M)
    (c : K) (hSA : S.A = S.Bp s₀ - c • E0 w W)
    (hstarF : ∀ i, 1 ≤ i → i < M → Fm (M - i) = adj (gram w W) (Fp i))
    (hstarS : ∀ i, 1 ≤ i → i < M → S.Bm (M - i) = adj (gram w W) (S.Bp i))
    (hFrowP : ∀ i, 1 ≤ i → i < M → ∃ r : Fin (w + 1) → K, Fp i - P0 = Matrix.vecMulVec (e0 w) r)
    (hFrowM : ∀ i, 1 ≤ i → i < M → ∃ r : Fin (w + 1) → K, Fm i - T0 = Matrix.vecMulVec (e0 w) r)
    (hC : ∃ r : Fin (w + 1) → K, S.Bp s₀ - P0 = Matrix.vecMulVec (e0 w) r)
    (hD : ∃ r : Fin (w + 1) → K, S.Bm (M - s₀) - T0 = Matrix.vecMulVec (e0 w) r) :
    ∀ i, 1 ≤ i → i < M →
      (∃ ν : K, Fp i = S.A + ν • E0 w W) ∧ (∃ ν : K, Fm i = S.B + ν • E0 w W) := by
  have hGu := isUnit_det_gram (w := w) hW
  have hsym := gram_symm (w := w) W
  have hs0' : 1 ≤ M - s₀ ∧ M - s₀ < M := ⟨by omega, by omega⟩
  obtain ⟨r₁, hr₁⟩ := hC
  obtain ⟨r₂, hr₂⟩ := hD
  obtain ⟨rf, hrf⟩ := hFrowP s₀ hs1 hs2
  obtain ⟨rf', hrf'⟩ := hFrowM (M - s₀) hs0'.1 hs0'.2
  have hadjF : adj (gram w W) (Fp s₀) = Fm (M - s₀) := (hstarF s₀ hs1 hs2).symm
  have hadjS : adj (gram w W) (S.Bp s₀) = S.Bm (M - s₀) := (hstarS s₀ hs1 hs2).symm
  -- the source and mate heads at the reference index differ by a multiple of `E_0`
  obtain ⟨c', hc'⟩ := ref_congruence hW (Fp s₀) (S.Bp s₀) P0 rf r₁ rf' r₂ T0 hrf hr₁
    (by rw [hadjF]; exact hrf') (by rw [hadjS]; exact hr₂)
  have hFs : Fp s₀ = S.A + (c + c') • E0 w W := by
    have : Fp s₀ = S.Bp s₀ + c' • E0 w W := by
      rw [← hc']; abel
    rw [this, hSA, add_smul]; abel
  have hplus : ∀ i, 1 ≤ i → i < M → ∃ ν : K, Fp i = S.A + ν • E0 w W := by
    intro i hi1 hi2
    obtain ⟨r, hr⟩ := hFrowP i hi1 hi2
    obtain ⟨r', hr'⟩ := hFrowM (M - i) (by omega) (by omega)
    have hdual : Fm (M - i) = adj (gram w W) (Fp i) := hstarF i hi1 hi2
    have hA1 : Fp s₀ - P0 = Matrix.vecMulVec (e0 w) rf := hrf
    have hA2 : adj (gram w W) (Fp s₀) - T0 = Matrix.vecMulVec (e0 w) rf' := by rw [hadjF]; exact hrf'
    have hz := xzero_of_first_row hW (Fp s₀) (Fp i) (Fm (M - i)) P0 T0 r r' rf rf' hdual hr hr' hA1 hA2
    obtain ⟨t, ht⟩ : ∃ t : K, Fp i = Fp s₀ + t • E0 w W :=
      ⟨corner (Fp i - Fp s₀) / constantCoeff W, by rw [← sub_eq_zero, ← hz]; abel⟩
    exact ⟨c + c' + t, by rw [ht, hFs, add_assoc, ← add_smul]⟩
  refine fun i hi1 hi2 => ⟨hplus i hi1 hi2, ?_⟩
  obtain ⟨ν, hν⟩ := hplus (M - i) (by omega) (by omega)
  refine ⟨ν, ?_⟩
  have h := hstarF (M - i) (by omega) (by omega)
  rw [show M - (M - i) = i by omega] at h
  rw [h, hν, adj_add, adj_smul, adj_E0 hW]
  rfl

end SkewRestorationClock.Compensation
