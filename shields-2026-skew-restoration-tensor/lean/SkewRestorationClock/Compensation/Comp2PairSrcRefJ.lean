/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairSrcRefJ.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2PairRunLemmas

/-!
# The source heads are the references of the mate modulo `E_0`, over a reflection-closed set of heads

`source_refs_of_initial_J` is `source_refs_of_initial` with every hypothesis and conclusion restricted to
the internal indices of a set `J` closed under `i ↦ M - i`, the set on which the cuts and the first-row
forms of the actual boards are available (`boardHeadSplit_sub`).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators

theorem source_refs_of_initial_J {w : ℕ} {W : LambdaField⟦X⟧}
    (hW : constantCoeff W ≠ 0) {M : ℕ} (S : HeadSplit w W M) (J : ℕ → Prop)
    (hJ : ∀ i, 1 ≤ i → i < M → J i → J (M - i))
    (Fp Fm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (P0 T0 : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) {s₀ : ℕ} (hs1 : 1 ≤ s₀)
    (hs2 : s₀ < M) (hJs : J s₀) (c : LambdaField)
    (hSA : S.A = S.Bp s₀ - c • E0 w W)
    (hstarF : ∀ i, 1 ≤ i → i < M → J i → Fm (M - i) = adj (gram w W) (Fp i))
    (hstarS : ∀ i, 1 ≤ i → i < M → J i → S.Bm (M - i) = adj (gram w W) (S.Bp i))
    (hFrowP : ∀ i, 1 ≤ i → i < M → J i →
      ∃ r : Fin (w + 1) → LambdaField, Fp i - P0 = Matrix.vecMulVec (e0 w) r)
    (hFrowM : ∀ i, 1 ≤ i → i < M → J i →
      ∃ r : Fin (w + 1) → LambdaField, Fm i - T0 = Matrix.vecMulVec (e0 w) r)
    (hC : ∃ r : Fin (w + 1) → LambdaField, S.Bp s₀ - P0 = Matrix.vecMulVec (e0 w) r)
    (hD : ∃ r : Fin (w + 1) → LambdaField, S.Bm (M - s₀) - T0 = Matrix.vecMulVec (e0 w) r) :
    ∀ i, 1 ≤ i → i < M → J i →
      (∃ ν : LambdaField, Fp i = S.A + ν • E0 w W) ∧
        (∃ ν : LambdaField, Fm i = S.B + ν • E0 w W) := by
  have hGu := isUnit_det_gram (w := w) hW
  have hsym := gram_symm (w := w) W
  have hs0' : 1 ≤ M - s₀ ∧ M - s₀ < M := ⟨by omega, by omega⟩
  have hJs' : J (M - s₀) := hJ s₀ hs1 hs2 hJs
  obtain ⟨r₁, hr₁⟩ := hC
  obtain ⟨r₂, hr₂⟩ := hD
  obtain ⟨rf, hrf⟩ := hFrowP s₀ hs1 hs2 hJs
  obtain ⟨rf', hrf'⟩ := hFrowM (M - s₀) hs0'.1 hs0'.2 hJs'
  have hadjF : adj (gram w W) (Fp s₀) = Fm (M - s₀) := (hstarF s₀ hs1 hs2 hJs).symm
  have hadjS : adj (gram w W) (S.Bp s₀) = S.Bm (M - s₀) := (hstarS s₀ hs1 hs2 hJs).symm
  obtain ⟨c', hc'⟩ := ref_congruence hW (Fp s₀) (S.Bp s₀) P0 rf r₁ rf' r₂ T0 hrf hr₁
    (by rw [hadjF]; exact hrf') (by rw [hadjS]; exact hr₂)
  have hFs : Fp s₀ = S.A + (c + c') • E0 w W := by
    have : Fp s₀ = S.Bp s₀ + c' • E0 w W := by
      rw [← hc']; abel
    rw [this, hSA, add_smul]; abel
  have hplus : ∀ i, 1 ≤ i → i < M → J i → ∃ ν : LambdaField, Fp i = S.A + ν • E0 w W := by
    intro i hi1 hi2 hJi
    obtain ⟨r, hr⟩ := hFrowP i hi1 hi2 hJi
    obtain ⟨r', hr'⟩ := hFrowM (M - i) (by omega) (by omega) (hJ i hi1 hi2 hJi)
    have hdual : Fm (M - i) = adj (gram w W) (Fp i) := hstarF i hi1 hi2 hJi
    have hA1 : Fp s₀ - P0 = Matrix.vecMulVec (e0 w) rf := hrf
    have hA2 : adj (gram w W) (Fp s₀) - T0 = Matrix.vecMulVec (e0 w) rf' := by
      rw [hadjF]; exact hrf'
    have hz := xzero_of_first_row hW (Fp s₀) (Fp i) (Fm (M - i)) P0 T0 r r' rf rf' hdual hr hr'
      hA1 hA2
    obtain ⟨t, ht⟩ : ∃ t : LambdaField, Fp i = Fp s₀ + t • E0 w W :=
      ⟨corner (Fp i - Fp s₀) / constantCoeff W, by rw [← sub_eq_zero, ← hz]; abel⟩
    exact ⟨c + c' + t, by rw [ht, hFs, add_assoc, ← add_smul]⟩
  refine fun i hi1 hi2 hJi => ⟨hplus i hi1 hi2 hJi, ?_⟩
  obtain ⟨ν, hν⟩ := hplus (M - i) (by omega) (by omega) (hJ i hi1 hi2 hJi)
  refine ⟨ν, ?_⟩
  have h := hstarF (M - i) (by omega) (by omega) (hJ i hi1 hi2 hJi)
  rw [show M - (M - i) = i by omega] at h
  rw [h, hν, adj_add, adj_smul, adj_E0 hW]
  rfl

end SkewRestorationClock.Compensation
