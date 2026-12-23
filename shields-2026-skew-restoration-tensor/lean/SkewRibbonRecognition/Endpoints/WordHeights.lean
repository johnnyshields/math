-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/WordHeights.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/WordHeights.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/WordHeights.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.SpliceHeights
import SkewRibbonRecognition.Endpoints.CapFlags

/-!
# Heights of a connected diagram from its words

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`).

The height of a connected diagram at the relative content `x` is `1 + ∑_{1 ≤ y ≤ x} (A_y - B_y)`, so
it depends only on the words at the internal positions up to `x`.  The `betaWord` of the beta diagram
of the profile of a connected diagram is the pair of its words.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity SkewRibbonRecognition.Comparison

/-- The height `1 + ∑_{1 ≤ y ≤ x} (A_y - B_y)` read off the words of a diagram. -/
noncomputable def bhD (D : Diagram) (x : ℤ) : ℤ :=
  1 + ∑ y ∈ Finset.Icc 1 x, (SkewGluing.wordA D y - SkewGluing.wordB D y)

theorem bhD_succ (D : Diagram) (n : ℕ) :
    bhD D ((n : ℤ) + 1) = bhD D n +
      (SkewGluing.wordA D ((n : ℤ) + 1) - SkewGluing.wordB D ((n : ℤ) + 1)) := by
  unfold bhD
  have : Finset.Icc (1 : ℤ) ((n : ℤ) + 1) = insert ((n : ℤ) + 1) (Finset.Icc (1 : ℤ) (n : ℤ)) := by
    ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [this, Finset.sum_insert (by simp)]
  ring

theorem hwd_eq_bhD {D : Diagram} {x : ℤ} (h0 : 0 ≤ x) (h1 : x < (span D : ℤ)) :
    hwd D x = bhD D x := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  induction n with
  | zero => simp [hwd, bhD, Yw, Xw]
  | succ n ih =>
    have e : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    rw [e] at h1 ⊢
    rw [bhD_succ, ← ih (by omega) (by omega)]
    unfold hwd
    have h2 : Finset.Icc (0 : ℤ) ((n : ℤ) + 1) =
        insert ((n : ℤ) + 1) (Finset.Icc (0 : ℤ) (n : ℤ)) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h2, Finset.sum_insert (by simp)]
    have hy : Yw D ((n : ℤ) + 1) = SkewGluing.wordA D ((n : ℤ) + 1) := by
      unfold Yw; rw [if_neg (by omega), if_neg (by omega)]
    have hx : Xw D ((n : ℤ) + 1) = SkewGluing.wordB D ((n : ℤ) + 1) := by
      unfold Xw; rw [if_neg (by omega), if_neg (by omega)]
    rw [hy, hx]; ring

theorem heightAt_eq_bhD {D : Diagram} (hD : IsConnectedSkew D) {x : ℤ} (h0 : 0 ≤ x)
    (h1 : x < (span D : ℤ)) : heightAt D x = bhD D x := by
  rw [heightAt_eq hD h0 h1, ← hwd_eq_height hD h0 h1, hwd_eq_bhD h0 h1]

/-- Equal words up to `x` give equal heights at `x`. -/
theorem bhD_congr {D Y : Diagram} {x : ℤ}
    (hA : ∀ y : ℤ, 1 ≤ y → y ≤ x → SkewGluing.wordA D y = SkewGluing.wordA Y y)
    (hB : ∀ y : ℤ, 1 ≤ y → y ≤ x → SkewGluing.wordB D y = SkewGluing.wordB Y y) :
    bhD D x = bhD Y x := by
  unfold bhD
  have : ∑ y ∈ Finset.Icc 1 x, (SkewGluing.wordA D y - SkewGluing.wordB D y) =
      ∑ y ∈ Finset.Icc 1 x, (SkewGluing.wordA Y y - SkewGluing.wordB Y y) :=
    Finset.sum_congr rfl fun y hy => by
      rw [Finset.mem_Icc] at hy
      rw [hA y hy.1 hy.2, hB y hy.1 hy.2]
  rw [this]

/-- The `betaWord` of the beta diagram of the profile of a connected diagram is its pair of words. -/
theorem betaWord_profile {D : Diagram} (hD : IsConnectedSkew D) {k : ℤ} (h1 : 1 ≤ k)
    (h2 : k < (span D : ℤ)) :
    betaWord (betaDiagramOf (cellProfile D).2) k = (SkewGluing.wordA D k, SkewGluing.wordB D k) := by
  rw [wordA_eq_betaY hD h1 h2, wordB_eq_betaX hD h1 h2]
  unfold betaWord
  simp only [betaDiagramOf, mem_betaX_iff, mem_betaY_iff]
  ext
  · by_cases h : ∃ i, (cellProfile D).2.zeta i = k <;> simp [h]
  · by_cases h : ∃ i, (cellProfile D).2.xi i = k <;> simp [h]

end SkewRibbonRecognition.Endpoints
