/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymGapBoardOfEmb
import SkewRestorationBash.Exit.RibbonOrdinaryAsymBoardEval
import SkewRestorationBash.OrdinaryRemoteRationalLift
import SkewRestorationBash.OrdinaryRemotePoleValues
import SkewRestorationBash.OrdinaryRemoteOriginalCaller

/-!
# The weak lift of the mate's unknown heads from window boards

The unknown heads of the mate are the windows at the pins whose bits are all zero.  Each is a board
of the physical raw matrix with a polynomial inverse; their differences from the reference zero board
are the defects `X k`, and specializing at the pole gives the specialized defects.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing
open SkewCoframeRigidity.Coframe (CohField)

section WeakLift

variable {w : ℕ}

/-- The weak lift from per-pin window boards with polynomial inverses. -/
theorem weak_lift_of_window_boards {M : ℕ} (α : markedCapLowerField w) (known : ℕ → Prop)
    (X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (G : (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ)
    (Gh : (Matrix (Fin (w + 1)) (Fin (w + 1)) (markedCapLowerField w)[X])ˣ)
    (hGg : G = Units.map (noTailTopEval w).mapMatrix.toMonoidHom Gh)
    (m₀ : ℕ) (r₀ c₀ : Fin m₀ ↪ Fin (w + 1)) (V₀ : Matrix (Fin m₀) (Fin m₀) CohField)
    (Vp₀ : Matrix (Fin m₀) (Fin m₀) (markedCapLowerField w)[X])
    (h1₀ : (physicalRawMatrix (w + 1)).submatrix r₀ c₀ * V₀ = 1)
    (h2₀ : V₀ * (physicalRawMatrix (w + 1)).submatrix r₀ c₀ = 1)
    (hVp₀ : Vp₀.map (noTailTopEval w) = V₀)
    (hAX₀ : (affineHeadRaw w (livePhysicalLowerLetters w)).submatrix r₀ c₀ * Vp₀ = 1)
    (m : ℕ → ℕ) (r c : (k : ℕ) → Fin (m k) ↪ Fin (w + 1))
    (V : (k : ℕ) → Matrix (Fin (m k)) (Fin (m k)) CohField)
    (Vp : (k : ℕ) → Matrix (Fin (m k)) (Fin (m k)) (markedCapLowerField w)[X])
    (h1 : ∀ k, (physicalRawMatrix (w + 1)).submatrix (r k) (c k) * V k = 1)
    (h2 : ∀ k, V k * (physicalRawMatrix (w + 1)).submatrix (r k) (c k) = 1)
    (hVp : ∀ k, (Vp k).map (noTailTopEval w) = V k)
    (hAX : ∀ k, (affineHeadRaw w (livePhysicalLowerLetters w)).submatrix (r k) (c k) * Vp k = 1)
    (hX : ∀ k, 0 < k → k < M → ¬ known k →
      X k = normalizedInverse G (embeddedNegativeInverse (r k) (c k) (V k)) -
        normalizedInverse G (embeddedNegativeInverse r₀ c₀ V₀))
    (hkn : ∀ k, 0 < k → k < M → known k → X k = 0) :
    ∃ X₀ : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) (markedCapLowerField w),
      (∀ k, 0 < k → k < M →
        RemoteMatrixValue (noTailTopEval w) α (X k) (X₀ k)) ∧
      Nonempty (RemoteOriginalWeakLift M known X₀ X) := by
  classical
  let e := noTailTopEval w
  let ev : (markedCapLowerField w)[X] →+* markedCapLowerField w := Polynomial.evalRingHom α
  let AX := affineHeadRaw w (livePhysicalLowerLetters w)
  let raw := physicalRawMatrix (w + 1)
  let rawAt : Matrix (Fin (w + 1)) (Fin (w + 1)) (markedCapLowerField w) := AX.map ev
  -- the pole-specialized laws
  have e1 : ∀ {t : ℕ} (r' c' : Fin t ↪ Fin (w + 1)) (Vq : Matrix (Fin t) (Fin t) (markedCapLowerField w)[X]),
      AX.submatrix r' c' * Vq = 1 →
      rawAt.submatrix r' c' * Vq.map ev = 1 ∧ Vq.map ev * rawAt.submatrix r' c' = 1 := by
    intro t r' c' Vq h
    have h' : (AX.submatrix r' c').map ev * Vq.map ev = 1 := by
      rw [← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]
    have hsub : rawAt.submatrix r' c' = (AX.submatrix r' c').map ev := by
      ext i j; simp [rawAt, Matrix.map_apply]
    rw [hsub]
    exact ⟨h', mul_eq_one_comm.mp h'⟩
  let gaugeAt : (Matrix (Fin (w + 1)) (Fin (w + 1)) (markedCapLowerField w))ˣ :=
    Units.map ev.mapMatrix.toMonoidHom Gh
  let zero := gapBoardOfEmb raw r₀ c₀ V₀ h1₀ h2₀
  let zeroAt := gapBoardOfEmb rawAt r₀ c₀ (Vp₀.map ev) (e1 r₀ c₀ Vp₀ hAX₀).1 (e1 r₀ c₀ Vp₀ hAX₀).2
  let head : ℕ → OrdinaryGapBoard raw := fun k => gapBoardOfEmb raw (r k) (c k) (V k) (h1 k) (h2 k)
  let headAt : ℕ → OrdinaryGapBoard rawAt := fun k =>
    gapBoardOfEmb rawAt (r k) (c k) ((Vp k).map ev) (e1 (r k) (c k) (Vp k) (hAX k)).1
      (e1 (r k) (c k) (Vp k) (hAX k)).2
  -- the polynomial difference
  let P : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) (markedCapLowerField w)[X] := fun k =>
    normalizedInverse Gh (embeddedNegativeInverse (r k) (c k) (Vp k)) -
      normalizedInverse Gh (embeddedNegativeInverse r₀ c₀ Vp₀)
  have hPe : ∀ k, (P k).map e =
      normalizedInverse G (embeddedNegativeInverse (r k) (c k) (V k)) -
        normalizedInverse G (embeddedNegativeInverse r₀ c₀ V₀) := by
    intro k
    simp only [P]
    rw [Matrix.map_sub _ (map_sub e), hGg, ← hVp k, ← hVp₀, ← embed_map_ring, ← embed_map_ring,
      normalizedInverse_map_ring, normalizedInverse_map_ring]
  let X₀ : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) (markedCapLowerField w) := fun k =>
    if known k then 0 else
      normalizedInverse gaugeAt (headAt k).physicalInverse -
        normalizedInverse gaugeAt zeroAt.physicalInverse
  have hX₀ : ∀ k, ¬ known k → X₀ k = (P k).map ev := by
    intro k hk
    simp only [X₀, if_neg hk, P]
    rw [Matrix.map_sub _ (map_sub ev), gapBoardOfEmb_physicalInverse,
      gapBoardOfEmb_physicalInverse, ← embed_map_ring, ← embed_map_ring]
    show normalizedInverse (Units.map ev.mapMatrix.toMonoidHom Gh) _ -
      normalizedInverse (Units.map ev.mapMatrix.toMonoidHom Gh) _ = _
    rw [normalizedInverse_map_ring, normalizedInverse_map_ring]
  refine ⟨X₀, ?_, ⟨?_⟩⟩
  · intro k hk hkM
    by_cases hkn' : known k
    · have h0 := hkn k hk hkM hkn'
      refine ⟨0, 1, by simp, by simp [h0], by simp [X₀, hkn']⟩
    · refine ⟨P k, 1, by simp, ?_, ?_⟩
      · rw [hPe k, ← hX k hk hkM hkn', map_one, one_smul]
      · rw [hX₀ k hkn', Polynomial.eval_one, one_smul]
  · exact
      { raw := raw, rawAt := rawAt, head := head, headAt := headAt, zero := zero,
        zeroAt := zeroAt, gauge := G, gaugeAt := gaugeAt
        known_zero := fun k hk hkM hkn' => ⟨hkn k hk hkM hkn', by simp [X₀, hkn']⟩
        head_flags := fun k _ _ _ => ⟨rfl, rfl⟩
        zero_flags := ⟨rfl, rfl⟩
        original_defect := fun k hk hkM hkn' => by
          show X k = normalizedInverse G (head k).physicalInverse -
            normalizedInverse G zero.physicalInverse
          simp only [head, zero, gapBoardOfEmb_physicalInverse]
          exact hX k hk hkM hkn'
        specialized_defect := fun k hk hkM hkn' => by
          simp [X₀, hkn'] }

end WeakLift

end SkewRestorationBash
