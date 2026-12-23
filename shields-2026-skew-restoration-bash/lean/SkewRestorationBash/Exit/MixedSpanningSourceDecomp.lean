/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedSpanningBalanced
import SkewRestorationBash.Exit.MixedSourceTurned
import SkewRestorationBash.Exit.MixedLiveSourceDecomp

/-!
# The band decomposition of the all-east source

The all-east source taken as its own mate realizes every clause of `MixedSpanningDecomposition`
with the correction `X = 0`: its interior bands are all equal in each reading (equal coarse bits) and
each differs from the first band by a first-row matrix.  This shows that the statement of the
decomposition is satisfiable by real data; it is not evidence about a changing mate, and the unit
exclusion holds trivially for the source since its private windows repeat.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- **The all-east source realizes the band decomposition.** -/
theorem mixed_spanning_source_decomposition {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = false)
    (hM2 : 2 ≤ span χ.D) :
    ∃ (Z Z' A A' : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
      (X : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField),
      (∀ a b : Fin (χ.ω.width + 1), a ≠ 0 → A a b = 0) ∧
      (∀ a b : Fin (χ.ω.width + 1), a ≠ 0 → A' a b = 0) ∧
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
        χ.ω.width 0 = Z - A ∧
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
        χ.ω.width 0 = Z' - A' ∧
      (∀ k, 0 < k → k < span χ.D →
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
            χ.ω.width k = Z + X k ∧
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
            χ.ω.width k = Z' - X k) ∧
      (∀ j, j ≤ span χ.D → ∀ x y : Fin (χ.ω.width + 1), x ≤ y → X j x y = 0) := by
  classical
  have hFTop := cells_top_of_span hF hNF
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, -, -⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hF (H := χ.ω.compose χ.D) rfl
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hM0 : 0 < span χ.D := by omega
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hww
  let bf : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField := fun k =>
    oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) p w k
  let bt : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField := fun k =>
    oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) p w k
  have ef : ∀ k, 0 < k → k < span χ.D → bf k = bf 1 := fun k hk hkM =>
    mixed_c_source_band_eq_of_bits hχ hW hc hI hph hF hNF hN cF hk hkM one_pos (by omega)
      (by rw [hAE k hk hkM, hAE 1 one_pos (by omega)])
  have et : ∀ k, 0 < k → k < span χ.D → bt k = bt 1 := by
    intro k hk hkM
    have h := mixed_c_source_marked_class_eq_turned hχ hW hc hI hph hF hNF
      (j := k - 1) (j' := 0) (by omega) (by omega)
      (by rw [show k - 1 + 1 = k by omega, hAE _ (by omega) (by omega),
        hAE _ (by omega) (by omega)])
    have e1 : ∀ m : ℕ, 0 < m → p + (m - 1) * p = m * p := by
      intro m hm
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rw [Nat.add_mul, one_mul, add_comm]
    have e0 : p + 0 * p = 1 * p := by simp
    rw [e1 k hk, e0] at h
    exact h
  obtain ⟨B1, g1, -, hd1⟩ := mixed_c_source_interior_surgery_any hχ hW hc hI hph hF hFTop hN hwp
    hM0 cF (j := 1) one_pos (by omega)
  obtain ⟨B2, g2, -, hd2⟩ := mixed_c_source_turned_surgery hχ hW hc hI hph hF hGr hN hwp hM0 cFr
    (k := 1) one_pos (by omega) (by simpa using hAE _ (by omega) (by omega))
  refine ⟨bf 1, bt 1, bf 1 - bf 0, bt 1 - bt 0, fun _ => 0, ?_, ?_, ?_, ?_,
    fun k hk hkM => ⟨?_, ?_⟩, fun _ _ _ _ _ => rfl⟩
  · intro a b ha
    have : bf 1 - bf 0 = _ := hd1
    rw [this]
    exact vecMulVec_single_apply_ne _ ha b
  · intro a b ha
    have : bt 1 - bt 0 = _ := hd2
    rw [this]
    exact vecMulVec_single_apply_ne _ ha b
  · show bf 0 = bf 1 - (bf 1 - bf 0)
    abel
  · show bt 0 = bt 1 - (bt 1 - bt 0)
    abel
  · show bf k = bf 1 + 0
    rw [ef k hk hkM]; simp
  · show bt k = bt 1 - 0
    rw [et k hk hkM]; simp

end SkewRestorationBash
