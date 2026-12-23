/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedAllLiveDecomp
import SkewRestorationBash.Exit.MixedLiveBase

/-!
# The band decomposition of the all-live source

The source itself has the band part of `MixedAllLiveDecomposition` with `U = 0` and `X = 0`: its
interior bands are all equal, in both readings, and each differs from the cap band by a first-row
matrix.  This shows the shape of the statement is realized by real data.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- **The band part of the decomposition for the all-live source.** -/
theorem mixed_all_live_source_decomposition {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hAL : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = true)
    (hM3 : 3 ≤ span χ.D) :
    ∃ (Z Z' A A' : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField),
      (∀ a b : Fin (χ.ω.width + 1), a ≠ 0 → A a b = 0) ∧
      (∀ a b : Fin (χ.ω.width + 1), a ≠ 0 → A' a b = 0) ∧
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
        χ.ω.width 0 = Z - A ∧
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
        χ.ω.width 0 = Z' - A' ∧
      ∀ k, 0 < k → k < span χ.D →
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
          χ.ω.width k = Z ∧
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
          χ.ω.width k = Z' := by
  classical
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hF (H := χ.ω.compose χ.D) rfl
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  have hconst := mixed_c_source_marked_const_live hχ hW hc hI hph hF hNF hAL
  have hband : ∀ σ : Bool, ∀ k, 0 < k → k < span χ.D →
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ) χ.ω.period.toNat χ.ω.width k =
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ) χ.ω.period.toNat
        χ.ω.width 1 := by
    intro σ k hk hkM
    have h := hconst σ (k - 1) (by omega)
    have e1 : χ.ω.period.toNat + (k - 1) * χ.ω.period.toNat = k * χ.ω.period.toNat := by
      have hk' : k = (k - 1) + 1 := by omega
      conv_rhs => rw [hk']
      rw [Nat.add_mul, one_mul, add_comm]
    rw [e1] at h
    have hb : ∀ m, oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ)
        χ.ω.period.toNat χ.ω.width m =
        noTailWindow (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ) (m * χ.ω.period.toNat)
          (χ.ω.width + 1) := fun m => rfl
    rw [hb k, hb 1, one_mul]
    exact h
  obtain ⟨B1, g1, -, hd1⟩ := mixed_c_source_interior_surgery_any hχ hW hc hI hph hF hFTop hN hwp
    (by omega) cF (j := 1) (by omega) (by omega)
  obtain ⟨B2, g2, -, hd2⟩ := mixed_c_source_turned_surgery_live hχ hW hc hI hph hF hGr hN hwp
    (by omega) cFr (k := 1) (by omega) (by omega) (hAL (span χ.D - 1) (by omega) (by omega))
  refine ⟨oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
      χ.ω.width 1,
    oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
      χ.ω.width 1,
    Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField))
      (B1.physicalInverse.row 0 ᵥ* (capSeriesGauge χ.ω.width g1 :
        Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)),
    Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField))
      (B2.physicalInverse.row 0 ᵥ* (capSeriesGauge χ.ω.width g2 :
        Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)),
    ?_, ?_, ?_, ?_, fun k hk hkM => ⟨hband false k hk hkM, hband true k hk hkM⟩⟩
  · intro a b hab; simp [Matrix.vecMulVec_apply, hab]
  · intro a b hab; simp [Matrix.vecMulVec_apply, hab]
  · have h' := hd1
    show oneTailBand ⟨χ.ω.compose χ.D, hFTop⟩ _ _ 0 = oneTailBand ⟨χ.ω.compose χ.D, hFTop⟩ _ _ 1 - _
    rw [← h']; abel
  · have h' := hd2
    show oneTailBand ⟨rotate (χ.ω.compose χ.D), hGr⟩ _ _ 0 =
      oneTailBand ⟨rotate (χ.ω.compose χ.D), hGr⟩ _ _ 1 - _
    rw [← h']; abel

end SkewRestorationBash
