/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymPrivate
import SkewRestorationBash.OrdinaryRemoteOriginalCaller

/-!
# From the paired band comparison to the decomposition of the mate's bands

The original paired comparison on each marked band is a sum identity.  Given the source's
decomposition \(Z_\sigma - \mathrm{bit}\cdot U\) and any bit allocation of the mate with the same
pair count, the sum identity is exactly the existence of a signed defect \(X\) with the stated
decomposition in both directions.  This is the step from the sum to the individual bands.
Nothing here says anything about \(X\) itself: that it vanishes on the upper triangle is what the
ELOOP stack proves, from the periodicity and seed that remain to be produced.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing
open SkewCoframeRigidity.Coframe (CohField)

/-- Algebra of the step: a sum identity gives the signed defect. -/
theorem band_decomposition_of_sum {w : ℕ}
    {Bh₀ Bh₁ Z₀ Z₁ U : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField} {c₀ c₁ : CohField}
    (hsum : Bh₀ + Bh₁ = Z₀ + Z₁ - (c₀ + c₁) • U) :
    ∃ X : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField,
      Bh₀ = Z₀ - c₀ • U + X ∧ Bh₁ = Z₁ - c₁ • U + -X := by
  refine ⟨Bh₀ - Z₀ + c₀ • U, by abel, ?_⟩
  have h : Bh₁ = (Z₀ + Z₁ - (c₀ + c₁) • U) - Bh₀ := by rw [← hsum]; abel
  rw [h, add_smul]
  abel

/-- The mate's marked bands at every interior pin decompose over the source's reference zero
boards, for any bit allocation of the mate with the source's pair counts. -/
theorem ordinary_mate_band_decomposition {F H : Diagram} {N M p w : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hWhole : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1) (hN : N + 1 = M * p + w) (hp : w < p)
    (U : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (ZF : Bool → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (b bF : Bool → ℕ → Bool)
    (hCount : ∀ k, 0 < k → k < M →
      eloopBit (b false k) + eloopBit (b true k) =
        eloopBit (bF false k) + eloopBit (bF true k))
    (hDecF : ∀ σ k, 0 < k → k < M →
      oneTailBand (oneTailOriginalRead F hF hNF σ) p w k = ZF σ - eloopBit (bF σ k) • U) :
    ∃ X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField,
      ∀ σ k, 0 < k → k < M →
        oneTailBand (oneTailOriginalRead H hH hNH σ) p w k =
          ZF σ - eloopBit (b σ k) • U + (if σ then -X k else X k) := by
  have hX : ∀ k, ∃ X : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField,
      0 < k → k < M →
        oneTailBand (oneTailOriginalRead H hH hNH false) p w k = ZF false - eloopBit (b false k) • U + X ∧
        oneTailBand (oneTailOriginalRead H hH hNH true) p w k = ZF true - eloopBit (b true k) • U + -X := by
    intro k
    by_cases hk : 0 < k ∧ k < M
    · have hpair := ordinary_one_tail_original_band_pair hF hH hWhole hNF hNH hN hp hk.2
      dsimp only at hpair
      have hsum : oneTailBand (oneTailOriginalRead H hH hNH false) p w k +
          oneTailBand (oneTailOriginalRead H hH hNH true) p w k =
          ZF false + ZF true - (eloopBit (b false k) + eloopBit (b true k)) • U := by
        rw [hpair, hDecF false k hk.1 hk.2, hDecF true k hk.1 hk.2, hCount k hk.1 hk.2, add_smul]
        abel
      obtain ⟨X, h0, h1⟩ := band_decomposition_of_sum hsum
      exact ⟨X, fun _ _ => ⟨h0, h1⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  choose X hX using hX
  refine ⟨X, fun σ k hk hkM => ?_⟩
  cases σ
  · exact (hX k hk hkM).1
  · simpa only [Bool.false_eq_true, ite_false, ite_true] using (hX k hk hkM).2

end SkewRestorationBash
