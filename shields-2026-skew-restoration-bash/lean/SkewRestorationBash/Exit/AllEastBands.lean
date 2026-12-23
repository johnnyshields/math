/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastExit
import SkewRestorationBash.Exit.LiveSiteGradient

/-!
# The all-east private stationarity from the marked bands of the mate

`ordinary_private_stationary_of_marked_bands_gradient` is generic in the source: it needs no live
pin.  At an all-east source it gives the private stationarity of the mate (item 1 of the all-east
exit) from

* the marked bands of the mate, with no live-site correction (`e = 0`): in each directed reading
  the band at every interior pin is a common board plus a strictly lower triangular change, the
  two changes opposite (`AllEastMateBands`), whose first row difference is the cap log-gradient of
  the two actual caps; and
* the exclusion of a change at the greatest nonzero index of that gradient
  (`BalancedGradientExcluded`).

The first is the content of the paper's repeated interior marked boards; the second is the
product-birth exclusion.  **Conditional on both.**  Intermediate form, not the delivered closer.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The marked bands of the mate at an all-east source, without live-site correction.** -/
def AllEastMateBands : Prop :=
  ∀ (H : Diagram) (χ : Chart) (s₀ : ℤ) (N : ℕ), AllEastEntrance H χ s₀ N →
    ∀ (hH : IsConnectedSkew H) (hNH : span H = N + 1)
      (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
      (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1)),
    ∃ (Z Z' : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
      (X : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField),
      (∀ k, 0 < k → k < span χ.D →
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k = Z + X k ∧
          oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width k = Z' - X k) ∧
      (∀ j ≤ span χ.D, ∀ x y : Fin (χ.ω.width + 1), x ≤ y → X j x y = 0) ∧
      ∀ q, (Z - Z') 0 q = capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
        (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard q

/-- **Item 1 of the all-east exit, from the marked bands of the mate and the exclusion.** -/
theorem allEastPrivateInput_of_bands (hB : AllEastMateBands)
    (hExcl : ∀ (H : Diagram) (χ : Chart) (s₀ : ℤ) (N : ℕ), AllEastEntrance H χ s₀ N →
      ∀ (hH : IsConnectedSkew H) (hNH : span H = N + 1)
        (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
        (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1)),
      BalancedGradientExcluded χ.ω χ.D H hH hNH
        (fun q => capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
          (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard q)) :
    AllEastPrivateInput := by
  intro H χ s₀ N hE
  have hE' := hE
  obtain ⟨hχ, hH, hEq, hI, hW, hHH, hph, hshort, hNF, hNH, hna, hae⟩ := hE'
  obtain ⟨hM, hw0, hpw, -, hSH, cF, cFr, cH, cHr⟩ := ordinary_one_tail_original_grid hχ hW hI hH hEq
  have hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega)
  have hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega)
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  obtain ⟨Z, Z', X, hband, hup, hd⟩ := hB H χ s₀ N hE hH hNH hd₀ hd₁
  exact ordinary_private_stationary_of_marked_bands_gradient hω hp hph hχ.1.1 hI hM hH hEq hNF hNH
    Z Z' 0 X (fun _ => 0)
    (fun q => capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
      (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard q) hd
    (fun k hk hkM => by simpa using hband k hk hkM) hup (hExcl H χ s₀ N hE hH hNH hd₀ hd₁)

end SkewRestorationBash
