-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Operators.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Operators.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Operators.lean (dependency closure of the cell admission)
import SkewJacobiNegative.CompleteAlgebra
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Algebra.MvPolynomial.Derivation

/-!
# Hall and weighted derivations and the Witt-type bracket

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, `prop:empty-exit`): its fixed-clock bracket uses the Hall and weighted derivations
defined in `sec:response`.

On the complete-generator ring with `h₀ = 1` and `h_j = 0` for `j < 0`, the Hall derivation is
`δ_s = ∑_{j ≥ s} h_{j-s} ∂_{h_j}` and the weighted derivation is
`V_s = ∑_{j ≥ s} (j - s) h_{j-s} ∂_{h_j}`.  For an integer `N` put `𝓛_s = V_s - (N - s) δ_s`.
Then `[𝓛_s, 𝓛_t] = (s - t) 𝓛_{s+t}`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative MvPolynomial

-- Kept beside `Response.hallDer` on `Lambda`: sharing it changes the
-- `Algebra ℚ (FractionRing Lambda)` instance and breaks the build.
/-- The Hall derivation `δ_s`, with `δ_s h_k = h_{k-s}`. -/
noncomputable def hallDer (s : ℕ) : Derivation ℚ CompleteRing CompleteRing :=
  MvPolynomial.mkDerivation ℚ fun k : ℕ+ => complete ((k : ℤ) - s)

/-- The weighted derivation `V_s`, with `V_s h_k = (k - s) h_{k-s}`. -/
noncomputable def weightDer (s : ℕ) : Derivation ℚ CompleteRing CompleteRing :=
  MvPolynomial.mkDerivation ℚ fun k : ℕ+ => (((k : ℤ) - s : ℤ) : ℚ) • complete ((k : ℤ) - s)

/-- The combination `𝓛_s = V_s - (N - s) δ_s`. -/
noncomputable def wittDer (N : ℤ) (s : ℕ) : Derivation ℚ CompleteRing CompleteRing :=
  weightDer s - (((N - s : ℤ)) : ℚ) • hallDer s

theorem hallDer_X (s : ℕ) (k : ℕ+) : hallDer s (X k) = complete ((k : ℤ) - s) := by
  unfold hallDer
  exact MvPolynomial.mkDerivation_X ℚ _ k

theorem weightDer_X (s : ℕ) (k : ℕ+) :
    weightDer s (X k) = (((k : ℤ) - s : ℤ) : ℚ) • complete ((k : ℤ) - s) := by
  unfold weightDer
  exact MvPolynomial.mkDerivation_X ℚ _ k

/-- `δ_s h_j = h_{j-s}` for every signed index `j` (`s ≥ 1`). -/
theorem hallDer_complete {s : ℕ} (hs : 1 ≤ s) (j : ℤ) :
    hallDer s (complete j) = complete (j - s) := by
  rcases lt_trichotomy j 0 with h | h | h
  · rw [complete_of_neg h, complete_of_neg (by omega)]; simp
  · subst h; rw [complete_zero, complete_of_neg (by omega)]; simp
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h.le
    have : complete (n : ℤ) = X (Nat.toPNat n (by omega)) :=
      complete_nat (Nat.toPNat n (by omega))
    rw [this, hallDer_X]
    rfl

/-- `V_s h_j = (j - s) h_{j-s}` for every signed index `j` (`s ≥ 1`). -/
theorem weightDer_complete {s : ℕ} (hs : 1 ≤ s) (j : ℤ) :
    weightDer s (complete j) = ((j - s : ℤ) : ℚ) • complete (j - s) := by
  rcases lt_trichotomy j 0 with h | h | h
  · rw [complete_of_neg h, complete_of_neg (by omega)]; simp
  · subst h; rw [complete_zero, complete_of_neg (by omega)]; simp
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h.le
    have : complete (n : ℤ) = X (Nat.toPNat n (by omega)) :=
      complete_nat (Nat.toPNat n (by omega))
    rw [this, weightDer_X]
    rfl

/-- `𝓛_s h_j = (j - N) h_{j-s}` for every signed index `j` (`s ≥ 1`). -/
theorem wittDer_complete (N : ℤ) {s : ℕ} (hs : 1 ≤ s) (j : ℤ) :
    wittDer N s (complete j) = ((j - N : ℤ) : ℚ) • complete (j - s) := by
  unfold wittDer
  rw [Derivation.sub_apply, Derivation.smul_apply, weightDer_complete hs,
    hallDer_complete hs, ← sub_smul]
  congr 1
  push_cast
  ring

/-- The bracket relation `[𝓛_s, 𝓛_t] = (s - t) 𝓛_{s+t}`. -/
theorem wittDer_bracket (N : ℤ) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ⁅wittDer N s, wittDer N t⁆ = (((s : ℤ) - t : ℤ) : ℚ) • wittDer N (s + t) := by
  apply MvPolynomial.derivation_ext
  intro k
  have hk : (X k : CompleteRing) = complete ((k : ℤ)) := by
    have := complete_nat k
    rw [← this]
  rw [Derivation.commutator_apply, Derivation.smul_apply, hk, wittDer_complete N ht,
    wittDer_complete N hs, Derivation.map_smul, Derivation.map_smul, wittDer_complete N hs,
    wittDer_complete N ht, wittDer_complete N (by omega : 1 ≤ s + t)]
  have e1 : (k : ℤ) - t - s = (k : ℤ) - ((s + t : ℕ) : ℤ) := by push_cast; ring
  have e2 : (k : ℤ) - s - t = (k : ℤ) - ((s + t : ℕ) : ℤ) := by push_cast; ring
  rw [e1, e2, smul_smul, smul_smul, smul_smul, ← sub_smul]
  congr 1
  push_cast
  ring

end SkewRibbonPeriod
