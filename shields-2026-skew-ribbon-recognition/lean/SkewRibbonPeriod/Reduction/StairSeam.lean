-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/StairSeam.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Reduction.SeamBands
import SkewRibbonPeriod.Coincident.Entry.StairChart

/-!
# The marked chart matrix with varying bands is the weighted seam polynomial

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, subsection "The whole marked-band determinant"; `eq:weighted-seam-ribbon`):
"Its actual signed inverse ratio is `q_i = (M(B_i)^{-1})_{0,u}` ... Expansion of the ordered block
inverse gives the entire polynomial" `W_L(x; q)`.

* `stairBorder_eq_borderMatV`: the bordered band-staircase matrix of `BandInverse` is the bordered
  band matrix `borderMatV` of `SeamBands`.
* `det_chartMatP`: for the padded chart matrix of the source (`chartMatP`, bands of different sizes
  padded by unit diagonal entries), the determinant is the product of the band determinants, two
  endpoint factors (from the end column and row of the phase `τ`), and the weighted seam polynomial `seamSum x q 0 L` with the port ratio
  `q_a = ((padBlock a)⁻¹)_{k₀, j₀}` of band `a` at the cut `a`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Matrix

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] in
/-- **The two bordered band matrices agree.** -/
theorem stairBorder_eq_borderMatV (L : ℕ) (M : ℕ → Matrix n n K) (x : ℕ → K) (j0 k0 : n)
    (c r : n → K) : stairBorder L M x j0 k0 c r = borderMatV L M j0 k0 x c r := by
  unfold stairBorder borderMatV
  congr 1
  · ext p q
    simp only [stairMat, bandMatV, rankOne, of_apply, Fin.val_inj]
    by_cases h : p.1 = q.1
    · simp [h]
    · by_cases h' : q.1 < p.1
      · simp [h, h', Fin.lt_def.mp h']
      · simp [h, h']
  · ext p u
    simp [stairEndCol, endCol, Fin.val_eq_zero_iff]
  · ext u p
    simp only [stairEndRow, endRow, of_apply]
    have : ((p.1 : ℕ) = L) ↔ p.1 = Fin.last L := by rw [Fin.ext_iff, Fin.val_last]
    simp only [this]

/-- **The padded chart determinant is the weighted seam polynomial.** -/
theorem det_chartMatP {g u L τ : ℕ} {Jv Kv : ℕ → n → Option ℕ} {lo x : ℕ → K}
    (hu : u < g) (hτ0 : 0 < τ) (hτu : τ < u) (hL : 0 < L)
    (hJ : ∀ a j β, Jv a j = some β → β ≤ u) (hK : ∀ a k γ, Kv a k = some γ → γ ≤ u) {j0 k0 : n}
    (hJu : ∀ a j, Jv a j = some u → j = j0) (hK0 : ∀ a k, Kv a k = some 0 → k = k0)
    (hj0 : ∀ a, Jv a j0 = some u) (hk0 : ∀ a, Kv a k0 = some 0)
    (hM : ∀ a ≤ L, (padBlock g u lo x Jv Kv a).det ≠ 0) :
    (chartMatP g u L τ Jv Kv lo x).det =
      (∏ a : Fin (L + 1), (padBlock g u lo x Jv Kv a).det) *
        ((padBlock g u lo x Jv Kv 0)⁻¹ *ᵥ fun j =>
          match Jv 0 j with | some β => topE g u lo x β τ | none => 0) k0 *
        endRho L (padBlock g u lo x Jv Kv) j0 (fun k =>
          match Kv L k with | some γ => topE g u lo x τ γ | none => 0) *
        seamSum x (portQ (padBlock g u lo x Jv Kv) j0 k0) 0 L := by
  rw [chartMatP_eq hu hτ0 hτu hL hJ hK hJu hK0 hj0 hk0, stairBorder_eq_borderMatV]
  exact det_borderMatV L _ j0 k0 x _ _ hM hL

end SkewRibbonPeriod
