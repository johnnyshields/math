-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Alternative/Scalar.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Contacts.Leading.RowExtension
import SkewRibbonPeriod.Contacts.Leading.Unconditional

/-!
# The geometric currents behind the alternative scalar

Formalizes `shields-2026-skew-ribbon-period.tex`, section "An alternative geometric realization of
the scalar" (`app:alternative`, `prop:alternative-scalar`), the three deductions from the vanishing
whole scalar to the comparison of the two modified cap cofaces.

The source scalar equals the balanced current `B_{r,t}(Ê, F̂)` (ordinary case), the contraction
`L_F^t M R_ext` (mixed `10`) or its row mirror (mixed `01`), each up to nonzero normalization
constants.  `alt_scalar_ordinary` gives `Ê = F̂` from `B = 0` under the directional domains,
`alt_scalar_mixed_10` gives `Z_F̂ ⊆ Z_Ê`, and `alt_scalar_mixed_01` gives `Z_Ê ⊆ Z_F̂`; the
normalization constants are arbitrary nonzero series.  The directional and extension domains are
hypotheses: they are the conclusions of the end-pole filter, and the identification of the source
readers with these vectors is that of the modified-cap table.

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Finset HahnSeries

variable {K : Type*} [CommRing K]

theorem balanced_mul (h : ℤ → K) (rows cols : Finset ℤ) (r t : ℤ) (L R : ℤ → K) (a b : K) :
    balanced h rows cols r t (fun i => a * L i) (fun j => b * R j) =
      a * b * balanced h rows cols r t L R := by
  unfold balanced
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem pairing_mul (h : ℤ → K) (rows cols : Finset ℤ) (L R : ℤ → K) (a b : K) :
    pairing h rows cols (fun i => a * L i) (fun j => b * R j) =
      a * b * pairing h rows cols L R := by
  unfold pairing
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

variable {X Y ZE ZF : Finset ℤ} {m r t v u : ℤ}

/-- `prop:alternative-scalar`, ordinary case: the vanishing scalar `-B_{r,t}(Ê, F̂)`, for any
nonzero normalizations of the two source vectors, gives `Ê = F̂` literally. -/
theorem alt_scalar_ordinary (S : StandingF X Y ZE ZF m r t)
    (hE : ∀ z ∈ ZE \ ZF, 0 < z ∧ z < r) (hF : ∀ z ∈ ZF \ ZE, t < z ∧ z < m) :
    ∃ hr : ℤ → ℝ, (∀ k < 0, hr k = 0) ∧
      ∀ RE LE RF LF : ℤ → HahnSeries ℤ ℝ,
        ContactData (hSeries hr) (X ∪ ZE) (X ∪ ZF) (Y ∪ ZE) (Y ∪ ZF) r t RE LE RF LF →
        ∀ cL cR : HahnSeries ℤ ℝ, cL ≠ 0 → cR ≠ 0 →
          balanced (hSeries hr) (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) r t
            (fun i => cL * LF i) (fun j => cR * RE j) = 0 → ZE = ZF := by
  obtain ⟨hr, hneg, H⟩ := directional_contact S hE hF
  refine ⟨hr, hneg, fun RE LE RF LF c cL cR hL hR h0 => ?_⟩
  rw [balanced_mul] at h0
  have := (H RE LE RF LF c).mp
  exact this ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero hL hR))

/-- `prop:alternative-scalar`, mixed state `10`: the vanishing Hall scalar gives
`Z_F̂ ⊆ Z_Ê`. -/
theorem alt_scalar_mixed_10 (S : ExtStanding X Y ZE ZF m t v)
    (hdom : ∀ z ∈ ZF \ ZE, t < z ∧ z < v) :
    ∃ hr : ℤ → ℝ, (∀ k < 0, hr k = 0) ∧
      ∀ Rext Lt : ℤ → HahnSeries ℤ ℝ,
        (∀ j, j ∉ insert v (Y ∪ ZE) → Rext j = 0) →
        (∀ i ∈ X ∪ ZE, rightImage (hSeries hr) (insert v (Y ∪ ZE)) Rext i = 0) →
        Rext 0 = 1 →
        (∀ i, i ∉ X ∪ ZF → Lt i = 0) →
        (∀ j ∈ Y ∪ ZF, j ≠ t → leftImage (hSeries hr) (X ∪ ZF) Lt j = 0) →
        Lt m = 1 →
        ∀ cL cR : HahnSeries ℤ ℝ, cL ≠ 0 → cR ≠ 0 →
          pairing (hSeries hr) ((X ∪ ZE) ∪ (X ∪ ZF)) (insert v ((Y ∪ ZE) ∪ (Y ∪ ZF)))
            (fun i => cL * Lt i) (fun j => cR * Rext j) = 0 → ZF ⊆ ZE := by
  obtain ⟨hr, hneg, H⟩ := column_extension S hdom
  refine ⟨hr, hneg, fun Rext Lt h1 h2 h3 h4 h5 h6 cL cR hL hR h0 => ?_⟩
  rw [pairing_mul] at h0
  exact ((H Rext Lt h1 h2 h3 h4 h5 h6).mp
    ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero hL hR)))

/-- `prop:alternative-scalar`, mixed state `01`: the row-extension mirror with the roles of the
two diagrams interchanged gives `Z_Ê ⊆ Z_F̂`. -/
theorem alt_scalar_mixed_01 (S : StandingF X Y ZF ZE m r 0) (hu0 : 0 ≤ u) (hur : u < r)
    (huX : u ∉ X) (huE : u ∉ ZF) (huF : u ∉ ZE) (hdom : ∀ z ∈ ZE \ ZF, u < z ∧ z < r) :
    ∃ hr : ℤ → ℝ, (∀ k < 0, hr k = 0) ∧
      ∀ Lext RE : ℤ → HahnSeries ℤ ℝ,
        (∀ i, i ∉ insert u (X ∪ ZF) → Lext i = 0) →
        (∀ j ∈ Y ∪ ZF, leftImage (hSeries hr) (insert u (X ∪ ZF)) Lext j = 0) →
        Lext m = 1 →
        (∀ j, j ∉ Y ∪ ZE → RE j = 0) →
        (∀ i ∈ X ∪ ZE, i ≠ r → rightImage (hSeries hr) (Y ∪ ZE) RE i = 0) →
        RE 0 = 1 →
        ∀ cL cR : HahnSeries ℤ ℝ, cL ≠ 0 → cR ≠ 0 →
          pairing (hSeries hr) (insert u ((X ∪ ZF) ∪ (X ∪ ZE))) ((Y ∪ ZF) ∪ (Y ∪ ZE))
            (fun i => cL * Lext i) (fun j => cR * RE j) = 0 → ZE ⊆ ZF := by
  obtain ⟨hr, hneg, H⟩ := row_extension S hu0 hur huX huE huF hdom
  refine ⟨hr, hneg, fun Lext RE h1 h2 h3 h4 h5 h6 cL cR hL hR h0 => ?_⟩
  rw [pairing_mul] at h0
  exact ((H Lext RE h1 h2 h3 h4 h5 h6).mp
    ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero hL hR)))

end Contacts

end SkewRibbonPeriod
