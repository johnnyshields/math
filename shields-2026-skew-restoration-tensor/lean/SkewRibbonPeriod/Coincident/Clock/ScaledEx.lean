-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Clock/ScaledEx.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Clock/ScaledEx.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Clock/ScaledEx.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Clock.GraphEx
import SkewRibbonPeriod.Coincident.Entry.CoherentLiteral

/-!
# The scaled graph sums with prescribed nonvanishing minors

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`; `eq:coincident-leading`).

`graph_literal_scaled_ex` is `graph_literal_scaled` with the generator specialization also
making a prescribed finite set of feasible sorted minors nonzero.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset HahnSeries Contacts

/-- **The three graph sums on own label sets and a scaled coherent generator, with prescribed
nonvanishing minors.** -/
theorem graph_literal_scaled_ex {ι : Type*} [Fintype ι] (hne : Nonempty ι) {X Y : Finset ℤ} {m u : ℤ}
    {ZE ZF : ι → Finset ℤ} (S : ∀ k, StandingF X Y (ZE k) (ZF k) m u 0)
    (hint : ∀ k, ∀ z ∈ ZE k \ ZF k ∪ ZF k \ ZE k, 0 < z ∧ z < u)
    (Ex : Finset (Finset ℤ × Finset ℤ)) (hEx : ∀ q ∈ Ex, Feas q.1 q.2) :
    ∃ hr : ℤ → ℝ, (∀ k < 0, hr k = 0) ∧ (∀ q ∈ Ex, sdet hr q.1 q.2 ≠ 0) ∧
      ∀ (c : HahnSeries ℤ ℝ), c ≠ 0 → ∀ RE LE RF LF : ι → ℤ → HahnSeries ℤ ℝ,
        (∀ k, ContactData (fun d => c * hSeries hr d) (X ∪ ZE k) (X ∪ ZF k) (Y ∪ ZE k) (Y ∪ ZF k)
          u 0 (RE k) (LE k) (RF k) (LF k)) →
        ((∃ θ : ℤ, 0 ≤ θ ∧ ∑ k, (balanced (fun d => c * hSeries hr d) (X ∪ ZF k) (Y ∪ ZE k) u 0
              (LF k) (RE k) +
            (θ : HahnSeries ℤ ℝ) * (pairing (fun d => c * hSeries hr d) (X ∪ ZF k) (Y ∪ ZE k)
              (LF k) (RE k) -
              pairing (fun d => c * hSeries hr d) (X ∪ ZE k) (Y ∪ ZE k) (LE k) (RE k))) = 0) ∨
          (∃ R : ℤ, u - 1 ≤ R ∧
            (∀ k, pairing (fun d => c * hSeries hr d) (X ∪ ZE k) (Y ∪ ZE k) (LE k) (RE k) =
              pairing (fun d => c * hSeries hr d) (X ∪ ZF k) (Y ∪ ZF k) (LF k) (RF k)) ∧
            ∑ k, (balanced (fun d => c * hSeries hr d) (X ∪ ZF k) (Y ∪ ZE k) u 0 (LF k) (RE k) +
              ((-R - u : ℤ) : HahnSeries ℤ ℝ) *
                (pairing (fun d => c * hSeries hr d) (X ∪ ZF k) (Y ∪ ZE k) (LF k) (RE k) -
                  pairing (fun d => c * hSeries hr d) (X ∪ ZE k) (Y ∪ ZE k) (LE k) (RE k))) = 0) ∨
          ((∀ k, (ZE k).card = (ZF k).card) ∧
            ∑ k, (pairing (fun d => c * hSeries hr d) (X ∪ ZF k) (Y ∪ ZE k) (LF k) (RE k) -
              pairing (fun d => c * hSeries hr d) (X ∪ ZE k) (Y ∪ ZE k) (LE k) (RE k)) = 0)) →
        ∀ k, ZE k = ZF k := by
  haveI : Nonempty ι := hne
  obtain ⟨hr, hneg, hExnz, H⟩ := shifted_graph_literal_ex S hint Ex hEx
  refine ⟨hr, hneg, hExnz, fun c hc RE LE RF LF hd hsum => ?_⟩
  have hd' := fun k => (hd k).of_smul hc
  refine H RE LE RF LF hd' ?_
  -- the union label sets and the generator `hSeries hr`
  set hs := hSeries hr
  have rE : ∀ k, X ∪ ZE k ⊆ RigidSetup.rows X (ZE k) (ZF k) := fun k => subset_union_left
  have rF : ∀ k, X ∪ ZF k ⊆ RigidSetup.rows X (ZE k) (ZF k) := fun k => subset_union_right
  have cE : ∀ k, Y ∪ ZE k ⊆ RigidSetup.cols Y (ZE k) (ZF k) := fun k => subset_union_left
  have cF : ∀ k, Y ∪ ZF k ⊆ RigidSetup.cols Y (ZE k) (ZF k) := fun k => subset_union_right
  have pFE : ∀ k, pairing hs (RigidSetup.rows X (ZE k) (ZF k)) (RigidSetup.cols Y (ZE k) (ZF k))
      (LF k) (RE k) = pairing hs (X ∪ ZF k) (Y ∪ ZE k) (LF k) (RE k) := fun k =>
    pairing_superset (rF k) (cE k) (hd' k).LF_supp (hd' k).RE_supp
  have pEE : ∀ k, pairing hs (RigidSetup.rows X (ZE k) (ZF k)) (RigidSetup.cols Y (ZE k) (ZF k))
      (LE k) (RE k) = pairing hs (X ∪ ZE k) (Y ∪ ZE k) (LE k) (RE k) := fun k =>
    pairing_superset (rE k) (cE k) (hd' k).LE_supp (hd' k).RE_supp
  have pFF : ∀ k, pairing hs (RigidSetup.rows X (ZE k) (ZF k)) (RigidSetup.cols Y (ZE k) (ZF k))
      (LF k) (RF k) = pairing hs (X ∪ ZF k) (Y ∪ ZF k) (LF k) (RF k) := fun k =>
    pairing_superset (rF k) (cF k) (hd' k).LF_supp (hd' k).RF_supp
  have bFE : ∀ k, balanced hs (RigidSetup.rows X (ZE k) (ZF k)) (RigidSetup.cols Y (ZE k) (ZF k))
      u 0 (LF k) (RE k) = balanced hs (X ∪ ZF k) (Y ∪ ZE k) u 0 (LF k) (RE k) := fun k =>
    balanced_superset (rF k) (cE k) (hd' k).LF_supp (hd' k).RE_supp
  have sc : ∀ θ : ℤ, ∑ k, (balanced (fun d => c * hs d) (X ∪ ZF k) (Y ∪ ZE k) u 0 (LF k) (RE k) +
      (θ : HahnSeries ℤ ℝ) * (pairing (fun d => c * hs d) (X ∪ ZF k) (Y ∪ ZE k) (LF k) (RE k) -
        pairing (fun d => c * hs d) (X ∪ ZE k) (Y ∪ ZE k) (LE k) (RE k))) =
      c * ∑ k, shiftedCurrent hs (RigidSetup.rows X (ZE k) (ZF k))
        (RigidSetup.cols Y (ZE k) (ZF k)) u 0 θ (LE k) (LF k) (RE k) := fun θ => by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    unfold shiftedCurrent
    rw [pFE, pEE, bFE, balanced_smul, pairing_smul, pairing_smul]
    ring
  rcases hsum with ⟨θ, hθ, h0⟩ | ⟨R, hR, hf, h0⟩ | ⟨hcard, h0⟩
  · left
    refine ⟨θ, hθ, ?_⟩
    rw [sc] at h0
    exact (mul_eq_zero.mp h0).resolve_left hc
  · right; left
    refine ⟨R, hR, fun k => ?_, ?_⟩
    · have := hf k
      rw [pairing_smul, pairing_smul] at this
      rw [pEE, pFF]
      exact mul_left_cancel₀ hc this
    · rw [sc] at h0
      exact (mul_eq_zero.mp h0).resolve_left hc
  · right; right
    refine ⟨hcard, ?_⟩
    have e : ∑ k, (pairing (fun d => c * hs d) (X ∪ ZF k) (Y ∪ ZE k) (LF k) (RE k) -
        pairing (fun d => c * hs d) (X ∪ ZE k) (Y ∪ ZE k) (LE k) (RE k)) =
        c * ∑ k, (pairing hs (RigidSetup.rows X (ZE k) (ZF k)) (RigidSetup.cols Y (ZE k) (ZF k))
            (LF k) (RE k) -
          pairing hs (RigidSetup.rows X (ZE k) (ZF k)) (RigidSetup.cols Y (ZE k) (ZF k))
            (LE k) (RE k)) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [pFE, pEE, pairing_smul, pairing_smul]
      ring
    rw [e] at h0
    exact (mul_eq_zero.mp h0).resolve_left hc

end SkewRibbonPeriod
