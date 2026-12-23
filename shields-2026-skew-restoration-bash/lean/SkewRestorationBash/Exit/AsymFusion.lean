/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AsymReflect

/-!
# The candidate zero board is the fusion of the two caps at the cut

With `t' ≤ k₀ < s' < w` and `heightU U k₀ = 1`, the board that deletes row `s'` and column `t'`
has a square cut at `k₀`.  Its part at or below `k₀` has the rows and columns of the cap that
deletes the terminal row and the column `t'` (the reflected plus cap), and its part above `k₀` has
those of the cap that deletes row `s'` and column zero (the minus cap).  Both parts are nonempty
squares, so the cut is interior.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCofactorIndependence (BetaDiagram)

variable {n : ℕ}

/-- **The candidate zero board is the fusion of the two actual caps at the cut `k₀`.** -/
theorem e11_fusion (U : BetaDiagram (n + 1)) (hU : U.Connected) {w s' t' k0 : ℕ}
    (hw : (w : ℤ) = U.row 0 - U.col (Fin.last n)) (hs' : (s' : ℤ) ∈ Xpos U)
    (ht' : (t' : ℤ) ∈ Ypos U) (hsw : s' < w) (ht0 : 0 < t') (htk : t' ≤ k0) (hks : k0 < s')
    (hk0 : heightU U k0 = 1) :
    -- the board has a square cut at `k₀` and nonnegative prefix charge
    (SkewRibbonPeriod.height ((Xpos U).erase (s' : ℤ)) ((Ypos U).erase (t' : ℤ)) (k0 : ℤ) = 0 ∧
      ∀ l : ℤ, 0 ≤ SkewRibbonPeriod.height ((Xpos U).erase (s' : ℤ))
        ((Ypos U).erase (t' : ℤ)) l) ∧
    -- its part up to `k₀` is that of the plus cap
    ((((Xpos U).erase (s' : ℤ)).filter (· ≤ (k0 : ℤ)) =
        ((Xpos U).erase (w : ℤ)).filter (· ≤ (k0 : ℤ))) ∧
      (((Ypos U).erase (t' : ℤ)).filter (· ≤ (k0 : ℤ)) =
        ((Ypos U).erase (t' : ℤ)).filter (· ≤ (k0 : ℤ)))) ∧
    -- its part above `k₀` is that of the minus cap
    ((((Xpos U).erase (s' : ℤ)).filter (fun x => (k0 : ℤ) < x) =
        ((Xpos U).erase (s' : ℤ)).filter (fun x => (k0 : ℤ) < x)) ∧
      (((Ypos U).erase (t' : ℤ)).filter (fun x => (k0 : ℤ) < x) =
        ((Ypos U).erase 0).filter (fun x => (k0 : ℤ) < x))) ∧
    -- both parts are squares, and the cut is interior
    ((((Xpos U).erase (s' : ℤ)).filter (· ≤ (k0 : ℤ))).card =
        (((Ypos U).erase (t' : ℤ)).filter (· ≤ (k0 : ℤ))).card ∧
      (((Xpos U).erase (s' : ℤ)).filter (fun x => (k0 : ℤ) < x)).card =
        (((Ypos U).erase (t' : ℤ)).filter (fun x => (k0 : ℤ) < x)).card) ∧
    (0 < (((Ypos U).erase (t' : ℤ)).filter (· ≤ (k0 : ℤ))).card ∧
      0 < (((Xpos U).erase (s' : ℤ)).filter (fun x => (k0 : ℤ) < x)).card) := by
  classical
  have hz := e11_zero_board U hU hw hs' ht' hsw htk hks hk0
  have hX : (w : ℤ) ∈ Xpos U := by rw [hw]; exact top_mem_Xpos U
  refine ⟨hz, ⟨?_, rfl⟩, ⟨rfl, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨by omega, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨by omega, h2⟩, h3⟩
  · ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨by omega, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨by omega, h2⟩, h3⟩
  · have h := hz.1
    unfold SkewRibbonPeriod.height at h
    omega
  · have h := hz.1
    unfold SkewRibbonPeriod.height at h
    have hX' := card_Xpos U
    have hY' := card_Ypos U
    have h1 := Finset.card_filter_add_card_filter_not (s := (Xpos U).erase (s' : ℤ))
      (fun x => x ≤ (k0 : ℤ))
    have h2 := Finset.card_filter_add_card_filter_not (s := (Ypos U).erase (t' : ℤ))
      (fun x => x ≤ (k0 : ℤ))
    rw [Finset.card_erase_of_mem hs'] at h1
    rw [Finset.card_erase_of_mem ht'] at h2
    have e1 : ((Xpos U).erase (s' : ℤ)).filter (fun x => ¬ x ≤ (k0 : ℤ)) =
        ((Xpos U).erase (s' : ℤ)).filter (fun x => (k0 : ℤ) < x) :=
      Finset.filter_congr fun x _ => by omega
    have e2 : ((Ypos U).erase (t' : ℤ)).filter (fun x => ¬ x ≤ (k0 : ℤ)) =
        ((Ypos U).erase (t' : ℤ)).filter (fun x => (k0 : ℤ) < x) :=
      Finset.filter_congr fun x _ => by omega
    rw [e1] at h1
    rw [e2] at h2
    omega
  · refine Finset.card_pos.mpr ⟨0, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨⟨by omega, zero_mem_Ypos U⟩, by omega⟩
  · refine Finset.card_pos.mpr ⟨(w : ℤ), ?_⟩
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨⟨by omega, hX⟩, by omega⟩

end SkewRestorationBash
