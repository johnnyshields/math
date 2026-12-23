/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitLeading
import SkewRestorationBash.MixedPrivateSuffix
import SkewRestorationBash.MixedFlagReturn
import SkewRibbonPeriod.Aligned.Lift.Lists

/-!
# The connected diagrams of the end components of a split native zero board

A complete placed weak component of positive width has the closed profile on its local flag
lists, so it is the pair of beta lists of a connected diagram of span equal to its width.  The two
end components of a split native zero board are therefore the beta lists of two connected
diagrams, whose Schur functions are the full connected Schur functions of the ends.

The paper (`rs:equal-end-middle`): "... positive connected end components on \([0,B]\) and
\([w-B,w]\), where \(2B<w\), of the same whole \(\pi\)."

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing

/-- **A positive placed weak component is the pair of beta lists of a connected diagram.** -/
theorem exists_component_diagram {X Y : Finset ℤ} {a b : ℤ} (h : PlacedWeakComponent X Y a b)
    (hab : a < b) :
    ∃ D : Diagram, IsConnectedSkew D ∧ (span D : ℤ) = b - a ∧
      SkewRibbonPeriod.betaX D = localComponentFlags X a b ∧
      SkewRibbonPeriod.betaY D = localComponentFlags Y a b := by
  classical
  have hP := h.positive_profile hab
  obtain ⟨hsq, hXb, hYb, ⟨h0X, h0Y⟩, ⟨hwX, hwY⟩, hpos, -, -⟩ := hP
  have hcard : 0 < (localComponentFlags X a b).card := Finset.card_pos.mpr ⟨_, hwX⟩
  obtain ⟨n, hn⟩ : ∃ n, (localComponentFlags X a b).card = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos
    hcard).symm⟩
  obtain ⟨P, hPX, hPY, hP0⟩ := SkewRibbonPeriod.exists_profile_of_height (n := n)
    (X := localComponentFlags X a b) (Y := localComponentFlags Y a b) hn (hsq ▸ hn) h0Y
    (fun y hy => (hYb y hy).1)
    (fun x hx => lt_of_le_of_ne (hXb x hx).1 (fun e => h0X (e ▸ hx))) (R := b - a) hwX
    (fun x hx => (hXb x hx).2) (fun j hj0 hjw => hpos j hj0 hjw)
  refine ⟨P.cells, Profile.isConnectedSkew_cells P, ?_, ?_, ?_⟩
  · have := Profile.span_cells P
    rw [hP0] at this
    exact_mod_cast this
  · rw [SkewRibbonPeriod.betaX_cells, hPX]
  · rw [SkewRibbonPeriod.betaY_cells, hPY]

/-- **The two end components of a split native zero board are the beta lists of connected
diagrams.** -/
theorem tts_split_end_diagrams {χ : Chart} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hph : χ.ω.IsPhases s t) (ht : 0 < t) (hs0 : s < χ.ω.widthZ)
    (hnon : ¬ OrdinaryZeroSpans χ.ω.W s t) :
    ∃ b a : ℤ,
      PlacedWeakComponent ((ordinaryFullRows χ.ω.W).erase s) ((ordinaryFullCols χ.ω.W).erase t)
        0 b ∧
      PlacedWeakComponent ((ordinaryFullRows χ.ω.W).erase s) ((ordinaryFullCols χ.ω.W).erase t)
        a (span χ.ω.W : ℤ) ∧ t ≤ b ∧ b < s ∧ b < a ∧ a < (span χ.ω.W : ℤ) ∧
      ∃ DL DR : Diagram, IsConnectedSkew DL ∧ IsConnectedSkew DR ∧ (span DL : ℤ) = b ∧
        (span DR : ℤ) = (span χ.ω.W : ℤ) - a ∧
        SkewRibbonPeriod.betaX DL =
          localComponentFlags ((ordinaryFullRows χ.ω.W).erase s) 0 b ∧
        SkewRibbonPeriod.betaY DL =
          localComponentFlags ((ordinaryFullCols χ.ω.W).erase t) 0 b ∧
        SkewRibbonPeriod.betaX DR =
          localComponentFlags ((ordinaryFullRows χ.ω.W).erase s) a (span χ.ω.W : ℤ) ∧
        SkewRibbonPeriod.betaY DR =
          localComponentFlags ((ordinaryFullCols χ.ω.W).erase t) a (span χ.ω.W : ℤ) := by
  classical
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  obtain ⟨hsI, htC⟩ := tts_contacts_mem_flags hχ hW hHH hph ht hs0
  obtain ⟨hts, bb, aa, hfirst, hlast, hba, haw⟩ := ordinary_split_zero_components hWc hsI htC hnon
  have hs' : s ∈ ordinaryFullRows χ.ω.W := Finset.mem_insert_of_mem hsI
  have ht' : t ∈ ordinaryFullCols χ.ω.W := Finset.mem_insert_of_mem htC
  have hb0 : 0 ≤ bb := hfirst.ordered
  have hbs : bb < s ∧ t ≤ bb := by
    have h1 := ordinary_flag_height_pos hWc hb0 (by omega : bb < (span χ.ω.W : ℤ))
    have h2 := hfirst.after_zero
    rw [ordinary_deleted_height hs' ht'] at h2
    split_ifs at h2 <;> omega
  obtain ⟨DL, hDL, hspL, hXL, hYL⟩ := exists_component_diagram hfirst (by omega)
  obtain ⟨DR, hDR, hspR, hXR, hYR⟩ := exists_component_diagram hlast (by omega)
  exact ⟨bb, aa, hfirst, hlast, hbs.2, hbs.1, hba, haw, DL, DR, hDL, hDR, by omega, hspR, hXL, hYL,
    hXR, hYR⟩

end SkewRestorationBash
