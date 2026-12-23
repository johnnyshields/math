/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.FreeActionCell
import SkewRestorationClock.Probes.W0Setting
import SkewRestorationClock.Probes.ParentCutsWitness

/-!
# `lem:free-action` at the width-zero pair, `a = t = 1`: an instance with an HH mark

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = 1`, `B - A = p + w`).

The pair of `Probes/W0Setting` has the mark `w0Mark` (the empty horizontal mark on the row `(2)`, case
`a`, `p = 2`, `w = 0`) and the two composites `w0Mark ∘ matP4`, `w0Mark ∘ srcP4` of span `8`, `M = 4`.  The
composite `w0S` has the single positive component `[4, 6]` of span `p + w = 2`, which opens at `2 p`, so
the head `1` is free; `w0B` has `[2, 4]`, which covers it.  `w0_free_action_cell` is `lem_free_action_cell`
for the source `w0B` (chart `⟨matP4, w0Mark⟩`) and the mate `w0S`: the mark has case `HH` with `s = w`,
the case of equal selections.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Grid SkewRestorationClock.Cell PowerSeries Matrix

theorem w0S_comp_unique {A B : ℕ}
    (h : IsPosComp (({6} : Finset ℕ), ({4} : Finset ℕ)) A B) : A = 4 ∧ B = 6 := by
  have hb : B ∈ ({6} : Finset ℕ) := (posComp_b h).1
  have hB : B = 6 := by simpa using hb
  subst hB
  rw [isPosComp_iff_bdd] at h
  have key : ∀ A < 7, (A < 6 ∧ hAt (({6} : Finset ℕ), ({4} : Finset ℕ)) A = 0 ∧
      (∀ j < 6, A ≤ j → 0 < hAt (({6} : Finset ℕ), ({4} : Finset ℕ)) (j + 1)) ∧
      hAt (({6} : Finset ℕ), ({4} : Finset ℕ)) (6 + 1) = 0) → A = 4 := by decide +kernel
  exact ⟨key A (by omega) h, rfl⟩

theorem w0S_windows : WindowsAgree 2 w0Mark.E w0S := by
  obtain ⟨u, hu⟩ := exists_translate_of_normalize_eq
    (show normalize (firstWindow 2 w0Mark.E) = normalize (firstWindow 2 w0S) by decide +kernel)
  obtain ⟨v, hv⟩ := exists_translate_of_normalize_eq
    (show normalize (lastWindowP 2 w0Mark.E) = normalize (lastWindowP 2 w0S) by decide +kernel)
  exact ⟨⟨u, hu⟩, ⟨v, hv⟩⟩

theorem w0_matChart_proper : (⟨matP4, w0Mark⟩ : Chart).IsProperLegal :=
  ⟨w0_facts.1, by
    have h : span matP4 ≤ matP4.card := Finset.card_image_le
    have := w0_facts.2.2.1
    change 2 ≤ matP4.card
    omega, by
    have h : span w0Mark.E ≤ w0Mark.E.card := Finset.card_image_le
    change 2 ≤ w0Mark.E.card
    have h2 : span w0Mark.E = 2 := by decide +kernel
    omega, w0Mark_legal⟩

theorem w0_free_action_cell {ns nb : ℕ} {Ps : Profile ns} {Pb : Profile nb}
    (h₁ : cellProfile w0S = ⟨ns, Ps⟩) (h₂ : cellProfile w0B = ⟨nb, Pb⟩) :
    ∃ (cs : AttachCase) (s₀ t₀ : ℕ) (R₀ C₀ : Finset ℕ), IsBase cs s₀ t₀ R₀ C₀ ∧
      ∀ (L₀ : Matrix (Fin (0 + 1)) (Fin (0 + 1)) LambdaField)
        (_ : IsPaddedInverse (mulMat 0 jtSeries) L₀
          (Finset.univ.filter fun c : Fin (0 + 1) => (c : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).2)
          (Finset.univ.filter fun r : Fin (0 + 1) => (r : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).1)),
      ∀ x, rhoRow 0 (endGram Ps 0 4 2) ⬝ᵥ x = 0 →
        projOpOf (Operators.blk (Prof.properPaddedInverse Ps) (1 * 2) (1 * 2) (0 + 1)) jtSeries
          (unitU 0 (endBoardInit Ps 0) jtSeries) *ᵥ x =
        projOpOf L₀ jtSeries (unitU 0 (endBoardInit Ps 0) jtSeries) *ᵥ x := by
  have e1 := w0_n1 h₁
  have e2 := w0_n2 h₂
  subst e1 e2
  obtain ⟨v1, hv1⟩ := w0_hv1 h₁
  obtain ⟨v2, hv2⟩ := w0_hv2 h₂
  have hPs : Ps.cells = translate (-v1) w0S := by
    rw [hv1, translate_translate_eq, neg_add_cancel, translate_zero]
  have hwin : WindowsAgree 2 w0Mark.E Ps.cells := by
    rw [hPs]
    exact Domino.windowsAgree_translate_right w0_S_connected.2.1 _ w0S_windows
  exact lem_free_action_cell (r := 0) (p := 2) (w := 0) (M := 4) (P₁ := Pb) (P₂ := Ps)
    (w0_schur h₁ h₂).symm (χ := ⟨matP4, w0Mark⟩) w0_matChart_proper
    ⟨-v2, by
      show Pb.cells = translate (-v2) (w0Mark.compose matP4)
      have hv' : w0Mark.compose matP4 = translate v2 Pb.cells := hv2
      rw [hv', translate_translate_eq]; simp [translate_zero]⟩
    w0Mark_period w0Mark_width w0_facts.2.2.1 (A := 4) (B := 6)
    (by rw [w0_rows1 h₁, w0_cols1 h₁, isPosComp_iff_bdd]; decide +kernel) (by norm_num)
    (by norm_num)
    (by
      intro A B h0' hl S k hk1 hk hbig
      exfalso
      rw [w0_rows1 h₁, w0_cols1 h₁] at h0'
      obtain ⟨hA, hB⟩ := w0S_comp_unique h0'
      rw [S.span_cellOf k hk, if_neg (by omega)] at hbig
      omega)
    (Or.inl hwin)
    (by
      rintro a₀ l ⟨A, B, hc, hl, hA, hB⟩
      rw [w0_rows1 h₁, w0_cols1 h₁] at hc
      obtain ⟨hA', hB'⟩ := w0S_comp_unique hc
      omega)

theorem w0_free_action_cell_exists :
    ∃ (ns : ℕ) (Ps : Profile ns), cellProfile w0S = ⟨ns, Ps⟩ ∧ ∃ (nb : ℕ) (Pb : Profile nb),
      cellProfile w0B = ⟨nb, Pb⟩ :=
  ⟨_, _, rfl, _, _, rfl⟩

end SkewRestorationClock.Probes
