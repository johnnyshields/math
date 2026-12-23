-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/RibbonImage/Cuts.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/RibbonImage/Cuts.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/RibbonImage/Cuts.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.RibbonImage.Boundary
import SkewRibbonPeriod.Empty.RibbonDerivative
import SkewRibbonPeriod.Empty.Defs
import SkewRibbonPeriod.StrictArea

/-!
# The cuts of a ribbon diagram

Supports `lem:ribbon-image` in `shields-2026-skew-ribbon-period.tex`, "Aligned reconstruction
before minimality" (`app:aligned`).

A ribbon `T` of `N` cells has one cell on each of its `N` contents, ordered from the southwest cell
to the northeast cell.  Position `k` with `0 < k < N` is a *cut* when the cell of content
`min + k - 1` has no eastern neighbor in `T`, so that the next cell lies in the row above.
`ribbonCuts T` is the set of cuts.  The Schur function of a ribbon is `(-1)^(rows-1)` times its
coarsening polynomial `ribQ (ribbonCuts T) N`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative SkewGluing Finset

open Classical in
/-- The set of cut positions of a ribbon diagram. -/
noncomputable def ribbonCuts (T : Diagram) : Finset ℕ :=
  (Ioo 0 T.card).filter fun k =>
    ¬ ∃ x ∈ T, content x = minContent T + ((k : ℤ) - 1) ∧ x + (0, 1) ∈ T

theorem mem_ribbonCuts {T : Diagram} {k : ℕ} :
    k ∈ ribbonCuts T ↔ (0 < k ∧ k < T.card) ∧
      ¬ ∃ x ∈ T, content x = minContent T + ((k : ℤ) - 1) ∧ x + (0, 1) ∈ T := by
  unfold ribbonCuts
  rw [Finset.mem_filter, Finset.mem_Ioo]

/-- East neighbors in the cell diagram of a profile. -/
theorem sameRow_cells_iff {n : ℕ} (P : SkewGluing.Profile n) (k : ℤ) :
    (∃ x ∈ P.cells, content x = k - 1 ∧ x + (0, 1) ∈ P.cells) ↔
      ∃ i : Fin (n + 1), P.zeta i < k ∧ k < P.xi i := by
  constructor
  · rintro ⟨⟨a, b⟩, hx, hc, hx'⟩
    obtain ⟨i, hi, h1, h2⟩ := SkewGluing.Profile.mem_cells.mp hx
    obtain ⟨i', hi', h3, h4⟩ := SkewGluing.Profile.mem_cells.mp
      (show (a, b + 1) ∈ P.cells by simpa using hx')
    simp only [content] at hc
    have hii : i' = i := Fin.ext (by exact_mod_cast hi'.trans hi.symm)
    subst hii
    refine ⟨i', by omega, by omega⟩
  · rintro ⟨i, h1, h2⟩
    refine ⟨((i : ℤ), k - 1 + i), ?_, by simp [content], ?_⟩
    · exact (SkewGluing.Profile.mem_cells_fin P i _).mpr ⟨by omega, by omega⟩
    · have := (SkewGluing.Profile.mem_cells_fin P i (k - 1 + i + 1)).mpr ⟨by omega, by omega⟩
      simpa using this

/-- For a ribbon profile (all gaps zero), `k` has no eastern link exactly when it is an interior
row boundary. -/
theorem noSameRow_iff {n : ℕ} (P : SkewGluing.Profile n) (hg : ∀ j, P.g j = 0) {k : ℤ}
    (hk0 : 0 < k) (hk1 : k < P.xi 0) :
    (¬ ∃ i : Fin (n + 1), P.zeta i < k ∧ k < P.xi i) ↔
      ∃ m : Fin (n + 1), 0 < (m : ℕ) ∧ P.xi m = k := by
  have hz : ∀ j : Fin n, P.zeta j.castSucc = P.xi j.succ := fun j => by
    have := P.xi_succ_sub_zeta_castSucc j
    rw [hg] at this
    simp only [Nat.cast_zero] at this
    omega
  constructor
  · intro h
    by_contra hb
    push Not at hb
    have key : ∀ i : Fin (n + 1), k < P.xi i := by
      intro i
      induction i using Fin.induction with
      | zero => exact hk1
      | succ j ih =>
        have h2 : ¬ P.zeta j.castSucc < k := fun hh => h ⟨j.castSucc, hh, ih⟩
        have h3 := hb j.succ (by simp)
        rw [hz j] at h2
        omega
    have := key (Fin.last n)
    exact h ⟨Fin.last n, by rw [P.zeta_last]; exact hk0, this⟩
  · rintro ⟨m, hm, rfl⟩ ⟨i, h1, h2⟩
    have hmi : i < m := P.xi_strictAnti.lt_iff_gt.mp h2 |> fun h => by
      exact h
    have hi : (i : ℕ) < n := by omega
    have := P.xi_strictAnti.antitone (show (⟨(i : ℕ) + 1, by omega⟩ : Fin (n + 1)) ≤ m by
      change (i : ℕ) + 1 ≤ (m : ℕ)
      omega)
    have e' : P.zeta i = P.xi ⟨(i : ℕ) + 1, by omega⟩ := hz ⟨i, hi⟩
    omega

theorem ribbonCuts_translate {D : Diagram} (hD : D.Nonempty) (v : ℤ × ℤ) :
    ribbonCuts (translate v D) = ribbonCuts D := by
  ext k
  rw [mem_ribbonCuts, mem_ribbonCuts, card_translate', minContent_translate hD]
  refine and_congr Iff.rfl (not_congr ?_)
  constructor
  · rintro ⟨x, hx, hc, hx'⟩
    refine ⟨x - v, ?_, ?_, ?_⟩
    · exact mem_translate.mp hx
    · have : content (x - v) = content x - content v := by simp [content]; ring
      rw [this, hc]; ring
    · have := mem_translate.mp hx'
      have e : x - v + (0, 1) = x + (0, 1) - v := by abel
      rw [e]; exact this
  · rintro ⟨x, hx, hc, hx'⟩
    refine ⟨x + v, mem_translate.mpr (by simpa using hx), ?_, ?_⟩
    · rw [content_add, hc]; ring
    · rw [mem_translate]
      have : x + v + (0, 1) - v = x + (0, 1) := by abel
      rw [this]; exact hx'

theorem minContent_cells {n : ℕ} (P : SkewGluing.Profile n) : minContent P.cells = 0 := by
  apply minContent_eq_of
  · rw [SkewGluing.Profile.contents_cells, Finset.mem_Icc]
    have := P.xi_pos 0
    omega
  · intro k hk
    rw [SkewGluing.Profile.contents_cells, Finset.mem_Icc] at hk
    exact hk.1

/-- The cuts of the cell diagram of a ribbon profile are the interior row boundaries. -/
theorem ribbonCuts_cells {n : ℕ} (P : SkewGluing.Profile n) (hg : ∀ j, P.g j = 0)
    (hcard : P.cells.card = (P.xi 0).toNat) :
    ribbonCuts P.cells = (Ioo 0 (n + 1)).image fun k => (ribbonBoundary P k).toNat := by
  have hx0 : 0 < P.xi 0 := P.xi_pos 0
  ext k
  rw [mem_ribbonCuts, hcard, minContent_cells, Finset.mem_image]
  constructor
  · rintro ⟨⟨hk0, hk1⟩, hno⟩
    have hk1' : (k : ℤ) < P.xi 0 := by omega
    rw [zero_add, sameRow_cells_iff] at hno
    obtain ⟨m, hm, hmk⟩ := (noSameRow_iff P hg (by exact_mod_cast hk0) hk1').mp hno
    refine ⟨n + 1 - m, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, ?_⟩
    have : ribbonBoundary P (n + 1 - m) = P.xi m := by
      have h1 : n + 1 - (m : ℕ) ≠ 0 := by omega
      have h2 : n + 1 - (m : ℕ) ≤ n + 1 := by omega
      simp only [ribbonBoundary, h1, h2, dite_true, dite_false]
      congr 1
      ext
      simp
      omega
    rw [this, hmk]
    simp
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨hj0, hj1⟩ := Finset.mem_Ioo.mp hj
    have h1 : j ≠ 0 := by omega
    have h2 : j ≤ n + 1 := by omega
    have hb : ribbonBoundary P j = P.xi ⟨n + 1 - j, by omega⟩ := by
      simp only [ribbonBoundary, h1, h2, dite_true, dite_false]
    have hpos := P.xi_pos ⟨n + 1 - j, by omega⟩
    have hlt : P.xi ⟨n + 1 - j, by omega⟩ < P.xi 0 :=
      P.xi_strictAnti (by change (0 : ℕ) < n + 1 - j; omega)
    rw [hb]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [zero_add, sameRow_cells_iff]
    refine (noSameRow_iff P hg (by omega) (by omega)).mpr ⟨⟨n + 1 - j, by omega⟩, by
      change 0 < n + 1 - j; omega, ?_⟩
    omega

/-- A ribbon is a translate of the cell diagram of a profile with all gaps zero. -/
theorem IsRibbon.exists_gap_zero {T : Diagram} (hT : GaugeExample.IsRibbon T) :
    ∃ (n : ℕ) (P : SkewGluing.Profile n) (v : ℤ × ℤ), T = translate v P.cells ∧
      (∀ j, P.g j = 0) ∧ n + 1 = numRows T := by
  have hTc := hT.1
  obtain ⟨hn, -, hg'⟩ := cellProfile_spec hTc
  obtain ⟨v, hv⟩ := hTc.exists_translate_cells
  refine ⟨_, (cellProfile T).2, v, hv, fun j => ?_, hn⟩
  have h1 := hg' j
  have h2 := IsRibbon.rowOverlap_le_one hT (topRow T + (j : ℕ))
  omega

/-- **The Schur function of a ribbon is its signed coarsening polynomial.** -/
theorem cellSchur_ribbon {T : Diagram} (hT : GaugeExample.IsRibbon T) :
    cellSchur T = (-1 : CompleteRing) ^ (numRows T - 1) * ribQ (ribbonCuts T) T.card := by
  obtain ⟨n, P, v, hv, hg, hn⟩ := IsRibbon.exists_gap_zero hT
  have hcardT := IsRibbon.card_eq_span hT
  subst hv
  have hspan : (span (translate v P.cells) : ℤ) = P.xi 0 := by
    rw [span_translate]; exact SkewGluing.Profile.span_cells _
  have hcardT' : (translate v P.cells).card = (P.xi 0).toNat := by omega
  have hcard : P.cells.card = (P.xi 0).toNat := by
    rw [← hcardT', card_translate']
  have hne : P.cells.Nonempty := ⟨_, SkewGluing.Profile.mem_cells_top P⟩
  rw [ribbonCuts_translate hne, cellSchur_translate, SkewGluing.cellSchur_cells,
    profile_schur_ribbon P hg, ← ribbonCuts_cells P hg hcard, hcardT', ← hn]
  simp

end SkewRibbonPeriod
