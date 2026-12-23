/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinRotateChild.lean (dependency closure of the cell admission)
import SkewRestorationClock.Windows.BordersWinRotateChain
import SkewRestorationClock.Windows.BordersWinFirstChild

/-!
# The boards of the occurrences of the half-turn

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "read it also in reverse".

`childBoard_rotate`: if `LY` is the board of the occurrence `j` of `O`, then `antiT LY` is the board
of the occurrence `r - 1 - j` of `O.rotate` (its selection is the reflected one).  Consequently
`Setting.rotate_sourceEnds`: the ends of the source of the half-turned setting are those of the
source with `UF` and `UT` exchanged, and `Setting.rotate_inputsC`: `InputsC` of the half-turned
setting from `ParentCuts` and `SourceEnds` of the setting.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Grid Finset PowerSeries

variable {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ}

theorem mem_map_rev_val {m : ℕ} {S : Finset (Fin (m + 1))} {x : ℕ} (hx : x < m + 1) :
    (⟨x, hx⟩ : Fin (m + 1)) ∈ S.map Fin.revPerm.toEmbedding ↔
      (⟨m - x, by omega⟩ : Fin (m + 1)) ∈ S := by
  rw [mem_map_revPerm']
  have : (Fin.rev (⟨x, hx⟩ : Fin (m + 1))) = ⟨m - x, by omega⟩ := by
    ext; simp only [Fin.val_rev]; omega
  rw [this]

/-- **The board of an occurrence of the half-turn is the reflected board.** -/
theorem childBoard_rotate (O : ProfileOcc P f s) {j : ℕ} (hj : j < O.r)
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hY : IsChildBoard O.mate j LY CY IY) :
    IsChildBoard O.rotate.mate (O.r - 1 - j) (antiT LY) (IY.map Fin.revPerm.toEmbedding)
      (CY.map Fin.revPerm.toEmbedding) := by
  obtain ⟨hL, hCY, hIY⟩ := hY
  have hs := O.e_eq j hj
  have hbA : O.rotA (O.r - 1 - j + 1) = Prof.span P - O.e j := by
    unfold ProfileOcc.rotA; congr 2; omega
  have hbE : O.rotE (O.r - 1 - j) = Prof.span P - O.a (j + 1) := by
    unfold ProfileOcc.rotE; congr 2; omega
  have h1 := O.e_le_span (j := j) (by omega)
  have h2 := O.a_le_span (j := j + 1) (by omega)
  have hlt := O.flags.a_lt_e hj
  have hQr : ∀ x ∈ OccFlags.Qr (profRows P) O.r O.e, x ≤ Prof.span P := fun x hx =>
    (rows_lt_span P (Finset.mem_sdiff.1 hx).1).le
  have hQc : ∀ x ∈ OccFlags.Qc (profCols P) O.r O.a, x ≤ Prof.span P := fun x hx =>
    (cols_lt_span P (Finset.mem_sdiff.1 hx).1).le
  have key : ∀ (Q : Finset ℕ), (∀ x ∈ Q, x ≤ Prof.span P) → ∀ x : ℕ, x ≤ s →
      (Prof.span P - O.e j + x ∈ (window Q (O.a (j + 1)) (O.e j + 1)).image
          (fun y => Prof.span P - y) ↔ O.a (j + 1) + (s - x) ∈ window Q (O.a (j + 1)) (O.e j + 1)) := by
    intro Q hQ x hx
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have := hQ y (mem_of_mem_window hy)
      have e : y = O.a (j + 1) + (s - x) := by omega
      rw [← e]; exact hy
    · intro hy
      have := hQ _ (mem_of_mem_window hy)
      exact ⟨_, hy, by omega⟩
  refine ⟨isPaddedInverse_antiT hL, fun x hx => ?_, fun x hx => ?_⟩
  · -- columns of the turned board are the reflected rows
    show (⟨x, hx⟩ : Fin (s + 1)) ∈ IY.map Fin.revPerm.toEmbedding ↔
      O.rotate.mate.a (O.r - 1 - j + 1) + x ∈ window O.rotate.mate.Qc
        (O.rotate.mate.a (O.r - 1 - j + 1)) (O.rotate.mate.e (O.r - 1 - j) + 1)
    have e1 : O.rotate.mate.a (O.r - 1 - j + 1) = O.rotA (O.r - 1 - j + 1) := rfl
    have e2 : O.rotate.mate.e (O.r - 1 - j) = O.rotE (O.r - 1 - j) := rfl
    have e3 : O.rotate.mate.Qc = OccFlags.Qc (profCols P.rotate) O.r O.rotA := rfl
    rw [e1, e2, e3, ProfileOcc.Qc_rotate, hbA, hbE,
      window_reflect hQr (by omega) (by omega),
      show Prof.span P - (Prof.span P - O.a (j + 1)) = O.a (j + 1) by omega,
      show Prof.span P - (Prof.span P - O.e j) + 1 = O.e j + 1 by omega,
      key _ hQr x (by omega), mem_map_rev_val hx, hIY (s - x) (by omega)]
    exact Iff.rfl
  · show (⟨x, hx⟩ : Fin (s + 1)) ∈ CY.map Fin.revPerm.toEmbedding ↔
      O.rotate.mate.a (O.r - 1 - j + 1) + x ∈ window O.rotate.mate.Qr
        (O.rotate.mate.a (O.r - 1 - j + 1)) (O.rotate.mate.e (O.r - 1 - j) + 1)
    have e1 : O.rotate.mate.a (O.r - 1 - j + 1) = O.rotA (O.r - 1 - j + 1) := rfl
    have e2 : O.rotate.mate.e (O.r - 1 - j) = O.rotE (O.r - 1 - j) := rfl
    have e3 : O.rotate.mate.Qr = OccFlags.Qr (profRows P.rotate) O.r O.rotE := rfl
    rw [e1, e2, e3, ProfileOcc.Qr_rotate, hbA, hbE,
      window_reflect hQc (by omega) (by omega),
      show Prof.span P - (Prof.span P - O.a (j + 1)) = O.a (j + 1) by omega,
      show Prof.span P - (Prof.span P - O.e j) + 1 = O.e j + 1 by omega,
      key _ hQc x (by omega), mem_map_rev_val hx, hCY (s - x) (by omega)]
    exact Iff.rfl

namespace Setting

variable {n₁ n₂ : ℕ} {p w : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂}
variable (S : Setting p w s f P₁ P₂)

/-- **`SourceEnds` of the half-turned setting**: the forward and turned ends exchange. -/
theorem rotate_sourceEnds (hends : S.SourceEnds) : S.rotate.SourceEnds := by
  obtain ⟨UF, UT, hF0, hT0, hE⟩ := hends
  refine ⟨UT, UF, fun k hk => ?_, fun k hk => ?_, ?_⟩
  · rw [Domino.unitU_rotate]; exact hT0 k hk
  · have := Domino.unitU_rotate (P := P₁.rotate)
    rw [Profile.rotate_rotate] at this
    rw [← this]; exact hF0 k hk
  · intro k' hk' LY' CY' IY' hY'
    have hk'r : k' < S.O₁.r := hk'
    obtain ⟨LY, CY, IY, hY⟩ := S.exists_childBoard₁ (k := S.O₁.r - 1 - k') (by omega)
    have h2 := childBoard_rotate S.O₁ (j := S.O₁.r - 1 - k') (by omega) hY
    have e : S.O₁.r - 1 - (S.O₁.r - 1 - k') = k' := by omega
    rw [e] at h2
    obtain ⟨hL', hC', hI'⟩ := hY'
    obtain ⟨hL2, hC2, hI2⟩ := h2
    have hCC : CY' = IY.map Fin.revPerm.toEmbedding := by
      ext x
      have := hC' x.1 x.2
      have := hC2 x.1 x.2
      simp only [Fin.eta] at *
      tauto
    have hII : IY' = CY.map Fin.revPerm.toEmbedding := by
      ext x
      have := hI' x.1 x.2
      have := hI2 x.1 x.2
      simp only [Fin.eta] at *
      tauto
    subst hCC hII
    have hLL : LY' = antiT LY := hL'.unique hL2
    subst hLL
    have a := hE (S.O₁.r - 1 - k') (by omega) LY CY IY hY
    intro n hn
    rw [antiT_antiT]
    exact ⟨(a n hn).2, (a n hn).1⟩

/-- **`InputsC` of the half-turned setting** from `ParentCuts` and `SourceEnds` of the setting. -/
theorem rotate_inputsC (h : S.ParentCuts) (hends : S.SourceEnds) : S.rotate.InputsC :=
  S.rotate_inputsC_of_ends (S.rotate_parentCuts h) (S.rotate_sourceEnds hends)

end Setting

end SkewRestorationClock.Windows
