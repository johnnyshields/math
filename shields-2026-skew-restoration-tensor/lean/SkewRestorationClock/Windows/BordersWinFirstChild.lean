/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinFirstChild.lean (dependency closure of the cell admission)
import SkewRestorationClock.Windows.BordersWinMateEnds
import SkewRestorationClock.Windows.BordersWinSource
import SkewRestorationClock.Windows.BordersWinRot
import SkewRestorationClock.Grid.PaddedMinor

/-!
# The first child and the mate: selections and balanced cuts

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): the first window of the mate agrees with that of the first occurrence, in
selection, and the cuts before `p` hold at both ends of the mate.

* `childBoard_col_iff`, `childBoard_row_iff`: the selection `(CY, IY)` of a board of an occurrence is
  that of the proper board of the profile of the component (`ColAt`, `RowAt`).
* `Setting.window_sel_first_child`: the first and last `w + 1` positions of the selection of the proper
  board of the mate and of the board `LY` of the first occurrence agree (`hCF`, `hIF`, `hCT`,
  `hIT`), from `endSelAgree_cell`.
* `Setting.bal_mate`: `Bal (valSet I) (valSet C) p` for the proper board of the mate and for its turn,
  from `ParentCuts`.
* `childBoard_zero_notMem`, `childBoard_last_notMem`: `0 ∉ CY` and `Fin.last s ∉ IY`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Domino PowerSeries

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

theorem mem_map_revPerm' {n : ℕ} {S : Finset (Fin n)} {x : Fin n} :
    x ∈ S.map Fin.revPerm.toEmbedding ↔ x.rev ∈ S := by
  simp only [Finset.mem_map, Fin.revPerm_apply, Function.Embedding.coeFn_mk,
    Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · intro h; exact ⟨x.rev, h, by simp⟩

/-- **The columns of a board of an occurrence are the selected columns of the component.** -/
theorem childBoard_col_iff {n : ℕ} {P : Profile n} (O : ProfileOcc P f s) {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (h : IsChildBoard O.mate k LY CY IY) (x : Fin (s + 1)) :
    x ∈ CY ↔ ColAt (compProfile (O.flags.comp k hk)) x := by
  obtain ⟨-, hCY, -⟩ := h
  have hs := O.e_eq k hk
  have hsp := span_compProfile (O.flags.comp k hk)
  have hx : (x : ℕ) < Prof.span (compProfile (O.flags.comp k hk)) + 1 := by omega
  have e := properCol_iff (O.flags.comp k hk) ⟨x, hx⟩
  have e2 := hCY x x.2
  rw [Fin.eta] at e2
  rw [e2]
  show _ ↔ ∃ j, ((Prof.properCol (compProfile (O.flags.comp k hk)) j : Fin _) : ℕ) = x
  have e3 : (∃ j, ((Prof.properCol (compProfile (O.flags.comp k hk)) j : Fin _) : ℕ) = x) ↔
      ∃ j, Prof.properCol (compProfile (O.flags.comp k hk)) j = ⟨x, hx⟩ :=
    exists_congr fun j => ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  rw [e3, e, mem_compSet_iff]
  have ea : O.mate.a (k + 1) = O.a (k + 1) := rfl
  have ee : O.mate.e k = O.e k := rfl
  have hw : O.mate.a (k + 1) + x ∈ window O.mate.Qc (O.mate.a (k + 1)) (O.mate.e k + 1) ↔
      O.a (k + 1) + x ∈ profCols P ∧ O.a (k + 1) < O.a (k + 1) + x ∧ O.a (k + 1) + x ≤ O.e k :=
    O.flags.window_Qc_iff hk (O.a (k + 1) + x)
  rw [hw]
  simp only [Fin.val_mk]
  have hmc := (O.flags.a_mem hk).1
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨by omega, h1⟩, by omega⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h2, by omega, by omega⟩

/-- **The rows of a board of an occurrence are the selected rows of the component.** -/
theorem childBoard_row_iff {n : ℕ} {P : Profile n} (O : ProfileOcc P f s) {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (h : IsChildBoard O.mate k LY CY IY) (x : Fin (s + 1)) :
    x ∈ IY ↔ RowAt (compProfile (O.flags.comp k hk)) x := by
  obtain ⟨-, -, hIY⟩ := h
  have hs := O.e_eq k hk
  have hsp := span_compProfile (O.flags.comp k hk)
  have hx : (x : ℕ) < Prof.span (compProfile (O.flags.comp k hk)) + 1 := by omega
  have e := properRow_iff (O.flags.comp k hk) ⟨x, hx⟩
  have e2 := hIY x x.2
  rw [Fin.eta] at e2
  rw [e2]
  show _ ↔ ∃ j, ((Prof.properRow (compProfile (O.flags.comp k hk)) j : Fin _) : ℕ) = x
  have e3 : (∃ j, ((Prof.properRow (compProfile (O.flags.comp k hk)) j : Fin _) : ℕ) = x) ↔
      ∃ j, Prof.properRow (compProfile (O.flags.comp k hk)) j = ⟨x, hx⟩ :=
    exists_congr fun j => ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  rw [e3, e, mem_compSet_iff]
  have ea : O.mate.a (k + 1) = O.a (k + 1) := rfl
  have ee : O.mate.e k = O.e k := rfl
  have hw : O.mate.a (k + 1) + x ∈ window O.mate.Qr (O.mate.a (k + 1)) (O.mate.e k + 1) ↔
      O.a (k + 1) + x ∈ profRows P ∧ O.a (k + 1) ≤ O.a (k + 1) + x ∧ O.a (k + 1) + x < O.e k :=
    O.flags.window_Qr_iff hk (O.a (k + 1) + x)
  rw [hw]
  simp only [Fin.val_mk]
  have hma := (O.flags.a_mem hk).2
  have hsub : O.e k - O.a (k + 1) = s := by rw [hs, Nat.add_sub_cancel_left]
  rw [hsub]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨?_, h1⟩, ?_⟩
    · omega
    · omega
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h2, ?_, ?_⟩
    · omega
    · omega

theorem not_rowAt_span {n : ℕ} (P : Profile n) : ¬ RowAt P (Prof.span P) := by
  rintro ⟨j, hj⟩
  exact Prof.properPadded_last_notMem P
    ((mem_image_row P (Fin.last (Prof.span P))).2 ⟨j, by simpa using hj⟩)

/-- **`0 ∉ CY`** for a board of an occurrence. -/
theorem childBoard_zero_notMem {n : ℕ} {P : Profile n} (O : ProfileOcc P f s) {k : ℕ}
    (hk : k < O.r) {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField}
    {CY IY : Finset (Fin (s + 1))} (h : IsChildBoard O.mate k LY CY IY) :
    (0 : Fin (s + 1)) ∉ CY := fun h0 =>
  not_colAt_zero _ ((childBoard_col_iff O hk h 0).1 h0)

/-- **`Fin.last s ∉ IY`** for a board of an occurrence. -/
theorem childBoard_last_notMem {n : ℕ} {P : Profile n} (O : ProfileOcc P f s) {k : ℕ}
    (hk : k < O.r) {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField}
    {CY IY : Finset (Fin (s + 1))} (h : IsChildBoard O.mate k LY CY IY) :
    Fin.last s ∉ IY := fun h0 => by
  have := (childBoard_row_iff O hk h (Fin.last s)).1 h0
  have hs := O.e_eq k hk
  have hsp := span_compProfile (O.flags.comp k hk)
  refine not_rowAt_span (compProfile (O.flags.comp k hk)) ?_
  obtain ⟨j, hj⟩ := this
  exact ⟨j, by rw [hj, Fin.val_last, hsp, hs, Nat.add_sub_cancel_left]⟩

theorem valSet_image_row {n : ℕ} (P : Profile n) :
    valSet (Finset.univ.image (Prof.properRow P)) = profRows P := by
  ext c
  rw [mem_valSet, posSet_row, mem_profRows_iff]
  rfl

theorem valSet_image_col {n : ℕ} (P : Profile n) :
    valSet (Finset.univ.image (Prof.properCol P)) = profCols P := by
  ext c
  rw [mem_valSet, posSet_col, mem_profCols_iff]
  rfl

theorem valSet_map_rev_col {n : ℕ} (P : Profile n) :
    valSet ((Finset.univ.image (Prof.properCol P)).map Fin.revPerm.toEmbedding) =
      profRows P.rotate := by
  rw [profRows_rotate]
  ext c
  rw [mem_valSet, Finset.mem_image]
  constructor
  · rintro ⟨h, hc⟩
    rw [mem_map_revPerm', mem_image_col] at hc
    have hv : ((Fin.rev (⟨c, h⟩ : Fin (Prof.span P + 1)) : Fin _) : ℕ) = Prof.span P - c := by
      simp only [Fin.val_rev]; omega
    rw [hv] at hc
    refine ⟨Prof.span P - c, (mem_profCols_iff P _).2 hc, ?_⟩
    omega
  · rintro ⟨c', hc', rfl⟩
    have hlt := cols_lt_span P hc'
    have h : Prof.span P - c' < Prof.span P + 1 := by omega
    refine ⟨h, ?_⟩
    rw [mem_map_revPerm', mem_image_col]
    have hv : ((Fin.rev (⟨Prof.span P - c', h⟩ : Fin (Prof.span P + 1)) : Fin _) : ℕ) = c' := by
      simp only [Fin.val_rev]; omega
    rw [hv]
    exact (mem_profCols_iff P _).1 hc'

theorem valSet_map_rev_row {n : ℕ} (P : Profile n) :
    valSet ((Finset.univ.image (Prof.properRow P)).map Fin.revPerm.toEmbedding) =
      profCols P.rotate := by
  rw [profCols_rotate]
  ext c
  rw [mem_valSet, Finset.mem_image]
  constructor
  · rintro ⟨h, hc⟩
    rw [mem_map_revPerm', mem_image_row] at hc
    have hv : ((Fin.rev (⟨c, h⟩ : Fin (Prof.span P + 1)) : Fin _) : ℕ) = Prof.span P - c := by
      simp only [Fin.val_rev]; omega
    rw [hv] at hc
    refine ⟨Prof.span P - c, (mem_profRows_iff P _).2 hc, ?_⟩
    omega
  · rintro ⟨c', hc', rfl⟩
    have hlt := rows_lt_span P hc'
    have h : Prof.span P - c' < Prof.span P + 1 := by omega
    refine ⟨h, ?_⟩
    rw [mem_map_revPerm', mem_image_row]
    have hv : ((Fin.rev (⟨Prof.span P - c', h⟩ : Fin (Prof.span P + 1)) : Fin _) : ℕ) = c' := by
      simp only [Fin.val_rev]; omega
    rw [hv]
    exact (mem_profRows_iff P _).1 hc'

namespace Setting

variable (S : Setting p w s f P₁ P₂)

/-- **The balanced cuts of the mate at `p`, for the proper board and for its turn**, in the form
`Bal (valSet I) (valSet C) p` and `Bal (valSet (C.map rev)) (valSet (I.map rev)) p`. -/
theorem bal_mate (h : S.ParentCuts) :
    Bal (valSet (Finset.univ.image (Prof.properRow P₂)))
        (valSet (Finset.univ.image (Prof.properCol P₂))) p ∧
      Bal (valSet ((Finset.univ.image (Prof.properCol P₂)).map Fin.revPerm.toEmbedding))
        (valSet ((Finset.univ.image (Prof.properRow P₂)).map Fin.revPerm.toEmbedding)) p := by
  rw [valSet_image_row, valSet_image_col, valSet_map_rev_col, valSet_map_rev_row]
  exact ⟨h.2.2.1, h.2.2.2.1⟩

end Setting

namespace Setting

variable (S : Setting p w s f P₁ P₂)

/-- **The first and last `w + 1` positions of the selection of the mate and of the board of the
first occurrence agree** (`hCF`, `hIF`, `hCT`, `hIT` of `window_heads_of_sel`), from
`endSelAgree_cell`. -/
theorem window_sel_first_child (hI : S.InputsC) (hr : 0 < S.O₂.r) (hwp : w < p) (hps : p ≤ s)
    (hpP : p ≤ Prof.span P₂) {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField}
    {CY IY : Finset (Fin (s + 1))} (hY : IsChildBoard S.O₂.mate 0 LY CY IY) :
    (∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ Prof.span P₂ + 1) x ∈
        Finset.univ.image (Prof.properCol P₂) ↔ Fin.castLE (by omega : w + 1 ≤ s + 1) x ∈ CY) ∧
      (∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ Prof.span P₂ + 1) x ∈
        Finset.univ.image (Prof.properRow P₂) ↔ Fin.castLE (by omega : w + 1 ≤ s + 1) x ∈ IY) ∧
      (∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ Prof.span P₂ + 1) x ∈
          (Finset.univ.image (Prof.properRow P₂)).map Fin.revPerm.toEmbedding ↔
        Fin.castLE (by omega : w + 1 ≤ s + 1) x ∈ IY.map Fin.revPerm.toEmbedding) ∧
      (∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ Prof.span P₂ + 1) x ∈
          (Finset.univ.image (Prof.properCol P₂)).map Fin.revPerm.toEmbedding ↔
        Fin.castLE (by omega : w + 1 ≤ s + 1) x ∈ CY.map Fin.revPerm.toEmbedding) := by
  have hE := (S.endSelAgree_cell hI hr hwp hps hpP).symm
  have hsp : Prof.span (compProfile (S.O₂.flags.comp 0 hr)) = s := by
    rw [span_compProfile]
    have := S.O₂.e_eq 0 hr
    omega
  have hw1 : w ≤ Prof.span P₂ := by omega
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [mem_image_col, childBoard_col_iff S.O₂ hr hY]
    simp only [Fin.coe_castLE]
    rcases Nat.eq_zero_or_pos (x : ℕ) with h0 | h0
    · rw [h0]; exact iff_of_false (not_colAt_zero _) (not_colAt_zero _)
    · exact hE.col x h0 (by omega)
  · rw [mem_image_row, childBoard_row_iff S.O₂ hr hY]
    simp only [Fin.coe_castLE]
    rcases Nat.eq_zero_or_pos (x : ℕ) with h0 | h0
    · rw [h0]; exact iff_of_false (not_rowAt_zero _) (not_rowAt_zero _)
    · exact hE.row x h0 (by omega)
  · rw [mem_map_revPerm', mem_map_revPerm', mem_image_row, childBoard_row_iff S.O₂ hr hY]
    simp only [Fin.val_rev, Fin.coe_castLE]
    have e1 : Prof.span P₂ + 1 - ((x : ℕ) + 1) = Prof.span P₂ - x := by omega
    have e2 : s + 1 - ((x : ℕ) + 1) = Prof.span (compProfile (S.O₂.flags.comp 0 hr)) - x := by
      omega
    rw [e1, e2, rowAt_span_sub (by omega), rowAt_span_sub (by omega)]
    rcases Nat.eq_zero_or_pos (x : ℕ) with h0 | h0
    · rw [h0]; exact iff_of_false (not_colAt_zero _) (not_colAt_zero _)
    · exact hE.colR x h0 (by omega)
  · rw [mem_map_revPerm', mem_map_revPerm', mem_image_col, childBoard_col_iff S.O₂ hr hY]
    simp only [Fin.val_rev, Fin.coe_castLE]
    have e1 : Prof.span P₂ + 1 - ((x : ℕ) + 1) = Prof.span P₂ - x := by omega
    have e2 : s + 1 - ((x : ℕ) + 1) = Prof.span (compProfile (S.O₂.flags.comp 0 hr)) - x := by
      omega
    rw [e1, e2, colAt_span_sub (by omega), colAt_span_sub (by omega)]
    rcases Nat.eq_zero_or_pos (x : ℕ) with h0 | h0
    · rw [h0]; exact iff_of_false (not_rowAt_zero _) (not_rowAt_zero _)
    · exact hE.rowR x h0 (by omega)

end Setting

end SkewRestorationClock.Windows
