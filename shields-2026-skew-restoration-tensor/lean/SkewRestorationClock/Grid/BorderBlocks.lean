/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/BorderBlocks.lean (dependency closure of the cell admission)
import SkewRestorationClock.Grid.BorderProfile
import SkewRestorationClock.Domino.Cut
import SkewRestorationClock.Operators.HeadBlocks
import SkewRestorationClock.Ribbon.HeadCuts

/-!
# The cuts and blocks of the first border board

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`) and «The whole cell and the first internal head».

For the first border board `Z_1` of a mate (window `[a_0, e_0]` with `a_0 = 0`, selection of
`border_board_sel`) and the child board `Y` of the occurrence `0` (block `[a_1, e_0]`, span `s`):

* `firstBorder_cut`: `Z_1` is cut at `a_1` (`L_Z x z = 0` for `x < a_1 ≤ z`), because the parent flags
  are balanced there;
* `firstBorder_cut_turned`: `antiT Z_1` is cut at `s + 1` (`L x z = 0` for `x ≤ s < z`);
* `firstBorder_block`: the block of `L_{Z_1}` on `[a_1, e_0]` is the child board: `blk L_Z a_1 a_1 (s+1)
  = L_Y`;
* `turned_sel_agree`: the reversed selections of `Z_1` and `Y` agree in the positions `≤ s`.

In `Y`: the column `0` is not selected (`a_1 ∉ Qc`) and the row `s` is not selected (`e_0 ∉ Qr`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Domino PowerSeries

theorem valSet_filter_lt {m : ℕ} (S : Finset (Fin (m + 1))) (n : ℕ) :
    valSet (S.filter fun x : Fin (m + 1) => (x : ℕ) < n) = below (valSet S) n := by
  ext c
  simp only [valSet, below, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨hx, hlt⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hlt⟩
  · rintro ⟨⟨x, hx, rfl⟩, hlt⟩; exact ⟨x, ⟨hx, hlt⟩, rfl⟩

/-- **`Z_1` is cut at `a_1`.** -/
theorem firstBorder_cut {f : Lambda} {s : ℕ} (D : MateData f s) (hs : 0 < s) (hr : 1 ≤ D.r)
    (ha0 : D.a 0 = 0) {Pr Pc : Finset ℕ}
    (hQr : ∀ ρ < D.a 1, ρ ∈ D.Qr ↔ ρ ∈ Pr) (hQc : ∀ c < D.a 1, c ∈ D.Qc ↔ c ∈ Pc)
    (hbal : Bal Pr Pc (D.a 1))
    {LZ : Matrix (Fin (D.e 0 + 1)) (Fin (D.e 0 + 1)) LambdaField} {CZ IZ : Finset (Fin (D.e 0 + 1))}
    (hZ : IsPaddedInverse (mulMat (D.e 0) jtSeries) LZ CZ IZ)
    (hCZ : ∀ x (hx : x < D.e 0 + 1), (⟨x, hx⟩ : Fin (D.e 0 + 1)) ∈ CZ ↔
      D.a 0 + x ∈ window D.Qc (D.a 0) (D.e 0 + 1))
    (hIZ : ∀ x (hx : x < D.e 0 + 1), (⟨x, hx⟩ : Fin (D.e 0 + 1)) ∈ IZ ↔
      D.a 0 + x ∈ window D.Qr (D.a 0) (D.e 0 + 1)) :
    IsCut LZ (D.a 1) := by
  classical
  have hlt1 : D.a 1 < D.e 0 := by
    have h := D.data.a_lt (i := 0) (j := 1) (by omega) hr
    have := D.e_eq 0 (by omega)
    rw [zero_add] at this
    omega
  have hapos : 0 < D.a 1 := by
    have h := D.data.a_lt (i := 0) (j := 1) (by omega) hr
    omega
  rw [ha0] at hCZ hIZ
  have hM : ∀ i c : Fin (D.e 0 + 1), (i : ℕ) < c → mulMat (D.e 0) jtSeries i c = 0 := fun i c h => by
    simp [mulMat_apply, not_le.2 h]
  -- the selected positions below `a 1`
  have hvR : ∀ x, x < D.a 1 → (x ∈ valSet IZ ↔ x ∈ Pr) := by
    intro x hx
    rw [mem_valSet]
    constructor
    · rintro ⟨h, hm⟩
      have := (hIZ x h).1 hm
      simp only [zero_add, window, above, Finset.mem_filter] at this
      exact (hQr x hx).1 this.1.1
    · intro h
      refine ⟨by omega, (hIZ x (by omega)).2 ?_⟩
      simp only [zero_add, window, above, Finset.mem_filter]
      exact ⟨⟨(hQr x hx).2 h, Nat.zero_le _⟩, by omega⟩
  have hvC : ∀ x, x < D.a 1 → (x ∈ valSet CZ ↔ x ∈ Pc) := by
    intro x hx
    rw [mem_valSet]
    constructor
    · rintro ⟨h, hm⟩
      have := (hCZ x h).1 hm
      simp only [zero_add, window, above, Finset.mem_filter] at this
      exact (hQc x hx).1 this.1.1
    · intro h
      refine ⟨by omega, (hCZ x (by omega)).2 ?_⟩
      simp only [zero_add, window, above, Finset.mem_filter]
      exact ⟨⟨(hQc x hx).2 h, Nat.zero_le _⟩, by omega⟩
  have hbelow : ∀ (S : Finset (Fin (D.e 0 + 1))) (P : Finset ℕ),
      (∀ x, x < D.a 1 → (x ∈ valSet S ↔ x ∈ P)) →
      (S.filter fun x : Fin (D.e 0 + 1) => (x : ℕ) ≤ D.a 1 - 1).card = (below P (D.a 1)).card := by
    intro S P h
    have h1 : (S.filter fun x : Fin (D.e 0 + 1) => (x : ℕ) ≤ D.a 1 - 1) =
        S.filter fun x : Fin (D.e 0 + 1) => (x : ℕ) < D.a 1 := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hx, h⟩; exact ⟨hx, by omega⟩
      · rintro ⟨hx, h⟩; exact ⟨hx, by omega⟩
    rw [h1, ← card_valSet, valSet_filter_lt]
    congr 1
    ext x
    simp only [below, Finset.mem_filter]
    constructor
    · rintro ⟨hx, hlt⟩; exact ⟨(h x hlt).1 hx, hlt⟩
    · rintro ⟨hx, hlt⟩; exact ⟨(h x hlt).2 hx, hlt⟩
  have hcut : (IZ.filter fun i : Fin (D.e 0 + 1) => (i : ℕ) ≤ D.a 1 - 1).card =
      (CZ.filter fun c : Fin (D.e 0 + 1) => (c : ℕ) ≤ D.a 1 - 1).card := by
    rw [hbelow IZ Pr hvR, hbelow CZ Pc hvC]
    exact hbal
  intro k l hk hl
  unfold Operators.ext
  by_cases h : k < D.e 0 + 1 ∧ l < D.e 0 + 1
  · simp only [h, and_self, ↓reduceDIte]
    by_cases hkC : (⟨k, h.1⟩ : Fin (D.e 0 + 1)) ∈ CZ
    · by_cases hlI : (⟨l, h.2⟩ : Fin (D.e 0 + 1)) ∈ IZ
      · exact padded_inverse_cut hZ hM hcut hkC (by simp; omega) hlI (by simp; omega)
      · exact hZ.col_eq_zero _ _ hlI
    · exact hZ.row_eq_zero _ hkC _
  · simp only [h, ↓reduceDIte]

/-- **`antiT Z_1` is cut at `s + 1`.** -/
theorem firstBorder_cut_turned {f : Lambda} {s : ℕ} (D : MateData f s) (hs : 0 < s) (hr : 1 ≤ D.r)
    {LZ : Matrix (Fin (D.e 0 + 1)) (Fin (D.e 0 + 1)) LambdaField}
    (hcut : IsCut LZ (D.a 1)) : IsCut (antiT LZ) (s + 1) := by
  have hea := D.e_eq 0 (by omega)
  rw [zero_add] at hea
  refine isCut_antiT_of LZ (by omega) ?_
  have : D.e 0 + 1 - (s + 1) = D.a 1 := by omega
  rw [this]; exact hcut

/-- **The block of `L_{Z_1}` on `[a_1, e_0]` is the child board.** -/
theorem firstBorder_block {f : Lambda} {s : ℕ} (D : MateData f s) (hs : 0 < s) (hr : 1 ≤ D.r)
    (ha0 : D.a 0 = 0)
    {LZ : Matrix (Fin (D.e 0 + 1)) (Fin (D.e 0 + 1)) LambdaField} {CZ IZ : Finset (Fin (D.e 0 + 1))}
    (hZ : IsPaddedInverse (mulMat (D.e 0) jtSeries) LZ CZ IZ)
    (hCZ : ∀ x (hx : x < D.e 0 + 1), (⟨x, hx⟩ : Fin (D.e 0 + 1)) ∈ CZ ↔
      D.a 0 + x ∈ window D.Qc (D.a 0) (D.e 0 + 1))
    (hIZ : ∀ x (hx : x < D.e 0 + 1), (⟨x, hx⟩ : Fin (D.e 0 + 1)) ∈ IZ ↔
      D.a 0 + x ∈ window D.Qr (D.a 0) (D.e 0 + 1))
    (hcut : IsCut LZ (D.a 1))
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hY : IsChildBoard D 0 LY CY IY) :
    blk LZ (D.a 1) (D.a 1) (s + 1) = LY := by
  classical
  have hea := D.e_eq 0 (by omega)
  rw [zero_add] at hea
  have hw : D.a 1 + (s + 1) ≤ D.e 0 + 1 := by omega
  have hc2 : IsCut LZ (D.a 1 + (s + 1)) := by
    intro k l _ hl
    have h3 : D.e 0 + 1 ≤ l := by omega
    exact ext_of_ge_right LZ h3 k
  have hb := isPaddedInverse_blk hZ hw hcut hc2
  obtain ⟨hYp, hCY, hIY⟩ := hY
  rw [ha0] at hCZ hIZ
  have hC : (Finset.univ.filter fun j => winEmb (D.a 1) s hw j ∈ CZ) = CY := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 := hCZ (D.a 1 + j) (by have := j.2; omega)
    have h2 := hCY j j.2
    simp only [zero_add, window, above, Finset.mem_filter] at h1 h2
    have e1 : winEmb (D.a 1) s hw j = ⟨D.a 1 + (j : ℕ), by have := j.2; omega⟩ := rfl
    have e2 : (⟨(j : ℕ), j.2⟩ : Fin (s + 1)) = j := rfl
    rw [e1, h1]
    rw [← e2, h2]
    constructor
    · rintro ⟨⟨h, -⟩, h'⟩; exact ⟨⟨h, by omega⟩, h'⟩
    · rintro ⟨⟨h, -⟩, h'⟩; exact ⟨⟨h, Nat.zero_le _⟩, h'⟩
  have hI : (Finset.univ.filter fun j => winEmb (D.a 1) s hw j ∈ IZ) = IY := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 := hIZ (D.a 1 + j) (by have := j.2; omega)
    have h2 := hIY j j.2
    simp only [zero_add, window, above, Finset.mem_filter] at h1 h2
    have e1 : winEmb (D.a 1) s hw j = ⟨D.a 1 + (j : ℕ), by have := j.2; omega⟩ := rfl
    have e2 : (⟨(j : ℕ), j.2⟩ : Fin (s + 1)) = j := rfl
    rw [e1, h1]
    rw [← e2, h2]
    constructor
    · rintro ⟨⟨h, -⟩, h'⟩; exact ⟨⟨h, by omega⟩, h'⟩
    · rintro ⟨⟨h, -⟩, h'⟩; exact ⟨⟨h, Nat.zero_le _⟩, h'⟩
  rw [hC, hI] at hb
  exact hb.unique hYp

/-- **The reversed selections of `Z_i` and of the next child agree** (positions `≤ s`). -/
theorem turned_sel_agree {f : Lambda} {s : ℕ} (D : MateData f s) {i : ℕ} (hir : i < D.r)
    {m : ℕ} (hm : D.e i - D.a i = m)
    {CZ IZ : Finset (Fin (m + 1))}
    (hCZ : ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ CZ ↔
      D.a i + x ∈ window D.Qc (D.a i) (D.e i + 1))
    (hIZ : ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ IZ ↔
      D.a i + x ∈ window D.Qr (D.a i) (D.e i + 1))
    {CY IY : Finset (Fin (s + 1))} {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField}
    (hY : IsChildBoard D i LY CY IY) :
    (∀ c < s + 1, c ∈ posSet (IY.map Fin.revPerm.toEmbedding) ↔
      c ∈ posSet (IZ.map Fin.revPerm.toEmbedding)) ∧
    (∀ c < s + 1, c ∈ posSet (CY.map Fin.revPerm.toEmbedding) ↔
      c ∈ posSet (CZ.map Fin.revPerm.toEmbedding)) := by
  classical
  obtain ⟨-, hCY, hIY⟩ := hY
  have hea := D.e_eq i hir
  have hai : D.a i ≤ D.a (i + 1) := (D.data.a_lt (by omega) (by omega : i + 1 ≤ D.r)).le
  have hsel : ∀ (Q : Finset ℕ) (c : ℕ), c ≤ s →
      (D.a (i + 1) + (s - c) ∈ window Q (D.a (i + 1)) (D.e i + 1) ↔
        D.a i + (m - c) ∈ window Q (D.a i) (D.e i + 1)) := by
    intro Q c hc
    have e1 : D.a (i + 1) + (s - c) = D.a i + (m - c) := by omega
    rw [e1]
    simp only [window, above, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · rw [mem_posSet_rev, mem_posSet_rev]
    constructor
    · rintro ⟨h, hmem⟩
      refine ⟨by omega, (hIZ _ (by omega)).2 ?_⟩
      exact (hsel D.Qr c (by omega)).1 ((hIY _ (by omega)).1 hmem)
    · rintro ⟨h, hmem⟩
      refine ⟨by omega, (hIY _ (by omega)).2 ?_⟩
      exact (hsel D.Qr c (by omega)).2 ((hIZ _ (by omega)).1 hmem)
  · rw [mem_posSet_rev, mem_posSet_rev]
    constructor
    · rintro ⟨h, hmem⟩
      refine ⟨by omega, (hCZ _ (by omega)).2 ?_⟩
      exact (hsel D.Qc c (by omega)).1 ((hCY _ (by omega)).1 hmem)
    · rintro ⟨h, hmem⟩
      refine ⟨by omega, (hCY _ (by omega)).2 ?_⟩
      exact (hsel D.Qc c (by omega)).2 ((hCZ _ (by omega)).1 hmem)

/-- **The child board does not select its column `0` nor its row `s`.** -/
theorem child_ends_not_selected {f : Lambda} {s : ℕ} (D : MateData f s) (hs : 0 < s) {k : ℕ}
    (hk : k < D.r) {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hY : IsChildBoard D k LY CY IY) :
    (0 : Fin (s + 1)) ∉ CY ∧ Fin.last s ∉ IY := by
  obtain ⟨-, hCY, hIY⟩ := hY
  have hea := D.e_eq k hk
  constructor
  · intro h
    have := (hCY 0 (by omega)).1 h
    simp only [window, above, Finset.mem_filter, add_zero] at this
    exact D.data.a_not_mem (k + 1) hk this.1.1
  · intro h
    have := (hIY s (by omega)).1 h
    simp only [window, above, Finset.mem_filter] at this
    have h' : D.a (k + 1) + s = D.e k := by omega
    exact D.data.e_not_mem k (by omega) (by rw [← h']; exact this.1.1)

/-- **`Z_1` of a profile is cut at `a_1`** (the parent flags are balanced at `a_1`). -/
theorem firstBorder_cut_profile {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ}
    (O : ProfileOcc P f s) (hs : 0 < s)
    {LZ : Matrix (Fin (O.mate.e 0 + 1)) (Fin (O.mate.e 0 + 1)) LambdaField}
    {CZ IZ : Finset (Fin (O.mate.e 0 + 1))}
    (hZ : IsPaddedInverse (mulMat (O.mate.e 0) jtSeries) LZ CZ IZ)
    (hCZ : ∀ x (hx : x < O.mate.e 0 + 1), (⟨x, hx⟩ : Fin (O.mate.e 0 + 1)) ∈ CZ ↔
      O.mate.a 0 + x ∈ window O.mate.Qc (O.mate.a 0) (O.mate.e 0 + 1))
    (hIZ : ∀ x (hx : x < O.mate.e 0 + 1), (⟨x, hx⟩ : Fin (O.mate.e 0 + 1)) ∈ IZ ↔
      O.mate.a 0 + x ∈ window O.mate.Qr (O.mate.a 0) (O.mate.e 0 + 1)) :
    IsCut LZ (O.a 1) := by
  have hr' : 1 ≤ O.r := O.r_pos
  have hfl := O.flags
  have ha1 : ∀ j, j < O.r → O.a 1 ≤ O.a (j + 1) := fun j hj => hfl.a_le (by omega) (by omega)
  have hQr : ∀ ρ < O.mate.a 1, ρ ∈ O.mate.Qr ↔ ρ ∈ profRows P := by
    intro ρ hρ
    change ρ ∈ OccFlags.Qr (profRows P) O.r O.e ↔ _
    unfold OccFlags.Qr
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_range]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      rintro ⟨j, hj, hjρ⟩
      have := O.e_eq j hj
      have := ha1 j hj
      change ρ < O.a 1 at hρ
      omega
  have hQc : ∀ c < O.mate.a 1, c ∈ O.mate.Qc ↔ c ∈ profCols P := by
    intro c hc
    change c ∈ OccFlags.Qc (profCols P) O.r O.a ↔ _
    unfold OccFlags.Qc
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_range]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      rintro ⟨j, hj, hjc⟩
      have := ha1 j hj
      change c < O.a 1 at hc
      omega
  have hbal : Bal (profRows P) (profCols P) (O.mate.a 1) := by
    rw [bal_iff_hAt]
    exact hfl.hAt_a (by omega)
  exact firstBorder_cut O.mate hs hr' hfl.a_zero hQr hQc hbal hZ hCZ hIZ

end SkewRestorationClock.Grid
