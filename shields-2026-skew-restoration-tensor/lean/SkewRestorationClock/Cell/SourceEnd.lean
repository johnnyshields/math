/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/SourceEnd.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.SourceCell
import SkewRestorationClock.Cell.ChildStrip
import SkewRestorationClock.Cell.MateHeads
import SkewRestorationClock.Cell.FreeFirstSource
import SkewRestorationClock.Strip.WordsEqualCells

/-!
# The strip source: cell data and the end-to-end statement

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`).

`child_cut_of_cut`: a cut of the board `L` at `g + d` (`d ≤ s`) is a cut of the proper child board
`LY = compInv L g y` of the cell `[g, g + s]` at `d`.  `StripCellData` is the cell-level data of a
child board of a source occurrence in the strip: its grid window `ac`, a read `CellRead` of the cell
in the strip board, the identification of `LY` with the proper cell inverse, and the agreement of
the series `W` below `p`.  The cuts of `LY` at `w + 1` and `p` follow from the cuts of the strip
(`child_cuts_strip`).

Scope.  For a row outer `R` a profile whose cells are `ω.compose R` carries no `ProfileOcc` of a
prime of span `≥ p` (`Strip.no_occurrence_row_strip`), so the theorems below that take a source
occurrence list (`hfirst_strip`, `hinterior_strip`, `hlast_strip`,
`freeFirstBorderDataAt_of_strip_source`, through `Windows.Setting`) describe an empty configuration
for a row source; they are non-vacuous only for sources `ω.compose A` with cells in the strip.  The
row-specific inputs are `neutralHead_translate`, `capIdentification_strip_pair` and `strip_cuts`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid SkewRestorationClock.Words SkewRestorationClock.Strip Matrix PowerSeries

/-- **A cut of the board at `g + d` is a cut of the proper child board at `d`.** -/
theorem child_cut_of_cut {n s d : ℕ} {L : Matrix (Fin (n + 1)) (Fin (n + 1)) LambdaField}
    {g y : Fin (n + 1)}
    (hy : (y : ℕ) = g + s) (hd : d ≤ s) (hc : IsCut L (g + d))
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField}
    (hLY : ∀ x z : Fin (s + 1), LY x z =
      compInv L g y ⟨g + x, by have := y.2; have := x.2; omega⟩
        ⟨g + z, by have := y.2; have := z.2; omega⟩) : IsCut LY d := by
  intro x z hx hz
  unfold Operators.ext
  by_cases hxz : x < s + 1 ∧ z < s + 1
  · rw [dif_pos hxz, hLY]
    have hyn := y.2
    rw [compInv_apply_of_mem (Finset.mem_Icc.2 ⟨Fin.le_def.2 (by simp only; omega),
        Fin.le_def.2 (by simp only; omega)⟩) (Finset.mem_Icc.2 ⟨Fin.le_def.2 (by simp only; omega),
        Fin.le_def.2 (by simp only; omega)⟩)]
    have h1 := hc (g + x) (g + z) (by omega) (by omega)
    have h2 := hc (g + x) y (by omega) (by omega)
    unfold Operators.ext at h1 h2
    rw [dif_pos ⟨by omega, by omega⟩] at h1
    rw [dif_pos ⟨by omega, by omega⟩] at h2
    rw [h1, h2]
    simp
  · rw [dif_neg hxz]

/-- **The proper cell inverse has the cut at `g + p` when the board has it.** -/
theorem compInv_cut_of_cut {m p : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {g y : Fin (m + 1)} (hc : IsCut L (g + p)) (hy : (g : ℕ) + p ≤ y) :
    ∀ x z : Fin (m + 1), (x : ℕ) < g + p → g + p ≤ (z : ℕ) → compInv L g y x z = 0 := by
  intro x z hx hz
  by_cases hin : x ∈ Finset.Icc g y ∧ z ∈ Finset.Icc g y
  · rw [compInv_apply_of_mem hin.1 hin.2]
    have h1 := hc x z hx hz
    have h2 := hc x y hx hy
    unfold Operators.ext at h1 h2
    rw [dif_pos ⟨x.2, z.2⟩] at h1
    rw [dif_pos ⟨x.2, y.2⟩] at h2
    rw [h1, h2]
    simp
  · refine compInv_zero_of_not hin

/-- **The cuts of the proper child board of a cell of the strip source**, from the cuts of the strip
board at the cell windows. -/
theorem child_cuts_strip {r : ℕ} {PF : Profile (r + 1)} {ω : MarkedInner} {p M : ℕ}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) {R : Diagram} (hR : IsConnectedSkew R)
    (hspR : span R = M) (hRrow : ∀ i, 1 ≤ i → i ≤ M → wordY R i = 0)
    (hPF : PF.cells = ω.compose R) {ac : ℕ} (hac1 : 1 ≤ ac) (hacM : ac + 1 < M)
    {g y : Fin (Prof.span PF + 1)} (hg : (g : ℕ) = ac * p) (hy : (y : ℕ) = g + (p + ω.width))
    {LY : Matrix (Fin (p + ω.width + 1)) (Fin (p + ω.width + 1)) LambdaField}
    (hLY : ∀ x z : Fin (p + ω.width + 1), LY x z =
      compInv (Prof.properPaddedInverse PF) g y
        ⟨g + x, by have := y.2; have := x.2; omega⟩
        ⟨g + z, by have := y.2; have := z.2; omega⟩) :
    IsCut LY (ω.width + 1) ∧ IsCut LY p := by
  have hp0 : 0 < p := by omega
  obtain ⟨-, c2⟩ := strip_cuts_PF hω hp hf hR hspR hRrow hPF hac1 (by omega : ac < M)
  obtain ⟨c3, -⟩ := strip_cuts_PF hω hp hf hR hspR hRrow hPF (a := ac + 1) (by omega) hacM
  refine ⟨child_cut_of_cut hy (by omega) ?_ hLY, child_cut_of_cut hy (by omega) ?_ hLY⟩
  · rw [hg]; exact c2
  · rw [hg, ← Nat.succ_mul]; exact c3

/-- **The cell-level data of a child board of a source occurrence in the strip**: the grid window
`ac` of the cell, a read of the cell in the strip board, the identification of the child board with
the proper cell inverse, and the agreement of the series `W` of the child board and of the cell read
with the series `Wm` of the mate below `p`.
Vacuous for a row source: it needs a source with occurrences
(`Strip.no_occurrence_row_strip`). -/
structure StripCellData {r : ℕ} (PF : Profile (r + 1)) (ω : MarkedInner) (p M : ℕ)
    (Wm : LambdaField⟦X⟧)
    (LY : Matrix (Fin (p + ω.width + 1)) (Fin (p + ω.width + 1)) LambdaField) (ac : ℕ) :
    Prop where
  ac1 : 1 ≤ ac
  acM : ac + 1 < M
  gram : ∀ i, i ≤ ω.width → coeff i (boardW (p + ω.width) LY jtSeries) = coeff i Wm
  read : ∃ (C I : Finset (Fin (Prof.span PF + 1))) (g y : Fin (Prof.span PF + 1))
      (Wc : LambdaField⟦X⟧), (g : ℕ) = ac * p ∧ (y : ℕ) = g + (p + ω.width) ∧
    (∃ Rd : CellRead (jtSeries : LambdaField⟦X⟧) (Prof.properPaddedInverse PF) C I g y p ω.width Wc,
      (∀ i, i ≤ ω.width → coeff i Wc = coeff i Wm) ∧
      (∀ x z : Fin (p + ω.width + 1), LY x z =
        compInv (Prof.properPaddedInverse PF) g y
          ⟨g + x, by have := y.2; have := Rd.hy; have := x.2; omega⟩
          ⟨g + z, by have := y.2; have := Rd.hy; have := z.2; omega⟩))

/-- **The head blocks and the cuts of a child board from its cell data.** -/
theorem StripCellData.heads {r : ℕ} {PF : Profile (r + 1)} {ω : MarkedInner} {s t p M : ℕ}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t) {R : Diagram}
    (hR : IsConnectedSkew R) (hspR : span R = M)
    (hRrow : ∀ i, 1 ≤ i → i ≤ M → wordY R i = 0) (hPF : PF.cells = ω.compose R)
    (hspan : Prof.span PF = M * p + ω.width) {Wm : LambdaField⟦X⟧}
    {LY : Matrix (Fin (p + ω.width + 1)) (Fin (p + ω.width + 1)) LambdaField} {ac : ℕ}
    (hd : StripCellData PF ω p M Wm LY ac) :
    (∀ i j : Fin (ω.width + 1), i ≠ 0 →
      Operators.blk (projOp (p + ω.width) LY jtSeries) 0 0 (ω.width + 1) i j =
        neutralHead ω R p ac i j) ∧
    (∀ x : Fin (ω.width + 1) → LambdaField, rhoRow ω.width Wm ⬝ᵥ x = 0 →
      Operators.blk (projOp (p + ω.width) LY jtSeries) p p (ω.width + 1) *ᵥ x =
        neutralHead ω R p ac *ᵥ x) ∧ IsCut LY (ω.width + 1) ∧ IsCut LY p := by
  obtain ⟨C, I, g, y, Wc, hg, hy, Rd, hW, hLY⟩ := hd.read
  have hcc := child_cuts_strip hω hp hf hR hspR hRrow hPF hd.ac1 hd.acM hg hy hLY
  have hp0 : 0 < p := by omega
  have hcutL : IsCut (Prof.properPaddedInverse PF) (g + p) := by
    obtain ⟨c3, -⟩ := strip_cuts_PF hω hp hf hR hspR hRrow hPF (a := ac + 1) (by omega) hd.acM
    rw [hg, ← Nat.succ_mul]; exact c3
  have hcut := compInv_cut_of_cut hcutL (by omega : (g : ℕ) + p ≤ y)
  obtain ⟨ha, hb⟩ := child_heads_strip_of_cellRead hω hp hf hph hR hspR hRrow hPF hspan hd.ac1
    hd.acM hg Rd hcut hLY hW
  exact ⟨ha, hb, hcc.1, hcc.2⟩

/-- The zero column and the last row are not selected in the child board of an occurrence. -/
theorem ischild_zero_last {f : Lambda} {s : ℕ} (D : MateData f s) {k : ℕ} (hk : k < D.r)
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (h : IsChildBoard D k LY CY IY) : (0 : Fin (s + 1)) ∉ CY ∧ Fin.last s ∉ IY := by
  refine ⟨fun h0 => ?_, fun hl => ?_⟩
  · have := (h.2.1 0 (by omega)).1 h0
    simp only [window, above, Finset.mem_filter, add_zero] at this
    exact D.data.a_not_mem (k + 1) (by omega) this.1.1
  · have := (h.2.2 s (by omega)).1 hl
    simp only [window, above, Finset.mem_filter] at this
    have hea := D.e_eq k hk
    rw [← hea] at this
    exact D.data.e_not_mem k (by omega) this.1.1

section Adaptors

variable {r r' : ℕ} {PF : Profile (r + 1)} (PH : Profile (r' + 1)) {ω : MarkedInner} {s t p M : ℕ}
  (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t) {R : Diagram}
  (hR : IsConnectedSkew R) (hspR : span R = M) (hRrow : ∀ i, 1 ≤ i → i ≤ M → wordY R i = 0)
  (hM : 2 ≤ M) (hPF : PF.cells = ω.compose R) (hspan : Prof.span PF = M * p + ω.width)
  (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF)
  {CH IH : Finset (Fin (Prof.span PF + 1))}
  (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH
    IH)
  (h0 : (0 : Fin (Prof.span PF + 1)) ∉ CH) (hlast : Fin.last (Prof.span PF) ∉ IH)
  (hl : LowEnds CH IH ω p R)
  {f : Lambda} (St : Windows.Setting p ω.width (p + ω.width) f PF PH)
  (E : EndHeads LambdaField ω.width
    (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries))
  (hEA1 : E.A 1 = Operators.blk
    (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) 0 0 (ω.width + 1))
  (hEA2 : E.A (-1) = Operators.blk
    (projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) 0 0
    (ω.width + 1))

include hω hp hf hph hR hspR hRrow hM hPF hspan hS hm hH h0 hlast hl E hEA1 hEA2 in
/-- **`Hfirst` for a strip source**: the head sum of the first source border, from the cell data of
the first child.
Vacuous for a row source: it needs a source with occurrences
(`Strip.no_occurrence_row_strip`). -/
theorem hfirst_strip
    (Hcells : ∀ k, k < St.O₁.r →
      ∀ (LY : Matrix (Fin (p + ω.width + 1)) (Fin (p + ω.width + 1)) LambdaField)
      (CY IY : Finset (Fin (p + ω.width + 1))), IsChildBoard St.O₁.mate k LY CY IY →
      ∃ ac, StripCellData PF ω p M
        (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) LY ac)
    (B₁ : BorderHeads jtSeries (St.O₂.mate.e 0) (Prof.span PF + 1) (St.O₁.a 1 - 1) (p + ω.width))
    (hpt : p + ω.width ≤ St.O₁.a 1 - 1) (hps : p + ω.width ≤ p + ω.width)
    (hBL : B₁.L = Prof.properPaddedInverse PF)
    (hch : ∃ (LY : Matrix (Fin (p + ω.width + 1)) (Fin (p + ω.width + 1)) LambdaField)
      (CY IY : Finset (Fin (p + ω.width + 1))),
      IsChildBoard St.O₁.mate 0 LY CY IY ∧ B₁.Y = antiT LY) :
    ∀ x, rhoRow ω.width (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) ⬝ᵥ x
        = 0 → B₁.headSum p ω.width hpt hps *ᵥ x = (E.T 1 + E.T (-1)) *ᵥ x := by
  obtain ⟨LY, CY, IY, hc, hBY⟩ := hch
  obtain ⟨ac, hd⟩ := Hcells 0 St.O₁.r_pos LY CY IY hc
  obtain ⟨ha, -, c1, c2⟩ := hd.heads hω hp hf hph hR hspR hRrow hPF hspan
  obtain ⟨h0Y, hlY⟩ := ischild_zero_last St.O₁.mate St.O₁.r_pos hc
  exact hsrc_first_strip PH hω hp hf hph hR hspR hRrow hM hPF hspan hS hm hH h0 hlast hl E hEA1
    hEA2 B₁ hpt hps rfl hBL hc.1 h0Y hlY c1 c2 hBY hd.gram hd.ac1 hd.acM.le ha

include hω hp hf hph hR hspR hRrow hM hPF hspan hS hm hH h0 hlast hl E hEA1 hEA2 in
/-- **`Hinterior` for a strip source**: the head sum of an interior source border, from the cell
data of the two children and the grid positions of the occurrences (equal cells).
Vacuous for a row source: it needs a source with occurrences
(`Strip.no_occurrence_row_strip`). -/
theorem hinterior_strip (hgrid : Strip.OccOnGrid St.O₁ p M)
    (Hcells : ∀ k, k < St.O₁.r →
      ∀ (LY : Matrix (Fin (p + ω.width + 1)) (Fin (p + ω.width + 1)) LambdaField)
      (CY IY : Finset (Fin (p + ω.width + 1))), IsChildBoard St.O₁.mate k LY CY IY →
      ∃ ac, StripCellData PF ω p M
        (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) LY ac)
    (B₁ : BorderHeads jtSeries (St.O₂.mate.e 0) (p + ω.width + 1) (p + ω.width) (p + ω.width))
    (hpt : p + ω.width ≤ p + ω.width) (hps : p + ω.width ≤ p + ω.width)
    (hch : ∃ (k : ℕ) (LYl LYr : Matrix (Fin (p + ω.width + 1)) (Fin (p + ω.width + 1)) LambdaField)
      (CYl IYl CYr IYr : Finset (Fin (p + ω.width + 1))),
      k + 1 < St.O₁.r ∧ IsChildBoard St.O₁.mate k LYl CYl IYl ∧
        IsChildBoard St.O₁.mate (k + 1) LYr CYr IYr ∧ B₁.L = LYl ∧ B₁.Y = antiT LYr) :
    ∀ x, rhoRow ω.width (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) ⬝ᵥ x
        = 0 → B₁.headSum p ω.width hpt hps *ᵥ x = (E.T 1 + E.T (-1)) *ᵥ x := by
  obtain ⟨k, LYl, LYr, CYl, IYl, CYr, IYr, hk, hchl, hchr, hBL, hBY⟩ := hch
  have hLR : LYl = LYr :=
    Strip.equalSourceCells_of_onGrid hω hp hf hph hR hspR hRrow hPF rfl St.O₁ hgrid hk hchl hchr
  obtain ⟨ac, hd⟩ := Hcells k (by omega) LYl CYl IYl hchl
  obtain ⟨ha, hb, c1, c2⟩ := hd.heads hω hp hf hph hR hspR hRrow hPF hspan
  obtain ⟨h0Y, hlY⟩ := ischild_zero_last St.O₁.mate (by change k < St.O₁.r; omega) hchl
  have hBYL : B₁.Y = antiT B₁.L := by rw [hBY, hBL, hLR]
  have hY : IsPaddedInverse (mulMat (p + ω.width) jtSeries) B₁.L CYl IYl := by
    rw [hBL]; exact hchl.1
  refine hsrc_interior_strip PH hω hp hf hph hR hspR hRrow hM hPF hspan hS hm hH h0 hlast hl E
    hEA1 hEA2 B₁ hpt hps rfl hY h0Y hlY (by rw [hBL]; exact c1) (by rw [hBL]; exact c2) hBYL
    (by rw [hBL]; exact hd.gram) hd.ac1 hd.acM.le (fun i j hi => by rw [hBL]; exact ha i j hi)
    (fun x hx => by rw [hBL]; exact hb x hx)

include hω hp hf hph hR hspR hRrow hM hPF hspan hS hm hH h0 hlast hl E hEA1 hEA2 in
/-- **`Hlast` for a strip source**: the head sum of the last source border (turned read), from the
cell data of the last child and the agreement of the source series with the mate's below `p`.
Vacuous for a row source: it needs a source with occurrences
(`Strip.no_occurrence_row_strip`). -/
theorem hlast_strip
    (hgramP : ∀ i, i ≤ ω.width →
      coeff i (boardW (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) =
      coeff i (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries))
    (Hcells : ∀ k, k < St.O₁.r →
      ∀ (LY : Matrix (Fin (p + ω.width + 1)) (Fin (p + ω.width + 1)) LambdaField)
      (CY IY : Finset (Fin (p + ω.width + 1))), IsChildBoard St.O₁.mate k LY CY IY →
      ∃ ac, StripCellData PF ω p M
        (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) LY ac)
    (B₁ : BorderHeads jtSeries (St.O₂.mate.e 0) (Prof.span PF + 1)
      (St.O₂.mate.e 0 - (p + ω.width) - 1) (p + ω.width))
    (hpt : p + ω.width ≤ St.O₂.mate.e 0 - (p + ω.width) - 1) (hps : p + ω.width ≤ p + ω.width)
    (hBL : B₁.L = antiT (Prof.properPaddedInverse PF))
    (hch : ∃ (k : ℕ) (LYk : Matrix (Fin (p + ω.width + 1)) (Fin (p + ω.width + 1)) LambdaField)
      (CYk IYk : Finset (Fin (p + ω.width + 1))),
      St.O₁.r = k + 1 ∧ IsChildBoard St.O₁.mate k LYk CYk IYk ∧ B₁.Y = LYk) :
    ∀ x, rhoRow ω.width (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) ⬝ᵥ x
        = 0 → B₁.headSum p ω.width hpt hps *ᵥ x = (E.T 1 + E.T (-1)) *ᵥ x := by
  obtain ⟨k, LYk, CYk, IYk, hr1, hchk, hBY⟩ := hch
  obtain ⟨ac, hd⟩ := Hcells k (by omega) LYk CYk IYk hchk
  obtain ⟨-, hb, -, -⟩ := hd.heads hω hp hf hph hR hspR hRrow hPF hspan
  obtain ⟨c1, c2⟩ := strip_cuts_PF hω hp hf hR hspR hRrow hPF (a := M - 1) (by omega) (by omega)
  refine hsrc_last_strip PH hω hp hf hph hR hspR hRrow hM hPF hspan hS hm hH h0 hlast hl E hEA1
    hEA2 B₁ hpt hps hBL c1 c2 hgramP (fun x hx => ?_)
  rw [hBY, hb x hx, neutralHead_translate hω hp hf hph hR hspR hRrow (a := ac) (a' := M - 1)
    hd.ac1 (by have := hd.acM; omega) (by omega) (by omega)]


include hω hp hf hph hR hspR hRrow hM hPF hspan hS hm hH h0 hlast hl E hEA1 hEA2 in
/-- **The border data of `eq:free-first` for a strip source, end to end.**  The mate and the source
are in the vocabulary of `Windows.Setting` (source `St.O₁` of the strip `ω.compose R`, mate
`St.O₂`, prime `f` of span `p + w`).  The named inputs are exactly: `Hmate` (head sum of the mate
border, `hmate_first` with the first-window equality), `Hcells` (cell data of every child board of
a source occurrence: window, read, identification, `W` agreement), `hgrid` (occurrence starts on
the grid, `EqualSourceCells`), `hgramP` (source series agree with the mate's below `p`), the
letter-freeness `hB hT hρ`, `hWag`, and the cell `P` of the mate with its linear form.
Vacuous for a row source: it needs a source with occurrences
(`Strip.no_occurrence_row_strip`). -/
theorem freeFirstBorderDataAt_of_strip_source {n' : ℕ} {S : ℕ+}
    (hsa : p + ω.width < St.O₂.a 1)
    (P : Profile n') (hw0 : 0 < Prof.span P) {cP rP : Lambda} (hfP : Prime P.schur)
    (hfe : P.schur = cP * MvPolynomial.X (⟨Prof.span P, hw0⟩ : ℕ+) + rP) (hc : cP ≠ 0)
    (hcL : (⟨Prof.span P, hw0⟩ : ℕ+) ∉ cP.vars) (hrP : (⟨Prof.span P, hw0⟩ : ℕ+) ∉ rP.vars)
    (hSv : (⟨Prof.span P, hw0⟩ : ℕ+) ∈ P.schur.vars)
    (ε : ℤˣ) (hPf : P.schur = ((ε : ℤ) : Lambda) * f) (hspanP : Prof.span P = p + ω.width)
    (hB : ∀ i k, LetterFree S (Operators.blk
      (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) p p (ω.width + 1) i k))
    (hT : ∀ τ i k, LetterFree S (E.T τ i k))
    (hρ : ∀ j, LetterFree S (rhoRow ω.width
      (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) j /
      rhoRow ω.width (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)
        (Fin.last ω.width)))
    (hWag : ∀ i, i ≤ ω.width →
      coeff i (boardW (Prof.span P) (Prof.properPaddedInverse P) jtSeries) =
      coeff i (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries))
    (Hmate : ∀ (B₂ : BorderHeads jtSeries (St.O₂.mate.e 0) (Prof.span PH + 1) (St.O₂.a 1 - 1)
        (p + ω.width)) (hpt : p + ω.width ≤ St.O₂.a 1 - 1) (hps : p + ω.width ≤ p + ω.width),
      B₂.L = Prof.properPaddedInverse PH →
      (∃ (LY : Matrix (Fin (p + ω.width + 1)) (Fin (p + ω.width + 1)) LambdaField)
        (CY IY : Finset (Fin (p + ω.width + 1))),
        IsChildBoard St.O₂.mate 0 LY CY IY ∧ B₂.Y = antiT LY) →
      ∀ x, rhoRow ω.width
          (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) ⬝ᵥ x = 0 →
        B₂.headSum p ω.width hpt hps *ᵥ x =
          (fun _ : ℤˣ => Operators.blk
            (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) p p
            (ω.width + 1)) 1 *ᵥ x + E.T (-1) *ᵥ x)
    (hgrid : Strip.OccOnGrid St.O₁ p M)
    (hgramP : ∀ i, i ≤ ω.width →
      coeff i (boardW (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) =
      coeff i (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries))
    (Hcells : ∀ k, k < St.O₁.r →
      ∀ (LY : Matrix (Fin (p + ω.width + 1)) (Fin (p + ω.width + 1)) LambdaField)
      (CY IY : Finset (Fin (p + ω.width + 1))), IsChildBoard St.O₁.mate k LY CY IY →
      ∃ ac, StripCellData PF ω p M
        (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) LY ac) :
    FreeFirstBorderDataAt f S (St.O₂.mate.e 0) p E
      (fun _ => Operators.blk
        (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) p p (ω.width + 1)) 1 :=
  freeFirstBorderDataAt_of_setting St hsa rfl (constantCoeff_boardW_ne_zero hH h0 hlast) E
    (fun _ => Operators.blk
      (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) p p (ω.width + 1)) 1
    P hw0 hfP hfe hc hcL hrP hSv ε hPf hspanP hB hT hρ hWag Hmate
    (fun B₁ hpt hps hBL hch => hfirst_strip PH hω hp hf hph hR hspR hRrow hM hPF hspan hS hm hH h0
      hlast hl St E hEA1 hEA2 Hcells B₁ hpt hps hBL hch)
    (fun B₁ hpt hps hch => hinterior_strip PH hω hp hf hph hR hspR hRrow hM hPF hspan hS hm hH h0
      hlast hl St E hEA1 hEA2 hgrid Hcells B₁ hpt hps hch)
    (fun B₁ hpt hps hBL hch => hlast_strip PH hω hp hf hph hR hspR hRrow hM hPF hspan hS hm hH h0
      hlast hl St E hEA1 hEA2 hgramP Hcells B₁ hpt hps hBL hch)

end Adaptors

end SkewRestorationClock.Cell
