/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyInputs.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Cell.CopyGlue
import SkewRestorationClock.Cell.CopyFreeHead
import SkewRestorationClock.Cell.CopyChild
import SkewRestorationClock.Cell.CopyBlocks
import SkewRestorationClock.Cell.EndHeads
import SkewRestorationClock.Compensation.Comp2SumProfiles

/-!
# Producers for the inputs of the `eq:free-first` glue

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal
head» (`lem:cell-blocks`, `eq:free-first`).

* `lowCoeffs_unitU_of_bal`, `bigP_head_letterFree_of_bal`, `lowCoeffs_W_of_cell`: the hypotheses
  `LowCoeffs S w U` of `head_block_letterFree` and `LowCoeffs S w W` of `letterFree_rho_ratio`.
  A board with a balanced cut at `p`, `w < p ≤ S`, has `LowCoeffs S w (unitU m L H)`
  (`Grid.lowCoeffs_of_cut`); the product `W = H U U'` through `p + w` then has `LowCoeffs S w`.
* `child_sel`, `compInv_eq_child_of_isChildBoard`: the selection facts `hCY`, `hIY` of
  `compInv_eq_child` follow from `Grid.IsChildBoard` of the occurrence `k` of a mate `D` and the
  identification of the cell board's selection with the mate's lists on the window of the
  occurrence (`hC`, `hI`: the cell column set is `{a_{k+1}} ∪ Q_c` and the row set `{e_k} ∪ Q_r`).
* `hsrc_of_profiles`: the paired-sum hypothesis `hsrc` of `freeFirst_vec_of_border_data` from the
  initial and terminal sums of the source and mate profiles (`Compensation.hsum_of_profiles'`,
  no board hypotheses).
  What remains is `hneut`, the statement that the head sum of the source border acts on `b` as the
  terminal sum of the source profile, and the identification of the mate's terminal heads `E.T`
  with the terminal blocks of the mate profile; that identification is gauge dependent (see the
  docstring of `hsrc_of_profiles`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows SkewRestorationClock.Ribbon
  SkewRestorationClock.Grid SkewRestorationClock.Domino Matrix PowerSeries Finset

/-- A board with a balanced cut at `p`, `w < p ≤ S`, has the coefficients of its input through `w`
free of `h_S`. -/
theorem lowCoeffs_unitU_of_bal {S : ℕ+} {m : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C) {p w : ℕ}
    (hp0 : 0 < p) (hp : p ≤ m + 1) (hbal : Bal (valSet I) (valSet C) p) (hpS : p ≤ (S : ℕ))
    (hw : w < p) : LowCoeffs S w (unitU m L jtSeries) :=
  fun j hj => lowCoeffs_of_cut hL h0 hp0 hp hbal hpS j (by omega)

/-- **The head block of a balanced board at a free head is free of the pole letter**: the
low-coefficient hypothesis of `bigP_head_letterFree` from a balanced cut at `p`. -/
theorem bigP_head_letterFree_of_bal {S : ℕ+} {m a w p : ℕ} (hw : w < p) (hpS : p ≤ (S : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hp0 : 0 < p) (hp : p ≤ m + 1) (hbal : Bal (valSet I) (valSet C) p) (hwin : a + w < m + 1)
    (hc1 : ∀ x z : Fin (m + 1), (x : ℕ) < a → a ≤ (z : ℕ) → L x z = 0)
    (hc2 : ∀ x z : Fin (m + 1), (x : ℕ) < a + (w + 1) → a + (w + 1) ≤ (z : ℕ) → L x z = 0)
    (i j : Fin (w + 1)) :
    LetterFree S (blk (w := w) (bigP jtSeries L) a hwin i j) :=
  bigP_head_letterFree (by omega) hL hwin hc1 hc2
    (lowCoeffs_unitU_of_bal hL h0 hp0 hp hbal hpS hw) h0 i j

/-- **`W = H U U'` has low coefficients through `w`** when `U` and `U'` do. -/
theorem lowCoeffs_W_of_cell {S : ℕ+} {n p w : ℕ} [NeZero n]
    {L : Matrix (Fin n) (Fin n) LambdaField} {C I : Finset (Fin n)} {g y : Fin n}
    {W : LambdaField⟦X⟧} (R : CellRead jtSeries L C I g y p w W) (hwS : w < (S : ℕ))
    (hU : LowCoeffs S w (uSer jtSeries L)) (hU' : LowCoeffs S w (uSer jtSeries (antiT L))) :
    LowCoeffs S w W := by
  intro j hj
  rw [R.hW j (by omega)]
  exact (LowCoeffs.mul (LowCoeffs.mul (lowCoeffs_jt hwS) hU) hU') j hj

/-- **The selection of the child board in the cell's coordinates.**  `LY` is the board of the
occurrence `k` of the mate `D` (`IsChildBoard`); the cell starts at `g` with `t + g = a_{k+1}`,
its column set agrees on `[g, y]` with `{a_{k+1}} ∪ Q_c` and its row set with `{e_k} ∪ Q_r`
(shifted by `t`).  Then the selection of the child, in the coordinates `x ↦ g + x`, is the cell's
with `g` removed from the columns and `y` from the rows. -/
theorem child_sel {f : Lambda} {s : ℕ} (D : MateData f s) {k : ℕ} (hk : k < D.r) {n : ℕ}
    {C I : Finset (Fin n)} {g y : Fin n} (t : ℕ) (hg : t + (g : ℕ) = D.a (k + 1))
    (hy : (y : ℕ) = g + s)
    (hC : ∀ z : Fin n, (g : ℕ) ≤ z → (z : ℕ) ≤ y → (z ∈ C ↔ t + (z : ℕ) ∈ insert (D.a (k + 1)) D.Qc))
    (hI : ∀ z : Fin n, (g : ℕ) ≤ z → (z : ℕ) ≤ y → (z ∈ I ↔ t + (z : ℕ) ∈ insert (D.e k) D.Qr))
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hCh : IsChildBoard D k LY CY IY) :
    (∀ x : Fin (s + 1), x ∈ CY ↔
      (⟨g + x, by have := y.2; omega⟩ : Fin n) ∈ (C ∩ Icc g y).erase g) ∧
    (∀ x : Fin (s + 1), x ∈ IY ↔
      (⟨g + x, by have := y.2; omega⟩ : Fin n) ∈ (I ∩ Icc g y).erase y) := by
  have hea := D.e_eq k hk
  have haQ : D.a (k + 1) ∉ D.Qc := D.data.a_not_mem (k + 1) hk
  have heQ : D.e k ∉ D.Qr := D.data.e_not_mem k hk.le
  have hw : ∀ (Q : Finset ℕ) (lo hi z : ℕ), z ∈ window Q lo hi ↔ z ∈ Q ∧ lo ≤ z ∧ z < hi := by
    intro Q lo hi z
    simp only [window, above, Finset.mem_filter, and_assoc]
  have hyn := y.2
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have hx := hCh.2.1 (x : ℕ) x.2
    rw [Fin.eta] at hx
    rw [hx, hw]
    have hxs := x.2
    have hR : ((⟨g + x, by omega⟩ : Fin n) ∈ (C ∩ Icc g y).erase g) ↔
        (x : ℕ) ≠ 0 ∧ (⟨g + x, by omega⟩ : Fin n) ∈ C := by
      simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_Icc, ne_eq, Fin.ext_iff,
        Fin.le_def]
      constructor
      · rintro ⟨h1, h2, -⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2, by omega, by omega⟩
    rw [hR]
    by_cases h0 : (x : ℕ) = 0
    · have : D.a (k + 1) + (x : ℕ) = D.a (k + 1) := by omega
      rw [this]
      constructor
      · rintro ⟨h1, -⟩; exact absurd h1 haQ
      · rintro ⟨h1, -⟩; exact absurd h0 h1
    · have hc := hC ⟨g + x, by omega⟩ (by simp only; omega) (by simp only; omega)
      rw [Finset.mem_insert] at hc
      have e1 : t + (g + (x : ℕ)) = D.a (k + 1) + x := by omega
      simp only at hc
      rw [e1] at hc
      constructor
      · rintro ⟨h1, -, h3⟩
        exact ⟨h0, hc.mpr (Or.inr h1)⟩
      · rintro ⟨-, h2⟩
        rcases hc.mp h2 with h | h
        · omega
        · exact ⟨h, by omega, by omega⟩
  · have hx := hCh.2.2 (x : ℕ) x.2
    rw [Fin.eta] at hx
    rw [hx, hw]
    have hxs := x.2
    have hR : ((⟨g + x, by omega⟩ : Fin n) ∈ (I ∩ Icc g y).erase y) ↔
        (x : ℕ) ≠ s ∧ (⟨g + x, by omega⟩ : Fin n) ∈ I := by
      simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_Icc, ne_eq, Fin.ext_iff,
        Fin.le_def]
      constructor
      · rintro ⟨h1, h2, -⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2, by omega, by omega⟩
    rw [hR]
    by_cases h0 : (x : ℕ) = s
    · have : D.a (k + 1) + (x : ℕ) = D.e k := by omega
      rw [this]
      constructor
      · rintro ⟨h1, -⟩; exact absurd h1 heQ
      · rintro ⟨h1, -⟩; exact absurd h0 h1
    · have hc := hI ⟨g + x, by omega⟩ (by simp only; omega) (by simp only; omega)
      rw [Finset.mem_insert] at hc
      have e1 : t + (g + (x : ℕ)) = D.a (k + 1) + x := by omega
      simp only at hc
      rw [e1] at hc
      constructor
      · rintro ⟨h1, -, h3⟩
        exact ⟨h0, hc.mpr (Or.inr h1)⟩
      · rintro ⟨-, h2⟩
        rcases hc.mp h2 with h | h
        · omega
        · exact ⟨h, by omega, by omega⟩

/-- **The proper inverse of the component is the child board**, with the selection facts supplied
by `IsChildBoard` (`child_sel`). -/
theorem compInv_eq_child_of_isChildBoard {f : Lambda} {s : ℕ} (D : MateData f s) {k : ℕ}
    (hk : k < D.r) {n : ℕ} {H : LambdaField⟦X⟧} {L : Matrix (Fin n) (Fin n) LambdaField}
    {C I : Finset (Fin n)} {g y : Fin n} (h : CompData (toep n H) L C I g y)
    (t : ℕ) (hg : t + (g : ℕ) = D.a (k + 1)) (hy : (y : ℕ) = g + s)
    (hC : ∀ z : Fin n, (g : ℕ) ≤ z → (z : ℕ) ≤ y → (z ∈ C ↔ t + (z : ℕ) ∈ insert (D.a (k + 1)) D.Qc))
    (hI : ∀ z : Fin n, (g : ℕ) ≤ z → (z : ℕ) ≤ y → (z ∈ I ↔ t + (z : ℕ) ∈ insert (D.e k) D.Qr))
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hCh : IsChildBoard D k LY CY IY) (hH : H = jtSeries) (x z : Fin (s + 1)) :
    LY x z = compInv L g y ⟨g + x, by have := y.2; omega⟩ ⟨g + z, by have := y.2; omega⟩ := by
  subst hH
  obtain ⟨hCY, hIY⟩ := child_sel D hk t hg hy hC hI hCh
  have hY : IsPaddedInverse (toep (s + 1) jtSeries) LY CY IY := by
    have := hCh.1; rwa [← toep_eq_mulMat_gen] at this
  exact compInv_eq_child h hy hY hCY hIY x z

/-- **The paired sum on the source border** (`hsrc`), from the common initial and terminal sums of
the source profile `PF` and the mate profile `PH` (`hsum_of_profiles'`) at the terminal window
`[a, a + w]` of span `m = span PF`.  Inputs: the terminal heads `E.T` of the mate are the blocks of
the mate profile's projections (`hT₁`, `hT₂`), and `hneut`, the head sum of the source border acts
on `b` as the terminal sum of the source profile.

The blocks in `hT₁`, `hT₂` are in the gauge of the profile board (the input `U_A` of the cell),
whereas `cell_blocks_pair` identifies `E.T` with the blocks of `properP`, in the gauge `U` of the
cell's board; the two differ by conjugation with `T(U_A / U)` (`properP_gauge`).  On the example
`cellReadExample` the two terminal blocks differ on `R_0`, so `hT₁`
and `hT₂` do not hold there for the `E` of `cell_blocks_pair`. -/
theorem hsrc_of_profiles {n n' : ℕ} (PF : Profile n) (PH : Profile n')
    (hm : Prof.span PH = Prof.span PF) (hS : PF.schur = PH.schur) (hw0 : 0 < Prof.span PF)
    {w : ℕ} {W : LambdaField⟦X⟧} (E : EndHeads LambdaField w W) (a : ℕ)
    (hT₁ : E.T 1 = Operators.blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)
      a a (w + 1))
    (hT₂ : E.T (-1) = Operators.blk
      (projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) a a (w + 1))
    {m n₁ t₁ s₁ p : ℕ} [NeZero n₁] (B₁ : BorderHeads jtSeries m n₁ t₁ s₁)
    (hpt : p + w ≤ t₁) (hps : p + w ≤ s₁) (b : Fin (w + 1) → LambdaField)
    (hneut : B₁.headSum p w hpt hps *ᵥ b =
      (Operators.blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) a a (w + 1) +
        Operators.blk (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries)
          a a (w + 1)) *ᵥ b) :
    B₁.headSum p w hpt hps *ᵥ b = (E.T 1 + E.T (-1)) *ᵥ b := by
  have hsum := Compensation.hsum_of_profiles' PF PH hm hS hw0 a (w + 1)
  rw [hneut, hT₁, hT₂, hsum]

end SkewRestorationClock.Cell
