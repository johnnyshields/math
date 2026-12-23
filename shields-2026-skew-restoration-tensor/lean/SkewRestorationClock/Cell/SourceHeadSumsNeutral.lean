/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/SourceHeadSumsNeutral.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeFirstSetting
import SkewRestorationClock.Cell.SourceHeads
import SkewRestorationClock.Compensation.Comp2SumProfiles
import SkewRestorationClock.Strip.WordsFree

/-!
# The interior head sums of the source from the neutrality of one source cell

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`): "On the source a free neutral head and the terminal head act
alike on `R_0`, and the terminal sum is common by `lem:paired`."

For a source cell board `LS` (a board of span `s = p + w` with the cuts at `w + 1` and `p`) and the
board `LY` of the mate's first cell, with the same terminal value (`hχ`):

* `cell_initial_turn_head`: `blk (projOp (antiT LS)) 0 0 = adj (gram w W) (blk (projOp LS) p p)`;
* `cell_gram_common`: `W` agrees through degree `s`;
* `cell_initial_sum_common`: `blk (projOp LS) 0 0 + blk (projOp (antiT LS)) 0 0` is that of `LY`
  (`head_sums_common_letters`);
* `sourceHeadSums_interior_of_neutral`: the interior conjunct of `SourceHeadSums` when all child
  boards of the source are one board `LS` and the initial head of `LS` agrees off the first row with
  its terminal head (the source cell is neutral).  No window of the source is compared with the
  mate's.
* `sourceHeadSums_last_of_neutral`: the last conjunct, with the head of the source board at the end
  window neutral against the terminal head of the cell.
* `sourceHeadSums_first_of_caps`: the first conjunct, from the caps of the source parent at the head
  `p` and the common initial sums of the source and mate boards (`hsum_profiles_own`).
* `sourceHeadSums_of_neutral`: the three together.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Grid SkewRestorationClock.Ribbon
  Matrix PowerSeries

/-- **The initial head of the turned cell board is the adjoint of its terminal head.** -/
theorem cell_initial_turn_head {p w s : ℕ} (hs : p + w = s)
    {LS : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hY : IsPaddedInverse (mulMat s jtSeries) LS CY IY) (h0 : (0 : Fin (s + 1)) ∉ CY)
    (hl : Fin.last s ∉ IY) (c1 : IsCut LS (w + 1)) (c2 : IsCut LS p) :
    Operators.blk (projOp s (antiT LS) jtSeries) 0 0 (w + 1) =
      adj (gram w (boardW s LS jtSeries)) (Operators.blk (projOp s LS jtSeries) p p (w + 1)) := by
  have hY' := isPaddedInverse_antiT (H := jtSeries) hY
  have h0' : (0 : Fin (s + 1)) ∉ IY.map Fin.revPerm.toEmbedding := by
    intro h; rw [mem_map_rev, Fin.rev_zero] at h; exact hl h
  have hl' : Fin.last s ∉ CY.map Fin.revPerm.toEmbedding := by
    intro h
    rw [mem_map_rev] at h
    have : (Fin.rev (Fin.last s)) = 0 := by simp
    rw [this] at h; exact h0 h
  have e1 : IsCut (antiT LS) (w + 1) := isCut_antiT_of LS (by rw [show s + 1 - (w + 1) = p by omega]; exact c2)
  have e2 : IsCut (antiT LS) p := isCut_antiT_of LS (by rw [show s + 1 - p = w + 1 by omega]; exact c1)
  have key := child_turn_head hs hY' h0' hl' e1 e2
  rw [antiT_antiT] at key
  have hW : boardW s (antiT LS) jtSeries = boardW s LS jtSeries := by
    unfold boardW wOf; rw [antiT_antiT]; ring
  rw [hW] at key
  have hW0 := constantCoeff_boardW_ne_zero hY h0 hl
  have hG := isUnit_det_gram (w := w) hW0
  have hGs := gram_symm (w := w) (K := LambdaField) (boardW s LS jtSeries)
  rw [key, adj_adj hG hGs]

/-- **`W` of two cell boards with the same terminal value agree through degree `s`.** -/
theorem cell_gram_common {s : ℕ} {LS LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField}
    {CS IS CY IY : Finset (Fin (s + 1))}
    (hS : IsPaddedInverse (mulMat s jtSeries) LS CS IS)
    (hY : IsPaddedInverse (mulMat s jtSeries) LY CY IY)
    (hlS : Fin.last s ∉ IS) (hlY : Fin.last s ∉ IY)
    (hχ : coeff s (valueV s LS jtSeries) = coeff s (valueV s LY jtSeries)) :
    ∀ i, i ≤ s → coeff i (boardW s LS jtSeries) = coeff i (boardW s LY jtSeries) := by
  have hH0 : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hG := common_G hS hY hlS hlY hH0 hχ (exists_letter_derivation s)
  intro n hn
  unfold boardW wOf
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have := hG x.2 (by omega)
  simp only [gOf] at this
  rw [mul_comm (unitU s LS jtSeries), mul_comm (unitU s LY jtSeries)]
  rw [this]

/-- **The initial sums of two cell boards with the same terminal value agree.** -/
theorem cell_initial_sum_common {s : ℕ} {LS LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField}
    {CS IS CY IY : Finset (Fin (s + 1))}
    (hS : IsPaddedInverse (mulMat s jtSeries) LS CS IS)
    (hY : IsPaddedInverse (mulMat s jtSeries) LY CY IY)
    (h0S : (0 : Fin (s + 1)) ∉ CS) (h0Y : (0 : Fin (s + 1)) ∉ CY)
    (hlS : Fin.last s ∉ IS) (hlY : Fin.last s ∉ IY)
    (hχ : coeff s (valueV s LS jtSeries) = coeff s (valueV s LY jtSeries)) (w : ℕ) :
    Operators.blk (projOp s LS jtSeries) 0 0 (w + 1) +
        Operators.blk (projOp s (antiT LS) jtSeries) 0 0 (w + 1) =
      Operators.blk (projOp s LY jtSeries) 0 0 (w + 1) +
        Operators.blk (projOp s (antiT LY) jtSeries) 0 0 (w + 1) :=
  head_sums_common_letters hS hY h0S h0Y hlS hlY hχ 0 (w + 1)

/-- **The interior conjunct of `SourceHeadSums` from one neutral source cell.**  Every child board
of the source is `LS`; `LS` has the cuts of a cell and the same terminal value as `LY`, the first
child board of the mate; the initial head of `LS` agrees off the first row with its terminal head
(`hN`); `E` has the initial heads of `LY`. -/
theorem sourceHeadSums_interior_of_neutral {n₁ n₂ p w s : ℕ} {f : Lambda} {P₁ : Profile n₁}
    {P₂ : Profile n₂} (St : Setting p w s f P₁ P₂) (hsw : p + w = s) {W : LambdaField⟦X⟧}
    (hW0 : constantCoeff W ≠ 0) (E : EndHeads LambdaField w W)
    {LS LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hchY : IsChildBoard St.O₂.mate 0 LY CY IY)
    (hLS : ∀ (k : ℕ) (L : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
      (C I : Finset (Fin (s + 1))), k < St.O₁.r → IsChildBoard St.O₁.mate k L C I → L = LS)
    (cS1 : IsCut LS (w + 1)) (cS2 : IsCut LS p)
    (hχ : coeff s (valueV s LS jtSeries) = coeff s (valueV s LY jtSeries))
    (hgramY : ∀ i, i ≤ w → coeff i (boardW s LY jtSeries) = coeff i W)
    (hEA1 : E.A 1 = Operators.blk (projOp s LY jtSeries) 0 0 (w + 1))
    (hEA2 : E.A (-1) = Operators.blk (projOp s (antiT LY) jtSeries) 0 0 (w + 1))
    (hN : InitialCap (Operators.blk (projOp s LS jtSeries) 0 0 (w + 1))
      (Operators.blk (projOp s LS jtSeries) p p (w + 1))) :
    ∀ (B₁ : BorderHeads jtSeries (St.O₂.mate.e 0) (s + 1) s s)
      (hpt : p + w ≤ s) (hps : p + w ≤ s),
    (∃ (k : ℕ) (LYl LYr : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
        (CYl IYl CYr IYr : Finset (Fin (s + 1))),
      k + 1 < St.O₁.r ∧ IsChildBoard St.O₁.mate k LYl CYl IYl ∧
        IsChildBoard St.O₁.mate (k + 1) LYr CYr IYr ∧ B₁.L = LYl ∧ B₁.Y = antiT LYr) →
    ∀ x, rhoRow w W ⬝ᵥ x = 0 → B₁.headSum p w hpt hps *ᵥ x = (E.T 1 + E.T (-1)) *ᵥ x := by
  intro B₁ hpt hps ⟨k, LYl, LYr, CYl, IYl, CYr, IYr, hlt, hchl, hchr, hBL, hBY⟩ x hx
  have hl : LYl = LS := hLS k LYl CYl IYl (by omega) hchl
  have hr : LYr = LS := hLS (k + 1) LYr CYr IYr hlt hchr
  obtain ⟨h0S, hlS⟩ := ischild_zero_last St.O₁.mate (k := k) (by change k < St.O₁.r; omega) hchl
  have hYS : IsPaddedInverse (mulMat s jtSeries) LS CYl IYl := by rw [← hl]; exact hchl.1
  obtain ⟨h0Y, hlY⟩ := ischild_zero_last St.O₂.mate St.O₂.r_pos hchY
  have hgramS : ∀ i, i ≤ w → coeff i (boardW s LS jtSeries) = coeff i W := fun i hi =>
    (cell_gram_common hYS hchY.1 hlS hlY hχ i (by omega)).trans (hgramY i hi)
  have hsum := cell_initial_sum_common hYS hchY.1 h0S h0Y hlS hlY hχ w
  have hturn := cell_initial_turn_head hsw hYS h0S hlS cS1 cS2
  have hBL' : B₁.L = LS := hBL.trans hl
  have hBY' : B₁.Y = antiT B₁.L := by rw [hBY, hr, hBL']
  refine hsrc_interior hW0 E B₁ hpt hps hsw (by rw [hBL']; exact hYS) h0S hlS
    (by rw [hBL']; exact cS1) (by rw [hBL']; exact cS2) hBY' (by rw [hBL']; exact hgramS)
    (Operators.blk (projOp s LS jtSeries) 0 0 (w + 1))
    (adj (gram w W) (Operators.blk (projOp s LS jtSeries) p p (w + 1)))
    (by rw [hBL']; exact hN) (by rw [hBL']; exact hN) (by rw [hBL']; exact fun _ _ _ => rfl) ?_ x hx
  rw [hEA1, hEA2, ← hsum, hturn, gram_congr hgramS]

/-- **The last conjunct of `SourceHeadSums` from one neutral source cell.**  As
`sourceHeadSums_interior_of_neutral`; `hcapP` is the neutrality of the head of the source board at the
end window `a` against the terminal head of the cell. -/
theorem sourceHeadSums_last_of_neutral {n₁ n₂ p w s a : ℕ} {f : Lambda} {P₁ : Profile n₁}
    {P₂ : Profile n₂} (St : Setting p w s f P₁ P₂) (hsw : p + w = s) {W : LambdaField⟦X⟧}
    (hW0 : constantCoeff W ≠ 0) (E : EndHeads LambdaField w W)
    {LS LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hchY : IsChildBoard St.O₂.mate 0 LY CY IY)
    (hLS : ∀ (k : ℕ) (L : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
      (C I : Finset (Fin (s + 1))), k < St.O₁.r → IsChildBoard St.O₁.mate k L C I → L = LS)
    (cS1 : IsCut LS (w + 1)) (cS2 : IsCut LS p)
    (hχ : coeff s (valueV s LS jtSeries) = coeff s (valueV s LY jtSeries))
    (hgramY : ∀ i, i ≤ w → coeff i (boardW s LY jtSeries) = coeff i W)
    (hEA1 : E.A 1 = Operators.blk (projOp s LY jtSeries) 0 0 (w + 1))
    (hEA2 : E.A (-1) = Operators.blk (projOp s (antiT LY) jtSeries) 0 0 (w + 1))
    (hN : InitialCap (Operators.blk (projOp s LS jtSeries) 0 0 (w + 1))
      (Operators.blk (projOp s LS jtSeries) p p (w + 1)))
    (hmwa : a + (w + 1) + p = Prof.span P₁ + 1)
    (c1 : IsCut (Prof.properPaddedInverse P₁) a)
    (c2 : IsCut (Prof.properPaddedInverse P₁) (a + (w + 1)))
    (k1 : IsCut (antiT (Prof.properPaddedInverse P₁)) p)
    (k2 : IsCut (antiT (Prof.properPaddedInverse P₁)) (p + (w + 1)))
    (hgramP : ∀ i, i ≤ w →
      coeff i (boardW (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) = coeff i W)
    (hcapP : InitialCap
      (Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) a a (w + 1))
      (Operators.blk (projOp s LS jtSeries) p p (w + 1))) :
    ∀ (B₁ : BorderHeads jtSeries (St.O₂.mate.e 0) (Prof.span P₁ + 1) (St.O₂.mate.e 0 - s - 1) s)
      (hpt : p + w ≤ St.O₂.mate.e 0 - s - 1) (hps : p + w ≤ s),
      B₁.L = antiT (Prof.properPaddedInverse P₁) →
    (∃ (k : ℕ) (LYk : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
        (CYk IYk : Finset (Fin (s + 1))),
      St.O₁.r = k + 1 ∧ IsChildBoard St.O₁.mate k LYk CYk IYk ∧ B₁.Y = LYk) →
    ∀ x, rhoRow w W ⬝ᵥ x = 0 → B₁.headSum p w hpt hps *ᵥ x = (E.T 1 + E.T (-1)) *ᵥ x := by
  intro B₁ hpt hps hBL ⟨k, LYk, CYk, IYk, hrk, hchk, hBY⟩ x hx
  have hl : LYk = LS := hLS k LYk CYk IYk (by omega) hchk
  obtain ⟨h0S, hlS⟩ := ischild_zero_last St.O₁.mate (k := k) (by change k < St.O₁.r; omega) hchk
  have hYS : IsPaddedInverse (mulMat s jtSeries) LS CYk IYk := by rw [← hl]; exact hchk.1
  obtain ⟨h0Y, hlY⟩ := ischild_zero_last St.O₂.mate St.O₂.r_pos hchY
  have hgramS : ∀ i, i ≤ w → coeff i (boardW s LS jtSeries) = coeff i W := fun i hi =>
    (cell_gram_common hYS hchY.1 hlS hlY hχ i (by omega)).trans (hgramY i hi)
  have hsum := cell_initial_sum_common hYS hchY.1 h0S h0Y hlS hlY hχ w
  have hturn := cell_initial_turn_head hsw hYS h0S hlS cS1 cS2
  have hLp := Prof.isPaddedInverse_properPaddedInverse P₁
  have hBY' : B₁.Y = LS := hBY.trans hl
  obtain ⟨hL', h0', hl'⟩ := Ribbon.board_antiT hLp (Prof.properPadded_zero_notMem P₁)
    (Prof.properPadded_last_notMem P₁)
  have hU : constantCoeff (unitU (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) ≠ 0 := by
    rw [Domino.constantCoeff_unitU hLp (Prof.properPadded_zero_notMem P₁)]; exact one_ne_zero
  have hU' : constantCoeff (unitU (Prof.span P₁) (antiT (Prof.properPaddedInverse P₁)) jtSeries)
      ≠ 0 := by
    rw [Domino.constantCoeff_unitU hL' h0']; exact one_ne_zero
  refine hsrc_last hW0 E B₁ hpt hps hBL hmwa c1 c2 k1 k2 hU hU' hgramP
    (Operators.blk (projOp s LS jtSeries) 0 0 (w + 1))
    (adj (gram w W) (Operators.blk (projOp s LS jtSeries) p p (w + 1)))
    (by rw [hBY']; exact hcapP) (by rw [hBY']; exact hN) (by rw [hBY']; exact fun _ _ _ => rfl) ?_ x hx
  rw [hEA1, hEA2, ← hsum, hturn, gram_congr hgramS]

/-- **The first conjunct of `SourceHeadSums` from the caps of the source parent.**  The matched
source border is the first one: the parent head at `p` (`N`) is a neutral head, i.e. the initial
head of the source board (`hcapA`) and the adjoint of its turned initial head (`hcapB`) agree with it
off the first row, and the initial head of the first source cell agrees with it (`hcapI`).  The common
initial sum of the source board and of the mate board is `hsum_profiles_own`. -/
theorem sourceHeadSums_first_of_caps {n₁ n₂ p w s : ℕ} {f : Lambda} {P₁ : Profile n₁}
    {P₂ : Profile n₂} (St : Setting p w s f P₁ P₂) (hsw : p + w = s) {W : LambdaField⟦X⟧}
    (hW0 : constantCoeff W ≠ 0) (E : EndHeads LambdaField w W)
    (hm : Prof.span P₂ = Prof.span P₁) (hw0 : 0 < Prof.span P₁)
    (hEA1 : E.A 1 = Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
      0 0 (w + 1))
    (hEA2 : E.A (-1) = Operators.blk
      (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries) 0 0 (w + 1))
    (hcapA : InitialCap
      (Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) 0 0 (w + 1))
      (Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) p p (w + 1)))
    (hcapB : InitialCap
      (Operators.blk (projOp (Prof.span P₁) (antiT (Prof.properPaddedInverse P₁)) jtSeries) 0 0
        (w + 1))
      (adj (gram w W)
        (Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) p p
          (w + 1))))
    (hcapI : ∀ (LS : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CS IS : Finset (Fin (s + 1))),
      IsChildBoard St.O₁.mate 0 LS CS IS →
      InitialCap (Operators.blk (projOp s LS jtSeries) 0 0 (w + 1))
        (Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) p p (w + 1)))
    (hcut : ∀ (LS : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CS IS : Finset (Fin (s + 1))),
      IsChildBoard St.O₁.mate 0 LS CS IS → IsCut LS (w + 1) ∧ IsCut LS p ∧
        ∀ i, i ≤ w → coeff i (boardW s LS jtSeries) = coeff i W) :
    St.O₁.a 1 = St.O₂.a 1 →
    ∀ (B₁ : BorderHeads jtSeries (St.O₂.mate.e 0) (Prof.span P₁ + 1) (St.O₁.a 1 - 1) s)
      (hpt : p + w ≤ St.O₁.a 1 - 1) (hps : p + w ≤ s), B₁.L = Prof.properPaddedInverse P₁ →
    (∃ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1))),
      IsChildBoard St.O₁.mate 0 LY CY IY ∧ B₁.Y = antiT LY) →
    ∀ x, rhoRow w W ⬝ᵥ x = 0 → B₁.headSum p w hpt hps *ᵥ x = (E.T 1 + E.T (-1)) *ᵥ x := by
  intro _ B₁ hpt hps hBL ⟨LY, CY, IY, hch, hBY⟩ x hx
  obtain ⟨h0, hl⟩ := ischild_zero_last St.O₁.mate St.O₁.r_pos hch
  obtain ⟨c1, c2, hg⟩ := hcut LY CY IY hch
  have hsum := Strip.hsum_profiles_own P₁ P₂ hm St.hM hw0 0 w
  refine hsrc_first hW0 E B₁ hpt hps hsw hch.1 h0 hl c1 c2 hBY hg
    (Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) 0 0 (w + 1))
    (Operators.blk (projOp (Prof.span P₁) (antiT (Prof.properPaddedInverse P₁)) jtSeries) 0 0
      (w + 1))
    (by rw [hBL]; exact hcapI LY CY IY hch) (by rw [hBL]; exact hcapA) (by rw [hBL]; exact hcapB)
    ?_ x hx
  rw [hEA1, hEA2, ← hsum]

/-- **`SourceHeadSums` from the neutrality of the source.**  The three shapes together: one source
cell board `LS` (all child boards of the source), the caps of the source parent at the head `p` and at
the end window `a`, and the common terminal value of `LS` and of the mate's first cell. -/
theorem sourceHeadSums_of_neutral {n₁ n₂ p w s a : ℕ} {f : Lambda} {P₁ : Profile n₁}
    {P₂ : Profile n₂} (St : Setting p w s f P₁ P₂) (hsw : p + w = s) {W : LambdaField⟦X⟧}
    (hW0 : constantCoeff W ≠ 0) (E : EndHeads LambdaField w W)
    {LS LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hchY : IsChildBoard St.O₂.mate 0 LY CY IY)
    (hLS : ∀ (k : ℕ) (L : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
      (C I : Finset (Fin (s + 1))), k < St.O₁.r → IsChildBoard St.O₁.mate k L C I → L = LS)
    (cS1 : IsCut LS (w + 1)) (cS2 : IsCut LS p)
    (hχ : coeff s (valueV s LS jtSeries) = coeff s (valueV s LY jtSeries))
    (hgramY : ∀ i, i ≤ w → coeff i (boardW s LY jtSeries) = coeff i W)
    (hm : Prof.span P₂ = Prof.span P₁) (hw0 : 0 < Prof.span P₁)
    (hEA1 : E.A 1 = Operators.blk (projOp s LY jtSeries) 0 0 (w + 1))
    (hEA2 : E.A (-1) = Operators.blk (projOp s (antiT LY) jtSeries) 0 0 (w + 1))
    (hEA1' : E.A 1 = Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
      0 0 (w + 1))
    (hEA2' : E.A (-1) = Operators.blk
      (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries) 0 0 (w + 1))
    (hN : InitialCap (Operators.blk (projOp s LS jtSeries) 0 0 (w + 1))
      (Operators.blk (projOp s LS jtSeries) p p (w + 1)))
    (hmwa : a + (w + 1) + p = Prof.span P₁ + 1)
    (c1 : IsCut (Prof.properPaddedInverse P₁) a)
    (c2 : IsCut (Prof.properPaddedInverse P₁) (a + (w + 1)))
    (k1 : IsCut (antiT (Prof.properPaddedInverse P₁)) p)
    (k2 : IsCut (antiT (Prof.properPaddedInverse P₁)) (p + (w + 1)))
    (hgramP : ∀ i, i ≤ w →
      coeff i (boardW (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) = coeff i W)
    (hcapP : InitialCap
      (Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) a a (w + 1))
      (Operators.blk (projOp s LS jtSeries) p p (w + 1)))
    (hcapA : InitialCap
      (Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) 0 0 (w + 1))
      (Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) p p (w + 1)))
    (hcapB : InitialCap
      (Operators.blk (projOp (Prof.span P₁) (antiT (Prof.properPaddedInverse P₁)) jtSeries) 0 0
        (w + 1))
      (adj (gram w W)
        (Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) p p
          (w + 1))))
    (hcapI : InitialCap (Operators.blk (projOp s LS jtSeries) 0 0 (w + 1))
      (Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) p p (w + 1))) :
    SourceHeadSums St W (E.T 1 + E.T (-1)) := by
  obtain ⟨LS0, CS0, IS0, hY0, hC0, hI0⟩ :=
    child_board_sel St.O₁.mate St.hs St.O₁.r_pos St.hd (St.O₁.mate_occ_eq St.O₁.r_pos)
  have hch0 : IsChildBoard St.O₁.mate 0 LS0 CS0 IS0 := ⟨hY0, hC0, hI0⟩
  have hL0 : LS0 = LS := hLS 0 LS0 CS0 IS0 St.O₁.r_pos hch0
  obtain ⟨-, hlS⟩ := ischild_zero_last St.O₁.mate St.O₁.r_pos hch0
  obtain ⟨-, hlY⟩ := ischild_zero_last St.O₂.mate St.O₂.r_pos hchY
  have hYS : IsPaddedInverse (mulMat s jtSeries) LS CS0 IS0 := by rw [← hL0]; exact hY0
  have hgramS : ∀ i, i ≤ w → coeff i (boardW s LS jtSeries) = coeff i W := fun i hi =>
    (cell_gram_common hYS hchY.1 hlS hlY hχ i (by omega)).trans (hgramY i hi)
  refine ⟨?_, sourceHeadSums_interior_of_neutral St hsw hW0 E hchY hLS cS1 cS2 hχ hgramY hEA1 hEA2 hN,
    sourceHeadSums_last_of_neutral St hsw hW0 E hchY hLS cS1 cS2 hχ hgramY hEA1 hEA2 hN hmwa c1 c2
      k1 k2 hgramP hcapP⟩
  refine sourceHeadSums_first_of_caps St hsw hW0 E hm hw0 hEA1' hEA2' hcapA hcapB ?_ ?_
  · intro LS' CS' IS' h
    have := hLS 0 LS' CS' IS' St.O₁.r_pos h
    subst this; exact hcapI
  · intro LS' CS' IS' h
    have := hLS 0 LS' CS' IS' St.O₁.r_pos h
    subst this; exact ⟨cS1, cS2, hgramS⟩

end SkewRestorationClock.Cell
