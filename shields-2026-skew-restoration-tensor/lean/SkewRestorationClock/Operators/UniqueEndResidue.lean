/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/UniqueEndResidue.lean (adjoint of the principal block: blk_projOp_antiT_adj for the source-end action)
import SkewRestorationClock.Ribbon.BoardExtreme
import SkewRestorationClock.Operators.PoleRegular
import SkewRestorationClock.Operators.PoleForeignRegular
import SkewRestorationClock.Operators.UniqueEndEdge

/-!
# The `d`-diagonal of a board at the pole of a color

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): "At the selected monic the residue of this bare diagonal is the
change of indicators: a larger whole is regular there and a smaller one cannot contribute."

For the padded inverse `L` of `M_H` with an order-paired weak selected square `e`, and the pole
coordinate `T` of an irreducible linear form `s` of span `b` (the determinant of a positive block):
the entry `L[x, x + b]` has the expansion `T⁻¹ + g` when a positive block of the color of `s` opens
at `x` (`ColorStart e s x`), and is a power series otherwise (`upper_diag_expansion`).  A nonzero
upper entry lies in one block (`L_upper_same_comp`); in a block of the color it has reach at most
`b`, with equality only at the extreme entry (`ext_entry_expansion`); in a block of another color
the entries are quotients of polynomials by a determinant of nonzero value at the pole
(`block_entry_regular`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries MvPolynomial Matrix HahnSeries

variable {m : ℕ} {C I : Finset (Fin (m + 1))}

/-- A positive block of the color `s` opens at the column `x`. -/
def ColorStart (e : C ≃ I) (s : Lambda) (x : ℕ) : Prop :=
  ∃ (k : ℕ) (P : PosBlock e k), Associated s (bdet e k) ∧ (((P.openC : C) : Fin (m + 1)) : ℕ) = x

theorem map_inv_entry {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n Lambda) (i j : n) :
    ((A.map (algebraMap Lambda LambdaField))⁻¹ i j) =
      algebraMap Lambda LambdaField (A.adjugate i j) / algebraMap Lambda LambdaField A.det := by
  have hd : (A.map (algebraMap Lambda LambdaField)).det = algebraMap Lambda LambdaField A.det := by
    have := RingHom.map_det (algebraMap Lambda LambdaField) A
    rw [RingHom.mapMatrix_apply] at this
    exact this.symm
  have hadj : (A.map (algebraMap Lambda LambdaField)).adjugate =
      (A.adjugate).map (algebraMap Lambda LambdaField) := by
    have := RingHom.map_adjugate (algebraMap Lambda LambdaField) A
    rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at this
    exact this.symm
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, hd, hadj,
    Matrix.map_apply, div_eq_inv_mul]

/-- **The entries of a block of another color are regular at the pole.** -/
theorem block_entry_regular {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {b : ℕ+} {s a₀ R₀ : Lambda}
    (hs : LinForm b s a₀ R₀) (hirr : Irreducible s) (ι : LambdaField →+* LaurentSeries KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom b (expPoint a₀ R₀) p)
    {k : ℕ} (P : PosBlock e k) (hna : ¬ Associated s (bdet e k)) (t t' : Fin (P.n + 1)) :
    Regular (ι (L (P.φ t).1 (e (P.φ t').1))) := by
  classical
  have hcut : ∀ c c' : C, compIdx e c < compIdx e c' →
      ((e c : Fin (m + 1)) : ℕ) < (c' : Fin (m + 1)) := sorted_cut
  have hinv : (Matrix.of fun i j : Fin (P.n + 1) => L (P.φ i).1 (e (P.φ j).1)) *
      (Matrix.of fun i j : Fin (P.n + 1) => mulMat m jtSeries (e (P.φ i).1) (P.φ j).1) = 1 :=
    fiber_inv_mul hL e (compIdx e) hcut k (P.n + 1) P.φ.toEquiv
  have hmat : (Matrix.of fun i j : Fin (P.n + 1) =>
      mulMat m jtSeries (e (P.φ i).1) (P.φ j).1) =
      (jtInc P.rows P.cols).map (algebraMap Lambda LambdaField) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.map_apply, mulMat_apply, jtSeries, coeff_mk, jtInc,
      PosBlock.rows, PosBlock.cols]
    split_ifs with h
    · rw [Nat.cast_sub h]
    · rw [hh_of_neg (by push_cast; omega), map_zero]
  rw [hmat] at hinv
  have hLinv := Matrix.inv_eq_left_inv hinv
  have hent : L (P.φ t).1 (e (P.φ t').1) = algebraMap Lambda LambdaField
      ((jtInc P.rows P.cols).adjugate t t') /
      algebraMap Lambda LambdaField (jtInc P.rows P.cols).det := by
    rw [← map_inv_entry, hLinv]
    rfl
  have hdet : (jtInc P.rows P.cols).det = bdet e k := P.bdet_eq.symm
  obtain ⟨g, hg, hg0, hgeq⟩ := bdet_pole he hweak hs hirr ι hι k ⟨(P.φ 0).1, (P.φ 0).2⟩
  rw [if_neg hna] at hgeq
  rw [hent, map_div₀, hdet, hgeq, hι]
  simp only [Nat.cast_zero, HahnSeries.single_zero_one, one_mul]
  exact regular_div_of_ne_zero (regular_of_expand _ _ _) hg hg0

open Classical in
/-- **The `b`-diagonal of the padded inverse at the pole of a color.**  For `y = x + b`, where `b` is
the span of `s`, the entry `L[x, y]` is `T⁻¹ + (a power series)` when a positive block of the color
of `s` opens at `x`, and a power series otherwise. -/
theorem upper_diag_expansion {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {b : ℕ+} {s a₀ R₀ : Lambda}
    (hs : LinForm b s a₀ R₀) (hirr : Irreducible s) (ι : LambdaField →+* LaurentSeries KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom b (expPoint a₀ R₀) p)
    (x y : Fin (m + 1)) (hxy : (y : ℕ) = (x : ℕ) + b) :
    SimplePole (ι (L x y)) (if ColorStart e s (x : ℕ) then 1 else 0) := by
  classical
  by_cases hcs : ColorStart e s (x : ℕ)
  · rw [if_pos hcs]
    obtain ⟨k, P, hass, hx⟩ := hcs
    obtain ⟨R, hlin⟩ := P.linForm he
    have hb : b = P.span he := assoc_top_eq hs hlin hass
    have hspan := P.span_eq he
    rw [← hb] at hspan
    simp only [PosBlock.rows, PosBlock.cols] at hspan
    have hx' : x = ((P.openC : C) : Fin (m + 1)) := Fin.ext hx.symm
    have hy' : y = ((e P.closeC : I) : Fin (m + 1)) := by
      apply Fin.ext
      simp only [PosBlock.openC] at hx
      simp only [PosBlock.closeC]
      omega
    have h1 := ext_entry_expansion he hL hs ι hι P hass
    refine ⟨0, ⟨0, by simp⟩, ?_⟩
    rw [hx', hy', h1]
    simp
  · rw [if_neg hcs]
    suffices hreg : Regular (ι (L x y)) from ⟨ι (L x y), hreg, by simp⟩
    by_cases hz : L x y = 0
    · rw [hz, map_zero]; exact ⟨0, by simp⟩
    have hxC : x ∈ C := by
      by_contra h; exact hz (hL.row_eq_zero x h y)
    have hyI : y ∈ I := by
      by_contra h; exact hz (hL.col_eq_zero x y h)
    obtain ⟨c', hc'⟩ := e.surjective ⟨y, hyI⟩
    have hcut : ∀ c c' : C, compIdx e c < compIdx e c' →
        ((e c : Fin (m + 1)) : ℕ) < (c' : Fin (m + 1)) := sorted_cut
    have hec : ((e c' : I) : Fin (m + 1)) = y := by rw [hc']
    set cx : C := ⟨x, hxC⟩ with hcx
    have hb0 : (0 : ℕ) < b := b.pos
    have hlt : ((cx : Fin (m + 1)) : ℕ) < ((e c' : Fin (m + 1)) : ℕ) := by
      rw [hec]; simp only [hcx]; omega
    have hne : L (cx : Fin (m + 1)) (e c' : Fin (m + 1)) ≠ 0 := by
      rw [hec]; exact hz
    have hcomp := L_upper_same_comp hL e (compIdx e) hcut cx c' hlt hne
    rcases block_cases e he hweak (compIdx e cx) ⟨cx, rfl⟩ with ⟨c₀, hc₀, hone, hee⟩ | ⟨⟨P⟩⟩
    · exfalso
      have h1 : cx = c₀ := hone cx rfl
      have h2 : c' = c₀ := hone c' hcomp.symm
      have : ((e c' : Fin (m + 1)) : ℕ) = ((c' : C) : Fin (m + 1)) := by rw [h2]; exact hee
      rw [hec] at this
      have h3 : ((cx : C) : Fin (m + 1)) = ((c' : C) : Fin (m + 1)) := by rw [h1, h2]
      have : (y : ℕ) = x := by
        have h4 := congrArg Fin.val h3
        simp only [hcx] at h4
        omega
      omega
    · obtain ⟨t, ht⟩ := P.φ.surjective ⟨cx, rfl⟩
      obtain ⟨t', ht'⟩ := P.φ.surjective ⟨c', hcomp.symm⟩
      have e1 : (P.φ t).1 = cx := congrArg Subtype.val ht
      have e2 : (P.φ t').1 = c' := congrArg Subtype.val ht'
      by_cases hass : Associated s (bdet e (compIdx e cx))
      · exfalso
        apply hcs
        obtain ⟨R, hlin⟩ := P.linForm he
        have hb : b = P.span he := assoc_top_eq hs hlin hass
        have hspan := P.span_eq he
        rw [← hb] at hspan
        simp only [PosBlock.rows, PosBlock.cols] at hspan
        have m1 := (P.cols_strictMono).monotone (Fin.zero_le t)
        have m2 := (P.rows_strictMono he).monotone (Fin.le_last t')
        simp only [PosBlock.rows, PosBlock.cols, e1, e2] at m1 m2
        have hxe : (x : ℕ) = ((P.φ 0).1 : C).1.val := by
          simp only [hcx] at m1
          rw [hec] at m2
          omega
        exact ⟨_, P, hass, hxe.symm⟩
      · have := block_entry_regular he hweak hL hs hirr ι hι P hass t t'
        rw [e1, e2, hec] at this
        exact this

end SkewRestorationClock.Operators
