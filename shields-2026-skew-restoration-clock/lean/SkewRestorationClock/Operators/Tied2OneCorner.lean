/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2TwoSig

/-!
# The corner of a span-one signature

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`).  A read with an initial signature of span `1` (a cut at `a + 2` and a nonzero
entry `(a, a + 1)`) has the window block `B = blk L a a 2` with local columns `{0}` and rows `{1}`: the
local identities of a padded inverse give `B_{01} j_1 = 1`, where `j_1` is the coefficient of `z` in
`jtSeries`.  So the corner of every span-one signature is `j_1⁻¹`, and two span-one signatures have equal
corners (`readSig_one_corner_eq`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

theorem readSig_one_corner {m a : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (hw : a + (1 + 1) ≤ m + 1) (hc1 : IsCut L a) (hc2 : IsCut L (a + (1 + 1)))
    (h : blk L a a (1 + 1) 0 (Fin.last 1) ≠ 0) :
    blk L a a (1 + 1) 0 (Fin.last 1) * PowerSeries.coeff 1 jtSeries = 1 := by
  classical
  have hB := isPaddedInverse_blk hL hw hc1 hc2
  set B := blk L a a (1 + 1) with hBdef
  set Cl := Finset.univ.filter fun j => winEmb a 1 hw j ∈ C with hCl
  set Il := Finset.univ.filter fun j => winEmb a 1 hw j ∈ I with hIl
  have hC0 : (0 : Fin 2) ∈ Cl := by
    by_contra hn
    exact h (hB.row_eq_zero 0 hn _)
  have hI1 : (1 : Fin 2) ∈ Il := by
    by_contra hn
    exact h (hB.col_eq_zero 0 1 hn)
  have hleft : ∀ c ∈ Cl, ∀ c' ∈ Cl, B c 0 * mulMat 1 jtSeries 0 c' + B c 1 * mulMat 1 jtSeries 1 c' =
      if c = c' then 1 else 0 := by
    intro c hc c' hc'
    have e := hB.left c hc c' hc'
    rw [← hB.mul_apply_left, Matrix.mul_apply, Fin.sum_univ_two] at e
    exact e
  have hright : ∀ i ∈ Il, ∀ i' ∈ Il, mulMat 1 jtSeries i 0 * B 0 i' + mulMat 1 jtSeries i 1 * B 1 i' =
      if i = i' then 1 else 0 := by
    intro i hi i' hi'
    have e := hB.right i hi i' hi'
    rw [← hB.mul_apply_right, Matrix.mul_apply, Fin.sum_univ_two] at e
    exact e
  have h1C : (1 : Fin 2) ∉ Cl := by
    intro h1
    have e := hleft 0 hC0 1 h1
    simp [mulMat, jt_coeff_zero] at e
    exact h e
  have h0I : (0 : Fin 2) ∉ Il := by
    intro h0
    have e := hright 0 h0 1 hI1
    have hB1 : B 1 1 = 0 := hB.row_eq_zero 1 h1C 1
    simp [mulMat, jt_coeff_zero, hB1] at e
    exact h e
  have hB00 : B 0 0 = 0 := hB.col_eq_zero 0 0 h0I
  have e := hleft 0 hC0 0 hC0
  simp [mulMat, jt_coeff_zero, hB00] at e
  exact e

/-- **Two span-one signatures have equal corners.** -/
theorem readSig_one_corner_eq {m a m' a' : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    {L' : Matrix (Fin (m' + 1)) (Fin (m' + 1)) LambdaField} {C' I' : Finset (Fin (m' + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (hw : a + (1 + 1) ≤ m + 1)
    (hc1 : IsCut L a) (hs : ReadSig L a 1)
    (hL' : IsPaddedInverse (mulMat m' jtSeries) L' C' I') (hw' : a' + (1 + 1) ≤ m' + 1)
    (hc1' : IsCut L' a') (hs' : ReadSig L' a' 1) :
    blk L a a (1 + 1) 0 (Fin.last 1) = blk L' a' a' (1 + 1) 0 (Fin.last 1) := by
  have e1 := readSig_one_corner hL hw hc1 hs.1 hs.2
  have e2 := readSig_one_corner hL' hw' hc1' hs'.1 hs'.2
  calc blk L a a (1 + 1) 0 (Fin.last 1)
      = blk L a a (1 + 1) 0 (Fin.last 1) * (blk L' a' a' (1 + 1) 0 (Fin.last 1) *
          PowerSeries.coeff 1 jtSeries) := by rw [e2, mul_one]
    _ = (blk L a a (1 + 1) 0 (Fin.last 1) * PowerSeries.coeff 1 jtSeries) *
          blk L' a' a' (1 + 1) 0 (Fin.last 1) := by ring
    _ = blk L' a' a' (1 + 1) 0 (Fin.last 1) := by rw [e1, one_mul]

end SkewRestorationClock.Operators
