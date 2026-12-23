/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsHalfTurn.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Domino.RotateStrip
import SkewRestorationClock.Operators.HeadsPairAlgebra
import SkewRestorationClock.Operators.SpanHeadChart
import SkewRestorationClock.Operators.StarDuality

/-!
# The half-turn mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `eq:head-split`): the reference `A` of the mate against the source heads.

For a profile `P` the proper board of the half-turn `P.rotate` is the turn of the proper board of
`P`
(`properPaddedInverse_rotate`; same selections as in `unitU_rotate`).  Hence for the mate
`PH = PF.rotate` the plus block of the mate at every window is the minus block of the source and the
minus block of the mate is the plus block of the source (`halfturn_blocks`).

`hF_halfturn`: let `S` be a `HeadSplit` whose plus block at `s₀` is the source minus block `F^-`
(the half-turn mate), whose reference is `A = B_{s₀}^+ - c E_0`, and let the source blocks be
`F^± ` with `F^+ = (F^-)^*` (the source star duality at stationary windows, `source_star_of_stat`).
Then `{F^+, F^-} = {A^* + c E_0, A + c E_0}`: the hypothesis `hF` of `transverse_of_source` with
`α = β = c`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

theorem cast_eq_symm {a b : ℕ} (h : a = b) {X : Matrix (Fin (a + 1)) (Fin (a + 1)) LambdaField}
    {Y : Matrix (Fin (b + 1)) (Fin (b + 1)) LambdaField} (e : h ▸ X = Y) : h.symm ▸ Y = X := by
  subst h; simpa using e.symm

/-- **The proper board of the half-turn is the turn of the proper board.** -/
theorem properPaddedInverse_rotate {n : ℕ} (P : Profile n) :
    (SkewRestorationClock.Domino.span_rotate_eq P) ▸ Prof.properPaddedInverse P.rotate =
      antiT (Prof.properPaddedInverse P) := by
  open SkewRestorationClock.Domino in
  have hm : Prof.span P = Prof.span P.rotate := (span_rotate_eq P).symm
  have hA := (Prof.isPaddedInverse_properPaddedInverse P).antiT
  rw [antiT_mulMat] at hA
  have hR := Prof.isPaddedInverse_properPaddedInverse P.rotate
  have hspan : (Prof.span P : ℕ) = (P.xi 0).toNat := rfl
  have key : ∀ (m' : ℕ) (h : Prof.span P = m')
      (L' : Matrix (Fin (m' + 1)) (Fin (m' + 1)) LambdaField) (C' I' : Finset (Fin (m' + 1))),
      IsPaddedInverse (mulMat m' jtSeries) L' C' I' →
      (∀ k : Fin (Prof.span P + 1), k ∈ (Finset.univ.image (Prof.properRow P)).map
          Fin.revPerm.toEmbedding ↔ (⟨k, by omega⟩ : Fin (m' + 1)) ∈ C') →
      (∀ k : Fin (Prof.span P + 1), k ∈ (Finset.univ.image (Prof.properCol P)).map
          Fin.revPerm.toEmbedding ↔ (⟨k, by omega⟩ : Fin (m' + 1)) ∈ I') →
      L' = h ▸ antiT (Prof.properPaddedInverse P) := by
    intro m' h L' C' I' hL' hC hI
    subst h
    have hC' : (Finset.univ.image (Prof.properRow P)).map Fin.revPerm.toEmbedding = C' :=
      Finset.ext fun k => hC k
    have hI' : (Finset.univ.image (Prof.properCol P)).map Fin.revPerm.toEmbedding = I' :=
      Finset.ext fun k => hI k
    rw [hC', hI'] at hA
    exact (hA.unique hL').symm
  have hmain := key (Prof.span P.rotate) hm (Prof.properPaddedInverse P.rotate) _ _ hR ?_ ?_
  · exact cast_eq_symm hm (by rw [← hmain])
  · intro k
    rw [Finset.mem_map_equiv]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have hk := k.2
    constructor
    · rintro ⟨i, hi⟩
      have hv : (P.xi i.succ).toNat = Prof.span P - k := by
        have := congrArg Fin.val hi; rw [val_revPerm_symm] at this; exact this
      obtain ⟨j, hj⟩ := (col_rotate_iff P k).mpr ⟨i, by omega⟩
      exact ⟨j, Fin.ext hj⟩
    · rintro ⟨j, hj⟩
      have hv : (P.rotate.zeta j.castSucc).toNat = k := congrArg Fin.val hj
      obtain ⟨i, hi⟩ := (col_rotate_iff P k).mp ⟨j, hv⟩
      exact ⟨i, Fin.ext (by rw [val_revPerm_symm]; show (P.xi i.succ).toNat = _; omega)⟩
  · intro k
    rw [Finset.mem_map_equiv]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have hk := k.2
    constructor
    · rintro ⟨j, hj⟩
      have hv : (P.zeta j.castSucc).toNat = Prof.span P - k := by
        have := congrArg Fin.val hj; rw [val_revPerm_symm] at this; exact this
      obtain ⟨i, hi⟩ := (row_rotate_iff P k).mpr ⟨j, by omega⟩
      exact ⟨i, Fin.ext hi⟩
    · rintro ⟨i, hi⟩
      have hv : (P.rotate.xi i.succ).toNat = k := congrArg Fin.val hi
      obtain ⟨j, hj⟩ := (row_rotate_iff P k).mp ⟨i, hv⟩
      exact ⟨j, Fin.ext (by rw [val_revPerm_symm]; show (P.zeta j.castSucc).toNat = _; omega)⟩

/-- The plus block of the half-turn mate is the minus block of the source. -/
theorem halfturn_plus {n : ℕ} (P : Profile n) (a w : ℕ) :
    blk (projOp (Prof.span P) ((SkewRestorationClock.Domino.span_rotate_eq P) ▸
        Prof.properPaddedInverse P.rotate) jtSeries) a a (w + 1) =
      blk (projOp (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) a a (w + 1) := by
  rw [properPaddedInverse_rotate]

/-- The minus block of the half-turn mate is the plus block of the source. -/
theorem halfturn_minus {n : ℕ} (P : Profile n) (a w : ℕ) :
    blk (projOp (Prof.span P) (antiT ((SkewRestorationClock.Domino.span_rotate_eq P) ▸
        Prof.properPaddedInverse P.rotate)) jtSeries) a a (w + 1) =
      blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) a a (w + 1) := by
  rw [properPaddedInverse_rotate, antiT_antiT]

section Alg

variable {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧} {M : ℕ}

/-- **`hF` for the half-turn mate, algebra.**  If the plus block of the mate at `s₀` is the source
block `F^-`, the reference is `A = B_{s₀}^+ - c E_0`, and `F^+ = (F^-)^*`, then
`F^+ = A^* + c E_0` and `F^- = A + c E_0`. -/
theorem hF_halfturn_alg (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M) (Fp Fm : Matrix (Fin (w +
    1)) (Fin (w + 1)) K)
    (c : K) (s₀ : ℕ) (hBp : S.Bp s₀ = Fm) (hA : S.A = S.Bp s₀ - c • E0 w W)
    (hstar : Fp = adj (gram w W) Fm) :
    (Fp = S.B + c • E0 w W ∧ Fm = S.A + c • E0 w W) := by
  have hB : S.B = adj (gram w W) S.A := rfl
  refine ⟨?_, ?_⟩
  · rw [hB, hA, hBp, adj_sub, adj_smul, adj_E0 hW, hstar]; abel
  · rw [hA, hBp]; abel

end Alg

/-- **`hF` for the half-turn mate.**  `PH = PF.rotate`, `S` a `HeadSplit` for the gram weight
`W = H U U'` of the source board with `S.Bp s₀` the plus block of the mate at `s₀` and reference
`A = S.Bp s₀ - c E_0`.  With the source blocks `F^+ = P^+` at the window `(M - s₀) p` and `F^- =
P^-`
at `s₀ p` one has `F^+ = A^* + c E_0` and `F^- = A + c E_0`: the second alternative of `hF`
in `transverse_of_source` with `α = β = c`.  (`F^±` are the stationary source blocks when the source
is stationary; the identification of `F^±` at the other internal windows is not used here.) -/
theorem hF_halfturn {r : ℕ} (PF : Profile (r + 1)) {M p w : ℕ} (hp : 1 ≤ p)
    (hspan : Prof.span PF = M * p + w)
    (h1 : ∀ j, j < M → heightB PF.cells (j * p + w) = 1)
    (h2 : ∀ j, j < M → heightB PF.cells ((j + 1) * p - 1) = 1)
    (hW : constantCoeff (jtSeries * unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries *
      unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) ≠ 0)
    (S : HeadSplit w (jtSeries * unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries *
      unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) M)
    {s₀ : ℕ} (hs1 : 1 ≤ s₀) (hs2 : s₀ < M) (c : LambdaField)
    (hBp : S.Bp s₀ = blk (projOp (Prof.span PF) ((SkewRestorationClock.Domino.span_rotate_eq PF) ▸
        Prof.properPaddedInverse PF.rotate) jtSeries) (s₀ * p) (s₀ * p) (w + 1))
    (hA : S.A = S.Bp s₀ - c • E0 w (jtSeries * unitU (Prof.span PF) (Prof.properPaddedInverse PF)
      jtSeries * unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries)) :
    blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) ((M - s₀) * p)
        ((M - s₀) * p) (w + 1) = S.B + c • E0 w (jtSeries * unitU (Prof.span PF)
          (Prof.properPaddedInverse PF) jtSeries * unitU (Prof.span PF)
            (antiT (Prof.properPaddedInverse PF)) jtSeries) ∧
    blk (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) (s₀ * p) (s₀ * p)
        (w + 1) = S.A + c • E0 w (jtSeries * unitU (Prof.span PF) (Prof.properPaddedInverse PF)
          jtSeries * unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) := by
  have hF := Prof.isPaddedInverse_properPaddedInverse PF
  obtain ⟨hF2, h0F2, -⟩ := board_antiT hF (Prof.properPadded_zero_notMem PF)
    (Prof.properPadded_last_notMem PF)
  have hU : constantCoeff (unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hF.row_eq_zero 0 (Prof.properPadded_zero_notMem PF))]
    exact one_ne_zero
  have hU' : constantCoeff (unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) ≠ 0
    := by
    rw [constantCoeff_unitU _ _ (hF2.row_eq_zero 0 h0F2)]; exact one_ne_zero
  have hmwa : (M - s₀) * p + (w + 1) + s₀ * p = Prof.span PF + 1 := by
    have : (M - s₀) * p + s₀ * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
    omega
  obtain ⟨c1, c2, -, -⟩ := head_cuts_source PF hp hspan h1 h2 (i := M - s₀) (by omega)
  obtain ⟨-, -, k1, k2⟩ := head_cuts_source PF hp hspan h1 h2 (i := s₀) hs2
  have e2 : (M - s₀) * p + w + 1 = (M - s₀) * p + (w + 1) := by omega
  have e3 : s₀ * p + w + 1 = s₀ * p + (w + 1) := by omega
  rw [e2] at c2
  rw [e3] at k2
  have hst := blk_projOp_antiT_adj (w := w) hmwa (L := Prof.properPaddedInverse PF) c1 c2 k1 k2 hU
    hU'
  have hBp' := hBp.trans (halfturn_plus PF (s₀ * p) w)
  have hGu := isUnit_det_gram (w := w) hW
  have hsym := gram_symm (w := w) (jtSeries * unitU (Prof.span PF) (Prof.properPaddedInverse PF)
    jtSeries *
    unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries)
  have hstar : blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) ((M - s₀) * p)
        ((M - s₀) * p) (w + 1) = adj (gram w (jtSeries * unitU (Prof.span PF)
          (Prof.properPaddedInverse PF) jtSeries * unitU (Prof.span PF)
            (antiT (Prof.properPaddedInverse PF)) jtSeries))
        (blk (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) (s₀ * p)
          (s₀ * p) (w + 1)) := by
    rw [hst, adj_adj hGu hsym]
  exact hF_halfturn_alg hW S _ _ c s₀ hBp' hA hstar

/-- **Candidate statement (not asserted): every connected mate of a two-slot chart with `M ≥ 3` is
the
source or its half-turn, up to translation.**  True in every mate tested (exact census, `N ≤ 13`)
with `M ≥ 3`; false at `M = 2`, `p = 4`, `w = 3` (16 other mates).  It would give the label swap
`A_H^+ = A_F^-` of the initial blocks and, with `hF_halfturn`, `hF` of `transverse_of_source`. -/
def MateIsSourceOrHalfTurn : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
    3 ≤ span χ.D → (diagramVariesSet F p).card ≤ 2 →
    ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F →
      ∃ v : ℤ × ℤ, H = translate v F ∨ H = translate v (SkewGluing.rotate F)

end SkewRestorationClock.Operators
