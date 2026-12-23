/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyGram.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.CopyEnds
import SkewRestorationClock.Strip.WordsCap
import SkewRestorationClock.Strip.WordsDir

/-!
# The cap pair of the strip against the board of the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:tied`) with «The whole cell and the first internal head» (`eq:free-first`).

The caps of the strip `ω ∘ R` (`capIdentification_strip_pair`, `neutralHeadTurn_eq_adj`) are stated
for the Gram matrix of `H Γ`, `Γ = gammaPair (ω ∘ R)`, whereas the end heads of the mate board
(`exists_endHeads_of_board_caps`) use the Gram matrix of `boardW` of the mate.  The Gram matrix
`gram w W` reads the coefficients of `W` through degree `w` only (`gram_congr`), and the two series
agree through degree `w` when the selection of the mate has the first and the last window of the
strip (`LowEnds`, `W_low_eq_of_lowEnds`).

`gram_mate_eq_of_lowEnds`: the identification, conditional on `LowEnds`.
`strip_cap_pair_for_mate`: the cap pair `N`, `Nt`, `I'`, `J` and the initial sum `hsum` that
`exists_endHeads_of_board_caps` consumes, from the strip `ω ∘ R` itself, for a mate board with
`LowEnds` and the span, the Schur function of the strip.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words
  SkewRestorationClock.Strip SkewRestorationClock.Compensation Matrix PowerSeries

/-- `Operators.gram w W` reads the coefficients of `W` through degree `w` only. -/
theorem gram_congr {K : Type*} [Field K] {w : ℕ} {W W' : K⟦X⟧}
    (h : ∀ n ≤ w, coeff n W = coeff n W') : Operators.gram w W = Operators.gram w W' := by
  ext i j
  simp only [Operators.gram, Matrix.of_apply]
  split_ifs with hij
  · exact h _ (by omega)
  · rfl

/-- **The Gram matrix of the mate board is that of the strip**, for a mate selection with the ends
of the strip. -/
theorem gram_mate_eq_of_lowEnds {ω : MarkedInner} {p : ℕ} {m : ℕ}
    {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CH IH : Finset (Fin (m + 1))}
    (hLH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (lH : Fin.last m ∉ IH) (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) {R : Diagram}
    (hR : IsConnectedSkew R) (hw : ω.width ≤ m) (hl : LowEnds CH IH ω p R) :
    Operators.gram ω.width (boardW m LH jtSeries) =
      Operators.gram ω.width (jtSeries * gammaPair (ω.compose R)) := by
  refine gram_congr fun n hn => ?_
  have := W_low_eq_of_lowEnds hLH h0H lH hω hp hf hR hw hl n hn
  rw [← this]
  unfold boardW wOf
  rw [mul_assoc]

/-- **The cap pair of the strip for the end heads of a mate board.**  With `N = B₁⁺` the neutral
head at the first internal head `p` and `Nt` the turned neutral head at `(M - 1) p`, `I'`, `J` the
initial heads at `0`: the hypotheses `hBA`, `cA`, `cB`, `hsum` of `exists_endHeads_of_board_caps`. -/
theorem strip_cap_pair_for_mate {r r' : ℕ} {PF : Profile (r + 1)} (PH : Profile (r' + 1))
    {ω : MarkedInner} {s t p M : ℕ} (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {R : Diagram} (hR : IsConnectedSkew R) (hspR : span R = M)
    (hRrow : ∀ i, 1 ≤ i → i ≤ M → wordY R i = 0) (hM : 2 ≤ M)
    (hPF : PF.cells = ω.compose R) (hspan : Prof.span PF = M * p + ω.width)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF)
    {CH IH : Finset (Fin (Prof.span PF + 1))}
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH)
      CH IH)
    (h0 : (0 : Fin (Prof.span PF + 1)) ∉ CH) (hlast : Fin.last (Prof.span PF) ∉ IH)
    (hl : LowEnds CH IH ω p R) :
    ∃ N Nt I' J : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) LambdaField,
      Nt = adj (Operators.gram ω.width
        (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)) N ∧
      InitialCap I' N ∧ InitialCap J Nt ∧
      Operators.blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) 0 0
          (ω.width + 1) +
        Operators.blk (projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries)
          0 0 (ω.width + 1) = I' + J := by
  have hpos : 0 < M := by omega
  have hw : ω.width ≤ Prof.span PF := by rw [hspan]; omega
  obtain ⟨cJ, cI⟩ := capIdentification_strip_pair hω hp hf hph hR hR hspR hRrow
    (a := 1) (k := M - 1) (by omega) (by omega) (by omega)
  have hadj := neutralHeadTurn_eq_adj hω hp hf hR hspR hRrow (a := 1) (k := M - 1) (by omega)
    (by omega) (by omega)
  refine ⟨neutralHead ω R p 1, neutralHeadTurn ω R p (M - 1), neutralHead ω R p 0,
    neutralHeadTurn ω R p 0, ?_, cI.1, cJ, ?_⟩
  · rw [gram_mate_eq_of_lowEnds hH h0 hlast hω hp hf hR hw hl]
    exact hadj
  · have hcp : cellProfile (ω.compose R) = ⟨r + 1, PF⟩ := by
      rw [← hPF]; exact cellProfile_cells PF
    rw [neutralHead_zero, neutralHeadTurn_zero]
    rw [hcp]
    exact (Compensation.hsum_of_profiles' PF PH hm hS
      (by have := Nat.mul_pos hpos (by omega : 0 < p); omega) 0 (ω.width + 1)).symm

end SkewRestorationClock.Cell
