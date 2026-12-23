/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionStripFree.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.CopyLetterFree
import SkewRestorationClock.Cell.CopyCuts
import SkewRestorationClock.Grid.BorderBlocks
import SkewRestorationClock.Operators.TiedMateCuts
import SkewRestorationClock.Strip.WordsLowP
import SkewRestorationClock.Strip.WordsWindows
import SkewRestorationClock.Compensation.Comp2StripConcrete

/-!
# The head blocks and the Gram series of a strip are free of the pole letter

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, proof): "The free block, the neutral block and the test basis use only letters
through `w < S`."

For a strip board `ω ∘ R` (the proper board of the composite of a legal inner `ω` of period `p` and
a connected row outer `R` with `wordY R i = 0`), every window `a p` with `1 ≤ a < span R` has the
two cuts of `strip_cuts`, hence a balanced cut at `a p`.  With `w < p` and `a p ≤ S`:

* `neutralHead_letterFree`: the entries of `neutralHead ω R p a` are free of `h_S`;
* `rho_ratio_strip_letterFree`: the Gram series `J Γ` of the strip has coefficients through `w`
  free of `h_S` (`lowCoeffs_jtGamma_strip`), so the ratios `ρ_j / ρ_w` of its `ρ` are;
* `bal_of_isCut_padded`: a cut of a padded inverse is balanced for its flags;
* `castMat_letterFree`: a cast keeps entries free of `h_S`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Words SkewRestorationClock.Compensation
  SkewRestorationClock.Ribbon SkewRestorationClock.Cell PowerSeries Matrix

/-- **A cut of a padded inverse is balanced for its flags.** -/
theorem bal_of_isCut_padded {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {q : ℕ}
    (hc : IsCut L q) : Bal (valSet I) (valSet C) q := by
  unfold Bal
  rw [← valSet_filter_lt, ← valSet_filter_lt, card_valSet, card_valSet]
  exact card_lt_eq_of_isCut hL hc

/-- A cast of a matrix keeps its entries. -/
theorem castMat_letterFree {S : ℕ+} {n n' : ℕ} (h : n = n')
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) LambdaField} (hM : ∀ i j, LetterFree S (M i j))
    (i j : Fin (n' + 1)) : LetterFree S (castMat h M i j) := by
  simp only [castMat, Matrix.submatrix_apply]
  exact hM _ _

variable {ω : MarkedInner} {p : ℕ}

/-- **The neutral head of a strip is free of the pole letter** for `a p ≤ S`. -/
theorem neutralHead_letterFree {S : ℕ+} (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {R : Diagram} (hR : IsConnectedSkew R) {N : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {a : ℕ} (ha1 : 1 ≤ a) (haN : a < N)
    (hS : a * p ≤ (S : ℕ)) (i j : Fin (ω.width + 1)) :
    LetterFree S (neutralHead ω R p a i j) := by
  obtain ⟨hL, h0, -⟩ := bdL_facts (ω.compose R)
  have hsp := strip_span hω hp hR
  rw [hspR] at hsp
  have hw := width_lt_of_legal hω hp
  have hp0 : 0 < p := by omega
  have hap : p ≤ a * p := Nat.le_mul_of_pos_left p ha1
  obtain ⟨c1, c2⟩ := strip_cuts hω hp hf hR hspR hRrow ha1 haN
  have hbal := bal_of_isCut_padded hL c1
  have hNa : (a + 1) * p ≤ N * p := Nat.mul_le_mul_right p haN
  have hmul : (a + 1) * p = a * p + p := by ring
  unfold neutralHead
  exact blk_projOp_letterFree (S := S) (a := a * p) (w := ω.width) (p := a * p)
    (by omega) hS hL h0 (by omega) (by omega) hbal (by omega) c1 c2 i j

/-- **The coefficients through `w` of the unit of the proper board of a strip are free of `h_S`**,
for `p ≤ S`. -/
theorem lowCoeffs_diagU_strip {S : ℕ+} (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {R : Diagram} (hR : IsConnectedSkew R) (hS : p ≤ (S : ℕ)) :
    LowCoeffs S ω.width (diagU (ω.compose R)) := by
  obtain ⟨hL, h0, -⟩ := bdL_facts (ω.compose R)
  have hsp := strip_span hω hp hR
  have hw := width_lt_of_legal hω hp
  have hpos := Words.span_pos hR
  have hp0 : 0 < p := by omega
  have hSp : p ≤ span R * p := Nat.le_mul_of_pos_left p hpos
  have c := isCut_p_first hω hp hf hR
  have e : 0 + (p - 1 + 1) = p := by omega
  rw [e] at c
  exact lowCoeffs_unitU_of_bal hL h0 hp0 (by omega) (bal_of_isCut_padded hL c) hS hw

/-- **The coefficients through `w` of the unit of the turned board of a strip are free of
`h_S`**, for `p ≤ S`. -/
theorem lowCoeffs_turned_strip {S : ℕ+} (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {R : Diagram} (hR : IsConnectedSkew R) (hS : p ≤ (S : ℕ)) :
    LowCoeffs S ω.width (unitU (Prof.span (cellProfile (ω.compose R)).2)
      (antiT (bdL (ω.compose R))) jtSeries) := by
  obtain ⟨hL, h0, hlast⟩ := bdL_facts (ω.compose R)
  have hsp := strip_span hω hp hR
  have hw := width_lt_of_legal hω hp
  have hpos := Words.span_pos hR
  have hp0 : 0 < p := by omega
  have hSp : p ≤ span R * p := Nat.le_mul_of_pos_left p hpos
  have hLT := isPaddedInverse_antiT (H := jtSeries) hL
  have h0T : (0 : Fin (Prof.span (cellProfile (ω.compose R)).2 + 1)) ∉
      (Finset.univ.image (Prof.properRow (cellProfile (ω.compose R)).2)).map
        Fin.revPerm.toEmbedding := by
    intro h
    rw [Cell.mem_map_rev, Fin.rev_zero] at h
    exact hlast h
  have c : IsCut (antiT (bdL (ω.compose R))) p := by
    refine Cell.isCut_antiT_of _ ?_
    have e : Prof.span (cellProfile (ω.compose R)).2 + 1 - p = (span R - 1) * p + ω.width + 1 := by
      have : span R * p = (span R - 1) * p + p := by
        conv_lhs => rw [show span R = (span R - 1) + 1 by omega]
        ring
      omega
    rw [e]
    exact isCut_head_pen hω hp hf hR
  exact lowCoeffs_unitU_of_bal hLT h0T hp0 (by omega) (bal_of_isCut_padded hLT c) hS hw

/-- **The Gram series `J Γ` of a strip has coefficients through `w` free of `h_S`**, for `p ≤ S`. -/
theorem lowCoeffs_jtGamma_strip {S : ℕ+} (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {R : Diagram} (hR : IsConnectedSkew R) (hS : p ≤ (S : ℕ)) :
    LowCoeffs S ω.width (jtSeries * gammaPair (ω.compose R)) := by
  have hw := width_lt_of_legal hω hp
  exact LowCoeffs.mul (lowCoeffs_jt (by omega))
    (LowCoeffs.mul (lowCoeffs_turned_strip hω hp hf hR hS) (lowCoeffs_diagU_strip hω hp hf hR hS))

/-- **The ratios `ρ_j / ρ_w` of a series that agrees through `w` with `J Γ` of a strip are free of
`h_S`.** -/
theorem rho_ratio_strip_letterFree {S : ℕ+} (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {R : Diagram} (hR : IsConnectedSkew R) (hS : p ≤ (S : ℕ)) {W : LambdaField⟦X⟧}
    (hW : ∀ n ≤ ω.width, coeff n W = coeff n (jtSeries * gammaPair (ω.compose R)))
    (j : Fin (ω.width + 1)) :
    LetterFree S (rhoRow ω.width W j / rhoRow ω.width W (Fin.last ω.width)) :=
  letterFree_rho_ratio (fun n hn => by
    rw [hW n hn]; exact lowCoeffs_jtGamma_strip hω hp hf hR hS n hn) j

end SkewRestorationClock.Grid
