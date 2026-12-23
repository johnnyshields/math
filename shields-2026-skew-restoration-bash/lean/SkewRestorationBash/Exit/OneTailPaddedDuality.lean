/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryBalancedTurn
import SkewRestorationBash.OrdinaryBalancedProjection

/-!
# Window duality of the padded whole caps

The whole proper cap of a profile and that of its half-turn, both on the padded ambient interval
\(0,\dots,n+1\), have reflected flag lists under \(i\mapsto n+1-i\).  Every window of the one
reading therefore turns into the mirrored window of the other, with the product of the two own
gauges.  The reflected windows satisfy \(a+b+w=n+1\); this is the convention in which the
reflection is a permutation of the ambient seats.

Use this file for the padded whole caps `paddedWholeCoframeCap`.  For windows of a `NoTailRead`
at a grid pin, with the cut and link data of `link_window_data'`, use `window_turn_duality` of
`RibbonOrdinaryAsymTurnDuality`.
-/

namespace SkewRestorationBash

open scoped Matrix
open SkewGluing
open SkewCoframeRigidity.Coframe (CohField)

variable {n r : ℕ}

/-- The flag lists of the padded wholes of a profile and of its half-turn are mutually reflected. -/
theorem padded_whole_flag_ranges (P : Profile r) (h : P.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    let A := paddedWholeCoframeCap P h
    let B := paddedWholeCoframeCap P.rotate ((profile_rotate_top P).trans h)
    Set.range B.rowEmbedding = Set.range (A.colEmbedding.trans Fin.revPerm.toEmbedding) ∧
      Set.range B.colEmbedding = Set.range (A.rowEmbedding.trans Fin.revPerm.toEmbedding) := by
  intro A B
  let hr := (profile_rotate_top P).trans h
  let rr : Fin r ↪ Fin (n + 1 + 1) := (wholeProperRows P h).trans Fin.castSuccEmb
  let c : Fin r ↪ Fin (n + 1 + 1) := (wholeProperCols P h).trans Fin.castSuccEmb
  let r' : Fin r ↪ Fin (n + 1 + 1) := (wholeProperRows P.rotate hr).trans Fin.castSuccEmb
  let c' : Fin r ↪ Fin (n + 1 + 1) := (wholeProperCols P.rotate hr).trans Fin.castSuccEmb
  have hR : Set.range A.rowEmbedding = Set.range rr := by
    dsimp only [A, paddedWholeCoframeCap]
    exact (physical_coframe_cap_of_embeddings_preserves _ _ _ _ _ _ _).1
  have hC : Set.range A.colEmbedding = Set.range c := by
    dsimp only [A, paddedWholeCoframeCap]
    exact (physical_coframe_cap_of_embeddings_preserves _ _ _ _ _ _ _).2.1
  have hR' : Set.range B.rowEmbedding = Set.range r' := by
    dsimp only [B, paddedWholeCoframeCap]
    exact (physical_coframe_cap_of_embeddings_preserves _ _ _ _ _ _ _).1
  have hC' : Set.range B.colEmbedding = Set.range c' := by
    dsimp only [B, paddedWholeCoframeCap]
    exact (physical_coframe_cap_of_embeddings_preserves _ _ _ _ _ _ _).2.1
  have eR (i : Fin r) : r' i = (c i.rev).rev := by
    apply Fin.ext
    have hi : ((r' i).val : ℤ) = P.xi 0 - wholeProperColFlags P i.rev := by
      change ((wholeProperRows P.rotate hr i).val : ℤ) = _
      have hm := whole_proper_row_int P.rotate hr i
      simpa only [wholeProperRowFlags, wholeProperColFlags, Function.comp_apply, P.xi_rotate,
        Fin.rev_succ] using hm
    have hj : ((c i.rev).val : ℤ) = wholeProperColFlags P i.rev := whole_proper_col_int P h _
    have hj' := (c i.rev).isLt
    rw [h, ← hj] at hi
    rw [Fin.val_rev]
    omega
  have eC (i : Fin r) : c' i = (rr i.rev).rev := by
    apply Fin.ext
    have hi : ((c' i).val : ℤ) = P.xi 0 - wholeProperRowFlags P i.rev := by
      change ((wholeProperCols P.rotate hr i).val : ℤ) = _
      have hm := whole_proper_col_int P.rotate hr i
      simpa only [wholeProperRowFlags, wholeProperColFlags, Function.comp_apply, P.zeta_rotate,
        Fin.rev_castSucc] using hm
    have hj : ((rr i.rev).val : ℤ) = wholeProperRowFlags P i.rev := whole_proper_row_int P h _
    have hj' := (rr i.rev).isLt
    rw [h, ← hj] at hi
    rw [Fin.val_rev]
    omega
  have hflags {I : Type} (p : I ↪ Fin (n + 1 + 1))
      (x y : Fin r ↪ Fin (n + 1 + 1)) (e : ∀ i, y i = (x i.rev).rev)
      (hxy : Set.range p = Set.range x) :
      Set.range y = Set.range (p.trans Fin.revPerm.toEmbedding) := by
    ext i
    constructor
    · rintro ⟨j, rfl⟩
      obtain ⟨l, hl⟩ : x j.rev ∈ Set.range p := hxy.symm ▸ Set.mem_range_self _
      exact ⟨l, by change (p l).rev = y j; rw [hl, e]⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨l, hl⟩ : p j ∈ Set.range x := hxy ▸ Set.mem_range_self _
      exact ⟨l.rev, by change y l.rev = (p j).rev; rw [e, Fin.rev_rev, hl]⟩
  exact ⟨hR'.trans (hflags A.colEmbedding c r' eR hC), hC'.trans (hflags A.rowEmbedding rr c' eC hR)⟩

/-- **Window duality of the padded wholes.**  For windows of length \(w+1\) at \(a\) in the reading
and at \(b\) in its half-turn, with \(a+b+w=n+1\), the own-gauge normalized window of the
half-turn is the frame turn of the normalized window of the reading, with the cut hypotheses on
the two negative inverses at the window ends. -/
theorem padded_whole_window_duality (P : Profile r) (h : P.xi 0 = ((n + 1 : ℕ) : ℤ))
    {w a b : ℕ} (hA : a + (w + 1) ≤ n + 1 + 1) (hB : b + (w + 1) ≤ n + 1 + 1)
    (hab : a + b + w = n + 1) (g g' : (PowerSeries CohField)ˣ)
    (hg : ∀ i ≤ w, (paddedWholeCoframeCap P h).coefficients i = (PowerSeries.coeff i) g)
    (hh : ∀ i ≤ w, (paddedWholeCoframeCap P.rotate ((profile_rotate_top P).trans h)).coefficients i
      = (PowerSeries.coeff i) g')
    (al : ordinarySeatCut (paddedWholeCoframeCap P h).negativeInverse a)
    (ar : ordinarySeatCut (paddedWholeCoframeCap P h).negativeInverse (a + (w + 1)))
    (bl : ordinarySeatCut
      (paddedWholeCoframeCap P.rotate ((profile_rotate_top P).trans h)).negativeInverse b)
    (br : ordinarySeatCut
      (paddedWholeCoframeCap P.rotate ((profile_rotate_top P).trans h)).negativeInverse
      (b + (w + 1))) :
    ordinaryCapFrameTurn g' g
        ((paddedWholeCoframeCap P h).normalized.submatrix (strideWindow hA) (strideWindow hA)) =
      (paddedWholeCoframeCap P.rotate ((profile_rotate_top P).trans h)).normalized.submatrix
        (strideWindow hB) (strideWindow hB) :=
  balanced_reflected_physical_window _ _ hA hB hab (padded_whole_flag_ranges P h).1
    (padded_whole_flag_ranges P h).2 g g' hg hh al ar bl br

end SkewRestorationBash
