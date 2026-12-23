/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/BoardUB.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.BoardWindow
import SkewRestorationClock.Ribbon.ChainAssemble

/-!
# The pole order of the gauge on a board

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:threshold`): "Earlier seats have order at most `i - 1` by the
cuts and regular eliminated solves."

`colEps e s k` is `1` when the determinant of the block `k` is an associate of `s` (the block has the
color of `s`) and `0` otherwise, `Ncol e s n` the number of blocks of the color below `n`.
`board_ub`: the gauge at a column of the bordered board has pole order at most the number of
blocks of the color up to its block (`pole_bound_blocks` for the bordered system).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators PowerSeries Matrix

section UB

variable {m : ℕ} {C I : Finset (Fin (m + 1))}

open Classical in
/-- `1` if the determinant of the block `k` is an associate of `s`. -/
noncomputable def colEps (e : C ≃ I) (s : Lambda) (k : ℕ) : ℕ :=
  if Associated s (bdet e k) then 1 else 0

/-- The number of blocks of the color below `n`. -/
noncomputable def Ncol (e : C ≃ I) (s : Lambda) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, colEps e s k

theorem Ncol_mono (e : C ≃ I) (s : Lambda) {n n' : ℕ} (h : n ≤ n') :
    Ncol e s n ≤ Ncol e s n' :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)

theorem Ncol_succ (e : C ≃ I) (s : Lambda) (n : ℕ) :
    Ncol e s (n + 1) = Ncol e s n + colEps e s n := by
  simp [Ncol, Finset.sum_range_succ]

variable {e : C ≃ I}

/-- **The pole order of the gauge.** -/
theorem board_ub
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) (h0 : 0 ∉ C)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {b : ℕ+} {s a₀ R₀ : Lambda}
    (hs : LinForm b s a₀ R₀) (hirr : Irreducible s) (ι : LambdaField →+* LaurentSeries KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom b (expPoint a₀ R₀) p)
    (c' : Option C) :
    PoleLE (ι (bGau L c')) ((Ncol e s (extBlk (compIdx e) c') : ℕ) : ℤ) := by
  classical
  let ε : ℕ → ℕ := fun k => if k = 0 then 0 else colEps e s (k - 1)
  have hlow : ∀ r c, extBlk (compIdx e) r < extBlk (compIdx e) c → hhMat (rv e) cv r c = 0 :=
    fun r c h => by
      rw [hhMat_apply]; exact hh_of_neg (by have := rv_lt_cv_of_blk h0 h; omega)
  have hmain := pole_bound_blocks ι (extBlk (compIdx e)) (hhMat (rv e) cv) hlow
    (hhMat_reg ι hι) ε ?_ (bGau L) extF (bSolve hL h0 e) ?_ c'
  · have hsum : ∑ k ∈ Finset.range (extBlk (compIdx e) c' + 1), ε k =
        Ncol e s (extBlk (compIdx e) c') := by
      rw [Finset.sum_range_succ']
      simp [ε, Ncol]
    rw [hsum] at hmain
    exact hmain
  · intro β hβ
    rw [← extMat_eq_hhMat h0 e]
    cases β with
    | zero =>
      refine ⟨1, ⟨1, map_one _⟩, by simp, ?_⟩
      rw [extMat_det_zero, map_one, map_one]; simp [ε]
    | succ k =>
      obtain ⟨c, hc⟩ := hβ
      cases c with
      | none => simp [extBlk] at hc
      | some c =>
        have hck : ∃ c : C, compIdx e c = k := ⟨c, by simpa [extBlk] using hc⟩
        obtain ⟨g, hgreg, hg0, hg⟩ := bdet_pole he hweak hs hirr ι hι k hck
        refine ⟨g, hgreg, hg0, ?_⟩
        rw [extMat_det_succ]
        change ι (algebraMap Lambda LambdaField (bdet e k)) = _
        rw [hg]
        simp [ε, colEps]
  · intro r
    cases r with
    | none => simp only [extF, map_one]; exact ⟨1, map_one _⟩
    | some _ => simp only [extF, map_zero]; exact ⟨0, map_zero _⟩

end UB

end SkewRestorationClock.Ribbon
