/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ClosingInternal.BoundaryConfine
import SkewExistenceAyb.ClosingInternal.TranslatesClosing

/-!
# The closing columns of the heads from the boundary equations

At a step `D > c`, `boundary_confine` gives `HeadsClosing` from `BoundaryEquations` for any family
of responses which covers the closing-column differences of the heads against the initial head.
`rowsVanish_of_equations` is `rowsVanish_of_closing` with this in place of `HeadsClosing`.
-/

namespace SkewExistenceAyb.ClosingInternal

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewGluing
  SkewRestorationClock.Words SkewExistenceAyb.LastColumn Finset

variable {F G : Diagram} {l b c d D N n p q : ℕ} {h : Coequal F G l}
  {hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0}
  {Q : ℕ → ZMod b → HField} {ι : Type*} {resp : ι → ℕ → HField}

/-- The family `resp` contains the closing-column differences, rows `0 < k ≤ c`, of every head
meeting the rows near the window at `q`. -/
def CoversHeads {A : Diagram} (hA : IsConnectedSkew A) {m : ℕ} (hN : span A = m)
    (b c N q : ℕ) (resp : ι → ℕ → HField) : Prop :=
  ∀ H : ℕ, b ∣ H → q + 1 ≤ H + 8 * b → H < q + 1 + (N * b + 8 * b) →
    ∃ i, ∀ k : ℕ, 0 < k → k ≤ c →
      resp i k = kernelEntry hA hN (H + k) (H + c) - kernelEntry hA hN k c

/-- **The closing columns of the heads are those of the initial head.** -/
theorem headsClosing_of_equations [NeZero b] (hQ : SlabLists b d c 0 Q)
    (hD : SlabStep b d c 0 Q D) (cD : c < D) (hE : BoundaryEquations c 0 D Q resp)
    {A : Diagram} {hA : IsConnectedSkew A} {m : ℕ} {hN : span A = m}
    (cover : CoversHeads hA hN b c N q resp) : HeadsClosing hA hN b c N q := by
  intro H bH lo hi k k0 kc
  obtain ⟨i, hi'⟩ := cover H bH lo hi
  have z := boundary_confine hQ hD hE i k k0 (by omega)
  rw [hi' k k0 kc] at z
  exact sub_eq_zero.1 z

/-- **The rows of `TranslateEndInputs` at `c < D`** from the boundary equations. -/
theorem rowsVanish_of_equations [NeZero b] (hQ : SlabLists b d c 0 Q)
    (hD : SlabStep b d c 0 Q D) (hE : BoundaryEquations c 0 D Q resp)
    (heads : HeadCuts F l b c) (headsT : HeadCuts (SkewGluing.rotate F) l b c) (cD : c < D)
    (phase : ((p + 1 : ℕ) : ZMod b) = 0) (low : 8 * b ≤ p)
    (room : p + N * b + 10 * b + c + n * b < l)
    (cmp : ∀ s : ℕ, s = p ∨ s = p + n * b →
      HeadsAgainstInitial h.left h.span_left b c D N s ∧
        CoversHeads h.left h.span_left b c N s resp)
    (cmpT : ∀ s : ℕ, s = l - (p + (c + N * b + 1) + 1) ∨
        s = l - (p + n * b + (c + N * b + 1) + 1) →
      HeadsAgainstInitial h.rot.left h.rot.span_left b c D N s ∧
        CoversHeads h.rot.left h.rot.span_left b c N s resp)
    (lower : LowerRows (Near b N) b c (winDiff h h hreach hreach p (p + n * b)) D)
    (lowerT : LowerRows (Near b N) b c (turned (c + N * b)
      (winDiff h h hreach hreach p (p + n * b))) D) :
    RowsVanish (Near b N) b c (winDiff h h hreach hreach p (p + n * b)) D ∧
      RowsVanish (Near b N) b c (turned (c + N * b)
        (winDiff h h hreach hreach p (p + n * b))) D :=
  rowsVanish_of_closing heads headsT cD phase low room
    (fun s hs => ⟨(cmp s hs).1, headsClosing_of_equations hQ hD cD hE (cmp s hs).2⟩)
    (fun s hs => ⟨(cmpT s hs).1, headsClosing_of_equations hQ hD cD hE (cmpT s hs).2⟩)
    lower lowerT

end SkewExistenceAyb.ClosingInternal
