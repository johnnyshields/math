/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/PosCompReflect.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Grid.ComponentLocalization
import SkewRestorationClock.Grid.LargeExtremesReduction
import SkewRestorationClock.Windows.BordersWinRot

/-!
# Positive components under reflection

Formalizes the turned reading of `shields-2026-skew-restoration-clock.tex`, «Calibration on the
pitch grid»: the flags of the turned profile are the reflections `x ↦ span - x` of the flags of
the profile with rows and columns exchanged (`profRows_rotate`, `profCols_rotate`), the weak height
reflects as `hAt F' d = hAt F (span + 1 - d)` (`hAt_rotate`), and so a positive component `[A, B]`
of the flags of `P` reflects to the positive component `[span - B, span - A]` of those of
`P.rotate` (`isPosComp_reflect`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Windows
  Finset

variable {n : ℕ} (P : Profile n)

/-- Counting the positions of a set `T ⊆ [0, M]` whose reflection is below `d`. -/
theorem card_filter_reflect {M : ℕ} (T : Finset ℕ) (hT : ∀ x ∈ T, x ≤ M) {d : ℕ} (hd : d ≤ M + 1) :
    ((T.image fun x => M - x).filter fun y => y < d).card =
      T.card - (T.filter fun x => x < M + 1 - d).card := by
  classical
  have hinj : Set.InjOn (fun x => M - x) (T : Set ℕ) := fun x hx y hy hxy => by
    have := hT x hx; have := hT y hy
    simp only at hxy; omega
  rw [Finset.filter_image, Finset.card_image_of_injOn]
  · have h1 := Finset.card_filter_add_card_filter_not (s := T) (fun x => x < M + 1 - d)
    have h2 : (T.filter fun x => M - x < d) = T.filter (fun x => ¬ x < M + 1 - d) :=
      Finset.filter_congr fun x hx => by have := hT x hx; omega
    rw [h2]; omega
  · intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hy
    exact hinj hx.1 hy.1 hxy

/-- **The weak height of the turned flags** is the reflected weak height. -/
theorem hAt_rotate {d : ℕ} (hd : d ≤ Prof.span P + 1) :
    hAt (profRows P.rotate, profCols P.rotate) d =
      hAt (profRows P, profCols P) (Prof.span P + 1 - d) := by
  rw [hAt_eq_card, hAt_eq_card]
  dsimp only
  rw [profRows_rotate, profCols_rotate,
    card_filter_reflect (profRows P) (fun x hx => (rows_lt_span P hx).le) hd,
    card_filter_reflect (profCols P) (fun x hx => (cols_lt_span P hx).le) hd,
    profRows_card, profCols_card]
  have h1 : ((profRows P).filter fun x => x < Prof.span P + 1 - d).card ≤ n := by
    exact (Finset.card_filter_le _ _).trans (profRows_card P).le
  have h2 : ((profCols P).filter fun x => x < Prof.span P + 1 - d).card ≤ n := by
    exact (Finset.card_filter_le _ _).trans (profCols_card P).le
  omega

/-- **A positive component reflects to a positive component of the turned flags.** -/
theorem isPosComp_reflect {A B : ℕ} (h : IsPosComp (profRows P, profCols P) A B) :
    IsPosComp (profRows P.rotate, profCols P.rotate) (Prof.span P - B) (Prof.span P - A) := by
  have hB : B ≤ Prof.span P := (rows_lt_span P (posComp_b h).1).le
  obtain ⟨hAB, hA0, hpos, hB0⟩ := h
  refine ⟨by omega, ?_, fun j h1 h2 => ?_, ?_⟩
  · rw [hAt_rotate P (by omega), show Prof.span P + 1 - (Prof.span P - B) = B + 1 by omega]
    exact hB0
  · rw [hAt_rotate P (by omega), show Prof.span P + 1 - (j + 1) = (Prof.span P - j - 1) + 1 by omega]
    exact hpos _ (by omega) (by omega)
  · rw [hAt_rotate P (by omega), show Prof.span P + 1 - (Prof.span P - A + 1) = A by omega]
    exact hA0

/-- The layout of the large components is symmetric under reflection: the reflection of a positive
component of span at least `p` is again a positive component of the same flags. -/
def LayoutSymmetric (p : ℕ) : Prop :=
  ∀ A B, IsPosComp (profRows P, profCols P) A B → p ≤ B - A →
    IsPosComp (profRows P, profCols P) (Prof.span P - B) (Prof.span P - A)

/-- **`LargePosCompsRefl` from `LargePosComps` and the symmetry of the layout.** -/
theorem largePosCompsRefl_of_symmetric {large : ℕ → ℕ → Prop} {p w : ℕ}
    (hL : LargePosComps P large p w) (hsym : LayoutSymmetric P p) :
    LargePosCompsRefl P large p w := by
  intro A B hAB hspan
  have hB : B ≤ Prof.span P := (rows_lt_span P (posComp_b hAB).1).le
  have h' := hsym A B hAB hspan
  obtain ⟨a, l, hl, ha, hb⟩ := hL _ _ h' (by have := hAB.1; omega)
  exact ⟨a, l, hl, ha, hb⟩

end SkewRestorationClock.Grid
