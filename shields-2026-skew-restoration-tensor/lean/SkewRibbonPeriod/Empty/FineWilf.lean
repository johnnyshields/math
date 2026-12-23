-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/FineWilf.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/FineWilf.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/FineWilf.lean (dependency closure of the cell admission)
import Mathlib.Data.Nat.GCD.Basic

/-!
# Two coprime periods on a finite range force period one

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, `prop:zero-remainder`): "the original period supplies the `p` cycle relation, and
`L ≥ 2 max(A,B) ≥ A + B` gives the complete finite range".

With the bodies indexed `0 ≤ i < L`, the window comparison at `q` gives `b_i = b_{i+B}` and the
cycle relation at `p` gives `b_i = b_{i+A}`, whenever the indices lie below `L`.  This is the
Fine--Wilf theorem: for coprime `A`, `B` and `L ≥ A + B` all bodies agree.  The range needed is
therefore `L ≥ A + B`, not a Frobenius range, so `L ≥ 2 max(A, B)` suffices.

Sorry-free.
-/

namespace SkewRibbonPeriod

/-- Fine--Wilf for sequences on `[0, L)`. -/
theorem fine_wilf_step {α : Type*} (f : ℕ → α) :
    ∀ n A B L : ℕ, A + B = n → 1 ≤ A → 1 ≤ B → Nat.Coprime A B → A + B ≤ L →
      (∀ i, i + A < L → f i = f (i + A)) → (∀ i, i + B < L → f i = f (i + B)) →
      ∀ i, i + 1 < L → f i = f (i + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A B L hn hA hB hco hL hfA hfB
    rcases lt_trichotomy A B with h | h | h
    · -- periods `A < B`: period `B - A` on `[0, L - A)`
      have hco' : Nat.Coprime A (B - A) := by
        have : Nat.Coprime A (B - A + A) := by rwa [Nat.sub_add_cancel (by omega)]
        exact (Nat.coprime_add_self_right.mp this)
      have := ih (A + (B - A)) (by omega) A (B - A) (L - A) rfl hA (by omega) hco'
        (by omega)
        (fun i hi => hfA i (by omega))
        (fun i hi => by
          have e1 := hfB i (by omega)
          have e2 := hfA (i + (B - A)) (by omega)
          rw [show i + (B - A) + A = i + B by omega] at e2
          exact e1.trans e2.symm)
      intro i hi
      by_cases hs : i + 1 < L - A
      · exact this i hs
      · have e1 := hfA (i - A) (by omega)
        have e2 := hfA (i + 1 - A) (by omega)
        have e3 := this (i - A) (by omega)
        rw [show i - A + A = i by omega] at e1
        rw [show i + 1 - A + A = i + 1 by omega] at e2
        rw [show i - A + 1 = i + 1 - A by omega] at e3
        exact e1.symm.trans (e3.trans e2)
    · subst h
      have : A = 1 := by simpa using hco
      subst this
      intro i hi
      exact hfA i (by omega)
    · have hco' : Nat.Coprime (A - B) B := by
        have : Nat.Coprime (A - B + B) B := by rwa [Nat.sub_add_cancel (by omega)]
        exact (Nat.coprime_add_self_left.mp this)
      have := ih ((A - B) + B) (by omega) (A - B) B (L - B) rfl (by omega) hB hco'
        (by omega)
        (fun i hi => by
          have e1 := hfA i (by omega)
          have e2 := hfB (i + (A - B)) (by omega)
          rw [show i + (A - B) + B = i + A by omega] at e2
          exact e1.trans e2.symm |>.symm |>.symm)
        (fun i hi => hfB i (by omega))
      intro i hi
      by_cases hs : i + 1 < L - B
      · exact this i hs
      · have e1 := hfB (i - B) (by omega)
        have e2 := hfB (i + 1 - B) (by omega)
        have e3 := this (i - B) (by omega)
        rw [show i - B + B = i by omega] at e1
        rw [show i + 1 - B + B = i + 1 by omega] at e2
        rw [show i - B + 1 = i + 1 - B by omega] at e3
        exact e1.symm.trans (e3.trans e2)

/-- **Fine--Wilf.**  All entries of `f` on `[0, L)` agree. -/
theorem fine_wilf {α : Type*} (f : ℕ → α) {A B L : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hco : Nat.Coprime A B) (hL : A + B ≤ L)
    (hfA : ∀ i, i + A < L → f i = f (i + A)) (hfB : ∀ i, i + B < L → f i = f (i + B))
    {i : ℕ} (hi : i < L) : f i = f 0 := by
  have h1 := fine_wilf_step f (A + B) A B L rfl hA hB hco hL hfA hfB
  induction i with
  | zero => rfl
  | succ k ih => exact (h1 k hi).symm.trans (ih (by omega))

end SkewRibbonPeriod
