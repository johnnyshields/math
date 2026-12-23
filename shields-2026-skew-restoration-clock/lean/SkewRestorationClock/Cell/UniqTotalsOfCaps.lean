/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.UniqStartsOff

/-!
# The totals on `(0, c)` of the plain and the turned initial heads from the caps of the source

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`): "The opposite initial cap omits column zero and has no copy at `c`, so all its `m` starts
lie strictly between `0` and `c`. Reflection sends them to the `m` starts of the owning terminal cap before
`c`."

`totals_of_caps`: if the initial heads of the mate start the color as those of the source (`hiniP`, `hiniT`)
and the source has the caps and the neutral choice of `source_caps_of_cuts`, the plain and the turned initial
heads of the mate start the color equally often strictly between `0` and `c`.  This is the hypothesis `hTot`
of `startCountsOff_of_cell_noWords`, so that theorem has `startCountsOff_of_cell` as a consequence.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Operators PowerSeries Matrix

/-- **The plain and the turned initial heads of the mate start a color equally often on `(0, c)`.** -/
theorem totals_of_caps {m w p M σ c : ℕ} {C I CF IF : Finset (Fin (m + 1))} {e : C ≃ I}
    {eF : CF ≃ IF}
    (heF : ∀ c d : CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ)) {s : Lambda}
    (hs : Prime s) (hCS : ColorSpan s σ) (hσc : σ + c = w) (hmM : m = M * p + w) (hM : 1 ≤ M)
    (hcutM : ∀ c' : CF, ((c' : Fin (m + 1)) : ℕ) < (M - 1) * p →
      ((eF c' : Fin (m + 1)) : ℕ) < (M - 1) * p)
    (hcapP : ∀ y, y ≤ w → (y ∈ startsColor eF s ↔ (y ≠ 0 ∧ 1 * p + y ∈ startsColor eF s)))
    (hcapT : ∀ y, y ≤ w → (y ∈ startsColor (turnPair eF) s ↔
      (y ≠ 0 ∧ 1 * p + y ∈ startsColor (turnPair eF) s)))
    (hN : ∀ y, y ≤ w → ((M - 1) * p + y ∈ startsColor eF s ↔ 1 * p + y ∈ startsColor eF s))
    (hiniP : ∀ y, y ≤ w → (y ∈ startsColor e s ↔ y ∈ startsColor eF s))
    (hiniT : ∀ y, y ≤ w → (y ∈ startsColor (turnPair e) s ↔ y ∈ startsColor (turnPair eF) s)) :
    ((Finset.Ioo 0 c).filter (· ∈ startsColor e s)).card =
      ((Finset.Ioo 0 c).filter (· ∈ startsColor (turnPair e) s)).card := by
  have hsh := fun x (h0 : 0 < x) (h1 : x < c) =>
    initial_shape_of_caps heF hwF hs hCS hσc hmM hM hcutM hcapP hcapT hN h0 h1
  refine Finset.card_bij' (fun x _ => c - x) (fun x _ => c - x) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hx ⊢
    obtain ⟨⟨h0, h1⟩, h2⟩ := hx
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    exact (hiniT _ (by omega)).mpr ((hsh x h0 h1).mp ((hiniP x (by omega)).mp h2))
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hy ⊢
    obtain ⟨⟨h0, h1⟩, h2⟩ := hy
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have := hsh (c - y) (by omega) (by omega)
    rw [show c - (c - y) = y by omega] at this
    exact (hiniP _ (by omega)).mpr (this.mpr ((hiniT y (by omega)).mp h2))
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hx
    omega
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hy
    omega

end SkewRestorationClock.Cell
