-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Core/StripRecords.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Core/StripRecords.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Core/StripRecords.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.CellCutAssembly
import SkewRibbonPeriod.CellCut.Saturation.StripPeriodic

/-!
# Strip records and the jump pattern

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), `eq:strip-indicators` and the jump identity of the
subsection "Two actual strips and the connected predecessor".

An inner strip at `e` is a column label `e` with no column label `e + L`; an outer strip is a row
label `L + e` with no row label `e`.  Where the two bead-set bits agree at distance `L` on both
lists there is no strip and the jump vanishes; at `f` exactly one strip is recorded, which is the
single-board hypothesis of `cell_cut_assembly`.  The jump at `g` is minus the jump at `f` by the
zero-sum rule.  `cell_cut_of_records` composes these with `cell_cut_assembly`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative SkewGluing MvPolynomial

/-- An inner strip at `e` (`eq:strip-indicators`): `1_Y(e) (1 - 1_Y(L + e))`. -/
def InnerStrip {s : ℕ} (L : ℕ) (Y : Fin s → ℤ) (e : ℕ) : Prop :=
  (∃ j, Y j = e) ∧ ¬ ∃ k, Y k = e + L

/-- An outer strip at `e` (`eq:strip-indicators`): `1_X(L + e) (1 - 1_X(e))`. -/
def OuterStrip {s : ℕ} (L : ℕ) (X : Fin s → ℤ) (e : ℕ) : Prop :=
  (∃ i, X i = L + e) ∧ ¬ ∃ k, X k = e

/-- Exactly one strip at `e` is the single-board hypothesis of `cell_cut_assembly`. -/
theorem hone_of_one_strip {s : ℕ} {L : ℕ} (X Y : Fin s → ℤ) (e : ℕ)
    (h : (InnerStrip L Y e ∧ ¬ OuterStrip L X e) ∨ (OuterStrip L X e ∧ ¬ InnerStrip L Y e)) :
    (∃ j₀, Y j₀ = e ∧ (∀ k, Y k ≠ e + L) ∧ ∀ i, X i = L + e → ∃ k, X k = e) ∨
      (∃ i₀, X i₀ = L + e ∧ (∀ k, X k ≠ e) ∧ ∀ j, Y j = e → ∃ k, Y k = e + L) := by
  rcases h with ⟨⟨⟨j₀, hj₀⟩, hn⟩, ho⟩ | ⟨⟨⟨i₀, hi₀⟩, hn⟩, hi⟩
  · refine Or.inl ⟨j₀, hj₀, fun k hk => hn (⟨k, hk⟩), fun i hi => ?_⟩
    by_contra hc
    exact ho ⟨⟨i, hi⟩, hc⟩
  · refine Or.inr ⟨i₀, hi₀, fun k hk => hn ⟨k, hk⟩, fun j hj => ?_⟩
    by_contra hc
    exact hi ⟨⟨j, hj⟩, hc⟩

/-- Where both bead-set bits agree at distance `L`, the jump vanishes. -/
theorem jump_zero_of_bits {s : ℕ} {L : ℕ} (hL : 1 ≤ L) (X Y : Fin s → ℤ) (e : ℕ)
    (hY : (∃ j, Y j = e) ↔ ∃ k, Y k = e + L) (hX : (∃ i, X i = L + e) ↔ ∃ k, X k = e) :
    stripJump L X Y e = 0 :=
  stripJump_eq_zero hL X Y e (fun j hj => hY.mp ⟨j, hj⟩) (fun i hi => hX.mp ⟨i, hi⟩)

/-- **Connected predecessor from the strip records.**  Suppose the bead-set bits agree at distance
`L` on both lists at every `e ≠ f, g` in `[0, R]` (the matching and unit-transport output), exactly
one strip is recorded at `f`, the labels are injective, and `V_L Q_C = (g - f) Q_0`.  Then `Q_0`
is `h_1^r` times the signed Schur function of a connected profile with the stated top derivative. -/
theorem cell_cut_of_records {m : ℕ} {L R f g : ℕ} (hL : 1 ≤ L) (X Y : Fin (m + 1) → ℤ)
    (hXi : Function.Injective X) (hYi : Function.Injective Y)
    (hY : ∀ j, 0 ≤ Y j) (hX : ∀ i, X i - L ≤ R) (hfg : f < g) (hgR : g ≤ R) (Q₀ : CompleteRing)
    (hYm : ∀ e : ℕ, e ≤ R → e ≠ f → e ≠ g → ((∃ j, Y j = e) ↔ ∃ k, Y k = e + L))
    (hXm : ∀ e : ℕ, e ≤ R → e ≠ f → e ≠ g → ((∃ i, X i = L + e) ↔ ∃ k, X k = e))
    (hf : (InnerStrip L Y f ∧ ¬ OuterStrip L X f) ∨ (OuterStrip L X f ∧ ¬ InnerStrip L Y f))
    (hV : weightDer L (boardQ X Y) = ((g - f : ℕ) : ℚ) • Q₀)
    (Rp : ℕ+) (hR2 : 2 ≤ (Rp : ℕ))
    (hvars : ∀ k : ℕ+, (Rp : ℕ) < (k : ℕ) → degreeOf k Q₀ = 0)
    (c r : ℕ) (hder : pderiv Rp Q₀ = (MvPolynomial.X 1 : Lam) ^ c)
    (hval1 : (MvPolynomial.X 1 : Lam) ^ r ∣ Q₀)
    (hval2 : ¬ (MvPolynomial.X 1 : Lam) ^ (r + 1) ∣ Q₀) :
    ∃ (n : ℕ) (J : Profile n), Q₀ = (MvPolynomial.X 1 : Lam) ^ r * ((-1) ^ n * J.schur) ∧
      pderiv Rp ((-1) ^ n * J.schur) = (MvPolynomial.X 1 : Lam) ^ (c - r) ∧ r ≤ c ∧
      J.xi 0 - J.zeta (Fin.last n) = (Rp : ℕ) :=
  cell_cut_assembly hL X Y hXi hYi hY hX hfg hgR (stripJump L X Y f) Q₀
    (stripJump_pattern hL X Y hY hX hfg hgR fun e he h1 h2 =>
      jump_zero_of_bits hL X Y e (hYm e he h1 h2) (hXm e he h1 h2))
    hV (hone_of_one_strip X Y f hf) Rp hR2 hvars c r hder hval1 hval2

end SkewRibbonPeriod
