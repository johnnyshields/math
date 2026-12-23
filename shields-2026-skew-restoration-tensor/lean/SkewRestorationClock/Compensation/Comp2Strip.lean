/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2Strip.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Compensation.Comp2HeadDlog

/-!
# `lem:free-action` from the strip derivatives

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two lifts of the same local input»
(`lem:free-action`): "an incident child has strip derivative by `eq:strip`, even at its terminal by
the vanishing correction and fixed monic" and "the two source ends give `-(A' + B') v` on this
shifted head."

The strip derivatives (`Strip.dlog_source_end_dir`, `Strip.dlog_terminal_small`) are statements about
all pairs `(D, f)` satisfying their hypotheses `Q D f` (the variation on the strip board, the vanishing
of `f` below `a p`, the relation `Γ (𝓗 f) = z^{ap} b ρ(z^p)`, the derivative conditions on the coarse
letters): the log derivative of the signal on the head degrees `a p + j` is `-(P_R[J, J] x)_j`
(`x` the head of `f`), exactly, or modulo the prime.  `free_action_of_strip` takes them in that shape
and the free square from `dlog_head`: for the direction predicate `Q`, the exact forms for the two
source ends (`hL`, `hR`) and the form modulo `fpr` for the opposite child (`hY`) give `lem:free-action`.
`dir_of_exact` and `dir_of_small` convert the conclusions of the strip theorems, stated with the head
`fun i => coeff (a p + i) f`, to the form with `x`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Windows
  SkewRestorationClock.Grid PowerSeries Matrix

/-- The conclusion of a strip derivative, stated with the head of `f`, in the form with `x`. -/
theorem dir_of_exact {w : ℕ} {fpr : Lambda} {m a0 : ℕ} {U : LambdaField⟦X⟧}
    {Bm : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    (Q : DerOn LambdaField → LambdaField⟦X⟧ → Prop)
    (h : ∀ (D : DerOn LambdaField) (f : LambdaField⟦X⟧), Q D f →
      ∀ j : Fin (w + 1), coeff (a0 + (j : ℕ)) (U⁻¹ * serD D U) =
        -(Bm *ᵥ fun i : Fin (w + 1) => coeff (a0 + (i : ℕ)) f) j)
    {x : Fin (w + 1) → LambdaField} {D : DerOn LambdaField} {f : LambdaField⟦X⟧}
    (hQ : Q D f) (hdir : Direction fpr m a0 x D f) (j : Fin (w + 1)) :
    coeff (a0 + (j : ℕ)) (U⁻¹ * serD D U) = -(Bm *ᵥ x) j := by
  have hv : (fun i : Fin (w + 1) => coeff (a0 + (i : ℕ)) f) = x := funext hdir.2.2.2.2
  rw [h D f hQ j, hv]

/-- The same modulo the prime. -/
theorem dir_of_small {w : ℕ} {fpr : Lambda} {m a0 : ℕ} {U : LambdaField⟦X⟧}
    {Bm : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    (Q : DerOn LambdaField → LambdaField⟦X⟧ → Prop)
    (h : ∀ (D : DerOn LambdaField) (f : LambdaField⟦X⟧), Q D f →
      ∀ j : Fin (w + 1), FSmall fpr (coeff (a0 + (j : ℕ)) (U⁻¹ * serD D U) +
        (Bm *ᵥ fun i : Fin (w + 1) => coeff (a0 + (i : ℕ)) f) j))
    {x : Fin (w + 1) → LambdaField} {D : DerOn LambdaField} {f : LambdaField⟦X⟧}
    (hQ : Q D f) (hdir : Direction fpr m a0 x D f) (j : Fin (w + 1)) :
    FSmall fpr (coeff (a0 + (j : ℕ)) (U⁻¹ * serD D U) + (Bm *ᵥ x) j) := by
  have hv : (fun i : Fin (w + 1) => coeff (a0 + (i : ℕ)) f) = x := funext hdir.2.2.2.2
  have := h D f hQ j
  rwa [hv] at this

/-- **`lem:free-action` from the strip derivatives.**  `Q D f` collects the hypotheses of the strip
derivatives on the direction `(D, f)` (variation on the strip board, vanishing below `a p`,
`Γ (𝓗 f) = z^{ap} b ρ(z^p)`, the derivative conditions on the coarse letters); `hdir` gives, for
every `x` in `R_0`, a direction with head `x` and `Q`.  `hL`, `hR`: the source ends (exact);
`hY`: the opposite child (modulo `fpr`, terminal included); the free square is `dlog_head`. -/
theorem free_action_of_strip {S : ℕ+} {c r fpr : Lambda} (hf : Prime fpr)
    (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars)
    {m a0 w : ℕ} (hw : a0 + (w + 1) ≤ m + 1) {W : LambdaField⟦X⟧}
    {CH IH : Finset (Fin (m + 1))} {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hLH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (lH : Fin.last m ∉ IH) (cH : IsCut LH (a0 + (w + 1)))
    {UY UL UR : LambdaField⟦X⟧} (h0Y : constantCoeff UY = 1) (h0L : constantCoeff UL = 1)
    (h0R : constantCoeff UR = 1)
    (hloc : LocSeries fpr (a0 + w) (unitU m LH jtSeries) ∧ LocSeries fpr (a0 + w) UY ∧
      LocSeries fpr (a0 + w) UL ∧ LocSeries fpr (a0 + w) UR)
    (hnb : SmallSeries fpr (a0 + w) (unitU m LH jtSeries * UY - UL * UR))
    (A B A' B' : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) (α : LambdaField)
    (htwo : A + B - A' - B' = α • E0 w W)
    (Q : DerOn LambdaField → LambdaField⟦X⟧ → Prop)
    (hdir : ∀ x : Fin (w + 1) → Lambda, rhoRow w W ⬝ᵥ lamVec x = 0 →
      ∃ (D : DerOn LambdaField) (f : LambdaField⟦X⟧),
        Direction fpr m a0 (lamVec x) D f ∧ Q D f)
    (hY : ∀ (D : DerOn LambdaField) (f : LambdaField⟦X⟧), Q D f →
      ∀ j : Fin (w + 1), FSmall fpr (coeff (a0 + (j : ℕ)) (UY⁻¹ * serD D UY) +
        (B *ᵥ fun i : Fin (w + 1) => coeff (a0 + (i : ℕ)) f) j))
    (hL : ∀ (D : DerOn LambdaField) (f : LambdaField⟦X⟧), Q D f →
      ∀ j : Fin (w + 1), coeff (a0 + (j : ℕ)) (UL⁻¹ * serD D UL) =
        -(A' *ᵥ fun i : Fin (w + 1) => coeff (a0 + (i : ℕ)) f) j)
    (hR : ∀ (D : DerOn LambdaField) (f : LambdaField⟦X⟧), Q D f →
      ∀ j : Fin (w + 1), coeff (a0 + (j : ℕ)) (UR⁻¹ * serD D UR) =
        -(B' *ᵥ fun i : Fin (w + 1) => coeff (a0 + (i : ℕ)) f) j)
    (hfree : ∀ x : Fin (w + 1) → Lambda, rhoRow w W ⬝ᵥ lamVec x = 0 → ∀ j : Fin (w + 1),
      LetterFree S ((A' *ᵥ lamVec x) j + (B' *ᵥ lamVec x) j -
        (Operators.blk (projOp m LH jtSeries) a0 a0 (w + 1) *ᵥ lamVec x) j - (B *ᵥ lamVec x) j)) :
    AgreesOnR0 W A (Operators.blk (projOp m LH jtSeries) a0 a0 (w + 1)) := by
  refine free_head_action_of_sum W _ A B A' B' α htwo (hsum_of_lamVec W _ B A' B' (fun x hx => ?_))
  obtain ⟨D, f, hdr, hQ⟩ := hdir x hx
  obtain ⟨hlocD, hD, hvar, hfz, hfx⟩ := hdr
  have hv : (fun i : Fin (w + 1) => coeff (a0 + (i : ℕ)) f) = lamVec x := funext hfx
  have hvar' : IsVariation D m jtSeries f := hvar
  have hY' := hY D f hQ
  have hL' := hL D f hQ
  have hR' := hR D f hQ
  rw [hv] at hY' hL' hR'
  have hsm : ∀ {y : LambdaField}, y = 0 → FSmall fpr y := fun h => h ▸ FSmall.zero hf
  exact hsum_of_normal_border_small (m := a0 + w) hf hfe hc hcS hr D hlocD hD le_rfl
    (unitU_const hLH h0H) h0Y h0L h0R hloc.1 hloc.2.1 hloc.2.2.1 hloc.2.2.2 hnb
    (Operators.blk (projOp m LH jtSeries) a0 a0 (w + 1)) B A' B' (lamVec x)
    (fun j => by rw [dlog_head hLH h0H lH hvar' hw cH hfz j, hv]) hY'
    (fun j => hsm (by rw [hL' j]; ring)) (fun j => hsm (by rw [hR' j]; ring))
    (fun j => by have := hfree x hx j; simpa using this)

end SkewRestorationClock.Compensation
