/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2StripConcrete.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Compensation.Comp2Strip
import SkewRestorationClock.Strip.NeutralHead

/-!
# `lem:free-action` with the neutral heads of the strips

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`sec:compensation`, `lem:free-action`) and «Calibration on the pitch grid» (`eq:two-frames`).

`free_action_of_strip_concrete` specializes `free_action_of_strip` to the neutral heads of the row
strips: `A' = Strip.neutralHead ωE R p a` (through the source inner `E`), `B' = Strip.neutralHeadTurn
ωE R p a` (its turn), and `B = Strip.neutralHead ωK RK p a` (through the mark `K`, transported to
the index type of `E` along `ωK.width = ωE.width`: `castMat`).  By `Strip.neutralHead_apply` the
source-end and child derivatives of `Strip.dlog_source_end_dir`, its rotated form and
`Strip.dlog_terminal_small` are statements `-(neutralHead · x)_j` including the first row.

Named inputs, in the statement: `hnb` (the normal border congruence through degree `a p + w`, Grid
`NormalComparison`), `hloc` (regularity at `fpr` of the four signals), `hfree` (the head entries are free
of the pole letter), `htwo` (`eq:two-frames`: `A + B - A' - B' = α E_0`, from
`Strip.NeutralOffFirstRow` for the heads at the windows `a p` and `0`, the common initial and terminal
sums, and the first-row line), `hdir` (directions `f°_{a,x}` with the strip hypotheses `Q` exist for
every `x` in `R_0`), and the strip derivatives `hL`, `hR`, `hY`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Windows
  SkewRestorationClock.Grid PowerSeries Matrix

/-- Transport of a head matrix along an equality of widths. -/
def castMat {n n' : ℕ} (h : n = n') (M : Matrix (Fin (n + 1)) (Fin (n + 1)) LambdaField) :
    Matrix (Fin (n' + 1)) (Fin (n' + 1)) LambdaField :=
  M.submatrix (Fin.cast (by rw [h])) (Fin.cast (by rw [h]))

theorem castMat_mulVec {n n' : ℕ} (h : n = n') (M : Matrix (Fin (n + 1)) (Fin (n + 1)) LambdaField)
    (g : ℕ → LambdaField) (a0 : ℕ) (j : Fin (n' + 1)) :
    (castMat h M *ᵥ fun i : Fin (n' + 1) => g (a0 + (i : ℕ))) j =
      (M *ᵥ fun i : Fin (n + 1) => g (a0 + (i : ℕ))) (Fin.cast (by rw [h]) j) := by
  subst h
  rfl

/-- **`lem:free-action` with the neutral heads of the strips.**  See the module docstring for the
named inputs. -/
theorem free_action_of_strip_concrete {S : ℕ+} {c r fpr : Lambda} (hf : Prime fpr)
    (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars)
    {ωE ωK : MarkedInner} (hK : ωK.width = ωE.width) {RE RK : Diagram} {p a m : ℕ}
    (hw : a * p + (ωE.width + 1) ≤ m + 1) {W : LambdaField⟦X⟧}
    {CH IH : Finset (Fin (m + 1))} {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hLH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (lH : Fin.last m ∉ IH) (cH : IsCut LH (a * p + (ωE.width + 1)))
    {UY UL UR : LambdaField⟦X⟧} (h0Y : constantCoeff UY = 1) (h0L : constantCoeff UL = 1)
    (h0R : constantCoeff UR = 1)
    (hloc : LocSeries fpr (a * p + ωE.width) (unitU m LH jtSeries) ∧
      LocSeries fpr (a * p + ωE.width) UY ∧ LocSeries fpr (a * p + ωE.width) UL ∧
      LocSeries fpr (a * p + ωE.width) UR)
    (hnb : SmallSeries fpr (a * p + ωE.width) (unitU m LH jtSeries * UY - UL * UR))
    (A : Matrix (Fin (ωE.width + 1)) (Fin (ωE.width + 1)) LambdaField) (α : LambdaField)
    (htwo : A + castMat hK (Strip.neutralHead ωK RK p a) - Strip.neutralHead ωE RE p a -
      Strip.neutralHeadTurn ωE RE p a = α • E0 ωE.width W)
    (Q : DerOn LambdaField → LambdaField⟦X⟧ → Prop)
    (hdir : ∀ x : Fin (ωE.width + 1) → Lambda, rhoRow ωE.width W ⬝ᵥ lamVec x = 0 →
      ∃ (D : DerOn LambdaField) (f : LambdaField⟦X⟧),
        Direction fpr m (a * p) (lamVec x) D f ∧ Q D f)
    (hY : ∀ (D : DerOn LambdaField) (f : LambdaField⟦X⟧), Q D f →
      ∀ j : Fin (ωK.width + 1), FSmall fpr
        (coeff (a * p + (j : ℕ)) (UY⁻¹ * serD D UY) +
          (Strip.neutralHead ωK RK p a *ᵥ
            fun i : Fin (ωK.width + 1) => coeff (a * p + (i : ℕ)) f) j))
    (hL : ∀ (D : DerOn LambdaField) (f : LambdaField⟦X⟧), Q D f →
      ∀ j : Fin (ωE.width + 1), coeff (a * p + (j : ℕ)) (UL⁻¹ * serD D UL) =
        -(Strip.neutralHead ωE RE p a *ᵥ
          fun i : Fin (ωE.width + 1) => coeff (a * p + (i : ℕ)) f) j)
    (hR : ∀ (D : DerOn LambdaField) (f : LambdaField⟦X⟧), Q D f →
      ∀ j : Fin (ωE.width + 1), coeff (a * p + (j : ℕ)) (UR⁻¹ * serD D UR) =
        -(Strip.neutralHeadTurn ωE RE p a *ᵥ
          fun i : Fin (ωE.width + 1) => coeff (a * p + (i : ℕ)) f) j)
    (hfree : ∀ x : Fin (ωE.width + 1) → Lambda, rhoRow ωE.width W ⬝ᵥ lamVec x = 0 →
      ∀ j : Fin (ωE.width + 1),
      LetterFree S ((Strip.neutralHead ωE RE p a *ᵥ lamVec x) j + (Strip.neutralHeadTurn ωE RE p a *ᵥ lamVec x) j -
        (Operators.blk (projOp m LH jtSeries) (a * p) (a * p) (ωE.width + 1) *ᵥ lamVec x) j -
        (castMat hK (Strip.neutralHead ωK RK p a) *ᵥ lamVec x) j)) :
    AgreesOnR0 W A (Operators.blk (projOp m LH jtSeries) (a * p) (a * p) (ωE.width + 1)) := by
  refine free_action_of_strip hf hfe hc hcS hr hw hLH h0H lH cH h0Y h0L h0R hloc hnb A
    (castMat hK (Strip.neutralHead ωK RK p a)) (Strip.neutralHead ωE RE p a)
    (Strip.neutralHeadTurn ωE RE p a) α htwo Q hdir ?_ hL hR hfree
  intro D f hQ j
  have := hY D f hQ (Fin.cast (by rw [hK]) j)
  rw [castMat_mulVec hK _ (fun l => coeff l f)]
  simpa using this

end SkewRestorationClock.Compensation
