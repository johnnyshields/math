/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2EndDataAll.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Compensation.Comp2EndData
import SkewRestorationClock.Strip.TerminalSmall

/-!
# `lem:free-action`: the incident child at every head, terminal included

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`): "an incident child has strip derivative by `eq:strip`, even at its terminal by
the vanishing correction and fixed monic."

`ChildDlog fpr p a` is the output a child needs to supply to `free_action_of_strip`: a width, a
signal `U`, a neutral head `Bm` of that width, a predicate `Dir` on directions and the statement that
on the head degrees the log derivative of `U` plus `(Bm x)_j` is small at `fpr`.  `EndData.toChild`
(non-terminal, exact) and `TermData.toChild` (terminal, `Strip.dlog_terminal_small`: `κ` small at `fpr`,
regular terminal factor, `D σ_0 = D χ_A(c) = 0`, `D l = 0` at `a`) both give one.
`free_action_of_child` is `free_action_of_end_data` with an arbitrary child, and
`free_action_of_end_data_all` covers `a < M` and `a = M` by cases.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Windows
  SkewRestorationClock.Grid PowerSeries Matrix

/-- What a child supplies. -/
structure ChildDlog (fpr : Lambda) (p a : ℕ) where
  n : ℕ
  U : LambdaField⟦X⟧
  Bm : Matrix (Fin (n + 1)) (Fin (n + 1)) LambdaField
  Dir : DerOn LambdaField → LambdaField⟦X⟧ → Prop
  dlog : ∀ D f, Dir D f → ∀ j : Fin (n + 1),
    FSmall fpr (coeff (a * p + (j : ℕ)) (U⁻¹ * serD D U) +
      (Bm *ᵥ fun i : Fin (n + 1) => coeff (a * p + (i : ℕ)) f) j)

/-- The non-terminal child. -/
noncomputable def EndData.toChild {p a : ℕ} (fpr : Lambda) (hf : Prime fpr) (E : EndData p a) :
    ChildDlog fpr p a where
  n := E.ω.width
  U := E.signal
  Bm := neutralHead E.ω E.R p a
  Dir := E.Dir
  dlog D f h j := by
    have := E.dlog h j
    rw [this]
    have : -(neutralHead E.ω E.R p a *ᵥ fun i : Fin (E.ω.width + 1) => coeff (a * p + (i : ℕ)) f) j
      + (neutralHead E.ω E.R p a *ᵥ fun i : Fin (E.ω.width + 1) => coeff (a * p + (i : ℕ)) f) j = 0 :=
      by ring
    rw [this]; exact FSmall.zero hf

/-- The static hypotheses of `Strip.dlog_terminal_small`. -/
structure TermData (fpr : Lambda) (p a : ℕ) where
  ω : MarkedInner
  s : ℕ
  t : ℕ
  A : Diagram
  R : Diagram
  M : ℕ
  N : ℕ
  c : LambdaField⟦X⟧
  l : LambdaField⟦X⟧
  hω : ω.IsLegal
  hp : ω.period = p
  hf2 : 2 ≤ p
  hph : ω.HasPhases s t
  hA : IsConnectedSkew A
  hR : IsConnectedSkew R
  hspA : span A = M
  hspR : span R = N
  hMN : M < N
  hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0
  hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0
  hHc : ∀ i, coeff i c = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
    coeff s (diagSignal (ω.compose R) (xPortLabel ω.case))
  hl0 : coeff 0 l = 1
  hlY : ∀ j, 1 ≤ j → j < M → wordY A j = 0 → coeff j l = 0
  hlX : ∀ j, j < M → wordX A j = 1 → coeff j (c * l) = 0
  hlM : coeff M l = 0
  hfpr : Prime fpr
  hκ : FSmall fpr (algebraMap Lambda LambdaField 1 * (coeff M (c * l) / coeff 1 c))
  ha : 1 ≤ a
  hhead : a * p + ω.width ≤ M * p + ω.width
  hwin : a * p + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose R)).2 + 1
  hcut : IsCut (bdL (ω.compose R)) (a * p + (ω.width + 1))

/-- The dynamic hypotheses of the terminal derivative on a direction. -/
def TermData.Dir {fpr : Lambda} {p a : ℕ} (T : TermData fpr p a) (D : DerOn LambdaField)
    (f : LambdaField⟦X⟧) : Prop :=
  D (coeff T.s (diagSignal (T.ω.compose T.R) (xPortLabel T.ω.case))) = 0 ∧
    D (coeff T.M (T.c * T.l)) = 0 ∧
    (∀ n, n ≤ T.M * p + T.ω.width → coeff n (serD D jtSeries) = coeff n (jtSeries * f)) ∧
    (∀ n, n < p → coeff n f = 0) ∧
    (∀ n, Reg fpr (coeff n (terminalFactor T.ω p T.M T.A T.R T.l T.c D))) ∧
    IsVariation D (Prof.span (cellProfile (T.ω.compose T.R)).2) jtSeries f ∧
    (∀ l', l' < a * p → coeff l' f = 0) ∧ coeff a (T.l⁻¹ * serD D T.l) = 0

/-- The terminal child. -/
noncomputable def TermData.toChild {fpr : Lambda} {p a : ℕ} (T : TermData fpr p a) :
    ChildDlog fpr p a where
  n := T.ω.width
  U := diagU (T.ω.compose T.A)
  Bm := neutralHead T.ω T.R p a
  Dir := T.Dir
  dlog D f h j := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    exact dlog_terminal_small T.hω T.hp T.hf2 T.hph T.hA T.hR T.hspA T.hspR T.hMN T.hRrow T.hσ T.hHc
      T.hl0 T.hlY T.hlX T.hlM D h1 h2 h3 h4 T.hfpr T.hκ T.ha T.hhead h5 h6 h7 T.hwin T.hcut h8 j

/-- The child of either kind. -/
noncomputable def childOf {fpr : Lambda} (hf : Prime fpr) {p a : ℕ}
    (E : EndData p a ⊕ TermData fpr p a) : ChildDlog fpr p a :=
  match E with
  | Sum.inl E => E.toChild fpr hf
  | Sum.inr T => T.toChild

/-- **`lem:free-action` with an arbitrary child** (see `free_action_of_end_data` for the inputs). -/
theorem free_action_of_child {S : ℕ+} {c r fpr : Lambda} (hf : Prime fpr)
    (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars)
    {p a m : ℕ} (EL ER : EndData p a) (EY : ChildDlog fpr p a) (hK : EY.n = EL.ω.width)
    (hR : ER.ω.width = EL.ω.width)
    (hw : a * p + (EL.ω.width + 1) ≤ m + 1) {W : LambdaField⟦X⟧}
    {CH IH : Finset (Fin (m + 1))} {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hLH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (lH : Fin.last m ∉ IH) (cH : IsCut LH (a * p + (EL.ω.width + 1)))
    (h0Y : constantCoeff EY.U = 1) (h0L : constantCoeff EL.signal = 1)
    (h0R : constantCoeff ER.signal = 1)
    (hloc : LocSeries fpr (a * p + EL.ω.width) (unitU m LH jtSeries) ∧
      LocSeries fpr (a * p + EL.ω.width) EY.U ∧ LocSeries fpr (a * p + EL.ω.width) EL.signal ∧
      LocSeries fpr (a * p + EL.ω.width) ER.signal)
    (hnb : SmallSeries fpr (a * p + EL.ω.width)
      (unitU m LH jtSeries * EY.U - EL.signal * ER.signal))
    (A : Matrix (Fin (EL.ω.width + 1)) (Fin (EL.ω.width + 1)) LambdaField) (α : LambdaField)
    (htwo : A + castMat hK EY.Bm - neutralHead EL.ω EL.R p a -
      castMat hR (neutralHead ER.ω ER.R p a) = α • E0 EL.ω.width W)
    (hdir : ∀ x : Fin (EL.ω.width + 1) → Lambda, rhoRow EL.ω.width W ⬝ᵥ lamVec x = 0 →
      ∃ (D : DerOn LambdaField) (f : LambdaField⟦X⟧),
        Direction fpr m (a * p) (lamVec x) D f ∧ EL.Dir D f ∧ EY.Dir D f ∧
          ER.Dir D f)
    (hfree : ∀ x : Fin (EL.ω.width + 1) → Lambda, rhoRow EL.ω.width W ⬝ᵥ lamVec x = 0 →
      ∀ j : Fin (EL.ω.width + 1),
      LetterFree S ((neutralHead EL.ω EL.R p a *ᵥ lamVec x) j +
        (castMat hR (neutralHead ER.ω ER.R p a) *ᵥ lamVec x) j -
        (Operators.blk (projOp m LH jtSeries) (a * p) (a * p) (EL.ω.width + 1) *ᵥ lamVec x) j -
        (castMat hK EY.Bm *ᵥ lamVec x) j)) :
    AgreesOnR0 W A (Operators.blk (projOp m LH jtSeries) (a * p) (a * p) (EL.ω.width + 1)) := by
  refine free_action_of_strip hf hfe hc hcS hr hw hLH h0H lH cH h0Y h0L h0R hloc hnb A
    (castMat hK EY.Bm) (neutralHead EL.ω EL.R p a)
    (castMat hR (neutralHead ER.ω ER.R p a)) α htwo
    (fun D f => EL.Dir D f ∧ EY.Dir D f ∧ ER.Dir D f) ?_ ?_ ?_ ?_
    hfree
  · intro x hx
    obtain ⟨D, f, h1, h2⟩ := hdir x hx
    exact ⟨D, f, h1, h2⟩
  · intro D f hQ j
    have := EY.dlog _ f hQ.2.1 (Fin.cast (by rw [hK]) j)
    rw [castMat_mulVec hK _ (fun l => coeff l f)]
    exact this
  · intro D f hQ j
    exact EL.dlog hQ.1 j
  · intro D f hQ j
    have := ER.dlog hQ.2.2 (Fin.cast (by rw [hR]) j)
    rw [castMat_mulVec hR _ (fun l => coeff l f)]
    exact this

/-- **`lem:free-action` at every head of the incident child.**  `EY` is either a non-terminal child
(`a < M`, exact derivative) or the terminal child (`Strip.dlog_terminal_small`). -/
theorem free_action_of_end_data_all {S : ℕ+} {c r fpr : Lambda} (hf : Prime fpr)
    (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars)
    {p a m : ℕ} (EL ER : EndData p a) (EY : EndData p a ⊕ TermData fpr p a)
    (hK : (childOf hf EY).n = EL.ω.width) (hR : ER.ω.width = EL.ω.width)
    (hw : a * p + (EL.ω.width + 1) ≤ m + 1) {W : LambdaField⟦X⟧}
    {CH IH : Finset (Fin (m + 1))} {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hLH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (lH : Fin.last m ∉ IH) (cH : IsCut LH (a * p + (EL.ω.width + 1)))
    (h0Y : constantCoeff (childOf hf EY).U = 1) (h0L : constantCoeff EL.signal = 1)
    (h0R : constantCoeff ER.signal = 1)
    (hloc : LocSeries fpr (a * p + EL.ω.width) (unitU m LH jtSeries) ∧
      LocSeries fpr (a * p + EL.ω.width) (childOf hf EY).U ∧
      LocSeries fpr (a * p + EL.ω.width) EL.signal ∧
      LocSeries fpr (a * p + EL.ω.width) ER.signal)
    (hnb : SmallSeries fpr (a * p + EL.ω.width)
      (unitU m LH jtSeries * (childOf hf EY).U - EL.signal * ER.signal))
    (A : Matrix (Fin (EL.ω.width + 1)) (Fin (EL.ω.width + 1)) LambdaField) (α : LambdaField)
    (htwo : A + castMat hK (childOf hf EY).Bm - neutralHead EL.ω EL.R p a -
      castMat hR (neutralHead ER.ω ER.R p a) = α • E0 EL.ω.width W)
    (hdir : ∀ x : Fin (EL.ω.width + 1) → Lambda, rhoRow EL.ω.width W ⬝ᵥ lamVec x = 0 →
      ∃ (D : DerOn LambdaField) (f : LambdaField⟦X⟧),
        Direction fpr m (a * p) (lamVec x) D f ∧ EL.Dir D f ∧
          (childOf hf EY).Dir D f ∧ ER.Dir D f)
    (hfree : ∀ x : Fin (EL.ω.width + 1) → Lambda, rhoRow EL.ω.width W ⬝ᵥ lamVec x = 0 →
      ∀ j : Fin (EL.ω.width + 1),
      LetterFree S ((neutralHead EL.ω EL.R p a *ᵥ lamVec x) j +
        (castMat hR (neutralHead ER.ω ER.R p a) *ᵥ lamVec x) j -
        (Operators.blk (projOp m LH jtSeries) (a * p) (a * p) (EL.ω.width + 1) *ᵥ lamVec x) j -
        (castMat hK (childOf hf EY).Bm *ᵥ lamVec x) j)) :
    AgreesOnR0 W A (Operators.blk (projOp m LH jtSeries) (a * p) (a * p) (EL.ω.width + 1)) :=
  free_action_of_child hf hfe hc hcS hr EL ER (childOf hf EY) hK hR hw hLH h0H lH cH h0Y h0L h0R hloc
    hnb A α htwo hdir hfree

end SkewRestorationClock.Compensation
