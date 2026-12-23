/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2EndData.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Compensation.Comp2StripConcrete
import SkewRestorationClock.Strip.Instances

/-!
# `lem:free-action` with the strip data of the three signals

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two lifts of the same local input»
(`lem:free-action`): "The two source ends give `-(A' + B') v` on this shifted head ... the opposite
selected child on the left gives `-B v`."

`EndData p a` collects the static hypotheses of `Strip.dlog_end_neutral` for one signal
`diagU (ω.compose A)` against the row strip `R`: a legal mark of pitch `p` with phases, connected outer
`A` of span `M > a ≥ 1` and row outer `R` of span `N > M`, the port signals `σ`, `σ'` and the coarse
letters `c`, `c'`, and the padded inverse of the coarse board.  `EndData.Dir D f` is the dynamic part
on a direction `(D, f)`: the variation on the strip board, the vanishing of `f` below `a p`, and
`Γ (𝓗 f) = z^{ap} b ρ(z^p)` for some `b` (degree at most `w`, `b_w = 0`) and `ρ`.
`EndData.dlog` is `Strip.dlog_end_neutral`: on the head degrees, the logarithmic derivative of the
signal is `-(neutralHead ω R p a x)_j`, `x` the head of `f`.

`free_action_of_end_data` takes the data `EL`, `EY`, `ER` of the left source end (through `E`), the
opposite child (through `K`, with `Γ_K`) and the turned source end (`ω.rotate`, `rotate R`), whose neutral
heads are `A'`, `B`, `B'`, and applies `free_action_of_strip` with `Q := EL.Dir ∧ EY.Dir ∧ ER.Dir`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Windows
  SkewRestorationClock.Grid PowerSeries Matrix

/-- The static hypotheses of `Strip.dlog_end_neutral`. -/
structure EndData (p a : ℕ) where
  ω : MarkedInner
  s : ℕ
  t : ℕ
  s' : ℕ
  t' : ℕ
  A : Diagram
  R : Diagram
  M : ℕ
  N : ℕ
  c : LambdaField⟦X⟧
  c' : LambdaField⟦X⟧
  hω : ω.IsLegal
  hp : ω.period = p
  hf2 : 2 ≤ p
  hph : ω.HasPhases s t
  hph' : ω.rotate.HasPhases s' t'
  hA : IsConnectedSkew A
  hR : IsConnectedSkew R
  hspA : span A = M
  hspR : span R = N
  hMN : M < N
  hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0
  hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0
  hHc : ∀ i, coeff i c = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
    coeff s (diagSignal (ω.compose R) (xPortLabel ω.case))
  hσ' : coeff s' (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) ≠ 0
  hHc' : ∀ i, coeff i c' = coeff (i * p + s')
      (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) /
    coeff s' (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case))
  Lc : Matrix (Fin (Prof.span (cellProfile A).2 + 1)) (Fin (Prof.span (cellProfile A).2 + 1))
    LambdaField
  hLc : IsPaddedInverse (mulMat (Prof.span (cellProfile A).2) c) Lc
    (Finset.univ.image (Prof.properCol (cellProfile A).2))
    (Finset.univ.image (Prof.properRow (cellProfile A).2))
  ha : 1 ≤ a
  haM : a < M

/-- The signal of the end `A ∘_ω E`. -/
noncomputable def EndData.signal {p a : ℕ} (E : EndData p a) : LambdaField⟦X⟧ :=
  diagU (E.ω.compose E.A)

/-- The dynamic hypotheses on a direction `(D, f)`. -/
def EndData.Dir {p a : ℕ} (E : EndData p a) (D : DerOn LambdaField) (f : LambdaField⟦X⟧) : Prop :=
  ∃ b ρ : LambdaField⟦X⟧, (∀ n, E.ω.width < n → coeff n b = 0) ∧ coeff E.ω.width b = 0 ∧
    (∀ n, n < a * p → coeff n f = 0) ∧
    IsVariation D (Prof.span (cellProfile (E.ω.compose E.R)).2) jtSeries f ∧
    ∀ n, n < E.N * p + E.ω.width → coeff n (gammaPair (E.ω.compose E.R) * (jtSeries * f)) =
      coeff n (X ^ (a * p) * b * gridExpand p ρ)

/-- **The logarithmic derivative of the signal of an end on a head.** -/
theorem EndData.dlog {p a : ℕ} (E : EndData p a) {D : DerOn LambdaField} {f : LambdaField⟦X⟧}
    (h : E.Dir D f) (j : Fin (E.ω.width + 1)) :
    coeff (a * p + (j : ℕ)) (E.signal⁻¹ * serD D E.signal) =
      -(neutralHead E.ω E.R p a *ᵥ fun i : Fin (E.ω.width + 1) => coeff (a * p + (i : ℕ)) f) j := by
  obtain ⟨b, ρ, hb, hbw, hf, hD, hΓ⟩ := h
  exact dlog_end_neutral E.hω E.hp E.hf2 E.hph E.hph' E.hA E.hR E.hspA E.hspR E.hMN E.hRrow E.hσ
    E.hHc E.hσ' E.hHc' E.hLc D E.ha E.haM hb hbw hf hD hΓ j

/-- **`lem:free-action` from the strip data of the three signals.**  `EL`: the left source end through
`E` (`A' = neutralHead`), `EY`: the opposite child through `K` (`B`, widths equal by `hK`), `ER`: the
turned source end (`ER.ω = ωE.rotate`, `ER.R = rotate RE`; `B'`, widths equal by `hR`).

Named inputs: `hnb`, `hloc` (the four signals regular at `fpr`), `hfree`, `htwo` (`eq:two-frames`,
`two_frames` from the initial/terminal sums and `Strip.NeutralOffFirstRow`), `hdir` (directions with
the strip hypotheses `EL.Dir ∧ EY.Dir ∧ ER.Dir` and the tangency `Direction` exist for every `x` in
`R_0`), `fpr = c X_S + r`.  The terminal head of the child (`a = M`) needs `Strip.dlog_terminal_small`
and is not covered by `EndData.haM : a < M`. -/
theorem free_action_of_end_data {S : ℕ+} {c r fpr : Lambda} (hf : Prime fpr)
    (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars)
    {p a m : ℕ} (EL EY ER : EndData p a) (hK : EY.ω.width = EL.ω.width)
    (hR : ER.ω.width = EL.ω.width)
    (hw : a * p + (EL.ω.width + 1) ≤ m + 1) {W : LambdaField⟦X⟧}
    {CH IH : Finset (Fin (m + 1))} {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hLH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (lH : Fin.last m ∉ IH) (cH : IsCut LH (a * p + (EL.ω.width + 1)))
    (h0Y : constantCoeff EY.signal = 1) (h0L : constantCoeff EL.signal = 1)
    (h0R : constantCoeff ER.signal = 1)
    (hloc : LocSeries fpr (a * p + EL.ω.width) (unitU m LH jtSeries) ∧
      LocSeries fpr (a * p + EL.ω.width) EY.signal ∧ LocSeries fpr (a * p + EL.ω.width) EL.signal ∧
      LocSeries fpr (a * p + EL.ω.width) ER.signal)
    (hnb : SmallSeries fpr (a * p + EL.ω.width)
      (unitU m LH jtSeries * EY.signal - EL.signal * ER.signal))
    (A : Matrix (Fin (EL.ω.width + 1)) (Fin (EL.ω.width + 1)) LambdaField) (α : LambdaField)
    (htwo : A + castMat hK (neutralHead EY.ω EY.R p a) - neutralHead EL.ω EL.R p a -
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
        (castMat hK (neutralHead EY.ω EY.R p a) *ᵥ lamVec x) j)) :
    AgreesOnR0 W A (Operators.blk (projOp m LH jtSeries) (a * p) (a * p) (EL.ω.width + 1)) := by
  refine free_action_of_strip hf hfe hc hcS hr hw hLH h0H lH cH h0Y h0L h0R hloc hnb A
    (castMat hK (neutralHead EY.ω EY.R p a)) (neutralHead EL.ω EL.R p a)
    (castMat hR (neutralHead ER.ω ER.R p a)) α htwo
    (fun D f => EL.Dir D f ∧ EY.Dir D f ∧ ER.Dir D f) ?_ ?_ ?_ ?_
    hfree
  · intro x hx
    obtain ⟨D, f, h1, h2⟩ := hdir x hx
    exact ⟨D, f, h1, h2⟩
  · intro D f hQ j
    have := EY.dlog hQ.2.1 (Fin.cast (by rw [hK]) j)
    rw [castMat_mulVec hK _ (fun l => coeff l f)]
    have h0 : coeff (a * p + (j : ℕ)) (EY.signal⁻¹ * serD D EY.signal) +
        (neutralHead EY.ω EY.R p a *ᵥ
          fun i : Fin (EY.ω.width + 1) => coeff (a * p + (i : ℕ)) f) (Fin.cast (by rw [hK]) j) = 0 := by
      rw [show coeff (a * p + (j : ℕ)) (EY.signal⁻¹ * serD D EY.signal) =
        coeff (a * p + ((Fin.cast (by rw [hK]) j : Fin (EY.ω.width + 1)) : ℕ))
          (EY.signal⁻¹ * serD D EY.signal) from rfl, this]
      ring
    rw [h0]; exact FSmall.zero hf
  · intro D f hQ j
    exact EL.dlog hQ.1 j
  · intro D f hQ j
    have := ER.dlog hQ.2.2 (Fin.cast (by rw [hR]) j)
    rw [castMat_mulVec hR _ (fun l => coeff l f)]
    exact this

end SkewRestorationClock.Compensation
