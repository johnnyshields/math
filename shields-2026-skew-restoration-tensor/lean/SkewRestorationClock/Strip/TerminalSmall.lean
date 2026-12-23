/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/TerminalSmall.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Strip.Terminal
import SkewRestorationClock.Compensation.Comp2HeadDlog

/-!
# The terminal head of a strip, modulo the prime

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two lifts of the same local input»
(`lem:free-action`): "an incident child has strip derivative by `eq:strip`, even at its terminal by
the vanishing correction and fixed monic."

`dlog_trial_head`: the logarithmic derivative of the trial `T = γ l(z^p)` on the head degrees
`a p + j` is `-(P_R[J, J] x)_j`.  `dlog_terminal_small`: at the terminal head, the signal's
logarithmic derivative plus `(P_R[J, J] x)_j` is small at a prime `f` as soon as `κ` is small at
`f` and the series factor of `dlog_terminal` has coefficients regular at `f`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows PowerSeries Matrix

/-- **The trial's logarithmic derivative on a head** is the head block of the strip's projection. -/
theorem dlog_trial_head {m₂ : ℕ} {L₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) LambdaField}
    {C₂ I₂ : Finset (Fin (m₂ + 1))} (h₀₂ : (0 : Fin (m₂ + 1)) ∉ C₂)
    (hL₂ : IsPaddedInverse (mulMat m₂ jtSeries) L₂ C₂ I₂) (hlast₂ : Fin.last m₂ ∉ I₂)
    {p : ℕ} (hp : 0 < p) {l : LambdaField⟦X⟧} (hl0 : coeff 0 l = 1)
    {D : DerOn LambdaField} {f : LambdaField⟦X⟧} (hD : IsVariation D m₂ jtSeries f)
    {a w : ℕ} (hw : w < p) (hwin : a * p + (w + 1) ≤ m₂ + 1)
    (hcut : IsCut L₂ (a * p + (w + 1))) (hf : ∀ l', l' < a * p → coeff l' f = 0)
    (j : Fin (w + 1)) (hDl : (j : ℕ) = 0 → coeff a (l⁻¹ * serD D l) = 0) :
    coeff (a * p + (j : ℕ)) ((unitU m₂ L₂ jtSeries * gridExpand p l)⁻¹ *
        serD D (unitU m₂ L₂ jtSeries * gridExpand p l)) =
      -(Operators.blk (projOp m₂ L₂ jtSeries) (a * p) (a * p) (w + 1) *ᵥ
        fun i : Fin (w + 1) => coeff (a * p + (i : ℕ)) f) j := by
  have hc2 : constantCoeff (unitU m₂ L₂ jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL₂.row_eq_zero 0 h₀₂)]; exact one_ne_zero
  have hl : constantCoeff l ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hl0]; exact one_ne_zero
  have hg : constantCoeff (gridExpand p l) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; simpa [gridExpand] using hl
  have hjw : (j : ℕ) ≤ w := Nat.lt_succ_iff.mp j.2
  rw [logDeriv_mul D hc2 hg, map_add]
  have hzero : coeff (a * p + (j : ℕ)) ((gridExpand p l)⁻¹ * serD D (gridExpand p l)) = 0 := by
    by_cases hj0 : (j : ℕ) = 0
    · rw [hj0, Nat.add_zero, coeff_logDeriv_gridExpand_mul hp D hl, hDl hj0]
    · refine coeff_logDeriv_gridExpand hp D hl ?_
      intro hdvd
      have := (Nat.dvd_add_right (Dvd.intro_left a rfl)).mp hdvd
      have := Nat.le_of_dvd (by omega) this
      omega
  rw [hzero, add_zero]
  exact dlog_head hL₂ h₀₂ hlast₂ hD hwin hcut hf j

/-- **Smallness of a correction.**  If `κ` is small at the prime `fpr` and the series factor has a
regular coefficient, the difference of the two logarithmic derivatives is small. -/
theorem fsmall_dlog_diff {fpr : Lambda} (hf : Prime fpr) {κ q d₁ d₂ : LambdaField}
    (hκ : FSmall fpr κ) (hq : Reg fpr q) (h : d₁ = d₂ - κ * q) : FSmall fpr (d₁ - d₂) := by
  have : d₁ - d₂ = -(κ * q) := by rw [h]; ring
  rw [this]
  have := FSmall.sub hf (FSmall.zero hf) (FSmall.mul_reg hf hκ hq)
  simpa using this


variable {ω : MarkedInner} {s t p : ℕ} {A R : Diagram} {M N : ℕ} {l c : LambdaField⟦X⟧}

/-- The series factor of the terminal correction (`dlog_terminal`). -/
noncomputable def terminalFactor (ω : MarkedInner) (p M : ℕ) (A R : Diagram)
    (l c : LambdaField⟦X⟧) (D : DerOn LambdaField) : LambdaField⟦X⟧ :=
  (X ^ ((M - 1) * p) * (diagU (ω.compose cell1) - diagU (ω.compose R))) *
    (diagU (ω.compose R) * gridExpand p l +
      PowerSeries.C (coeff M (c * l) / coeff 1 c) *
        (X ^ ((M - 1) * p) * (diagU (ω.compose cell1) - diagU (ω.compose R))))⁻¹ *
    ((diagU (ω.compose R) * gridExpand p l)⁻¹ * serD D (diagU (ω.compose R) * gridExpand p l))

/-- **The terminal head modulo a prime** (`lem:free-action`, dY at `a = t`).  With the hypotheses of
`dlog_terminal`, the head block `P_R[J, J]` of the strip, `κ = χ_A(c)/c_1` small at `fpr` and the
coefficients of the terminal factor regular at `fpr`, the log derivative of `U_{A∘L}` on the head
degrees `a p + j` equals `-(P_R[J, J] x)_j` modulo `fpr`. -/
theorem dlog_terminal_small (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    (hspA : span A = M) (hspR : span R = N) (hMN : M < N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0)
    (hHc : ∀ i, coeff i c = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)))
    (hl0 : coeff 0 l = 1) (hlY : ∀ j, 1 ≤ j → j < M → wordY A j = 0 → coeff j l = 0)
    (hlX : ∀ j, j < M → wordX A j = 1 → coeff j (c * l) = 0) (hlM : coeff M l = 0)
    (D : DerOn LambdaField) {f' : LambdaField⟦X⟧}
    (hDσ : D (coeff s (diagSignal (ω.compose R) (xPortLabel ω.case))) = 0)
    (hDχ : D (coeff M (c * l)) = 0)
    (hDH : ∀ n, n ≤ M * p + ω.width → coeff n (serD D jtSeries) = coeff n (jtSeries * f'))
    (hfs : ∀ n, n < p → coeff n f' = 0)
    {fpr : Lambda} (hfpr : Prime fpr)
    (hκ : FSmall fpr (algebraMap Lambda LambdaField 1 * (coeff M (c * l) / coeff 1 c)))
    {a : ℕ} (ha : 1 ≤ a) (hhead : a * p + ω.width ≤ M * p + ω.width)
    (hreg : ∀ n, Reg fpr (coeff n (terminalFactor ω p M A R l c D)))
    (hD2 : IsVariation D (Prof.span (cellProfile (ω.compose R)).2) jtSeries f')
    (hf3 : ∀ l', l' < a * p → coeff l' f' = 0)
    (hwin : a * p + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose R)).2 + 1)
    (hcut : IsCut (bdL (ω.compose R)) (a * p + (ω.width + 1)))
    (hDl : coeff a (l⁻¹ * serD D l) = 0)
    (j : Fin (ω.width + 1)) :
    FSmall fpr (coeff (a * p + (j : ℕ)) ((diagU (ω.compose A))⁻¹ * serD D (diagU (ω.compose A))) +
      (Operators.blk (projOp (Prof.span (cellProfile (ω.compose R)).2) (bdL (ω.compose R))
          jtSeries) (a * p) (a * p) (ω.width + 1) *ᵥ
        fun i : Fin (ω.width + 1) => coeff (a * p + (i : ℕ)) f') j) := by
  have hp0 : 0 < p := by omega
  have hC' := hω.isConnectedSkew_compose hR
  have hjw : (j : ℕ) ≤ ω.width := Nat.lt_succ_iff.mp j.2
  have hterm := dlog_terminal hω hp hf hph hA hR hspA hspR hMN hRrow hσ hHc hl0 hlY hlX hlM D hDσ
    hDχ hDH hfs (a * p + (j : ℕ)) (by omega)
  obtain ⟨hL₂, h₀₂, hlast₂⟩ := bdL_facts (ω.compose R)
  have htr := dlog_trial_head h₀₂ hL₂ hlast₂ hp0 hl0 hD2 (by
    have := hω.2.2.1.2
    have : (ω.width : ℤ) < p := by rw [← hp]; exact this
    exact_mod_cast this) hwin hcut hf3 j (fun _ => hDl)
  have hdiff := fsmall_dlog_diff hfpr (by simpa using hκ)
    (hreg (a * p + (j : ℕ))) hterm
  set X0 := coeff (a * p + (j : ℕ)) ((diagU (ω.compose A))⁻¹ * serD D (diagU (ω.compose A)))
  set T0 := coeff (a * p + (j : ℕ)) ((diagU (ω.compose R) * gridExpand p l)⁻¹ *
    serD D (diagU (ω.compose R) * gridExpand p l))
  have e : X0 + (blk (projOp (Prof.span (cellProfile (ω.compose R)).2) (bdL (ω.compose R))
      jtSeries) (a * p) (a * p) (ω.width + 1) *ᵥ
        fun i : Fin (ω.width + 1) => coeff (a * p + (i : ℕ)) f') j = X0 - T0 := by
    have htr' : T0 = _ := htr
    linear_combination htr'
  rw [e]
  exact hdiff

end SkewRestorationClock.Strip
