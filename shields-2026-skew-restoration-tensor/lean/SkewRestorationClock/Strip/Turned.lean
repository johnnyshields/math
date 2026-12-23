/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/Turned.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Strip.Band
import SkewRestorationClock.Strip.Bounds
import SkewRestorationClock.Domino.RotateStrip
import SkewRestorationClock.Words.Transform
import SkewGluing.Invariance

/-!
# The strip formula of the turned board

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`sec:windows`,
`lem:strip`): "Put `Γ_L = γ_L γ_{L^*}`, using the transported row strip in the other direction."

The turned board `antiT L` of a connected diagram `B` is the board of its half-turn `B*`
(`unitU_rotate`), and `(ω ∘ A)* = ω* ∘ A*` (`rotate_compose`).  Hence the strip formula for the
turned board of `ω ∘_ω E`, with the row `R*`, is `strip_formula` for the mark `ω*` and the outers
`A*`, `R*` (`strip_formula_turned`).  A row outer turns to a row outer
(`wordY_rotate_row`).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino PowerSeries

/-- The signal of the half-turn is that of the turned board. -/
theorem diagU_rotate {D : Diagram} (hD : IsConnectedSkew D) :
    diagU (rotate D) = unitU (Prof.span (cellProfile D).2) (antiT (bdL D)) jtSeries := by
  unfold diagU
  rw [cellProfile_rotate hD]
  exact unitU_rotate _

/-- A row outer turns to a row outer. -/
theorem wordY_rotate_row {R : Diagram} (hR : IsConnectedSkew R) {N : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) :
    ∀ i, 1 ≤ i → i ≤ N → wordY (rotate R) i = 0 := by
  intro i hi1 hiN
  rw [wordY_rotate hR (by omega), hspR]
  rcases Nat.eq_zero_or_pos (N - i) with h0 | hpos
  · rw [h0, wordX_zero]
  · have hlt : N - i < N := by omega
    obtain ⟨k, hk⟩ : ∃ k, N - i = k + 1 := ⟨N - i - 1, by omega⟩
    have h1 := heightB_row hR hspR hRrow (j := k + 1) (by omega)
    have h2 := heightB_row hR hspR hRrow (j := k) (by omega)
    have h3 : heightB R (k + 1) = heightB R k + (wordY R (k + 1) - wordX R (k + 1)) :=
      wordHeight_succ _ _ _
    have h4 := hRrow (k + 1) (by omega) (by omega)
    rw [hk]
    omega

variable {ω : MarkedInner} {s' t' p : ℕ}

/-- **`strip_formula` for the turned board.**  For the half-turned mark `ω*` and the outers `A*`,
`R*` the strip formula is a statement on the turned boards of `ω ∘ A` and `ω ∘ R`. -/
theorem strip_formula_turned (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.rotate.HasPhases s' t') {A R : Diagram} (hA : IsConnectedSkew A)
    (hR : IsConnectedSkew R) {m N : ℕ} (hspA : span A = m) (hspR : span R = N) (hmN : m ≤ N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {l Hc : LambdaField⟦X⟧}
    (hσ : coeff s' (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) ≠ 0)
    (hHc : ∀ i, coeff i Hc = coeff (i * p + s')
        (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) /
      coeff s' (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)))
    (hl0 : coeff 0 l = 1)
    (hlY : ∀ j, 1 ≤ j → j < m → wordY (rotate A) j = 0 → coeff j l = 0)
    (hlX : ∀ j, j < m → wordX (rotate A) j = 1 → coeff j (Hc * l) = 0) :
    ∀ n, n < m * p →
      coeff n (unitU (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A)))
        jtSeries) = coeff n (unitU (Prof.span (cellProfile (ω.compose R)).2)
        (antiT (bdL (ω.compose R))) jtSeries * gridExpand p l) := by
  have hωr : ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  have hpr : ω.rotate.period = p := by rw [MarkedInner.period_rotate]; exact hp
  have hAr : IsConnectedSkew (rotate A) := isConnectedSkew_rotate hA
  have hRr : IsConnectedSkew (rotate R) := isConnectedSkew_rotate hR
  have key := strip_formula hωr hpr hf hph hAr hRr (by rw [span_rotate]; exact hspA)
    (by rw [span_rotate]; exact hspR) hmN (wordY_rotate_row hR hspR hRrow) hσ hHc hl0 hlY hlX
  have hCA := hω.isConnectedSkew_compose hA
  have hCR := hω.isConnectedSkew_compose hR
  rw [MarkedInner.rotate_compose hA.2.1 ω, MarkedInner.rotate_compose hR.2.1 ω, diagU_rotate hCA, diagU_rotate hCR] at key
  exact key

end SkewRestorationClock.Strip
