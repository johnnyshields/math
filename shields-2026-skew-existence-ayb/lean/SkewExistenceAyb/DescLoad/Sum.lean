/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.Cover
import SkewExistenceAyb.DescLoad.Conj
import SkewExistenceAyb.DescLoad.Cutoff

/-!
# The covering sum of `eq:last-cutoff`

`Φ_t(l, u₀) = 0` for `t > e`: the strict entries are expanded over their positive coverings, and
each full sum is zero by `eq:negative-conjugation` on the turn of the covering.
-/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.ForceInputs
open PowerSeries (coeff)

variable {F B : Diagram} {N : ℕ}

/-- The comparison of the turns `F*`, `B*`. -/
theorem turnedPair (h : Coequal F B N) : Coequal (rotate F) (rotate B) N :=
  ⟨isConnectedSkew_rotate h.left, isConnectedSkew_rotate h.right,
    by rw [cellSchur_rotate, cellSchur_rotate, h.schur], h.span_leftT⟩

/-- **The turned comparison has the matrix `Y`**: `[C_{B*} - C_{F*}]_{ij} = [C_F - C_B]_{ij}`
for `j ≥ 1`. -/
theorem turned_rx (h : Coequal F B N) (unit : wS h.left = wS h.right) (i j : ℕ) (j0 : 0 < j) :
    (turnedPair h).rx i j = pairY h.left h.right h.span_left h.span_right i j := by
  by_cases jN : j ≤ N
  swap
  · rw [Coequal.rx_top _ _ (by omega), pairY, ent, dite_eq_right (by omega)]
  by_cases iN : i ≤ N
  swap
  · rw [pairY, ent, dite_eq_right (by omega), Coequal.rx, ent, dite_eq_right (by omega)]
  have i1 : i < N + 1 := by omega
  have j1 : j < N + 1 := by omega
  have turn := kernelEntry_turn_sub h.left h.right h.span_left h.span_right
    h.span_leftT h.span_rightT unit iN j0 jN
  have e₁ : (turnedPair h).rx i j
      = kernelEntry (isConnectedSkew_rotate h.right) h.span_rightT i j
        - kernelEntry (isConnectedSkew_rotate h.left) h.span_leftT i j := by
    have n1 : N - j < N + 1 := by omega
    unfold Coequal.rx Coequal.xM kernelEntry
    rw [ent_of_lt _ i1 n1, ent_of_lt _ i1 n1, ent_of_lt _ i1 n1]
    rfl
  have e₂ : pairY h.left h.right h.span_left h.span_right i j
      = kernelEntry h.left h.span_left i j - kernelEntry h.right h.span_right i j := by
    rw [pairY, ent_of_lt _ i1 j1]
    rfl
  rw [e₁, e₂]
  linear_combination -turn

/-- A reach bound on `Y` bounds the reach of the turned comparison. -/
theorem turned_reach (h : Coequal F B N) (unit : wS h.left = wS h.right) {e : ℕ}
    (reach : ∀ i k, i + e < k → pairY h.left h.right h.span_left h.span_right i k = 0) :
    (turnedPair h).ReachLE e := by
  intro i j _ jN ij
  have rx := turned_rx h unit i (N - j) (by omega)
  rw [reach i (N - j) (by omega), Coequal.rx, show N - (N - j) = j by omega] at rx
  exact rx

/-- **The transfer to the turn**, for one covering `[a, b]` of `F` with word `D` and `z = R + n`.
There is an item of the turned comparison at `a'`, of the same width and with the gauge
`U_{D*} / U_{F*}` of the covering, on which the first difference of `Φ_t(l, u₀)` reads: with
`i₀ = z - b`, `I₀ = l - i₀`, `Y_{R+l, R+t+i₀+s} = Y_{a'+I₀, a'+t+s}` for `s ≤ I₀ + e - t`. -/
def Turns (h : Coequal F B N) (R n e t l a b : ℕ) (D : Diagram) (hD : IsConnectedSkew D) : Prop :=
  ∃ a', Nest (turnedPair h) a' (b - a) (coverGauge h.left hD) ∧
    ∀ s ≤ l + e - t - (R + n - b),
      pairY h.left h.right h.span_left h.span_right (R + l) (R + t + (R + n - b) + s)
        = pairY h.left h.right h.span_left h.span_right (a' + (l - (R + n - b))) (a' + t + s)

/-- **The covering sum of `eq:last-cutoff`**: `Φ_t(l, u₀) = 0` for `t > e`.  `Y` of reach `e`,
a cut before `z = R + n`, `u₀ + l + e < n`.  Given the period `z` of `Y` on the rows used
(`shift`) and, on every positive covering that contributes, the transfer `Turns`. -/
theorem covering_sum (h : Coequal F B N) (unit : wS h.left = wS h.right) {e R n u₀ l t : ℕ}
    (small : u₀ + l + e < n) (et : e < t) (top : R + n ≤ N)
    (reach : ∀ i k, i + e < k → pairY h.left h.right h.span_left h.span_right i k = 0)
    (cut : IsCut F (R + n - 1))
    (shift : ∀ m ≤ l, pairY h.left h.right h.span_left h.span_right (R + n + m) (R + n + t)
      = pairY h.left h.right h.span_left h.span_right m t)
    (turns : ∀ a b D (c : Cover F a b D), a ≤ R + u₀ → R + n ≤ b + (l + e - t) →
      Turns h R n e t l a b D c.connected) :
    phi (kernelEntry h.left h.span_left) (pairY h.left h.right h.span_left h.span_right)
      R n e t l u₀ = 0 := by
  set Y := pairY h.left h.right h.span_left h.span_right with hY
  obtain ⟨ι, _, a, b, D, cov, σ, expand⟩ := cover_expansion N F h.left h.span_left
  set g : ι → PowerSeries HField := fun κ => coverGauge h.left (cov κ).connected with hg
  set T : ℕ → HField := fun i => Y (R + l) (R + t + i) - Y (R + n + l - i) (R + n + t) with hT
  have row : ∀ i ∈ Icc 1 (l + e - t), kernelEntry h.left h.span_left (R + u₀) (R + n - i) * T i
      = ∑ κ, σ κ (R + u₀) * (if a κ ≤ R + u₀ ∧ R + n - i ≤ b κ
          then coeff (b κ - (R + n - i)) (g κ) * T i else 0) := by
    intro i hi
    rw [mem_Icc] at hi
    rw [expand (R + u₀) (R + n - i) (by omega) (by omega), sum_mul]
    refine sum_congr rfl fun κ _ => ?_
    split_ifs
    · rw [mul_assoc]
    · rw [zero_mul, mul_zero]
  change ∑ i ∈ Icc 1 (l + e - t), kernelEntry h.left h.span_left (R + u₀) (R + n - i) * T i = 0
  rw [sum_congr rfl row, sum_comm]
  refine sum_eq_zero fun κ _ => ?_
  rw [← mul_sum]
  refine mul_eq_zero_of_right _ ?_
  by_cases ha : a κ ≤ R + u₀
  swap
  · exact sum_eq_zero fun i _ => ite_eq_right fun c => ha c.1
  have bnd := (cov κ).bounds
  -- the covering does not cross the cut before `z`
  have bz : b κ ≤ R + n - 1 := by
    by_contra c
    exact (cov κ).no_cut (R + n - 1) (by omega) (by omega) cut
  set i₀ := R + n - b κ with hi₀
  by_cases far : l + e - t < i₀
  · refine sum_eq_zero fun i hi => ite_eq_right fun c => ?_
    rw [mem_Icc] at hi
    have := c.2
    omega
  set w := l + e - t - i₀ with hw
  set I₀ := l - i₀ with hI₀
  obtain ⟨a', nest, transfer⟩ := turns _ _ _ (cov κ) ha (by omega)
  have rT := turned_reach h unit reach
  have conj := nest.conj rT I₀ t (by omega) et
  have rx : ∀ i j, 0 < j → (turnedPair h).rx i j = Y i j := fun i j j0 =>
    turned_rx h unit i j j0
  have lN : I₀ ≤ N := by
    have := (cov κ).bounds
    have := h.span_left
    omega
  have wN : w + 1 ≤ N + 1 := by
    have := h.span_left
    omega
  -- the two sides of the conjugation, over `s ≤ w`
  have left : ∑ u ∈ range (N + 1), coeff u (g κ) * (turnedPair h).rx (a' + I₀) (a' + t + u)
      = ∑ s ∈ range (w + 1), coeff s (g κ) * Y (a' + I₀) (a' + t + s) := by
    refine ((sum_subset (range_mono wN) fun s _ out => ?_).symm).trans
      (sum_congr rfl fun s _ => by rw [rx _ _ (by omega)])
    rw [mem_range] at out
    rw [rx _ _ (by omega), reach _ _ (by omega), mul_zero]
  have right : ∑ p ∈ range (I₀ + 1), coeff (I₀ - p) (g κ) * (turnedPair h).rx p t
      = ∑ s ∈ range (w + 1), coeff s (g κ) * Y (I₀ - s) t := by
    rw [← sum_range_reflect]
    have flip : ∀ s ∈ range (I₀ + 1),
        coeff (I₀ - (I₀ + 1 - 1 - s)) (g κ) * (turnedPair h).rx (I₀ + 1 - 1 - s) t
          = coeff s (g κ) * Y (I₀ - s) t := by
      intro s hs
      rw [mem_range] at hs
      rw [show I₀ + 1 - 1 - s = I₀ - s by omega, show I₀ - (I₀ - s) = s by omega,
        rx _ _ (by omega)]
    rw [sum_congr rfl flip]
    refine (sum_subset (range_mono (show w + 1 ≤ I₀ + 1 by omega)) fun s hs out => ?_).symm
    rw [mem_range] at hs out
    rw [reach _ _ (by omega), mul_zero]
  have zero : ∑ s ∈ range (w + 1), coeff s (g κ) * (Y (a' + I₀) (a' + t + s) - Y (I₀ - s) t)
      = 0 := by
    simp only [mul_sub, sum_sub_distrib]
    rw [← left, ← right, sub_eq_zero]
    exact conj
  -- the covering sum is this one
  refine Eq.trans ?_ zero
  have sub : Icc i₀ (l + e - t) ⊆ Icc 1 (l + e - t) := Icc_subset_Icc (by omega) le_rfl
  rw [← sum_subset sub fun i hi out => ite_eq_right fun c => by
    rw [mem_Icc] at hi out
    have := c.2
    omega]
  refine sum_nbij' (fun i => i - i₀) (fun s => i₀ + s) (fun i hi => ?_) (fun s hs => ?_)
    (fun i hi => ?_) (fun s _ => by omega) fun i hi => ?_
  · simp only [mem_Icc, mem_range] at hi ⊢
    omega
  · simp only [mem_Icc, mem_range] at hs ⊢
    omega
  · simp only [mem_Icc] at hi
    omega
  · rw [mem_Icc] at hi
    obtain ⟨s, rfl⟩ : ∃ s, i = i₀ + s := ⟨i - i₀, by omega⟩
    have sw : s ≤ w := by omega
    rw [ite_eq_left (show a κ ≤ R + u₀ ∧ R + n - (i₀ + s) ≤ b κ from ⟨ha, by omega⟩),
      show b κ - (R + n - (i₀ + s)) = s by omega, show i₀ + s - i₀ = s by omega]
    refine congrArg (coeff s (g κ) * ·) ?_
    change Y (R + l) (R + t + (i₀ + s)) - Y (R + n + l - (i₀ + s)) (R + n + t) = _
    have moved : ∀ s ≤ w, Y (R + l) (R + t + i₀ + s) = Y (a' + I₀) (a' + t + s) := transfer
    rw [← Nat.add_assoc (R + t) i₀ s, moved s sw,
      show R + n + l - (i₀ + s) = R + n + (I₀ - s) by omega, shift _ (by omega)]

/-- **`eq:last-cutoff`** with the covering sum proved.  As `last_cutoff`, with the sum
`Φ_t(l, u₀)` replaced by the period `z` of `Y` and the transfer of each covering to the turn. -/
theorem last_cutoff_of_turns (h : Coequal F B N) (unit : wS h.left = wS h.right)
    {e s R n u₀ l δ c : ℕ} {α Γ : HField}
    (small : u₀ + l + e < n) (vδ : u₀ + e < δ) (l0 : 0 < l) (ns : n ≤ s) (top : s + R + n ≤ N)
    (topz : R + n + (R + l) + e ≤ N)
    (reach : ∀ i k, i + e < k → pairY h.left h.right h.span_left h.span_right i k = 0)
    (headF : Heading h.left h.span_left h.span_leftT s R n u₀ l)
    (headB : Heading h.right h.span_right h.span_rightT s R n u₀ l)
    (turn : ∀ w ∈ Icc 1 (n - 1),
      kernelEntry (isConnectedSkew_rotate h.right) h.span_rightT (R + l) (R + w)
        = kernelEntry h.left h.span_left (R + l) (R + w))
    (transfer : ∀ i, δ ≤ i → i ≤ R + l + e →
      pairY h.left h.right h.span_left h.span_right (R + n + (R + l)) (R + n + i)
        = pairY h.left h.right h.span_left h.span_right (R + l) i)
    (shift : ∀ t, δ ≤ t → ∀ m ≤ l,
      pairY h.left h.right h.span_left h.span_right (R + n + m) (R + n + t)
        = pairY h.left h.right h.span_left h.span_right m t)
    (turns : ∀ t, δ ≤ t → ∀ a b D (c : Cover F a b D), a ≤ R + u₀ → R + n ≤ b + (l + e - t) →
      Turns h R n e t l a b D c.connected)
    (c0 : c ≠ 0) (Γ0 : Γ ≠ 0) (lowΓ : Γ ∈ lettersBefore (R + n + δ))
    (edge : -pairY h.left h.right h.span_left h.span_right (R + n + (R + l)) (R + n - u₀)
        - -pairY h.left h.right h.span_left h.span_right (s + R + u₀) (s - l)
      = (c : HField) * α * Γ) :
    α ∈ lettersBefore (R + n + δ) :=
  last_cutoff h.left h.right h.span_left h.span_right h.span_leftT h.span_rightT unit small vδ l0
    ns top topz reach headF headB turn transfer
    (fun t δt _ => covering_sum h unit small (by omega) (by omega) reach headF.cutz (shift t δt)
      (turns t δt)) c0 Γ0 lowΓ edge

end SkewExistenceAyb.DescLoad
