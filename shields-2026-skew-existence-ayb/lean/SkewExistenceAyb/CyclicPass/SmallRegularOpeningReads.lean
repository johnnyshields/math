/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.SmallRegularOpening

/-!
# Actual reads at the proper opening

The opening is the other reading `h.turn` of the same coequal pair.  Its normalized
proper entries are the negative of the corresponding physical opposite-list entries.
Only positive grades are periodically transferred; grade-zero private reads are separate.
-/

namespace SkewExistenceAyb.CyclicPass

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Layers SkewExistenceAyb.Closeout
  SkewExistenceAyb.Shifted
open PowerSeries (coeff X)

/-- The two already-used substitution implementations are the same physical array. -/
theorem small_reads_subst_eq {θ : PowerSeries HField} (M : ℕ → ℕ → HField) (a b : ℕ) :
    Slab.subst θ M a b = substXY (X * θ) M a b := by
  unfold Slab.subst substXY powC
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  ring

/-- This is the exact map from paper coordinates `[Y']_(b+k,b)` to the actual
positive-grade list `W_k(b)`; the sign comes from the true skew array. -/
theorem small_reads_rx_opposite {F G : Diagram} {N b k : ℕ} (h : Coequal F G N)
    (θ : PowerSeries HField) :
    substRx θ h.turn (b + k) b =
      -oppositeList (substXY (X * θ) (ent h.turn.xM)) N k b := by
  unfold substRx oppositeList
  rw [small_reads_subst_eq, substXY_skew (X * θ) (ent h.turn.xM) h.turn.ent_skew]

/-- Strict support at a genuine nonzero earlier carrier site forces the opening onto the
measured `p`-axis; `Q` is not postulated periodic merely because it is an opening. -/
theorem small_reads_owner_axis {M : ℕ → ℕ → HField} {N p Q m : ℕ}
    (strict : ∀ a b, a + b < N → M a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (fit : Q ≤ m) (hm : m < N) (active : M Q (m - Q) ≠ 0) : p ∣ Q :=
  (strict Q (m - Q) (by omega) active).1

/-- Physical `p`-step measurements iterate only through the fitted triangle. -/
theorem small_reads_period_translate {Y : ℕ → ℕ → HField} {N p t Q : ℕ}
    (fitPeriod : ∀ z b, 0 < z → z ≤ t → z + (b + p) ≤ N →
      oppositeList Y N z (b + p) = oppositeList Y N z b)
    (hQ : p ∣ Q) {k l : ℕ} (hk : 0 < k) (hkt : k ≤ t)
    (fit : k + (Q + l) ≤ N) :
    oppositeList Y N k (Q + l) = oppositeList Y N k l := by
  obtain ⟨q, rfl⟩ := hQ
  have iter : ∀ q, k + (l + q * p) ≤ N →
      oppositeList Y N k (l + q * p) = oppositeList Y N k l := by
    intro q
    induction q with
    | zero => intro _; simp
    | succ q ih =>
      intro hfit
      have e : l + (q + 1) * p = (l + q * p) + p := by ring
      rw [e, fitPeriod k _ hk hkt (by omega), ih (by omega)]
  have h := iter q (by nlinarith)
  have e : l + q * p = p * q + l := by ring
  rwa [e] at h

/-- The actual translated proper-entry comparison at the owner.  Its two reads are exactly
those of `small_opening_exceptional_zero`, with no independent opening array. -/
theorem small_reads_proper_transfer {F G : Diagram} {N p t Q L : ℕ}
    (h : Coequal F G N) (θ : PowerSeries HField)
    (fitPeriod : ∀ z b, 0 < z → z ≤ t → z + (b + p) ≤ N →
      oppositeList (substXY (X * θ) (ent h.turn.xM)) N z (b + p) =
        oppositeList (substXY (X * θ) (ent h.turn.xM)) N z b)
    (hQ : p ∣ Q) (endfit : Q + L < N) :
    ∀ k l, 0 < k → k ≤ t → l + k < L →
      substRx θ h.turn (Q + l + k) (Q + l) = substRx θ h.turn (l + k) l := by
  intro k l hk hkt hfit
  have e := small_reads_period_translate fitPeriod hQ hk hkt (l := l) (by omega)
  rw [show Q + l + k = (Q + l) + k by omega,
    small_reads_rx_opposite h θ, small_reads_rx_opposite h θ, e]

/-- The full-degree opposite condition on the physical substituted array supplies the raw
`ReachLE 0` needed for matching a proper opening; triangular invertibility is used on each
actual finite rectangle. -/
theorem small_reads_reach_of_substituted {F G : Diagram} {N : ℕ} (h : Coequal F G N)
    (θ : PowerSeries HField) (hθ : PowerSeries.constantCoeff θ = 1)
    (below : ∀ a b, a + b < N → substXY (X * θ) (ent h.turn.xM) a b = 0) :
    h.turn.ReachLE 0 := by
  intro a b ha hb hab
  have rect : ∀ i ≤ a, ∀ j ≤ b, Slab.subst θ (ent h.turn.xM) i j = 0 := by
    intro i hi j hj
    rw [small_reads_subst_eq]
    exact below i j (by omega)
  exact ((Slab.subst_vanishes_iff (Y := ent h.turn.xM) (a := a) (b := b) hθ).mp rect)
    a le_rfl b le_rfl

/-- The leading-cycle read is recovered from the actual private entries of the same opposite
array; the completed value is never read on a `d`-axis. -/
theorem small_reads_leading_private {F G : Diagram} {N p d Q L : ℕ}
    (h : Coequal F G N) (θ : PowerSeries HField) (F₀ : ℕ → HField) (hp : 0 < p)
    (hdp : d ∣ p) (B : ZMod d → HField)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b =
      oppositeList (substXY (X * θ) (ent h.turn.xM)) N 0 b)
    (step : ∀ b, b + p ≤ N → ¬ p ∣ b →
      oppositeList (substXY (X * θ) (ent h.turn.xM)) N 0 (b + p) =
        oppositeList (substXY (X * θ) (ent h.turn.xM)) N 0 b)
    (profile : ∀ b, 0 < b → b < N → (b < L ∨ Q < b ∧ b < Q + L) → ¬ d ∣ b →
      fittedCompletion (substXY (X * θ) (ent h.turn.xM)) N p F₀ 0 b = -B b) :
    ∀ b, 0 < b → b < N → (b < L ∨ Q < b ∧ b < Q + L) → ¬ d ∣ b →
      substRx θ h.turn b b = B b := by
  intro b hb hN hfit hoff
  have hoffp : ¬ p ∣ b := fun h => hoff (hdp.trans h)
  have actual := fittedCompletion_private F₀ hp base step b (by omega) hoffp
  have val := profile b hb hN hfit hoff
  have hx := small_reads_rx_opposite (b := b) (k := 0) h θ
  simp only [Nat.add_zero] at hx
  rw [hx, ← actual, val, neg_neg]

/-- End-to-end exceptional zero on the two genuine readings of one coequal pair.  The
remaining cycle and periodicity hypotheses are actual measured data, not arbitrary matching
between independently chosen coequal pairs. -/
theorem small_reads_exceptional_zero {F G : Diagram} {N p n d D i t Q L m : ℕ}
    (h : Coequal F G N) {θ : PowerSeries HField} (F₀ : ℕ → HField)
    (hθ : PowerSeries.constantCoeff θ = 1)
    (hD : 0 < D) (low : ∀ k < D, uA h.left k = uA h.right k)
    (ne : uA h.left D ≠ uA h.right D)
    (strict : ∀ a b, a + b < N → substXY (X * θ) (ent h.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (leading : ∀ a, a ≤ N → substXY (X * θ) (ent h.xM) a (N - a) ≠ 0 → d ∣ a)
    (hm : MinWeight (carrierList (substXY (X * θ) (ent h.xM)) N)
      (fittedCompletion (substXY (X * θ) (ent h.turn.xM)) N p F₀) n p)
    (hd : listPeriod (fittedCompletion (substXY (X * θ) (ent h.turn.xM)) N p F₀ 0) = d)
    (hdp : d ∣ p) (hi : i < d) (hn : 2 * n ≤ p) (h2 : 2 * d ≤ p)
    (place : i + n = D + t) (ht : 0 < t) (htn : t < n) (htd : t < d)
    (hfit : D + t ≤ N) (hDQ : D < Q)
    (below : ∀ a b, a + b < N → substXY (X * θ) (ent h.turn.xM) a b = 0)
    (pos : IsPositiveItem (wordX F) (wordY F) Q (Q + L))
    (wide : p ≤ L) (endfit : Q + L < N)
    (Qm : Q ≤ m) (mN : m < N) (active : substXY (X * θ) (ent h.xM) Q (m - Q) ≠ 0)
    (fitPeriod : ∀ z b, 0 < z → z ≤ t → z + (b + p) ≤ N →
      oppositeList (substXY (X * θ) (ent h.turn.xM)) N z (b + p) =
        oppositeList (substXY (X * θ) (ent h.turn.xM)) N z b)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b =
      oppositeList (substXY (X * θ) (ent h.turn.xM)) N 0 b)
    (step : ∀ b, b + p ≤ N → ¬ p ∣ b →
      oppositeList (substXY (X * θ) (ent h.turn.xM)) N 0 (b + p) =
        oppositeList (substXY (X * θ) (ent h.turn.xM)) N 0 b)
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (least : ∀ v, (∀ x, B (x + v) = B x) → v = 0)
    (profile : ∀ b, 0 < b → b < N → (b < L ∨ Q < b ∧ b < Q + L) → ¬ d ∣ b →
      fittedCompletion (substXY (X * θ) (ent h.turn.xM)) N p F₀ 0 b = -B b) :
    carrierList (substXY (X * θ) (ent h.xM)) N n i = 0 := by
  have hp : 0 < p := by omega
  have hQ : p ∣ Q := small_reads_owner_axis strict Qm mN active
  have reach := small_reads_reach_of_substituted h θ hθ below
  have read := small_reads_leading_private h θ F₀ hp hdp B base step profile
  have transfer := small_reads_proper_transfer h θ fitPeriod hQ endfit
  apply small_opening_exceptional_zero h h.turn hθ hD low ne strict leading hm hd hdp
    hi hn h2 place ht htn htd hfit hDQ reach pos wide endfit (hdp.trans hQ) B odd least read
  intro k l hk hkt hl hld hoff
  exact transfer k l hk hkt (by omega)

end SkewExistenceAyb.CyclicPass
