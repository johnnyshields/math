/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryPinchConsumer
import SkewRestorationBash.OrdinaryBalancedPrivateResidues

/-!
# Placed copies translate between two equal literal windows

If the closed words of a connected diagram agree on two windows of the same length and the height
is equal at their starts, the height is equal throughout, so the square cuts in the two windows
agree.  A complete placed copy of a prime inside one window is therefore a complete placed copy at
the translated position of the other.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing

/-- **Equal words give equal heights.**  If the words agree on `[a, a + d)` and on `[b, b + d)`
and the heights agree just before the two windows, they agree throughout. -/
theorem hwd_window_transport {D : Diagram} {a b d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h0 : hwd D ((a : ℤ) - 1) = hwd D ((b : ℤ) - 1))
    (hw : ∀ x < d, Xw D ((a + x : ℕ) : ℤ) = Xw D ((b + x : ℕ) : ℤ) ∧
      Yw D ((a + x : ℕ) : ℤ) = Yw D ((b + x : ℕ) : ℤ)) :
    ∀ u ≤ d, hwd D ((a : ℤ) + u - 1) = hwd D ((b : ℤ) + u - 1) := by
  intro u
  induction u with
  | zero => intro _; simpa using h0
  | succ u ih =>
    intro hu
    have h1 := ih (by omega)
    have h2 := hwd_succ D (k := (a : ℤ) + u - 1) (by omega)
    have h3 := hwd_succ D (k := (b : ℤ) + u - 1) (by omega)
    have e1 : (a : ℤ) + u - 1 + 1 = ((a + u : ℕ) : ℤ) := by push_cast; ring
    have e2 : (b : ℤ) + u - 1 + 1 = ((b + u : ℕ) : ℤ) := by push_cast; ring
    have e3 : (a : ℤ) + ((u + 1 : ℕ) : ℤ) - 1 = (a : ℤ) + u - 1 + 1 := by push_cast; ring
    have e4 : (b : ℤ) + ((u + 1 : ℕ) : ℤ) - 1 = (b : ℤ) + u - 1 + 1 := by push_cast; ring
    rw [e3, e4, h2, h3, h1]
    rw [e1, e2] at *
    have := hw u (by omega)
    rw [this.1, this.2]

/-- **A placed copy translates.**  A complete placed private copy of `π` whose span lies inside a
window `[a, a + d)`, with equal words on `[a, a + d)` and `[b, b + d)` and equal height before the
two windows, is a complete placed private copy at the position `i - a + b`. -/
theorem placed_private_translate {N : ℕ} (R : NoTailRead N) (hR : IsConnectedSkew R.diagram)
    (π : Lambda) {a b d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h0 : hwd R.diagram ((a : ℤ) - 1) = hwd R.diagram ((b : ℤ) - 1))
    (hw : ∀ x < d, Xw R.diagram ((a + x : ℕ) : ℤ) = Xw R.diagram ((b + x : ℕ) : ℤ) ∧
      Yw R.diagram ((a + x : ℕ) : ℤ) = Yw R.diagram ((b + x : ℕ) : ℤ))
    {i j : Fin (N + 1)} (hai : a ≤ i.val) (hjd : j.val + 1 ≤ a + d)
    (i' j' : Fin (N + 1)) (hi' : i'.val + a = i.val + b) (hj' : j'.val + a = j.val + b)
    (hpl : OrdinaryPlacedPrivatePrime R i j π) :
    OrdinaryPlacedPrivatePrime R i' j' π := by
  obtain ⟨U, hU, hπ, hj, cL, cR, hWords⟩ := hpl
  have hT := hwd_window_transport (D := R.diagram) ha hb h0 hw
  have hspan : (span R.diagram : ℤ) = ((N + 1 : ℕ) : ℤ) := by
    rw [SkewRibbonPeriod.span_eq_xi_zero hR]; exact R.top
  have hjN : j.val < span R.diagram := by omega
  have hjsN : j'.val < span R.diagram := by omega
  have hi0 : 0 < i.val := by omega
  have hcut : ∀ u : ℕ, a + u ≤ j.val + 1 → 0 < a + u → a + u ≤ a + d → b + u ≤ span R.diagram →
      (HasPhysicalSquareCutBefore R.diagram (a + u) ↔
        HasPhysicalSquareCutBefore R.diagram (b + u)) := by
    intro u hu hu0 hud hbs
    have e1 : a + u = (a + u - 1) + 1 := by omega
    have e2 : b + u = (b + u - 1) + 1 := by omega
    rw [e1, e2, physical_square_cut_after_iff_word_height hR (by omega),
      physical_square_cut_after_iff_word_height hR (by omega)]
    have := hT u (by omega)
    have f1 : (((a + u - 1 : ℕ)) : ℤ) = (a : ℤ) + u - 1 := by omega
    have f2 : (((b + u - 1 : ℕ)) : ℤ) = (b : ℤ) + u - 1 := by omega
    rw [f1, f2, this]
  refine ⟨U, hU, hπ, ?_, ?_, ?_, ?_⟩
  · omega
  · have := (hcut (i.val - a) (by omega) (by omega) (by omega) (by omega))
    have e1 : a + (i.val - a) = i.val := by omega
    have e2 : b + (i.val - a) = i'.val := by omega
    rw [e1, e2] at this
    exact this.mp cL
  · have := (hcut (j.val + 1 - a) (by omega) (by omega) (by omega) (by omega))
    have e1 : a + (j.val + 1 - a) = j.val + 1 := by omega
    have e2 : b + (j.val + 1 - a) = j'.val + 1 := by omega
    rw [e1, e2] at this
    exact this.mp cR
  · intro k hk
    have hk' := hWords k hk
    have hx := hw (i.val + k - a) (by omega)
    have e1 : a + (i.val + k - a) = i.val + k := by omega
    have e2 : b + (i.val + k - a) = i'.val + k := by omega
    rw [e1, e2] at hx
    exact ⟨hx.1.symm.trans hk'.1, hx.2.symm.trans hk'.2⟩

/-- **Equal words give equal heights, backwards.**  If the words agree on `[a, a + d)` and on
`[b, b + d)` and the heights agree at the last positions of both windows, they agree at every
position of the windows. -/
theorem hwd_window_transport_back {D : Diagram} {a b d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h1 : hwd D ((a : ℤ) + d - 1) = hwd D ((b : ℤ) + d - 1))
    (hw : ∀ x < d, Xw D ((a + x : ℕ) : ℤ) = Xw D ((b + x : ℕ) : ℤ) ∧
      Yw D ((a + x : ℕ) : ℤ) = Yw D ((b + x : ℕ) : ℤ)) :
    ∀ u ≤ d, hwd D ((a : ℤ) + u - 1) = hwd D ((b : ℤ) + u - 1) := by
  have key : ∀ e, e ≤ d → hwd D ((a : ℤ) + (d - e : ℕ) - 1) = hwd D ((b : ℤ) + (d - e : ℕ) - 1) := by
    intro e
    induction e with
    | zero => intro _; simpa using h1
    | succ e ih =>
      intro he
      have h2 := ih (by omega)
      have e1 : (a : ℤ) + ((d - e : ℕ) : ℤ) - 1 = (a : ℤ) + ((d - (e + 1) : ℕ) : ℤ) - 1 + 1 := by
        omega
      have e2 : (b : ℤ) + ((d - e : ℕ) : ℤ) - 1 = (b : ℤ) + ((d - (e + 1) : ℕ) : ℤ) - 1 + 1 := by
        omega
      have h3 := hwd_succ D (k := (a : ℤ) + ((d - (e + 1) : ℕ) : ℤ) - 1) (by omega)
      have h4 := hwd_succ D (k := (b : ℤ) + ((d - (e + 1) : ℕ) : ℤ) - 1) (by omega)
      have hx := hw (d - (e + 1)) (by omega)
      have f1 : (a : ℤ) + ((d - (e + 1) : ℕ) : ℤ) - 1 + 1 = ((a + (d - (e + 1)) : ℕ) : ℤ) := by
        push_cast; ring
      have f2 : (b : ℤ) + ((d - (e + 1) : ℕ) : ℤ) - 1 + 1 = ((b + (d - (e + 1)) : ℕ) : ℤ) := by
        push_cast; ring
      rw [e1, e2, h3, h4, f1, f2, hx.1, hx.2] at h2
      linarith
  intro u hu
  have := key (d - u) (by omega)
  have e : d - (d - u) = u := by omega
  rw [e] at this
  exact this

end SkewRestorationBash
