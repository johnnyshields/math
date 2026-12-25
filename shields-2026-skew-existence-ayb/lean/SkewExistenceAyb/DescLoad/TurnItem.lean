/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.Sum
import SkewExistenceAyb.Induction.Heights
import SkewExistenceAyb.Slab.Final

/-!
# The turned item of a positive covering

A positive covering `[a, b]` of `F`, nested ones included, turns to the positive items of `F*`
ending at `N - a`.  When its width exceeds the reach of `Y` the turned items are matched in the
comparison of the turns, and the composite gauge is `U_{D*} / U_{F*}`.  The transfer `Turns` of the
covering sum of `eq:last-cutoff` then reduces to one shift of `Y`, the same for every covering.
-/

namespace SkewExistenceAyb.DescLoad

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.ForceInputs

variable {A D : Diagram} {a l N : ℕ}

/-- The intrinsic word of an item, turned, is the intrinsic word of the turned item. -/
theorem itemOf_turn (hA : IsConnectedSkew A) (hN : span A = N) (w : ItemOf A a l D) :
    ItemOf (rotate A) (N - (a + l)) l (rotate D) := by
  have lt := w.lt_span
  have one := w.one_le
  have sD := w.span_eq
  refine ⟨isConnectedSkew_rotate w.connected, by rw [span_rotate, sD], by omega, ?_, ?_,
    fun k hk => ?_, fun k hk => ?_⟩
  · exact Slab.isCut_rotate (p := a + l) hA hN (by omega) w.cut_right
  · have h := Slab.isCut_rotate (p := a - 1) (q := N - a) hA hN (by omega) w.cut_left
    rwa [show N - (a + l) + l = N - a by omega]
  · rw [wordX_rotate w.connected (by omega), wordX_rotate hA (by omega), sD,
      w.wordY_eq (l - k) (by omega), show span A - (N - (a + l) + k) = a + (l - k) by omega]
  · rw [wordY_rotate w.connected (by omega), wordY_rotate hA (by omega), sD,
      w.wordX_eq (l - k) (by omega), show span A - (N - (a + l) + k) = a + (l - k) by omega]

/-- The turn of a positive item is a positive item. -/
theorem isPositiveItem_turn (hA : IsConnectedSkew A) (hN : span A = N) {b : ℕ}
    (pos : IsPositiveItem (wordX A) (wordY A) a b) (lt : b < N) :
    IsPositiveItem (wordX (rotate A)) (wordY (rotate A)) (N - b) (N - a) := by
  have one := pos.one_le
  have ab := pos.lt
  have height : ∀ k < N, heightB (rotate A) k = heightB A (N - 1 - k) := fun k hk => by
    rw [Induction.heightB_rotate hA (by omega), hN]
  refine ⟨by omega, by omega, ?_, ?_, fun k k1 k2 => ?_⟩
  · change heightB (rotate A) (N - b - 1) = 1
    rw [height _ (by omega), show N - 1 - (N - b - 1) = b by omega]
    exact pos.ret
  · change heightB (rotate A) (N - a) = 1
    rw [height _ (by omega), show N - 1 - (N - a) = a - 1 by omega]
    exact pos.cut
  · change 1 < heightB (rotate A) k
    rw [height _ (by omega)]
    exact pos.above _ (by omega) (by omega)

/-- **The turned item of a covering.**  A positive covering `[a, b]` of `A` of width past the
reach is, in every comparison of the turn of `A`, a chain of matched items ending in the item
`[N - b, N - a]` with gauge `U_{D*} / U_{A*}`. -/
theorem nest_turn {b e : ℕ} (c : Cover A a b D) (hA : IsConnectedSkew A) (hN : span A = N)
    {G : Diagram} (h : Coequal (rotate A) G N) (r : h.ReachLE e) (wide : e < b - a) :
    Nest h (N - b) (b - a) (uS (isConnectedSkew_rotate c.connected) * (uS h.left)⁻¹) := by
  induction c generalizing N G with
  | @item A D a b pos lt word =>
    have one := pos.one_le
    have ab := pos.lt
    have turned := itemOf_turn hA hN word
    rw [show a + (b - a) = b by omega] at turned
    have turnedPos := isPositiveItem_turn hA hN pos (show b < N by omega)
    rw [show N - a = N - b + (b - a) by omega] at turnedPos
    obtain ⟨E, M, -⟩ := Coequal.reach_match_item h r turned turnedPos wide
    exact Nest.item M
  | @nest A D D' a b a' b' pos lt word inner ih =>
    have one := pos.one_le
    have ab := pos.lt
    obtain ⟨h1, h2, h3, -⟩ := inner.bounds
    have sD := word.span_eq
    have turned := itemOf_turn hA hN word
    rw [show a + (b - a) = b by omega] at turned
    have turnedPos := isPositiveItem_turn hA hN pos (show b < N by omega)
    rw [show N - a = N - b + (b - a) by omega] at turnedPos
    obtain ⟨E, M, -⟩ := Coequal.reach_match_item h r turned turnedPos (by omega)
    have deep := ih word.connected sD M.coequal (M.reach_interior r) (by omega)
    have step := Nest.step M deep (by omega)
    rw [show N - b + (b - a - b') = N - (a + b') by omega,
      show b' - a' = a + b' - (a + a') by omega] at step
    have gauge : M.left.nu h.left * (uS (isConnectedSkew_rotate inner.connected)
          * (uS M.coequal.left)⁻¹)
        = uS (isConnectedSkew_rotate inner.connected) * (uS h.left)⁻¹ := by
      have unit : uS M.coequal.left * (uS M.coequal.left)⁻¹ = 1 :=
        PowerSeries.mul_inv_cancel _ (constantCoeff_uS _)
      change uS M.coequal.left * (uS h.left)⁻¹ * _ = _
      linear_combination
        (uS (isConnectedSkew_rotate inner.connected) * (uS h.left)⁻¹) * unit
    rw [gauge] at step
    exact step

variable {F B : Diagram}

/-- **`Turns` from the shift of `Y`.**  For a covering with `a ≤ R + u₀`, `u₀ + l + e < n`, which
contributes (`R + n ≤ b + (l + e - t)`, `e < t`) the turned item exists with the gauge of the
covering, and the first difference transfers by the single shift `N - (R + n) - R` of the rows
`R + l`. -/
theorem turns_of_shift (h : Coequal F B N) (unit : wS h.left = wS h.right) {e R n u₀ l t a b : ℕ}
    {D : Diagram} (c : Cover F a b D)
    (small : u₀ + l + e < n) (et : e < t) (top : R + n ≤ N)
    (reach : ∀ i k, i + e < k → pairY h.left h.right h.span_left h.span_right i k = 0)
    (cut : IsCut F (R + n - 1)) (ha : a ≤ R + u₀) (hb : R + n ≤ b + (l + e - t))
    (far : ∀ k, R + t < k → k ≤ R + l + e →
      pairY h.left h.right h.span_left h.span_right (N - (R + n) + l) (N - (R + n) + (k - R))
        = pairY h.left h.right h.span_left h.span_right (R + l) k) :
    Turns h R n e t l a b D c.connected := by
  have bnd := c.bounds
  have bz : b ≤ R + n - 1 := by
    by_contra bz
    exact c.no_cut (R + n - 1) (by omega) (by omega) cut
  have sF := h.span_left
  have wide : e < b - a := by omega
  refine ⟨N - b, nest_turn c h.left h.span_left (turnedPair h) (turned_reach h unit reach) wide,
    fun s hs => ?_⟩
  have key := far (R + t + (R + n - b) + s) (by omega) (by omega)
  rw [← key, show N - (R + n) + l = N - b + (l - (R + n - b)) by omega,
    show N - (R + n) + (R + t + (R + n - b) + s - R) = N - b + t + s by omega]

/-- The covering sum of `eq:last-cutoff` from the two shifts of `Y`: by `R + n` on the first `l`
rows, and by `N - (R + n) - R` on the row `R + l`. -/
theorem covering_sum_of_shift (h : Coequal F B N) (unit : wS h.left = wS h.right)
    {e R n u₀ l t : ℕ} (small : u₀ + l + e < n) (et : e < t) (top : R + n ≤ N)
    (reach : ∀ i k, i + e < k → pairY h.left h.right h.span_left h.span_right i k = 0)
    (cut : IsCut F (R + n - 1))
    (shift : ∀ m, 1 ≤ m → m ≤ l → t ≤ m + e →
      pairY h.left h.right h.span_left h.span_right (R + n + m) (R + n + t)
        = pairY h.left h.right h.span_left h.span_right m t)
    (far : ∀ k, R + t < k → k ≤ R + l + e →
      pairY h.left h.right h.span_left h.span_right (N - (R + n) + l) (N - (R + n) + (k - R))
        = pairY h.left h.right h.span_left h.span_right (R + l) k) :
    phi (kernelEntry h.left h.span_left) (pairY h.left h.right h.span_left h.span_right)
      R n e t l u₀ = 0 := by
  refine covering_sum h unit small et top reach cut (fun m ml => ?_)
    fun a b D c ha hb => turns_of_shift h unit c small et top reach cut ha hb far
  by_cases tm : t ≤ m + e
  · rcases Nat.eq_zero_or_pos m with rfl | m0
    · omega
    exact shift m m0 ml tm
  · rw [reach m t (by omega), reach _ _ (by omega)]

/-- **`eq:last-cutoff`** with the covering sum proved.  Beyond the headings, `Y` enters through
the prior transfer on the row `R + n + (R + l)`, the shift by `R + n` on the first `l` rows and
the shift by `N - (R + n) - R` on the row `R + l`, all at columns past `δ`. -/
theorem last_cutoff_of_shift (h : Coequal F B N) (unit : wS h.left = wS h.right)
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
    (shift : ∀ m t, 1 ≤ m → m ≤ l → δ ≤ t → t ≤ m + e →
      pairY h.left h.right h.span_left h.span_right (R + n + m) (R + n + t)
        = pairY h.left h.right h.span_left h.span_right m t)
    (far : ∀ k, R + δ < k → k ≤ R + l + e →
      pairY h.left h.right h.span_left h.span_right (N - (R + n) + l) (N - (R + n) + (k - R))
        = pairY h.left h.right h.span_left h.span_right (R + l) k)
    (c0 : c ≠ 0) (Γ0 : Γ ≠ 0) (lowΓ : Γ ∈ lettersBefore (R + n + δ))
    (edge : -pairY h.left h.right h.span_left h.span_right (R + n + (R + l)) (R + n - u₀)
        - -pairY h.left h.right h.span_left h.span_right (s + R + u₀) (s - l)
      = (c : HField) * α * Γ) :
    α ∈ lettersBefore (R + n + δ) :=
  last_cutoff h.left h.right h.span_left h.span_right h.span_leftT h.span_rightT unit small vδ l0
    ns top topz reach headF headB turn transfer
    (fun t δt _ => covering_sum_of_shift h unit small (by omega) (by omega) reach headF.cutz
      (fun m m1 ml tm => shift m t m1 ml δt tm) fun k k1 k2 => far k (by omega) k2)
    c0 Γ0 lowΓ edge

end SkewExistenceAyb.DescLoad
