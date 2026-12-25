/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NoDropFittedArmSamples
import SkewExistenceAyb.Layers.LateCarrier

/-!
# The first physical gauge correction

At the first nontrivial gauge order `r`, the changed entry on total `n+r`
is the original entry plus `θ` times the two derivative terms on total `n`.
We keep both true individual-board weights of the paired first arm; they are
not assumed equal.  The joint `b`-grid at `r = m-n` is still omitted.
-/
namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Top SkewExistenceAyb.Placements SkewGluing SkewRestorationClock
  SkewRestorationClock.Words

/-- Coefficient of the first gauge parameter at a true exponent pair. -/
noncomputable def firstGaugeCorrection (Y : ℕ → ℕ → HField) (r i j : ℕ) : HField :=
  ((i - r : ℕ) : HField) * Y (i - r) j + ((j - r : ℕ) : HField) * Y i (j - r)

/-- The literal coefficient identity at the first gauge total. -/
theorem firstGauge_entry (Y : ℕ → ℕ → HField) (θ : HField) {n r i j : ℕ}
    (r0 : 0 < r) (low : ∀ a b, a + b < n → Y a b = 0) (total : i + j = n + r) :
    substXY (shift θ r) Y i j = Y i j + θ * firstGaugeCorrection Y r i j := by
  exact substXY_cost θ r0 Y low i j total

/-- The earliest gauge contribution to the first arm family.  The second
summand on the right is the exact payment by the raw leading diagonal; the
first is the physical weight discrepancy and is not assumed to vanish. -/
theorem noDrop_first_arm_gauge
    {F B : Diagram} {m c n Q t q₀ p d r : ℕ} {h : Coequal F B (m + c)}
    (pair : IsNonrotationPair F B) (data : Entry h m n Q t Q q₀) (c0 : 0 < c) (nm : n ≤ m)
    (r0 : 0 < r) (θ : HField) {G : ℤ → HField}
    (T : TopLists (m : ℤ) p d ((m - n : ℕ) : ℤ) Q G
      (boxX (ent h.xM) m (shift θ r)) (boxY (ent h.turn.xM) m (shift θ r) (m - n)))
    (hstep : m - n + 2 * c + 3 ≤ d)
    (hG : ∀ i : ℤ, -(c : ℤ) ≤ i → i ≤ (m - n : ℕ) + c → G i = 0) :
    ∃ b : ℕ, b ∣ p ∧
      (∀ u i : ℕ, u < r → i ≤ n + u →
        substXY (shift θ r) (ent h.turn.xM) i (n + u - i) =
          ent h.turn.xM i (n + u - i)) ∧
      (r < b → r ≤ m - n + c + (c + 1) →
        Q + (c + 1) + (m - n + c) < m + c + r → Q + (c + 1) ≤ m + c →
        (r = m - n → ¬b ∣ c + 1) →
        ∀ (R : ∀ i j, i + j + (m - n + c) < m + c → ent h.turn.xM i j = 0)
          (x : ℤ) (j t : ℕ),
          let D := h.turn.board (m - n + c) R
          let i₀ := c + 1
          let i₁ := Q + (c + 1)
          let k₀ := n + r - i₀
          let k₁ := n + r - i₁
          D.arm r i₀ - D.arm r i₁ = θ *
            (firstGaugeCorrection (ent h.turn.xM) r i₁ k₁ -
             firstGaugeCorrection (ent h.turn.xM) r i₀ k₀) ∧
          (D.arm r i₀ + D.arm r (D.l - t)) * D.ent (x - r) (j - Q : ℕ) -
            (D.arm r i₁ + D.arm r (D.l - t)) * D.ent (x + Q - r) j =
          (D.arm r i₁ + D.arm r (D.l - t)) *
            (D.ent (x - r) (j - Q : ℕ) - D.ent (x + Q - r) j) +
          θ * (firstGaugeCorrection (ent h.turn.xM) r i₁ k₁ -
               firstGaugeCorrection (ent h.turn.xM) r i₀ k₀) * D.ent (x - r) (j - Q : ℕ)) := by
  have low : ∀ i j, i + j < n → ent h.turn.xM i j = 0 := by
    intro i j lt
    have := data.nN
    exact data.vY i j (by omega) (by omega) lt
  have ch : Changed (ent h.xM) (ent h.turn.xM) (ent h.xM) (ent h.turn.xM) := .refl
  obtain ⟨b, Fu, bp, _, _, _, _, _, lists, _⟩ := noDrop_shorter_fields pair data c0 nm ch
    (constantCoeff_shift θ r) (coeff_one_shift θ r0) T hstep hG
  have bQ : b ∣ Q := bp.trans (by exact_mod_cast T.p_dvd_q)
  refine ⟨b, bp, ?_, ?_⟩
  · intro u i ur fit
    exact substXY_cost_low θ _ low _ _ (by omega)
  · intro rb rfit hi hn cls R x j t
    dsimp only
    let D := h.turn.board (m - n + c) R
    have cls' : r = m - n → ¬b ∣ Q + (c + 1) := by
      intro eq dv
      have z := Nat.dvd_sub dv bQ
      exact cls eq (by simpa using z)
    have a := lists r rb (c + 1) (by omega) rfit (by omega) cls (by omega)
    have b' := lists r rb (Q + (c + 1)) (by omega) (by omega) hi cls' hn
    have idx : ((Q + (c + 1) : ℕ) : ZMod b) = ((c + 1 : ℕ) : ZMod b) := by
      rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff Q b).2 bQ, zero_add]
    rw [show m + c + r - (m - n + c) - (c + 1) = n + r - (c + 1) by omega] at a
    rw [show m + c + r - (m - n + c) - (Q + (c + 1)) =
      n + r - (Q + (c + 1)) by omega] at b'
    have eq : substXY (shift θ r) (ent h.turn.xM) (c + 1) (n + r - (c + 1)) =
        substXY (shift θ r) (ent h.turn.xM) (Q + (c + 1)) (n + r - (Q + (c + 1))) := by
      rw [a, b', idx]
    rw [substXY_cost θ r0 _ low _ _ (by omega), substXY_cost θ r0 _ low _ _ (by omega)] at eq
    have arms : D.arm r (c + 1) - D.arm r (Q + (c + 1)) = θ *
        (firstGaugeCorrection (ent h.turn.xM) r (Q + (c + 1)) (n + r - (Q + (c + 1))) -
         firstGaugeCorrection (ent h.turn.xM) r (c + 1) (n + r - (c + 1))) := by
      change armF (ent h.turn.xM) (m + c) (m - n + c) r (c + 1) -
        armF (ent h.turn.xM) (m + c) (m - n + c) r (Q + (c + 1)) = _
      rw [armF, armF, ite_eq_left (by omega), ite_eq_left (by omega),
        show m + c + r - (m - n + c) = n + r by omega]
      unfold firstGaugeCorrection
      linear_combination eq
    refine ⟨arms, ?_⟩
    linear_combination arms * D.ent (x - r) (j - Q : ℕ)

end SkewExistenceAyb.OneShort
