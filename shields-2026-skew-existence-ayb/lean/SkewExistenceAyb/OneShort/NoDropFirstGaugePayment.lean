/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NoDropFirstArmGauge

/-!
# First-gauge payment at the tied physical direction

At `n=m`, for `0 < r ≤ c`, the two raw leading samples in the first gauge
correction are read at the true exponents `c+1-r` and `c+1`, and at their
`Q`-translates.  The leading period matches each pair, while the first pair
is blank.  The remaining coefficient is retained explicitly.  In the
actual direction `x=2c+1-(N-Q)`, both physical first-arm weights lie outside
the board; this is proved from the no-drop room, not assumed as a period of
individual entries.  This says nothing about other arm families or higher
gauge orders.
-/
namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Top SkewExistenceAyb.Placements SkewGluing SkewRestorationClock
  SkewRestorationClock.Words

/-- The tied positive-gauge leading samples and the actual exterior weights. -/
theorem noDrop_tied_first_gauge_payment
    {F B : Diagram} {m c Q t q₀ p d r : ℕ} {h : Coequal F B (m + c)}
    (data : Entry h m m Q t Q q₀) (c0 : 0 < c) (r0 : 0 < r) (rc : r ≤ c)
    (θ : HField) {G : ℤ → HField}
    (T : TopLists (m : ℤ) p d 0 Q G
      (boxX (ent h.xM) m (shift θ r)) (boxY (ent h.turn.xM) m (shift θ r) 0))
    (hstep : 2 * c + 3 ≤ d)
    (hG : ∀ i : ℤ, -(c : ℤ) ≤ i → i ≤ c → G i = 0)
    (R : ∀ i j, i + j + c < m + c → ent h.turn.xM i j = 0) (j : ℕ) :
    let D := h.turn.board c R
    let x : ℤ := (c + 1 : ℕ) + (c : ℤ) - (m + c - Q : ℕ)
    let Y := ent h.turn.xM
    Y (c + 1 - r) (m - (c + 1 - r)) = 0 ∧
    Y (Q + (c + 1 - r)) (m - (Q + (c + 1 - r))) = 0 ∧
    Y (Q + (c + 1)) (m - (Q + (c + 1))) = Y (c + 1) (m - (c + 1)) ∧
    firstGaugeCorrection Y r (Q + (c + 1)) (m + r - (Q + (c + 1))) -
      firstGaugeCorrection Y r (c + 1) (m + r - (c + 1)) =
        -(Q : HField) * Y (c + 1) (m - (c + 1)) ∧
    D.ent (x - r) (j - Q : ℕ) = 0 ∧ D.ent (x + Q - r) j = 0 := by
  dsimp only
  have p0 : 0 < p := by exact_mod_cast T.p_pos
  have d0 : 0 < d := by exact_mod_cast T.d_pos
  have dp : d ∣ p := by exact_mod_cast T.d_dvd
  have pq : p ∣ Q := by exact_mod_cast T.p_dvd_q
  have pm : p ∣ m := by exact_mod_cast T.p_dvd_N
  have dp' : d ≤ p := Nat.le_of_dvd p0 dp
  have room : 2 * Q + p ≤ m := by exact_mod_cast T.room
  have low : ∀ i j, i + j < m → ent h.turn.xM i j = 0 := by
    intro i j lt
    have := data.nN
    exact data.vY i j (by omega) (by omega) lt
  have dq : (d : ℤ) ∣ Q := by exact_mod_cast dp.trans pq
  have dm : (d : ℤ) ∣ m := by exact_mod_cast dp.trans pm
  have lead : ∀ i : ℕ, i ≤ m → ¬p ∣ i → ent h.turn.xM i (m - i) = G i := by
    intro i im nd
    have e := T.y_zero ((m : ℤ) - i) (by omega) (by omega) (fun _ dv => nd (by
      have pm' : (p : ℤ) ∣ m := by exact_mod_cast pm
      have z := dvd_sub pm' dv
      rw [sub_sub_cancel] at z
      exact_mod_cast z))
    rw [boxY, ite_eq_left (by omega), show ((m : ℤ) - ((m : ℤ) - i)).toNat = i by omega,
      show ((m : ℤ) - i + ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)).toNat = m - i by omega,
      substXY_diag (constantCoeff_shift θ r) (coeff_one_shift θ r0) low (by omega)] at e
    have mG : G ((m : ℤ) - i) = G (-(i : ℤ)) := by
      obtain ⟨k, hk⟩ := dm
      rw [show (m : ℤ) - i = -(i : ℤ) + k * d by rw [hk]; ring]
      exact T.G_periodic.int_mul k _
    rw [mG, show -(i : ℤ) = (0 : ℤ) - i by ring, T.G_odd, neg_neg] at e
    exact e
  have psmall : c + 1 < p := by omega
  have small : ∀ i, 0 < i → i ≤ c + 1 → ¬p ∣ i := by
    intro i i0 ile dv
    have := Nat.le_of_dvd i0 dv
    omega
  have qsmall : ∀ i, ¬p ∣ i → ¬p ∣ Q + i := by
    intro i ni dv
    have := Nat.dvd_sub dv pq
    exact ni (by simpa using this)
  have gq (i : ℕ) : G ((Q + i : ℕ) : ℤ) = G i := by
    obtain ⟨k, hk⟩ := dq
    rw [show ((Q + i : ℕ) : ℤ) = (i : ℤ) + k * d by push_cast; rw [hk]; ring]
    exact T.G_periodic.int_mul k _
  have z0 : ent h.turn.xM (c + 1 - r) (m - (c + 1 - r)) = 0 := by
    rw [lead _ (by omega) (small _ (by omega) (by omega))]
    exact hG _ (by omega) (by omega)
  have z1 : ent h.turn.xM (Q + (c + 1 - r)) (m - (Q + (c + 1 - r))) = 0 := by
    rw [lead _ (by omega) (qsmall _ (small _ (by omega) (by omega))), gq]
    exact hG _ (by omega) (by omega)
  have match1 : ent h.turn.xM (Q + (c + 1)) (m - (Q + (c + 1))) =
      ent h.turn.xM (c + 1) (m - (c + 1)) := by
    rw [lead _ (by omega) (qsmall _ (small _ (by omega) (by omega))),
      lead _ (by omega) (small _ (by omega) (by omega)), gq]
  refine ⟨z0, z1, match1, ?_, ?_, ?_⟩
  · unfold firstGaugeCorrection
    rw [show Q + (c + 1) - r = Q + (c + 1 - r) by omega,
      show m + r - (Q + (c + 1)) = m - (Q + (c + 1 - r)) by omega,
      show m + r - (c + 1) = m - (c + 1 - r) by omega,
      show m - (Q + (c + 1 - r)) - r = m - (Q + (c + 1)) by omega,
      show m - (c + 1 - r) - r = m - (c + 1) by omega,
      z0, z1, match1]
    rw [Nat.cast_sub (by omega : Q + (c + 1) ≤ m),
      Nat.cast_sub (by omega : c + 1 ≤ m)]
    push_cast
    ring
  · simp only [Board.ent, cint, ite_eq_right (by omega :
      ¬(0 ≤ ((c + 1 : ℕ) : ℤ) + c - (m + c - Q : ℕ) - r ∧
        0 ≤ ((h.turn.board c R).l : ℤ) - (j - Q : ℕ)))]
  · simp only [Board.ent, cint, ite_eq_right (by omega :
      ¬(0 ≤ ((c + 1 : ℕ) : ℤ) + c - (m + c - Q : ℕ) + Q - r ∧
        0 ≤ ((h.turn.board c R).l : ℤ) - j))]

/-- The first-gauge first-arm payment at the exact moving direction.  The
nonzero leading-profile correction is retained in the raw arm equality;
both genuine weights vanish by the proven exterior bounds. -/
theorem noDrop_tied_first_gauge_paid
    {F B : Diagram} {m c Q t q₀ p d r : ℕ} {h : Coequal F B (m + c)}
    (pair : IsNonrotationPair F B) (data : Entry h m m Q t Q q₀)
    (c0 : 0 < c) (r0 : 0 < r) (rc : r ≤ c) (θ : HField) {G : ℤ → HField}
    (T : TopLists (m : ℤ) p d 0 Q G
      (boxX (ent h.xM) m (shift θ r)) (boxY (ent h.turn.xM) m (shift θ r) 0))
    (hstep : 2 * c + 3 ≤ d)
    (hG : ∀ i : ℤ, -(c : ℤ) ≤ i → i ≤ c → G i = 0) :
    ∃ b : ℕ, b ∣ p ∧ (r < b →
      ∀ (R : ∀ i j, i + j + c < m + c → ent h.turn.xM i j = 0) (j : ℕ),
        let D := h.turn.board c R
        let x : ℤ := (c + 1 : ℕ) + (c : ℤ) - (m + c - Q : ℕ)
        D.arm r (c + 1) - D.arm r (Q + (c + 1)) =
          -(θ * (Q : HField) * ent h.turn.xM (c + 1) (m - (c + 1))) ∧
        (D.arm r (c + 1) + D.arm r (D.l - (m + c - Q))) *
            D.ent (x - r) (j - Q : ℕ) -
          (D.arm r (Q + (c + 1)) + D.arm r (D.l - (m + c - Q))) *
            D.ent (x + Q - r) j = 0) := by
  have T' : TopLists (m : ℤ) p d ((m - m : ℕ) : ℤ) Q G
      (boxX (ent h.xM) m (shift θ r))
      (boxY (ent h.turn.xM) m (shift θ r) (m - m)) := by simpa using T
  obtain ⟨b, bp, _, work⟩ := noDrop_first_arm_gauge pair data c0 le_rfl r0 θ T'
    (by omega) (by simpa using hG)
  simp only [Nat.sub_self, zero_add] at work
  have p0 : 0 < p := by exact_mod_cast T.p_pos
  have dp : d ∣ p := by exact_mod_cast T.d_dvd
  have dp' : d ≤ p := Nat.le_of_dvd p0 dp
  have room : 2 * Q + p ≤ m := by exact_mod_cast T.room
  refine ⟨b, bp, ?_⟩
  intro rb R j
  have paid := noDrop_tied_first_gauge_payment data c0 r0 rc θ T hstep hG R j
  dsimp only at paid ⊢
  obtain ⟨_, _, _, corr, w0, w1⟩ := paid
  have wrk := work rb (by omega) (by omega) (by omega) (by omega) R
    ((c + 1 : ℕ) + (c : ℤ) - (m + c - Q : ℕ)) j (m + c - Q)
  rw [corr] at wrk
  constructor
  · calc
      _ = θ * (-(Q : HField) * ent h.turn.xM (c + 1) (m - (c + 1))) := wrk.1
      _ = _ := by ring
  · rw [w0, w1, mul_zero, mul_zero, sub_self]

end SkewExistenceAyb.OneShort
