/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.Words
import SkewExistenceAyb.Placements.Quadratic
import SkewExistenceAyb.Top.Bridge

/-!
# `eq:transfer-difference` from the lists of the stable step

The arms of the opposite comparison `Y = h.turn.xM` are its lists `yList`, so their periods from
the stable step give the list agreement at two translates by `g`.  With both placements in the
root, this is `eq:transfer-difference`, given that the individual entries of reach
larger than `g` vanish in the root (no item wider than `g`).
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.Top SkewGluing

variable {F G : Diagram} {N n g H : ℕ} (h : Coequal F G N) {φ : PowerSeries HField}
  (hreach : ∀ i j, i + j + H < N → SkewExistenceAyb.ent h.turn.xM i j = 0)

/-- The arm of grade `u < g` at `I` is the list at `N - I`. -/
theorem arm_eq_yList (hH : N = n + H)
    (hY : ∀ a b, a ≤ N → b ≤ N → a + b < n + g →
      substXY φ (SkewExistenceAyb.ent h.turn.xM) a b = SkewExistenceAyb.ent h.turn.xM a b)
    {u I : ℕ} (hu : u < g) (hI : I ≤ N) (hb : N - I + u ≤ N + H) :
    (h.turn.board H hreach).arm u I = yList h φ H u ((N - I : ℕ) : ℤ) := by
  change armF (SkewExistenceAyb.ent h.turn.xM) N H u I = _
  unfold armF yList
  by_cases hc : I + H ≤ N + u
  · rw [ite_eq_left hc, ite_eq_left (by omega),
      show ((N : ℤ) - ((N - I : ℕ) : ℤ)).toNat = I by omega,
      show (((N - I : ℕ) : ℤ) + u - H).toNat = N + u - H - I by omega,
      hY I _ hI (by omega) (by omega)]
  · rw [ite_eq_right hc, ite_eq_right (by omega)]

/-- **The lists agree at two translates by `g`**, off the `g`-grid at grade `H`. -/
theorem arm_translate (hH : N = n + H)
    (hY : ∀ a b, a ≤ N → b ≤ N → a + b < n + g →
      substXY φ (SkewExistenceAyb.ent h.turn.xM) a b = SkewExistenceAyb.ent h.turn.xM a b)
    (hper : ∀ v : ℕ, 0 < v → v < g → ∀ i : ℤ, (v = H → ¬(g : ℤ) ∣ i) → 0 ≤ i → i + g ≤ N →
      i + g ≤ N + (H : ℕ) - v → yList h φ H v (i + g) = yList h φ H v i)
    (hzero : ∀ I, g ≤ I → I + g ≤ N → ¬g ∣ I →
      (h.turn.board H hreach).arm 0 I = (h.turn.board H hreach).arm 0 (I + g))
    {u I : ℕ} (hu : u < g) (hgI : g ≤ I) (hIg : I + g ≤ N) (hgN : g ∣ N)
    (hI : u = H ∨ u = 0 → ¬g ∣ I) :
    (h.turn.board H hreach).arm u I = (h.turn.board H hreach).arm u (I + g) := by
  rcases Nat.eq_zero_or_pos u with rfl | hu0
  · exact hzero I hgI hIg (hI (Or.inr rfl))
  rw [arm_eq_yList h hreach hH hY hu (by omega) (by omega),
    arm_eq_yList h hreach hH hY hu hIg (by omega)]
  have e : ((N - I : ℕ) : ℤ) = ((N - (I + g) : ℕ) : ℤ) + g := by omega
  rw [e]
  refine hper u hu0 hu _ (fun e c => hI (Or.inl e) ?_) (by omega) (by omega) (by omega)
  have h1 : g ∣ N - (I + g) := by exact_mod_cast c
  have h2 := Nat.dvd_sub hgN (h1.add (dvd_refl g))
  rwa [show N - (N - (I + g) + g) = I by omega] at h2

/-- **`eq:transfer-difference` from the words**, at the reaches `T ≤ g` and the two
placements `x`, `x + g` in the root: `I = x + t - H` and `J = x + T` are off `g`, both placements
at least `g` from the ends.  `hshort` says that no item of the root is wider than `g`, and
`hzero` is the period of the leading list off the grid. -/
theorem transfer_difference (hH : N = n + H) (hHg : H < g) (hgN : g ∣ N)
    (hY : ∀ a b, a ≤ N → b ≤ N → a + b < n + g →
      substXY φ (SkewExistenceAyb.ent h.turn.xM) a b = SkewExistenceAyb.ent h.turn.xM a b)
    (hper : ∀ v : ℕ, 0 < v → v < g → ∀ i : ℤ, (v = H → ¬(g : ℤ) ∣ i) → 0 ≤ i → i + g ≤ N →
      i + g ≤ N + (H : ℕ) - v → yList h φ H v (i + g) = yList h φ H v i)
    (hzero : ∀ I, g ≤ I → I + g ≤ N → ¬g ∣ I →
      (h.turn.board H hreach).arm 0 I = (h.turn.board H hreach).arm 0 (I + g))
    (hshort : ∀ (y : ℤ) (R : ℕ), g < R → (h.turn.board H hreach).ent y (y + R) = 0)
    {x : ℤ} {T t I J : ℕ} (hT : 0 < T) (hTg : T ≤ g) (ht : 0 < t) (htg : t < g)
    (hI : (I : ℤ) = x + t - H) (hJ : (J : ℤ) = x + T) (hgI : g ≤ I) (hIg : I + g + g ≤ N)
    (hJg : J + g + g ≤ N) (hIoff : ¬g ∣ I) (hJoff : ¬g ∣ J) :
    let B := h.turn.board H hreach
    ∑ u ∈ Finset.range (g - T + 1),
      ((B.arm u I + B.arm u (N - t)) * (B.ent (x - u) J - B.ent (x + g - u) (J + g : ℕ))
        - (B.arm u (N - J) + B.arm u (N - t))
          * (B.ent I ((J : ℤ) + t - H + u)
            - B.ent (I + g : ℕ) (((J + g : ℕ) : ℤ) + t - H + u))) = 0 := by
  intro B
  have per : ∀ u < g, B.arm u I = B.arm u (I + g) := fun u hu =>
    arm_translate h hreach hH hY hper hzero hu hgI (by omega) hgN fun _ => hIoff
  have perJ : ∀ u < g, B.arm u (N - J) = B.arm u (N - (J + g)) := by
    intro u hu
    have off : ¬g ∣ N - (J + g) := fun c => by
      have h2 := Nat.dvd_sub hgN (c.add (dvd_refl g))
      rw [show N - (N - (J + g) + g) = J by omega] at h2
      exact hJoff h2
    have := arm_translate h hreach hH hY hper hzero (I := N - (J + g)) hu (by omega) (by omega)
      hgN fun _ => off
    rw [show N - (J + g) + g = N - J by omega] at this
    exact this.symm
  have zero : ∀ (y z : ℤ) (R : ℕ), g < R → z = y + R → B.ent y z = 0 := fun y z R hR e => by
    rw [e]
    exact hshort y R hR
  have H1 := B.difference (x₁ := x) (x₂ := x + g) (T := T) (t := t) (I₁ := I) (I₂ := I + g)
    (J₁ := J) (J₂ := J + g) (U := H + N + g) hI
    (by change ((I + g : ℕ) : ℤ) = x + g + t - H; omega) hJ (by omega)
    (show I ≤ N by omega) (show I + g ≤ N by omega) (show J ≤ N by omega)
    (show J + g ≤ N by omega) ht (show t ≤ N by omega) (show H + N < H + N + g by omega)
    (h.turn.board_deriv_congr hreach (h.turn.xM_translate hreach (t := t) (T := T) (x₁ := x)
      (x₂ := x + g) hI (by omega) hJ (by omega) (show J ≤ N by omega)
      (show J + g ≤ N by omega) fun _ => per _ (by omega)))
    (by
      change quadPart B.X I (N - J) (N - t) = quadPart B.X (I + g) (N - (J + g)) (N - t)
      by_cases hHT : H < T
      · have q : ∀ (I J : ℕ) (y : ℤ), (I : ℤ) = y + t - H → (J : ℤ) = y + T → I ≤ N → J ≤ N →
            quadPart B.X I (N - J) (N - t) = 0 := by
          intro I J y h1 h2 h3 h4
          refine B.quadPart_eq_zero ?_
          change I + (N - J) + (N - t) + 2 * H < 2 * N
          omega
        exact (q I J x hI hJ (by omega) (by omega)).trans
          (q (I + g) (J + g) (x + g) (by omega) (by omega) (by omega) (by omega)).symm
      rw [B.quadPart_eq_arms (m := H - T) (by
          change I + (N - J) + (N - t) + 2 * H = 2 * N + (H - T); omega),
        B.quadPart_eq_arms (m := H - T) (by
          change I + g + (N - (J + g)) + (N - t) + 2 * H = 2 * N + (H - T); omega)]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun u hu => ?_)
      have hu' := Finset.mem_range.1 hu
      rw [per u (by omega), perJ u (by omega), perJ (H - T - u) (by omega)])
    (fun u _ => by
      by_cases hu : u < g
      · change (B.arm u I - B.arm u (I + g)) * _ = 0
        rw [per u hu, sub_self, zero_mul]
      · rw [zero (x + g - u) (J + g : ℕ) (T + u) (by omega) (by omega),
          zero ((B.l : ℤ) - t) ((B.l : ℤ) - t + T + u) (T + u) (by omega) (by push_cast; ring),
          sub_self, mul_zero])
    (fun u _ => by
      by_cases hu : u < g
      · change (B.arm u (N - J) - B.arm u (N - (J + g))) * _ = 0
        rw [perJ u hu, sub_self, zero_mul]
      · rw [zero ((t : ℤ) - T - u) t (T + u) (by omega) (by push_cast; ring),
          zero (I + g : ℕ) (((J + g : ℕ) : ℤ) + t - B.e + u) (T + u) (by omega)
            (by rw [show B.e = H from rfl]; omega),
          sub_self, mul_zero])
  refine Eq.trans ?_ H1
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun u _ hu => ?_
  simp only [Finset.mem_range, not_lt] at hu
  have e : B.e = H := rfl
  change ((B.arm u I + B.arm u (B.l - t)) * (B.ent (x - u) J - B.ent (x + g - u) (J + g : ℕ))
    - (B.arm u (B.l - J) + B.arm u (B.l - t)) * (B.ent I ((J : ℤ) + t - B.e + u)
      - B.ent (I + g : ℕ) (((J + g : ℕ) : ℤ) + t - B.e + u))) = 0
  rw [zero (x - u) J (T + u) (by omega) (by omega),
    zero (x + g - u) (J + g : ℕ) (T + u) (by omega) (by omega),
    zero I ((J : ℤ) + t - B.e + u) (T + u) (by omega) (by omega),
    zero (I + g : ℕ) (((J + g : ℕ) : ℤ) + t - B.e + u) (T + u) (by omega)
      (by omega), sub_self, mul_zero, mul_zero, sub_zero]

end SkewExistenceAyb.Placements
