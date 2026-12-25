/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TermWindows.OverlapAnchor

/-!
# The donor moves at `H < t`

The paragraph after `eq:singular-old` in `subsec:later-measure`, on a table carrying the anchor
`B^β_{H+Q} = B^β_H` (`Cycle.anchored`).  Here `β = γ - δ = s - H`, `K = n - β`, and all positions
are in the window `-e ≤ x`, `x ≤ n`, `x ≤ K + e`.

* `Cycle.completion` : `B^β` has a `p`-periodic completion off the two axes `-β`, `n`;
* `Cycle.donor_cancel` : at a triple not entirely on `H`, the periodic part of `eq:overlap-old`
  vanishes, hence so does the old part;
* `Cycle.active_shift` : every active `x` is a step of `C^s` on the regular classes;
* `donors_witness` : all premises on the tables of `signed_witness`.
-/

namespace SkewExistenceAyb.TermWindows

open Finset SkewExistenceAyb SkewExistenceAyb.Terminal

variable {K : Type*} [Field K]

/-- The periodic part of `eq:overlap-old`, all costs `z ≤ γ`. -/
def periodicPart (X Y : ℕ → ℕ → K) (n H s γ : ℕ) (i j k : ℤ) : K :=
  cyc (fun i j k => ∑ z ∈ range (γ + 1),
    tabC Y n z i * (tabX X n H (s - z) j + tabX X n H (s - z) k)) i j k

/-- The old leading part of `eq:overlap-old`. -/
def oldPart (X Y : ℕ → ℕ → K) (n H s : ℕ) (i j k : ℤ) : K :=
  cyc (fun i j _ => tabX X n H 0 i * (tabC Y n s j - tabC Y n s (j + i - H))) i j k

namespace Cycle

variable {X Y : ℕ → ℕ → K} {n e H δ d t p L Q s γ : ℕ} {f : ZMod d → K} {F : ZMod L → K}

/-- The leading list `C` is read off its residue on `[-e, n]`. -/
private theorem C_emod (S : Cycle X Y n e H δ d t p L f F) {x : ℤ} (x0 : -(e : ℤ) ≤ x)
    (x1 : x ≤ n) : tabC Y n 0 x = tabC Y n 0 (x % p) := by
  have ep := S.e_p
  have p0 : (0 : ℤ) < p := by omega
  rcases lt_or_ge x 0 with neg | nonneg
  · have h : x % (p : ℤ) = x + p := by
      rw [← Int.add_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have := S.H_p
    rw [h, S.C_period x x0 (by omega)]
  · have q0 : 0 ≤ x / (p : ℤ) := Int.ediv_nonneg nonneg p0.le
    have e1 : x % (p : ℤ) + ((x / p).toNat : ℕ) * (p : ℤ) = x := by
      rw [Int.toNat_of_nonneg q0, mul_comm]
      exact Int.emod_add_mul_ediv x p
    have r0 := Int.emod_nonneg x p0.ne'
    conv_lhs => rw [← e1]
    exact S.C_mul (by omega) _ (by rw [e1]; exact x1)

/-- **The completion of `B^β`.**  Off the two axes `-β` and `n`, `B^β` is `p`-periodic on the
window: by the regular steps, by the interior constancy on `H`, and by its reflection on `-β`.
No value is prescribed at the axes. -/
theorem completion [CharZero K] (S : Cycle X Y n e H δ d t p L f F) (T : Sites X n H p Q)
    (hs : s = H - δ + γ) (st : s ≤ t + e) (ne : s ≠ t) (E : Earlier X Y n e H δ d t p s γ)
    (anchor : tabX X n H s (H + Q) = tabX X n H s H) :
    ∃ B : ℤ → K, Function.Periodic B p ∧ ∀ x : ℤ, -(e : ℤ) ≤ x → x ≤ n →
      x ≤ (n : ℤ) + δ - γ + e → x ≠ δ - γ → x ≠ n → B x = tabX X n H s x := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have p0 : (0 : ℤ) < p := by omega
  have pm : (p : ℤ) ∣ (n : ℤ) - H := by
    have := Int.natCast_dvd_natCast.2 S.p_m
    rwa [Nat.cast_sub (by omega)] at this
  set g : ℤ → K := fun r => if r = H then tabX X n H s H
    else if (p : ℤ) ∣ r + (γ - δ) then -tabX X n H s H else tabX X n H s r with hg
  refine ⟨fun x => g (x % p), fun x => by simp only [Int.add_emod_right],
    fun x x0 x1 x2 a1 a2 => ?_⟩
  set r : ℤ := x % p with hr
  have r0 : 0 ≤ r := Int.emod_nonneg x p0.ne'
  have rp : r < p := Int.emod_lt_of_pos x p0
  have dr : (p : ℤ) ∣ x - r := Int.dvd_self_sub_emod
  have dr' : ∀ c : ℤ, (p : ℤ) ∣ r + c ↔ (p : ℤ) ∣ x + c := fun c => by
    constructor
    · intro h
      have := h.add dr
      rwa [show r + c + (x - r) = x + c by ring] at this
    · intro h
      have := h.sub dr
      rwa [show x + c - (x - r) = r + c by ring] at this
  -- the steps of the interior of `H`
  have inner : ∀ y : ℕ, p ∣ y → y + p ≤ n - H → tabX X n H s (H + y) = tabX X n H s H := by
    intro y py ym
    rcases Nat.eq_zero_or_pos y with rfl | y0
    · rw [Nat.cast_zero, add_zero]
    · exact S.interior T hs st ne E anchor y0 py ym
  have gap : ∀ y : ℕ, p ∣ y → y < n - H → y + p ≤ n - H := fun y py h => by
    have := Nat.le_of_dvd (by omega : 0 < n - H - y) (Nat.dvd_sub S.p_m py)
    omega
  change g r = tabX X n H s x
  simp only [hg]
  split_ifs with h1 h2
  · -- the class of `H`
    have dx : (p : ℤ) ∣ x - H := h1 ▸ dr
    have xH : (H : ℤ) ≤ x := by
      by_contra c
      have h : (p : ℤ) ∣ H - x := by
        have := dx.neg_right
        rwa [neg_sub] at this
      have := Int.le_of_dvd (by omega : (0 : ℤ) < H - x) h
      omega
    set y : ℕ := (x - H).toNat with hy
    have ey : (y : ℤ) = x - H := Int.toNat_of_nonneg (by omega)
    have py : p ∣ y := Int.natCast_dvd_natCast.1 (ey ▸ dx)
    rw [show x = (H : ℤ) + y by omega, inner y py (gap y py (by omega))]
  · -- the class of `-β`, by reflection
    have dx : (p : ℤ) ∣ x + (γ - δ) := (dr' _).1 h2
    have pos : 0 < x + ((γ : ℤ) - δ) := by
      by_contra c
      have := Int.eq_zero_of_abs_lt_dvd dx (by rw [abs_lt]; omega)
      omega
    have low := Int.le_of_dvd pos dx
    have dy : (p : ℤ) ∣ (n : ℤ) - H - (x + (γ - δ)) := pm.sub dx
    have y0 : 0 ≤ (n : ℤ) - H - (x + (γ - δ)) := by
      by_contra c
      have := Int.le_of_dvd (by omega : (0 : ℤ) < -((n : ℤ) - H - (x + (γ - δ)))) dy.neg_right
      omega
    set y : ℕ := ((n : ℤ) - H - (x + (γ - δ))).toNat with hy
    have ey : (y : ℤ) = (n : ℤ) - H - (x + (γ - δ)) := Int.toNat_of_nonneg y0
    have py : p ∣ y := Int.natCast_dvd_natCast.1 (ey ▸ dy)
    have conv : ∀ v : ℤ, tabX X n δ γ v = tabX X n H s v := fun v => by
      have := S.band.δ_le
      unfold tabX
      congr 1
      omega
    have h := S.band.Z_skew γ x
    rw [conv, conv, show (n : ℤ) + δ - γ - x = (H : ℤ) + y by omega,
      inner y py (gap y py (by omega))] at h
    exact h.symm
  · -- a regular class
    have oH : ¬(p : ℤ) ∣ r - H := fun c =>
      h1 (by
        have := Int.eq_zero_of_abs_lt_dvd c (by rw [abs_lt]; omega)
        omega)
    have oH' : ¬(p : ℤ) ∣ x - H := fun c => oH (by
      have := (dr' (-(H : ℤ))).2 (by rwa [← sub_eq_add_neg])
      rwa [← sub_eq_add_neg] at this)
    have oβ' : ¬(p : ℤ) ∣ x + (γ - δ) := fun c => h2 ((dr' _).2 c)
    rcases lt_or_ge x 0 with neg | nonneg
    · have e1 : r = x + p := by
        rw [hr, ← Int.add_emod_right]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [e1]
      exact S.regular_multiple hs st ne E (x := p) dvd_rfl x0 (by omega) (by omega) oH' oβ'
    · have q0 : 0 ≤ x - r := by
        have := Int.ediv_nonneg nonneg p0.le
        have := Int.emod_add_mul_ediv x p
        have : 0 ≤ (p : ℤ) * (x / p) := mul_nonneg p0.le (by omega)
        omega
      set k : ℕ := (x - r).toNat with hk
      have ek : (k : ℤ) = x - r := Int.toNat_of_nonneg q0
      have pk : p ∣ k := Int.natCast_dvd_natCast.1 (ek ▸ dr)
      have h := S.regular_multiple hs st ne E (y := r) (x := k) pk (by omega) (by omega)
        (by omega) oH h2
      rw [show x = r + k by omega, h]

/-- **The donor moves.**  Keep the off-class recipient `k`, move both donors down into
`[-e, p - e - 1]`, and, if the recipient leaves the window, move one off-class donor back by `p`.
No old leading term survives in the new placement. -/
private theorem donor_recipient [CharZero K] (S : Cycle X Y n e H δ d t p L f F)
    (T : Sites X n H p Q) (hs : s = H - δ + γ) (st : s ≤ t + e) (ne : s ≠ t)
    (E : Earlier X Y n e H δ d t p s γ) (anchor : tabX X n H s (H + Q) = tabX X n H s H)
    {i j k : ℤ} (i0 : -(e : ℤ) ≤ i) (i1 : i ≤ n) (i2 : i ≤ (n : ℤ) + δ - γ + e)
    (j0 : -(e : ℤ) ≤ j) (j1 : j ≤ n) (j2 : j ≤ (n : ℤ) + δ - γ + e) (k0 : -(e : ℤ) ≤ k)
    (k1 : k ≤ n) (k2 : k ≤ (n : ℤ) + δ - γ + e) (sum : i + j + k = n + δ - γ)
    (ok : ¬(p : ℤ) ∣ k - H) : periodicPart X Y n H s γ i j k = 0 := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have p0 : (0 : ℤ) < p := by omega
  -- the donors in the shifted interval
  have down : ∀ x : ℤ, -(e : ℤ) ≤ x → ∃ x' : ℤ, -(e : ℤ) ≤ x' ∧ x' ≤ (p : ℤ) - e - 1 ∧
      x' ≤ x ∧ x' % (p : ℤ) = x % p ∧ (x' = H ∨ ¬(p : ℤ) ∣ x' - H) := by
    intro x x0
    have r0 := Int.emod_nonneg (x + e) p0.ne'
    have rp := Int.emod_lt_of_pos (x + e) p0
    have le : (x + e) % (p : ℤ) ≤ x + e := by
      have := Int.emod_add_mul_ediv (x + e) p
      have : 0 ≤ (p : ℤ) * ((x + e) / p) :=
        mul_nonneg p0.le (Int.ediv_nonneg (by omega) p0.le)
      omega
    have res : ((x + e) % (p : ℤ) - e) % (p : ℤ) = x % p := by
      rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod, add_sub_cancel_right]
    refine ⟨(x + e) % (p : ℤ) - e, by omega, by omega, by omega, res, ?_⟩
    by_cases c : (p : ℤ) ∣ (x + e) % (p : ℤ) - e - H
    · left
      have := Int.eq_zero_of_abs_lt_dvd c (by rw [abs_lt]; omega)
      omega
    · exact Or.inr c
  obtain ⟨i', a0, a1, a2, ai, aH⟩ := down i i0
  obtain ⟨j', b0, b1, b2, bj, bH⟩ := down j j0
  -- the leading column at a position of the new placement
  have gone : ∀ x : ℤ, x ≤ n → (x = H ∨ ¬(p : ℤ) ∣ x - H) → tabX X n H 0 x = 0 := by
    intro x x1 h
    rcases h with h | h
    · rw [h]
      unfold tabX zent
      split_ifs
      · rw [show ((H : ℤ) + (0 : ℕ) - H).toNat = 0 by omega]
        exact S.X_zero _
      · rfl
    · exact S.col_zero x1 h
  -- the new placement
  have place : ∃ a b c : ℤ, -(e : ℤ) ≤ a ∧ a ≤ n ∧ -(e : ℤ) ≤ b ∧ b ≤ n ∧ -(e : ℤ) ≤ c ∧
      c ≤ n ∧ c ≤ (n : ℤ) + δ - γ + e ∧ a ≤ (n : ℤ) + δ - γ + e ∧ b ≤ (n : ℤ) + δ - γ + e ∧
      a + b + c = n + δ - γ ∧ a % (p : ℤ) = i % p ∧ b % (p : ℤ) = j % p ∧
      c % (p : ℤ) = k % p ∧ tabX X n H 0 a = 0 ∧ tabX X n H 0 b = 0 ∧ tabX X n H 0 c = 0 := by
    set k' : ℤ := (n : ℤ) + δ - γ - i' - j' with hk'
    have mod : ∀ a b : ℤ, a % (p : ℤ) = i % p → b % (p : ℤ) = j % p →
        ((n : ℤ) + δ - γ - a - b) % (p : ℤ) = k % p := by
      intro a b ha hb
      rw [show k = (n : ℤ) + δ - γ - i - j by omega]
      exact Int.ModEq.sub (Int.ModEq.sub rfl ha) hb
    have ck : k' % (p : ℤ) = k % p := mod i' j' ai bj
    have kk : k ≤ k' := by omega
    have off : ∀ y : ℤ, y % (p : ℤ) = k % p → ¬(p : ℤ) ∣ y - H := fun y h c => ok (by
      have := c.add (show (p : ℤ) ∣ k - y from Int.ModEq.dvd h)
      rwa [sub_add_sub_cancel'] at this)
    by_cases fit : k' ≤ n ∧ k' ≤ (n : ℤ) + δ - γ + e
    · exact ⟨i', j', k', a0, by omega, b0, by omega, by omega, fit.1, fit.2, by omega,
        by omega, by omega, ai, bj, ck, gone _ (by omega) aH, gone _ (by omega) bH,
        gone _ fit.1 (Or.inr (off _ ck))⟩
    -- the recipient leaves the window: two `H`-donors are impossible
    have one : i' ≠ H ∨ j' ≠ H := by
      by_contra c
      rw [not_or, not_not, not_not] at c
      omega
    have up : ∀ x : ℤ, -(e : ℤ) ≤ x → x ≤ (p : ℤ) - e - 1 → (x = H ∨ ¬(p : ℤ) ∣ x - H) →
        x ≠ H → tabX X n H 0 (x + p) = 0 := by
      intro x x0 x1 h nH
      refine gone _ (by omega) (Or.inr fun c => h.resolve_left nH ?_)
      have := c.sub (dvd_refl (p : ℤ))
      rwa [show x + (p : ℤ) - H - p = x - H by ring] at this
    have ck' : (k' - p) % (p : ℤ) = k % p := by rw [Int.sub_emod_right, ck]
    have gk : tabX X n H 0 (k' - p) = 0 := gone _ (by omega) (Or.inr (off _ ck'))
    rcases one with h | h
    · exact ⟨i' + p, j', k' - p, by omega, by omega, b0, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, by rw [Int.add_emod_right, ai], bj, ck',
        up i' a0 a1 aH h, gone _ (by omega) bH, gk⟩
    · exact ⟨i', j' + p, k' - p, a0, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, ai, by rw [Int.add_emod_right, bj], ck',
        gone _ (by omega) aH, up j' b0 b1 bH h, gk⟩
  obtain ⟨a, b, c, a0, a1, b0, b1, c0, c1, c2, a2, b2, abc, ma, mb, mc, za, zb, zc⟩ := place
  -- in the new placement only the periodic part is left
  have zero : periodicPart X Y n H s γ a b c = 0 := by
    have h := S.toSigned.overlap_old hs a0 a1 b0 b1 c0 c1 abc
    simp only [cyc, za, zb, zc, zero_mul, zero_add] at h
    exact h
  rw [← zero]
  -- and it depends only on the residues
  have split : ∀ i j k : ℤ, periodicPart X Y n H s γ i j k
      = cyc (fun i j k => tabC Y n 0 i * (tabX X n H s j + tabX X n H s k)) i j k
        + earlier X Y n H s γ i j k := by
    intro i j k
    have h : ∀ g : ℕ → K, ∑ z ∈ range (γ + 1), g z = g 0 + ∑ z ∈ Ico 1 (γ + 1), g z :=
      fun g => by rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos γ)]
    simp only [periodicPart, earlier, cyc, h, Nat.sub_zero]
    ring
  rw [split, split]
  congr 1
  swap
  · exact S.toSigned.earlier_shift hs st E.ih E.Cper E.Bper i0 i1 j0 j1 k0 k1 sum a0 a1 b0 b1
      c0 c1 abc ma.symm mb.symm mc.symm
  -- the current cost: complete `B^β`, at no cost on the two axes
  obtain ⟨B, per, agree⟩ := S.completion T hs st ne E anchor
  have Bmod : ∀ x : ℤ, B x = B (x % p) := fun x => by
    have h := per.int_mul (x / p) (x % p)
    rw [Int.cast_eq, Int.emod_add_ediv_mul] at h
    exact h
  set C : ℤ → K := tabC Y n 0 with hC
  set b0' : ℤ → K := tabX X n H s with hb
  have axis : ∀ x y w : ℤ, -(e : ℤ) ≤ x → x ≤ n → x ≤ (n : ℤ) + δ - γ + e → -(e : ℤ) ≤ y →
      y ≤ n → -(e : ℤ) ≤ w → w ≤ n → x + y + w = n + δ - γ → (B x - b0' x) * (C y + C w) = 0 := by
    intro x y w x0 x1 x2 y0 y1 w0 w1 h
    by_cases h1 : x = δ - γ
    · have e1 : C w = -C y := by
        rw [hC, S.band.V_skew 0 y, neg_neg]
        congr 1
        omega
      rw [e1, add_neg_cancel, mul_zero]
    by_cases h2 : x = n
    · have low : ∀ v : ℤ, v < t → C v = 0 := fun v hv => S.C_low hv
      rw [low y (by omega), low w (by omega), add_zero, mul_zero]
    rw [agree x x0 x1 x2 h1 h2, sub_self, zero_mul]
  have complete : ∀ i j k : ℤ, -(e : ℤ) ≤ i → i ≤ n → i ≤ (n : ℤ) + δ - γ + e →
      -(e : ℤ) ≤ j → j ≤ n → j ≤ (n : ℤ) + δ - γ + e → -(e : ℤ) ≤ k → k ≤ n →
      k ≤ (n : ℤ) + δ - γ + e → i + j + k = n + δ - γ →
      cyc (fun i j k => C i * (b0' j + b0' k)) i j k
        = cyc (fun i j k => C (i % p) * (B (j % p) + B (k % p))) i j k := by
    intro i j k i0 i1 i2 j0 j1 j2 k0 k1 k2 h
    simp only [cyc]
    rw [hC, ← S.C_emod i0 i1, ← S.C_emod j0 j1, ← S.C_emod k0 k1, ← Bmod, ← Bmod, ← Bmod, ← hC]
    linear_combination -(axis i j k i0 i1 i2 j0 j1 k0 k1 h)
      - axis j k i j0 j1 j2 k0 k1 i0 i1 (by omega)
      - axis k i j k0 k1 k2 i0 i1 j0 j1 (by omega)
  rw [complete i j k i0 i1 i2 j0 j1 j2 k0 k1 k2 sum, complete a b c a0 a1 a2 b0 b1 b2 c0 c1 c2 abc]
  simp only [cyc, ma, mb, mc]

/-- **The cancellation in the cyclic equation.**  At a triple of the window not entirely on `H`,
the periodic part of `eq:overlap-old` vanishes, and therefore so does the old leading part. -/
theorem donor_cancel [CharZero K] (S : Cycle X Y n e H δ d t p L f F) (T : Sites X n H p Q)
    (hs : s = H - δ + γ) (st : s ≤ t + e) (ne : s ≠ t) (E : Earlier X Y n e H δ d t p s γ)
    (anchor : tabX X n H s (H + Q) = tabX X n H s H) {i j k : ℤ} (i0 : -(e : ℤ) ≤ i)
    (i1 : i ≤ n) (i2 : i ≤ (n : ℤ) + δ - γ + e) (j0 : -(e : ℤ) ≤ j) (j1 : j ≤ n)
    (j2 : j ≤ (n : ℤ) + δ - γ + e) (k0 : -(e : ℤ) ≤ k) (k1 : k ≤ n)
    (k2 : k ≤ (n : ℤ) + δ - γ + e) (sum : i + j + k = n + δ - γ)
    (off : ¬(p : ℤ) ∣ i - H ∨ ¬(p : ℤ) ∣ j - H ∨ ¬(p : ℤ) ∣ k - H) :
    periodicPart X Y n H s γ i j k = 0 ∧ oldPart X Y n H s i j k = 0 := by
  have rot : ∀ i j k : ℤ, periodicPart X Y n H s γ j k i = periodicPart X Y n H s γ i j k := by
    intro i j k
    simp only [periodicPart, cyc]
    ring
  have zero : periodicPart X Y n H s γ i j k = 0 := by
    rcases off with h | h | h
    · rw [← rot]
      exact S.donor_recipient T hs st ne E anchor j0 j1 j2 k0 k1 k2 i0 i1 i2 (by omega) h
    · rw [← rot, ← rot]
      exact S.donor_recipient T hs st ne E anchor k0 k1 k2 i0 i1 i2 j0 j1 j2 (by omega) h
    · exact S.donor_recipient T hs st ne E anchor i0 i1 i2 j0 j1 j2 k0 k1 k2 sum h
  refine ⟨zero, ?_⟩
  have h := S.toSigned.overlap_old hs i0 i1 j0 j1 k0 k1 sum
  simp only [periodicPart, cyc] at zero
  simp only [oldPart, cyc] at h ⊢
  linear_combination h - zero

/-- **All fitting active steps of `C^s`** on the regular classes: `C^s_{j+x} = C^s_j` for `x` an
active multiple of `p`, `j` off `H` and `-s`, `-e ≤ j ≤ n - H - β - x + e`. -/
theorem active_shift [CharZero K] (S : Cycle X Y n e H δ d t p L f F) (T : Sites X n H p Q)
    (hs : s = H - δ + γ) (st : s ≤ t + e) (ne : s ≠ t) (E : Earlier X Y n e H δ d t p s γ)
    (anchor : tabX X n H s (H + Q) = tabX X n H s H) {x : ℕ} (x0 : 0 < x) (px : p ∣ x)
    (xm : x + p ≤ n - H) (active : tabX X n H 0 (H + x) ≠ 0) {j : ℤ} (j0 : -(e : ℤ) ≤ j)
    (j1 : j ≤ (n : ℤ) - H - (γ - δ) - x + e) (oH : ¬(p : ℤ) ∣ j - H)
    (os : ¬(p : ℤ) ∣ j + (s : ℤ)) : tabC Y n s (j + x) = tabC Y n s j := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have pm : (p : ℤ) ∣ (n : ℤ) - H := by
    have := Int.natCast_dvd_natCast.2 S.p_m
    rwa [Nat.cast_sub (by omega)] at this
  have pZ : (p : ℤ) ∣ x := Int.natCast_dvd_natCast.2 px
  set k : ℤ := (n : ℤ) - H - (γ - δ) - x - j with hk
  have ok : ¬(p : ℤ) ∣ k - H := fun c => os (by
    have h := (pm.sub pZ).sub c
    rwa [show (n : ℤ) - H - x - (k - H) = j + s by omega] at h)
  have h := (S.donor_cancel T hs st ne E anchor (i := (H : ℤ) + x) (j := j) (k := k) (by omega)
    (by omega) (by omega) j0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inr (Or.inl oH))).2
  have c1 := S.col_zero (y := j) (by omega) oH
  have c2 := S.col_zero (y := k) (by omega) ok
  simp only [oldPart, cyc, c1, c2, zero_mul, add_zero] at h
  rw [show j + ((H : ℤ) + x) - H = j + x by ring] at h
  exact (sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left active)).symm

end Cycle

open SignedWitness in
/-- **Non-vacuity**: at `s = 6 > R = 5`, on the postcomposed tables of `signed_witness`, the
carrier step `x = 20` is active and moves `C^6` from `0`. -/
theorem donors_witness : ∃ X' Y' : ℕ → ℕ → ℚ,
    tabX X' 65 5 0 (5 + (20 : ℕ)) ≠ 0 ∧
      tabC Y' 65 6 (0 + (20 : ℕ)) = tabC Y' 65 6 0 := by
  obtain ⟨X', Y', S', T', E', older, -, anchor, -⟩ := cycle_witness.anchored sites_witness
    (s := 6) (γ := 1) (by omega) Nat.one_pos (by omega) (by omega) regular_witness.1
  have active : tabX X' 65 5 0 (5 + (20 : ℕ)) ≠ 0 := by
    rw [older 0 (by omega)]
    have e1 : tabX X 65 5 0 (5 + (20 : ℕ)) = X (65 - 5 - 20) 20 := by
      unfold tabX zent
      rfl
    rw [e1]
    exact sites_witness.lead
  exact ⟨X', Y', active, S'.active_shift T' (by omega) (by omega) (by omega) E' anchor
    (x := 20) (by omega) dvd_rfl (by omega) active (j := 0) (by omega) (by omega) (by omega)
    (by omega)⟩

end SkewExistenceAyb.TermWindows
