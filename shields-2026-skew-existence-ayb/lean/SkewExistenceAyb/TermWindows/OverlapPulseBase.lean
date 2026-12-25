/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TermWindows.OverlapFullAges

/-!
# The base of the signed induction: the cost `R = H - δ`

At `s = R` the older list `B^{-δ}_i = tabX X n H R i` is the pulse itself.  The hypothesis
`grid` says that it vanishes at the positions on `d`; with `Band.actual` and the blanks, the pulse
`f` completes it on all of `[-e, n]`.

* `Cycle.pulse_completion` : the padded profile completion of `B^R`, periodic of period `d`;
* `Cycle.base_completion` : the premise `Earlier.Bper` at `s - z = R`, also on later tables;
* `Cycle.pure_equation` : after the homogeneous pulse is removed, `eq:overlap-old` at `γ = 0` is
  the pure comparison with the older leading carrier;
* `Cycle.base_earlier`, `Cycle.base_anchor` : the earlier premises and the anchor hold at `R`
  with no change of variable;
* `Cycle.base_period` : the `p`-period of `C^R`, the simultaneous class omitted;
* `base_witness` : all premises on the tables of `signed_witness`.
-/

namespace SkewExistenceAyb.TermWindows

open Finset SkewExistenceAyb SkewExistenceAyb.Terminal

namespace Cycle

variable {K : Type*} [Field K] {X Y : ℕ → ℕ → K} {n e H δ d t p L Q : ℕ}
  {f : ZMod d → K} {F : ZMod L → K}

/-- **The completion at `s = R`.**  `B^R` is the pulse on the whole interval `[-e, n]`: below zero
both are blank, off `d` by `Band.actual`, and on `d` both vanish. -/
theorem pulse_completion (S : Cycle X Y n e H δ d t p L f F)
    (grid : ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0) {x : ℤ}
    (x0 : -(e : ℤ) ≤ x) (x1 : x ≤ n) : tabX X n H (H - δ) x = f x := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have δH := S.band.δ_le
  have conv : tabX X n H (H - δ) x = tabX X n δ 0 x := by
    unfold tabX
    congr 1
    omega
  rw [conv]
  rcases lt_or_ge x 0 with neg | nonneg
  · rw [S.band.blank x x0 (by omega)]
    unfold tabX
    exact zent_neg_right X (by omega)
  by_cases dx : (d : ℤ) ∣ x
  · have f0 := S.band.blank 0 (by omega) (by omega)
    rw [Int.cast_zero] at f0
    rw [grid x nonneg x1 dx, (ZMod.intCast_zmod_eq_zero_iff_dvd x d).2 dx, f0]
  · exact S.band.actual x nonneg x1 dx

/-- **The premise `Bper` at `s - z = R`**: the pulse, lifted to period `p`, completes `B^{s-z}` on
all of `[-e, n]`; neither axis is needed.  `X'` is any table with the same older grade `R`, such as
one reached by changes of variable of orders above `R`. -/
theorem base_completion (S : Cycle X Y n e H δ d t p L f F) (dp : d ∣ p)
    (grid : ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0) {X' : ℕ → ℕ → K}
    (same : ∀ i : ℤ, tabX X' n H (H - δ) i = tabX X n H (H - δ) i) {s z : ℕ}
    (sz : s - z = H - δ) :
    ∃ B : ℤ → K, Function.Periodic B p ∧
      ∀ x : ℤ, -(e : ℤ) ≤ x → x ≤ n → B x = tabX X' n H (s - z) x := by
  refine ⟨fun x => f x, fun x => ?_, fun x x0 x1 => ?_⟩
  · change f ((x + (p : ℤ) : ℤ) : ZMod d) = f (x : ZMod d)
    rw [Int.cast_add, Int.cast_natCast, (ZMod.natCast_eq_zero_iff p d).2 dp, add_zero]
  · rw [sz, same, S.pulse_completion grid x0 x1]

/-- **The pure comparison at `R`.**  The homogeneous pulse cancels against `C` term by term, so
`eq:overlap-old` at `γ = 0` involves only the older leading carrier. -/
theorem pure_equation (S : Cycle X Y n e H δ d t p L f F)
    (grid : ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    (band0 : BandAt Y n d t 0) {i j k : ℤ} (i0 : -(e : ℤ) ≤ i) (i1 : i ≤ n)
    (j0 : -(e : ℤ) ≤ j) (j1 : j ≤ n) (k0 : -(e : ℤ) ≤ k) (k1 : k ≤ n) (sum : i + j + k = n + δ) :
    oldPart X Y n H (H - δ) i j k = 0 := by
  have h := S.toSigned.overlap_old (γ := 0) (s := H - δ) (add_zero _).symm i0 i1 j0 j1 k0 k1
    (by rw [Nat.cast_zero, sub_zero]; exact sum)
  have cn : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff n d).2 S.band.d_n
  have hom : ∀ i j k : ℤ, -(e : ℤ) ≤ j → j ≤ n → -(e : ℤ) ≤ k → k ≤ n → i + j + k = n + δ →
      tabC Y n 0 i * (tabX X n H (H - δ) j + tabX X n H (H - δ) k) = 0 := by
    intro i j k j0 j1 k0 k1 h
    by_cases c : tabC Y n 0 i = 0
    · rw [c, zero_mul]
    have ci : (i : ZMod d) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd i d).2 ((band0.1 (Nat.zero_le _)) i c).1
    have e1 : (j : ZMod d) = δ - k := by
      have h' := congrArg (fun x : ℤ => (x : ZMod d)) h
      simp only [Int.cast_add, Int.cast_natCast, ci, cn, zero_add] at h'
      linear_combination h'
    rw [S.pulse_completion grid j0 j1, S.pulse_completion grid k0 k1, e1, S.band.odd,
      neg_add_cancel, mul_zero]
  simp only [cyc, zero_add, range_one, sum_singleton, Nat.sub_zero] at h
  simp only [oldPart, cyc]
  rw [hom i j k j0 j1 k0 k1 sum, hom j k i k0 k1 i0 i1 (by omega),
    hom k i j i0 i1 j0 j1 (by omega), add_zero, add_zero, add_zero] at h
  exact h

/-- **The earlier premises at `R`**: only the leading band is needed. -/
theorem base_earlier (band0 : BandAt Y n d t 0) : Earlier X Y n e H δ d t p (H - δ) 0 := by
  refine ⟨fun z hz => ?_, fun z z0 z1 => by omega, fun z z0 z1 => by omega⟩
  rwa [Nat.le_zero.1 hz]

/-- **The anchor at `R`** holds in the given tables, since the pulse has period `d ∣ Q`. -/
theorem base_anchor (S : Cycle X Y n e H δ d t p L f F) (T : Sites X n H p Q) (dp : d ∣ p)
    (grid : ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0) :
    tabX X n H (H - δ) (H + Q) = tabX X n H (H - δ) H := by
  have Qbig := T.big
  have Hp := S.H_p
  rw [S.pulse_completion grid (by omega) (by omega), S.pulse_completion grid (by omega) (by omega),
    Int.cast_add, Int.cast_natCast Q, (ZMod.natCast_eq_zero_iff Q d).2 (dp.trans T.p_Q), add_zero]

/-- **The period of `C^R`** on `[-e, n - R + e]`, the simultaneous class `H ≡ -R` omitted. -/
theorem base_period [CharZero K] (S : Cycle X Y n e H δ d t p L f F) (T : Sites X n H p Q)
    (dp : d ∣ p) (grid : ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    (band0 : BandAt Y n d t 0)
    (gen : AddSubgroup.closure {z : ZMod ((n - H) / p) | ∃ i, i < (n - H) / p ∧
      X (n - H - i * p) (i * p) ≠ 0 ∧ (i : ZMod ((n - H) / p)) = z} = ⊤)
    {y z : ℤ} (y0 : -(e : ℤ) ≤ y) (y1 : y ≤ (n : ℤ) - (H - δ : ℕ) + e) (z0 : -(e : ℤ) ≤ z)
    (z1 : z ≤ (n : ℤ) - (H - δ : ℕ) + e) (yz : (p : ℤ) ∣ y - z)
    (simul : ¬(p ∣ H + (H - δ) ∧ (p : ℤ) ∣ y - H)) :
    tabC Y n (H - δ) y = tabC Y n (H - δ) z := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  exact S.period T (add_zero _).symm (by omega) (by omega) (base_earlier band0)
    (S.base_anchor T dp grid) gen y0 y1 z0 z1 yz simul

end Cycle

open SignedWitness in
/-- **Non-vacuity of the premises** at `R = 5` on the tables of `signed_witness`. -/
theorem base_witness :
    (∀ k : ℤ, 0 ≤ k → k ≤ (65 : ℕ) → (5 : ℤ) ∣ k → tabX X 65 0 0 k = 0) ∧ BandAt Y 65 5 10 0 ∧
      tabC Y 65 5 45 = tabC Y 65 5 5 := by
  have grid : ∀ k : ℤ, 0 ≤ k → k ≤ (65 : ℕ) → (5 : ℤ) ∣ k → tabX X 65 0 0 k = 0 := by
    intro k k0 k1 dk
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le k0
    have m5 : 5 ∣ m := by exact_mod_cast dk
    have mn : m ≤ 65 := by omega
    have e1 : tabX X 65 0 0 m = X (65 - m) m := by
      unfold tabX zent
      rw [ite_eq_left (by omega)]
      congr 1
      omega
    have h0 : h m = 0 := by
      unfold h
      split_ifs
      · exact SkewExistenceAyb.Terminal.Witness.f_five m m5
      · rfl
    rw [e1]
    unfold X LagWitness.tab
    rw [ite_eq_right (show 65 - m + m ≠ 60 by omega), ite_eq_left (by omega), zero_add, h0]
  have band0 : BandAt Y 65 5 10 0 := regular_witness.1.ih 0 (Nat.zero_le _)
  have gen : AddSubgroup.closure {z : ZMod ((65 - 5) / 20) | ∃ i, i < (65 - 5) / 20 ∧
      X (65 - 5 - i * 20) (i * 20) ≠ 0 ∧ (i : ZMod ((65 - 5) / 20)) = z} = ⊤ := by
    have gen3 : AddSubgroup.closure {z : ZMod 3 | ∃ i, i < 3 ∧
        X (65 - 5 - i * 20) (i * 20) ≠ 0 ∧ (i : ZMod 3) = z} = ⊤ := by
      have one : (1 : ZMod 3) ∈ AddSubgroup.closure {z : ZMod 3 | ∃ i, i < 3 ∧
          X (65 - 5 - i * 20) (i * 20) ≠ 0 ∧ (i : ZMod 3) = z} :=
        AddSubgroup.subset_closure ⟨1, by omega, sites_witness.lead, Nat.cast_one⟩
      refine eq_top_iff.2 fun z _ => ?_
      have e : z.val • (1 : ZMod 3) = z := by rw [nsmul_one, ZMod.natCast_zmod_val]
      exact e ▸ AddSubgroup.nsmul_mem _ one z.val
    exact gen3
  exact ⟨grid, band0, cycle_witness.base_period sites_witness (by omega) grid band0 gen
    (y := 45) (z := 5) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩

end SkewExistenceAyb.TermWindows
