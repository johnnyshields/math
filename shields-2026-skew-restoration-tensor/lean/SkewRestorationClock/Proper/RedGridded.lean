/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Proper/RedGridded.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Proper.RedPeriod
import SkewRestorationClock.Domino.SignedMiddle

/-!
# `lem:red-supply`: the blue increment at gridded inputs

Formalizes `shields-2026-skew-restoration-clock.tex`, «Active shifts in a proper subgroup»
(`lem:red-supply`, proof): "For gridded `i` and private `j, k`, the additional term in
`eq:red-law` is `Σ_{a<A} R_a(i){G_{A-a}(j) - G_{A-a}(j + i - h + a)}` (`eq:blue-increment`) ...
Every effective `a` is divisible by `q`; both blue addresses have input residue `j` and output
residue `w - k`, hence both ends private.  At fixed low `i` the three combinations are constant as the
lift of `j` varies, and the increments telescope on this fiber.  Thus `eq:blue-increment` is zero at
every lift."

`BlueIncrementVanishes` is that last statement, carried as a named input (the sentence justifying it
is not reconstructed): for every gridded lift `i` and every private-end `j`, the blue increment
`Σ_{a<A, q ∣ a} R_a(i)(G_{A-a}(j) - G_{A-a}(j + i - h + a))` is zero, where `R_a` is the remainder of
the red level `F_a` at the simultaneous class.  `G_period_of_blueIncrement` derives from it, the
period `d_*` of the earlier blue levels at private ends, `R_0(h + n) = θ_n` and the generation of `d_*`,
that `G_A` has period `d_*` at private ends.

Sorry-free.
-/

namespace SkewRestorationClock.Proper

open SkewRestorationClock.Domino

variable {K : Type*} [Field K]

/-- **The blue increment `eq:blue-increment` vanishes at every gridded lift `i` and every private-end
`j`** (the paper's "Thus `eq:blue-increment` is zero at every lift", named input). -/
def BlueIncrementVanishes (q A : ℕ) (w h : ℤ) (R G : ℕ → ℤ → K) (Priv : ℤ → Prop) : Prop :=
  ∀ i j : ℤ, i ≡ w [ZMOD q] → Priv j →
    ∑ a ∈ Finset.range A, (if q ∣ a then R a i * (G (A - a) j - G (A - a) (j + i - h + a)) else 0)
      = 0

/-- **`G_A` has period `d_*` at private ends**, from the vanishing blue increment. -/
theorem G_period_of_blueIncrement [CharZero K] {p q d A : ℕ} (hA : 0 < A) (hp0 : 0 < p)
    (w h : ℤ) (hhw : h ≡ w [ZMOD q]) (R G : ℕ → ℤ → K) (Priv : ℤ → Prop)
    (hPriv : ∀ j m : ℤ, (q : ℤ) ∣ m → (Priv (j + m) ↔ Priv j))
    (hGA : ∀ x, G A (x + p) = G A x)
    (hGlow : ∀ c, 0 < c → c < A → q ∣ A - c → ∀ j, Priv j → G c (j + d) = G c j)
    (θ : ℤ → K) (hθ : ∀ n : ℤ, R 0 (h + n) = θ n) (hdq : (q : ℤ) ∣ d) (hqp : (q : ℤ) ∣ p)
    (hqa : ∀ n : ℤ, 0 < n → n < p → θ n ≠ 0 → (d : ℤ) ∣ n → (q : ℤ) ∣ n)
    (hBI : BlueIncrementVanishes q A w h R G Priv)
    (hgen : (d : ℤ) ∈ AddSubgroup.closure
      (insert (p : ℤ) {n : ℤ | 0 < n ∧ n < p ∧ θ n ≠ 0 ∧ (d : ℤ) ∣ n}))
    {j : ℤ} (hj : Priv j) : G A (j + d) = G A j := by
  classical
  set Rem : ℤ → ℤ → K := fun n j =>
    ∑ a ∈ (Finset.range A).erase 0,
      (if q ∣ a then R a (h + n) * (G (A - a) j - G (A - a) (j + n + a)) else 0) with hRem
  refine G_period_of_active hp0 (G A) hGA Priv hPriv θ Rem ?_ hdq hqp ?_ hgen hj
  · intro n hqn j hj'
    simp only [hRem]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨ha0, haA⟩ := Finset.mem_erase.1 ha
    have haA' := Finset.mem_range.1 haA
    split_ifs with hqa'
    · have hpos : 0 < A - a := by omega
      have hlt : A - a < A := by omega
      have hqna : (q : ℤ) ∣ n + a := dvd_add hqn (Int.natCast_dvd_natCast.2 hqa')
      have hP2 : Priv (j + n + a) := by
        have := (hPriv j (n + a) hqna).2 hj'
        rwa [← add_assoc] at this
      have hqa2 : q ∣ A - (A - a) := by rw [Nat.sub_sub_self haA'.le]; exact hqa'
      rw [hGlow _ hpos hlt hqa2 j hj', show j + d + n + a = (j + n + a) + d by ring,
        hGlow _ hpos hlt hqa2 _ hP2]
    · rfl
  · intro n hn0 hnp hθn hdn j hj'
    have hqn : (q : ℤ) ∣ n := hqa n hn0 hnp hθn hdn
    have hiw : h + n ≡ w [ZMOD q] := by
      have : h + n ≡ h + 0 [ZMOD q] := Int.ModEq.add_left _ ((Int.modEq_zero_iff_dvd).2 hqn)
      rw [add_zero] at this
      exact this.trans hhw
    have h0 := hBI (h + n) j hiw hj'
    have hmem : 0 ∈ Finset.range A := Finset.mem_range.2 hA
    rw [← Finset.add_sum_erase _ _ hmem] at h0
    simp only [dvd_zero, if_true, Nat.sub_zero, hθ, Nat.cast_zero, add_zero] at h0
    have e : j + (h + n) - h = j + n := by ring
    rw [e] at h0
    exact h0

/-- **The three-combination identity in bar form at a triple with one gridded entry.**  The red
levels `F_a = Fb a + R a` (`a < A`) have remainders `R a` supported on the gridded class and
on `q ∣ a`.  If the actual identity holds at `(i, j, k)` with `i, k` private and `j` arbitrary, and the
blue increment vanishes, the identity holds with the means `Fb a` in place of `F_a`. -/
theorem bar_identity_of_actual {q A : ℕ} {w h : ℤ} (F β : ℤ → K) (Fb R G : ℕ → ℤ → K)
    (Priv : ℤ → Prop) (hRw : ∀ a < A, ∀ y, ¬ y ≡ w [ZMOD q] → R a y = 0)
    (hRq : ∀ a < A, ¬ q ∣ a → ∀ y, R a y = 0) (hBI : BlueIncrementVanishes q A w h R G Priv)
    {i j k : ℤ} (hi : ¬ i ≡ w [ZMOD q]) (hk : ¬ k ≡ w [ZMOD q]) (hPi : j ≡ w [ZMOD q] → Priv i)
    (hrefl : ∀ a < A, q ∣ a → G (A - a) k = -G (A - a) (i + j - h + a))
    (hact : (F i * (β j + β k) + F j * (β i + β k) + F k * (β i + β j)) +
      ∑ a ∈ Finset.range A, ysymZ (fun y => Fb a y + R a y) (G (A - a)) i j k = 0) :
    (F i * (β j + β k) + ∑ a ∈ Finset.range A, G (A - a) i * (Fb a j + Fb a k)) +
      (F j * (β i + β k) + ∑ a ∈ Finset.range A, G (A - a) j * (Fb a i + Fb a k)) +
      (F k * (β i + β j) + ∑ a ∈ Finset.range A, G (A - a) k * (Fb a i + Fb a j)) = 0 := by
  classical
  have hsplit : ∀ a ∈ Finset.range A, ysymZ (fun y => Fb a y + R a y) (G (A - a)) i j k =
      (G (A - a) i * (Fb a j + Fb a k) + G (A - a) j * (Fb a i + Fb a k) +
        G (A - a) k * (Fb a i + Fb a j)) + R a j * (G (A - a) i + G (A - a) k) := by
    intro a ha
    unfold ysymZ
    simp only [hRw a (Finset.mem_range.1 ha) i hi, hRw a (Finset.mem_range.1 ha) k hk, add_zero]
    ring
  have hE : ∑ a ∈ Finset.range A, R a j * (G (A - a) i + G (A - a) k) = 0 := by
    by_cases hj : j ≡ w [ZMOD q]
    · have h0 := hBI j i hj (hPi hj)
      rw [← h0]
      refine Finset.sum_congr rfl fun a ha => ?_
      have haA := Finset.mem_range.1 ha
      by_cases hqa : q ∣ a
      · rw [if_pos hqa, hrefl a haA hqa]; ring
      · rw [if_neg hqa, hRq a haA hqa j, zero_mul]
    · exact Finset.sum_eq_zero fun a ha => by rw [hRw a (Finset.mem_range.1 ha) j hj, zero_mul]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hE, add_zero] at hact
  simp only [Finset.sum_add_distrib] at hact ⊢
  linear_combination hact

end SkewRestorationClock.Proper
