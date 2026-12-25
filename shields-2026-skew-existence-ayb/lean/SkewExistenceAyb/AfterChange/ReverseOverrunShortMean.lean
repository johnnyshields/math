/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.AfterChange.ReverseOverrunLeadMean

/-! # The short mirrored mean at a reverse overrun

The mirror is taken separately at each actual old cost. Its available fitted
orbit has step `gcd(p,I)` and is not a completed padded interval.
-/
namespace SkewExistenceAyb.AfterChange

open Finset SkewExistenceAyb
open SkewGluing (Diagram)
open SkewExistenceAyb.History SkewExistenceAyb.Boxes SkewExistenceAyb.Induction

/-- The short old carrier leg and its mirror at its own cost. The mirror has
shift `I`, and its first physical exponent lies beyond `2p`. -/
theorem overrun_short_mirror_geometry {N H p I w : ℕ}
    (hH : H ≤ N) (room : 3 * p ≤ N - H) (I0 : 0 < I) (Ip : I < p) (wH : w ≤ H) :
    I + H - w ≤ N ∧ N - (I + H - w) = N - H - I + w ∧
      2 * p < N - (I + H - w) ∧
      ((I + H - w : ℕ) : ℤ) - H + w = I := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [Nat.cast_sub (by omega : w ≤ I + H), Nat.cast_add]
  ring

/-- The actual reflected carrier coefficient is the negative of the original
coefficient; the reflection uses the same old cost `w`. -/
theorem overrun_short_mirror_entry {K : Type*} [Field K] {X : ℕ → ℕ → K}
    {N H I w : ℕ} (IN : I ≤ N) (wH : w ≤ H)
    (skew : ∀ a b, X a b = -X b a) :
    tabX X N H w (I + H - w : ℕ) = -tabX X N H w (N - I : ℕ) := by
  have e := overrun_old_carrier_mirror skew (N := N) (H := H) (w := w) ((N - I : ℕ) : ℤ)
  have eq : (N : ℤ) + H - w - (N - I : ℕ) = ((I + H - w : ℕ) : ℤ) := by omega
  rw [eq] at e
  exact e

/-- Both padded endpoints are actual zeros when the opposite matrix has zero
row and is skew. No periodicity is inferred beyond either endpoint. -/
theorem overrun_partner_true_axes {K : Type*} [Field K] {Y : ℕ → ℕ → K} {N grade : ℕ}
    (skew : ∀ a b, Y a b = -Y b a) (row : ∀ b, Y 0 b = 0) :
    tabC Y N grade N = 0 ∧ tabC Y N grade (-(grade : ℤ)) = 0 := by
  have col : ∀ b, Y b 0 = 0 := fun b => by rw [skew, row, neg_zero]
  constructor
  · simp [tabC, zent, row]
  · simp [tabC, zent, col]

/-- The mirror fits an entire period class and its `I`-translate at every old
partner grade below `H`; this uses the short-leg bound `I<p` and the real box
room `3p ≤ N-H`. -/
theorem overrun_short_class_fit {N H p I grade d M b : ℕ}
    [NeZero M] (hH : H ≤ N) (room : 3 * p ≤ N - H)
    (I0 : 0 < I) (Ip : I < p) (gradeH : grade < H)
    (d0 : 0 < d) (period : M * d = p) (b0 : 0 < b) (bd : b ≤ d) :
    ∀ z : ZMod M, 0 ≤ ((b + z.val * d : ℕ) : ℤ) ∧
      ((b + z.val * d : ℕ) : ℤ) + grade ≤ N ∧
      0 ≤ ((b + z.val * d : ℕ) : ℤ) + I ∧
      ((b + z.val * d : ℕ) : ℤ) + I + grade ≤ N := by
  apply overrun_complete_class_direct_fit d0 b0 bd (I : ℤ) (by omega) ?_ ?_
  · rw [period]
    omega
  · have pe : (M : ℤ) * d = p := by exact_mod_cast period
    omega

/-- A positive period has a nonempty `gcd(p,I)`-orbit. -/
theorem overrun_short_orbit_positive {p I : ℕ} (p0 : 0 < p) :
    0 < p / Nat.gcd p I := by
  have d0 : 0 < Nat.gcd p I := Nat.pos_of_ne_zero fun e => by
    have h := Nat.gcd_dvd_left p I
    rw [e, zero_dvd_iff] at h
    omega
  exact Nat.div_pos (Nat.le_of_dvd p0 (Nat.gcd_dvd_left p I)) d0

/-- The exact higher linked-list grade of a positive old response:
its base grade is `r`, its score index is `(U-w)/L`, and its terminal
test lies strictly before the pulse. -/
theorem overrun_short_higher_linked_grade {N H δ U r L w : ℕ}
    (hH : H ≤ N) (hδ : δ ≤ H) (L0 : 0 < L)
    (Lm : L ∣ N - H) (LU : L ∣ U) (Lw : L ∣ w)
    (old : U < H - δ) (pulse : H - δ < U + r) (last : U + r < H)
    (r0 : 0 < r) (rL : r < L) (sL : U + r - (H - δ) < L)
    (wold : w < H - δ) (w0 : 0 < w) (wU : w ≤ U) :
    0 < U + r - w ∧ U + r - w < H - δ ∧ r < L ∧
      (U - w) / L * L + r = U + r - w ∧
      (N - H) / L + (U - w) / L ≤ N / L := by
  have grade := overrun_positive_old_partner_bounds hδ old pulse last r0 L0 sL wold w0 wU Lw
  have d : L ∣ U - w := Nat.dvd_sub LU Lw
  have div : (U - w) / L * L = U - w := Nat.div_mul_cancel d
  have dm : (N - H) / L * L = N - H := Nat.div_mul_cancel Lm
  refine ⟨grade.1, grade.2.1, rL, by omega, ?_⟩
  apply (Nat.le_div_iff_mul_le L0).2
  rw [Nat.add_mul, dm, div]
  omega

/-- The short mirrored mean at one positive old cost. The exact remaining
measured input is the `p`-step of that old partner grade on its fitted
`gcd(p,I)` class, including the indicated class condition. -/
theorem overrun_short_mirror_mean {X Y : ℕ → ℕ → HField}
    {N H δ U r L p I w b : ℕ} [NeZero (p / Nat.gcd p I)]
    (hH : H ≤ N) (room : 3 * p ≤ N - H)
    (p0 : 0 < p) (I0 : 0 < I) (Ip : I < p)
    (hδ : δ ≤ H) (old : U < H - δ) (pulse : H - δ < U + r)
    (last : U + r < H) (r0 : 0 < r) (L0 : 0 < L)
    (sL : U + r - (H - δ) < L)
    (wold : w < H - δ) (w0 : 0 < w) (wU : w ≤ U) (Lw : L ∣ w)
    (b0 : 0 < b) (bd : b ≤ Nat.gcd p I)
    (skew : ∀ a b, X a b = -X b a)
    (step : ∀ z : ℤ, 0 ≤ z → z + p ≤ (N : ℤ) - (U + r - w : ℕ) →
      (Nat.gcd p I : ℤ) ∣ z - b →
      tabC Y N (U + r - w) (z + p) = tabC Y N (U + r - w) z) :
    0 < U + r - w ∧ U + r - w < H - δ ∧
      ∑ z : ZMod (p / Nat.gcd p I), tabX X N H w (N - I : ℕ) *
        (tabC Y N (U + r - w) (b + (Nat.gcd p I : ℤ) * z.val) -
         tabC Y N (U + r - w) (b + (Nat.gcd p I : ℤ) * z.val + I)) = 0 := by
  have grade := overrun_positive_old_partner_bounds hδ old pulse last r0 L0 sL wold w0 wU Lw
  refine ⟨grade.1, grade.2.1, ?_⟩
  have wH : w ≤ H := by omega
  let d := Nat.gcd p I
  let M := p / d
  have d0 : 0 < d := Nat.pos_of_ne_zero fun e => by
    have h : d ∣ p := Nat.gcd_dvd_left p I
    rw [e, zero_dvd_iff] at h
    omega
  have dp : d ∣ p := Nat.gcd_dvd_left p I
  have dI : d ∣ I := Nat.gcd_dvd_right p I
  have period : M * d = p := Nat.div_mul_cancel dp
  have prod : d * M = p := by rw [Nat.mul_comm, period]
  have Ip' : d * (I / d) = I := by rw [Nat.mul_comm, Nat.div_mul_cancel dI]
  have fit := overrun_short_class_fit hH room I0 Ip (show U + r - w < H by omega)
    d0 period b0 bd
  let shift : ℤ := I / d
  have castI : (d : ℤ) * shift = I := by
    dsimp [shift]
    exact_mod_cast Ip'
  have fit' : ∀ z : ZMod M, 0 ≤ (b : ℤ) + (d : ℤ) * z.val ∧
      (b : ℤ) + (d : ℤ) * z.val ≤ (N : ℤ) - (U + r - w : ℕ) ∧
      0 ≤ (b : ℤ) + (d : ℤ) * z.val + d * shift ∧
      (b : ℤ) + (d : ℤ) * z.val + d * shift ≤ (N : ℤ) - (U + r - w : ℕ) := by
    intro z
    have t := fit z
    rw [castI]
    push_cast at t
    simp only [mul_comm (z.val : ℤ) (d : ℤ)] at t
    omega
  have step' : ∀ z : ℤ, 0 ≤ z → z + (d * M : ℕ) ≤ (N : ℤ) - (U + r - w : ℕ) →
      (d : ℤ) ∣ z - b →
      tabC Y N (U + r - w) (z + (d * M : ℕ)) = tabC Y N (U + r - w) z := by
    simpa only [prod] using step
  obtain ⟨f, a, readings⟩ := overrun_leading_orbit_transport (Y := Y)
    (N := N) (T := U + r - w) (L := d) (M := M) d0 b shift step' fit'
  have mean : ∑ z : ZMod M, tabX X N H w (I + H - w : ℕ) *
      (tabC Y N (U + r - w) (b + (d : ℤ) * z.val) -
       tabC Y N (U + r - w) (b + (d : ℤ) * z.val + d * shift)) = 0 := by
    simp_rw [(readings _).1, (readings _).2, ← mul_sum]
    rw [sum_sub_distrib, show ∑ z : ZMod M, f (z + a) = ∑ z : ZMod M, f z from
      Equiv.sum_comp (Equiv.addRight a) f, sub_self, mul_zero]
  have mirror := overrun_short_mirror_entry (X := X) (N := N) (H := H)
    (I := I) (w := w) (by omega) wH skew
  rw [mirror, castI] at mean
  have negMean : -(∑ z : ZMod M, tabX X N H w (N - I : ℕ) *
      (tabC Y N (U + r - w) (b + (d : ℤ) * z.val) -
       tabC Y N (U + r - w) (b + (d : ℤ) * z.val + I))) = 0 := by
    simpa only [neg_mul, sum_neg_distrib] using mean
  exact neg_eq_zero.mp negMean

/-- The whole positive old-cost sum has zero short mirrored mean once each
active grade supplies its own measured `p`-step. The cost-zero leading response
is deliberately not included. -/
theorem overrun_short_positive_old_sum_mean
    {X Y : ℕ → ℕ → HField} {N H δ U r L p P I b : ℕ}
    [NeZero (p / Nat.gcd p I)]
    (hH : H ≤ N) (room : 3 * p ≤ N - H)
    (p0 : 0 < p) (I0 : 0 < I) (Ip : I < p)
    (hδ : δ ≤ H) (old : U < H - δ) (pulse : H - δ < U + r)
    (last : U + r < H) (r0 : 0 < r) (L0 : 0 < L)
    (sL : U + r - (H - δ) < L)
    (b0 : 0 < b) (bd : b ≤ Nat.gcd p I)
    (skew : ∀ a b, X a b = -X b a)
    (divisor : directPrefixDivisor X (N - H) p (H - δ) = P) (LP : L ∣ P)
    (Lm : L ∣ N - H)
    (activeMax : ∀ w < H - δ, tabX X N H w (N - I : ℕ) ≠ 0 → w ≤ U)
    (steps : ∀ w, 0 < w → w < H - δ → tabX X N H w (N - I : ℕ) ≠ 0 →
      ∀ z : ℤ, 0 ≤ z → z + p ≤ (N : ℤ) - (U + r - w : ℕ) →
        (Nat.gcd p I : ℤ) ∣ z - b →
        tabC Y N (U + r - w) (z + p) = tabC Y N (U + r - w) z) :
    ∑ z : ZMod (p / Nat.gcd p I), ∑ w ∈ Ico 1 (H - δ),
      tabX X N H w (N - I : ℕ) *
        (tabC Y N (H - δ + (U + r - (H - δ)) - w)
            (b + (Nat.gcd p I : ℤ) * z.val) -
         tabC Y N (H - δ + (U + r - (H - δ)) - w)
            (b + (Nat.gcd p I : ℤ) * z.val + I)) = 0 := by
  have grid := reverse_overrun_old_grid_of_counted hH hδ skew divisor LP
  rw [sum_comm]
  apply sum_eq_zero
  intro w hw
  have w0 : 0 < w := (mem_Ico.mp hw).1
  have wold : w < H - δ := (mem_Ico.mp hw).2
  by_cases zero : tabX X N H w (N - I : ℕ) = 0
  · simp [zero]
  have Lw := overrun_old_cost_grid hH hδ Lm grid wold zero
  have mean := overrun_short_mirror_mean hH room p0 I0 Ip hδ old pulse last r0 L0 sL
    wold w0 (activeMax w wold zero) Lw b0 bd skew (steps w w0 wold zero)
  have grade : H - δ + (U + r - (H - δ)) - w = U + r - w := by omega
  simpa only [grade] using mean.2.2

/-- In the independently measured small-grade range, the earlier partner
`p`-step required by the short mean follows from the actual pre-change period. -/
theorem overrun_short_mirror_mean_from_measured_small
    {F G : Diagram} {N H δ U r L p P I w b Q t D q₀ l a g : ℕ}
    {h : Coequal F G N} {X Y : ℕ → ℕ → HField} {A : ℤ → HField}
    [NeZero (p / Nat.gcd p I)]
    (data : Entry h (N - H) N Q t D q₀)
    (LD : LeadingData h (N - H) N p l A)
    (pQ : p ∣ Q) (low : 2 * Q + p ≤ N - H)
    (pre : Prepared h (N - H) Q p X Y)
    (hH : H ≤ N) (room : 3 * p ≤ N - H)
    (p0 : 0 < p) (I0 : 0 < I) (Ip : I < p)
    (hδ : δ ≤ H) (old : U < H - δ) (pulse : H - δ < U + r)
    (last : U + r < H) (r0 : 0 < r) (L0 : 0 < L)
    (sL : U + r - (H - δ) < L)
    (wold : w < H - δ) (w0 : 0 < w) (wU : w ≤ U) (Lw : L ∣ w)
    (b0 : 0 < b) (bd : b ≤ Nat.gcd p I)
    (divisor : directPrefixDivisor X (N - H) p (H - δ) = P)
    (gP : g ∣ P) (gH : g ∣ H) (ag : a ∣ g) (g0 : 0 < g) (gap : a + δ ≤ g)
    (small : U + r - w < a) :
    0 < U + r - w ∧ U + r - w < H - δ ∧
      ∑ z : ZMod (p / Nat.gcd p I), tabX X N H w (N - I : ℕ) *
        (tabC Y N (U + r - w) (b + (Nat.gcd p I : ℤ) * z.val) -
         tabC Y N (U + r - w) (b + (Nat.gcd p I : ℤ) * z.val + I)) = 0 := by
  have facts := arrayFacts data pre
  have grade := overrun_positive_old_partner_bounds hδ old pulse last r0 L0 sL wold w0 wU Lw
  have Pp : P ∣ p := by rw [← divisor]; exact Nat.gcd_dvd_left _ _
  have div' : directPrefixDivisor X (N - H) p (N - (N - H) - δ) = P := by
    simpa only [Nat.sub_sub_self hH] using divisor
  have gH' : g ∣ N - (N - H) := by simpa only [Nat.sub_sub_self hH] using gH
  apply overrun_short_mirror_mean hH room p0 I0 Ip hδ old pulse last r0 L0
    sL wold w0 wU Lw b0 bd facts.X_skew
  intro z z0 zN _
  have d : (P : ℤ) ∣ (z + p) - z := by
    have e : (P : ℤ) ∣ (p : ℤ) := by exact_mod_cast Pp
    simpa only [add_sub_cancel_left] using e
  symm
  apply pre_change_period data LD pQ low (Nat.sub_le N H) pre div'
    (by simpa only [Nat.sub_sub_self hH] using (show δ < H by omega))
    gP gH' ag g0 gap (U + r - w) grade.1 small z (z + p) z0 (by omega)
    (by positivity) (by omega) d

end SkewExistenceAyb.AfterChange
