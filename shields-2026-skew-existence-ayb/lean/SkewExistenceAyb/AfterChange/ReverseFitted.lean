/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.AfterChange.CountedBands
import SkewExistenceAyb.Periods.FirstFull

/-!
# Fitted pre-change periods in reverse coordinates

At a reverse grade whose whole direct prefix lies strictly before the pulse, the counted score
period gives the actual `tabC` period of `subsec:reverse-clock`. The two mixed orientations are
related by skew reflection. For a positive grade, the two pairs are physical whenever the fitting
interval holds; precisely the simultaneous grid class is not measured.
-/

namespace SkewExistenceAyb.AfterChange

open SkewGluing SkewExistenceAyb.History SkewExistenceAyb.Boxes SkewExistenceAyb.Induction

variable {F G : Diagram} {N m Q t D q₀ p l : ℕ} {h : Coequal F G N}
  {X Y : ℕ → ℕ → HField} {A : ℤ → HField}

private theorem table_zero_read (Y : ℕ → ℕ → HField) {v s τ i b c : ℕ}
    (row : i * s + τ = b) (tot : b + c = N + v) :
    table Y N v s τ 0 i = Y b c := by
  have row' : (i : ℤ) * s + τ = b := by exact_mod_cast row
  have tot' : (b : ℤ) + c = N + v := by exact_mod_cast tot
  unfold table
  rw [row', Nat.cast_zero, zero_mul, add_zero, show (N : ℤ) + v - b = c by omega]
  simp [atZ]

private theorem counted_pair_of_second_off_grid (data : Entry h m N Q t D q₀)
    (LD : LeadingData h m N p l A) (pQ : p ∣ Q) (low : 2 * Q + p ≤ m) (mN : m ≤ N)
    (pre : Prepared h m Q p X Y) {s v W C b c : ℕ}
    (vs : v < s) (room : m / s + W ≤ N / s)
    (last : W * s + v < C) (cut : C ≤ (W + 1) * s)
    (divisor : directPrefixDivisor X m p C = s)
    (b0 : 0 < b) (bN : b + s ≤ N) (cN : c + s ≤ N) (total : b + c + s = N + v)
    (off : ¬s ∣ c) : Y (b + s) c = Y b (c + s) := by
  let i := b / s
  let j := c / s
  let τ := b % s
  let σ := c % s
  let R := N / s
  let γ := N % s
  let q := i + j + 1
  have s0 : 0 < s := by omega
  have bs : i * s + τ = b := by simpa only [i, τ, Nat.mul_comm] using Nat.div_add_mod b s
  have cs : j * s + σ = c := by simpa only [j, σ, Nat.mul_comm] using Nat.div_add_mod c s
  have Ns : R * s + γ = N := by simpa only [R, γ, Nat.mul_comm] using Nat.div_add_mod N s
  have γs : γ < s := Nat.mod_lt _ s0
  have τs : τ < s := Nat.mod_lt _ s0
  have σs : σ < s := Nat.mod_lt _ s0
  have σ0 : 0 < σ := Nat.pos_of_ne_zero fun hz => off (Nat.dvd_of_mod_eq_zero hz)
  have qtot : N + v = q * s + τ + σ := by
    dsimp only [q]
    rw [Nat.add_mul, Nat.add_mul, one_mul]
    omega
  have bnext : (i + 1) * s + τ = b + s := by rw [Nat.add_mul, one_mul]; omega
  have cnext : (j + 1) * s + σ = c + s := by rw [Nat.add_mul, one_mul]; omega
  have read₀ := table_zero_read (Y := Y) bs (show b + (c + s) = N + v by omega)
  have read₁ := table_zero_read (Y := Y) bnext (show b + s + c = N + v by omega)
  rw [Nat.cast_add, Nat.cast_one] at read₁
  rw [← read₀, ← read₁]
  by_cases hτ : τ = 0
  · have split : N + v = q * s + σ := by omega
    have ilo : max 1 (q - (N - σ) / s) ≤ i := by
      have jc : j + 1 ≤ (N - σ) / s := (Nat.le_div_iff_mul_le s0).2 (by omega)
      refine max_le ?_ (Nat.sub_le_iff_le_add.mpr ?_)
      swap
      · simpa only [q, Nat.add_assoc, Nat.add_comm i] using Nat.add_le_add_left jc i
      apply Nat.one_le_iff_ne_zero.2
      intro z
      rw [z, zero_mul, zero_add, hτ] at bs
      omega
    have ihi : i + 1 ≤ R := (Nat.le_div_iff_mul_le s0).2 (by omega)
    simpa only [Nat.cast_add, Nat.cast_one, hτ] using
      strict_open_counted_mixed_period data LD pQ low mN pre vs s0 γs
        (Nat.add_zero N) (by simpa only [Nat.add_zero] using Ns.symm) split σ0 σs
        room last cut divisor ilo ihi
  · have sz : 0 < (s : ℤ) := by exact_mod_cast s0
    have split : RegularSplit s N ((N : ℤ) - N) v q τ σ R γ :=
      { s_pos := sz
        v0 := Int.natCast_nonneg _
        vs := by exact_mod_cast vs
        e0 := by omega
        es := by rwa [sub_self]
        γ0 := Int.natCast_nonneg _
        γs := by exact_mod_cast γs
        total := by rw [sub_self, add_zero]; exact_mod_cast Ns.symm
        split := by exact_mod_cast qtot
        τ0 := by exact_mod_cast (Nat.pos_of_ne_zero hτ)
        τs := by exact_mod_cast τs
        σ0 := by exact_mod_cast σ0
        σs := by exact_mod_cast σs }
    have jc : (j : ℤ) + 1 ≤ ((N : ℤ) - σ) / s := by
      apply (Int.le_ediv_iff_mul_le sz).2
      have eq : ((j : ℤ) + 1) * s + σ = c + s := by exact_mod_cast cnext
      omega
    refine strict_open_counted_regular_period data LD pQ low mN pre split (by exact_mod_cast room)
      last cut divisor (by dsimp only [q]; push_cast; omega) ?_
    apply (Int.le_ediv_iff_mul_le sz).2
    have eq : ((i : ℤ) + 1) * s + τ = b + s := by exact_mod_cast bnext
    omega

/-- The counted prefix period in the fitting interval of `subsec:reverse-clock`, before any
post-pulse carrier enters the last total. In the mixed case with the grid on the second
exponent, use the same measured table on the reflected pair. -/
theorem reverse_fitted_period_before_pulse (data : Entry h m N Q t D q₀)
    (LD : LeadingData h m N p l A) (pQ : p ∣ Q) (low : 2 * Q + p ≤ m) (mN : m ≤ N)
    (pre : Prepared h m Q p X Y) {s v W C : ℕ}
    (v0 : 0 < v) (vs : v < s) (room : m / s + W ≤ N / s)
    (last : W * s + v < C) (cut : C ≤ (W + 1) * s)
    (divisor : directPrefixDivisor X m p C = s)
    {a : ℤ} (a0 : 0 ≤ a) (aN : a + s ≤ (N : ℤ) - v)
    (proper : (s : ℤ) ∣ (N : ℤ) - m + v → ¬(s : ℤ) ∣ a - ((N : ℤ) - m)) :
    tabC Y N v (a + s) = tabC Y N v a := by
  let b := ((N : ℤ) - a - s).toNat
  let c := (a + v).toNat
  have bz : (b : ℤ) = (N : ℤ) - a - s := Int.toNat_of_nonneg (by omega)
  have cz : (c : ℤ) = a + v := Int.toNat_of_nonneg (by omega)
  have b0 : 0 < b := by omega
  have c0 : 0 < c := by omega
  have bN : b + s ≤ N := by omega
  have cN : c + s ≤ N := by omega
  have total : b + c + s = N + v := by omega
  have sm := (show s ∣ p by rw [← divisor]; exact Nat.gcd_dvd_left _ _).trans LD.p_dvd
  have noJoint (db : s ∣ b) (dc : s ∣ c) : False := by
    have sum : (s : ℤ) ∣ (N : ℤ) + v := by
      exact_mod_cast (total ▸ dvd_add (dvd_add db dc) (dvd_refl s))
    have m' : (s : ℤ) ∣ (m : ℤ) := by exact_mod_cast sm
    have b' : (s : ℤ) ∣ (b : ℤ) := by exact_mod_cast db
    apply proper
    · convert sum.sub m' using 1
      ring
    · convert ((dvd_neg.mpr b').sub (dvd_refl (s : ℤ))).add m' using 1
      rw [bz]
      ring
  have eq : Y (b + s) c = Y b (c + s) := by
    by_cases dc : s ∣ c
    · have db : ¬s ∣ b := fun h => noJoint h dc
      have reflect := counted_pair_of_second_off_grid data LD pQ low mN pre vs room last cut divisor
        c0 cN bN (by omega) db
      have sk := (arrayFacts data pre).Y_skew
      rw [sk (b + s) c, sk b (c + s), reflect]
    · exact counted_pair_of_second_off_grid data LD pQ low mN pre vs room last cut divisor
        b0 bN cN total dc
  unfold tabC zent
  rw [show (N : ℤ) - (a + s) = b by omega, show a + s + v = (c + s : ℕ) by omega,
    show (N : ℤ) - a = (b + s : ℕ) by omega, ← cz]
  simpa only [← Nat.cast_add, Int.natCast_nonneg, and_self, ite_true, Int.toNat_natCast]
    using eq.symm

end SkewExistenceAyb.AfterChange
