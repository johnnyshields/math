/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.AfterChange.PreChange

/-!
# The divisor of a strict direct-score prefix

In `subsec:pre-change`, the divisor counts both exponents of the actual nonzero entries
strictly before the cutoff. At that divisor, the counted exponent quotients generate
the fitted period in score coordinates. The strict cutoff never counts its own layer.
-/

namespace SkewExistenceAyb.AfterChange

open Finset SkewGluing
open SkewExistenceAyb.History SkewExistenceAyb.Boxes SkewExistenceAyb.Induction

open Classical in
/-- The first exponents of nonzero direct pairs strictly below `m+C`. Skewness makes
counting the second exponents as well redundant. -/
noncomputable def directPrefixExponents (X : ℕ → ℕ → HField) (m C : ℕ) : Finset ℕ :=
  (range (m + C)).filter fun i => ∃ j, i + j < m + C ∧ X i j ≠ 0

/-- The divisor obtained by counting the direct prefix with `p`. -/
noncomputable def directPrefixDivisor (X : ℕ → ℕ → HField) (m p C : ℕ) : ℕ :=
  p.gcd ((directPrefixExponents X m C).gcd id)

private theorem mem_directPrefixExponents {X : ℕ → ℕ → HField} {m C i : ℕ} :
    i ∈ directPrefixExponents X m C ↔ ∃ j, i + j < m + C ∧ X i j ≠ 0 := by
  classical
  rw [directPrefixExponents, mem_filter, mem_range]
  constructor
  · exact And.right
  · rintro ⟨j, fit, ne⟩
    exact ⟨by omega, j, fit, ne⟩

private theorem dvd_directPrefixDivisor_iff {X : ℕ → ℕ → HField} {m p C k : ℕ} :
    k ∣ directPrefixDivisor X m p C ↔
      k ∣ p ∧ ∀ i j, i + j < m + C → X i j ≠ 0 → k ∣ i := by
  constructor
  · intro h
    exact ⟨h.trans (Nat.gcd_dvd_left _ _), fun i j fit ne =>
      (h.trans (Nat.gcd_dvd_right _ _)).trans
        (Finset.gcd_dvd (f := id) (mem_directPrefixExponents.2 ⟨j, fit, ne⟩))⟩
  · rintro ⟨hp, h⟩
    refine Nat.dvd_gcd hp (Finset.dvd_gcd fun i hi => ?_)
    obtain ⟨j, fit, ne⟩ := mem_directPrefixExponents.1 hi
    exact h i j fit ne

/-- The actual counted divisor puts both exponents of every retained pair on its grid. -/
theorem directPrefixDivisor_grid {X : ℕ → ℕ → HField} {m p C s i j : ℕ}
    (skew : ∀ i j, X i j = -X j i) (divisor : directPrefixDivisor X m p C = s)
    (fit : i + j < m + C) (ne : X i j ≠ 0) : s ∣ i ∧ s ∣ j := by
  have h := (dvd_directPrefixDivisor_iff (X := X) (m := m) (p := p) (C := C)).1
    (show s ∣ directPrefixDivisor X m p C by rw [divisor])
  exact ⟨h.2 i j fit ne, h.2 j i (by omega) (by rwa [skew j i, neg_ne_zero])⟩

open Classical in
/-- The second exponents of the retained scores, divided by the fitted step. -/
noncomputable def prefixScoreExponents (X : ℕ → ℕ → HField) (m s W : ℕ) : Finset ℕ :=
  (range (W + 1)).biUnion fun j =>
    (range (m / s + j + 1)).filter fun y => History.score X (m / s) s j (m / s + j - y) ≠ 0

/-- Every counted score has a witness at its actual mirrored site. -/
theorem mem_prefixScoreExponents {X : ℕ → ℕ → HField} {m s W y : ℕ} :
    y ∈ prefixScoreExponents X m s W ↔
      ∃ j ≤ W, y ≤ m / s + j ∧ History.score X (m / s) s j (m / s + j - y) ≠ 0 := by
  classical
  simp only [prefixScoreExponents, mem_biUnion, mem_range, mem_filter, Nat.lt_succ_iff]

/-- The physical divisor makes the gcd of the retained score exponents and `p/s` equal to one. -/
theorem prefixScoreExponents_generate {X : ℕ → ℕ → HField} {m p s W C : ℕ}
    (s0 : 0 < s) (sm : s ∣ m) (cut : C ≤ (W + 1) * s)
    (skew : ∀ i j, X i j = -X j i) (row : ∀ j, X 0 j = 0)
    (low : ∀ i j, i + j < m → X i j = 0)
    (divisor : directPrefixDivisor X m p C = s) :
    ((prefixScoreExponents X m s W).gcd id).gcd (p / s) = 1 := by
  let S := prefixScoreExponents X m s W
  let k := (S.gcd id).gcd (p / s)
  have sp : s ∣ p := by
    rw [← divisor]
    exact Nat.gcd_dvd_left _ _
  have am := Nat.div_mul_cancel sm
  have cutoff : m + C ≤ (m / s + (W + 1)) * s := by
    rw [Nat.add_mul, am]
    exact Nat.add_le_add_left cut _
  have both : ∀ i j, i + j < m + C → X i j ≠ 0 → j / s ∈ S := by
    intro i j fit ne
    obtain ⟨di, dj⟩ := directPrefixDivisor_grid skew divisor fit ne
    have im := Nat.div_mul_cancel di
    have jm := Nat.div_mul_cancel dj
    have total : (i / s + j / s) * s = i + j := by rw [Nat.add_mul, im, jm]
    have lower : m ≤ i + j := le_of_not_gt fun h => ne (low i j h)
    have al : m / s ≤ i / s + j / s :=
      Nat.le_of_mul_le_mul_right (by rwa [am, total]) s0
    have upper : i / s + j / s < m / s + (W + 1) :=
      Nat.lt_of_mul_lt_mul_right (by rw [total]; exact fit.trans_le cutoff)
    have j0 : 0 < j / s := by
      by_contra! hj
      have jz : j = 0 := by rw [Nat.eq_zero_of_le_zero hj, zero_mul] at jm; exact jm.symm
      exact ne (by rw [jz, skew i 0, row, neg_zero])
    let w := i / s + j / s - m / s
    have aw : m / s + w = i / s + j / s := by dsimp [w]; omega
    have iw : i / s < m / s + w := by rw [aw]; omega
    have rev : m / s + w - j / s = i / s := by rw [aw, Nat.add_sub_cancel]
    have mir : m / s + w - i / s = j / s := by rw [aw, Nat.add_sub_cancel_left]
    apply mem_prefixScoreExponents.2
    refine ⟨w, by dsimp [w]; omega, by rw [aw]; omega, ?_⟩
    rw [rev, History.score, ite_eq_left iw, im, mir, jm]
    exact ne
  have kp : s * k ∣ p := by
    rw [← Nat.div_mul_cancel sp, Nat.mul_comm (p / s) s]
    exact Nat.mul_dvd_mul_left s (Nat.gcd_dvd_right _ _)
  have ks' : s * k ∣ directPrefixDivisor X m p C := by
    apply dvd_directPrefixDivisor_iff.2
    refine ⟨kp, fun i j fit ne => ?_⟩
    have ne' : X j i ≠ 0 := by rwa [skew j i, neg_ne_zero]
    have ki : k ∣ i / s := (Nat.gcd_dvd_left _ _).trans
      (Finset.gcd_dvd (f := id) (both j i (by omega) ne'))
    have hi := Nat.mul_dvd_mul_left s ki
    have di := (directPrefixDivisor_grid skew divisor fit ne).1
    rwa [Nat.mul_comm s (i / s), Nat.div_mul_cancel di] at hi
  rw [divisor] at ks'
  have k1 : k ∣ 1 := Nat.dvd_of_mul_dvd_mul_left s0 (by simpa only [mul_one] using ks')
  exact Nat.dvd_one.1 k1

variable {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N}
  {X Y : ℕ → ℕ → HField} {W' : ℤ → HField}

private theorem counted_band_inputs (data : Entry h m n Q t D q₀) (pre : Prepared h m Q p X Y)
    (LD : LeadingData h m n p l W') {s v W C : ℕ}
    (last : W * s + v < C) (cut : C ≤ (W + 1) * s)
    (divisor : directPrefixDivisor X m p C = s) :
    0 < s ∧ s ∣ p ∧
      (∀ i j, i + j ≤ (m / s + W) * s + v → X i j ≠ 0 → s ∣ i ∧ s ∣ j) ∧
      ((prefixScoreExponents X m s W).gcd id).gcd (p / s) = 1 := by
  have H := arrayFacts data pre
  have sp : s ∣ p := by
    rw [← divisor]
    exact Nat.gcd_dvd_left _ _
  have sm := sp.trans LD.p_dvd
  have fit : (m / s + W) * s + v < m + C := by
    rw [Nat.add_mul, Nat.div_mul_cancel sm]
    omega
  have s0 : 0 < s := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at cut; omega
  exact ⟨s0, sp, fun i j h ne => directPrefixDivisor_grid H.X_skew divisor (h.trans_lt fit) ne,
    prefixScoreExponents_generate s0 sm cut H.X_skew H.X_row H.X_below divisor⟩

/-- On a regular fitted residue class, the divisor of the strict direct prefix gives the
step on the actual entries. No separate score-set or support hypothesis is needed. -/
theorem strict_open_counted_regular_period (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s v W τ σ C : ℕ} {l' γ R : ℤ}
    (split : RegularSplit s n ((N : ℤ) - n) v l' τ σ R γ)
    (hprefix : ((m / s + W : ℕ) : ℤ) ≤ R)
    (last : W * s + v < C) (cut : C ≤ (W + 1) * s)
    (divisor : directPrefixDivisor X m p C = s)
    {i : ℤ} (il : l' - ((N : ℤ) - σ) / s ≤ i)
    (ih : i + 1 ≤ ((N : ℤ) - τ) / s) :
    table Y n v s τ 0 (i + 1) = table Y n v s τ 0 i := by
  obtain ⟨s0, sp, grid, gen⟩ := counted_band_inputs data pre LD last cut divisor
  have step := regular_prefix_gcd data LD pQ low mN pre s0 sp split hprefix grid
    (prefixScoreExponents X m s W) (fun _ hy => mem_prefixScoreExponents.1 hy)
    il (by simpa only [gen, Nat.cast_one] using ih)
  simpa only [gen, Nat.cast_one] using step

/-- On a mixed fitted residue class, the divisor of the strict direct prefix gives the
step through the actual physical endpoint. The simultaneous class is not filled in. -/
theorem strict_open_counted_mixed_period (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s v W e l' σ γ R C : ℕ} (vs : v < s) (es : e < s) (γs : γ < s)
    (nN : n + e = N) (total : n + e = R * s + γ)
    (split : n + v = l' * s + σ) (σ0 : 0 < σ) (σs : σ < s)
    (hprefix : m / s + W ≤ R) (last : W * s + v < C) (cut : C ≤ (W + 1) * s)
    (divisor : directPrefixDivisor X m p C = s)
    {i : ℕ} (il : max 1 (l' - (N - σ) / s) ≤ i) (ih : i + 1 ≤ R) :
    table Y n v s 0 0 (i + 1 : ℕ) = table Y n v s 0 0 i := by
  obtain ⟨s0, sp, grid, gen⟩ := counted_band_inputs data pre LD last cut divisor
  have step := mixed_arbitrary_prefix_gcd data LD pQ low mN pre s0 sp vs es γs nN total
    split σ0 σs hprefix grid (prefixScoreExponents X m s W)
    (fun _ hy => mem_prefixScoreExponents.1 hy) il (by simpa only [gen] using ih)
  simpa only [gen] using step

end SkewExistenceAyb.AfterChange
