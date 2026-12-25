/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.WindowArrays
import SkewExistenceAyb.History.MixedTerminal
import SkewExistenceAyb.History.Splits
import SkewExistenceAyb.History.GroupTriple

/-!
# Full and short means of a grid-leg row

The summation in `eq:short-older`, before any frequency separation.  The summands in the
row equation are already the *combined* physical products: in particular this file does not
identify a shared zero landing with a cyclic value term by term.
-/

namespace SkewExistenceAyb.History

open Finset

variable {K : Type*} [Field K] [CharZero K]
variable {L : ℕ} [NeZero L]

omit [CharZero K] in
/-- A cyclic difference has mean zero. -/
theorem grid_difference_sum (P : ZMod L → K) (d : ZMod L) :
    ∑ i, (P i - P (i - d)) = 0 := by
  rw [sum_sub_distrib]
  have e : ∑ i : ZMod L, P (i - d) = ∑ i, P i := by
    exact Equiv.sum_comp (Equiv.subRight d) P
  rw [e, sub_self]

/-- On a full cycle, a mean-zero earlier sum and the leading cyclic difference kill the
constant grid-leg charge.  This is the full-mean step in the analysis of `eq:short-older`. -/
theorem grid_charge_full_mean (P Z : ZMod L → K) (A lam : K) (d : ZMod L)
    (mean : ∑ i, Z i = 0)
    (row : ∀ i, Z i + A * (P i - P (i - d)) + lam = 0) : lam = 0 := by
  have e := sum_eq_zero (s := univ) (f := fun i : ZMod L =>
    Z i + A * (P i - P (i - d)) + lam) (fun i _ => row i)
  simp only [sum_add_distrib, ← mul_sum, mean, grid_difference_sum, mul_zero, add_zero,
    zero_add, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne L))

omit [CharZero K] in
/-- The short cycle leaves exactly one defect.  The equation is imposed only on the `L-1`
physical classes.  The missing cyclic increment and missing earlier sum are introduced only
after the existing terms have been combined; they are not asserted to be physical values. -/
theorem grid_charge_short_mean (P Z : ZMod L → K) (A lam : K) (d hole : ZMod L)
    (mean : ∑ i, Z i = 0)
    (row : ∀ i, i ≠ hole → Z i + A * (P i - P (i - d)) + lam = 0) :
    Z hole + A * (P hole - P (hole - d)) = ((L - 1 : ℕ) : K) * lam := by
  have e : ∑ i : ZMod L, (Z i + A * (P i - P (i - d)) + lam) =
      Z hole + A * (P hole - P (hole - d)) + lam := by
    exact Fintype.sum_eq_single hole (fun i hi => row i hi)
  have all : ∑ i : ZMod L, (Z i + A * (P i - P (i - d)) + lam) = (L : K) * lam := by
    simp only [sum_add_distrib, ← mul_sum, mean, grid_difference_sum, mul_zero, add_zero,
      zero_add, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  rw [all] at e
  have cast : ((L - 1 : ℕ) : K) = (L : K) - 1 := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)), Nat.cast_one]
  rw [cast]
  linear_combination -e

open SkewGluing SkewExistenceAyb.Induction SkewExistenceAyb.Boxes

variable {F B : Diagram} {N m n : ℕ} {h : Coequal F B N} {X Y : ℕ → ℕ → HField}

/-- At a grid leg without earlier incidences, the actual regular terminal test reduces the
grid-leg charge to the two physical leading products.  No value is assigned to an omitted
or shared landing.  The private charges have already been discharged. -/
theorem grid_charge_single_physical (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s γ v y b c : ℕ} (γs : γ < s) (yR : y ≤ R)
    (total : y * s + b + c = R * s + (n + v))
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (pb : ¬s ∣ b) (pc : ¬s ∣ c) (yN : y * s ≤ N) (bN : b ≤ N) (cN : c ≤ N)
    (lower : ∀ l < R, y ≤ l → X (y * s) ((l - y) * s) = 0)
    (zero_b : charge X Y n R s γ v b c = 0)
    (zero_c : charge X Y n R s γ v c (y * s : ℕ) = 0) :
    charge X Y n R s γ v (y * s) b =
      (if (R - y) * s ≤ b then X (y * s) ((R - y) * s) *
        Y (b - (R - y) * s) c else 0) +
      (if (R - y) * s ≤ c then X (y * s) ((R - y) * s) *
        Y (c - (R - y) * s) b else 0) := by
  have e := terminal_equation H total grid pb pc yN bN cN
  rw [direct_single γs yR grid lower (fun q => Y (b - q) c),
    direct_single γs yR grid lower (fun q => Y (c - q) b), zero_b, zero_c,
    add_zero, add_zero] at e
  exact e.symm

/-- At a site with no direct incidence at any score through `R`, the actual grid-leg charge
vanishes as soon as the **sum** of the two private-leg charges vanishes.  The private terms
are kept paired, so this also covers cancellation of a genuine shared joint contribution. -/
theorem grid_charge_no_direct (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s γ v y b c : ℕ} (γs : γ < s) (yR : y ≤ R)
    (total : y * s + b + c = R * s + (n + v))
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (pb : ¬s ∣ b) (pc : ¬s ∣ c) (yN : y * s ≤ N) (bN : b ≤ N) (cN : c ≤ N)
    (lower : ∀ l < R, y ≤ l → X (y * s) ((l - y) * s) = 0)
    (last : X (y * s) ((R - y) * s) = 0)
    (private_pair : charge X Y n R s γ v b c + charge X Y n R s γ v c (y * s : ℕ) = 0) :
    charge X Y n R s γ v (y * s) b = 0 := by
  have e := terminal_equation H total grid pb pc yN bN cN
  rw [direct_single γs yR grid lower (fun q => Y (b - q) c),
    direct_single γs yR grid lower (fun q => Y (c - q) b), last] at e
  simp only [zero_mul, ite_self, zero_add] at e
  linear_combination -e - private_pair

/-- The physical grid-leg transfer at an unshared regular split where both leading products
fit.  Both readings of the cycle are true array entries, not completed values at a shared zero. -/
theorem grid_charge_single_transfer (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s γ v y b c : ℕ} (γs : γ < s) (yR : y ≤ R)
    (total : y * s + b + c = R * s + (n + v))
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (pb : ¬s ∣ b) (pc : ¬s ∣ c) (yN : y * s ≤ N) (bN : b ≤ N) (cN : c ≤ N)
    (lower : ∀ l < R, y ≤ l → X (y * s) ((l - y) * s) = 0)
    (zero_b : charge X Y n R s γ v b c = 0)
    (zero_c : charge X Y n R s γ v c (y * s : ℕ) = 0)
    (bd : (R - y) * s ≤ b) (cd : (R - y) * s ≤ c) :
    charge X Y n R s γ v (y * s) b =
      X (y * s) ((R - y) * s) *
        (cycleY Y n v ((b - (R - y) * s : ℕ) : ℤ) - cycleY Y n v (b : ℤ)) := by
  have dsum : y * s + (R - y) * s = R * s := by
    rw [← add_mul, Nat.add_sub_cancel' yR]
  have bc : b + c = (R - y) * s + (n + v) := by omega
  have first : cycleY Y n v ((b - (R - y) * s : ℕ) : ℤ) =
      Y (b - (R - y) * s) c := by
    unfold cycleY atZ
    have e : (n : ℤ) + v - ((b - (R - y) * s : ℕ) : ℤ) = c := by
      rw [Nat.cast_sub bd]
      have bc' := congrArg (Nat.cast : ℕ → ℤ) bc
      push_cast at bc'
      omega
    rw [e, ite_eq_left (show 0 ≤ ((b - (R - y) * s : ℕ) : ℤ) ∧ 0 ≤ (c : ℤ) by omega),
      Int.toNat_natCast, Int.toNat_natCast]
  have second : cycleY Y n v (b : ℤ) = Y b (c - (R - y) * s) := by
    unfold cycleY atZ
    have e : (n : ℤ) + v - (b : ℤ) = (c - (R - y) * s : ℕ) := by
      rw [Nat.cast_sub cd]
      have bc' := congrArg (Nat.cast : ℕ → ℤ) bc
      push_cast at bc'
      omega
    rw [e, ite_eq_left (show 0 ≤ (b : ℤ) ∧ 0 ≤ ((c - (R - y) * s : ℕ) : ℤ) by omega),
      Int.toNat_natCast, Int.toNat_natCast]
  rw [first, second, grid_charge_single_physical H γs yR total grid pb pc yN bN cN lower zero_b zero_c,
    ite_eq_left bd, ite_eq_left cd, H.Y_skew (c - (R - y) * s) b]
  ring

/-- Full-cycle zero for a single visible grid row.  Every index is an actual regular split,
the two private charges vanish, and the two leading products fit physically.  `read` identifies
those physical entries with the indicated `L`-cycle.  All lifts have the same residue `x`,
so the array charge is the same completed `eq:cost-charge` at every start. -/
theorem grid_charge_single_full (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s γ e v y : ℕ} [NeZero s] (γs : γ < s) (yR : y ≤ R)
    (NR : N = R * s + γ) (nN : n + e = N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (yN : y * s ≤ N)
    (lower : ∀ l < R, y ≤ l → X (y * s) ((l - y) * s) = 0)
    (f : ℕ → ZMod s → HField)
    (cycle : ∀ j ≤ v, ∀ z : ℤ, min 0 ((j : ℤ) - e) ≤ z →
      z ≤ max (N : ℤ) (n + j) → cycleY Y n j z = f j z)
    (P : ZMod L → HField) (d : ZMod L) (x : ZMod s) (b c : ZMod L → ℕ)
    (total : ∀ i, y * s + b i + c i = R * s + (n + v))
    (bounds : ∀ i, ¬s ∣ b i ∧ ¬s ∣ c i ∧ b i ≤ N ∧ c i ≤ N ∧
      (R - y) * s ≤ b i ∧ (R - y) * s ≤ c i)
    (residue : ∀ i, (b i : ZMod s) = x)
    (private_zero : ∀ i, charge X Y n R s γ v (b i) (c i) = 0 ∧
      charge X Y n R s γ v (c i) (y * s : ℕ) = 0)
    (read : ∀ i, cycleY Y n v ((b i - (R - y) * s : ℕ) : ℤ) = P (i - d) ∧
      cycleY Y n v (b i : ℤ) = P i) :
    cycleCharge (postCoeff X R s) f γ v (y * s) x = 0 := by
  apply grid_charge_full_mean (P := P) (Z := 0) (A := X (y * s) ((R - y) * s)) (d := d)
  · simp
  · intro i
    obtain ⟨pb, pc, bN, cN, bd, cd⟩ := bounds i
    obtain ⟨zb, zc⟩ := private_zero i
    have tr := grid_charge_single_transfer H γs yR (total i) grid pb pc yN bN cN lower zb zc bd cd
    rw [(read i).1, (read i).2] at tr
    have eqc := charge_eq_cycleCharge (X := X) NR nN f cycle yN bN (by have := total i; omega)
      (by have := total i; omega)
    rw [residue i] at eqc
    simp only [Pi.zero_apply, zero_add]
    rw [← eqc, tr]
    ring

/-- Explicit physical starts for the full-mean case.  The starts are
`b₀ + i s, c₀ - i s` for `0 ≤ i < L`; the endpoint inequalities ensure that all
array arguments and both leading products fit.  `V` is the earlier fitted `L`-cycle,
read on the actual interval from `-(R-y)` through `L-1`. -/
theorem grid_charge_full_regular_starts (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s γ e v y L b₀ c₀ : ℕ} [NeZero s] (L0 : 0 < L) (γs : γ < s) (yR : y ≤ R)
    (NR : N = R * s + γ) (nN : n + e = N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (yN : y * s ≤ N)
    (lower : ∀ l < R, y ≤ l → X (y * s) ((l - y) * s) = 0)
    (f : ℕ → ZMod s → HField)
    (cycle : ∀ j ≤ v, ∀ z : ℤ, min 0 ((j : ℤ) - e) ≤ z →
      z ≤ max (N : ℤ) (n + j) → cycleY Y n j z = f j z)
    (total : y * s + b₀ + c₀ = R * s + (n + v))
    (bN : b₀ + (L - 1) * s ≤ N) (cN : c₀ ≤ N)
    (bd : (R - y) * s ≤ b₀) (cd : (L - 1) * s + (R - y) * s ≤ c₀)
    (pb : ¬s ∣ b₀) (pc : ¬s ∣ c₀)
    (private_zero : ∀ i < L,
      charge X Y n R s γ v (b₀ + i * s) (((c₀ - i * s : ℕ) : ℤ)) = 0 ∧
      charge X Y n R s γ v (c₀ - i * s) (y * s : ℕ) = 0)
    (V : ℤ → HField) (per : Function.Periodic V (L : ℤ))
    (read : ∀ i : ℤ, -((R - y : ℕ) : ℤ) ≤ i → i < L →
      V i = cycleY Y n v ((b₀ : ℤ) + i * s)) :
    cycleCharge (postCoeff X R s) f γ v (y * s) (b₀ : ZMod s) = 0 := by
  have rows : ∀ i ∈ range L,
      X (y * s) ((R - y) * s) *
        (V (i : ℤ) - V ((i : ℤ) - ((R - y : ℕ) : ℤ))) +
          cycleCharge (postCoeff X R s) f γ v (y * s) (b₀ : ZMod s) = 0 := by
    intro i hi
    have il := mem_range.mp hi
    have is : i * s ≤ (L - 1) * s := Nat.mul_le_mul_right s (by omega)
    let b := b₀ + i * s
    let c := c₀ - i * s
    have bc : b + c = b₀ + c₀ := by dsimp [b, c]; omega
    have b_le : b ≤ N := by dsimp [b]; omega
    have c_le : c ≤ N := by dsimp [c]; omega
    have b_fit : (R - y) * s ≤ b := by dsimp [b]; omega
    have c_fit : (R - y) * s ≤ c := by dsimp [c]; omega
    have bpriv : ¬s ∣ b := by
      intro hdiv
      apply pb
      have hmul : s ∣ i * s := dvd_mul_left s i
      have : s ∣ b - i * s := Nat.dvd_sub hdiv hmul
      simpa [b] using this
    have cpriv : ¬s ∣ c := by
      intro hdiv
      apply pc
      have hmul : s ∣ i * s := dvd_mul_left s i
      have : s ∣ c + i * s := dvd_add hdiv hmul
      have ceq : c + i * s = c₀ := by dsimp [c]; omega
      rwa [ceq] at this
    have t : y * s + b + c = R * s + (n + v) := by omega
    obtain ⟨zb, zc⟩ := private_zero i il
    have tr := grid_charge_single_transfer H γs yR t grid bpriv cpriv yN b_le c_le lower zb zc b_fit c_fit
    have eqc := charge_eq_cycleCharge (X := X) NR nN f cycle yN b_le (by omega) (by omega)
    have castb : (b : ZMod s) = b₀ := by
      simp [b]
    rw [castb] at eqc
    have read₁ := read ((i : ℤ) - ((R - y : ℕ) : ℤ)) (by omega) (by omega)
    have read₂ := read (i : ℤ) (by omega) (by omega)
    have bcast : ((b : ℕ) : ℤ) = (b₀ : ℤ) + (i : ℤ) * s := by simp [b]
    have subcast : ((b - (R - y) * s : ℕ) : ℤ) =
        (b₀ : ℤ) + ((i : ℤ) - ((R - y : ℕ) : ℤ)) * s := by
      rw [Nat.cast_sub b_fit, bcast]
      push_cast
      ring
    rw [← bcast] at read₂
    rw [← subcast] at read₁
    rw [← eqc, tr, ← read₁, ← read₂]
    ring
  have sumrow := sum_eq_zero rows
  have sh := sum_range_periodic_shift V L per 0 (-((R - y : ℕ) : ℤ))
  simp only [zero_add] at sh
  have diff : ∑ i ∈ range L, (V (i : ℤ) - V ((i : ℤ) - ((R - y : ℕ) : ℤ))) = 0 := by
    rw [sum_sub_distrib]
    have sh' : ∑ i ∈ range L, V ((i : ℤ) - ((R - y : ℕ) : ℤ)) = ∑ i ∈ range L, V (i : ℤ) := by
      simpa only [sub_eq_add_neg] using sh
    rw [sh', sub_self]
  simp only [sum_add_distrib, ← mul_sum, diff, mul_zero, zero_add, sum_const, card_range,
    nsmul_eq_mul] at sumrow
  exact (mul_eq_zero.mp sumrow).resolve_left (Nat.cast_ne_zero.mpr (by omega))

/-- In the exceptional length of `eq:short-split`, the initial physical list is exactly
`1, …, R-1` and the quotient in the split is `R`. -/
theorem short_split_exact_indices {s n e v l τ σ R γ : ℤ}
    (h : RegularSplit s n e v l τ σ R γ)
    (short : (n + e - τ) / s - (l - (n + e - σ) / s) + 1 = R - 1) :
    (n + e - τ) / s = R - 1 ∧ l - (n + e - σ) / s = 1 ∧ l = R := by
  obtain ⟨τγ, σγ, _⟩ := h.length.2 short
  have b := h.end_eq
  have c := h.symm.end_eq
  rw [ite_eq_right (by omega)] at b c
  constructor
  · exact b
  constructor <;> omega

/-- A short-list row at `y` has the paper's starts `R-y+1, …, R-1`.  Whenever
`L < y ≤ R`, these starts contain the displayed `L` consecutive physical indices. -/
theorem short_row_full_starts {L R y : ℕ} (yR : y ≤ R) (Ly : L < y) :
    ∀ i < L, 1 ≤ R - y + 1 + i ∧ R - y + 1 ≤ R - y + 1 + i ∧
      R - y + 1 + i ≤ R - 1 := by
  intro i hi
  have : 1 ≤ R := by omega
  omega

/-- Reindex a physical direct convolution by the actual score `l`.  This uses only the
grid through `R s + γ`; posts above it are not discarded or assumed gridded. -/
theorem grid_direct_scores (H : ArrayFacts N m n (ent h.xM) X Y)
    {a R s γ y b : ℕ} (s0 : 0 < s) (γs : γ < s) (am : a * s = m)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (g : ℕ → HField) :
    ∑ q ∈ range (b + 1),
        (if y * s + q ≤ R * s + γ then X (y * s) q * g q else 0) =
      ∑ l ∈ Icc a R,
        if y < l ∧ (l - y) * s ≤ b then X (y * s) ((l - y) * s) * g ((l - y) * s) else 0 := by
  classical
  rw [← sum_filter]
  symm
  rw [← sum_filter]
  refine sum_of_injOn (fun l => (l - y) * s) (fun i hi j hj eq => ?_) (fun l hl => ?_)
    (fun q hq hq' => ?_) (fun l _ => rfl)
  · have ci := (mem_filter.mp hi).2.1
    have cj := (mem_filter.mp hj).2.1
    have eq' := Nat.eq_of_mul_eq_mul_right s0 eq
    omega
  · obtain ⟨lr, yl, bl⟩ := mem_filter.mp hl
    obtain ⟨al, lR⟩ := mem_Icc.mp lr
    apply mem_coe.mpr
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by simpa using Nat.lt_succ_of_le bl), ?_⟩
    change y * s + (l - y) * s ≤ R * s + γ
    have eq : y * s + (l - y) * s = l * s := by rw [← add_mul, Nat.add_sub_cancel' (by omega)]
    rw [eq]
    have := Nat.mul_le_mul_right s lR
    omega
  · by_contra nz
    obtain ⟨qb, upper⟩ := mem_filter.mp hq
    have qb' : q ≤ b := by simpa using qb
    have Xne : X (y * s) q ≠ 0 := fun z => nz (by rw [z, zero_mul])
    obtain ⟨_, k, hk⟩ := grid (y * s) q upper Xne
    have qpos : 0 < q := by
      by_contra hq0
      have : q = 0 := by omega
      apply Xne
      rw [this, H.X_skew, H.X_row, neg_zero]
    have kpos : 0 < k := by
      by_contra hk0
      have : k = 0 := by omega
      rw [this, mul_zero] at hk
      omega
    have low : a * s ≤ y * s + q := by
      by_contra d
      exact Xne (H.X_below _ _ (by omega))
    have ak : a ≤ y + k := by
      apply Nat.le_of_mul_le_mul_right (c := s) _ s0
      rw [add_mul, mul_comm k]
      omega
    have kR : y + k ≤ R := by
      have lt : (y + k) * s < (R + 1) * s := by
        rw [add_mul, add_mul, one_mul, mul_comm k, ← hk]
        omega
      exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right lt)
    refine hq' ⟨y + k, mem_coe.mpr (mem_filter.mpr ⟨mem_Icc.mpr ⟨ak, kR⟩, by omega, ?_⟩), ?_⟩
    · rw [show y + k - y = k by omega, mul_comm, ← hk]
      exact qb'
    · simpa [show y + k - y = k by omega, mul_comm] using hk.symm

/-- The actual regular terminal equation, with all earlier grid scores and the terminal score
explicit.  The three charges are retained separately: no simultaneous value or post has been
replaced by a cyclic value.  Each `cycleY` on the left is merely a notation for the actual
padded array entry at the score's own total. -/
theorem grid_terminal_score_row (H : ArrayFacts N m n (ent h.xM) X Y)
    {a R s γ v y b c : ℕ} (s0 : 0 < s) (γs : γ < s) (am : a * s = m)
    (total : y * s + b + c = R * s + (n + v))
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (pb : ¬s ∣ b) (pc : ¬s ∣ c) (yN : y * s ≤ N) (bN : b ≤ N) (cN : c ≤ N) :
    ∑ l ∈ Icc a R, (if y < l then X (y * s) ((l - y) * s) *
        (cycleY Y n (v + (R - l) * s) ((b : ℤ) - ((l - y) * s : ℕ)) -
          cycleY Y n (v + (R - l) * s) b) else 0) =
      charge X Y n R s γ v (y * s) b + charge X Y n R s γ v b c +
        charge X Y n R s γ v c (y * s : ℕ) := by
  classical
  have eq := terminal_equation H total grid pb pc yN bN cN
  rw [grid_direct_scores H s0 γs am grid (fun q => Y (b - q) c),
    grid_direct_scores H s0 γs am grid (fun q => Y (c - q) b),
    ← sum_add_distrib] at eq
  refine Eq.trans ?_ eq
  refine sum_congr rfl fun l hl => ?_
  obtain ⟨al, lR⟩ := mem_Icc.mp hl
  by_cases yl : y < l
  swap
  · simp [yl]
  have dsum : y * s + (l - y) * s = l * s := by
    rw [← add_mul, Nat.add_sub_cancel' (by omega)]
  have rsum : l * s + (R - l) * s = R * s := by
    rw [← add_mul, Nat.add_sub_cancel' lR]
  have bc : b + c = (l - y) * s + (n + v + (R - l) * s) := by omega
  have first : cycleY Y n (v + (R - l) * s) ((b : ℤ) - ((l - y) * s : ℕ)) =
      if (l - y) * s ≤ b then Y (b - (l - y) * s) c else 0 := by
    unfold cycleY atZ
    have e : (n : ℤ) + (v + (R - l) * s : ℕ) -
        ((b : ℤ) - ((l - y) * s : ℕ)) = c := by
      have bc' := congrArg (Nat.cast : ℕ → ℤ) bc
      push_cast at bc' ⊢
      omega
    rw [e]
    by_cases fit : (l - y) * s ≤ b
    · rw [ite_eq_left fit, ite_eq_left (show 0 ≤ (b : ℤ) - ((l - y) * s : ℕ) ∧ 0 ≤ (c : ℤ) by omega)]
      congr 1
      omega
    · rw [ite_eq_right fit, ite_eq_right (by omega)]
  have second : cycleY Y n (v + (R - l) * s) b =
      if (l - y) * s ≤ c then Y b (c - (l - y) * s) else 0 := by
    unfold cycleY atZ
    have e : (n : ℤ) + (v + (R - l) * s : ℕ) - (b : ℤ) =
        (c : ℤ) - ((l - y) * s : ℕ) := by
      have bc' := congrArg (Nat.cast : ℕ → ℤ) bc
      push_cast at bc' ⊢
      omega
    rw [e]
    by_cases fit : (l - y) * s ≤ c
    · rw [ite_eq_left fit, ite_eq_left (show 0 ≤ (b : ℤ) ∧
          0 ≤ (c : ℤ) - ((l - y) * s : ℕ) by omega)]
      congr 1
      omega
    · rw [ite_eq_right fit, ite_eq_right (by omega)]
  rw [ite_eq_left yl, first, second]
  simp only [yl, true_and]
  by_cases bf : (l - y) * s ≤ b <;> by_cases cf : (l - y) * s ≤ c <;>
    simp only [bf, cf, ite_true, ite_false, mul_sub, mul_zero, sub_zero, zero_sub, add_zero, zero_add]
  all_goals try rw [H.Y_skew (c - (l - y) * s) b]
  all_goals ring

/-- A true regular-list entry is the corresponding `cycleY` reading; this is an identity of
the padded arrays and uses no periodicity or substitution at a zero. -/
theorem grid_table_read (Y : ℕ → ℕ → HField) (n v s τ j : ℕ) (i : ℤ) :
    cycleY Y n (v + j * s) (i * s + τ) = table Y n v s τ j i := by
  unfold cycleY table
  congr 2
  push_cast
  ring

/-- The shifted true entry for a score `l`; the shift is in the divided physical index, not
in the exponent by one unit. -/
theorem grid_table_shift_read (Y : ℕ → ℕ → HField) (n v s τ R l y : ℕ)
    (yl : y ≤ l) (i : ℤ) :
    cycleY Y n (v + (R - l) * s)
      (i * s + τ - ((l - y) * s : ℕ)) =
      table Y n v s τ (R - l) (i + y - l) := by
  rw [← grid_table_read]
  congr 1
  rw [Nat.cast_mul, Nat.cast_sub yl]
  ring

/-- The previously fitted regular table, read as a cycle of length `q`; `P ∣ q` is the
paper's leading-period divisibility.  The value at a class is an extension only; agreement
with a physical entry is established separately on its true interval. -/
noncomputable def gridTableCompletion (Y : ℕ → ℕ → HField) (n v s τ : ℕ)
    (H : ℤ) (P q j : ℕ) (z : ZMod q) : HField :=
  tableExt (table Y n v s τ) H P j (z.val : ℤ)

/-- Reduce a physical integer index to the fitted `q`-cycle. -/
theorem gridTableCompletion_read (Y : ℕ → ℕ → HField) (n v s τ : ℕ)
    (H : ℤ) (P q j : ℕ) [NeZero q] (Pq : P ∣ q) (i : ℤ) :
    gridTableCompletion Y n v s τ H P q j i =
      tableExt (table Y n v s τ) H P j i := by
  have hp : Function.Periodic (tableExt (table Y n v s τ) H P j) (q : ℤ) := by
    obtain ⟨k, rfl⟩ := Pq
    have p := (tableExt_periodic (table Y n v s τ) H P j).nat_mul k
    simpa [Nat.cast_mul, mul_comm] using p
  have h := hp.sub_int_mul_eq (x := i) (i / q)
  rw [Int.cast_id] at h
  unfold gridTableCompletion
  rw [ZMod.val_intCast, ← h, Int.emod_def, mul_comm]

/-- Every earlier score strictly later than the leading score has its two actual table reads
from the preterminal linked equations.  The index bounds are exactly the true domains of
`V_{R-l}`; they are not replaced by cyclic values before agreement has been proved. -/
theorem grid_earlier_linked_reads {a q P R Rpre W : ℕ} {H B l₀ : ℤ}
    {A : ℕ → ℕ → HField} {Y : ℕ → ℕ → HField} {n v s τ : ℕ}
    (h : LinkedLists a q P Rpre W H B l₀ A (table Y n v s τ))
    [NeZero q] {ell y : ℕ}
    (yl : y ≤ ell) (wW : R - ell ≤ W) (i : ℤ)
    (lo : H + (R - ell : ℕ) ≤ i) (hi : i ≤ B)
    (lo' : H + (R - ell : ℕ) ≤ i + y - ell) (hi' : i + y - ell ≤ B) :
    cycleY Y n (v + (R - ell) * s) (i * s + τ) =
        gridTableCompletion Y n v s τ H P q (R - ell) i ∧
      cycleY Y n (v + (R - ell) * s)
        (i * s + τ - ((ell - y) * s : ℕ)) =
        gridTableCompletion Y n v s τ H P q (R - ell) (i + y - ell) := by
  have agree := (linked_lists h (R - ell) wW).1
  constructor
  · rw [grid_table_read, gridTableCompletion_read _ _ _ _ _ _ _ _ _ h.P_dvd]
    exact (agree i lo hi).symm
  · rw [grid_table_shift_read Y n v s τ R ell y yl]
    have cast : (i : ZMod q) + y - ell = ((i + y - ell : ℤ) : ZMod q) := by simp
    rw [cast, gridTableCompletion_read _ _ _ _ _ _ _ _ _ h.P_dvd]
    exact (agree _ lo' hi').symm

/-- On a short split, every earlier score `a < ell < R` has both true readings supplied by
the linked lists at the actual starts `R-y+1 ≤ i ≤ R-1`.  The excluded first score `ell=a`
would require the terminal table `V_{R-a}`; it is not among the preterminal linked tables. -/
theorem grid_short_later_score_reads {a q P R W : ℕ} {l₀ : ℤ}
    {A : ℕ → ℕ → HField} {Y : ℕ → ℕ → HField} {n v s τ : ℕ}
    (h : LinkedLists a q P (R - 1) W 1 ((R - 1 : ℕ) : ℤ) l₀ A (table Y n v s τ))
    [NeZero q] {ell y i : ℕ} (aell : a < ell) (ellR : ell < R)
    (yl : y ≤ ell) (start : R - y + 1 ≤ i) (finish : i ≤ R - 1) :
    cycleY Y n (v + (R - ell) * s) (((i * s + τ : ℕ) : ℤ)) =
        gridTableCompletion Y n v s τ 1 P q (R - ell) (i : ZMod q) ∧
      cycleY Y n (v + (R - ell) * s)
        (((i * s + τ : ℕ) : ℤ) - ((ell - y) * s : ℕ)) =
        gridTableCompletion Y n v s τ 1 P q (R - ell) ((i : ZMod q) + y - ell) := by
  have yR : y ≤ R := by omega
  have wW : R - ell ≤ W := by have := h.total; omega
  have rd : ((R - y : ℕ) : ℤ) = R - y := Nat.cast_sub yR
  have le : ((R - ell : ℕ) : ℤ) = R - ell := Nat.cast_sub (by omega)
  have r1 : ((R - 1 : ℕ) : ℤ) = R - 1 := Nat.cast_sub (by omega)
  have start' : ((R - y + 1 : ℕ) : ℤ) ≤ i := by exact_mod_cast start
  have finish' : (i : ℤ) ≤ ((R - 1 : ℕ) : ℤ) := by exact_mod_cast finish
  have bounds := grid_earlier_linked_reads h yl wW (i : ℤ)
    (by push_cast at start'; omega) (by omega)
    (by push_cast at start'; omega) (by omega)
  simpa only [Nat.cast_add, Nat.cast_mul, Int.cast_natCast] using bounds

/-- The anchor step at one physical regular start.  The leading coefficient is nonzero,
all later actual coefficients at that anchor vanish, and the anchor post coefficients and
both actual private charges vanish.  The polarized array equation then gives the
`a-y` step of the terminal-age table, with no fitted terminal table assumed. -/
theorem grid_anchor_physical_step (H : ArrayFacts N m n (ent h.xM) X Y)
    {a R s γ v y i τ c : ℕ} (s0 : 0 < s) (γs : γ < s) (am : a * s = m)
    (aR : a ≤ R) (ya : y < a)
    (total : y * s + (i * s + τ) + c = R * s + (n + v))
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (pb : ¬s ∣ i * s + τ) (pc : ¬s ∣ c) (yN : y * s ≤ N)
    (bN : i * s + τ ≤ N) (cN : c ≤ N)
    (active : X (y * s) ((a - y) * s) ≠ 0)
    (later : ∀ l ∈ Icc (a + 1) R, X (y * s) ((l - y) * s) = 0)
    (post : ∀ u ∈ Ioc γ v, postCoeff X R s u (y * s) = 0)
    (zb : charge X Y n R s γ v (i * s + τ) c = 0)
    (zc : charge X Y n R s γ v c (y * s : ℕ) = 0) :
    table Y n v s τ (R - a) i =
      table Y n v s τ (R - a) ((i : ℤ) + y - a) := by
  classical
  have chargeZero : charge X Y n R s γ v (y * s) (i * s + τ : ℕ) = 0 := by
    unfold charge
    apply sum_eq_zero
    intro u hu
    rw [post u hu, zero_mul]
  have eq := grid_terminal_score_row H s0 γs am total grid pb pc yN bN cN
  rw [chargeZero, zb, zc, add_zero, add_zero] at eq
  have single :
      ∑ l ∈ Icc a R, (if y < l then X (y * s) ((l - y) * s) *
        (cycleY Y n (v + (R - l) * s) (((i * s + τ : ℕ) : ℤ) - ((l - y) * s : ℕ)) -
          cycleY Y n (v + (R - l) * s) (i * s + τ : ℕ)) else 0) =
      X (y * s) ((a - y) * s) *
        (cycleY Y n (v + (R - a) * s) (((i * s + τ : ℕ) : ℤ) - ((a - y) * s : ℕ)) -
          cycleY Y n (v + (R - a) * s) (i * s + τ : ℕ)) := by
    rw [sum_eq_single a]
    · rw [ite_eq_left ya]
    · intro l hl ne
      have lr := mem_Icc.mp hl
      have later_l : l ∈ Icc (a + 1) R := mem_Icc.mpr ⟨by omega, lr.2⟩
      by_cases yl : y < l
      · rw [ite_eq_left yl, later l later_l, zero_mul]
      · rw [ite_eq_right yl]
    · intro absent
      exact absurd (mem_Icc.mpr ⟨le_rfl, aR⟩) absent
  rw [single] at eq
  have delta := (mul_eq_zero.mp eq).resolve_left active
  have left_read := grid_table_read Y n v s τ (R - a) (i : ℤ)
  have right_read := grid_table_shift_read Y n v s τ R a y ya.le (i : ℤ)
  push_cast at left_read right_read delta
  rw [right_read, left_read] at delta
  exact (sub_eq_zero.mp delta).symm

/-- The cyclic representative of a periodic integer table. -/
noncomputable def gridPeriodicLift (g : ℤ → HField) (q : ℕ) (z : ZMod q) : HField :=
  g (z.val : ℤ)

/-- A periodic integer table agrees with its cyclic representative at every integer. -/
theorem gridPeriodicLift_read (g : ℤ → HField) (q : ℕ) [NeZero q]
    (per : Function.Periodic g (q : ℤ)) (i : ℤ) : gridPeriodicLift g q i = g i := by
  have h := per.sub_int_mul_eq (x := i) (i / q)
  rw [Int.cast_id] at h
  unfold gridPeriodicLift
  rw [ZMod.val_intCast, ← h, Int.emod_def, mul_comm]

/-- The actual current table on a short physical row, read on the earlier gcd `L₀`-cycle.
The gcd period comes from the score sites of the preterminal linked equations. -/
theorem grid_current_short_L_reads {a q P R W L₀ : ℕ} {l₀ : ℤ}
    {A : ℕ → ℕ → HField} {Y : ℕ → ℕ → HField} {n v s τ y i : ℕ}
    [NeZero L₀]
    (linked : LinkedLists a q P (R - 1) W 1 ((R - 1 : ℕ) : ℤ) l₀ A (table Y n v s τ))
    (S : Finset ℕ) (sites : ∀ z ∈ S, ∃ j ≤ W, A j (a + j - z) ≠ 0)
    (Ldef : L₀ = (S.gcd id).gcd P)
    (yR : y ≤ R) (start : R - y + 1 ≤ i) (finish : i ≤ R - 1) :
    let E := tableExt (table Y n v s τ) 1 P 0
    let U := gridPeriodicLift E L₀
    cycleY Y n v (i * s + τ : ℕ) = U i ∧
      cycleY Y n v (((i * s + τ : ℕ) : ℤ) - ((R - y) * s : ℕ)) =
        U ((i : ZMod L₀) - (R - y : ℕ)) := by
  have per := linked_V0_period_gcd linked S sites
  rw [← Ldef] at per
  have agree := (linked_lists linked 0 (by omega)).1
  have lo : (1 : ℤ) ≤ i := by omega
  have hi : (i : ℤ) ≤ ((R - 1 : ℕ) : ℤ) := by exact_mod_cast finish
  have rsub : ((R - y : ℕ) : ℤ) = R - y := Nat.cast_sub yR
  have st' : ((R - y + 1 : ℕ) : ℤ) ≤ i := by exact_mod_cast start
  have los : (1 : ℤ) ≤ (i : ℤ) + y - R := by push_cast at st'; omega
  have his : (i : ℤ) + y - R ≤ ((R - 1 : ℕ) : ℤ) := by omega
  dsimp only
  have read1 := grid_table_read Y n v s τ 0 (i : ℤ)
  have read2 := grid_table_shift_read Y n v s τ R R y yR (i : ℤ)
  simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at read2
  simp only [Nat.zero_mul, Nat.add_zero] at read1
  have r1 := agree (i : ℤ) (by simpa using lo) hi
  have r2 := agree ((i : ℤ) + y - R) (by simpa using los) his
  have z1 := gridPeriodicLift_read _ L₀ per (i : ℤ)
  have z2 := gridPeriodicLift_read _ L₀ per ((i : ℤ) + y - R)
  simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast] at z1 z2
  have cast : (i : ZMod L₀) + y - R = i - (R - y : ℕ) := by
    rw [Nat.cast_sub yR]
    ring
  rw [cast] at z2
  constructor
  · rw [z1, r1]
    simpa only [Nat.cast_add, Nat.cast_mul] using read1
  · rw [z2, r2]
    simpa only [Nat.cast_add, Nat.cast_mul] using read2

/-- An actual interval table with an `L₀`-step fits a `q`-cycle carrying that step when
`L₀ ∣ q`.  The agreement is only asserted on the original true interval. -/
theorem grid_fit_cycle_from_interval (W : ℤ → HField) {L₀ q : ℕ} [NeZero q]
    (L0 : 0 < L₀) (Lq : L₀ ∣ q) (lo hi : ℤ)
    (step : ∀ i, lo + L₀ ≤ i → i ≤ hi → W i = W (i - L₀)) :
    ∃ C : ZMod q → HField, Function.Periodic C (L₀ : ZMod q) ∧
      ∀ i, lo ≤ i → i ≤ hi → C i = W i := by
  obtain ⟨g, gp, agree⟩ := exists_periodic_extension W L₀ L0 lo hi step
  have gpq : Function.Periodic g (q : ℤ) := by
    obtain ⟨k, rfl⟩ := Lq
    have h := gp.nat_mul k
    simpa [Nat.cast_mul, mul_comm] using h
  refine ⟨gridPeriodicLift g q, ?_, ?_⟩
  · intro z
    obtain ⟨i, rfl⟩ := ZMod.intCast_surjective z
    have cast : (i : ZMod q) + L₀ = ((i + L₀ : ℤ) : ZMod q) := by simp
    rw [cast, gridPeriodicLift_read g q gpq, gridPeriodicLift_read g q gpq]
    exact gp i
  · intro i il ih
    rw [gridPeriodicLift_read g q gpq]
    exact agree i il ih

/-- `W(i)=X'_{is+τ,Rs+u-is-τ}` at a true nonnegative index. -/
theorem grid_W_table_read (X : ℕ → ℕ → HField) (R s u τ i : ℕ)
    (fit : i * s + τ ≤ R * s + u) :
    table X (R * s + u) 0 s τ 0 i =
      X (i * s + τ) (R * s + u - (i * s + τ)) := by
  unfold table atZ
  simp only [Nat.cast_zero] 
  have e : ((R * s + u : ℕ) : ℤ) + 0 + 0 * s -
      ((i : ℤ) * s + τ) = ((R * s + u - (i * s + τ) : ℕ) : ℤ) := by
    rw [Nat.cast_sub fit]
    push_cast
    ring
  rw [e, ite_eq_left (show 0 ≤ (i : ℤ) * s + τ ∧
      0 ≤ ((R * s + u - (i * s + τ : ℕ) : ℕ) : ℤ) by omega)]
  congr 1

/-- The **first score** `ell=a`: once the anchor supplies the `q`-step of the actual
terminal-age table on its true interval, both readings at all valid short starts have a
common `q`-cyclic extension.  This is the one age not obtained from preterminal linked
equations. -/
theorem grid_short_first_score_reads {a q R s τ n v y : ℕ} {Y : ℕ → ℕ → HField}
    [NeZero q] (aR : a < R) (ya : y ≤ a)
    (step : ∀ i : ℤ, 1 + (R - a : ℕ) + q ≤ i → i ≤ ((R - 1 : ℕ) : ℤ) →
      table Y n v s τ (R - a) i = table Y n v s τ (R - a) (i - q)) :
    ∃ F : ZMod q → HField, ∀ i : ℕ, R - y + 1 ≤ i → i ≤ R - 1 →
      cycleY Y n (v + (R - a) * s) (((i * s + τ : ℕ) : ℤ)) = F i ∧
      cycleY Y n (v + (R - a) * s)
        (((i * s + τ : ℕ) : ℤ) - ((a - y) * s : ℕ)) = F ((i : ZMod q) + y - a) := by
  have q0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨g, gp, agree⟩ := exists_periodic_extension (table Y n v s τ (R - a)) q q0
    (1 + (R - a : ℕ)) ((R - 1 : ℕ) : ℤ) step
  refine ⟨gridPeriodicLift g q, ?_⟩
  intro i start finish
  have yR : y ≤ R := by omega
  have rd : ((R - y : ℕ) : ℤ) = R - y := Nat.cast_sub yR
  have ra : ((R - a : ℕ) : ℤ) = R - a := Nat.cast_sub (by omega)
  have ri : ((R - 1 : ℕ) : ℤ) = R - 1 := Nat.cast_sub (by omega)
  have start' : ((R - y + 1 : ℕ) : ℤ) ≤ i := by exact_mod_cast start
  have finish' : (i : ℤ) ≤ ((R - 1 : ℕ) : ℤ) := by exact_mod_cast finish
  have lo : (1 : ℤ) + (R - a : ℕ) ≤ i := by push_cast at start'; omega
  have los : (1 : ℤ) + (R - a : ℕ) ≤ (i : ℤ) + y - a := by
    push_cast at start'
    omega
  have his : (i : ℤ) + y - a ≤ ((R - 1 : ℕ) : ℤ) := by omega
  constructor
  · change cycleY Y n (v + (R - a) * s) ((i : ℤ) * s + τ) = gridPeriodicLift g q (i : ZMod q)
    rw [grid_table_read]
    have gr := gridPeriodicLift_read g q gp (i : ℤ)
    simp only [Int.cast_natCast] at gr
    rw [gr]
    exact (agree _ lo finish').symm
  · change cycleY Y n (v + (R - a) * s)
      ((i : ℤ) * s + τ - ((a - y) * s : ℕ)) = _
    rw [grid_table_shift_read Y n v s τ R a y ya]
    have cast : (i : ZMod q) + y - a = ((i + (y : ℤ) - a : ℤ) : ZMod q) := by simp
    rw [cast, gridPeriodicLift_read g q gp]
    exact (agree _ los his).symm

/-- The anchor step constructs one terminal-age `q`-cycle that reads the actual table over
its entire true interval, simultaneously for all later leading-site tests. -/
theorem grid_terminal_age_cycle {a q R s τ n v : ℕ} {Y : ℕ → ℕ → HField}
    [NeZero q]
    (step : ∀ i : ℤ, 1 + (R - a : ℕ) + q ≤ i → i ≤ ((R - 1 : ℕ) : ℤ) →
      table Y n v s τ (R - a) i = table Y n v s τ (R - a) (i - q)) :
    ∃ U : ZMod q → HField, ∀ i : ℤ, 1 + (R - a : ℕ) ≤ i →
      i ≤ ((R - 1 : ℕ) : ℤ) → U i = table Y n v s τ (R - a) i := by
  have q0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨g, gp, agree⟩ := exists_periodic_extension (table Y n v s τ (R - a)) q q0
    (1 + (R - a : ℕ)) ((R - 1 : ℕ) : ℤ) step
  refine ⟨gridPeriodicLift g q, ?_⟩
  intro i lo hi
  rw [gridPeriodicLift_read g q gp]
  exact agree i lo hi

/-- The physical representative of a residue in the first `q` starts of a short row. -/
def gridStart (q start : ℕ) (z : ZMod q) : ℕ :=
  start + (z - start).val

/-- Every residue has a physical representative in `q` consecutive starts, and the returned
index lies in precisely that interval. -/
theorem gridStart_properties {q start : ℕ} [NeZero q] (z : ZMod q) :
    start ≤ gridStart q start z ∧ gridStart q start z < start + q ∧
      (gridStart q start z : ZMod q) = z := by
  have bound := ZMod.val_lt (z - (start : ZMod q))
  unfold gridStart
  constructor
  · omega
  constructor
  · omega
  · simp

/-- If `q < y ≤ R`, the complete `q`-cycle of representatives fits inside the actual short
row `R-y+1, …, R-1`. -/
theorem gridStart_short_bounds {q R y : ℕ} [NeZero q] (yR : y ≤ R) (qy : q < y)
    (z : ZMod q) :
    R - y + 1 ≤ gridStart q (R - y + 1) z ∧
      gridStart q (R - y + 1) z ≤ R - 1 ∧
      (gridStart q (R - y + 1) z : ZMod q) = z := by
  have p := gridStart_properties (q := q) (start := R - y + 1) z
  have : 1 ≤ R := by omega
  have ysum : R - y + y = R := Nat.sub_add_cancel yR
  exact ⟨p.1, by have := p.2.1; omega, p.2.2⟩

/-- At the borderline site `y=q`, the short row has exactly the `q-1` residues other than
`R mod q`.  The omitted residue is not assigned a physical start. -/
theorem gridStart_punctured_bounds {q R : ℕ} [NeZero q] (qR : q ≤ R)
    (z : ZMod q) (off : z ≠ (R : ZMod q)) :
    R - q + 1 ≤ gridStart q (R - q + 1) z ∧
      gridStart q (R - q + 1) z ≤ R - 1 ∧
      (gridStart q (R - q + 1) z : ZMod q) = z := by
  have q0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have p := gridStart_properties (q := q) (start := R - q + 1) z
  have sum : R - q + q = R := Nat.sub_add_cancel qR
  have upper : gridStart q (R - q + 1) z ≤ R := by have := p.2.1; omega
  have ne : gridStart q (R - q + 1) z ≠ R := by
    intro e
    apply off
    rw [← p.2.2, e]
  exact ⟨p.1, by omega, p.2.2⟩

/-- A complete physical `q`-cycle of earlier and terminal reads at a short row with
`q < y < a < R`.  Later-score reads come from the preterminal linked equations; the first
score comes from the separately proved anchor step.  No current terminal equation or charge
vanishing is assumed here. -/
theorem grid_short_construct_read_maps {a q P R W : ℕ} {l₀ : ℤ}
    {A : ℕ → ℕ → HField} {Y : ℕ → ℕ → HField} {n v s τ y : ℕ}
    (h : LinkedLists a q P (R - 1) W 1 ((R - 1 : ℕ) : ℤ) l₀ A (table Y n v s τ))
    [NeZero q] (qy : q < y) (ya : y < a) (aR : a < R)
    (step : ∀ i : ℤ, 1 + (R - a : ℕ) + q ≤ i → i ≤ ((R - 1 : ℕ) : ℤ) →
      table Y n v s τ (R - a) i = table Y n v s τ (R - a) (i - q)) :
    ∃ (V : ℕ → ZMod q → HField) (T : ZMod q → HField),
      ∀ z : ZMod q, let i := gridStart q (R - y + 1) z
        (∀ ell ∈ Ico a R, y < ell →
          cycleY Y n (v + (R - ell) * s) (i * s + τ : ℕ) = V (R - ell) z ∧
          cycleY Y n (v + (R - ell) * s)
            (((i * s + τ : ℕ) : ℤ) - ((ell - y) * s : ℕ)) = V (R - ell) (z + y - ell)) ∧
        (cycleY Y n v (i * s + τ : ℕ) = T z ∧
          cycleY Y n v (((i * s + τ : ℕ) : ℤ) - ((R - y) * s : ℕ)) =
            T (z - (R - y : ℕ))) := by
  classical
  obtain ⟨F, Fread⟩ := grid_short_first_score_reads (Y := Y) aR ya.le step
  let V : ℕ → ZMod q → HField := fun j => if j = R - a then F else
    gridTableCompletion Y n v s τ 1 P q j
  let T : ZMod q → HField := gridTableCompletion Y n v s τ 1 P q 0
  refine ⟨V, T, ?_⟩
  intro z
  dsimp only
  let i := gridStart q (R - y + 1) z
  have bounds := gridStart_short_bounds (q := q) (R := R) (y := y) (by omega) qy z
  have st : R - y + 1 ≤ i := bounds.1
  have fi : i ≤ R - 1 := bounds.2.1
  have iz : (i : ZMod q) = z := bounds.2.2
  constructor
  · intro ell hell yell
    have er := mem_Ico.mp hell
    by_cases ea : ell = a
    · subst ell
      have r := Fread i st fi
      dsimp only [V]
      rw [ite_eq_left rfl]
      rw [iz] at r
      exact r
    · have r := grid_short_later_score_reads h (ell := ell) (y := y) (i := i)
        (by omega) er.2 (by omega) st fi
      have ne : R - ell ≠ R - a := by omega
      dsimp only [V]
      rw [ite_eq_right ne]
      rw [iz] at r
      exact r
  · have yR : y ≤ R := by omega
    have lo : (1 : ℤ) ≤ i := by omega
    have hi : (i : ℤ) ≤ ((R - 1 : ℕ) : ℤ) := by exact_mod_cast fi
    have rsub : ((R - y : ℕ) : ℤ) = R - y := Nat.cast_sub yR
    have st' : ((R - y + 1 : ℕ) : ℤ) ≤ i := by exact_mod_cast st
    have los : (1 : ℤ) ≤ (i : ℤ) + y - R := by push_cast at st'; omega
    have his : (i : ℤ) + y - R ≤ ((R - 1 : ℕ) : ℤ) := by omega
    have r := grid_earlier_linked_reads (R := R) h yR (by simp) (i : ℤ)
      (by simpa using lo) hi (by simpa using los) his
    simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, Int.cast_natCast] at r
    rw [iz] at r
    have rz : (z : ZMod q) + y - R = z - (R - y : ℕ) := by
      rw [Nat.cast_sub yR]
      ring
    rw [rz] at r
    dsimp only [T]
    constructor
    · simpa only [Nat.cast_add, Nat.cast_mul] using r.1
    · simpa only [Nat.cast_add, Nat.cast_mul] using r.2

/-- Actual earlier/current table reads on the punctured short row `y=q`.  Only the class
`R mod q` is omitted; all other physical reads are supplied by the linked tables and the
anchor step on their true intervals. -/
theorem grid_short_construct_punctured_maps {a q P R W : ℕ} {l₀ : ℤ}
    {A : ℕ → ℕ → HField} {Y : ℕ → ℕ → HField} {n v s τ : ℕ}
    (h : LinkedLists a q P (R - 1) W 1 ((R - 1 : ℕ) : ℤ) l₀ A (table Y n v s τ))
    [NeZero q] (qa : q < a) (aR : a < R)
    (step : ∀ i : ℤ, 1 + (R - a : ℕ) + q ≤ i → i ≤ ((R - 1 : ℕ) : ℤ) →
      table Y n v s τ (R - a) i = table Y n v s τ (R - a) (i - q)) :
    ∃ (V : ℕ → ZMod q → HField) (T : ZMod q → HField),
      ∀ z : ZMod q, z ≠ (R : ZMod q) → let i := gridStart q (R - q + 1) z
        (∀ ell ∈ Ico a R, q < ell →
          cycleY Y n (v + (R - ell) * s) (i * s + τ : ℕ) = V (R - ell) z ∧
          cycleY Y n (v + (R - ell) * s)
            (((i * s + τ : ℕ) : ℤ) - ((ell - q) * s : ℕ)) = V (R - ell) (z + q - ell)) ∧
        (cycleY Y n v (i * s + τ : ℕ) = T z ∧
          cycleY Y n v (((i * s + τ : ℕ) : ℤ) - ((R - q) * s : ℕ)) =
            T (z - (R - q : ℕ))) := by
  classical
  obtain ⟨F, Fread⟩ := grid_short_first_score_reads (Y := Y) (y := q) aR qa.le step
  let V : ℕ → ZMod q → HField := fun j => if j = R - a then F else
    gridTableCompletion Y n v s τ 1 P q j
  let T : ZMod q → HField := gridTableCompletion Y n v s τ 1 P q 0
  refine ⟨V, T, ?_⟩
  intro z off
  dsimp only
  let i := gridStart q (R - q + 1) z
  have bounds := gridStart_punctured_bounds (q := q) (R := R) (by omega) z off
  have st : R - q + 1 ≤ i := bounds.1
  have fi : i ≤ R - 1 := bounds.2.1
  have iz : (i : ZMod q) = z := bounds.2.2
  constructor
  · intro ell hell yell
    have er := mem_Ico.mp hell
    by_cases ea : ell = a
    · subst ell
      have r := Fread i st fi
      dsimp only [V]
      rw [ite_eq_left rfl]
      rw [iz] at r
      exact r
    · have r := grid_short_later_score_reads h (ell := ell) (y := q) (i := i)
        (by omega) er.2 (by omega) st fi
      have ne : R - ell ≠ R - a := by omega
      dsimp only [V]
      rw [ite_eq_right ne]
      rw [iz] at r
      exact r
  · have qR : q ≤ R := by omega
    have lo : (1 : ℤ) ≤ i := by omega
    have hi : (i : ℤ) ≤ ((R - 1 : ℕ) : ℤ) := by exact_mod_cast fi
    have rsub : ((R - q : ℕ) : ℤ) = R - q := Nat.cast_sub qR
    have st' : ((R - q + 1 : ℕ) : ℤ) ≤ i := by exact_mod_cast st
    have los : (1 : ℤ) ≤ (i : ℤ) + q - R := by push_cast at st'; omega
    have his : (i : ℤ) + q - R ≤ ((R - 1 : ℕ) : ℤ) := by omega
    have r := grid_earlier_linked_reads (R := R) h qR (by simp) (i : ℤ)
      (by simpa using lo) hi (by simpa using los) his
    simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, Int.cast_natCast] at r
    rw [iz] at r
    have rz : (z : ZMod q) + q - R = z - (R - q : ℕ) := by
      rw [Nat.cast_sub qR]
      ring
    rw [rz] at r
    dsimp only [T]
    constructor
    · simpa only [Nat.cast_add, Nat.cast_mul] using r.1
    · simpa only [Nat.cast_add, Nat.cast_mul] using r.2

/-- Physical regular exponents at a short-split start.  The two residues `τ,σ` are
nonzero and less than `s`; the row range puts both exponents inside `R s + γ`, and
their sum is the actual terminal total. -/
theorem grid_short_physical_triple {R s γ n v τ σ y i : ℕ}
    (τ0 : 0 < τ) (τs : τ < s) (σ0 : 0 < σ) (σs : σ < s)
    (split : n + v = R * s + τ + σ)
    (yR : y ≤ R) (start : R - y + 1 ≤ i) (finish : i ≤ R - 1) :
    let b := i * s + τ
    let c := (R + (R - y) - i) * s + σ
    y * s + b + c = R * s + (n + v) ∧
      b ≤ R * s + γ ∧ c ≤ R * s + γ ∧
      ¬s ∣ b ∧ ¬s ∣ c ∧ (R - y) * s ≤ b ∧ (R - y) * s ≤ c ∧
      (b : ZMod s) = τ := by
  dsimp only
  have R0 : 0 < R := by omega
  have imax : i ≤ R - 1 := finish
  have jmax : R + (R - y) - i ≤ R - 1 := by omega
  have jmin : R - y ≤ R + (R - y) - i := by omega
  have imin : R - y ≤ i := by omega
  have imul := Nat.mul_le_mul_right s imax
  have jmul := Nat.mul_le_mul_right s jmax
  have rone : (R - 1) * s + s = R * s := by
    calc (R - 1) * s + s = ((R - 1) + 1) * s := by simp [add_mul]
      _ = R * s := by rw [Nat.sub_add_cancel (by omega : 1 ≤ R)]
  have rc : y + (R - y) = R := Nat.add_sub_of_le yR
  have jadd : i + (R + (R - y) - i) = R + (R - y) := by omega
  have mult : y * s + i * s + (R + (R - y) - i) * s = R * s + R * s := by
    have arith : y + i + (R + (R - y) - i) = R + R := by omega
    calc y * s + i * s + (R + (R - y) - i) * s =
          (y + i + (R + (R - y) - i)) * s := by rw [add_mul, add_mul]
      _ = R * s + R * s := by rw [arith, add_mul]
  have bp : ¬s ∣ i * s + τ := by
    intro div
    have d : s ∣ τ := (Nat.dvd_add_right (dvd_mul_left s i)).1 div
    exact (Nat.not_dvd_of_pos_of_lt τ0 τs) d
  have cp : ¬s ∣ (R + (R - y) - i) * s + σ := by
    intro div
    have d : s ∣ σ := (Nat.dvd_add_right (dvd_mul_left s _)).1 div
    exact (Nat.not_dvd_of_pos_of_lt σ0 σs) d
  refine ⟨by omega, by omega, by omega, bp, cp, ?_, ?_, ?_⟩
  · have := Nat.mul_le_mul_right s imin
    omega
  · have := Nat.mul_le_mul_right s jmin
    omega
  · simp

/-- The earlier incidences in `eq:short-older`, on a completed cycle.  For `l < R`
the score is the actual coefficient `X_{ys,(l-y)s}`; sites outside the score are zero. -/
noncomputable def gridEarlier (X : ℕ → ℕ → HField) (V : ℕ → ZMod L → HField)
    (a R s y : ℕ) (i : ZMod L) : HField :=
  ∑ l ∈ Ico a R, (if y < l then X (y * s) ((l - y) * s) else 0) *
    (V (R - l) i - V (R - l) (i + y - l))

/-- Every earlier incidence has zero mean on the whole cycle, so the actual sum of those
incidences has zero mean.  No equation is imposed at a missing physical start. -/
theorem gridEarlier_sum (X : ℕ → ℕ → HField) (V : ℕ → ZMod L → HField)
    (a R s y : ℕ) : ∑ i, gridEarlier X V a R s y i = 0 := by
  classical
  unfold gridEarlier
  rw [sum_comm]
  apply sum_eq_zero
  intro l _
  rw [← mul_sum]
  have shift : ∑ i : ZMod L, (V (R - l) i - V (R - l) (i + y - l)) = 0 := by
    have eqshift : ∑ i : ZMod L, V (R - l) (i + y - l) = ∑ i, V (R - l) i := by
      have h := Equiv.sum_comp (Equiv.addRight ((y : ZMod L) - l)) (V (R - l))
      change (∑ i : ZMod L, V (R - l) (i + ((y : ZMod L) - l))) = _ at h
      simpa only [add_sub_assoc] using h
    rw [sum_sub_distrib, eqshift, sub_self]
  rw [shift, mul_zero]

omit [NeZero L] in
/-- A common shift of the contributing earlier tables preserves the actual earlier-score sum. -/
theorem gridEarlier_period (X : ℕ → ℕ → HField) (V : ℕ → ZMod L → HField)
    (a R s y : ℕ) (t : ZMod L)
    (per : ∀ l ∈ Ico a R, y < l → Function.Periodic (V (R - l)) t) :
    Function.Periodic (gridEarlier X V a R s y) t := by
  intro i
  unfold gridEarlier
  apply sum_congr rfl
  intro l hl
  by_cases yl : y < l
  · rw [ite_eq_left yl]
    have p := per l hl yl
    rw [p i, show i + t + y - l = (i + y - l) + t by ring, p (i + y - l)]
  · rw [ite_eq_right yl, zero_mul, zero_mul]

omit [NeZero L] in
/-- Split the first actual leading-score incidence off the earlier-score sum. -/
theorem gridEarlier_split_leading (X : ℕ → ℕ → HField) (V : ℕ → ZMod L → HField)
    {a R s y : ℕ} (aR : a < R) (ya : y < a) (i : ZMod L) :
    gridEarlier X V a R s y i =
      X (y * s) ((a - y) * s) * (V (R - a) i - V (R - a) (i - ((a : ZMod L) - y))) +
        gridEarlier X V (a + 1) R s y i := by
  unfold gridEarlier
  rw [sum_eq_sum_Ico_succ_bot aR, ite_eq_left ya]
  have eq : i + y - a = i - ((a : ZMod L) - y) := by ring
  rw [eq]

/-- Exact isolation of the physical-versus-completed post contribution.  The residual retains
both true array readings in each term; in particular it does not zero a simultaneous `J` value.
It is the correction that must be analysed before a completed charge replaces the actual one. -/
theorem grid_charge_with_residual {R s γ v I : ℕ} (f : ℕ → ZMod s → HField) (b : ℤ) :
    charge X Y n R s γ v I b = cycleCharge (postCoeff X R s) f γ v I b +
      ∑ u ∈ Ioc γ v, postCoeff X R s u I *
        ((cycleY Y n (v - u) b - f (v - u) b) -
          (cycleY Y n (v - u) (b + I - R * s - u) -
            f (v - u) ((b : ZMod s) + I - u))) := by
  unfold charge cycleCharge
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  have cast : ((b + I - R * s - u : ℤ) : ZMod s) = (b : ZMod s) + I - u := by
    simp
  ring

/-- Replace an actual grid-leg charge by the completed charge only when the two discrepancies
cancel **as a pair at each post cost**.  No separate value at a shared zero is assumed. -/
theorem grid_charge_of_paired_reads {R s γ v I : ℕ} (f : ℕ → ZMod s → HField) (b : ℤ)
    (paired : ∀ u ∈ Ioc γ v,
      cycleY Y n (v - u) b - f (v - u) b =
        cycleY Y n (v - u) (b + I - R * s - u) -
          f (v - u) ((b : ZMod s) + I - u)) :
    charge X Y n R s γ v I b = cycleCharge (postCoeff X R s) f γ v I b := by
  rw [grid_charge_with_residual]
  have zero : ∑ u ∈ Ioc γ v, postCoeff X R s u I *
      ((cycleY Y n (v - u) b - f (v - u) b) -
        (cycleY Y n (v - u) (b + I - R * s - u) -
          f (v - u) ((b : ZMod s) + I - u))) = 0 := by
    apply sum_eq_zero
    intro u hu
    rw [paired u hu, sub_self, mul_zero]
  rw [zero, add_zero]

/-- A regular test cannot encounter a genuine joint entry on the grid-leg charge.  If its
shifted post reading were simultaneously on the grid and at total `R s`, the other physical
argument `c` would be on the grid, contrary to regularity. -/
theorem grid_leg_avoids_joint {R s v I b c u : ℕ} [NeZero s]
    (total : I + b + c = R * s + (n + v))
    (gridI : s ∣ I) (private_c : ¬s ∣ c) (uv : u ≤ v)
    (joint : n + (v - u) = R * s) :
    (((b : ℤ) + I - R * s - u : ℤ) : ZMod s) ≠ 0 := by
  intro shifted
  have I0 : (I : ZMod s) = 0 := (ZMod.natCast_eq_zero_iff I s).2 gridI
  have t := congrArg (Nat.cast : ℕ → ZMod s) total
  have j := congrArg (Nat.cast : ℕ → ZMod s) joint
  have s0 : (s : ZMod s) = 0 := ZMod.natCast_self s
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub uv, s0, mul_zero, zero_add] at t j
  have shift' : (b : ZMod s) + I - u = 0 := by simpa using shifted
  have c0 : (c : ZMod s) = 0 := by
    rw [I0] at t shift'
    linear_combination t + j - shift'
  exact private_c ((ZMod.natCast_eq_zero_iff c s).1 c0)

/-- On a regular grid leg, agreement with the completed profiles is needed only away from
the simultaneous grid list.  The latter is never touched by either post reading: `b` is
private, and `grid_leg_avoids_joint` handles the shifted reading.  Thus the paired
post-discrepancy identity follows from the actual earlier private/nonjoint reads. -/
theorem grid_regular_paired_reads {R s γ e v I b c : ℕ} [NeZero s]
    (NR : N = R * s + γ) (nN : n + e = N)
    (total : I + b + c = R * s + (n + v))
    (gridI : s ∣ I) (private_b : ¬s ∣ b) (private_c : ¬s ∣ c)
    (IN : I ≤ N) (bN : b ≤ N) (cN : c ≤ N)
    (f : ℕ → ZMod s → HField)
    (read : ∀ j < v, ∀ x : ℤ, min 0 ((j : ℤ) - e) ≤ x →
      x ≤ max (N : ℤ) (n + j) →
      ((x : ZMod s) ≠ 0 ∨ n + j ≠ R * s) → cycleY Y n j x = f j x) :
    charge X Y n R s γ v I b = cycleCharge (postCoeff X R s) f γ v I (b : ZMod s) := by
  have pair : ∀ u ∈ Ioc γ v,
      cycleY Y n (v - u) (b : ℤ) - f (v - u) ((b : ℤ) : ZMod s) =
        cycleY Y n (v - u) ((b : ℤ) + I - R * s - u) -
          f (v - u) (((b : ℤ) : ZMod s) + I - u) := by
    intro u hu
    have um := mem_Ioc.mp hu
    have uj : v - u < v := by omega
    have first := read (v - u) uj (b : ℤ) (by omega) (by omega)
      (Or.inl (by
        intro hz
        apply private_b
        apply (ZMod.natCast_eq_zero_iff b s).1
        simpa only [Int.cast_natCast] using hz))
    have other := read (v - u) uj ((b : ℤ) + I - R * s - u) (by omega) (by omega)
      (by
        by_cases j : n + (v - u) = R * s
        · exact Or.inl (grid_leg_avoids_joint total gridI private_c um.2 j)
        · exact Or.inr j)
    have cast : (((b : ℤ) + I - R * s - u : ℤ) : ZMod s) =
        ((b : ℤ) : ZMod s) + I - u := by simp
    rw [first, other, cast, sub_self, sub_self]
  have e := grid_charge_of_paired_reads (X := X) f (b : ℤ) pair
  simpa only [Int.cast_natCast] using e

/-- All four private-leg readings needed to isolate the genuine joint term follow from the
earlier **nonjoint** cycle reads.  The exceptional cost is unique, and its remaining shifted
reading is private by the same regularity argument used on a grid leg. -/
theorem grid_private_joint_reads {R s γ e v y b c u : ℕ} [NeZero s]
    (NR : N = R * s + γ) (nN : n + e = N)
    (total : y * s + b + c = R * s + (n + v))
    (pb : ¬s ∣ b) (pc : ¬s ∣ c) (yN : y * s ≤ N) (bN : b ≤ N) (cN : c ≤ N)
    (cost : u ∈ Ioc γ v) (joint : n + (v - u) = R * s)
    (f : ℕ → ZMod s → HField)
    (read : ∀ j < v, ∀ x : ℤ, min 0 ((j : ℤ) - e) ≤ x →
      x ≤ max (N : ℤ) (n + j) →
      ((x : ZMod s) ≠ 0 ∨ n + j ≠ R * s) → cycleY Y n j x = f j x) :
    (cycleY Y n (v - u) (c : ℤ) = f (v - u) c) ∧
    (cycleY Y n (v - u) (((y * s : ℕ) : ℤ) + c - R * s - u) =
      f (v - u) ((y * s : ZMod s) + c - u)) ∧
    (∀ w ∈ Ioc γ v, w ≠ u →
      cycleY Y n (v - w) (c : ℤ) - f (v - w) c =
        cycleY Y n (v - w) ((c : ℤ) + b - R * s - w) -
          f (v - w) ((c : ZMod s) + b - w)) ∧
    (∀ w ∈ Ioc γ v, w ≠ u →
      cycleY Y n (v - w) ((y * s : ℕ) : ℤ) - f (v - w) (y * s : ℕ) =
        cycleY Y n (v - w) (((y * s : ℕ) : ℤ) + c - R * s - w) -
          f (v - w) ((y * s : ZMod s) + c - w)) := by
  have um := mem_Ioc.mp cost
  have cj : (c : ZMod s) ≠ 0 := fun h => pc ((ZMod.natCast_eq_zero_iff c s).1 h)
  have eu : v - u < v := by omega
  have first := read (v - u) eu c (by omega) (by omega)
    (Or.inl (by simpa only [Int.cast_natCast] using cj))
  have shift := read (v - u) eu (((y * s : ℕ) : ℤ) + c - R * s - u) (by omega) (by omega)
    (Or.inl (by
      have h := grid_leg_avoids_joint (b := c) (c := b) (u := u)
        (by omega : y * s + c + b = R * s + (n + v)) (dvd_mul_left s y) pb um.2 joint
      convert h using 1
      congr 1
      ring))
  have cast_shift : (((((y * s : ℕ) : ℤ) + c - R * s - u : ℤ) : ZMod s)) =
      (y * s : ZMod s) + c - u := by simp
  constructor
  · simpa only [Int.cast_natCast] using first
  constructor
  · rw [cast_shift] at shift
    exact shift
  constructor
  · intro w hw hwu
    have wm := mem_Ioc.mp hw
    have notjoint : n + (v - w) ≠ R * s := by omega
    have p := read (v - w) (by omega) c (by omega) (by omega) (Or.inr notjoint)
    have q := read (v - w) (by omega) ((c : ℤ) + b - R * s - w) (by omega) (by omega)
      (Or.inr notjoint)
    have cast : (((c : ℤ) + b - R * s - w : ℤ) : ZMod s) = (c : ZMod s) + b - w := by simp
    simp only [Int.cast_natCast] at p
    rw [cast] at q
    rw [p, q, sub_self, sub_self]
  · intro w hw hwu
    have wm := mem_Ioc.mp hw
    have notjoint : n + (v - w) ≠ R * s := by omega
    have p := read (v - w) (by omega) (((y * s : ℕ) : ℤ)) (by omega) (by omega)
      (Or.inr notjoint)
    have q := read (v - w) (by omega) (((y * s : ℕ) : ℤ) + c - R * s - w) (by omega) (by omega)
      (Or.inr notjoint)
    have cast : (((((y * s : ℕ) : ℤ) + c - R * s - w : ℤ) : ZMod s)) =
        (y * s : ZMod s) + c - w := by simp
    simp only [Int.cast_natCast] at p
    rw [cast] at q
    rw [p, q, sub_self, sub_self]

/-- The true simultaneous list at total `R s`, without completing it to an `s`-cycle. -/
theorem cycleY_joint_read {R s j z : ℕ} (total : n + j = R * s) (zR : z ≤ R) :
    cycleY Y n j ((z * s : ℕ) : ℤ) = Y (z * s) ((R - z) * s) := by
  unfold cycleY atZ
  have e : (n : ℤ) + j - ((z * s : ℕ) : ℤ) = ((R - z) * s : ℕ) := by
    have m : z * s + (R - z) * s = R * s := by
      rw [← add_mul, Nat.add_sub_cancel' zR]
    have t := congrArg (Nat.cast : ℕ → ℤ) total
    have m' := congrArg (Nat.cast : ℕ → ℤ) m
    push_cast at t m' ⊢
    omega
  rw [e, ite_eq_left (show 0 ≤ ((z * s : ℕ) : ℤ) ∧ 0 ≤ (((R - z) * s : ℕ) : ℤ) by omega),
    Int.toNat_natCast, Int.toNat_natCast]

/-- A single genuine joint contribution at cost `u₀`: all other post discrepancies cancel
as differences, while the shifted reading at `u₀` is the actual `J_z`.  The joint entry is
isolated explicitly and is not assigned a completed value. -/
theorem grid_charge_one_joint {R s γ v I u₀ z : ℕ} (f : ℕ → ZMod s → HField) (b : ℤ)
    (u : u₀ ∈ Ioc γ v) (zR : z ≤ R) (joint_total : n + (v - u₀) = R * s)
    (location : b + I - R * s - u₀ = ((z * s : ℕ) : ℤ))
    (first : cycleY Y n (v - u₀) b = f (v - u₀) b)
    (other : ∀ w ∈ Ioc γ v, w ≠ u₀ →
      cycleY Y n (v - w) b - f (v - w) b =
        cycleY Y n (v - w) (b + I - R * s - w) -
          f (v - w) ((b : ZMod s) + I - w)) :
    charge X Y n R s γ v I b = cycleCharge (postCoeff X R s) f γ v I b -
      postCoeff X R s u₀ I * (Y (z * s) ((R - z) * s) - f (v - u₀) 0) := by
  rw [grid_charge_with_residual]
  have single :
      ∑ w ∈ Ioc γ v, postCoeff X R s w I *
        ((cycleY Y n (v - w) b - f (v - w) b) -
          (cycleY Y n (v - w) (b + I - R * s - w) -
            f (v - w) ((b : ZMod s) + I - w))) =
      postCoeff X R s u₀ I *
        ((cycleY Y n (v - u₀) b - f (v - u₀) b) -
          (cycleY Y n (v - u₀) (b + I - R * s - u₀) -
            f (v - u₀) ((b : ZMod s) + I - u₀))) := by
    refine sum_eq_single u₀ (fun w hw hne => ?_) (fun h => absurd u h)
    rw [other w hw hne, sub_self, mul_zero]
  rw [single, first, sub_self, location, cycleY_joint_read joint_total zR]
  have cast : (b : ZMod s) + I - u₀ = 0 := by
    have c := congrArg (fun x : ℤ => (x : ZMod s)) location
    simpa using c
  rw [cast]
  ring

/-- The complementary orientation of a genuine joint post: the first cycle reading is the
actual simultaneous value, and the shifted reading is private. -/
theorem grid_charge_one_joint_first {R s γ v I u₀ z : ℕ}
    (f : ℕ → ZMod s → HField) (b : ℤ)
    (u : u₀ ∈ Ioc γ v) (zR : z ≤ R) (joint_total : n + (v - u₀) = R * s)
    (location : b = ((z * s : ℕ) : ℤ))
    (second : cycleY Y n (v - u₀) (b + I - R * s - u₀) =
      f (v - u₀) ((b : ZMod s) + I - u₀))
    (other : ∀ w ∈ Ioc γ v, w ≠ u₀ →
      cycleY Y n (v - w) b - f (v - w) b =
        cycleY Y n (v - w) (b + I - R * s - w) -
          f (v - w) ((b : ZMod s) + I - w)) :
    charge X Y n R s γ v I b = cycleCharge (postCoeff X R s) f γ v I b +
      postCoeff X R s u₀ I * (Y (z * s) ((R - z) * s) - f (v - u₀) 0) := by
  rw [grid_charge_with_residual]
  have single :
      ∑ w ∈ Ioc γ v, postCoeff X R s w I *
        ((cycleY Y n (v - w) b - f (v - w) b) -
          (cycleY Y n (v - w) (b + I - R * s - w) -
            f (v - w) ((b : ZMod s) + I - w))) =
      postCoeff X R s u₀ I *
        ((cycleY Y n (v - u₀) b - f (v - u₀) b) -
          (cycleY Y n (v - u₀) (b + I - R * s - u₀) -
            f (v - u₀) ((b : ZMod s) + I - u₀))) := by
    refine sum_eq_single u₀ (fun w hw hne => ?_) (fun h => absurd u h)
    rw [other w hw hne, sub_self, mul_zero]
  rw [single, second, sub_self, location, cycleY_joint_read joint_total zR]
  simp

/-- The genuine simultaneous contribution on the **two private legs** of a regular terminal
test.  At the joint cost their two true `J` readings are skew mates, so their combined
contribution is `J_y` times the sum of the two actual post coefficients.  Other post
discrepancies are assumed to cancel in their own pairs, not termwise at a shared zero. -/
theorem grid_joint_private_pair (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s γ v y b c u : ℕ} (yR : y ≤ R) (cost : u ∈ Ioc γ v)
    (total : y * s + b + c = R * s + (n + v))
    (joint_total : n + (v - u) = R * s)
    (f : ℕ → ZMod s → HField) (fzero : f (v - u) 0 = 0)
    (first : cycleY Y n (v - u) (c : ℤ) = f (v - u) c)
    (second : cycleY Y n (v - u) (((y * s : ℕ) : ℤ) + c - R * s - u) =
      f (v - u) ((y * s : ZMod s) + c - u))
    (other_b : ∀ w ∈ Ioc γ v, w ≠ u →
      cycleY Y n (v - w) (c : ℤ) - f (v - w) c =
        cycleY Y n (v - w) ((c : ℤ) + b - R * s - w) -
          f (v - w) ((c : ZMod s) + b - w))
    (other_c : ∀ w ∈ Ioc γ v, w ≠ u →
      cycleY Y n (v - w) ((y * s : ℕ) : ℤ) - f (v - w) (y * s : ℕ) =
        cycleY Y n (v - w) (((y * s : ℕ) : ℤ) + c - R * s - w) -
          f (v - w) ((y * s : ZMod s) + c - w)) :
    charge X Y n R s γ v b c + charge X Y n R s γ v c (y * s : ℕ) =
      cycleCharge (postCoeff X R s) f γ v b c +
        cycleCharge (postCoeff X R s) f γ v c (y * s : ℕ) +
      (postCoeff X R s u b + postCoeff X R s u c) *
        Y (y * s) ((R - y) * s) := by
  have dsum : y * s + (R - y) * s = R * s := by
    rw [← add_mul, Nat.add_sub_cancel' yR]
  have loc : (c : ℤ) + b - R * s - u = (((R - y) * s : ℕ) : ℤ) := by
    have t := congrArg (Nat.cast : ℕ → ℤ) total
    have j := congrArg (Nat.cast : ℕ → ℤ) joint_total
    have d := congrArg (Nat.cast : ℕ → ℤ) dsum
    have uv : u ≤ v := (mem_Ioc.mp cost).2
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub uv] at j
    push_cast at t d ⊢
    omega
  have first' : cycleY Y n (v - u) (c : ℤ) = f (v - u) ((c : ℤ) : ZMod s) := by
    simpa only [Int.cast_natCast] using first
  have ob : ∀ w ∈ Ioc γ v, w ≠ u →
      cycleY Y n (v - w) (c : ℤ) - f (v - w) ((c : ℤ) : ZMod s) =
        cycleY Y n (v - w) ((c : ℤ) + b - R * s - w) -
          f (v - w) (((c : ℤ) : ZMod s) + b - w) := by
    simpa only [Int.cast_natCast] using other_b
  have second' : cycleY Y n (v - u) (((y * s : ℕ) : ℤ) + c - R * s - u) =
      f (v - u) ((((y * s : ℕ) : ℤ) : ZMod s) + c - u) := by
    simpa only [Int.cast_natCast, Nat.cast_mul, Int.cast_mul] using second
  have oc : ∀ w ∈ Ioc γ v, w ≠ u →
      cycleY Y n (v - w) ((y * s : ℕ) : ℤ) -
          f (v - w) (((y * s : ℕ) : ℤ) : ZMod s) =
        cycleY Y n (v - w) (((y * s : ℕ) : ℤ) + c - R * s - w) -
          f (v - w) (((((y * s : ℕ) : ℤ) : ZMod s)) + c - w) := by
    simpa only [Int.cast_natCast, Nat.cast_mul, Int.cast_mul] using other_c
  have p := grid_charge_one_joint (X := X) (Y := Y) f (c : ℤ) cost (Nat.sub_le R y)
    joint_total loc first' ob
  have q := grid_charge_one_joint_first (X := X) (Y := Y) f ((y * s : ℕ) : ℤ)
    cost yR joint_total rfl second' oc
  simp only [Int.cast_natCast, fzero, sub_zero] at p q
  rw [Nat.sub_sub_self yR, H.Y_skew ((R - y) * s) (y * s)] at p
  rw [p, q]
  ring

/-- The coefficient of `J_y` from the two private legs is exactly the physical
`W(b)-W(b-(R-y)s)` difference at total `R s + u`, not an imposed charge cancellation. -/
theorem grid_joint_post_difference (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s γ v y b c u : ℕ} (yR : y ≤ R) (cost : u ∈ Ioc γ v)
    (total : y * s + b + c = R * s + (n + v))
    (joint_total : n + (v - u) = R * s)
    (bd : (R - y) * s ≤ b) (cd : (R - y) * s ≤ c) :
    postCoeff X R s u b + postCoeff X R s u c =
      X b (R * s + u - b) -
        X (b - (R - y) * s) (R * s + u - (b - (R - y) * s)) := by
  have dsum : y * s + (R - y) * s = R * s := by
    rw [← add_mul, Nat.add_sub_cancel' yR]
  have uv : u ≤ v := (mem_Ioc.mp cost).2
  have jt : n + v = R * s + u := by omega
  have bc : b + c = R * s + u + (R - y) * s := by omega
  have bT : b ≤ R * s + u := by omega
  have cT : c ≤ R * s + u := by omega
  have m1 : R * s + u - b = c - (R - y) * s := by omega
  have m2 : R * s + u - c = b - (R - y) * s := by omega
  have m3 : R * s + u - (b - (R - y) * s) = c := by omega
  unfold postCoeff
  rw [ite_eq_left bT, ite_eq_left cT, m1, m2, m3, H.X_skew c]
  ring

/-- The second high-station joint coefficient is not an independent nonvanishing assumption:
the earlier actual `J`-list repetition transfers the first nonzero value to its mate. -/
theorem grid_joint_station_repeat (Y : ℕ → ℕ → HField) {R s L₀ hstep : ℕ}
    (h0 : 0 < hstep) (hR : hstep + L₀ < R)
    (off : L₀ ∣ R → ¬L₀ ∣ hstep)
    (rep : ∀ i, 0 < i → i + L₀ < R → (L₀ ∣ R → ¬L₀ ∣ i) →
      Y ((R - (i + L₀)) * s) ((i + L₀) * s) = Y ((R - i) * s) (i * s))
    (first : Y ((R - hstep) * s) (hstep * s) ≠ 0) :
    Y ((R - hstep - L₀) * s) ((hstep + L₀) * s) ≠ 0 := by
  have e := rep hstep h0 hR off
  rw [show R - (hstep + L₀) = R - hstep - L₀ by omega] at e
  rwa [e]

/-- The regular high-protected station equation on the **true** `X,Y` entries, before fitting
`W` to any cycle.  Earlier direct incidences vanish at this site and the completed private
charges have been paid.  The genuine joint value and its physical `W` difference are retained. -/
theorem grid_joint_station_physical (H : ArrayFacts N m n (ent h.xM) X Y)
    {a R s γ v y b c u : ℕ} (s0 : 0 < s) (γs : γ < s) (am : a * s = m)
    (aR : a ≤ R) (yR : y < R) (cost : u ∈ Ioc γ v)
    (total : y * s + b + c = R * s + (n + v))
    (joint_total : n + (v - u) = R * s)
    (grid : ∀ r r', r + r' ≤ R * s + γ → X r r' ≠ 0 → s ∣ r ∧ s ∣ r')
    (pb : ¬s ∣ b) (pc : ¬s ∣ c) (yN : y * s ≤ N) (bN : b ≤ N) (cN : c ≤ N)
    (bd : (R - y) * s ≤ b) (cd : (R - y) * s ≤ c)
    (lower : ∀ l < R, y ≤ l → X (y * s) ((l - y) * s) = 0)
    (f : ℕ → ZMod s → HField) (fzero : f (v - u) 0 = 0)
    (first : cycleY Y n (v - u) (c : ℤ) = f (v - u) c)
    (second : cycleY Y n (v - u) (((y * s : ℕ) : ℤ) + c - R * s - u) =
      f (v - u) ((y * s : ZMod s) + c - u))
    (other_b : ∀ w ∈ Ioc γ v, w ≠ u →
      cycleY Y n (v - w) (c : ℤ) - f (v - w) c =
        cycleY Y n (v - w) ((c : ℤ) + b - R * s - w) -
          f (v - w) ((c : ZMod s) + b - w))
    (other_c : ∀ w ∈ Ioc γ v, w ≠ u →
      cycleY Y n (v - w) ((y * s : ℕ) : ℤ) - f (v - w) (y * s : ℕ) =
        cycleY Y n (v - w) (((y * s : ℕ) : ℤ) + c - R * s - w) -
          f (v - w) ((y * s : ZMod s) + c - w))
    (paid_b : cycleCharge (postCoeff X R s) f γ v b c = 0)
    (paid_c : cycleCharge (postCoeff X R s) f γ v c (y * s : ℕ) = 0) :
    X (y * s) ((R - y) * s) *
        (cycleY Y n v b - cycleY Y n v ((b : ℤ) - ((R - y) * s : ℕ))) +
      Y (y * s) ((R - y) * s) *
        (X b (R * s + u - b) -
          X (b - (R - y) * s) (R * s + u - (b - (R - y) * s))) +
      charge X Y n R s γ v (y * s) b = 0 := by
  classical
  have eq := grid_terminal_score_row H s0 γs am total grid pb pc yN bN cN
  have one :
      ∑ l ∈ Icc a R, (if y < l then X (y * s) ((l - y) * s) *
        (cycleY Y n (v + (R - l) * s) ((b : ℤ) - ((l - y) * s : ℕ)) -
          cycleY Y n (v + (R - l) * s) b) else 0) =
      X (y * s) ((R - y) * s) *
        (cycleY Y n v ((b : ℤ) - ((R - y) * s : ℕ)) - cycleY Y n v b) := by
    rw [sum_eq_single R]
    · simp [yR]
    · intro l hl ne
      have lr := mem_Icc.mp hl
      by_cases yl : y < l
      · rw [ite_eq_left yl, lower l (by omega) (by omega), zero_mul]
      · rw [ite_eq_right yl]
    · intro absent
      exact absurd (mem_Icc.mpr ⟨aR, le_rfl⟩) absent
  rw [one] at eq
  have pair := grid_joint_private_pair H yR.le cost total joint_total f fzero first second other_b other_c
  have diff := grid_joint_post_difference H yR.le cost total joint_total bd cd
  rw [paid_b, paid_c, zero_add, zero_add, diff] at pair
  linear_combination -eq - pair

/-- The station's leading term vanishes from the actual `(R,y,R-y)` grid triple when its
three legs are clean and its genuine joint coefficient is nonzero. -/
theorem grid_station_leading_of_clean (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s γ i b v : ℕ} (γs : γ < s) (iR : i ≤ R) (RN : R * s ≤ N)
    (grid : ∀ r r', r + r' ≤ R * s + γ → X r r' ≠ 0 → s ∣ r ∧ s ∣ r')
    (c₁ : CleanLeg X R s γ (R - i) (i * s) (R * s))
    (c₂ : CleanLeg X R s γ i (R * s) ((R - i) * s))
    (c₃ : CleanLeg X R s γ R ((R - i) * s) (i * s))
    (joint : Y ((R - i) * s) (i * s) ≠ 0) :
    X ((R - i) * s) (i * s) *
      (cycleY Y n v b - cycleY Y n v ((b : ℤ) - i * s)) = 0 := by
  have dis := grid_disjoint H γs iR RN grid c₁ c₂ c₃
  unfold gridA gridJ at dis
  rw [Nat.sub_sub_self iR] at dis
  have xzero := (mul_eq_zero.mp dis).resolve_right joint
  rw [xzero, zero_mul]

/-- Inputs at one true high-protected joint station.  There is no fitted `W` cycle or
assumed equality of two `W` values. -/
structure GridRawStation (X Y : ℕ → ℕ → HField) (N n R s γ v y u b c : ℕ)
    (f : ℕ → ZMod s → HField) : Prop where
  total : y * s + b + c = R * s + (n + v)
  pb : ¬s ∣ b
  pc : ¬s ∣ c
  yN : y * s ≤ N
  bN : b ≤ N
  cN : c ≤ N
  bd : (R - y) * s ≤ b
  cd : (R - y) * s ≤ c
  lower : ∀ l < R, y ≤ l → X (y * s) ((l - y) * s) = 0
  first : cycleY Y n (v - u) (c : ℤ) = f (v - u) c
  second : cycleY Y n (v - u) (((y * s : ℕ) : ℤ) + c - R * s - u) =
    f (v - u) ((y * s : ZMod s) + c - u)
  other_b : ∀ w ∈ Ioc γ v, w ≠ u →
    cycleY Y n (v - w) (c : ℤ) - f (v - w) c =
      cycleY Y n (v - w) ((c : ℤ) + b - R * s - w) -
        f (v - w) ((c : ZMod s) + b - w)
  other_c : ∀ w ∈ Ioc γ v, w ≠ u →
    cycleY Y n (v - w) ((y * s : ℕ) : ℤ) - f (v - w) (y * s : ℕ) =
      cycleY Y n (v - w) (((y * s : ℕ) : ℤ) + c - R * s - w) -
        f (v - w) ((y * s : ZMod s) + c - w)
  paid_b : cycleCharge (postCoeff X R s) f γ v b c = 0
  paid_c : cycleCharge (postCoeff X R s) f γ v c (y * s : ℕ) = 0
  charge_zero : charge X Y n R s γ v (y * s) b = 0
  leading_zero : X (y * s) ((R - y) * s) *
    (cycleY Y n v b - cycleY Y n v ((b : ℤ) - ((R - y) * s : ℕ))) = 0

/-- At a high joint station, the true `W` entry equals its true landing when the joint
coefficient is nonzero.  This is not an assumed periodicity of a completed table. -/
theorem grid_raw_station_step (H : ArrayFacts N m n (ent h.xM) X Y)
    {a R s γ v y u b c : ℕ} (s0 : 0 < s) (γs : γ < s) (am : a * s = m)
    (aR : a ≤ R) (yR : y < R) (cost : u ∈ Ioc γ v)
    (joint_total : n + (v - u) = R * s)
    (grid : ∀ r r', r + r' ≤ R * s + γ → X r r' ≠ 0 → s ∣ r ∧ s ∣ r')
    (f : ℕ → ZMod s → HField) (fzero : f (v - u) 0 = 0)
    (station : GridRawStation X Y N n R s γ v y u b c f)
    (joint_ne : Y (y * s) ((R - y) * s) ≠ 0) :
    X b (R * s + u - b) =
      X (b - (R - y) * s) (R * s + u - (b - (R - y) * s)) := by
  have eq := grid_joint_station_physical H s0 γs am aR yR cost station.total joint_total grid
    station.pb station.pc station.yN station.bN station.cN station.bd station.cd station.lower
    f fzero station.first station.second station.other_b station.other_c station.paid_b station.paid_c
  rw [station.leading_zero, station.charge_zero, zero_add, add_zero] at eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left joint_ne)

/-- Compare the actual high joint stations `R-h` and `R-h-L`.  Their true landings agree,
so their two physical `W` readings are `L` apart and equal.  Each station supplies its own
nonzero genuine joint coefficient; no shared cyclic value is assigned at a literal zero. -/
theorem grid_W_two_station_step (H : ArrayFacts N m n (ent h.xM) X Y)
    {a R s γ v u hstep L₀ i τ c₁ c₂ : ℕ}
    (s0 : 0 < s) (γs : γ < s) (am : a * s = m) (aR : a ≤ R)
    (h0 : 0 < hstep) (hL : hstep + L₀ < R)
    (cost : u ∈ Ioc γ v) (joint_total : n + (v - u) = R * s)
    (grid : ∀ r r', r + r' ≤ R * s + γ → X r r' ≠ 0 → s ∣ r ∧ s ∣ r')
    (f : ℕ → ZMod s → HField) (fzero : f (v - u) 0 = 0)
    (one : GridRawStation X Y N n R s γ v (R - hstep) u (i * s + τ) c₁ f)
    (two : GridRawStation X Y N n R s γ v (R - hstep - L₀) u ((i + L₀) * s + τ) c₂ f)
    (joint_one : Y ((R - hstep) * s) (hstep * s) ≠ 0)
    (joint_two : Y ((R - hstep - L₀) * s) ((hstep + L₀) * s) ≠ 0) :
    X ((i + L₀) * s + τ) (R * s + u - ((i + L₀) * s + τ)) =
      X (i * s + τ) (R * s + u - (i * s + τ)) := by
  have j₁ : Y ((R - hstep) * s) ((R - (R - hstep)) * s) ≠ 0 := by
    simpa only [show R - (R - hstep) = hstep by omega] using joint_one
  have j₂ : Y ((R - hstep - L₀) * s) ((R - (R - hstep - L₀)) * s) ≠ 0 := by
    simpa only [show R - (R - hstep - L₀) = hstep + L₀ by omega] using joint_two
  have e₁ := grid_raw_station_step H s0 γs am aR (by omega) cost joint_total grid f fzero one j₁
  have e₂ := grid_raw_station_step H s0 γs am aR (by omega) cost joint_total grid f fzero two j₂
  have land : (i + L₀) * s + τ - (R - (R - hstep - L₀)) * s =
      i * s + τ - (R - (R - hstep)) * s := by
    rw [show R - (R - hstep - L₀) = hstep + L₀ by omega,
      show R - (R - hstep) = hstep by omega]
    have e : (i + L₀) * s + τ = (i * s + τ) + L₀ * s := by ring
    have d : (hstep + L₀) * s = hstep * s + L₀ * s := by rw [add_mul]
    rw [e, d, Nat.add_sub_add_right]
  rw [land] at e₂
  exact e₂.trans e₁.symm

/-- The paper's bottom extension of the `L₀`-step: the already proved `h`-step moves an
uncovered bottom index into the two-station interval, then moves it back after the `L₀`-step.
All equalities refer to true interval values. -/
theorem grid_W_extend_to_bottom {K : Type*} (W : ℤ → K) {lo hi hstep L₀ : ℤ}
    (h0 : 0 < hstep) (hL : hstep ≤ L₀) (long : lo + 2 * hstep + L₀ - 1 ≤ hi)
    (hperiod : ∀ i, lo ≤ i → i + hstep ≤ hi → W (i + hstep) = W i)
    (Lperiod : ∀ i, lo + hstep ≤ i → i + L₀ ≤ hi → W (i + L₀) = W i) :
    ∀ i, lo ≤ i → i + L₀ ≤ hi → W (i + L₀) = W i := by
  intro i ilo ihi
  by_cases top : lo + hstep ≤ i
  · exact Lperiod i top ihi
  have cap : i + hstep + L₀ ≤ hi := by omega
  have e₁ := hperiod i ilo (by omega)
  have e₂ := hperiod (i + L₀) (by omega) (by omega)
  have e₃ := Lperiod (i + hstep) (by omega) cap
  have reorder : i + hstep + L₀ = i + L₀ + hstep := by ring
  rw [reorder, e₂, e₁] at e₃
  exact e₃

/-- Fit the **true** `W` interval to an `L₀`-periodic `q`-cycle by the manuscript's two
physical high-joint stations.  The `hstep` stations give the bottom extension; the paired
stations give the interior `L₀`-step.  All station inputs retain their physical private-charge
and true-reading premises, and no `W` periodicity is assumed. -/
theorem grid_W_cycle_from_stations (H : ArrayFacts N m n (ent h.xM) X Y)
    {a R s γ v u hstep L₀ q τ lo hi : ℕ} [NeZero q]
    (s0 : 0 < s) (γs : γ < s) (am : a * s = m) (aR : a ≤ R)
    (NR : N = R * s + γ) (h0 : 0 < hstep) (hL : hstep ≤ L₀)
    (hR : hstep + L₀ < R) (long : lo + 2 * hstep + L₀ ≤ hi + 1)
    (Lq : L₀ ∣ q) (cost : u ∈ Ioc γ v) (joint_total : n + (v - u) = R * s)
    (grid : ∀ r r', r + r' ≤ R * s + γ → X r r' ≠ 0 → s ∣ r ∧ s ∣ r')
    (fit_hi : hi * s + τ ≤ N)
    (f : ℕ → ZMod s → HField) (fzero : f (v - u) 0 = 0)
    (joint_one : Y ((R - hstep) * s) (hstep * s) ≠ 0)
    (joint_two : Y ((R - hstep - L₀) * s) ((hstep + L₀) * s) ≠ 0)
    (hstations : ∀ i, lo ≤ i → i + hstep ≤ hi →
      ∃ c, GridRawStation X Y N n R s γ v (R - hstep) u ((i + hstep) * s + τ) c f)
    (Lstations : ∀ i, lo + hstep ≤ i → i + L₀ ≤ hi →
      ∃ c₁ c₂, GridRawStation X Y N n R s γ v (R - hstep) u (i * s + τ) c₁ f ∧
        GridRawStation X Y N n R s γ v (R - hstep - L₀) u ((i + L₀) * s + τ) c₂ f) :
    ∃ C : ZMod q → HField, Function.Periodic C (L₀ : ZMod q) ∧
      ∀ i : ℕ, lo ≤ i → i ≤ hi →
        C i = X (i * s + τ) (R * s + u - (i * s + τ)) := by
  have L0 : 0 < L₀ := by omega
  have nT : N ≤ R * s + u := by have := (mem_Ioc.mp cost).1; omega
  have fit : ∀ i ≤ hi, i * s + τ ≤ R * s + u := by
    intro i ih
    have m := Nat.mul_le_mul_right s ih
    omega
  let WT : ℤ → HField := table X (R * s + u) 0 s τ 0
  have hper : ∀ x : ℤ, (lo : ℤ) ≤ x → x + hstep ≤ hi → WT (x + hstep) = WT x := by
    intro x xl xh
    have x0 : 0 ≤ x := by omega
    let i := x.toNat
    have xi : (i : ℤ) = x := Int.toNat_of_nonneg x0
    have il : lo ≤ i := by exact_mod_cast (show (lo : ℤ) ≤ i by omega)
    have ih : i + hstep ≤ hi := by exact_mod_cast (show (i : ℤ) + hstep ≤ hi by omega)
    obtain ⟨c, st⟩ := hstations i il ih
    have j : Y ((R - hstep) * s) ((R - (R - hstep)) * s) ≠ 0 := by
      simpa only [show R - (R - hstep) = hstep by omega] using joint_one
    have e := grid_raw_station_step H s0 γs am aR (y := R - hstep) (by omega) cost joint_total
      grid f fzero st j
    have land : (i + hstep) * s + τ - (R - (R - hstep)) * s = i * s + τ := by
      rw [show R - (R - hstep) = hstep by omega, add_mul]
      omega
    rw [land] at e
    have a := grid_W_table_read X R s u τ (i + hstep) (fit _ ih)
    have b := grid_W_table_read X R s u τ i (fit _ (by omega))
    change table X (R * s + u) 0 s τ 0 (x + hstep) = table X (R * s + u) 0 s τ 0 x
    have cast : ((i + hstep : ℕ) : ℤ) = x + hstep := by simp [xi]
    rw [← cast, ← xi, a, b]
    exact e
  have Lper : ∀ x : ℤ, (lo : ℤ) + hstep ≤ x → x + L₀ ≤ hi → WT (x + L₀) = WT x := by
    intro x xl xh
    have x0 : 0 ≤ x := by omega
    let i := x.toNat
    have xi : (i : ℤ) = x := Int.toNat_of_nonneg x0
    have il : lo + hstep ≤ i := by
      exact_mod_cast (show (lo : ℤ) + hstep ≤ i by omega)
    have ih : i + L₀ ≤ hi := by exact_mod_cast (show (i : ℤ) + L₀ ≤ hi by omega)
    obtain ⟨c₁, c₂, st₁, st₂⟩ := Lstations i il ih
    have e := grid_W_two_station_step H s0 γs am aR h0 hR cost joint_total grid f fzero
      st₁ st₂ joint_one joint_two
    have a := grid_W_table_read X R s u τ (i + L₀) (fit _ ih)
    have b := grid_W_table_read X R s u τ i (fit _ (by omega))
    change table X (R * s + u) 0 s τ 0 (x + L₀) = table X (R * s + u) 0 s τ 0 x
    have cast : ((i + L₀ : ℕ) : ℤ) = x + L₀ := by simp [xi]
    rw [← cast, ← xi, a, b]
    exact e
  have all := grid_W_extend_to_bottom WT (lo := lo) (hi := hi) (hstep := hstep) (L₀ := L₀)
    (by exact_mod_cast h0) (by exact_mod_cast hL) (by
      have h : (lo : ℤ) + 2 * hstep + L₀ ≤ (hi : ℤ) + 1 := by exact_mod_cast long
      omega) hper Lper
  have back : ∀ x : ℤ, (lo : ℤ) + L₀ ≤ x → x ≤ hi → WT x = WT (x - L₀) := by
    intro x xl xh
    have e := all (x - L₀) (by omega) (by omega)
    simpa using e
  obtain ⟨C, per, agree⟩ := grid_fit_cycle_from_interval WT L0 Lq lo hi back
  refine ⟨C, per, ?_⟩
  intro i il ih
  have e := agree (i : ℤ) (by exact_mod_cast il) (by exact_mod_cast ih)
  simp only [Int.cast_natCast] at e
  rw [e]
  exact grid_W_table_read X R s u τ i (fit i ih)

/-- The simultaneous `W` cycle at the punctured class `R mod L₀` is read at the true
representative `R-L₀`, not at the absent endpoint `R`. -/
theorem grid_W_puncture_read (X : ℕ → ℕ → HField) {R s u τ L₀ : ℕ} [NeZero L₀]
    (LR : L₀ < R) (C : ZMod L₀ → HField)
    (agree : ∀ i : ℕ, 1 ≤ i → i ≤ R - 1 →
      C i = X (i * s + τ) (R * s + u - (i * s + τ))) :
    C R = X ((R - L₀) * s + τ) (R * s + u - ((R - L₀) * s + τ)) := by
  have idx : ((R - L₀ : ℕ) : ZMod L₀) = R := by
    rw [Nat.cast_sub LR.le, ZMod.natCast_self, sub_zero]
  have L0 : 0 < L₀ := Nat.pos_of_ne_zero (NeZero.ne L₀)
  have e := agree (R - L₀) (by omega) (by omega)
  rwa [idx] at e

/-- The true `W` value at the punctured class, obtained from the manuscript's high stations
and read at `R-L₀`.  The nonexistent endpoint `R` is never assigned a literal array value. -/
theorem grid_W_puncture_from_stations (H : ArrayFacts N m n (ent h.xM) X Y)
    {a R s γ v u hstep L₀ τ : ℕ} [NeZero L₀]
    (s0 : 0 < s) (γs : γ < s) (am : a * s = m) (aR : a ≤ R)
    (NR : N = R * s + γ) (h0 : 0 < hstep) (hL : hstep ≤ L₀)
    (large : 3 * L₀ + 1 ≤ R) (τs : τ < s)
    (cost : u ∈ Ioc γ v) (joint_total : n + (v - u) = R * s)
    (grid : ∀ r r', r + r' ≤ R * s + γ → X r r' ≠ 0 → s ∣ r ∧ s ∣ r')
    (f : ℕ → ZMod s → HField) (fzero : f (v - u) 0 = 0)
    (joint_one : Y ((R - hstep) * s) (hstep * s) ≠ 0)
    (joint_two : Y ((R - hstep - L₀) * s) ((hstep + L₀) * s) ≠ 0)
    (hstations : ∀ i, 1 ≤ i → i + hstep ≤ R - 1 →
      ∃ c, GridRawStation X Y N n R s γ v (R - hstep) u ((i + hstep) * s + τ) c f)
    (Lstations : ∀ i, 1 + hstep ≤ i → i + L₀ ≤ R - 1 →
      ∃ c₁ c₂, GridRawStation X Y N n R s γ v (R - hstep) u (i * s + τ) c₁ f ∧
        GridRawStation X Y N n R s γ v (R - hstep - L₀) u ((i + L₀) * s + τ) c₂ f) :
    ∃ C : ZMod L₀ → HField, Function.Periodic C (L₀ : ZMod L₀) ∧
      C R = X ((R - L₀) * s + τ) (R * s + u - ((R - L₀) * s + τ)) := by
  have rone : (R - 1) * s + s = R * s := by
    calc (R - 1) * s + s = ((R - 1) + 1) * s := by simp [add_mul]
      _ = R * s := by rw [Nat.sub_add_cancel (by omega : 1 ≤ R)]
  have fit : (R - 1) * s + τ ≤ N := by omega
  have long : 1 + 2 * hstep + L₀ ≤ (R - 1) + 1 := by omega
  obtain ⟨C, per, reads⟩ := grid_W_cycle_from_stations H (q := L₀) (τ := τ) (lo := 1) (hi := R - 1)
    s0 γs am aR NR h0 hL (by omega) long dvd_rfl cost joint_total grid fit f fzero
    joint_one joint_two hstations Lstations
  exact ⟨C, per, grid_W_puncture_read X (by omega) C reads⟩

omit [NeZero L] in
/-- A nonzero earlier row at a class comes from a definite real earlier score and a moved
earlier table, rather than from a formal missing-point completion. -/
theorem gridEarlier_has_incidence (X : ℕ → ℕ → HField) (V : ℕ → ZMod L → HField)
    (a R s y : ℕ) (i : ZMod L) (nz : gridEarlier X V a R s y i ≠ 0) :
    ∃ l, a ≤ l ∧ l < R ∧ y < l ∧ X (y * s) ((l - y) * s) ≠ 0 ∧
      V (R - l) i - V (R - l) (i + y - l) ≠ 0 := by
  classical
  unfold gridEarlier at nz
  by_contra no
  apply nz
  apply sum_eq_zero
  intro l hl
  have lr := mem_Ico.mp hl
  by_cases yl : y < l
  · rw [ite_eq_left yl]
    by_cases xn : X (y * s) ((l - y) * s) = 0
    · rw [xn, zero_mul]
    · have vd : V (R - l) i - V (R - l) (i + y - l) = 0 := by
        by_contra vn
        exact no ⟨l, lr.1, lr.2, yl, xn, vn⟩
      rw [vd, mul_zero]
  · rw [ite_eq_right yl, zero_mul]

omit [NeZero L] in
/-- The paper's earlier-score row at one actual regular start, retaining all three physical
charges.  The `reads` identify each individual true padded entry with its own earlier table. -/
theorem grid_physical_older_row_all (H : ArrayFacts N m n (ent h.xM) X Y)
    {a R s γ v y b c : ℕ} (s0 : 0 < s) (γs : γ < s) (am : a * s = m)
    (aR : a ≤ R) (yR : y < R)
    (total : y * s + b + c = R * s + (n + v))
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (pb : ¬s ∣ b) (pc : ¬s ∣ c) (yN : y * s ≤ N) (bN : b ≤ N) (cN : c ≤ N)
    (V : ℕ → ZMod L → HField) (P : ZMod L → HField) (i : ZMod L)
    (reads : ∀ l ∈ Ico a R, y < l →
      cycleY Y n (v + (R - l) * s) b = V (R - l) i ∧
      cycleY Y n (v + (R - l) * s) ((b : ℤ) - ((l - y) * s : ℕ)) =
        V (R - l) (i + y - l))
    (lead : cycleY Y n v b = P i ∧
      cycleY Y n v ((b : ℤ) - ((R - y) * s : ℕ)) = P (i - (R - y : ℕ))) :
    gridEarlier X V a R s y i +
      X (y * s) ((R - y) * s) * (P i - P (i - (R - y : ℕ))) +
      charge X Y n R s γ v (y * s) b + charge X Y n R s γ v b c +
        charge X Y n R s γ v c (y * s : ℕ) = 0 := by
  classical
  have eq := grid_terminal_score_row H s0 γs am total grid pb pc yN bN cN
  have interval : Icc a R = Ico a (R + 1) := by ext z; simp
  rw [interval, sum_Ico_succ_top aR] at eq
  have older : ∑ l ∈ Ico a R, (if y < l then X (y * s) ((l - y) * s) *
      (cycleY Y n (v + (R - l) * s) ((b : ℤ) - ((l - y) * s : ℕ)) -
        cycleY Y n (v + (R - l) * s) b) else 0) = -gridEarlier X V a R s y i := by
    unfold gridEarlier
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro l hl
    by_cases yl : y < l
    · rw [ite_eq_left yl, ite_eq_left yl, (reads l hl yl).1, (reads l hl yl).2]
      ring
    · simp [yl]
  rw [older, ite_eq_left yR, Nat.sub_self, zero_mul, add_zero, lead.1, lead.2] at eq
  linear_combination -eq

omit [NeZero L] in
/-- The same row after the two private charges have actually been shown zero. -/
theorem grid_physical_older_row (H : ArrayFacts N m n (ent h.xM) X Y)
    {a R s γ v y b c : ℕ} (s0 : 0 < s) (γs : γ < s) (am : a * s = m)
    (aR : a ≤ R) (yR : y < R)
    (total : y * s + b + c = R * s + (n + v))
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (pb : ¬s ∣ b) (pc : ¬s ∣ c) (yN : y * s ≤ N) (bN : b ≤ N) (cN : c ≤ N)
    (zb : charge X Y n R s γ v b c = 0)
    (zc : charge X Y n R s γ v c (y * s : ℕ) = 0)
    (V : ℕ → ZMod L → HField) (P : ZMod L → HField) (i : ZMod L)
    (reads : ∀ l ∈ Ico a R, y < l →
      cycleY Y n (v + (R - l) * s) b = V (R - l) i ∧
      cycleY Y n (v + (R - l) * s) ((b : ℤ) - ((l - y) * s : ℕ)) =
        V (R - l) (i + y - l))
    (lead : cycleY Y n v b = P i ∧
      cycleY Y n v ((b : ℤ) - ((R - y) * s : ℕ)) = P (i - (R - y : ℕ))) :
    gridEarlier X V a R s y i +
      X (y * s) ((R - y) * s) * (P i - P (i - (R - y : ℕ))) +
      charge X Y n R s γ v (y * s) b = 0 := by
  have row := grid_physical_older_row_all H s0 γs am aR yR total grid pb pc yN bN cN
    V P i reads lead
  rwa [zb, zc, add_zero, add_zero] at row

omit [NeZero L] in
/-- `eq:short-joint` with all earlier incidences, on one actual regular start.  The joint
`J_y` term is obtained from the two private legs as a pair, with its physical `W` difference;
the completed private charges are separately assumed paid. -/
theorem grid_physical_older_with_joint (H : ArrayFacts N m n (ent h.xM) X Y)
    {a R s γ v y b c u : ℕ} (s0 : 0 < s) (γs : γ < s) (am : a * s = m)
    (aR : a ≤ R) (yR : y < R) (cost : u ∈ Ioc γ v)
    (total : y * s + b + c = R * s + (n + v))
    (joint_total : n + (v - u) = R * s)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (pb : ¬s ∣ b) (pc : ¬s ∣ c) (yN : y * s ≤ N) (bN : b ≤ N) (cN : c ≤ N)
    (bd : (R - y) * s ≤ b) (cd : (R - y) * s ≤ c)
    (f : ℕ → ZMod s → HField) (fzero : f (v - u) 0 = 0)
    (first : cycleY Y n (v - u) (c : ℤ) = f (v - u) c)
    (second : cycleY Y n (v - u) (((y * s : ℕ) : ℤ) + c - R * s - u) =
      f (v - u) ((y * s : ZMod s) + c - u))
    (other_b : ∀ w ∈ Ioc γ v, w ≠ u →
      cycleY Y n (v - w) (c : ℤ) - f (v - w) c =
        cycleY Y n (v - w) ((c : ℤ) + b - R * s - w) -
          f (v - w) ((c : ZMod s) + b - w))
    (other_c : ∀ w ∈ Ioc γ v, w ≠ u →
      cycleY Y n (v - w) ((y * s : ℕ) : ℤ) - f (v - w) (y * s : ℕ) =
        cycleY Y n (v - w) (((y * s : ℕ) : ℤ) + c - R * s - w) -
          f (v - w) ((y * s : ZMod s) + c - w))
    (paid_b : cycleCharge (postCoeff X R s) f γ v b c = 0)
    (paid_c : cycleCharge (postCoeff X R s) f γ v c (y * s : ℕ) = 0)
    (V : ℕ → ZMod L → HField) (P W : ZMod L → HField) (i : ZMod L)
    (reads : ∀ l ∈ Ico a R, y < l →
      cycleY Y n (v + (R - l) * s) b = V (R - l) i ∧
      cycleY Y n (v + (R - l) * s) ((b : ℤ) - ((l - y) * s : ℕ)) =
        V (R - l) (i + y - l))
    (lead : cycleY Y n v b = P i ∧
      cycleY Y n v ((b : ℤ) - ((R - y) * s : ℕ)) = P (i - (R - y : ℕ)))
    (wread : X b (R * s + u - b) = W i ∧
      X (b - (R - y) * s) (R * s + u - (b - (R - y) * s)) =
        W (i - (R - y : ℕ))) :
    gridEarlier X V a R s y i +
      X (y * s) ((R - y) * s) * (P i - P (i - (R - y : ℕ))) +
      Y (y * s) ((R - y) * s) * (W i - W (i - (R - y : ℕ))) +
      charge X Y n R s γ v (y * s) b = 0 := by
  have row := grid_physical_older_row_all H s0 γs am aR yR total grid pb pc yN bN cN
    V P i reads lead
  have pair := grid_joint_private_pair H yR.le cost total joint_total f fzero first second other_b other_c
  have diff := grid_joint_post_difference H yR.le cost total joint_total bd cd
  rw [paid_b, paid_c, zero_add, zero_add, diff, wread.1, wread.2] at pair
  linear_combination row - pair

/-- Inputs attached to one **physical** regular start: its bounds, the two already-paid private
charges, and the individual actual-to-earlier-table readings.  It contains no row equation and
no assumption that the grid charge vanishes. -/
structure GridOlderSplit (X Y : ℕ → ℕ → HField) (N n a R s γ v y b c : ℕ)
    (V : ℕ → ZMod L → HField) (P : ZMod L → HField) (i : ZMod L) : Prop where
  total : y * s + b + c = R * s + (n + v)
  pb : ¬s ∣ b
  pc : ¬s ∣ c
  bN : b ≤ N
  cN : c ≤ N
  zb : charge X Y n R s γ v b c = 0
  zc : charge X Y n R s γ v c (y * s : ℕ) = 0
  reads : ∀ l ∈ Ico a R, y < l →
    cycleY Y n (v + (R - l) * s) b = V (R - l) i ∧
    cycleY Y n (v + (R - l) * s) ((b : ℤ) - ((l - y) * s : ℕ)) =
      V (R - l) (i + y - l)
  lead : cycleY Y n v b = P i ∧
    cycleY Y n v ((b : ℤ) - ((R - y) * s : ℕ)) = P (i - (R - y : ℕ))

/-- A full `L`-cycle of actual older-score rows proves the grid charge zero.  This includes
arbitrary earlier scores, not only a single visible row.  `cycle` is the no-joint completion
hypothesis and is not assumed valid on a nonzero simultaneous list. -/
theorem grid_physical_older_full (H : ArrayFacts N m n (ent h.xM) X Y)
    {a R s γ e v y : ℕ} [NeZero s] (s0 : 0 < s) (γs : γ < s) (am : a * s = m)
    (aR : a ≤ R) (yR : y < R) (NR : N = R * s + γ) (nN : n + e = N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (yN : y * s ≤ N) (f : ℕ → ZMod s → HField)
    (cycle : ∀ j ≤ v, ∀ z : ℤ, min 0 ((j : ℤ) - e) ≤ z →
      z ≤ max (N : ℤ) (n + j) → cycleY Y n j z = f j z)
    (V : ℕ → ZMod L → HField) (P : ZMod L → HField) (x : ZMod s)
    (b c : ZMod L → ℕ)
    (splits : ∀ i, GridOlderSplit X Y N n a R s γ v y (b i) (c i) V P i)
    (residue : ∀ i, (b i : ZMod s) = x) :
    cycleCharge (postCoeff X R s) f γ v (y * s) x = 0 := by
  apply grid_charge_full_mean P (gridEarlier X V a R s y)
    (X (y * s) ((R - y) * s)) _ (R - y : ℕ)
  · exact gridEarlier_sum X V a R s y
  · intro i
    have h := splits i
    have row := grid_physical_older_row H s0 γs am aR yR h.total grid h.pb h.pc yN h.bN h.cN
      h.zb h.zc V P i h.reads h.lead
    have ce := charge_eq_cycleCharge (X := X) NR nN f cycle yN h.bN
      (by have := h.total; have := h.cN; omega) (by have := h.total; omega)
    rw [residue i] at ce
    rwa [ce] at row

/-- For `L-1` actual short-split rows, the same transfer yields the exact missing-class defect,
with the earlier incidences explicit.  This does not claim that the exceptional charge is zero. -/
theorem grid_physical_older_short (H : ArrayFacts N m n (ent h.xM) X Y)
    {a R s γ e v y : ℕ} [NeZero s] (s0 : 0 < s) (γs : γ < s) (am : a * s = m)
    (aR : a ≤ R) (yR : y < R) (NR : N = R * s + γ) (nN : n + e = N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (yN : y * s ≤ N) (f : ℕ → ZMod s → HField)
    (cycle : ∀ j ≤ v, ∀ z : ℤ, min 0 ((j : ℤ) - e) ≤ z →
      z ≤ max (N : ℤ) (n + j) → cycleY Y n j z = f j z)
    (V : ℕ → ZMod L → HField) (P : ZMod L → HField) (x : ZMod s)
    (b c : ZMod L → ℕ) (hole : ZMod L)
    (splits : ∀ i, i ≠ hole → GridOlderSplit X Y N n a R s γ v y (b i) (c i) V P i)
    (residue : ∀ i, i ≠ hole → (b i : ZMod s) = x) :
    gridEarlier X V a R s y hole +
      X (y * s) ((R - y) * s) * (P hole - P (hole - (R - y : ℕ))) =
        ((L - 1 : ℕ) : HField) * cycleCharge (postCoeff X R s) f γ v (y * s) x := by
  apply grid_charge_short_mean P (gridEarlier X V a R s y)
    (X (y * s) ((R - y) * s)) _ (R - y : ℕ) hole
  · exact gridEarlier_sum X V a R s y
  · intro i hi
    have h := splits i hi
    have row := grid_physical_older_row H s0 γs am aR yR h.total grid h.pb h.pc yN h.bN h.cN
      h.zb h.zc V P i h.reads h.lead
    have ce := charge_eq_cycleCharge (X := X) NR nN f cycle yN h.bN
      (by have := h.total; have := h.cN; omega) (by have := h.total; omega)
    rw [residue i hi] at ce
    rwa [ce] at row

/-- Full-cycle mean with a genuine joint contribution kept separately.  The proof only uses
its actual zero mean; it never assumes that it vanishes pointwise. -/
theorem grid_joint_full_mean (P Z J : ZMod L → HField) (A B lam : HField) (d : ZMod L)
    (meanZ : ∑ i, Z i = 0) (meanJ : ∑ i, J i = 0)
    (row : ∀ i, Z i + A * (P i - P (i - d)) + B * J i + lam = 0) : lam = 0 := by
  apply grid_charge_full_mean P (fun i => Z i + B * J i) A lam d
  · simp only [sum_add_distrib, ← mul_sum, meanZ, meanJ, mul_zero, add_zero]
  · intro i
    have e := row i
    linear_combination e

/-- The short mean retains the joint term at the missing class instead of replacing it by a
cycle value.  This is the corresponding defect formula before any joint-term elimination. -/
theorem grid_joint_short_mean (P Z J : ZMod L → HField) (A B lam : HField) (d hole : ZMod L)
    (meanZ : ∑ i, Z i = 0) (meanJ : ∑ i, J i = 0)
    (row : ∀ i, i ≠ hole → Z i + A * (P i - P (i - d)) + B * J i + lam = 0) :
    Z hole + A * (P hole - P (hole - d)) + B * J hole =
      ((L - 1 : ℕ) : HField) * lam := by
  have e := grid_charge_short_mean P (fun i => Z i + B * J i) A lam d hole
    (by simp only [sum_add_distrib, ← mul_sum, meanZ, meanJ, mul_zero, add_zero])
    (fun i hi => by have r := row i hi; linear_combination r)
  linear_combination e

/-- Physical readings and paid private charges at one joint regular start.  No row equation,
grid-charge vanishing, or extension at a shared zero is included. -/
structure GridJointPhysical (X Y : ℕ → ℕ → HField) (N n a R s γ v y u b c : ℕ)
    (f : ℕ → ZMod s → HField) (V : ℕ → ZMod L → HField)
    (P W : ZMod L → HField) (i : ZMod L) : Prop where
  total : y * s + b + c = R * s + (n + v)
  pb : ¬s ∣ b
  pc : ¬s ∣ c
  bN : b ≤ N
  cN : c ≤ N
  bd : (R - y) * s ≤ b
  cd : (R - y) * s ≤ c
  first : cycleY Y n (v - u) (c : ℤ) = f (v - u) c
  second : cycleY Y n (v - u) (((y * s : ℕ) : ℤ) + c - R * s - u) =
    f (v - u) ((y * s : ZMod s) + c - u)
  other_b : ∀ w ∈ Ioc γ v, w ≠ u →
    cycleY Y n (v - w) (c : ℤ) - f (v - w) c =
      cycleY Y n (v - w) ((c : ℤ) + b - R * s - w) -
        f (v - w) ((c : ZMod s) + b - w)
  other_c : ∀ w ∈ Ioc γ v, w ≠ u →
    cycleY Y n (v - w) ((y * s : ℕ) : ℤ) - f (v - w) (y * s : ℕ) =
      cycleY Y n (v - w) (((y * s : ℕ) : ℤ) + c - R * s - w) -
        f (v - w) ((y * s : ZMod s) + c - w)
  paid_b : cycleCharge (postCoeff X R s) f γ v b c = 0
  paid_c : cycleCharge (postCoeff X R s) f γ v c (y * s : ℕ) = 0
  reads : ∀ l ∈ Ico a R, y < l →
    cycleY Y n (v + (R - l) * s) b = V (R - l) i ∧
    cycleY Y n (v + (R - l) * s) ((b : ℤ) - ((l - y) * s : ℕ)) =
      V (R - l) (i + y - l)
  lead : cycleY Y n v b = P i ∧
    cycleY Y n v ((b : ℤ) - ((R - y) * s : ℕ)) = P (i - (R - y : ℕ))
  wread : X b (R * s + u - b) = W i ∧
    X (b - (R - y) * s) (R * s + u - (b - (R - y) * s)) =
      W (i - (R - y : ℕ))
  grid_pair : ∀ w ∈ Ioc γ v,
    cycleY Y n (v - w) (b : ℤ) - f (v - w) b =
      cycleY Y n (v - w) ((b : ℤ) + (y * s : ℕ) - R * s - w) -
        f (v - w) ((b : ZMod s) + (y * s : ℕ) - w)

/-- A full cycle of actual joint rows has zero completed grid-leg charge.  Both the earlier
sum and the genuine `J_y` times `W`-difference have zero means. -/
theorem grid_physical_joint_older_full (H : ArrayFacts N m n (ent h.xM) X Y)
    {a R s γ v y u : ℕ} (s0 : 0 < s) (γs : γ < s) (am : a * s = m)
    (aR : a ≤ R) (yR : y < R) (cost : u ∈ Ioc γ v)
    (joint_total : n + (v - u) = R * s)
    (grid : ∀ r r', r + r' ≤ R * s + γ → X r r' ≠ 0 → s ∣ r ∧ s ∣ r')
    (yN : y * s ≤ N) (f : ℕ → ZMod s → HField) (fzero : f (v - u) 0 = 0)
    (V : ℕ → ZMod L → HField) (P W : ZMod L → HField) (x : ZMod s)
    (b c : ZMod L → ℕ)
    (splits : ∀ i, GridJointPhysical X Y N n a R s γ v y u (b i) (c i) f V P W i)
    (residue : ∀ i, (b i : ZMod s) = x) :
    cycleCharge (postCoeff X R s) f γ v (y * s) x = 0 := by
  apply grid_joint_full_mean P (gridEarlier X V a R s y)
    (fun i => W i - W (i - (R - y : ℕ)))
    (X (y * s) ((R - y) * s)) (Y (y * s) ((R - y) * s)) _
    (R - y : ℕ)
  · exact gridEarlier_sum X V a R s y
  · exact grid_difference_sum W (R - y : ℕ)
  · intro i
    have h := splits i
    have row := grid_physical_older_with_joint H s0 γs am aR yR cost h.total joint_total grid
      h.pb h.pc yN h.bN h.cN h.bd h.cd f fzero h.first h.second h.other_b h.other_c
      h.paid_b h.paid_c V P W i h.reads h.lead h.wread
    have pair : ∀ w ∈ Ioc γ v,
        cycleY Y n (v - w) (b i : ℤ) - f (v - w) ((b i : ℤ) : ZMod s) =
          cycleY Y n (v - w) ((b i : ℤ) + (y * s : ℕ) - R * s - w) -
            f (v - w) (((b i : ℤ) : ZMod s) + (y * s : ℕ) - w) := by
      simpa only [Int.cast_natCast] using h.grid_pair
    have ce := grid_charge_of_paired_reads (X := X) f (b i : ℤ) pair
    simp only [Int.cast_natCast] at ce
    rw [residue i] at ce
    rwa [ce] at row

/-- At a short cycle the joint increment remains explicitly in the missing-class defect. -/
theorem grid_physical_joint_older_short (H : ArrayFacts N m n (ent h.xM) X Y)
    {a R s γ v y u : ℕ} (s0 : 0 < s) (γs : γ < s) (am : a * s = m)
    (aR : a ≤ R) (yR : y < R) (cost : u ∈ Ioc γ v)
    (joint_total : n + (v - u) = R * s)
    (grid : ∀ r r', r + r' ≤ R * s + γ → X r r' ≠ 0 → s ∣ r ∧ s ∣ r')
    (yN : y * s ≤ N) (f : ℕ → ZMod s → HField) (fzero : f (v - u) 0 = 0)
    (V : ℕ → ZMod L → HField) (P W : ZMod L → HField) (x : ZMod s)
    (b c : ZMod L → ℕ) (hole : ZMod L)
    (splits : ∀ i, i ≠ hole →
      GridJointPhysical X Y N n a R s γ v y u (b i) (c i) f V P W i)
    (residue : ∀ i, i ≠ hole → (b i : ZMod s) = x) :
    gridEarlier X V a R s y hole +
      X (y * s) ((R - y) * s) * (P hole - P (hole - (R - y : ℕ))) +
      Y (y * s) ((R - y) * s) * (W hole - W (hole - (R - y : ℕ))) =
        ((L - 1 : ℕ) : HField) * cycleCharge (postCoeff X R s) f γ v (y * s) x := by
  apply grid_joint_short_mean P (gridEarlier X V a R s y)
    (fun i => W i - W (i - (R - y : ℕ)))
    (X (y * s) ((R - y) * s)) (Y (y * s) ((R - y) * s)) _
    (R - y : ℕ) hole
  · exact gridEarlier_sum X V a R s y
  · exact grid_difference_sum W (R - y : ℕ)
  · intro i hi
    have h := splits i hi
    have row := grid_physical_older_with_joint H s0 γs am aR yR cost h.total joint_total grid
      h.pb h.pc yN h.bN h.cN h.bd h.cd f fzero h.first h.second h.other_b h.other_c
      h.paid_b h.paid_c V P W i h.reads h.lead h.wread
    have pair : ∀ w ∈ Ioc γ v,
        cycleY Y n (v - w) (b i : ℤ) - f (v - w) ((b i : ℤ) : ZMod s) =
          cycleY Y n (v - w) ((b i : ℤ) + (y * s : ℕ) - R * s - w) -
            f (v - w) (((b i : ℤ) : ZMod s) + (y * s : ℕ) - w) := by
      simpa only [Int.cast_natCast] using h.grid_pair
    have ce := grid_charge_of_paired_reads (X := X) f (b i : ℤ) pair
    simp only [Int.cast_natCast] at ce
    rw [residue i hi] at ce
    rwa [ce] at row

/-- Arithmetic witness for the joint short-split geometry.  It does not assert that any array,
coequal pair, cycle readings, or the charge hypotheses are realized. -/
example : RegularSplit 10 49 2 8 5 3 4 5 1 ∧
    7 ∈ Ioc 1 8 ∧ 49 + (8 - 7 : ℕ) = 5 * 10 ∧
    3 * 10 + 33 + 44 = 5 * 10 + (49 + 8) ∧
    33 ≤ 51 ∧ 44 ≤ 51 ∧ ¬10 ∣ 33 ∧ ¬10 ∣ 44 := by
  constructor
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num

/-- The genuine simultaneous list has zero mean on a family of actual grid sites which is
permuted by the physical reflection `z ↦ R-z`.  This follows from array skewness, including
fixed points; it does not use a completed simultaneous value. -/
theorem grid_joint_mean_of_reflection (H : ArrayFacts N m n (ent h.xM) X Y)
    (R s : ℕ) (z : ZMod L → ℕ) (mirror : ZMod L ≃ ZMod L)
    (zR : ∀ i, z i ≤ R) (mate : ∀ i, z (mirror i) = R - z i) :
    ∑ i, Y (z i * s) ((R - z i) * s) = 0 := by
  have anti : ∀ i, Y (z (mirror i) * s) ((R - z (mirror i)) * s) =
      -Y (z i * s) ((R - z i) * s) := by
    intro i
    rw [mate i, Nat.sub_sub_self (zR i), H.Y_skew]
  have perm := Equiv.sum_comp mirror (fun i => Y (z i * s) ((R - z i) * s))
  have negsum : ∑ i, Y (z (mirror i) * s) ((R - z (mirror i)) * s) =
      -(∑ i, Y (z i * s) ((R - z i) * s)) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => anti i
  rw [negsum] at perm
  have twice : (∑ i, Y (z i * s) ((R - z i) * s)) +
      (∑ i, Y (z i * s) ((R - z i) * s)) = 0 := by linear_combination -perm
  exact add_self_eq_zero.mp twice

/-- The leading-orbit argument on an actual full cyclic row: if the remainder is invariant
under the tested leading shift, summing that shift's orbit kills the remainder, and the
nonzero leading coefficient forces the current table to have that shift.  No full-cycle
mean of the remainder is assumed. -/
theorem grid_leading_orbit_step {q : ℕ} [NeZero q] (U T : ZMod q → HField)
    (A : HField) (d : ZMod q) (A0 : A ≠ 0) (perT : Function.Periodic T d)
    (row : ∀ i, A * (U i - U (i - d)) + T i = 0) :
    T = 0 ∧ Function.Periodic U d := by
  have vanish : ∀ i, T i = 0 := by
    intro i
    let G : ZMod q → HField := fun z => U (i + z * d)
    have shift : ∑ z : ZMod q, G (z - 1) = ∑ z, G z :=
      Equiv.sum_comp (Equiv.subRight 1) G
    have difference : ∑ z : ZMod q, (U (i + z * d) - U (i + z * d - d)) = 0 := by
      rw [sum_sub_distrib]
      have eqs : ∑ z : ZMod q, U (i + z * d - d) = ∑ z, G (z - 1) := by
        apply sum_congr rfl
        intro z _
        dsimp only [G]
        congr 1
        ring
      rw [eqs, shift, sub_self]
    have constant : ∀ z : ZMod q, T (i + z * d) = T i := by
      intro z
      have p := (perT.nat_mul z.val) i
      simpa only [nsmul_eq_mul, ZMod.natCast_zmod_val] using p
    have eq := sum_eq_zero (s := univ) (f := fun z : ZMod q =>
      A * (U (i + z * d) - U (i + z * d - d)) + T (i + z * d))
      (fun z _ => row (i + z * d))
    simp only [sum_add_distrib, ← mul_sum, difference, mul_zero, zero_add, constant,
      sum_const, card_univ, ZMod.card, nsmul_eq_mul] at eq
    exact (mul_eq_zero.mp eq).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne q))
  constructor
  · funext i
    exact vanish i
  · intro i
    have e := row (i + d)
    rw [vanish, add_zero, show i + d - d = i by ring] at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left A0)

/-- A genuine nonzero interior leading score automatically has its opposite nonzero score;
the two sites are the actual skew pair, not independent hypotheses. -/
theorem grid_leading_interior_mate (H : ArrayFacts N m n (ent h.xM) X Y)
    {a s y : ℕ} (y0 : 0 < y) (ya : y < a) (active : score X a s 0 y ≠ 0) :
    score X a s 0 (a - y) ≠ 0 := by
  have skew := score_skew H (s := s) (j := 0) y0 (by simpa using ya)
  simp only [add_zero] at skew
  rw [skew]
  exact neg_ne_zero.mpr active

omit [NeZero L] in
/-- Construct a full leading-orbit row from actual physical joint tests.  The remainder is
the sum of the higher earlier incidences, the terminal increment, the genuine joint
increment and the completed grid charge.  Its invariance follows from the individual
preterminal-table shifts and the actual current and `W` shifts; it is not a renamed
grid-charge-zero premise. -/
theorem grid_joint_leading_orbit_from_arrays (H : ArrayFacts N m n (ent h.xM) X Y)
    {a R s γ v y u : ℕ} (s0 : 0 < s) (γs : γ < s) (am : a * s = m)
    (aR : a < R) (ya : y < a) (cost : u ∈ Ioc γ v)
    (joint_total : n + (v - u) = R * s)
    (grid : ∀ r r', r + r' ≤ R * s + γ → X r r' ≠ 0 → s ∣ r ∧ s ∣ r')
    (yN : y * s ≤ N) (f : ℕ → ZMod s → HField) (fzero : f (v - u) 0 = 0)
    (V : ℕ → ZMod L → HField) (P W : ZMod L → HField) (x : ZMod s)
    (b c : ZMod L → ℕ)
    (splits : ∀ i, GridJointPhysical X Y N n a R s γ v y u (b i) (c i) f V P W i)
    (residue : ∀ i, (b i : ZMod s) = x)
    (perV : ∀ l ∈ Ico (a + 1) R, y < l →
      Function.Periodic (V (R - l)) ((a : ZMod L) - y))
    (perP : Function.Periodic P ((a : ZMod L) - y))
    (perW : Function.Periodic W ((a : ZMod L) - y)) :
    ∃ T : ZMod L → HField,
      Function.Periodic T ((a : ZMod L) - y) ∧
        ∀ i, score X a s 0 y *
          (V (R - a) i - V (R - a) (i - ((a : ZMod L) - y))) + T i = 0 := by
  let d : ZMod L := (a : ZMod L) - y
  let T : ZMod L → HField := fun i =>
    gridEarlier X V (a + 1) R s y i +
      X (y * s) ((R - y) * s) * (P i - P (i - (R - y : ℕ))) +
      Y (y * s) ((R - y) * s) * (W i - W (i - (R - y : ℕ))) +
      cycleCharge (postCoeff X R s) f γ v (y * s) x
  have tail := gridEarlier_period X V (a + 1) R s y d perV
  refine ⟨T, ?_, ?_⟩
  · intro i
    dsimp only [T]
    have shift : i + d - (R - y : ℕ) = (i - (R - y : ℕ)) + d := by ring
    rw [tail i, perP i, shift, perP, perW i, perW]
  · intro i
    have h := splits i
    have row := grid_physical_older_with_joint H s0 γs am (by omega) (by omega) cost
      h.total joint_total grid h.pb h.pc yN h.bN h.cN h.bd h.cd f fzero h.first h.second
      h.other_b h.other_c h.paid_b h.paid_c V P W i h.reads h.lead h.wread
    have pair : ∀ w ∈ Ioc γ v,
        cycleY Y n (v - w) (b i : ℤ) - f (v - w) ((b i : ℤ) : ZMod s) =
          cycleY Y n (v - w) ((b i : ℤ) + (y * s : ℕ) - R * s - w) -
            f (v - w) (((b i : ℤ) : ZMod s) + (y * s : ℕ) - w) := by
      simpa only [Int.cast_natCast] using h.grid_pair
    have ce := grid_charge_of_paired_reads (X := X) f (b i : ℤ) pair
    simp only [Int.cast_natCast] at ce
    rw [residue i] at ce
    rw [ce, gridEarlier_split_leading X V aR ya] at row
    have sc : score X a s 0 y = X (y * s) ((a - y) * s) := by
      simp [score, ya]
    rw [sc]
    dsimp only [T]
    linear_combination row

/-- The paper's leading-site generation applied to the orbit calculation: if each active
leading site at or above `q` supplies a full physical row whose remainder is invariant under
its own leading shift, then the terminal-age `q`-cycle has period `P`.  The actual
`LinkedLists.generate` field supplies the generation; `rows` must still be produced from the
physical sites and the earlier individual shifts. -/
theorem grid_leading_P_of_orbits {a q P Rpre W : ℕ} {H B l₀ : ℤ}
    {A : ℕ → ℕ → HField} {V : ℕ → ℤ → HField} [NeZero q]
    (linked : LinkedLists a q P Rpre W H B l₀ A V) (U : ZMod q → HField)
    (rows : ∀ y, q ≤ y → A 0 y ≠ 0 →
      ∃ T : ZMod q → HField, Function.Periodic T ((a : ZMod q) - y) ∧
        ∀ i, A 0 y * (U i - U (i - ((a : ZMod q) - y))) + T i = 0) :
    Function.Periodic U (P : ZMod q) := by
  let F : ℤ → HField := fun i => U i
  have fq : Function.Periodic F (q : ℤ) := by
    intro i
    simp [F]
  have shifts : ∀ y, q ≤ y → A 0 y ≠ 0 → Function.Periodic F ((a : ℤ) - y) := by
    intro y qy active
    obtain ⟨T, perT, row⟩ := rows y qy active
    have perU := (grid_leading_orbit_step U T (A 0 y) ((a : ZMod q) - y) active perT row).2
    intro i
    change U ((i + ((a : ℤ) - y) : ℤ) : ZMod q) = U (i : ZMod q)
    simpa only [Int.cast_add, Int.cast_sub, Int.cast_natCast] using perU (i : ZMod q)
  have fp := linked.generate F fq shifts
  intro i
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective i
  have e := fp z
  simpa only [F, Int.cast_add, Int.cast_natCast] using e

/-- Interior-pair version of the leading-orbit argument.  Only sites `y>q` need full physical
cycles; the missing `y=q` shift follows by adding the shifts of the interior skew pair.
This is the route used before the punctured `q`-site is tested. -/
theorem grid_leading_P_of_interior_orbits {a q P Rpre W : ℕ} {H B l₀ : ℤ}
    {A : ℕ → ℕ → HField} {V : ℕ → ℤ → HField} [NeZero q]
    (linked : LinkedLists a q P Rpre W H B l₀ A V) (U : ZMod q → HField)
    (y₀ : ℕ) (y0a : y₀ ≤ a) (qy0 : q < y₀) (qmate : q < a - y₀)
    (active : A 0 y₀ ≠ 0) (active_mate : A 0 (a - y₀) ≠ 0)
    (rows : ∀ y, q < y → A 0 y ≠ 0 →
      ∃ T : ZMod q → HField, Function.Periodic T ((a : ZMod q) - y) ∧
        ∀ i, A 0 y * (U i - U (i - ((a : ZMod q) - y))) + T i = 0) :
    Function.Periodic U (P : ZMod q) := by
  obtain ⟨T₁, t₁, r₁⟩ := rows y₀ qy0 active
  obtain ⟨T₂, t₂, r₂⟩ := rows (a - y₀) qmate active_mate
  have p₁ := (grid_leading_orbit_step U T₁ (A 0 y₀) ((a : ZMod q) - y₀) active t₁ r₁).2
  have p₂ := (grid_leading_orbit_step U T₂ (A 0 (a - y₀))
    ((a : ZMod q) - (a - y₀ : ℕ)) active_mate t₂ r₂).2
  have pa := p₁.add_period p₂
  have sum : ((a : ZMod q) - y₀) + ((a : ZMod q) - (a - y₀ : ℕ)) = a := by
    rw [Nat.cast_sub y0a]
    ring
  rw [sum] at pa
  have pq : Function.Periodic U ((a : ZMod q) - q) := by simpa using pa
  let F : ℤ → HField := fun i => U i
  have fq : Function.Periodic F (q : ℤ) := by intro i; simp [F]
  have shifts : ∀ y, q ≤ y → A 0 y ≠ 0 → Function.Periodic F ((a : ℤ) - y) := by
    intro y qy ay
    have py : Function.Periodic U ((a : ZMod q) - y) := by
      rcases eq_or_lt_of_le qy with eq | lt
      · subst y
        exact pq
      · obtain ⟨T, pt, row⟩ := rows y lt ay
        exact (grid_leading_orbit_step U T (A 0 y) ((a : ZMod q) - y) ay pt row).2
    intro i
    change U ((i + ((a : ℤ) - y) : ℤ) : ZMod q) = U (i : ZMod q)
    simpa only [Int.cast_add, Int.cast_sub, Int.cast_natCast] using py (i : ZMod q)
  have fp := linked.generate F fq shifts
  intro i
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective i
  simpa only [F, Int.cast_add, Int.cast_natCast] using fp z

/-- A preterminal table completed on the `q`-cycle retains its original period `P`. -/
theorem gridTableCompletion_period_P (Y : ℕ → ℕ → HField) (n v s τ : ℕ)
    (H : ℤ) (P q j : ℕ) [NeZero q] (Pq : P ∣ q) :
    Function.Periodic (gridTableCompletion Y n v s τ H P q j) (P : ZMod q) := by
  intro z
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective z
  have cast : (i : ZMod q) + P = ((i + P : ℤ) : ZMod q) := by simp
  rw [cast, gridTableCompletion_read _ _ _ _ _ _ _ _ _ Pq,
    gridTableCompletion_read _ _ _ _ _ _ _ _ _ Pq]
  exact tableExt_periodic _ H P j i

/-- Every preterminal completed table has each nonzero leading-score shift, by the individual
product conclusion of the actual linked equations. -/
theorem gridTableCompletion_leading_period {a q P Rpre W : ℕ} {H B l₀ : ℤ}
    {A : ℕ → ℕ → HField} {Y : ℕ → ℕ → HField} {n v s τ : ℕ} [NeZero q]
    (linked : LinkedLists a q P Rpre W H B l₀ A (table Y n v s τ))
    {j y : ℕ} (jW : j ≤ W) (active : A 0 y ≠ 0) :
    Function.Periodic (gridTableCompletion Y n v s τ H P q j) ((a : ZMod q) - y) := by
  have per : Function.Periodic (tableExt (table Y n v s τ) H P j) ((a : ℤ) - y) := by
    intro i
    have e := (linked_lists linked j jW).2 0 (by omega) y (i + ((a : ℤ) - y))
    simp only [Nat.sub_zero, Nat.cast_zero, sub_zero] at e
    have back : i + ((a : ℤ) - y) + y - a = i := by ring
    rw [back] at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left active)
  intro z
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective z
  have cast : (i : ZMod q) + ((a : ZMod q) - y) = ((i + ((a : ℤ) - y) : ℤ) : ZMod q) := by simp
  rw [cast, gridTableCompletion_read _ _ _ _ _ _ _ _ _ linked.P_dvd,
    gridTableCompletion_read _ _ _ _ _ _ _ _ _ linked.P_dvd]
  exact per i

/-- Assemble the anchor's terminal-age `q`-cycle with the genuine `P`-periodic
preterminal extensions. -/
noncomputable def gridAssembledTables (Y : ℕ → ℕ → HField) (n v s τ : ℕ) (H : ℤ)
    (P q terminal : ℕ) (U : ZMod q → HField) (j : ℕ) : ZMod q → HField :=
  if j = terminal then U else gridTableCompletion Y n v s τ H P q j

/-- Derive a full `y>q` leading-orbit equation and its invariant remainder from the actual
arrays, individual preterminal linked shifts, gridded leading sites and the true `L₀`-step
of `W`.  The physical test reads and paid private charges remain explicit in `splits`. -/
theorem grid_joint_leading_orbit_from_linked (H : ArrayFacts N m n (ent h.xM) X Y)
    {a q P R W s γ v τ u L₀ y : ℕ} {l₀ : ℤ}
    [NeZero q]
    (linked : LinkedLists a q P (R - 1) W 1 ((R - 1 : ℕ) : ℤ)
      l₀ (score X a s) (table Y n v s τ))
    (s0 : 0 < s) (γs : γ < s) (am : a * s = m) (aR : a < R)
    (ya : y < a) (active : score X a s 0 y ≠ 0) (cost : u ∈ Ioc γ v)
    (joint_total : n + (v - u) = R * s)
    (grid : ∀ r r', r + r' ≤ R * s + γ → X r r' ≠ 0 → s ∣ r ∧ s ∣ r')
    (yN : y * s ≤ N) (f : ℕ → ZMod s → HField) (fzero : f (v - u) 0 = 0)
    (LP : L₀ ∣ P) (Pa : P ∣ a) (Py : P ∣ y)
    (U Wcycle : ZMod q → HField) (Wperiod : Function.Periodic Wcycle (L₀ : ZMod q))
    (x : ZMod s) (b c : ZMod q → ℕ)
    (splits : ∀ i, GridJointPhysical X Y N n a R s γ v y u (b i) (c i) f
      (gridAssembledTables Y n v s τ 1 P q (R - a) U)
      (gridTableCompletion Y n v s τ 1 P q 0) Wcycle i)
    (residue : ∀ i, (b i : ZMod s) = x) :
    ∃ T : ZMod q → HField, Function.Periodic T ((a : ZMod q) - y) ∧
      ∀ i, score X a s 0 y * (U i - U (i - ((a : ZMod q) - y))) + T i = 0 := by
  let V := gridAssembledTables Y n v s τ 1 P q (R - a) U
  let T := gridTableCompletion Y n v s τ 1 P q 0
  have tail : ∀ l ∈ Ico (a + 1) R, y < l →
      Function.Periodic (V (R - l)) ((a : ZMod q) - y) := by
    intro l hl _
    have lr := mem_Ico.mp hl
    have jW : R - l ≤ W := by have := linked.total; omega
    have ne : R - l ≠ R - a := by omega
    dsimp only [V, gridAssembledTables]
    rw [ite_eq_right ne]
    exact gridTableCompletion_leading_period linked jW active
  have tp : Function.Periodic T ((a : ZMod q) - y) :=
    gridTableCompletion_leading_period linked (by omega : 0 ≤ W) active
  have wdiv : L₀ ∣ a - y := Nat.dvd_sub (LP.trans Pa) (LP.trans Py)
  obtain ⟨k, hk⟩ := wdiv
  have wp : Function.Periodic Wcycle ((a : ZMod q) - y) := by
    have p := Wperiod.nat_mul k
    have cast : ((a : ZMod q) - y) = k • (L₀ : ZMod q) := by
      rw [← Nat.cast_sub ya.le, hk]
      simp only [Nat.cast_mul, nsmul_eq_mul, mul_comm]
    rw [cast]
    simpa only [nsmul_eq_mul] using p
  have r := grid_joint_leading_orbit_from_arrays H s0 γs am aR ya cost joint_total grid
    yN f fzero V T Wcycle x b c splits residue tail tp wp
  have : V (R - a) = U := by simp [V, gridAssembledTables]
  simpa only [this] using r

/-- The `p/s=P`, `Q/s=q`, `L∣P∣q` layout produces the nonzero common step `P` needed to
restore the `R mod q` puncture when `P<q`.  The anchor table gets its `P`-step from the leading
orbit equations and `LinkedLists.generate`; all other tables retain their fitted `P`-step,
and the true `W` table gets it from its previously established `L`-step. -/
theorem grid_layout_common_period {a q P Rpre W s τ n v terminal L₀ : ℕ} {H B l₀ : ℤ}
    {A : ℕ → ℕ → HField} {Y : ℕ → ℕ → HField} [NeZero q]
    (linked : LinkedLists a q P Rpre W H B l₀ A (table Y n v s τ))
    (Plt : P < q) (LP : L₀ ∣ P)
    (U Wcycle : ZMod q → HField)
    (rows : ∀ y, q ≤ y → A 0 y ≠ 0 →
      ∃ T : ZMod q → HField, Function.Periodic T ((a : ZMod q) - y) ∧
        ∀ i, A 0 y * (U i - U (i - ((a : ZMod q) - y))) + T i = 0)
    (Wperiod : Function.Periodic Wcycle (L₀ : ZMod q)) :
    (P : ZMod q) ≠ 0 ∧
      (∀ j, Function.Periodic (gridAssembledTables Y n v s τ H P q terminal U j) (P : ZMod q)) ∧
      Function.Periodic (gridTableCompletion Y n v s τ H P q 0) (P : ZMod q) ∧
      Function.Periodic Wcycle (P : ZMod q) := by
  have P0 := linked.P_pos
  have nonzero : (P : ZMod q) ≠ 0 := by
    intro z
    exact (Nat.not_dvd_of_pos_of_lt P0 Plt) ((ZMod.natCast_eq_zero_iff P q).1 z)
  have Up := grid_leading_P_of_orbits linked U rows
  have Wp : Function.Periodic Wcycle (P : ZMod q) := by
    obtain ⟨k, hk⟩ := LP
    have h := Wperiod.nat_mul k
    simpa only [hk, Nat.cast_mul, nsmul_eq_mul, mul_comm] using h
  refine ⟨nonzero, ?_, gridTableCompletion_period_P Y n v s τ H P q 0 linked.P_dvd, Wp⟩
  intro j
  unfold gridAssembledTables
  split_ifs
  · exact Up
  · exact gridTableCompletion_period_P Y n v s τ H P q j linked.P_dvd

/-- A genuine way to close the puncture: if one nonzero shift preserves all three cyclic
tables, an actual off-puncture row transports to the omitted class, and the full mean forces
the charge to zero.  This includes the joint increment; it does not assume its coefficient
or its values vanish. -/
theorem grid_joint_puncture_zero_of_period (P Z W : ZMod L → HField)
    (A B lam : HField) (d hole t : ZMod L) (t0 : t ≠ 0)
    (pP : Function.Periodic P t) (pZ : Function.Periodic Z t)
    (pW : Function.Periodic W t)
    (meanZ : ∑ i, Z i = 0)
    (row : ∀ i, i ≠ hole →
      Z i + A * (P i - P (i - d)) + B * (W i - W (i - d)) + lam = 0) :
    lam = 0 := by
  apply grid_joint_full_mean P Z (fun i => W i - W (i - d)) A B lam d
  · exact meanZ
  · exact grid_difference_sum W d
  · intro i
    by_cases ih : i = hole
    swap
    · exact row i ih
    subst i
    have hne : hole - t ≠ hole := by
      intro eq
      apply t0
      linear_combination -eq
    have e := row (hole - t) hne
    have z : Z (hole - t) = Z hole := by
      have h := pZ (hole - t)
      simpa using h.symm
    have p : P (hole - t) = P hole := by
      have h := pP (hole - t)
      simpa using h.symm
    have pd : P (hole - t - d) = P (hole - d) := by
      have h := pP (hole - t - d)
      have : hole - t - d + t = hole - d := by ring
      rw [this] at h
      exact h.symm
    have w : W (hole - t) = W hole := by
      have h := pW (hole - t)
      simpa using h.symm
    have wd : W (hole - t - d) = W (hole - d) := by
      have h := pW (hole - t - d)
      have : hole - t - d + t = hole - d := by ring
      rw [this] at h
      exact h.symm
    rwa [z, p, pd, w, wd] at e

/-- An actual punctured joint row closes when a nonzero common physical cycle step has been
proved for the earlier sum, current table, and true `W` table.  The completed private charges
and paired post reads are the explicit `GridJointPhysical` inputs, not consequences of this
puncture argument. -/
theorem grid_physical_joint_puncture_zero (H : ArrayFacts N m n (ent h.xM) X Y)
    {a R s γ v y u : ℕ} (s0 : 0 < s) (γs : γ < s) (am : a * s = m)
    (aR : a ≤ R) (yR : y < R) (cost : u ∈ Ioc γ v)
    (joint_total : n + (v - u) = R * s)
    (grid : ∀ r r', r + r' ≤ R * s + γ → X r r' ≠ 0 → s ∣ r ∧ s ∣ r')
    (yN : y * s ≤ N) (f : ℕ → ZMod s → HField) (fzero : f (v - u) 0 = 0)
    (V : ℕ → ZMod L → HField) (P W : ZMod L → HField) (x : ZMod s)
    (b c : ZMod L → ℕ) (hole t : ZMod L) (t0 : t ≠ 0)
    (pP : Function.Periodic P t) (pZ : Function.Periodic (gridEarlier X V a R s y) t)
    (pW : Function.Periodic W t)
    (splits : ∀ i, i ≠ hole →
      GridJointPhysical X Y N n a R s γ v y u (b i) (c i) f V P W i)
    (residue : ∀ i, i ≠ hole → (b i : ZMod s) = x) :
    cycleCharge (postCoeff X R s) f γ v (y * s) x = 0 := by
  apply grid_joint_puncture_zero_of_period P (gridEarlier X V a R s y) W
    (X (y * s) ((R - y) * s)) (Y (y * s) ((R - y) * s))
    _ (R - y : ℕ) hole t t0 pP pZ pW (gridEarlier_sum X V a R s y)
  intro i hi
  have h := splits i hi
  have row := grid_physical_older_with_joint H s0 γs am aR yR cost h.total joint_total grid
    h.pb h.pc yN h.bN h.cN h.bd h.cd f fzero h.first h.second h.other_b h.other_c
    h.paid_b h.paid_c V P W i h.reads h.lead h.wread
  have pair : ∀ w ∈ Ioc γ v,
      cycleY Y n (v - w) (b i : ℤ) - f (v - w) ((b i : ℤ) : ZMod s) =
        cycleY Y n (v - w) ((b i : ℤ) + (y * s : ℕ) - R * s - w) -
          f (v - w) (((b i : ℤ) : ZMod s) + (y * s : ℕ) - w) := by
    simpa only [Int.cast_natCast] using h.grid_pair
  have ce := grid_charge_of_paired_reads (X := X) f (b i : ℤ) pair
  simp only [Int.cast_natCast] at ce
  rw [residue i hi] at ce
  rwa [ce] at row

/-- In particular a common smaller positive cycle step `h<L` closes the real punctured
joint row.  Its period for the earlier sum is derived from the individual earlier tables. -/
theorem grid_physical_joint_puncture_zero_small_period (H : ArrayFacts N m n (ent h.xM) X Y)
    {a R s γ v y u : ℕ} (s0 : 0 < s) (γs : γ < s) (am : a * s = m)
    (aR : a ≤ R) (yR : y < R) (cost : u ∈ Ioc γ v)
    (joint_total : n + (v - u) = R * s)
    (grid : ∀ r r', r + r' ≤ R * s + γ → X r r' ≠ 0 → s ∣ r ∧ s ∣ r')
    (yN : y * s ≤ N) (f : ℕ → ZMod s → HField) (fzero : f (v - u) 0 = 0)
    (V : ℕ → ZMod L → HField) (P W : ZMod L → HField) (x : ZMod s)
    (b c : ZMod L → ℕ) (hole : ZMod L) (hstep : ℕ) (h0 : 0 < hstep) (hL : hstep < L)
    (pP : Function.Periodic P (hstep : ZMod L))
    (pV : ∀ l ∈ Ico a R, y < l → Function.Periodic (V (R - l)) (hstep : ZMod L))
    (pW : Function.Periodic W (hstep : ZMod L))
    (splits : ∀ i, i ≠ hole →
      GridJointPhysical X Y N n a R s γ v y u (b i) (c i) f V P W i)
    (residue : ∀ i, i ≠ hole → (b i : ZMod s) = x) :
    cycleCharge (postCoeff X R s) f γ v (y * s) x = 0 := by
  have nonzero : (hstep : ZMod L) ≠ 0 := by
    intro z
    have div := (ZMod.natCast_eq_zero_iff hstep L).1 z
    exact (Nat.not_dvd_of_pos_of_lt h0 hL) div
  exact grid_physical_joint_puncture_zero H s0 γs am aR yR cost joint_total grid yN f fzero
    V P W x b c hole hstep nonzero pP (gridEarlier_period X V a R s y hstep pV) pW splits residue

set_option maxHeartbeats 600000 in
/-- In the paper's `L₀ ∣ P ∣ q` layout with `P < q`, the leading-orbit equations and the
true `L₀`-step of `W` supply the common period that eliminates the physical `R mod q`
puncture, including a genuine joint term.  The individual `GridJointPhysical` inputs remain
the exact requirements for reading and paying each actual private test. -/
theorem grid_physical_joint_puncture_of_layout (H : ArrayFacts N m n (ent h.xM) X Y)
    {a q P R W s γ v τ u L₀ : ℕ} {l₀ : ℤ} {A : ℕ → ℕ → HField}
    [NeZero q]
    (linked : LinkedLists a q P (R - 1) W 1 ((R - 1 : ℕ) : ℤ) l₀ A (table Y n v s τ))
    (s0 : 0 < s) (γs : γ < s) (am : a * s = m)
    (qa : q < a) (aR : a < R) (cost : u ∈ Ioc γ v)
    (joint_total : n + (v - u) = R * s)
    (grid : ∀ r r', r + r' ≤ R * s + γ → X r r' ≠ 0 → s ∣ r ∧ s ∣ r')
    (qN : q * s ≤ N) (f : ℕ → ZMod s → HField) (fzero : f (v - u) 0 = 0)
    (Plt : P < q) (LP : L₀ ∣ P) (U Wcycle : ZMod q → HField)
    (rows : ∀ y, q ≤ y → A 0 y ≠ 0 →
      ∃ T : ZMod q → HField, Function.Periodic T ((a : ZMod q) - y) ∧
        ∀ i, A 0 y * (U i - U (i - ((a : ZMod q) - y))) + T i = 0)
    (Wperiod : Function.Periodic Wcycle (L₀ : ZMod q))
    (b c : ZMod q → ℕ)
    (splits : ∀ i, i ≠ (R : ZMod q) →
      GridJointPhysical X Y N n a R s γ v q u (b i) (c i) f
        (gridAssembledTables Y n v s τ 1 P q (R - a) U)
        (gridTableCompletion Y n v s τ 1 P q 0) Wcycle i)
    (residue : ∀ i, i ≠ (R : ZMod q) → (b i : ZMod s) = τ) :
    cycleCharge (postCoeff X R s) f γ v (q * s) τ = 0 := by
  have periods := grid_layout_common_period linked (terminal := R - a) Plt LP U Wcycle rows Wperiod
  let V := gridAssembledTables Y n v s τ 1 P q (R - a) U
  let T := gridTableCompletion Y n v s τ 1 P q 0
  have vp : ∀ l ∈ Ico a R, q < l → Function.Periodic (V (R - l)) (P : ZMod q) := by
    intro l _ _
    exact periods.2.1 (R - l)
  have zp : Function.Periodic (gridEarlier X V a R s q) (P : ZMod q) :=
    gridEarlier_period X V a R s q P vp
  exact grid_physical_joint_puncture_zero (L := q) H s0 γs am (by omega) (by omega) cost joint_total
    grid qN f fzero V T Wcycle τ b c R P periods.1 periods.2.2.1 zp periods.2.2.2 splits residue

/-- The actual interior-pair `P<q` case at the `R mod q` puncture.  Only the full physical
leading rows at sites `y>q` are used; the punctured `q`-site is not assumed among them.
Earlier-table periods come from `P∣q` and the `W` period from `L₀∣P`. -/
theorem grid_physical_joint_puncture_of_interior_layout (H : ArrayFacts N m n (ent h.xM) X Y)
    {a q P R W s γ v τ u L₀ : ℕ} {l₀ : ℤ} {A : ℕ → ℕ → HField}
    [NeZero q]
    (linked : LinkedLists a q P (R - 1) W 1 ((R - 1 : ℕ) : ℤ) l₀ A (table Y n v s τ))
    (s0 : 0 < s) (γs : γ < s) (am : a * s = m)
    (qa : q < a) (aR : a < R) (cost : u ∈ Ioc γ v)
    (joint_total : n + (v - u) = R * s)
    (grid : ∀ r r', r + r' ≤ R * s + γ → X r r' ≠ 0 → s ∣ r ∧ s ∣ r')
    (qN : q * s ≤ N) (f : ℕ → ZMod s → HField) (fzero : f (v - u) 0 = 0)
    (Plt : P < q) (LP : L₀ ∣ P) (U Wcycle : ZMod q → HField)
    (y₀ : ℕ) (y0a : y₀ ≤ a) (qy0 : q < y₀) (qmate : q < a - y₀)
    (active : A 0 y₀ ≠ 0) (active_mate : A 0 (a - y₀) ≠ 0)
    (rows : ∀ y, q < y → A 0 y ≠ 0 →
      ∃ T : ZMod q → HField, Function.Periodic T ((a : ZMod q) - y) ∧
        ∀ i, A 0 y * (U i - U (i - ((a : ZMod q) - y))) + T i = 0)
    (Wperiod : Function.Periodic Wcycle (L₀ : ZMod q))
    (b c : ZMod q → ℕ)
    (splits : ∀ i, i ≠ (R : ZMod q) →
      GridJointPhysical X Y N n a R s γ v q u (b i) (c i) f
        (gridAssembledTables Y n v s τ 1 P q (R - a) U)
        (gridTableCompletion Y n v s τ 1 P q 0) Wcycle i)
    (residue : ∀ i, i ≠ (R : ZMod q) → (b i : ZMod s) = τ) :
    cycleCharge (postCoeff X R s) f γ v (q * s) τ = 0 := by
  have Up := grid_leading_P_of_interior_orbits linked U y₀ y0a qy0 qmate active active_mate rows
  have nonzero : (P : ZMod q) ≠ 0 := by
    intro z
    exact (Nat.not_dvd_of_pos_of_lt linked.P_pos Plt) ((ZMod.natCast_eq_zero_iff P q).1 z)
  have Wp : Function.Periodic Wcycle (P : ZMod q) := by
    obtain ⟨k, hk⟩ := LP
    have h := Wperiod.nat_mul k
    simpa only [hk, Nat.cast_mul, nsmul_eq_mul, mul_comm] using h
  let V := gridAssembledTables Y n v s τ 1 P q (R - a) U
  let T := gridTableCompletion Y n v s τ 1 P q 0
  have vp : ∀ j, Function.Periodic (V j) (P : ZMod q) := by
    intro j
    dsimp only [V, gridAssembledTables]
    split_ifs
    · exact Up
    · exact gridTableCompletion_period_P Y n v s τ 1 P q j linked.P_dvd
  have zp : Function.Periodic (gridEarlier X V a R s q) (P : ZMod q) :=
    gridEarlier_period X V a R s q P (fun l _ _ => vp (R - l))
  have tp : Function.Periodic T (P : ZMod q) :=
    gridTableCompletion_period_P Y n v s τ 1 P q 0 linked.P_dvd
  exact grid_physical_joint_puncture_zero (L := q) H s0 γs am (by omega) (by omega) cost joint_total
    grid qN f fzero V T Wcycle τ b c R P nonzero tp zp Wp splits residue

/-- Interior-pair puncture closure with the leading orbit rows derived from the normalized
arrays and preterminal linked equations.  The remaining `leading_tests` and `puncture_tests`
are individual physical reads and paid-private-charge inputs, not row or charge conclusions. -/
theorem grid_joint_puncture_interior_from_arrays (H : ArrayFacts N m n (ent h.xM) X Y)
    {a q P R W s γ v τ u L₀ : ℕ} {l₀ : ℤ} [NeZero q]
    (linked : LinkedLists a q P (R - 1) W 1 ((R - 1 : ℕ) : ℤ)
      l₀ (score X a s) (table Y n v s τ))
    (s0 : 0 < s) (γs : γ < s) (am : a * s = m) (aR : a < R)
    (cost : u ∈ Ioc γ v) (joint_total : n + (v - u) = R * s)
    (grid : ∀ r r', r + r' ≤ R * s + γ → X r r' ≠ 0 → s ∣ r ∧ s ∣ r')
    (RN : R * s ≤ N) (f : ℕ → ZMod s → HField) (fzero : f (v - u) 0 = 0)
    (Plt : P < q) (LP : L₀ ∣ P) (Pa : P ∣ a)
    (leading_support : ∀ y, score X a s 0 y ≠ 0 → P ∣ y)
    (U Wcycle : ZMod q → HField) (Wperiod : Function.Periodic Wcycle (L₀ : ZMod q))
    (y₀ : ℕ) (qy0 : q < y₀) (qmate : q < a - y₀) (active : score X a s 0 y₀ ≠ 0)
    (leading_tests : ∀ y, q < y → score X a s 0 y ≠ 0 →
      ∃ (b c : ZMod q → ℕ) (x : ZMod s),
        (∀ i, GridJointPhysical X Y N n a R s γ v y u (b i) (c i) f
          (gridAssembledTables Y n v s τ 1 P q (R - a) U)
          (gridTableCompletion Y n v s τ 1 P q 0) Wcycle i) ∧
        (∀ i, (b i : ZMod s) = x))
    (b c : ZMod q → ℕ)
    (puncture_tests : ∀ i, i ≠ (R : ZMod q) →
      GridJointPhysical X Y N n a R s γ v q u (b i) (c i) f
        (gridAssembledTables Y n v s τ 1 P q (R - a) U)
        (gridTableCompletion Y n v s τ 1 P q 0) Wcycle i)
    (residue : ∀ i, i ≠ (R : ZMod q) → (b i : ZMod s) = τ) :
    cycleCharge (postCoeff X R s) f γ v (q * s) τ = 0 := by
  have y0a : y₀ < a := by
    by_contra h
    exact active (by simp [score, Nat.not_lt.mp h])
  have mate := grid_leading_interior_mate H (by omega : 0 < y₀) y0a active
  have rows : ∀ y, q < y → score X a s 0 y ≠ 0 →
      ∃ T : ZMod q → HField, Function.Periodic T ((a : ZMod q) - y) ∧
        ∀ i, score X a s 0 y * (U i - U (i - ((a : ZMod q) - y))) + T i = 0 := by
    intro y qy ay
    have ya : y < a := by
      by_contra h
      exact ay (by simp [score, Nat.not_lt.mp h])
    have yN : y * s ≤ N := by
      have h := Nat.mul_le_mul_right s (show y ≤ R by omega)
      omega
    obtain ⟨byy, cyy, x, tests, res⟩ := leading_tests y qy ay
    exact grid_joint_leading_orbit_from_linked H linked s0 γs am aR ya ay cost joint_total grid
      yN f fzero LP Pa (leading_support y ay) U Wcycle Wperiod x byy cyy tests res
  have qN : q * s ≤ N := by
    have h := Nat.mul_le_mul_right s (show q ≤ R by omega)
    omega
  exact grid_physical_joint_puncture_of_interior_layout H linked s0 γs am (by omega) aR cost
    joint_total grid qN f fzero Plt LP U Wcycle y₀ y0a.le qy0 qmate active mate rows
    Wperiod b c puncture_tests residue

/-- A high protected short row has zero grid-leg charge by its full `L₀`-mean, with the
genuine joint `W` term retained.  The current `L₀`-cycle comes from the actual preterminal
gcd; `C` is a fitted cycle agreeing with the true `W` entries on the entire physical interval.
This does not require an interior leading pair or `P<q`. -/
theorem grid_high_joint_charge_from_fitted_W (H : ArrayFacts N m n (ent h.xM) X Y)
    {a q P R W s γ e v τ σ y u L₀ : ℕ} {l₀ : ℤ}
    [NeZero L₀] [NeZero s]
    (linked : LinkedLists a q P (R - 1) W 1 ((R - 1 : ℕ) : ℤ)
      l₀ (score X a s) (table Y n v s τ))
    (S : Finset ℕ) (sites : ∀ z ∈ S, ∃ j ≤ W, score X a s j (a + j - z) ≠ 0)
    (Ldef : L₀ = (S.gcd id).gcd P)
    (s0 : 0 < s) (γs : γ < s) (am : a * s = m) (aR : a ≤ R)
    (NR : N = R * s + γ) (nN : n + e = N)
    (τ0 : 0 < τ) (τs : τ < s) (σ0 : 0 < σ) (σs : σ < s)
    (split : n + v = R * s + τ + σ) (Ly : L₀ < y) (yR : y < R)
    (cost : u ∈ Ioc γ v) (joint_total : n + (v - u) = R * s)
    (grid : ∀ r r', r + r' ≤ R * s + γ → X r r' ≠ 0 → s ∣ r ∧ s ∣ r')
    (lower : ∀ l < R, y ≤ l → X (y * s) ((l - y) * s) = 0)
    (f : ℕ → ZMod s → HField) (fzero : f (v - u) 0 = 0)
    (nonjoint : ∀ j < v, ∀ z : ℤ, min 0 ((j : ℤ) - e) ≤ z →
      z ≤ max (N : ℤ) (n + j) →
      ((z : ZMod s) ≠ 0 ∨ n + j ≠ R * s) → cycleY Y n j z = f j z)
    (paid : ∀ i, R - y + 1 ≤ i → i ≤ R - 1 →
      let b := i * s + τ
      let c := (R + (R - y) - i) * s + σ
      cycleCharge (postCoeff X R s) f γ v b c = 0 ∧
        cycleCharge (postCoeff X R s) f γ v c (y * s : ℕ) = 0)
    (C : ZMod L₀ → HField)
    (Wread : ∀ i : ℕ, 1 ≤ i → i ≤ R - 1 →
      C i = X (i * s + τ) (R * s + u - (i * s + τ))) :
    cycleCharge (postCoeff X R s) f γ v (y * s) τ = 0 := by
  classical
  let E := tableExt (table Y n v s τ) 1 P 0
  let U := gridPeriodicLift E L₀
  have yN : y * s ≤ N := by
    have h := Nat.mul_le_mul_right s yR.le
    omega
  apply grid_joint_full_mean U (0 : ZMod L₀ → HField)
    (fun z => C z - C (z - (R - y : ℕ)))
    (X (y * s) ((R - y) * s)) (Y (y * s) ((R - y) * s)) _
    (R - y : ℕ)
  · simp
  · exact grid_difference_sum C (R - y : ℕ)
  · intro z
    let i := gridStart L₀ (R - y + 1) z
    have bounds := gridStart_short_bounds (q := L₀) yR.le Ly z
    have st : R - y + 1 ≤ i := bounds.1
    have fi : i ≤ R - 1 := bounds.2.1
    have iz : (i : ZMod L₀) = z := bounds.2.2
    have triple := grid_short_physical_triple (γ := γ) τ0 τs σ0 σs split yR.le st fi
    dsimp only at triple
    obtain ⟨tot, bn, cn, pb, pc, bd, cd, res⟩ := triple
    let b := i * s + τ
    let c := (R + (R - y) - i) * s + σ
    have bnN : b ≤ N := by rw [NR]; exact bn
    have cnN : c ≤ N := by rw [NR]; exact cn
    have jp := grid_private_joint_reads (Y := Y) NR nN tot pb pc yN bnN cnN cost joint_total f nonjoint
    have pay := paid i st fi
    dsimp only at pay
    have row := grid_joint_station_physical H s0 γs am aR yR cost tot joint_total grid
      pb pc yN bnN cnN bd cd lower f fzero jp.1 jp.2.1 jp.2.2.1 jp.2.2.2 pay.1 pay.2
    have ce := grid_regular_paired_reads (X := X) (Y := Y) NR nN tot
      (dvd_mul_left s y) pb pc yN bnN cnN f nonjoint
    rw [res] at ce
    rw [ce] at row
    have ur := grid_current_short_L_reads linked S sites Ldef yR.le st fi
    dsimp only at ur
    rw [iz] at ur
    have k0 : R - y ≤ i := by omega
    let k := i - (R - y)
    have kpos : 1 ≤ k := by dsimp [k]; omega
    have kR : k ≤ R - 1 := by dsimp [k]; omega
    have kcast : (k : ZMod L₀) = z - (R - y : ℕ) := by
      dsimp [k]
      rw [Nat.cast_sub k0, iz]
    have bshift : b - (R - y) * s = k * s + τ := by
      have sum : k + (R - y) = i := by dsimp [k]; omega
      have mult : k * s + (R - y) * s = i * s := by rw [← add_mul, sum]
      dsimp [b]
      omega
    have wi := Wread i (by omega) fi
    have wk := Wread k kpos kR
    rw [iz] at wi
    rw [kcast] at wk
    rw [← wi, bshift, ← wk, ur.1, ur.2] at row
    simp only [Pi.zero_apply, zero_add]
    exact row

/-- A high protected grid-leg charge vanishes in the short-split layout, including `P=q` and
a two-site/no-interior leading list.  The `W` `L₀`-cycle and its true reads are derived from
the actual two high-joint stations and the bottom `hstep` propagation; no `W` periodicity,
fitted `W` value, or zero grid charge is assumed. -/
theorem grid_high_joint_charge_from_stations (H : ArrayFacts N m n (ent h.xM) X Y)
    {a q P R W s γ e v τ σ y u L₀ hstep : ℕ} {l₀ : ℤ}
    [NeZero L₀] [NeZero s]
    (linked : LinkedLists a q P (R - 1) W 1 ((R - 1 : ℕ) : ℤ)
      l₀ (score X a s) (table Y n v s τ))
    (S : Finset ℕ) (sites : ∀ z ∈ S, ∃ j ≤ W, score X a s j (a + j - z) ≠ 0)
    (Ldef : L₀ = (S.gcd id).gcd P)
    (s0 : 0 < s) (γs : γ < s) (am : a * s = m) (aR : a ≤ R)
    (NR : N = R * s + γ) (nN : n + e = N)
    (τ0 : 0 < τ) (τs : τ < s) (σ0 : 0 < σ) (σs : σ < s)
    (split : n + v = R * s + τ + σ) (Ly : L₀ < y) (yR : y < R)
    (h0 : 0 < hstep) (hL : hstep ≤ L₀) (large : 3 * L₀ + 1 ≤ R)
    (_distinct : y ≠ R - hstep ∧ y ≠ R - hstep - L₀)
    (cost : u ∈ Ioc γ v) (joint_total : n + (v - u) = R * s)
    (grid : ∀ r r', r + r' ≤ R * s + γ → X r r' ≠ 0 → s ∣ r ∧ s ∣ r')
    (lower : ∀ l < R, y ≤ l → X (y * s) ((l - y) * s) = 0)
    (f : ℕ → ZMod s → HField) (fzero : f (v - u) 0 = 0)
    (nonjoint : ∀ j < v, ∀ z : ℤ, min 0 ((j : ℤ) - e) ≤ z →
      z ≤ max (N : ℤ) (n + j) →
      ((z : ZMod s) ≠ 0 ∨ n + j ≠ R * s) → cycleY Y n j z = f j z)
    (paid : ∀ i, R - y + 1 ≤ i → i ≤ R - 1 →
      let b := i * s + τ
      let c := (R + (R - y) - i) * s + σ
      cycleCharge (postCoeff X R s) f γ v b c = 0 ∧
        cycleCharge (postCoeff X R s) f γ v c (y * s : ℕ) = 0)
    (joint_one : Y ((R - hstep) * s) (hstep * s) ≠ 0)
    (joint_two : Y ((R - hstep - L₀) * s) ((hstep + L₀) * s) ≠ 0)
    (hstations : ∀ i, 1 ≤ i → i + hstep ≤ R - 1 →
      ∃ c, GridRawStation X Y N n R s γ v (R - hstep) u ((i + hstep) * s + τ) c f)
    (Lstations : ∀ i, 1 + hstep ≤ i → i + L₀ ≤ R - 1 →
      ∃ c₁ c₂, GridRawStation X Y N n R s γ v (R - hstep) u (i * s + τ) c₁ f ∧
        GridRawStation X Y N n R s γ v (R - hstep - L₀) u ((i + L₀) * s + τ) c₂ f) :
    cycleCharge (postCoeff X R s) f γ v (y * s) τ = 0 := by
  have rone : (R - 1) * s + s = R * s := by
    calc (R - 1) * s + s = ((R - 1) + 1) * s := by simp [add_mul]
      _ = R * s := by rw [Nat.sub_add_cancel (by omega : 1 ≤ R)]
  have fit : (R - 1) * s + τ ≤ N := by omega
  have long : 1 + 2 * hstep + L₀ ≤ (R - 1) + 1 := by omega
  obtain ⟨C, _, Wread⟩ := grid_W_cycle_from_stations H (q := L₀) (τ := τ) (lo := 1) (hi := R - 1)
    s0 γs am aR NR h0 hL (by omega) long dvd_rfl cost joint_total grid fit f fzero
    joint_one joint_two hstations Lstations
  exact grid_high_joint_charge_from_fitted_W H linked S sites Ldef s0 γs am aR NR nN
    τ0 τs σ0 σs split Ly yR cost joint_total grid lower f fzero nonjoint paid C Wread

/-- Arithmetic witness for the `P=q` high-joint test at the punctured `y=q` site, with
`L₀<q`, the two protected station indices and the short-history divisibilities.  This is
not a witness for nonzero arrays, `GridRawStation`, linked equations, or private charges. -/
example : RegularSplit 10 169 2 8 17 3 4 17 1 ∧
    2 < 4 ∧ 4 = 4 ∧ 2 ∣ 4 ∧ 4 < 16 ∧ 16 < 17 ∧
    2 * 4 + 4 ≤ 16 ∧ 4 ∣ 16 ∧ 17 - 16 < 4 ∧
    3 * 2 + 1 ≤ 17 ∧ 0 < 2 ∧ 2 ≤ 2 ∧ 2 + 2 < 17 ∧
    ¬2 ∣ 15 ∧ ¬2 ∣ 13 ∧ 4 * 10 + 143 + 164 = 17 * 10 + (169 + 8) ∧
    40 ∣ 160 ∧ 5 ∣ 40 ∧ 2 < 5 ∧ 171 - 160 < 40 ∧
    ¬10 ∣ 143 ∧ ¬10 ∣ 164 := by
  constructor
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num

/-- Arithmetic witness for the interior-pair `P<q` short-puncture layout, including one
physical private triple and the joint cost.  It does not witness the array, linked, row,
period, or private-charge assumptions. -/
example : RegularSplit 10 169 2 8 17 3 4 17 1 ∧
    0 < 2 ∧ 2 < 4 ∧ 2 ∣ 4 ∧ 2 ∣ 2 ∧ 4 < 6 ∧ 4 < 16 - 6 ∧ 6 ≠ 16 - 6 ∧
    2 * 4 + 2 ≤ 16 ∧ 2 ∣ 16 ∧ 17 - 16 < 2 ∧
    7 ∈ Ioc 1 8 ∧ 169 + (8 - 7 : ℕ) = 17 * 10 ∧
    4 * 10 + 143 + 164 = 17 * 10 + (169 + 8) ∧
    143 ≤ 171 ∧ 164 ≤ 171 ∧ ¬10 ∣ 143 ∧ ¬10 ∣ 164 := by
  constructor
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num

/-- A punctured mean with a nonzero joint increment need not kill a charge by itself.  This
finite algebraic witness is not asserted to arise from the normalized arrays. -/
example : ∃ w0 w1 w2 lam : ℚ, lam ≠ 0 ∧ w0 - w2 + lam = 0 ∧
    w2 - w1 + lam = 0 ∧ w1 - w0 = 2 * lam := by
  exact ⟨-1, 1, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- At a short split the jump not accounted for by the terminal increment is exactly the sum
of the earlier-score incidences at the missing class.  In particular, if it is nonzero, a
specific earlier score `l < R` contributes a nonzero coefficient and a nonzero cyclic
difference at that class.  This identifies the source of the jump without filling a physical
shared zero term by term. -/
theorem grid_short_jump_from_earlier (X : ℕ → ℕ → HField)
    (V : ℕ → ZMod L → HField) (a R s y : ℕ) (P : ZMod L → HField)
    (A lam : HField) (d hole : ZMod L)
    (row : ∀ i, i ≠ hole →
      gridEarlier X V a R s y i + A * (P i - P (i - d)) + lam = 0) :
    gridEarlier X V a R s y hole =
        ((L - 1 : ℕ) : HField) * lam - A * (P hole - P (hole - d)) ∧
      (((L - 1 : ℕ) : HField) * lam - A * (P hole - P (hole - d)) ≠ 0 →
        ∃ l, a ≤ l ∧ l < R ∧ y < l ∧ X (y * s) ((l - y) * s) ≠ 0 ∧
          V (R - l) hole - V (R - l) (hole + y - l) ≠ 0) := by
  classical
  have e := grid_charge_short_mean P (gridEarlier X V a R s y) A lam d hole
    (gridEarlier_sum X V a R s y) row
  have jump : gridEarlier X V a R s y hole =
      ((L - 1 : ℕ) : HField) * lam - A * (P hole - P (hole - d)) := by
    linear_combination e
  refine ⟨jump, fun nz => gridEarlier_has_incidence X V a R s y hole ?_⟩
  rwa [jump]

/-- **Actual shared-zero cancellation in the mixed test.**  The two multipliers of a shared
landing are the skew array entries at the two ends of the same direct pair.  Their sum is
independent of the common value assigned to that landing.  The replacement is justified only
in this combined expression, never for either summand separately. -/
theorem grid_shared_landing (H : ArrayFacts N m n (ent h.xM) X Y)
    (s x y : ℕ) (left right actual replacement : HField) :
    X (x * s) (y * s) * (left - actual) +
        X (y * s) (x * s) * (right - actual) =
      X (x * s) (y * s) * (left - replacement) +
        X (y * s) (x * s) * (right - replacement) := by
  rw [H.X_skew (y * s) (x * s)]
  ring

/-- At the mixed zero landing `x+y=R`, both the direct pair and the genuine simultaneous
pair have opposite coefficients.  The `U` and `W` landing values may therefore be replaced
only in their combined pairs; neither individual term is identified with a completed cycle. -/
theorem grid_shared_joint_landing (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s x y : ℕ} (sum : x + y = R) (ux uy u0 u1 wx wy w0 w1 : HField) :
    X (x * s) ((R - x) * s) * (ux - u0) +
        X (y * s) ((R - y) * s) * (uy - u0) +
      (Y (x * s) ((R - x) * s) * (wx - w0) +
        Y (y * s) ((R - y) * s) * (wy - w0)) =
    X (x * s) ((R - x) * s) * (ux - u1) +
        X (y * s) ((R - y) * s) * (uy - u1) +
      (Y (x * s) ((R - x) * s) * (wx - w1) +
        Y (y * s) ((R - y) * s) * (wy - w1)) := by
  have rx : R - x = y := by omega
  have ry : R - y = x := by omega
  rw [rx, ry, H.X_skew (y * s) (x * s), H.Y_skew (y * s) (x * s)]
  ring

/-- The terminal-age `q`-step follows at all short physical starts from the actual anchor:
its leading coefficient is nonzero, every later anchor coefficient and post coefficient
vanishes, and its private physical legs have been paid. -/
theorem grid_short_anchor_step (H : ArrayFacts N m n (ent h.xM) X Y)
    {a q R s γ v τ σ : ℕ} (s0 : 0 < s) (γs : γ < s) (am : a * s = m)
    (q0 : 0 < q) (qa : q < a) (aR : a < R) (NR : N = R * s + γ)
    (τ0 : 0 < τ) (τs : τ < s) (σ0 : 0 < σ) (σs : σ < s)
    (split : n + v = R * s + τ + σ)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (active : X ((a - q) * s) (q * s) ≠ 0)
    (later : ∀ l ∈ Icc (a + 1) R, X ((a - q) * s) ((l - (a - q)) * s) = 0)
    (post : ∀ u ∈ Ioc γ v, postCoeff X R s u ((a - q) * s) = 0)
    (paid : ∀ i, R - (a - q) + 1 ≤ i → i ≤ R - 1 →
      let b := i * s + τ
      let c := (R + (R - (a - q)) - i) * s + σ
      charge X Y n R s γ v b c = 0 ∧
        charge X Y n R s γ v c ((a - q) * s : ℕ) = 0) :
    ∀ i : ℤ, 1 + (R - a : ℕ) + q ≤ i → i ≤ ((R - 1 : ℕ) : ℤ) →
      table Y n v s τ (R - a) i = table Y n v s τ (R - a) (i - q) := by
  intro i lo hi
  have ra : ((R - a : ℕ) : ℤ) = R - a := Nat.cast_sub (by omega)
  have r1 : ((R - 1 : ℕ) : ℤ) = R - 1 := Nat.cast_sub (by omega)
  have ya : a - q ≤ R := by omega
  have ry : ((R - (a - q) : ℕ) : ℤ) = R - (a - q : ℕ) := Nat.cast_sub ya
  have aq : ((a - q : ℕ) : ℤ) = a - q := Nat.cast_sub (by omega)
  have i0 : 0 ≤ i := by omega
  let k := i.toNat
  have ik : (k : ℤ) = i := Int.toNat_of_nonneg i0
  have ks : R - (a - q) + 1 ≤ k := by
    have t : ((R - (a - q) + 1 : ℕ) : ℤ) ≤ k := by push_cast; omega
    exact_mod_cast t
  have kf : k ≤ R - 1 := by exact_mod_cast (show (k : ℤ) ≤ ((R - 1 : ℕ) : ℤ) by omega)
  have tr := grid_short_physical_triple (γ := γ) τ0 τs σ0 σs split ya ks kf
  dsimp only at tr
  obtain ⟨tot, bn, cn, pb, pc, _, _, _⟩ := tr
  have yN : (a - q) * s ≤ N := by
    have t := Nat.mul_le_mul_right s ya
    omega
  have bnN : k * s + τ ≤ N := by rw [NR]; exact bn
  have cnN : (R + (R - (a - q)) - k) * s + σ ≤ N := by rw [NR]; exact cn
  have pay := paid k ks kf
  dsimp only at pay
  have act : X ((a - q) * s) ((a - (a - q)) * s) ≠ 0 := by
    simpa only [Nat.sub_sub_self qa.le] using active
  have result := grid_anchor_physical_step H s0 γs am (by omega) (by omega) tot grid pb pc
    yN bnN cnN act later post pay.1 pay.2
  have castaq : ((a - q : ℕ) : ℤ) = a - q := Nat.cast_sub qa.le
  rw [ik] at result
  rw [castaq] at result
  have eq : i + ((a : ℤ) - q) - a = i - q := by ring
  rw [eq] at result
  exact result

/-- Arithmetic witness for a full short row, including the leading-divisibility layout.  This
is not a witness for `LinkedLists`, `ArrayFacts`, paid charges, or a coequal pair. -/
example : RegularSplit 10 89 2 8 9 3 4 9 1 ∧
    2 < 3 ∧ 3 < 8 ∧ 8 < 9 ∧ 2 * 2 + 2 ≤ 8 ∧ 2 ∣ 8 ∧
    9 - 8 < 2 ∧ 3 * 10 + 73 + 84 = 9 * 10 + (89 + 8) ∧
    73 ≤ 91 ∧ 84 ≤ 91 ∧ ¬10 ∣ 73 ∧ ¬10 ∣ 84 := by
  constructor
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num

/-- Full-cycle grid-charge zero on a physical short-split row `q < y < a < R`.
All starts, their private partners, their common residue, and the earlier and current table
read maps are constructed from the score layout.  Only the actual preterminal linked
equations, the anchor `q`-step, nonjoint earlier-cycle reads and the two already-paid
physical private charges remain as inputs; no grid-charge or row equation is assumed. -/
theorem grid_short_full_charge (H : ArrayFacts N m n (ent h.xM) X Y)
    {a q P R W s γ e v τ σ y : ℕ} {l₀ : ℤ} {A : ℕ → ℕ → HField}
    [NeZero q] [NeZero s]
    (linked : LinkedLists a q P (R - 1) W 1 ((R - 1 : ℕ) : ℤ) l₀ A (table Y n v s τ))
    (s0 : 0 < s) (γs : γ < s) (am : a * s = m)
    (NR : N = R * s + γ) (nN : n + e = N)
    (τ0 : 0 < τ) (τs : τ < s) (σ0 : 0 < σ) (σs : σ < s)
    (split : n + v = R * s + τ + σ) (qy : q < y) (ya : y < a) (aR : a < R)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (step : ∀ i : ℤ, 1 + (R - a : ℕ) + q ≤ i → i ≤ ((R - 1 : ℕ) : ℤ) →
      table Y n v s τ (R - a) i = table Y n v s τ (R - a) (i - q))
    (f : ℕ → ZMod s → HField)
    (nonjoint : ∀ j < v, ∀ z : ℤ, min 0 ((j : ℤ) - e) ≤ z →
      z ≤ max (N : ℤ) (n + j) →
      ((z : ZMod s) ≠ 0 ∨ n + j ≠ R * s) → cycleY Y n j z = f j z)
    (private_paid : ∀ i, R - y + 1 ≤ i → i ≤ R - 1 →
      let b := i * s + τ
      let c := (R + (R - y) - i) * s + σ
      charge X Y n R s γ v b c = 0 ∧ charge X Y n R s γ v c (y * s : ℕ) = 0) :
    cycleCharge (postCoeff X R s) f γ v (y * s) τ = 0 := by
  classical
  obtain ⟨V, T, reads⟩ := grid_short_construct_read_maps linked qy ya aR step
  let b : ZMod q → ℕ := fun z => gridStart q (R - y + 1) z * s + τ
  let c : ZMod q → ℕ := fun z => (R + (R - y) - gridStart q (R - y + 1) z) * s + σ
  have yR : y ≤ R := by omega
  have yN : y * s ≤ N := by
    have h := Nat.mul_le_mul_right s yR
    omega
  apply grid_charge_full_mean T (gridEarlier X V a R s y)
    (X (y * s) ((R - y) * s)) _ (R - y : ℕ)
  · exact gridEarlier_sum X V a R s y
  · intro z
    let i := gridStart q (R - y + 1) z
    have bounds := gridStart_short_bounds (q := q) yR qy z
    have triple := grid_short_physical_triple (γ := γ) τ0 τs σ0 σs split yR bounds.1 bounds.2.1
    dsimp only at triple
    obtain ⟨tot, bn, cn, pb, pc, _, _, res⟩ := triple
    have paid := private_paid i bounds.1 bounds.2.1
    have rr := reads z
    dsimp only at rr paid
    have bnN : i * s + τ ≤ N := by rw [NR]; exact bn
    have cnN : (R + (R - y) - i) * s + σ ≤ N := by rw [NR]; exact cn
    have row := grid_physical_older_row H s0 γs am (by omega) (by omega) tot grid pb pc yN
      bnN cnN paid.1 paid.2 V T z rr.1 rr.2
    have ce := grid_regular_paired_reads (X := X) (Y := Y) NR nN tot
      (dvd_mul_left s y) pb pc yN bnN cnN f nonjoint
    rw [res] at ce
    rwa [ce] at row

/-- The exact punctured physical short-row defect at `y=q`.  The missing class is specifically
`R mod q`; the other `q-1` starts, true earlier reads and private partners are constructed
from the score layout.  This is the no-joint-after-removal case; a nonzero defect is retained. -/
theorem grid_short_punctured_defect (H : ArrayFacts N m n (ent h.xM) X Y)
    {a q P R W s γ e v τ σ : ℕ} {l₀ : ℤ} {A : ℕ → ℕ → HField}
    [NeZero q] [NeZero s]
    (linked : LinkedLists a q P (R - 1) W 1 ((R - 1 : ℕ) : ℤ) l₀ A (table Y n v s τ))
    (s0 : 0 < s) (γs : γ < s) (am : a * s = m)
    (NR : N = R * s + γ) (nN : n + e = N)
    (τ0 : 0 < τ) (τs : τ < s) (σ0 : 0 < σ) (σs : σ < s)
    (split : n + v = R * s + τ + σ) (qa : q < a) (aR : a < R)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (step : ∀ i : ℤ, 1 + (R - a : ℕ) + q ≤ i → i ≤ ((R - 1 : ℕ) : ℤ) →
      table Y n v s τ (R - a) i = table Y n v s τ (R - a) (i - q))
    (f : ℕ → ZMod s → HField)
    (nonjoint : ∀ j < v, ∀ z : ℤ, min 0 ((j : ℤ) - e) ≤ z →
      z ≤ max (N : ℤ) (n + j) →
      ((z : ZMod s) ≠ 0 ∨ n + j ≠ R * s) → cycleY Y n j z = f j z)
    (private_paid : ∀ i, R - q + 1 ≤ i → i ≤ R - 1 →
      let b := i * s + τ
      let c := (R + (R - q) - i) * s + σ
      charge X Y n R s γ v b c = 0 ∧ charge X Y n R s γ v c (q * s : ℕ) = 0) :
    ∃ (V : ℕ → ZMod q → HField) (T : ZMod q → HField),
      gridEarlier X V a R s q (R : ZMod q) +
        X (q * s) ((R - q) * s) *
          (T R - T ((R : ZMod q) - (R - q : ℕ))) =
      ((q - 1 : ℕ) : HField) * cycleCharge (postCoeff X R s) f γ v (q * s) τ := by
  classical
  obtain ⟨V, T, reads⟩ := grid_short_construct_punctured_maps linked qa aR step
  refine ⟨V, T, ?_⟩
  have qR : q ≤ R := by omega
  have qN : q * s ≤ N := by
    have h := Nat.mul_le_mul_right s qR
    omega
  apply grid_charge_short_mean T (gridEarlier X V a R s q)
    (X (q * s) ((R - q) * s)) _ (R - q : ℕ) (R : ZMod q)
  · exact gridEarlier_sum X V a R s q
  · intro z off
    let i := gridStart q (R - q + 1) z
    have bounds := gridStart_punctured_bounds qR z off
    have triple := grid_short_physical_triple (γ := γ) τ0 τs σ0 σs split qR bounds.1 bounds.2.1
    dsimp only at triple
    obtain ⟨tot, bn, cn, pb, pc, _, _, res⟩ := triple
    have paid := private_paid i bounds.1 bounds.2.1
    have rr := reads z off
    dsimp only at rr paid
    have bnN : i * s + τ ≤ N := by rw [NR]; exact bn
    have cnN : (R + (R - q) - i) * s + σ ≤ N := by rw [NR]; exact cn
    have row := grid_physical_older_row H s0 γs am (by omega) (by omega) tot grid pb pc qN
      bnN cnN paid.1 paid.2 V T z rr.1 rr.2
    have ce := grid_regular_paired_reads (X := X) (Y := Y) NR nN tot
      (dvd_mul_left s q) pb pc qN bnN cnN f nonjoint
    rw [res] at ce
    rwa [ce] at row

/-- The full short-row zero with the terminal-age step derived from the actual anchor
coefficients and its paid physical private legs. -/
theorem grid_short_full_charge_of_anchor (H : ArrayFacts N m n (ent h.xM) X Y)
    {a q P R W s γ e v τ σ y : ℕ} {l₀ : ℤ} {A : ℕ → ℕ → HField}
    [NeZero q] [NeZero s]
    (linked : LinkedLists a q P (R - 1) W 1 ((R - 1 : ℕ) : ℤ) l₀ A (table Y n v s τ))
    (s0 : 0 < s) (γs : γ < s) (am : a * s = m)
    (NR : N = R * s + γ) (nN : n + e = N)
    (τ0 : 0 < τ) (τs : τ < s) (σ0 : 0 < σ) (σs : σ < s)
    (split : n + v = R * s + τ + σ) (qy : q < y) (ya : y < a) (aR : a < R)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (active : X ((a - q) * s) (q * s) ≠ 0)
    (later : ∀ l ∈ Icc (a + 1) R, X ((a - q) * s) ((l - (a - q)) * s) = 0)
    (post : ∀ u ∈ Ioc γ v, postCoeff X R s u ((a - q) * s) = 0)
    (anchor_paid : ∀ i, R - (a - q) + 1 ≤ i → i ≤ R - 1 →
      let b := i * s + τ
      let c := (R + (R - (a - q)) - i) * s + σ
      charge X Y n R s γ v b c = 0 ∧
        charge X Y n R s γ v c ((a - q) * s : ℕ) = 0)
    (f : ℕ → ZMod s → HField)
    (nonjoint : ∀ j < v, ∀ z : ℤ, min 0 ((j : ℤ) - e) ≤ z →
      z ≤ max (N : ℤ) (n + j) →
      ((z : ZMod s) ≠ 0 ∨ n + j ≠ R * s) → cycleY Y n j z = f j z)
    (private_paid : ∀ i, R - y + 1 ≤ i → i ≤ R - 1 →
      let b := i * s + τ
      let c := (R + (R - y) - i) * s + σ
      charge X Y n R s γ v b c = 0 ∧ charge X Y n R s γ v c (y * s : ℕ) = 0) :
    cycleCharge (postCoeff X R s) f γ v (y * s) τ = 0 := by
  have q0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have step := grid_short_anchor_step H s0 γs am q0 (by omega) aR NR τ0 τs σ0 σs
    split grid active later post anchor_paid
  exact grid_short_full_charge H linked s0 γs am NR nN τ0 τs σ0 σs split qy ya aR
    grid step f nonjoint private_paid

end SkewExistenceAyb.History
