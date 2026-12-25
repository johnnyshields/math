/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Periods.ZeroGridProfiles
import SkewExistenceAyb.Offsets.Strips
import SkewExistenceAyb.Slab.RowJoin

/-!
# Actual boundary entries in the short return

`eq:exterior-arms` at positive phase and grid part zero. All moving entries are the kernels of
the original word, evaluated between the real cuts. A paid matched child's positive opening
rows and positive preclosing columns can be read in the stationary reference; the opening
row and the closing column themselves are not silently substituted.
-/

namespace SkewExistenceAyb.ShortReturn

open Finset Matrix PowerSeries SkewGluing SkewRestorationClock.Words
open SkewExistenceAyb.LastColumn SkewExistenceAyb.Placements

variable {A C F G P Q : Diagram} {N l a b c ε L : ℕ} {Φ : ℕ → ℤ → HField}
variable {h : Coequal F G N} {φ : PowerSeries HField}

private theorem prefix_bits_of_mask {hA : IsConnectedSkew A} {hC : IsConnectedSkew C}
    (fitA : b ≤ span A) (fitC : b ≤ span C)
    (mask : Caps.labels C 0 (b - 1) = Caps.labels A 0 (b - 1)) {i : ℕ} (ib : i < b) :
    wordX C i = wordX A i ∧ wordY C i = wordY A i := by
  have e := Caps.labels_eq_iff.mp mask i (by omega)
  simp only [zero_add, boundaryX, boundaryY, mem_filter, mem_range,
    show i < span A + 1 by omega, show i < span C + 1 by omega, true_and] at e
  obtain ⟨x, y⟩ := (closedWord_wordX_wordY hA).binary_le (by omega : i ≤ span A)
  obtain ⟨x', y'⟩ := (closedWord_wordX_wordY hC).binary_le (by omega : i ≤ span C)
  omega

private theorem child_before_cut (hA : IsConnectedSkew A) (I : ItemOf A a l C) (b0 : 0 < b)
    (bl : b ≤ l) (before : IsCut A (b - 1)) (masks : ChildEndMasks A C b) :
    IsCut C (b - 1) := by
  have s := I.span_eq
  have top := I.lt_span
  refine ⟨by omega, ?_⟩
  rw [← before.2]
  unfold heightB wordHeight
  refine sum_congr rfl fun i hi => ?_
  have w := prefix_bits_of_mask (hA := hA) (hC := I.connected) (by omega) (by omega)
    masks.initial (i := i) (by rw [mem_range] at hi; omega)
  rw [w.1, w.2]

/-- A first positive row of a gauged child, at any positive input. In particular the full
lower square at positive depths is preserved, not just the strict upper part. A long right
shift meets the genuine child's before-`b` cut. -/
theorem child_positive_entry (hA : IsConnectedSkew A) (I : ItemOf A a l C)
    (sA : span A = N) (b0 : 0 < b) (bl : b ≤ l) (before : IsCut A (b - 1))
    (near : ∀ k, 0 < k → k < b → coeff k (I.nu hA) = 0)
    (far : ∀ k, 0 < k → k < b → coeff k (I.mu hA) = 0)
    {i j : ℕ} (i0 : 0 < i) (ib : i < b) (j0 : 0 < j) (jl : j ≤ l) :
    kernelEntry hA sA (a + i) (a + j) = kernelEntry hA sA i j := by
  have sC := I.span_eq
  have alN : a + l < N := sA ▸ I.lt_span
  have masks := child_end_masks hA I b0 bl near far
  have cutC := child_before_cut hA I b0 bl before masks
  have block := I.local_block hA sA (x := i) (y := l - j) (by omega) (by omega)
  rw [show a + l - (l - j) = a + j by omega] at block
  have inside : kernelEntry hA sA (a + i) (a + j) = kernelEntry I.connected sC i j := by
    unfold kernelEntry
    rw [block, sum_eq_single_of_mem i (self_mem_range_succ _),
      sum_eq_single_of_mem (l - j) (self_mem_range_succ _), Nat.sub_self, Nat.sub_self,
      coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      (constantCoeff_nu I hA).1, (constantCoeff_nu I hA).2, one_mul, one_mul,
      ite_eq_right (fun hz => i0.ne' hz.1), sub_zero]
    · intro q hq ne
      rw [mem_range] at hq
      rw [ite_eq_right (fun hz => i0.ne' hz.1), sub_zero]
      by_cases close : l - j - q < b
      · rw [far _ (by omega) close, mul_zero, zero_mul]
      · have := cM_eq_zero_of_cut I.connected sC cutC (i := i) (j := l - q)
          (by omega) (by omega) (by omega)
        rw [show l - (l - q) = q by omega] at this
        rw [this, mul_zero]
    · intro p hp ne
      rw [mem_range] at hp
      exact sum_eq_zero fun q _ => by rw [near _ (by omega) (by omega), zero_mul, zero_mul]
  rw [inside]
  by_cases jb : j < b
  · let w : Slab.Window hA sA 0 (b - 1) := ⟨by omega, Slab.sep_zero hA sA,
        by rw [zero_add]; exact Slab.sep_of_isCut hA sA before⟩
    let z : Slab.Window I.connected sC 0 (b - 1) := ⟨by omega, Slab.sep_zero I.connected sC,
        by rw [zero_add]; exact Slab.sep_of_isCut I.connected sC cutC⟩
    have bits : ∀ k < b, wordX C k = wordX A k ∧ wordY C k = wordY A k :=
      fun k hk => prefix_bits_of_mask (hA := hA) (hC := I.connected)
        (by omega) (by omega) masks.initial hk
    have ms : Slab.wS w = Slab.wS z := by
      classical
      ext k
      have kn := k.isLt
      have u := bits (1 + k.val) (by omega)
      simp only [Slab.wS, mem_filter, mem_univ, true_and, Slab.pos_val, zero_add,
        boundaryY, mem_range, show 1 + k.val < span A + 1 by omega,
        show 1 + k.val < span C + 1 by omega, u.2]
    have mp : Slab.wP w = Slab.wP z := by
      classical
      ext k
      have kn := k.isLt
      have u := bits (1 + k.val) (by omega)
      simp only [Slab.wP, mem_filter, mem_univ, true_and, Slab.pos_val, zero_add,
        boundaryX, mem_range, show 1 + k.val < span A + 1 by omega,
        show 1 + k.val < span C + 1 by omega, u.1]
      have hN : 1 + k.val ≠ N := by omega
      have hl : 1 + k.val ≠ l := by omega
      simp [hN, hl]
    have eq := Offsets.ent_eq_of_windows w z ms mp
      (Offsets.commonUnits_item I hA near far (by omega))
      (i := i - 1) (j := j - 1) (by omega) (by omega)
    simpa only [kernelEntry, zero_add, show 1 + (i - 1) = i by omega,
      show 1 + (j - 1) = j by omega] using eq.symm
  · exact (cM_eq_zero_of_cut I.connected sC cutC (by omega) (by omega) jl).trans
      (cM_eq_zero_of_cut hA sA before (by omega) (by omega) (by omega)).symm

/-- Positive reverse depth is the same entry of the turned word; this puts the preclosing
column in the first strip without imposing a condition on the unmatched opening row. -/
theorem kernel_turn {hA : IsConnectedSkew A} (sA : span A = N) {i j : ℕ} (iN : i ≤ N) (jN : j ≤ N) :
    kernelEntry (isConnectedSkew_rotate hA) (span_rotate.trans sA) (N - j) (N - i) =
      kernelEntry hA sA i j := by
  unfold kernelEntry
  rw [show N - (N - i) = i by omega, cM_rotate hA sA, ent_of_lt _ (by omega) (by omega),
    transpose_apply, ent_of_lt _ (by omega) (by omega)]

/-- The actual preclosing entry at positive reverse depths under the two paid gauges. -/
theorem child_preclosing_entry (hA : IsConnectedSkew A) (I : ItemOf A a l C)
    (sA : span A = N) (b0 : 0 < b) (bl : b ≤ l) (before : IsCut (rotate A) (b - 1))
    (near : ∀ k, 0 < k → k < b → coeff k (I.nu hA) = 0)
    (far : ∀ k, 0 < k → k < b → coeff k (I.mu hA) = 0)
    {i j : ℕ} (i0 : 0 < i) (ib : i < b) (j0 : 0 < j) (jl : j ≤ l) :
    kernelEntry hA sA (a + l - j) (a + l - i) = kernelEntry hA sA (N - j) (N - i) := by
  have alN : a + l < N := sA ▸ I.lt_span
  let r := I.turn hA sA
  have near' : ∀ k, 0 < k → k < b → coeff k (r.nu (isConnectedSkew_rotate hA)) = 0 := far
  have far' : ∀ k, 0 < k → k < b → coeff k (r.mu (isConnectedSkew_rotate hA)) = 0 := by
    intro k k0 kb
    change coeff k (uS (isConnectedSkew_rotate (isConnectedSkew_rotate I.connected)) *
      (uS (isConnectedSkew_rotate (isConnectedSkew_rotate hA)))⁻¹) = 0
    rw [rotate_rotate_uS, rotate_rotate_uS]
    exact near k k0 kb
  have e := child_positive_entry (isConnectedSkew_rotate hA) r (span_rotate.trans sA) b0 bl
    before near' far' i0 ib j0 jl
  have a' : N - (a + l) + i = N - (a + l - i) := by omega
  have b' : N - (a + l) + j = N - (a + l - j) := by omega
  rw [a', b', kernel_turn (hA := hA) sA (by omega : a + l - j ≤ N)
    (by omega : a + l - i ≤ N)] at e
  have t := kernel_turn (hA := hA) sA (i := N - j) (j := N - i) (by omega) (by omega)
  rw [Nat.sub_sub_self (by omega : i ≤ N), Nat.sub_sub_self (by omega : j ≤ N)] at t
  exact e.trans t

/-- The entering second arm of `eq:exterior-arms`, with the unshifted column on the left.
The retained row has depth strictly below `b`; no assertion is made about its preceding
lower force outside the child. -/
theorem entering_second_arm (hA : IsConnectedSkew A) (sA : span A = N) (M : ItemOf A a l C)
    (b0 : 0 < b) (bl : b ≤ l) (before : IsCut A (b - 1))
    (near : ∀ k, 0 < k → k < b → coeff k (M.nu hA) = 0)
    (far : ∀ k, 0 < k → k < b → coeff k (M.mu hA) = 0)
    {I J K : ℕ} (left : J < a) (inRow : a < I) (shallow : I < J + b)
    (inCol : a < K) (endCol : K ≤ a + l) :
    kernelEntry hA sA I K = kernelEntry hA sA (I - a) (K - a) := by
  have e := child_positive_entry hA M sA b0 bl before near far
    (i := I - a) (j := K - a) (by omega) (by omega) (by omega) (by omega)
  rwa [Nat.add_sub_of_le inRow.le, Nat.add_sub_of_le inCol.le] at e

/-- A right return of the second arm from `J` uses the genuine preclosing column, at positive
depth below `ε`. Reaching the literal closing (depth zero) is deliberately excluded. -/
theorem returning_second_arm (hA : IsConnectedSkew A) (sA : span A = N) (M : ItemOf A a l C)
    (b0 : 0 < b) (bl : b ≤ l) (εb : ε ≤ b) (before : IsCut (rotate A) (b - 1))
    (near : ∀ k, 0 < k → k < b → coeff k (M.nu hA) = 0)
    (far : ∀ k, 0 < k → k < b → coeff k (M.mu hA) = 0)
    {I J K : ℕ} (out : a + l < J) (back : J < K + ε)
    (i₀ : a ≤ I) (i₁ : I < a + l) (k₁ : K < a + l) :
    kernelEntry hA sA I K =
      kernelEntry hA sA (N - (a + l - I)) (N - (a + l - K)) := by
  have e := child_preclosing_entry hA M sA b0 bl before near far
    (i := a + l - K) (j := a + l - I) (by omega) (by omega) (by omega) (by omega)
  rwa [Nat.sub_sub_self i₁.le, Nat.sub_sub_self k₁.le] at e

/-- Translation between the actual initial and post bands, including the bounded zero part.
This pays an inside pair whose two arms use the two real stationary reference periods. -/
theorem retained_reference_shift (hA : IsConnectedSkew A) (sA : span A = N)
    (R : PrivateUpperRows hA sA b c 2) {i j : ℕ}
    (i0 : 0 < i) (ib : i < b) (ij : i ≤ j) (jN : b + j ≤ N) :
    kernelEntry hA sA i j = kernelEntry hA sA (b + i) (b + j) := by
  have b0 : 0 < b := by omega
  have band : periodBandEnd b c (b + i) = b + periodBandEnd b c i := by
    have m : (b + i) % b = i := by rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt ib]
    have d : (b + i) / b = 1 := by
      rw [Nat.add_comm, Nat.add_div_right _ b0, Nat.div_eq_of_lt ib, zero_add]
    rw [periodBandEnd, m, d, periodBandEnd, Nat.mod_eq_of_lt ib, Nat.div_eq_of_lt ib]
    split_ifs <;> ring
  by_cases jb : j < periodBandEnd b c i
  · have e := R.initial 1 (by omega) i i0 ib j ij (by rw [one_mul, band]; omega)
    simpa only [one_mul] using e.symm
  · have pre := R.bound 0 (by omega) i i0 ib j
      (by simpa only [zero_mul, zero_add] using not_lt.mp jb) (by omega)
    have post := R.bound 1 (by omega) i i0 ib (b + j) (by rw [one_mul, band]; omega) jN
    simp only [zero_mul, zero_add] at pre
    simpa only [one_mul, pre] using post.symm

/-- At the joint direction `t = c` the unknown coefficient cancels on the actual stationary
reference: the two positions of `eq:inside-pair` are `(i,j)` and `(b+i,b+j)`. -/
theorem reference_joint_cancel (hA : IsConnectedSkew A) (sA : span A = N)
    (R : PrivateUpperRows hA sA b c 2) {i j : ℕ}
    (i0 : 0 < i) (ib : i < b) (ij : i ≤ j) (jN : b + j ≤ N) (α β unknown : HField) :
    (α + unknown) * kernelEntry hA sA i j - (β + unknown) * kernelEntry hA sA (b + i) (b + j) =
      α * kernelEntry hA sA i j - β * kernelEntry hA sA (b + i) (b + j) := by
  rw [← retained_reference_shift hA sA R i0 ib ij jN]
  ring

/-- The actual physical board at the older reach, before reindexing the retained grades. -/
noncomputable def olderBoard (h : Coequal F G N) (H : h.ReachLE c) : Board HField :=
  h.board c (fun i j lt => H i j (by omega) (by omega) (by omega))

private theorem older_arm_private (X : ZeroGridLive h φ b c ε L Φ)
    (h₀ : constantCoeff φ = 0) (h₁ : coeff 1 φ = 1) (cN : c ≤ N)
    (flat : ∀ k, 2 ≤ k → k ≤ b → coeff k φ = 0)
    {i u : ℕ} (iN : i ≤ N) (iPriv : ¬ b ∣ i) (ou : u < c - ε) :
    (olderBoard h X.below).arm u i = 0 := by
  change armF (ent h.xM) N c u i = 0
  unfold armF
  split_ifs with fit
  swap
  · rfl
  by_contra ne
  have col : N + u - c - i ≤ N := by omega
  have old : i + (N + u - c - i) < N - ε := by omega
  have support := X.old i _ iN col old (by
    rwa [physical_triangle X.below cN X.pitch h₀ h₁ flat (by omega)])
  exact iPriv (X.grid.trans support.1)

private theorem older_arm_direction (X : ZeroGridLive h φ b c ε L Φ)
    (h₀ : constantCoeff φ = 0) (h₁ : coeff 1 φ = 1) (bL : b ≤ L)
    (flat : ∀ k, 2 ≤ k → k ≤ b → coeff k φ = 0)
    {t u : ℕ} (tN : t ≤ N) (tmax : t ≤ b + ε) (ou : u < c - ε) :
    (olderBoard h X.below).arm u (N - t) = 0 := by
  change armF (ent h.xM) N c u (N - t) = 0
  unfold armF
  split_ifs with fit
  swap
  · rfl
  rw [h.ent_skew, neg_eq_zero]
  exact X.fixed_direction bL h₀ h₁ flat tN tmax (by omega)


/-- One term of the retained identity, with the live zero grade as origin. The multiplier
indices stay in older-reach coordinates; the moving entries are in the original word. -/
noncomputable def retainedTerm (B : Board HField) (ε r : ℕ) (x T : ℤ)
    (t I J u : ℕ) : HField :=
  (B.arm (r + u) I + B.arm (r + u) (B.l - t)) * B.ent (x - u) J
    - (B.arm (r + u) (B.l - J) + B.arm (r + u) (B.l - t))
      * B.ent I ((J : ℤ) + t - ε + u)
    + B.arm (r + u) (B.l - J) * B.ent ((t : ℤ) - T - u) t
    - B.arm (r + u) I * B.ent ((B.l : ℤ) - t) ((B.l : ℤ) - t + T + u)

/-- The retained derivative identity at an actual two-private test of `eq:exterior-arms`.
The older grades at the two endpoints and the fixed direction vanish *on this board*, so the
retained first and second moving terms have exactly the live-grade coordinates. No array is
replaced by a child's comparison, and the original quadratic term is unchanged. -/
theorem zero_grid_retained_identity (X : ZeroGridLive h φ b c ε L Φ)
    (h₀ : constantCoeff φ = 0) (h₁ : coeff 1 φ = 1) (cN : c ≤ N) (bL : b ≤ L)
    (flat : ∀ k, 2 ≤ k → k ≤ b → coeff k φ = 0)
    {x T : ℤ} {t I J : ℕ} (hI : (I : ℤ) = x + t - ε) (hJ : (J : ℤ) = x + T)
    (iN : I ≤ N) (jN : J ≤ N) (t0 : 0 < t) (tN : t ≤ N) (tmax : t ≤ b + ε)
    (privI : ¬ b ∣ I) (privJ : ¬ b ∣ N - J) :
    let B := olderBoard h X.below
    B.deriv I (N - J) (N - t) =
      (∑ u ∈ range (N + ε + 1), retainedTerm B ε (c - ε) x T t I J u)
        + quadPart B.X I (N - J) (N - t) := by
  let B := olderBoard h X.below
  let r := c - ε
  have eB : B.e = c := rfl
  have nB : B.l = N := rfl
  have width := X.width
  have rc : (r : ℤ) + ε = c := by dsimp [r]; omega
  have I' : (I : ℤ) = x + r + t - B.e := by rw [eB, hI]; linarith
  have J' : (J : ℤ) = x + r + (T - r) := by rw [hJ]; ring
  have e := Slab.ordered_arms_int B (x := x + r) (T := T - r) (t := t) (I := I) (J := J)
    (U := r + (N + ε + 1)) I' J' iN jN t0 tN (by rw [eB, nB]; dsimp [r]; omega)
  change B.deriv I (N - J) (N - t) = _ + quadPart B.X I (N - J) (N - t) at e
  rw [sum_range_add _ r (N + ε + 1)] at e
  have early : ∀ u < r, B.arm u I = 0 ∧ B.arm u (N - J) = 0 ∧ B.arm u (N - t) = 0 :=
    fun u hu =>
      ⟨older_arm_private X h₀ h₁ cN flat iN privI hu,
        older_arm_private X h₀ h₁ cN flat (Nat.sub_le _ _) privJ hu,
        older_arm_direction X h₀ h₁ bL flat tN tmax hu⟩
  rw [sum_eq_zero (fun u hu => by
    obtain ⟨a, b, c⟩ := early u (mem_range.mp hu)
    simp [nB, a, b, c]), zero_add] at e
  dsimp only
  rw [e]
  congr 1
  refine sum_congr rfl (fun u _ => ?_)
  unfold retainedTerm
  rw [eB, nB]
  push_cast
  have e1 : x + (r : ℤ) - ((r : ℤ) + u) = x - u := by ring
  have e2 : (J : ℤ) + t - c + ((r : ℤ) + u) = J + t - ε + u := by linarith
  have e3 : (t : ℤ) - (T - r) - ((r : ℤ) + u) = t - T - u := by ring
  have e4 : (N : ℤ) - t + (T - r) + ((r : ℤ) + u) = N - t + T + u := by ring
  rw [e1, e2, e3, e4]

/-- At a literal right closing reached by a return from the right, the two weights of the
second arm both vanish. One is a literal pad. The other is the reflected right blank at the
positive residue `c - t`; it is physical because its cost `c - ε + u` is less than `c`. -/
theorem returning_at_closing_weight (X : ZeroGridLive h φ b c ε L Φ)
    (h₀ : constantCoeff φ = 0) (h₁ : coeff 1 φ = 1) (cN : c ≤ N)
    (flat : ∀ k, 2 ≤ k → k ≤ b → coeff k φ = 0)
    {e J t u : ℕ} (eJ : e < J) (JN : J < N) (t0 : 0 < t) (te : t < e)
    (ce : c ≤ e) (phase : b ∣ e - c) (land : e + ε = J + t + u) :
    (olderBoard h X.below).arm (c - ε + u) (N - J) +
      (olderBoard h X.below).arm (c - ε + u) (N - t) = 0 := by
  have eps := X.width
  have cb := X.pitch
  have lt : t + u < ε := by omega
  have pad : (olderBoard h X.below).arm (c - ε + u) (N - t) = 0 := by
    change armF (ent h.xM) N c (c - ε + u) (N - t) = 0
    unfold armF
    rw [ite_eq_right (by omega)]
  have off : ¬ b ∣ e - t := by
    intro eg
    have dv : b ∣ c - t := by
      have k := Nat.dvd_sub eg phase
      rwa [show e - t - (e - c) = c - t by omega] at k
    exact (not_le_of_gt (show c - t < b by omega)) (Nat.le_of_dvd (by omega) dv)
  have z : substXY φ (ent h.xM) (e - t) (N - J) = 0 := by
    rw [X.lists (e - t) J (by omega) (by omega) (by omega) JN (by omega) (by omega) off,
      show e - t + ε - J = u by omega]
    have k := X.blank u (by omega) (c - (t : ℤ)) (Or.inr (by omega))
    obtain ⟨m, hm⟩ := phase
    rw [show ((e - t : ℕ) : ℤ) = (c - (t : ℤ)) + (m : ℤ) * b by
      have he : (e : ℤ) - c = (b : ℤ) * m := by
        rw [← Nat.cast_sub ce, hm, Nat.cast_mul]
      rw [Nat.cast_sub te.le]
      linear_combination he]
    exact ((X.periodic u).int_mul (m : ℤ) ((c : ℤ) - t)).trans k
  rw [pad, add_zero]
  change armF (ent h.xM) N c (c - ε + u) (N - J) = 0
  unfold armF
  rw [ite_eq_left (by omega), show N + (c - ε + u) - c - (N - J) = e - t by omega, h.ent_skew,
    neg_eq_zero]
  rwa [physical_window_entries X.below h₀ h₁ flat (by omega) (by omega) (by omega)] at z

/-- At the exceptional direction the retained moving positions are exactly
`eq:inside-pair`, including a negative padded first row. -/
theorem joint_term_coordinates (B : Board HField) (hc : ε < c) (cb : c < b)
    {x T : ℤ} {I J : ℕ} (hI : (I : ℤ) = x + c - ε) :
    retainedTerm B ε (c - ε) x T c I J (b - (c - ε)) =
      ((B.arm b I + B.arm b (B.l - c)) * B.ent ((I : ℤ) - b) J
        - (B.arm b (B.l - J) + B.arm b (B.l - c)) * B.ent I ((J : ℤ) + b)
        + B.arm b (B.l - J) * B.ent ((c : ℤ) - T - (b - (c - ε) : ℕ)) c
        - B.arm b I * B.ent ((B.l : ℤ) - c) ((B.l : ℤ) - c + T + (b - (c - ε) : ℕ))) := by
  unfold retainedTerm
  rw [show c - ε + (b - (c - ε)) = b by omega]
  have a : x - ((b - (c - ε) : ℕ) : ℤ) = (I : ℤ) - b := by omega
  have z : (J : ℤ) + c - ε + (b - (c - ε) : ℕ) = J + b := by omega
  rw [a, z]

/-- A strict clip or a genuine crossing provides a zero moving term. -/
inductive CutOrPad (A : Diagram) (N : ℕ) (x j : ℤ) : Prop where
  | pad : x < 0 ∨ (N : ℤ) < j → CutOrPad A N x j
  | cross (p : ℕ) : IsCut A p → 0 ≤ x → x ≤ p → (p : ℤ) < j → j ≤ N → CutOrPad A N x j

theorem CutOrPad.zero (B : CutOrPad F N x j) (H : h.ReachLE c) :
    (olderBoard h H).ent x j = 0 := by
  rcases B with pad | ⟨p, cut, x0, xp, pj, jN⟩
  · exact Slab.board_ent_outside pad
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, x = i := ⟨x.toNat, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k := ⟨j.toNat, by omega⟩
    exact Slab.board_ent_cut cut (by omega) (by omega) (by omega)

/-- The joint value is unnecessary when the first arm clips and the intact second arm crosses,
or when both arms cross actual cuts. -/
theorem clipped_joint_cancel (H : h.ReachLE c) {I J : ℕ}
    (first : CutOrPad F N ((I : ℤ) - b) J) (second : CutOrPad F N I ((J : ℤ) + b))
    (unknown : HField) :
    unknown * ((olderBoard h H).ent ((I : ℤ) - b) J
      - (olderBoard h H).ent I ((J : ℤ) + b)) = 0 := by
  rw [first.zero H, second.zero H, sub_self, mul_zero]

/-- Both retained end strips of one actual matched child, including their band zeros. The
comparison is with the genuine first strip of the same heading, not with the competing owner. -/
structure PaidBoundary (hA : IsConnectedSkew A) (sA : span A = N) (a l b : ℕ) : Prop where
  opening : ∀ i j, 0 < i → i < b → 0 < j → j ≤ l →
    kernelEntry hA sA (a + i) (a + j) = kernelEntry hA sA i j
  closing : ∀ i j, 0 < i → i < b → 0 < j → j ≤ l →
    kernelEntry hA sA (a + l - j) (a + l - i) = kernelEntry hA sA (N - j) (N - i)

private theorem paid_boundary (hA : IsConnectedSkew A) (sA : span A = N) (I : ItemOf A a l C)
    (b0 : 0 < b) (bl : b ≤ l) (head : IsCut A (b - 1)) (tail : IsCut (rotate A) (b - 1))
    (near : ∀ k, 0 < k → k < b → coeff k (I.nu hA) = 0)
    (far : ∀ k, 0 < k → k < b → coeff k (I.mu hA) = 0) :
    PaidBoundary hA sA a l b :=
  ⟨fun _ _ i0 ib j0 jl => child_positive_entry hA I sA b0 bl head near far i0 ib j0 jl,
    fun _ _ i0 ib j0 jl => child_preclosing_entry hA I sA b0 bl tail near far i0 ib j0 jl⟩

/-- In the actual short return both live headings of a matched child have their own paid
opening and closing strips. The four before-cuts are supplied by the natural window. -/
theorem matched_boundaries_at_pitch (W : WindowData) (Y : DirectLayer W.pair W.b W.b W.ρ φ)
    (X : ZeroGridLive W.pair.turn φ W.b W.ρ ε L Φ)
    {P Q : Diagram} {x a l : ℕ} (M : Matched (D := P) (D' := Q) W.pair.turn a l)
    (aL : L ∣ a) (zL : L ∣ W.N - (a + l)) (kL : L ∣ l - W.ρ) (cl : W.ρ < l)
    (ax : a ≤ x) (xe : x + W.ρ ≤ a + l)
    (active : diagList (ent W.pair.turn.xM) (W.N - W.ρ) x ≠ 0) :
    PaidBoundary W.pair.turn.left W.pair.turn.span_left a l W.b ∧
      PaidBoundary W.pair.turn.right W.pair.turn.span_right a l W.b := by
  obtain ⟨-, real⟩ := window_at_pitch W Y
  obtain ⟨-, -, units⟩ := matched_child_at_pitch W Y X active M aL zL kL cl ax xe
  have b0 : 0 < W.b := lt_of_lt_of_le (by decide : 0 < 2) W.two_le
  have k := Nat.le_of_dvd (show 0 < l - W.ρ by omega) kL
  have hL := Nat.pos_of_dvd_of_pos kL (by omega : 0 < l - W.ρ)
  have bl := (Nat.le_of_dvd hL X.grid).trans (k.trans (Nat.sub_le _ _))
  have f := (real W.F (Or.inl rfl)).cut_before
  have fr := (real (rotate W.F) (Or.inr (Or.inr (Or.inl rfl)))).cut_before
  have g := (real W.G (Or.inr (Or.inl rfl))).cut_before
  have gr := (real (rotate W.G) (Or.inr (Or.inr (Or.inr rfl)))).cut_before
  exact ⟨paid_boundary W.pair.turn.left W.pair.turn.span_left M.left b0 bl f fr
    (fun j j0 jb => (units j j0 jb).1) (fun j j0 jb => (units j j0 jb).2.1),
    paid_boundary W.pair.turn.right W.pair.turn.span_right M.right b0 bl gr
      (by simpa only [rotate_rotate] using g)
      (fun j j0 jb => (units j j0 jb).2.2.1) (fun j j0 jb => (units j j0 jb).2.2.2)⟩

/-- A long moving entry in a positive opening row dies at the actual reference cut. -/
theorem PaidBoundary.opening_tail {hA : IsConnectedSkew A} {sA : span A = N}
    (B : PaidBoundary hA sA a l b) (before : IsCut A (b - 1))
    {i j : ℕ} (i0 : 0 < i) (ib : i < b) (bj : b ≤ j) (jl : j ≤ l) (jN : j ≤ N) :
    kernelEntry hA sA (a + i) (a + j) = 0 := by
  rw [B.opening i j i0 ib (by omega) jl]
  exact cM_eq_zero_of_cut hA sA before (by omega) (by omega) jN

/-- The turned opening cut kills the long preclosing moving term. -/
theorem PaidBoundary.closing_tail {hA : IsConnectedSkew A} {sA : span A = N}
    (B : PaidBoundary hA sA a l b) (before : IsCut (rotate A) (b - 1))
    {i j : ℕ} (i0 : 0 < i) (ib : i < b) (bj : b ≤ j) (jl : j ≤ l) (jN : j ≤ N) :
    kernelEntry hA sA (a + l - j) (a + l - i) = 0 := by
  rw [B.closing i j i0 ib (by omega) jl]
  have e := cM_eq_zero_of_cut (isConnectedSkew_rotate hA) (span_rotate.trans sA)
    before (i := i) (j := j) (by omega) (by omega) jN
  change kernelEntry (isConnectedSkew_rotate hA) (span_rotate.trans sA) i j = 0 at e
  have t := kernel_turn (hA := hA) sA (i := N - j) (j := N - i) (by omega) (by omega)
  rw [Nat.sub_sub_self (by omega : i ≤ N), Nat.sub_sub_self (by omega : j ≤ N), e] at t
  exact t.symm

/-- The high entering second arm is zero. If its input is past the child's closing it crosses
the actual after-cut; otherwise the near band uses the actual reference's before-`b` cut. -/
theorem entering_second_tail {hA : IsConnectedSkew A} {sA : span A = N} {D : Diagram}
    (M : ItemOf A a l D) (B : PaidBoundary hA sA a l b) (before : IsCut A (b - 1))
    {I J K : ℕ} (left : J < a) (inRow : a < I) (shallow : I < J + b)
    (Ib : I ≤ a + l) (long : I + b ≤ K) (KN : K ≤ N) :
    kernelEntry hA sA I K = 0 := by
  by_cases fit : K ≤ a + l
  · have e := B.opening_tail before (i := I - a) (j := K - a)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rwa [Nat.add_sub_of_le inRow.le, Nat.add_sub_of_le (by omega : a ≤ K)] at e
  · exact cM_eq_zero_of_cut hA sA M.cut_right Ib (by omega) KN

/-- The preclosing high return is zero. A row outside the child crosses the actual before-cut;
an inside row is read in the paid turned band of the reference. -/
theorem returning_second_tail {hA : IsConnectedSkew A} {sA : span A = N} {D : Diagram}
    (M : ItemOf A a l D) (B : PaidBoundary hA sA a l b) (εb : ε ≤ b)
    (before : IsCut (rotate A) (b - 1))
    {I J K : ℕ} (out : a + l < J) (back : J < K + ε)
    (inCol : a ≤ K) (k₁ : K < a + l) (long : I + b ≤ K) :
    kernelEntry hA sA I K = 0 := by
  have top : a + l < N := sA ▸ M.lt_span
  have a0 := M.one_le
  by_cases fit : a ≤ I
  · have e := B.closing_tail before (i := a + l - K) (j := a + l - I)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rwa [Nat.sub_sub_self k₁.le, Nat.sub_sub_self (by omega : I ≤ a + l)] at e
  · exact cM_eq_zero_of_cut hA sA M.cut_left (by omega) (by omega) (by omega)

/-- At an entering matched edge the second joint term is read through the real paid opening
row. The first term is a higher comparison at the actual preceding site: if it has already
been identified with the initial reference, the unassigned coefficient cancels here too. -/
theorem opening_joint_cancel {hA : IsConnectedSkew A} {sA : span A = N}
    (B : PaidBoundary hA sA a l b) {i j : ℕ} (i0 : 0 < i) (ib : i < b)
    (j0 : 0 < j) (jl : j ≤ l)
    (incoming : kernelEntry hA sA (a + i - b) (a + j - b) = kernelEntry hA sA i j)
    (unknown : HField) :
    unknown * (kernelEntry hA sA (a + i - b) (a + j - b) -
      kernelEntry hA sA (a + i) (a + j)) = 0 := by
  rw [incoming, B.opening i j i0 ib j0 jl, sub_self, mul_zero]

private theorem olderBoard_entry (H : h.ReachLE c) (i : ℕ) {j : ℕ} (jN : j ≤ N) :
    (olderBoard h H).ent i j = kernelEntry h.left h.span_left i j := by
  change cint (ent (cM h.left h.span_left)) (i : ℤ) ((N : ℤ) - j) = _
  unfold cint kernelEntry
  rw [ite_eq_left (by omega), Int.toNat_natCast, show ((N : ℤ) - j).toNat = N - j by omega]

/-- At the joint mixed direction `t = c`, the two moving entries and the fixed opening mate
are the same on two actual retained heads. At positive depth this is `eq:cell-last` on those
columns. At negative depth the two moving entries cross real before-cuts and the mate pads.
Depth zero, which would land on the opening row, is excluded. -/
theorem joint_at_retained_head_family (H : h.ReachLE c) {p T : ℕ}
    (p0 : 0 < p) (ec : ε < c) (cb : c < b) (pN : p + b + c ≤ N)
    (first : RetainedContact h p c) (next : RetainedContact h (p + b) c)
    (notOpening : c ≠ T + (b - (c - ε))) :
    let B := olderBoard h H
    let I : ℤ := (p : ℤ) + c - T + (c - ε : ℕ)
    let J : ℤ := (p : ℤ) + c
    B.ent (I - b) J = B.ent I (J + b) ∧
      B.ent I (J + b) = B.ent ((c : ℤ) - T - (b - (c - ε) : ℕ)) c := by
  let d : ℤ := (c : ℤ) - T - (b - (c - ε) : ℕ)
  have bb : 0 < b := by omega
  have d0 : d ≠ 0 := by dsimp [d]; omega
  change (olderBoard h H).ent ((p : ℤ) + c - T + (c - ε : ℕ) - b) ((p : ℤ) + c)
      = (olderBoard h H).ent ((p : ℤ) + c - T + (c - ε : ℕ)) ((p : ℤ) + c + b) ∧
    (olderBoard h H).ent ((p : ℤ) + c - T + (c - ε : ℕ)) ((p : ℤ) + c + b) =
      (olderBoard h H).ent d c
  rw [show (p : ℤ) + c - T + (c - ε : ℕ) - b = p + d by dsimp [d]; omega,
    show (p : ℤ) + c - T + (c - ε : ℕ) = p + b + d by dsimp [d]; omega]
  rcases lt_or_gt_of_ne d0 with neg | pos
  · have vanish : ∀ q : ℕ, 0 < q → q + c ≤ N → IsCut F (q - 1) →
        (olderBoard h H).ent ((q : ℤ) + d) ((q : ℤ) + c) = 0 := by
      intro q q0 qN cut
      by_cases pad : (q : ℤ) + d < 0
      · exact Slab.board_ent_outside (Or.inl pad)
      · have cross : CutOrPad F N ((q : ℤ) + d) ((q : ℤ) + c) :=
          .cross (q - 1) cut (by omega) (by omega) (by omega) (by omega)
        exact cross.zero H
    rw [show (p : ℤ) + b + d = ((p + b : ℕ) : ℤ) + d by push_cast; ring,
      show (p : ℤ) + c + b = ((p + b : ℕ) : ℤ) + c by push_cast; ring,
      vanish p p0 (by omega) first.cuts.1, vanish (p + b) (by omega) pN next.cuts.1,
      show (olderBoard h H).ent d c = 0 from (CutOrPad.pad (Or.inl neg) : CutOrPad F N d c).zero H]
    exact ⟨rfl, rfl⟩
  · have dc : d.toNat ≤ c := by dsimp [d]; omega
    have dz : 1 ≤ d.toNat := by omega
    have en : d = (d.toNat : ℤ) := by omega
    rw [en, show (p : ℤ) + (d.toNat : ℤ) = ((p + d.toNat : ℕ) : ℤ) by push_cast; ring,
      show (p : ℤ) + c = ((p + c : ℕ) : ℤ) by push_cast; ring,
      show (p : ℤ) + b + (d.toNat : ℤ) = ((p + b + d.toNat : ℕ) : ℤ) by push_cast; ring,
      show ((p + c : ℕ) : ℤ) + b = ((p + b + c : ℕ) : ℤ) by push_cast; ring]
    rw [olderBoard_entry H _ (by omega : p + c ≤ N), olderBoard_entry H _ pN,
      olderBoard_entry H _ (by omega : c ≤ N),
      (first.column d.toNat dz dc).1, (next.column d.toNat dz dc).1]
    exact ⟨rfl, rfl⟩

/-- Consequently both unassigned coefficients of the mixed bracket cancel on this actual
retained family; only the already known first coefficient remains. -/
theorem mixed_joint_cancel_on_retained_heads (H : h.ReachLE c) {p T : ℕ}
    (p0 : 0 < p) (ec : ε < c) (cb : c < b) (pN : p + b + c ≤ N)
    (first : RetainedContact h p c) (next : RetainedContact h (p + b) c)
    (notOpening : c ≠ T + (b - (c - ε))) (α Z D : HField) :
    let B := olderBoard h H
    let I : ℤ := (p : ℤ) + c - T + (c - ε : ℕ)
    let J : ℤ := (p : ℤ) + c
    (α + D) * B.ent (I - b) J - (Z + D) * B.ent I (J + b)
      + Z * B.ent ((c : ℤ) - T - (b - (c - ε) : ℕ)) c = α * B.ent (I - b) J := by
  dsimp only
  obtain ⟨a, b⟩ := joint_at_retained_head_family H p0 ec cb pN first next notOpening
  rw [← b, ← a]
  ring

private theorem older_arm_retained_eq (X : ZeroGridLive h φ b c ε L Φ)
    (h₀ : constantCoeff φ = 0) (h₁ : coeff 1 φ = 1)
    (flat : ∀ k, 2 ≤ k → k ≤ b → coeff k φ = 0)
    {a i u : ℕ} (ab : b ∣ a) (i0 : 0 < i) (fit : a + i + ε < N)
    (ib : ¬ b ∣ i) (lo : c - ε ≤ u) (hi : u < b) (inp : u < i + c) :
    (olderBoard h X.below).arm u (a + i) = (olderBoard h X.below).arm u i := by
  have width := X.width
  have cb := X.pitch
  have ib' : ¬ b ∣ a + i := fun v => ib ((Nat.dvd_add_right ab).1 v)
  change armF (ent h.xM) N c u (a + i) = armF (ent h.xM) N c u i
  unfold armF
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  rw [← physical_window_entries X.below h₀ h₁ flat (by omega) (by omega) (by omega),
    ← physical_window_entries X.below h₀ h₁ flat (by omega) (by omega) (by omega)]
  rw [show N + u - c - (a + i) = N - (a + i + c - u) by omega,
    show N + u - c - i = N - (i + c - u) by omega,
    X.lists (a + i) (a + i + c - u) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) ib',
    X.lists i (i + c - u) i0 (by omega) (by omega) (by omega) (by omega) (by omega) ib,
    show a + i + ε - (a + i + c - u) = u - (c - ε) by omega,
    show i + ε - (i + c - u) = u - (c - ε) by omega]
  obtain ⟨k, hk⟩ := ab
  rw [Nat.cast_add, hk, Nat.cast_mul, mul_comm (b : ℤ), add_comm ((k : ℤ) * b)]
  exact (X.periodic _).int_mul k i

/-- Compare two retained identities on the same original word. In the two-private case the
differentiated entries do not see angular spill, so their derivatives in the same direction
agree. The quadratic factors only use retained costs at most `c`, below the joint cost `b`.
`fitI` and `fitJ` concern just those quadratic arm arguments, not an assumed moving comparison. -/
theorem subtract_original_tests (X : ZeroGridLive h φ b c ε L Φ)
    (Ln : L ∣ N - c) (cL : c < L) (bL : b ≤ L) (cN : c ≤ N)
    (h₀ : constantCoeff φ = 0) (h₁ : coeff 1 φ = 1)
    (flat : ∀ k, 2 ≤ k → k ≤ b → coeff k φ = 0)
    {a i j t T : ℕ} (ab : b ∣ a) (ij : i + T + ε = j + t)
    (i0 : 0 < i) (j0 : 0 < j) (jfit : a + j < N)
    (fitI : a + i + ε < N) (fitJ : ε < j)
    (ip : ¬ b ∣ i) (jp : ¬ b ∣ N - (a + j))
    (t0 : 0 < t) (tN : t ≤ N) (tb : t ≤ b + ε) (grade : t - T < b) :
    let B := olderBoard h X.below
    let x : ℤ := (i : ℤ) + ε - t
    (∑ u ∈ range (N + ε + 1), retainedTerm B ε (c - ε) x T t i j u) =
      ∑ u ∈ range (N + ε + 1), retainedTerm B ε (c - ε) (x + a) T t (a + i) (a + j) u := by
  let B := olderBoard h X.below
  let x : ℤ := (i : ℤ) + ε - t
  have width := X.width
  have cb := X.pitch
  have jp₀ : ¬ b ∣ N - j := by
    intro d
    exact jp ((Nat.dvd_add_right ab).mp (by
      simpa only [show a + (N - (a + j)) = N - j by omega] using d))
  have ip' : ¬ b ∣ a + i := fun d => ip ((Nat.dvd_add_right ab).mp d)
  have val : ent h.xM i (N - j) = ent h.xM (a + i) (N - (a + j)) := by
    by_cases neg : t < T
    · have old : ∀ r s, r ≤ N → s ≤ N → r + s < N - ε → ¬ b ∣ r → ent h.xM r s = 0 := by
        intro r s rN sN rs rp
        by_contra ne
        exact rp (X.grid.trans (X.old r s rN sN rs (by
          rwa [physical_window_entries X.below h₀ h₁ flat rN sN (by omega)])).1)
      rw [old i _ (by omega) (by omega) (by omega) ip,
        old (a + i) _ (by omega) (by omega) (by omega) ip']
    · let k := c - ε + (t - T)
      have cost : i + (N - j) = N - c + k := by dsimp [k]; omega
      have cost' : a + i + (N - (a + j)) = N - c + k := by dsimp [k]; omega
      rw [← physical_two_private X Ln cL cN h₀ h₁ flat (by omega) (by omega) cost
          (by dsimp [k]; omega) ip jp₀,
        ← physical_two_private X Ln cL cN h₀ h₁ flat (by omega) (by omega) cost'
          (by dsimp [k]; omega) ip' jp]
      rw [X.lists i j i0 (by omega) j0 (by omega) (by omega) (by omega) ip,
        X.lists (a + i) (a + j) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) ip', show a + i + ε - (a + j) = i + ε - j by omega]
      obtain ⟨q, hq⟩ := ab
      rw [Nat.cast_add, hq, Nat.cast_mul, mul_comm (b : ℤ), add_comm ((q : ℤ) * b)]
      exact ((X.periodic _).int_mul q i).symm
  have der : B.deriv i (N - j) (N - t) = B.deriv (a + i) (N - (a + j)) (N - t) := by
    let w := fun u => ent (hankelInv N (wS h.left)) u (N - t)
    change (∑ u ∈ Ico 1 N, w u * dh u.toPNat' (ent h.xM i (N - j))) =
      ∑ u ∈ Ico 1 N, w u * dh u.toPNat' (ent h.xM (a + i) (N - (a + j)))
    rw [val]
  have quad : quadPart B.X i (N - j) (N - t) = quadPart B.X (a + i) (N - (a + j)) (N - t) := by
    by_cases high : 2 * c < T + ε
    · rw [B.quadPart_eq_zero (by change i + (N - j) + (N - t) + 2 * c < 2 * N; omega),
        B.quadPart_eq_zero (by change a + i + (N - (a + j)) + (N - t) + 2 * c < 2 * N; omega)]
    let k := 2 * c - T - ε
    let r := c - ε
    rw [Slab.quadPart_arms B (N := k)
      (by change i + (N - j) + (N - t) + 2 * c = k + 2 * N; dsimp [k]; omega),
      Slab.quadPart_arms B (N := k)
        (by change a + i + (N - (a + j)) + (N - t) + 2 * c = k + 2 * N; dsimp [k]; omega)]
    congr 1
    refine sum_congr rfl fun u hu => ?_
    rw [mem_range] at hu
    have zeros : ∀ w < r, B.arm w i = 0 ∧ B.arm w (a + i) = 0 ∧
        B.arm w (N - j) = 0 ∧ B.arm w (N - (a + j)) = 0 ∧ B.arm w (N - t) = 0 := by
      intro w wr
      exact ⟨older_arm_private X h₀ h₁ cN flat (by omega) ip wr,
        older_arm_private X h₀ h₁ cN flat (by omega) ip' wr,
        older_arm_private X h₀ h₁ cN flat (by omega) jp₀ wr,
        older_arm_private X h₀ h₁ cN flat (by omega) jp wr,
        older_arm_direction X h₀ h₁ bL flat tN tb wr⟩
    by_cases old : u < r
    · obtain ⟨a, b, c, d, -⟩ := zeros u old
      simp [a, b, c, d]
    by_cases old' : k - u < r
    · obtain ⟨_, _, c, d, e⟩ := zeros (k - u) old'
      simp [c, d, e]
    have small : u ≤ c ∧ k - u ≤ c := by dsimp [k, r] at *; omega
    have eqI : ∀ w, r ≤ w → w ≤ c → B.arm w i = B.arm w (a + i) := fun w lo hi =>
      (older_arm_retained_eq X h₀ h₁ flat ab i0 fitI ip lo (by omega) (by omega)).symm
    have eqJ : ∀ w, r ≤ w → w ≤ c → B.arm w (N - j) = B.arm w (N - (a + j)) := by
      intro w lo hi
      have t := older_arm_retained_eq X h₀ h₁ flat (a := a) (i := N - (a + j))
        ab (by omega) (by omega) jp lo (by omega) (by omega)
      rwa [show a + (N - (a + j)) = N - j by omega] at t
    rw [eqI u (by omega) small.1, eqJ u (by omega) small.1, eqJ (k - u) (by omega) small.2]
  have eq₁ := zero_grid_retained_identity X h₀ h₁ cN bL flat (x := x) (T := T)
    (I := i) (J := j) (t := t) (by dsimp [x]; omega) (by dsimp [x]; omega)
    (by omega) (by omega) t0 tN tb ip jp₀
  have eq₂ := zero_grid_retained_identity X h₀ h₁ cN bL flat (x := x + a) (T := T)
    (I := a + i) (J := a + j) (t := t) (by dsimp [x]; omega) (by dsimp [x]; omega)
    (by omega) (by omega) t0 tN tb ip' jp
  change B.deriv i (N - j) (N - t) = _ + quadPart B.X i (N - j) (N - t) at eq₁
  change B.deriv (a + i) (N - (a + j)) (N - t) = _ +
    quadPart B.X (a + i) (N - (a + j)) (N - t) at eq₂
  rw [der, eq₂, ← quad] at eq₁
  exact (add_right_cancel eq₁).symm

/-- The two moving terms after removal of the literally fixed end positions. -/
noncomputable def movingTerm (B : Board HField) (ε r : ℕ) (x : ℤ)
    (t I J u : ℕ) : HField :=
  (B.arm (r + u) I + B.arm (r + u) (B.l - t)) * B.ent (x - u) J
    - (B.arm (r + u) (B.l - J) + B.arm (r + u) (B.l - t)) *
      B.ent I ((J : ℤ) + t - ε + u)

private theorem older_zero_row (H : h.ReachLE c) {j : ℤ} (jN : j ≤ N) :
    (olderBoard h H).ent 0 j = 0 := by
  change cint (ent (cM h.left h.span_left)) 0 ((N : ℤ) - j) = 0
  unfold cint
  rw [ite_eq_left (by omega), Int.toNat_zero]
  exact ent_cM_row_zero _ _ _

private theorem older_zero_terminal (H : h.ReachLE c) {i : ℤ} (i0 : 0 ≤ i) :
    (olderBoard h H).ent i N = 0 := by
  change cint (ent (cM h.left h.span_left)) i ((N : ℤ) - N) = 0
  unfold cint
  rw [sub_self, ite_eq_left (by omega), Int.toNat_zero]
  exact ent_cM_col_zero _ _ _

/-- Removal of the two fixed terms in the range `c - ε + (t - T) ≤ b`.
At and past the fixed-end depth the terms clip or hit a true zero axis; below it the paid arm
values are physically the same. This leaves just the actual moving terms, with no assumption on
the unknown joint coefficient. -/
theorem subtract_original_moving_tests (X : ZeroGridLive h φ b c ε L Φ)
    (Ln : L ∣ N - c) (cL : c < L) (bL : b ≤ L) (cN : c ≤ N)
    (h₀ : constantCoeff φ = 0) (h₁ : coeff 1 φ = 1)
    (flat : ∀ k, 2 ≤ k → k ≤ b → coeff k φ = 0)
    {a i j t T : ℕ} (ab : b ∣ a) (ij : i + T + ε = j + t)
    (i0 : 0 < i) (j0 : 0 < j) (jfit : a + j < N)
    (fitI : a + i + ε < N) (fitJ : ε < j)
    (ip : ¬ b ∣ i) (jp : ¬ b ∣ N - (a + j))
    (t0 : 0 < t) (tN : t ≤ N) (tb : t ≤ b + ε) (grade : t - T < b)
    (fixed : c - ε + (t - T) ≤ b) :
    let B := olderBoard h X.below
    let x : ℤ := (i : ℤ) + ε - t
    (∑ u ∈ range (N + ε + 1), movingTerm B ε (c - ε) x t i j u) =
      ∑ u ∈ range (N + ε + 1), movingTerm B ε (c - ε) (x + a) t (a + i) (a + j) u := by
  let B := olderBoard h X.below
  let x : ℤ := (i : ℤ) + ε - t
  let r := c - ε
  have ec := X.width
  let fixedTerm := fun I J u =>
    B.arm (r + u) (N - J) * B.ent ((t : ℤ) - T - u) t
      - B.arm (r + u) I * B.ent ((N : ℤ) - t) ((N : ℤ) - t + T + u)
  have same : ∀ u, fixedTerm i j u = fixedTerm (a + i) (a + j) u := by
    intro u
    rcases lt_trichotomy (T + u) t with inside | ax | beyond
    · have lo : r ≤ r + u := Nat.le_add_right _ _
      have hi : r + u < b := by dsimp [r] at *; omega
      have iFit : r + u < i + c := by dsimp [r]; omega
      have jFit : r + u < (N - (a + j)) + c := by dsimp [r]; omega
      have openEq := older_arm_retained_eq X h₀ h₁ flat ab i0 fitI ip lo hi iFit
      have closeEq := older_arm_retained_eq X h₀ h₁ flat (a := a) (i := N - (a + j))
        ab (by omega) (by omega) jp lo hi jFit
      rw [show a + (N - (a + j)) = N - j by omega] at closeEq
      dsimp only [fixedTerm]
      rw [closeEq, openEq]
    · have openZero : B.ent ((t : ℤ) - T - u) t = 0 := by
        rw [show (t : ℤ) - T - u = 0 by omega]
        exact older_zero_row X.below (by omega)
      have closeZero : B.ent ((N : ℤ) - t) ((N : ℤ) - t + T + u) = 0 := by
        rw [show (N : ℤ) - t + T + u = N by omega]
        exact older_zero_terminal X.below (by omega)
      simp [fixedTerm, openZero, closeZero]
    · have openZero : B.ent ((t : ℤ) - T - u) t = 0 :=
        Slab.board_ent_outside (Or.inl (by omega))
      have closeZero : B.ent ((N : ℤ) - t) ((N : ℤ) - t + T + u) = 0 :=
        Slab.board_ent_outside (Or.inr (by omega))
      simp [fixedTerm, openZero, closeZero]
  have f : ∀ I J (y : ℤ) u, retainedTerm B ε r y T t I J u =
      movingTerm B ε r y t I J u + fixedTerm I J u := by
    intro I J y u
    dsimp only [retainedTerm, movingTerm, fixedTerm, B, olderBoard, Coequal.board]
    ring
  have raw := subtract_original_tests X Ln cL bL cN h₀ h₁ flat ab ij i0 j0 jfit fitI fitJ
    ip jp t0 tN tb grade
  change (∑ u ∈ range (N + ε + 1), retainedTerm B ε r x T t i j u) =
    ∑ u ∈ range (N + ε + 1), retainedTerm B ε r (x + a) T t (a + i) (a + j) u at raw
  simp only [f, sum_add_distrib, ← same] at raw
  exact add_right_cancel raw

end SkewExistenceAyb.ShortReturn
