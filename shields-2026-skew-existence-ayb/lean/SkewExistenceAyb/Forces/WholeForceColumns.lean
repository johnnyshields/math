/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.TopConditions
import SkewExistenceAyb.Forces.CloseSpacing

/-!
# The placed columns and gaps of `lem:whole-force`

A gap at level `i` starts at the actual date `R_i + dist` of the initial word. Its support,
heat tests, and low-letter unit come from the two cuts, not from a putative force setting.
The free column is continued on the common slab at relative date `c + dist`. The row
`c - R_i` translates the former date to the latter (`eq:ending-line`, `eq:force-functional`).
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
open PowerSeries (coeff)

variable {A : Diagram} {N G n M : ℕ}

/-- The physical interval `[s, s + m]` between two actual cuts. -/
structure CutGap (A : Diagram) (s m : ℕ) : Prop where
  pos : 0 < s
  before : IsCut A (s - 1)
  after : IsCut A (s + m)

/-- The actual weak mask on the placed interval. -/
noncomputable def CutGap.mask {s m : ℕ} (W : CutGap A s m) (hA : IsConnectedSkew A) :
    WeakMask m := gapMask hA W.pos W.before W.after

/-- The initial unit continues across a placed gap, including its genuine last test. -/
theorem CutGap.unit_continues {s m : ℕ} (W : CutGap A s m) (hA : IsConnectedSkew A) :
    (∀ x : Fin (m + 1), x ∉ (W.mask hA).S → coeff (s + x.val) (uS hA) = 0) ∧
    (∀ p ∈ (W.mask hA).P, coeff (s + p.val) (hS * uS hA) = 0) := by
  constructor
  · intro x hx
    rw [uS, PowerSeries.coeff_mk]
    exact (isInput_uA hA).support _ fun hx' => hx (mem_filter.2 ⟨mem_univ _, hx'⟩)
  · intro p hp
    rw [coeff_hS_mul_uS]
    exact vA_test hA (mem_filter.1 hp).2 (by have := W.after.1; have := p.isLt; omega)

/-- **`eq:force-functional` from actual placements.** The levels are indexed by `Icc j k`;
`R i` are the successive remainders. The two windows agree on their slab labels, and the
chronological support of the measured column stops at the first post `col + dist`.
The gaps at `R i + dist` and the slab at `G + col + dist` are the masks of the word itself. -/
theorem top_of_placed_column (hA : IsConnectedSkew A) (hN : span A = N)
    (head : CutGap A G n) (initial : IsCut A n) (col : Fin (n + 1))
    {j k dist : ℕ} (jk : j ≤ k) (dist0 : 0 < dist) (R : ℕ → ℕ)
    (bounds : ∀ i ∈ Icc j k, R i ≤ col.val)
    (incr : ∀ i ∈ Icc j k, ∀ l ∈ Icc j k, i < l → R i < R l)
    (gaps : ∀ i ∈ Icc j k, CutGap A (R i + dist) M)
    (slab : CutGap A (G + (col.val + dist)) M) (fits : col.val + dist + M ≤ n)
    (sameY : ∀ x ≤ M, (G + (col.val + dist) + x ∈ boundaryY A ↔
      col.val + dist + x ∈ boundaryY A))
    (sameX : ∀ x ≤ M, (G + (col.val + dist) + x ∈ boundaryX A ↔
      col.val + dist + x ∈ boundaryX A))
    (post : columnDifference hA hN G n col (col.val + dist) ≠ 0)
    (top : columnDifference hA hN G n col (col.val - R k) ≠ 0)
    (least : ∀ y < col.val - R k, columnDifference hA hN G n col y = 0)
    (chain : ∀ y, col.val - R k ≤ y → y < col.val + dist →
      (∀ i ∈ Icc j k, col.val - R i ≠ y) → columnDifference hA hN G n col y = 0)
    (w : Fin (M + 1)) :
    ∑ i ∈ (Icc j k).attach,
      columnDifference hA hN G n col (col.val - R i.val) /
          columnDifference hA hN G n col (col.val - R k) *
        ∑ l : Fin (M + 1),
          (((gaps i.val i.property).mask hA).stopPostRow (uS hA) w
              (columnRatio (columnDifference hA hN G n col) (col.val + dist) w.val) l -
            (slab.mask hA).stopPostRow (uS hA) w
              (columnRatio (columnDifference hA hN G n col) (col.val + dist) w.val) l) *
            postForce (uS hA) (R i.val + dist) l.val = 0 := by
  classical
  let gap : ℕ → WeakMask M := fun i => if hi : i ∈ Icc j k then (gaps i hi).mask hA else slab.mask hA
  have hk : k ∈ Icc j k := mem_Icc.2 ⟨jk, le_rfl⟩
  have dates : ∀ i ∈ Icc j k, col.val + dist - (col.val - R i) = R i + dist := by
    intro i hi
    have := bounds i hi
    omega
  have rows : ∀ i ∈ Icc j k, col.val - R k ≤ col.val - R i ∧ col.val - R i < col.val + dist := by
    intro i hi
    have le : R i ≤ R k := by
      rcases eq_or_lt_of_le (mem_Icc.1 hi).2 with rfl | lt
      · exact le_rfl
      · exact (incr i hi k hk lt).le
    omega
  have inj : Set.InjOn (fun i => col.val - R i) (Icc j k : Finset ℕ) := by
    intro i hi l hl e
    have bi := bounds i hi
    have bl := bounds l hl
    change col.val - R i = col.val - R l at e
    have eq : R i = R l := by omega
    rcases lt_trichotomy i l with lt | rfl | lt
    · exact (ne_of_lt (incr i hi l hl lt) eq).elim
    · rfl
    · exact (ne_of_lt (incr l hl i hi lt) eq.symm).elim
  have gap_eq (i : ℕ) (hi : i ∈ Icc j k) : gap i = (gaps i hi).mask hA :=
    dite_eq_left hi
  have key := top_of_word (T := col.val + dist) hA hN head.pos head.before head.after
    (hN ▸ head.after.1) initial col fits slab.before slab.after (by omega) sameY sameX
    (Icc j k) (fun i => col.val - R i) k hk rows inj post top least chain gap
    (fun i hi => by
      rw [dates i hi, gap_eq i hi]
      exact ((gaps i hi).unit_continues hA).1)
    (fun i hi => by
      rw [dates i hi, gap_eq i hi]
      exact ((gaps i hi).unit_continues hA).2) w
  rw [← sum_attach] at key
  refine (sum_congr rfl fun i _ => ?_).trans key
  rw [dates i.val i.property, gap_eq i.val i.property]
  rfl

/-- The top ending of `eq:ending-line` on the actual head and initial masks. The retained
off-column comparisons are the input from `prop:closing-column`; they give the one-gain bound
here, rather than assuming that bound or the union's excess. -/
theorem ending_of_placed_column (hA : IsConnectedSkew A) (hN : span A = N)
    {c j k : ℕ} (head : CutGap A G c) (initial : IsCut A c) (R : ℕ → ℕ)
    (mono : ∀ h, j ≤ h → h ≤ k → R h ≤ R k)
    (inj : ∀ h i, j ≤ h → h ≤ k → j ≤ i → i ≤ k → R h = R i → h = i)
    (room : R k < c - R k)
    (visible : ∀ i l : Fin (c + 1), i ≤ l → i ≠ 0 → l ≠ Fin.last c →
      kernelEntry hA hN (G + i.val) (G + l.val) = kernelEntry hA hN i.val l.val)
    (lead : columnDifference hA hN G c (Fin.last c) (c - R k) ≠ 0)
    (least : ∀ y < c - R k, columnDifference hA hN G c (Fin.last c) y = 0)
    (chain : ∀ y, c - R k ≤ y → y ≤ c → (∀ h, j ≤ h → h ≤ k → c - R h ≠ y) →
      columnDifference hA hN G c (Fin.last c) y = 0) :
    ∃ E : Ending (uS hA) (fun h => columnDifference hA hN G c (Fin.last c) (c - R h)) R j k,
      E.S = window (gapS A 0 c ∪ gapS A G c) (c - R k) (R k) ∧
        E.P = window (gapP A 0 c ∩ gapP A G c) (c - R k) (R k) := by
  let C := columnDifference hA hN G c (Fin.last c)
  have GC : G + c < N := hN ▸ head.after.1
  have gain := gain_of_column_differences hA hN head.pos head.before head.after GC initial
    (Fin.last c) visible
  obtain ⟨u0, mem, total⟩ := initial_window hA initial
  have excess := top_excess total u0 mem gain room
  let series : PowerSeries HField := PowerSeries.mk C
  obtain ⟨d, hd, product⟩ := column_differences hA hN head.pos head.before head.after GC initial
    (Fin.last c) series (fun y => by
      change coeff y.val (PowerSeries.mk C) = _
      rw [PowerSeries.coeff_mk]
      exact ite_eq_left (Nat.lt_succ_iff.1 y.isLt))
  have hd' : d ∈ homog (gapS A 0 c ∪ gapS A G c) (gapP A 0 c ∩ gapP A G c) := by
    refine ⟨fun x hx => hd.1 x ?_, fun p hp => hd.2 p (by rwa [inter_comm] at hp)⟩
    intro hs
    rcases mem_union.1 hs with h | h
    · exact hx (mem_union_right _ h)
    · exact hx (mem_union_left _ (mem_filter.2 ⟨mem_univ _, by
        rw [zero_add]
        exact (mem_filter.1 h).2.1⟩))
  exact top_ending R C mono inj (by omega) le_rfl lead chain least (uS hA) series u0
    (fun _ _ => PowerSeries.coeff_mk _ _) hd' product excess

/-- The coefficients of `eq:ending-line` are low at a strictly later fresh date.
The initial unit is controlled by the physical cut after `R i`, the head-one ending by its
excess-one solve. -/
theorem ending_ratios_before_gap (hA : IsConnectedSkew A) {R : ℕ → ℕ} {j i dist : ℕ}
    {c : ℕ → HField} (E : Ending (uS hA) c R j i) (cut : IsCut A (R i))
    (dist0 : 0 < dist) (le : ∀ h ∈ Icc j i, R h ≤ R i)
    (inj : Set.InjOn R (Icc j i : Finset ℕ)) (h : ℕ) (hi : h ∈ Icc j i) :
    c h / c i ∈ lettersBefore (R i + dist) := by
  have uv : coeff 0 (uS hA) = 1 := by rw [uS, PowerSeries.coeff_mk, uA_zero]
  have lowV : ∀ t < R i + 1, coeff t E.V ∈ lettersBefore (R i + 1) := by
    intro t ht
    exact homog_low E.excess E.mem (by simpa only [vec, Fin.val_zero] using E.head) ⟨t, ht⟩
  have pos : R i + 1 ≤ R i + dist := by omega
  -- Read the ending polynomial through `R i`, before extending it on the common continuation.
  exact lettersBefore_mono pos (ratio_low_of_line (Icc j i) (fun h => c h / c i)
    (fun h => R h + 1) (R i + 1) (fun h hh => Nat.succ_le_succ (le h hh))
    (fun _ _ => Nat.succ_pos _) (fun _ hx _ hy e => inj hx hy (Nat.succ_injective e))
    (uS hA) E.V uv
    (fun t ht => unit_low_of_cut hA cut t (by omega))
    lowV (by simpa only [Nat.add_sub_add_right] using E.line) h hi)

/-- Agreement through the first `a` coefficients extends through a common whole weak piece:
the difference, shifted by `a`, has zero incoming load and solves the square homogeneously. -/
theorem extend_on_weak_piece (W : WeakMask M) {a : ℕ} {v V : PowerSeries HField}
    (pre : PowerSeries.X ^ a ∣ v - V)
    (supp : ∀ x : Fin (M + 1), x ∉ W.S → coeff (a + x.val) v = 0 ∧ coeff (a + x.val) V = 0)
    (tests : ∀ p ∈ W.P, coeff (a + p.val) (hS * v) = 0 ∧ coeff (a + p.val) (hS * V) = 0) :
    PowerSeries.X ^ (a + (M + 1)) ∣ v - V := by
  obtain ⟨d, diff⟩ := pre
  have shift (t : ℕ) : coeff (a + t) (v - V) = coeff t d := by
    rw [diff, add_comm, PowerSeries.coeff_X_pow_mul]
  have heatShift (t : ℕ) : coeff (a + t) (hS * (v - V)) = coeff t (hS * d) := by
    rw [diff, mul_left_comm, add_comm, PowerSeries.coeff_X_pow_mul]
  have zero : vec M d = 0 := by
    refine eq_zero_of_paddedInverse W.isPaddedInverse _ (fun x hx => ?_) (fun p hp => ?_)
    · have h := supp x hx
      change coeff x.val d = 0
      rw [← shift, map_sub, h.1, h.2, sub_self]
    · have h := tests p hp
      rw [heatSquare_eq_toep, toep_mulVec_vec]
      change coeff p.val (hS * d) = 0
      rw [← heatShift, mul_sub, map_sub, h.1, h.2, sub_self]
  rw [diff, pow_add]
  refine mul_dvd_mul_left _ (PowerSeries.X_pow_dvd_iff.2 fun t ht => ?_)
  exact congrFun zero (⟨t, ht⟩ : Fin (M + 1))

/-- A measured column supplies the continued input on a real window where both copies have the
same labels. The initial homogeneous signal is measured at the last nonzero ending row `A₀`. -/
private theorem column_solves_common_piece {ℓ T A₀ : ℕ} (hA : IsConnectedSkew A)
    (hN : span A = N) (head : CutGap A G n) (initial : IsCut A n) (col : Fin (n + 1))
    (W : CutGap A (G + T) ℓ) (fit : T + ℓ ≤ n) (row : A₀ ≤ T)
    (sameY : ∀ x ≤ ℓ, (G + T + x ∈ boundaryY A ↔ T + x ∈ boundaryY A))
    (sameX : ∀ x ≤ ℓ, (G + T + x ∈ boundaryX A ↔ T + x ∈ boundaryX A))
    (lead : columnDifference hA hN G n col A₀ ≠ 0)
    (least : ∀ y < A₀, columnDifference hA hN G n col y = 0) :
    let C := columnDifference hA hN G n col
    let v := uS hA * PowerSeries.mk (fun t => C (A₀ + t) / C A₀)
    (∀ x : Fin (ℓ + 1), x ∉ (W.mask hA).S → coeff (T - A₀ + x.val) v = 0) ∧
    (∀ p ∈ (W.mask hA).P, coeff (T - A₀ + p.val) (hS * v) = 0) := by
  let C := columnDifference hA hN G n col
  let Θ : PowerSeries HField := PowerSeries.mk fun t => C (A₀ + t) / C A₀
  let B : PowerSeries HField := PowerSeries.mk C
  have split : B = PowerSeries.C (C A₀) * PowerSeries.X ^ A₀ * Θ := by
    ext t
    change coeff t (PowerSeries.mk C) = _
    rw [PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs with ht
    · change C t = C A₀ * coeff (t - A₀) (PowerSeries.mk fun k => C (A₀ + k) / C A₀)
      rw [PowerSeries.coeff_mk, Nat.add_sub_cancel' ht, mul_div_cancel₀ _ lead]
    · rw [show C t = 0 from least t (by omega), mul_zero]
  obtain ⟨d, hd, eq⟩ := column_differences hA hN head.pos head.before head.after
    (hN ▸ head.after.1) initial col B (fun y => by
      change coeff y.val (PowerSeries.mk C) = _
      rw [PowerSeries.coeff_mk]
      exact ite_eq_left (Nat.lt_succ_iff.1 y.isLt))
  obtain ⟨S, P⟩ := slab_containments (G := G) (n := n) fit sameY sameX
  exact slab_of_window hd (uS hA) Θ B (C A₀) lead split eq row fit (W.mask hA) S P

/-- **`eq:ending-line` on the common beginning before the fresh date.** The input `v`
agrees with the head-one ending through `R k` and solves the real following weak piece.
Each translated unit solves the same piece using the actual initial word at `R i + 1`.
The earlier force is kept on both sides of the continuation. -/
theorem Ending.continue_on_piece (hA : IsConnectedSkew A) {R : ℕ → ℕ} {j k : ℕ}
    {c : ℕ → HField} (E : Ending (uS hA) c R j k) (v : PowerSeries HField)
    (cap : PowerSeries.X ^ (R k + 1) ∣ v - E.V)
    (le : ∀ i ∈ Icc j k, R i ≤ R k) (W : WeakMask M)
    (support : ∀ x : Fin (M + 1), x ∉ W.S → coeff (R k + 1 + x.val) v = 0)
    (tests : ∀ p ∈ W.P, coeff (R k + 1 + p.val) (hS * v) = 0)
    (pieces : ∀ i ∈ Icc j k, CutGap A (R i + 1) M)
    (inputs : ∀ i hi, ((pieces i hi).mask hA).S ⊆ W.S)
    (heatTests : ∀ i hi, W.P ⊆ ((pieces i hi).mask hA).P) :
    PowerSeries.X ^ (R k + 1 + (M + 1)) ∣ v - uS hA *
      ∑ i ∈ Icc j k, PowerSeries.C (c i / c k) * PowerSeries.X ^ (R k - R i) := by
  set Q := ∑ i ∈ Icc j k, PowerSeries.C (c i / c k) * PowerSeries.X ^ (R k - R i)
  have pre : PowerSeries.X ^ (R k + 1) ∣ v - uS hA * Q := by
    have e : v - uS hA * Q = (v - E.V) + (E.V - uS hA * Q) := by ring
    rw [e]
    exact dvd_add cap E.line
  have shifted (f : PowerSeries HField) (x : ℕ) :
      coeff (R k + 1 + x) (f * Q) = ∑ i ∈ Icc j k, (c i / c k) * coeff (R i + 1 + x) f := by
    rw [mul_sum, map_sum]
    refine sum_congr rfl fun i hi => ?_
    have := le i hi
    rw [mul_left_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
      ite_eq_left (by omega), show R k + 1 + x - (R k - R i) = R i + 1 + x by omega]
  refine extend_on_weak_piece W pre (fun x hx => ⟨support x hx, ?_⟩)
    (fun p hp => ⟨tests p hp, ?_⟩)
  · rw [shifted]
    exact sum_eq_zero fun i hi => by
      rw [((pieces i hi).unit_continues hA).1 x (fun h => hx (inputs i hi h)), mul_zero]
  · rw [← mul_assoc, shifted]
    exact sum_eq_zero fun i hi => by
      rw [((pieces i hi).unit_continues hA).2 p (heatTests i hi hp), mul_zero]

/-- The common weak portion immediately after the capped ending and before the fresh position.
The matching is on the actual labels and all copies have both cuts. An empty common portion
(`dist = 1`) needs no `CommonEndingPiece`. -/
structure CommonEndingPiece (A : Diagram) (G col : ℕ) (R : ℕ → ℕ) (j k dist : ℕ) : Prop where
  long : 2 ≤ dist
  head : CutGap A (G + (col + 1)) (dist - 2)
  copies : ∀ i ∈ Icc j k, CutGap A (R i + 1) (dist - 2)
  sameY : ∀ x ≤ dist - 2, (G + (col + 1) + x ∈ boundaryY A ↔ col + 1 + x ∈ boundaryY A)
  sameX : ∀ x ≤ dist - 2, (G + (col + 1) + x ∈ boundaryX A ↔ col + 1 + x ∈ boundaryX A)
  copyY : ∀ i ∈ Icc j k, ∀ x ≤ dist - 2,
    (R i + 1 + x ∈ boundaryY A ↔ G + (col + 1) + x ∈ boundaryY A)
  copyX : ∀ i ∈ Icc j k, ∀ x ≤ dist - 2,
    (R i + 1 + x ∈ boundaryX A ↔ G + (col + 1) + x ∈ boundaryX A)

private theorem column_series_agree_cap (u : PowerSeries HField) {A₀ j k col : ℕ}
    (R : ℕ → ℕ) (C : ℕ → HField) (row : A₀ = col - R k) (fits : A₀ + R k = col)
    (le : ∀ i ∈ Icc j k, R i ≤ R k) (inj : Set.InjOn R (Icc j k : Finset ℕ))
    (chain : ∀ y, A₀ ≤ y → y ≤ col → (∀ i ∈ Icc j k, col - R i ≠ y) → C y = 0) :
    PowerSeries.X ^ (R k + 1) ∣
      u * PowerSeries.mk (fun t => C (A₀ + t) / C A₀) -
        u * ∑ i ∈ Icc j k, PowerSeries.C (C (col - R i) / C A₀) * PowerSeries.X ^ (R k - R i) := by
  rw [← mul_sub]
  refine Dvd.dvd.mul_left (PowerSeries.X_pow_dvd_iff.2 fun t ht => ?_) _
  rw [map_sub, sub_eq_zero, PowerSeries.coeff_mk, map_sum]
  by_cases hit : ∃ i ∈ Icc j k, col - R i = A₀ + t
  · obtain ⟨i, hi, e⟩ := hit
    have li := le i hi
    rw [sum_eq_single i]
    · rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_left (by omega), e]
    · intro h hh ne
      rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right]
      intro hj
      have lh := le h hh
      exact ne (inj hh hi (by omega))
    · exact fun h => (h hi).elim
  · rw [chain _ (by omega) (by omega) (fun i hi e => hit ⟨i, hi, e⟩), zero_div, sum_eq_zero]
    intro i hi
    rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right]
    intro e
    have li := le i hi
    exact hit ⟨i, hi, by omega⟩

/-- Extend the measured top ending through the actual common weak beginning. The raw support law
is used only through the closing column, not on any rows past it. -/
theorem ending_line_to_fresh (hA : IsConnectedSkew A) (hN : span A = N)
    (head : CutGap A G n) (initial : IsCut A n) (col : Fin (n + 1))
    {j k dist : ℕ} (R : ℕ → ℕ)
    (E : Ending (uS hA) (fun i => columnDifference hA hN G n col (col.val - R i)) R j k)
    (bound : R k ≤ col.val) (le : ∀ i ∈ Icc j k, R i ≤ R k)
    (inj : Set.InjOn R (Icc j k : Finset ℕ))
    (room : col.val + dist ≤ n)
    (lead : columnDifference hA hN G n col (col.val - R k) ≠ 0)
    (least : ∀ y < col.val - R k, columnDifference hA hN G n col y = 0)
    (capped : ∀ y, col.val - R k ≤ y → y ≤ col.val →
      (∀ i ∈ Icc j k, col.val - R i ≠ y) → columnDifference hA hN G n col y = 0)
    (pieces : dist = 1 ∨ CommonEndingPiece A G col.val R j k dist) :
    let C := columnDifference hA hN G n col
    let v := uS hA * PowerSeries.mk (fun t => C (col.val - R k + t) / C (col.val - R k))
    PowerSeries.X ^ (R k + dist) ∣ v - uS hA *
      ∑ i ∈ Icc j k, PowerSeries.C (C (col.val - R i) / C (col.val - R k)) *
        PowerSeries.X ^ (R k - R i) := by
  let C := columnDifference hA hN G n col
  let v := uS hA * PowerSeries.mk (fun t => C (col.val - R k + t) / C (col.val - R k))
  have line := column_series_agree_cap (uS hA) R C rfl (Nat.sub_add_cancel bound) le inj capped
  rcases pieces with rfl | P
  · exact line
  have cap : PowerSeries.X ^ (R k + 1) ∣ v - E.V := by
    have eq : v - E.V = (v - uS hA *
        ∑ i ∈ Icc j k, PowerSeries.C (C (col.val - R i) / C (col.val - R k)) *
          PowerSeries.X ^ (R k - R i)) - (E.V - uS hA *
        ∑ i ∈ Icc j k, PowerSeries.C (C (col.val - R i) / C (col.val - R k)) *
          PowerSeries.X ^ (R k - R i)) := by ring
    rw [eq]
    exact dvd_sub line E.line
  have sol := column_solves_common_piece hA hN head initial col P.head (by have := P.long; omega)
    (show col.val - R k ≤ col.val + 1 by omega) P.sameY P.sameX lead least
  have date : col.val + 1 - (col.val - R k) = R k + 1 := by omega
  rw [date] at sol
  have later := E.continue_on_piece hA v cap le (P.head.mask hA) sol.1 sol.2 P.copies
    (fun i hi x hx => mem_filter.2 ⟨mem_univ _, (P.copyY i hi _ (by have := x.isLt; omega)).1
      (mem_filter.1 hx).2⟩)
    (fun i hi x hx => mem_filter.2 ⟨mem_univ _, (P.copyX i hi _ (by have := x.isLt; omega)).2
      (mem_filter.1 hx).2⟩)
  have distance : R k + 1 + (dist - 2 + 1) = R k + dist := by have := P.long; omega
  rwa [distance] at later

private theorem top_field_of_continued_ending (F : ForceData M)
    (hA : IsConnectedSkew A) (hN : span A = N)
    (head : CutGap A G n) (initial : IsCut A n) (col : Fin (n + 1))
    (unit : F.unit = uS hA)
    (slab : CutGap A (G + (col.val + F.dist)) M) (slabEq : F.slab = slab.mask hA)
    (fit : col.val + F.dist + M ≤ n)
    (sameY : ∀ x ≤ M, (G + (col.val + F.dist) + x ∈ boundaryY A ↔
      col.val + F.dist + x ∈ boundaryY A))
    (sameX : ∀ x ≤ M, (G + (col.val + F.dist) + x ∈ boundaryX A ↔
      col.val + F.dist + x ∈ boundaryX A))
    (dated : ∀ i ∈ Icc F.level F.data.k, CutGap A (F.date i) M)
    (gapEq : ∀ i hi, F.gap i = (dated i hi).mask hA)
    (C : ℕ → HField) (actual : C = columnDifference hA hN G n col)
    (w : Fin (M + 1)) (alpha : F.α w.val = columnRatio C (col.val + F.dist) w.val)
    (post : C (col.val + F.dist) ≠ 0)
    (least : ∀ y < col.val - F.data.rem (F.data.t F.data.k), C y = 0)
    (lead : C (col.val - F.data.rem (F.data.t F.data.k)) ≠ 0)
    (bound : F.data.rem (F.data.t F.data.k) ≤ col.val)
    (mono : ∀ i ∈ Icc F.level F.data.k, F.date i ≤ F.date F.data.k)
    (line : PowerSeries.X ^ F.date F.data.k ∣
      uS hA * PowerSeries.mk (fun t => C (col.val - F.data.rem (F.data.t F.data.k) + t)
        / C (col.val - F.data.rem (F.data.t F.data.k))) - uS hA *
        ∑ i ∈ Icc F.level F.data.k,
          PowerSeries.C (C (col.val - F.data.rem (F.data.t i))
            / C (col.val - F.data.rem (F.data.t F.data.k))) *
            PowerSeries.X ^ (F.date F.data.k - F.date i)) :
    ∑ i ∈ Icc F.level F.data.k, C (col.val - F.data.rem (F.data.t i))
      / C (col.val - F.data.rem (F.data.t F.data.k)) *
        ∑ l : Fin (M + 1),
          ((F.gap i).stopPostRow F.unit w (F.α w.val) l -
            F.slab.stopPostRow F.unit w (F.α w.val) l) * postForce F.unit (F.date i) l.val = 0 := by
  let A₀ := col.val - F.data.rem (F.data.t F.data.k)
  let a := F.date F.data.k
  let u := uS hA
  let Θ : PowerSeries HField := PowerSeries.mk fun t => C (A₀ + t) / C A₀
  let v := u * Θ
  set y : PowerSeries HField := PowerSeries.mk (fun t => coeff (a + t) v) with hy
  have split : (PowerSeries.trunc a v : PowerSeries HField) + PowerSeries.X ^ a * y = v := by
    ext t
    rw [map_add, Polynomial.coeff_coe, PowerSeries.coeff_trunc, PowerSeries.coeff_X_pow_mul']
    by_cases ht : t < a
    · rw [ite_eq_left ht, ite_eq_right (by omega), add_zero]
    · rw [ite_eq_right ht, ite_eq_left (by omega), zero_add]
      rw [hy, PowerSeries.coeff_mk, Nat.add_sub_cancel' (by omega)]
  have shift : col.val + F.dist - A₀ = a := by
    unfold A₀ a ForceData.date
    omega
  have sumDate : A₀ + a = col.val + F.dist := by
    unfold A₀ a ForceData.date
    omega
  have row : A₀ ≤ col.val + F.dist := Nat.sub_le _ _ |>.trans (Nat.le_add_right _ _)
  have solve := column_solves_common_piece hA hN head initial col slab fit row sameY sameX
    (actual ▸ lead) (actual ▸ least)
  change (∀ x : Fin (M + 1), x ∉ (slab.mask hA).S → coeff (col.val + F.dist - A₀ + x.val)
      (u * PowerSeries.mk (fun t => columnDifference hA hN G n col (A₀ + t) /
        columnDifference hA hN G n col A₀)) = 0) ∧ _ at solve
  rw [← actual, shift] at solve
  have u0 : coeff 0 u = 1 := by
    change coeff 0 (uS hA) = 1
    rw [← unit]
    exact F.unit_head
  have uc : PowerSeries.constantCoeff u ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, u0]
    exact one_ne_zero
  have div : v * u⁻¹ = Θ := by
    change u * Θ * u⁻¹ = _
    rw [mul_right_comm, PowerSeries.mul_inv_cancel _ uc, one_mul]
  rw [unit, slabEq]
  refine top_of_quotient (Icc F.level F.data.k)
    (fun i => C (col.val - F.data.rem (F.data.t i)) / C A₀) F.date a mono
    (fun i _ => by unfold ForceData.date; have := F.dist_pos; omega) u v u0 line
    (slab.mask hA) F.gap y (fun x hx => by
      rw [hy, PowerSeries.coeff_mk]
      exact solve.1 x hx) ?_ ?_ ?_ w _ ?_
  · rw [split]
    exact solve.2
  · intro i hi
    rw [gapEq i hi]
    exact ((dated i hi).unit_continues hA).1
  · intro i hi
    rw [gapEq i hi]
    exact ((dated i hi).unit_continues hA).2
  · rw [split, div, alpha, columnRatio]
    change coeff (a + w.val) (PowerSeries.mk (fun t => C (A₀ + t) / C A₀)) =
      C (col.val + F.dist + w.val) / C (col.val + F.dist) *
        coeff a (PowerSeries.mk (fun t => C (A₀ + t) / C A₀))
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← Nat.add_assoc, sumDate]
    field_simp

/-- At a higher level the preceding source is a strict multiple of the bottom source.
Consequently all previous force dates are at least `D + z` earlier. -/
private theorem higher_force_dates (F : ForceData M)
    (chain : ∀ h i, F.level ≤ h → h < i → i ≤ F.data.k →
      F.data.rem (F.data.t h) < F.data.rem (F.data.t i))
    (h i : ℕ) (lh : F.level ≤ h) (hi : h < i) (upper : F.level + 1 < i)
    (ik : i ≤ F.data.k) : F.date h + (F.D + F.z) ≤ F.date i := by
  let i₀ := i - 1
  have li₀ : F.level < i₀ := by omega
  let E : ForceData M := { F with level := i₀, level_pos := by omega, level_le := by omega }
  have gap := dates_apart E (fun h i lh hi ik => chain h i (by change i₀ ≤ h at lh; omega) hi ik)
    i₀ i le_rfl (by omega) ik
  change F.date i₀ + F.data.t i₀ ≤ F.date i at gap
  have earlier : F.date h ≤ F.date i₀ := by
    rcases eq_or_lt_of_le (show h ≤ i₀ by omega) with rfl | hl
    · rfl
    · have e := chain h i₀ lh hl (by omega)
      unfold ForceData.date
      omega
  have multiple : F.D ∣ F.data.t i₀ := F.data.t_dvd (by omega) (by omega)
  have gt : F.D < F.data.t i₀ := F.data.t_strictMono li₀ (by omega)
  obtain ⟨q, eq⟩ := multiple
  have lt : 2 ≤ q := by
    by_contra h
    have := Nat.mul_le_mul_left F.D (show q ≤ 1 by omega)
    omega
  have := Nat.mul_le_mul_left F.D lt
  have := two_z_le_D F
  omega

section ClosestPlacement

variable (F : ForceData M)

local notation "R" => (fun i => F.data.rem (F.data.t i))

/-- Supply the line, dates, and top functional of the closest-spacing consumer from two actual
top endings, their common weak beginning, and the dated gap windows. Widths and openings remain
physical hypotheses. No post-row equation or compensated row equality is assumed. -/
theorem closeSetting_of_placed_endings {A' : Diagram} (hA : IsConnectedSkew A)
    (hA' : IsConnectedSkew A') (hN : span A = N) (ha : F.a = F.z)
    (head : CutGap A G n) (initial : IsCut A n) (col : Fin (n + 1))
    (cap : IsCut A col.val) (cap' : IsCut A' col.val)
    (bound : R F.data.k ≤ col.val) (many : F.level < F.data.k)
    (closest : R (F.level + 1) = R F.level + F.D)
    (spacing : ∀ i, F.level ≤ i → i < F.data.k → R i < R (i + 1) - R i)
    (γ' : ℕ → HField)
    (nonzero : ∀ i, F.level ≤ i → i ≤ F.data.k →
      columnDifference hA hN G n col (col.val - R i) ≠ 0)
    (nonzero' : ∀ i, F.level ≤ i → i ≤ F.data.k → γ' i ≠ 0)
    (E : Ending (uS hA) (fun i => columnDifference hA hN G n col (col.val - R i)) R
      F.level F.data.k)
    (E' : Ending (uS hA') γ' R F.level F.data.k)
    (heading : Heading E (gapS A 0 col.val) (gapP A 0 col.val)
      (gapS A' 0 col.val) (gapP A' 0 col.val))
    (heading' : Heading E' (gapS A' 0 col.val) (gapP A' 0 col.val)
      (gapS A 0 col.val) (gapP A 0 col.val))
    (pieces : F.dist = 1 ∨ CommonEndingPiece A G col.val R F.level F.data.k F.dist)
    (dated : ∀ i ∈ Icc F.level F.data.k, CutGap A (F.date i) M)
    (gapEq : ∀ i hi, F.gap i = (dated i hi).mask hA)
    (slab : CutGap A (G + (col.val + F.dist)) M) (slabEq : F.slab = slab.mask hA)
    (unit : F.unit = uS hA)
    (fit : col.val + F.dist + M ≤ n)
    (sameY : ∀ x ≤ M, (G + (col.val + F.dist) + x ∈ boundaryY A ↔
      col.val + F.dist + x ∈ boundaryY A))
    (sameX : ∀ x ≤ M, (G + (col.val + F.dist) + x ∈ boundaryX A ↔
      col.val + F.dist + x ∈ boundaryX A))
    (post : columnDifference hA hN G n col (col.val + F.dist) ≠ 0)
    (alpha : ∀ w : Fin (M + 1), F.α w.val =
      columnRatio (columnDifference hA hN G n col) (col.val + F.dist) w.val)
    (least : ∀ y < col.val - R F.data.k, columnDifference hA hN G n col y = 0)
    (capped : ∀ y, col.val - R F.data.k ≤ y → y ≤ col.val →
      (∀ i ∈ Icc F.level F.data.k, col.val - R i ≠ y) → columnDifference hA hN G n col y = 0)
    (size : F.D + F.z ≤ M + 1)
    (stops : ∀ w : Fin (M + 1), 0 < w.val → w.val < F.z →
      ((F.gap F.level).stopFrom w).val < F.D ∧ (F.slab.stopFrom w).val < F.D + F.z ∧
        ∀ i, F.level < i → i ≤ F.data.k → ((F.gap i).stopFrom w).val < F.D + F.z)
    (openings : ∀ δ (w : Fin (M + 1)), 0 < δ → δ ≤ w.val → w.val < F.z →
      (w.val = δ ∨ ∃ p, F.data.IsLastSource δ p ∧ p < F.z ∧ w.val < δ + p) →
      Opened A (F.date F.level) M F.z δ w.val ∧
        Opened A (G + (col.val + F.dist)) M F.z δ w.val ∧
        Opened A (F.date (F.level + 1)) M F.z δ w.val) :
    CloseSetting F := by
  let C := columnDifference hA hN G n col
  let c : ℕ → HField := fun i => C (col.val - R i)
  have chain : ∀ h i, F.level ≤ h → h < i → i ≤ F.data.k → R h < R i := by
    intro h i lh hi ik
    induction i, hi using Nat.le_induction with
    | base =>
      have := spacing h lh (by omega)
      change R h < R (h + 1)
      omega
    | succ i hi ih =>
      have := spacing i (by omega) (by omega)
      have := ih (by omega)
      omega
  have remMono (h i : ℕ) (lh : F.level ≤ h) (hi : h ≤ i) (ik : i ≤ F.data.k) : R h ≤ R i := by
    rcases eq_or_lt_of_le hi with rfl | lt
    · exact le_rfl
    · exact (chain h i lh lt ik).le
  have dateMono (h i : ℕ) (lh : F.level ≤ h) (hi : h ≤ i) (ik : i ≤ F.data.k) :
      F.date h ≤ F.date i := Nat.add_le_add_right (remMono h i lh hi ik) _
  have remInj : Set.InjOn R (Icc F.level F.data.k : Finset ℕ) := by
    intro h hh i hi eq
    have H := mem_Icc.1 (mem_coe.1 hh)
    have I := mem_Icc.1 (mem_coe.1 hi)
    rcases lt_trichotomy h i with lt | eq' | lt
    · exact (chain h i H.1 lt I.2).ne.elim eq
    · exact eq'
    · exact (chain i h I.1 lt H.2).ne.elim eq.symm
  let W := dated F.level (mem_Icc.2 ⟨le_rfl, F.level_le⟩)
  let W' := dated (F.level + 1) (mem_Icc.2 ⟨by omega, by omega⟩)
  have before : IsCut A (F.z - 1) := ha ▸ W.before
  have step : F.date (F.level + 1) = F.D + F.z := by
    change R F.level + F.dist = F.z at ha
    change R (F.level + 1) + F.dist = F.D + F.z
    omega
  have beforeDate (i : ℕ) (li : F.level ≤ i) (ik : i ≤ F.data.k) :
      ∀ t < F.date i, coeff t (uS hA) ∈ lettersBefore (F.date i) :=
    unit_low_before hA (dated i (mem_Icc.2 ⟨li, ik⟩)).pos (dated i (mem_Icc.2 ⟨li, ik⟩)).before
  have beforeZ : ∀ t < F.z, coeff t (uS hA) ∈ lettersBefore F.z := by
    rw [← ha]
    exact beforeDate F.level le_rfl F.level_le
  obtain ⟨u0, hu, -⟩ := initial_window hA cap
  obtain ⟨u0', hu', -⟩ := initial_window hA' cap'
  let Fc : ForceData M := { F with unit := uS hA, unit_head := u0 }
  have lowerSize : F.D ≤ M + 1 := by omega
  have lines := lineFacts_of_endings Fc c γ' lowerSize bound nonzero nonzero' spacing _ _ _ _
    (uS hA') u0' hu hu' E E' heading heading' beforeDate
  have extended := ending_line_to_fresh hA hN head initial col R E bound
    (fun i hi => remMono i _ (mem_Icc.1 hi).1 (mem_Icc.1 hi).2 le_rfl)
    remInj (by omega) (nonzero _ F.level_le le_rfl) least capped pieces
  unfold CloseSetting
  refine ⟨A, hA, F.date F.level, G + (col.val + F.dist), F.date (F.level + 1), F.D,
    W.pos, slab.pos, W'.pos, W.before, W.after, slab.before, slab.after, W'.before, W'.after,
    W.after.1, slab.after.1, W'.after.1, unit, before,
    gapEq F.level (mem_Icc.2 ⟨le_rfl, F.level_le⟩), slabEq,
    gapEq (F.level + 1) (mem_Icc.2 ⟨by omega, by omega⟩),
    many, step, two_z_le_D F, c, F.D + F.z, size, le_rfl, nonzero, lines.ratio_low,
    dateMono, higher_force_dates F chain, (by rw [unit]; exact beforeDate), ?_⟩
  intro δ w δ0 δw wz _ cutoff adm
  have ⟨g, s, other⟩ := stops w (by omega) wz
  have ⟨o₁, o₂, o₃⟩ := openings δ w δ0 δw wz adm
  have inv := unit_inv_low (uS hA) u0 beforeZ
  have η : F.α w.val ∈ lettersBefore (F.D + F.z) :=
    lettersBefore_mono (show F.z + δ ≤ F.D + F.z by have := two_z_le_D F; omega) cutoff
  have lowU : ∀ t ≤ w.val, coeff t F.unit⁻¹ ∈ lettersBefore (F.D + F.z) := by
    intro t ht
    rw [unit]
    exact lettersBefore_mono (by omega : F.z ≤ F.D + F.z) (inv t (by omega))
  refine
    { top := top_field_of_continued_ending F hA hN head initial col unit slab slabEq fit sameY
        sameX dated gapEq C rfl w (alpha w) post least (nonzero _ F.level_le le_rfl)
        bound (fun i hi => dateMono i _ (mem_Icc.1 hi).1 (mem_Icc.1 hi).2 le_rfl)
        (by simpa only [ForceData.date, Nat.add_sub_add_right] using extended)
      upper_end := fun i li ik l hl => ?_
      upper_low := fun h i li ik lh hi l => ?_
      gap_short := g
      slab_short := s
      next_short := other _ (by omega) (by omega)
      gap_open := o₁
      slab_open := o₂
      next_open := o₃ }
  · rw [stopPostRow_eq_zero _ _ _ _ _ (Fin.lt_def.2 (lt_of_lt_of_le (other i li ik) hl)),
        stopPostRow_eq_zero _ _ _ _ _ (Fin.lt_def.2 (lt_of_lt_of_le s hl))]
  · have cutoff' : F.D + F.z ≤ F.date i :=
      step ▸ dateMono (F.level + 1) i (by omega) (by omega) ik
    have gapShort : ((F.gap h).stopFrom w).val < F.D + F.z := by
      rcases eq_or_lt_of_le lh with rfl | lt
      · omega
      · exact other h lt (hi.trans ik)
    exact lettersBefore_mono cutoff' (sub_mem
      (stopPostRow_low (F.gap h) F.unit w (F.α w.val) gapShort lowU η l)
      (stopPostRow_low F.slab F.unit w (F.α w.val) s lowU η l))

end ClosestPlacement

/-- **One level of `lem:whole-force` with short whole stops.** The first fresh position of the
initial continuation is `z = R + dist`; the second is at the slab past the column. This uses
short genuine stops at the offsets under test, rather than proving their width bound. -/
theorem whole_force_one_placed (hA : IsConnectedSkew A) (hN : span A = N)
    (head : CutGap A G n) (initial : IsCut A n) (col : Fin (n + 1))
    {R dist : ℕ} (Rc : R ≤ col.val) (dist0 : 0 < dist)
    (gap : CutGap A (R + dist) M) (slab : CutGap A (G + (col.val + dist)) M)
    (fits : col.val + dist + M ≤ n)
    (sameY : ∀ x ≤ M, (G + (col.val + dist) + x ∈ boundaryY A ↔
      col.val + dist + x ∈ boundaryY A))
    (sameX : ∀ x ≤ M, (G + (col.val + dist) + x ∈ boundaryX A ↔
      col.val + dist + x ∈ boundaryX A))
    (post : columnDifference hA hN G n col (col.val + dist) ≠ 0)
    (lead : columnDifference hA hN G n col (col.val - R) ≠ 0)
    (chain : ∀ y < col.val + dist, y ≠ col.val - R →
      columnDifference hA hN G n col y = 0)
    (short : ∀ t : Fin (M + 1), 0 < t.val → t.val < R + dist →
      ((gap.mask hA).stopFrom t).val < R + dist + t.val ∧
        ((slab.mask hA).stopFrom t).val < R + dist + t.val)
    (δ : ℕ) (w : Fin (M + 1)) (δ0 : 0 < δ) (δw : δ ≤ w.val) (wz : w.val < R + dist)
    (targetStops : ((gap.mask hA).stopFrom w).val < R + dist + δ ∧
      ((slab.mask hA).stopFrom w).val < R + dist + δ)
    (earlier : ∀ t, 0 < t → t < δ →
      columnRatio (columnDifference hA hN G n col) (col.val + dist) t = 0)
    (low : columnRatio (columnDifference hA hN G n col) (col.val + dist) w.val
      ∈ lettersBefore (R + dist + δ)) :
    (gap.mask hA).stopPostRow (uS hA) w
        (columnRatio (columnDifference hA hN G n col) (col.val + dist) w.val)
      = (slab.mask hA).stopPostRow (uS hA) w
        (columnRatio (columnDifference hA hN G n col) (col.val + dist) w.val) := by
  let z := R + dist
  let u := uS hA
  let W := gap.mask hA
  let S := slab.mask hA
  let α := columnRatio (columnDifference hA hN G n col) (col.val + dist)
  have scalar (t : Fin (M + 1)) :
      ∑ l, (S.stopPostRow u t (α t.val) l - W.stopPostRow u t (α t.val) l) *
        postForce u z l.val = 0 := by
    have key := top_of_placed_column hA hN head initial col (j := 0) (k := 0) le_rfl dist0
      (fun _ => R) (fun _ _ => Rc)
      (fun i hi l hl lt => by simp only [mem_Icc] at hi hl; omega)
      (fun _ _ => gap) slab fits sameY sameX post lead
      (fun y hy => chain y (by omega) (by omega))
      (fun y _ hy no => chain y hy (Ne.symm (no 0 (mem_Icc.2 ⟨le_rfl, le_rfl⟩)))) t
    have eq : (Icc 0 0 : Finset ℕ).attach = {⟨0, mem_Icc.2 ⟨le_rfl, le_rfl⟩⟩} := by
      ext x
      have e : x.val = 0 := Nat.eq_zero_of_le_zero (mem_Icc.1 x.property).2
      simp only [mem_attach, mem_singleton, true_iff]
      exact Subtype.ext e
    rw [eq, sum_singleton, div_self lead, one_mul] at key
    change ∑ l, (W.stopPostRow u t (α t.val) l - S.stopPostRow u t (α t.val) l) *
      postForce u z l.val = 0 at key
    rw [← neg_zero, ← key, ← sum_neg_distrib]
    exact sum_congr rfl fun l _ => by rw [← neg_mul, neg_sub]
  have z0 : 0 < z := gap.pos
  obtain ⟨SU, PU, excess, supp, test, positive⟩ := prefix_of_word hA z0 gap.before
  have u0 : coeff 0 u = 1 := by
    change coeff 0 (uS hA) = 1
    rw [uS, PowerSeries.coeff_mk, uA_zero]
  have rowZero (h : ((S.inverse - W.inverse) *ᵥ fun l => postForce u z l.val) 0 = 0) :
      W.inverse 0 = S.inverse 0 :=
    row_zero_of_psi z0 excess u u0 supp test positive W S h
  induction hn : w.val using Nat.strong_induction_on generalizing δ w with
  | _ K ih =>
    subst hn
    change W.stopPostRow u w (α w.val) = S.stopPostRow u w (α w.val)
    have eq := bottom_row_eq_opened hA hN gap.pos slab.pos gap.before gap.after slab.before
      slab.after (hN ▸ gap.after.1) (hN ▸ slab.after.1) z0 gap.before (by omega : δ < z)
      w wz (α w.val) low
      (opened_of_alignedBefore (alignedBefore_of_stop hA gap.pos gap.before gap.after w targetStops.1))
      (opened_of_alignedBefore (alignedBefore_of_stop hA slab.pos slab.before slab.after w targetStops.2))
      (by simpa only [stopPostRow_eq, S, W, u, CutGap.mask] using scalar w) ?_ rowZero
    · simpa only [stopPostRow_eq, S, W, u, CutGap.mask] using eq
    intro t t0 tδ
    have pos : 0 < t.val := Fin.pos_iff_ne_zero.2 t0
    have near : t.val < z := by omega
    have eq := ih t.val (by omega) t.val t pos le_rfl near (short t pos near)
      (fun l l0 lt => earlier l l0 (by omega)) (by rw [earlier _ pos tδ]; exact zero_mem _) rfl
    change W.stopPostRow u t (α t.val) = S.stopPostRow u t (α t.val) at eq
    have αt : α t.val = 0 := earlier _ pos tδ
    rw [αt, stopPostRow_eq, stopPostRow_eq] at eq
    change (toep M u⁻¹ * (S.inverse - W.inverse)) t = 0
    funext l
    have e := congrFun eq l
    simp only [postRow, zero_mul, sub_zero] at e
    rw [Matrix.mul_sub, Matrix.sub_apply, e, sub_self, Pi.zero_apply]

private def exampleX (i : ℕ) : ℤ := if i = 7 ∨ i = 20 ∨ i = 23 ∨ i = 28 then 1 else 0
private def exampleY (i : ℕ) : ℤ := if i = 0 ∨ i = 6 ∨ i = 20 ∨ i = 22 then 1 else 0

private theorem exampleWord : ClosedWord 28 exampleX exampleY := by
  refine ⟨by decide, by decide, by decide, fun i _ _ => ?_, fun i hi => ?_, by decide⟩
  · unfold exampleX exampleY
    split_ifs <;> simp
  · exact (show ∀ i : Fin 28, 0 < wordHeight exampleX exampleY i by decide) ⟨i, hi⟩

/-- A bounded nonempty example of `lem:whole-force`: the two windows have different masks.
The extra seat at `20` produces both a nonzero visible column and a nonzero first post,
with a genuine test at `23`. Here `R = 0`, `a = z = 2`, `w = δ = 1`; the ending continues
across the nonempty common blank before the fresh position. -/
example :
    ∃ (A : Diagram) (hA : IsConnectedSkew A) (hN : span A = 28)
      (W : CutGap A 2 1) (S : CutGap A 22 1),
      let C := columnDifference hA hN 16 9 (4 : Fin 10)
      C 4 ≠ 0 ∧ C 6 ≠ 0 ∧ columnRatio C 6 1 = 0 ∧ W.mask hA ≠ S.mask hA ∧
        (PowerSeries.X ^ 2 ∣ uS hA * PowerSeries.mk (fun t => C (4 + t) / C 4) - uS hA) ∧
        (W.mask hA).stopPostRow (uS hA) (1 : Fin 2) (columnRatio C 6 1)
          = (S.mask hA).stopPostRow (uS hA) (1 : Fin 2) (columnRatio C 6 1) := by
  obtain ⟨A, hA, hN, labels, -⟩ := exists_connectedSkew_of_closedWord exampleWord
  have X (i : ℕ) (hi : i ≤ 28) :
      i ∈ boundaryX A ↔ i = 7 ∨ i = 20 ∨ i = 23 ∨ i = 28 := by
    simp [boundaryX, hN, (labels i hi).1, exampleX, show i < 29 by omega]
    tauto
  have Y (i : ℕ) (hi : i ≤ 28) :
      i ∈ boundaryY A ↔ i = 0 ∨ i = 6 ∨ i = 20 ∨ i = 22 := by
    simp [boundaryY, hN, (labels i hi).2, exampleY, show i < 29 by omega]
    tauto
  have cut (i : ℕ) (hi : i < 28) (H : wordHeight exampleX exampleY i = 1) : IsCut A i := by
    refine ⟨hN.symm ▸ hi, ?_⟩
    change wordHeight (wordX A) (wordY A) i = 1
    rw [← H]
    refine sum_congr rfl fun x hx => ?_
    have h := labels x (by have := mem_range.1 hx; omega)
    rw [h.1, h.2]
  have H : CutGap A 16 9 := ⟨by decide, cut 15 (by decide) (by decide),
    cut 25 (by decide) (by decide)⟩
  have I := cut 9 (by decide) (by decide)
  have W : CutGap A 2 1 := ⟨by decide, cut 1 (by decide) (by decide),
    cut 3 (by decide) (by decide)⟩
  have S : CutGap A 22 1 := ⟨by decide, cut 21 (by decide) (by decide),
    cut 23 (by decide) (by decide)⟩
  let C := columnDifference hA hN 16 9 (4 : Fin 10)
  let B : PowerSeries HField := PowerSeries.mk C
  have actual (y : Fin 10) :
      coeff y.val B = kernelEntry hA hN (16 + y.val) 20 - kernelEntry hA hN y.val 4 := by
    rw [show B = PowerSeries.mk C from rfl, PowerSeries.coeff_mk]
    exact ite_eq_left (Nat.lt_succ_iff.1 y.isLt)
  have atFour : C 4 = -1 := by
    have hc := cut 4 (by decide) (by decide)
    have hc' := cut 20 (by decide) (by decide)
    have h := head_entry hA hN (G := 16) (n := 4) (by decide) H.before hc' (by decide)
      (4 : Fin 5) (4 : Fin 5)
    obtain ⟨L, block, entry⟩ := initial_entry hA hN hc (by decide) (4 : Fin 5)
    have s0 (i : Fin 5) : i ∉ initialS A 4 := by
      intro hi
      obtain ⟨hy, hn⟩ := (mem_filter.1 hi).2
      have e := (Y i.val (by omega)).1 hy
      have := i.isLt
      omega
    have iz : L *ᵥ columnForcing hA 4 (4 : Fin 5) = 0 := by
      funext i
      change ∑ j, L i j * columnForcing hA 4 (4 : Fin 5) j = 0
      exact sum_eq_zero fun j _ => by
        rw [show L i j = 0 by
          by_contra nz
          exact s0 i (block.support i j nz).1, zero_mul]
    let J := gapMask (n := 4) hA (s := 16) (by decide) H.before hc'
    have ys (i : Fin 5) : i ∈ J.S ↔ i = 4 := by
      change i ∈ gapS A 16 4 ↔ i = 4
      rw [gapS, mem_filter, Y _ (by have := i.isLt; omega)]
      have := i.isLt
      simp only [mem_univ, true_and, Fin.ext_iff]
      change (16 + i.val = 0 ∨ 16 + i.val = 6 ∨ 16 + i.val = 20 ∨
        16 + i.val = 22) ↔ i.val = 4
      omega
    have test : (4 : Fin 5) ∈ J.P := mem_filter.2 ⟨mem_univ _, (X 20 (by decide)).2 (by decide)⟩
    have diag : J.inverse (4 : Fin 5) (4 : Fin 5) = 1 := by
      have e := J.isPaddedInverse.right 4 test 4 test
      rw [ite_eq_left rfl, mul_apply, sum_eq_single (4 : Fin 5)] at e
      · rw [heatSquare_apply] at e
        change algebraMap Lambda HField (hh 0) * J.inverse 4 4 = 1 at e
        rwa [hh, ite_eq_right (by decide : ¬ (0 : ℤ) < 0), Int.toNat_zero, hPos_zero,
          map_one, one_mul] at e
      · intro i _ hi
        rw [show J.inverse i 4 = 0 by
          by_contra nz
          exact hi ((ys i).1 (J.isPaddedInverse.support i 4 nz).1), mul_zero]
      · simp
    have U0 (B : Diagram) (hB : IsConnectedSkew B) : coeff 0 (uS hB)⁻¹ = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, uS, PowerSeries.coeff_mk, uA_zero, inv_one]
    have force (i : Fin 5) : columnForcing hA 4 (4 : Fin 5) i = if i = 4 then 1 else 0 := by
      rw [columnForcing, toep, of_apply]
      rcases eq_or_ne i 4 with rfl | hi
      · rw [ite_eq_left le_rfl, ite_eq_left rfl, Nat.sub_self, U0]
      · rw [ite_eq_right hi, ite_eq_right]
        intro e
        exact hi (le_antisymm (Fin.le_last i) e)
    change kernelEntry hA hN 20 20 = (toep 4 (uS hA)⁻¹ *ᵥ -(J.inverse *ᵥ
      columnForcing hA 4 (4 : Fin 5))) 4 at h
    have solve (i : Fin 5) : (J.inverse *ᵥ columnForcing hA 4 (4 : Fin 5)) i =
        if i = 4 then 1 else 0 := by
      rw [mulVec, dotProduct, sum_eq_single (4 : Fin 5), force, ite_eq_left rfl, mul_one]
      · split_ifs with e
        · rwa [e]
        · by_contra nz
          exact e ((ys i).1 (J.isPaddedInverse.support i 4 nz).1)
      · intro j _ hj
        rw [force, ite_eq_right hj, mul_zero]
      · simp
    rw [mulVec, dotProduct, sum_eq_single (4 : Fin 5)] at h
    · rw [Pi.neg_apply, solve, ite_eq_left rfl, toep, of_apply, ite_eq_left le_rfl,
        Nat.sub_self, U0, one_mul] at h
      have zero := entry (4 : Fin 5)
      rw [iz, neg_zero, mulVec_zero, Pi.zero_apply] at zero
      change kernelEntry hA hN 4 4 = 0 at zero
      have e := actual (4 : Fin 10)
      change coeff 4 (PowerSeries.mk C) = kernelEntry hA hN 20 20 - kernelEntry hA hN 4 4 at e
      rwa [PowerSeries.coeff_mk, zero, sub_zero, h] at e
    · intro i _ hi
      rw [Pi.neg_apply, solve, ite_eq_right hi, neg_zero, mul_zero]
    · simp
  obtain ⟨d, hd, hu⟩ := column_differences hA hN H.pos H.before H.after (by decide) I
    (4 : Fin 10) B actual
  have ds (i : Fin 10) (h4 : i ≠ 4) (h6 : i ≠ 6) : d i = 0 := by
    apply hd.1
    rw [mem_union, gapS, initialS, mem_filter, mem_filter, Y _ (by have := i.isLt; omega),
      Y _ (by have := i.isLt; omega)]
    have h4' : i.val ≠ 4 := fun q => h4 (Fin.ext q)
    have h6' : i.val ≠ 6 := fun q => h6 (Fin.ext q)
    have := i.isLt
    omega
  have uz (i : ℕ) (pos : 0 < i) (le : i ≤ 7) (h6 : i ≠ 6) : coeff i (uS hA) = 0 := by
    rw [uS, PowerSeries.coeff_mk]
    apply (isInput_uA hA).support
    rw [Y _ (by omega)]
    omega
  have coeffEq (y : Fin 10) (le : y.val ≤ 7)
      (early : ∀ k, k + 6 = y.val → C k = 0) : C y.val = -d y := by
    have e := congrFun hu y
    change coeff y.val (uS hA * B) = -d y at e
    rw [PowerSeries.coeff_mul, sum_eq_single (0, y.val)] at e
    · rw [uS, PowerSeries.coeff_mk, uA_zero, one_mul] at e
      simpa only [B, PowerSeries.coeff_mk] using e
    · intro p hp ne
      have sum := mem_antidiagonal.1 hp
      have p0 : 0 < p.1 := by
        by_contra h
        exact ne (Prod.ext (by omega) (by omega))
      by_cases p6 : p.1 = 6
      · rw [show coeff p.2 B = C p.2 from PowerSeries.coeff_mk _ _,
          early p.2 (by omega), mul_zero]
      · rw [uz p.1 p0 (by omega) p6, zero_mul]
    · simp
  have early (y : ℕ) (le : y < 6) (ne : y ≠ 4) : C y = 0 := by
    let i : Fin 10 := ⟨y, by omega⟩
    exact (coeffEq i (by change y ≤ 7; omega) (fun k hk => by change k + 6 = y at hk; omega)).trans
      (by rw [ds _ (fun e => ne (congrArg Fin.val e)) (fun e => by
        have := congrArg Fin.val e
        change y = 6 at this
        omega), neg_zero])
  have d4 : d (4 : Fin 10) = 1 := by
    have e := coeffEq (4 : Fin 10) (by decide) (fun k hk => by change k + 6 = 4 at hk; omega)
    change C 4 = -d (4 : Fin 10) at e
    rw [atFour] at e
    exact neg_injective e.symm
  have d6 : d (6 : Fin 10) ≠ 0 := by
    intro zero
    have seven : (7 : Fin 10) ∈ gapP A 16 9 ∩ gapP A 0 9 :=
      mem_inter.2 ⟨mem_filter.2 ⟨mem_univ _, (X 23 (by decide)).2 (by decide)⟩,
        mem_filter.2 ⟨mem_univ _, (X 7 (by decide)).2 (by decide)⟩⟩
    have e := hd.2 7 seven
    rw [mulVec, dotProduct, sum_eq_single (4 : Fin 10)] at e
    · rw [d4, mul_one, heatSquare_apply] at e
      change algebraMap Lambda HField (hh 3) = 0 at e
      rw [hh, ite_eq_right (by decide : ¬ (3 : ℤ) < 0)] at e
      change hK 3 = 0 at e
      have nz : hK 3 ≠ 0 := by
        intro bad
        have der := dh_hK 3 3
        rw [bad, dh_zero, ite_eq_left (by decide)] at der
        exact zero_ne_one der
      exact nz e
    · intro i _ hi
      by_cases e : i = 6
      · rw [e, zero, mul_zero]
      · rw [ds i hi e, mul_zero]
    · simp
  have post : C 6 ≠ 0 := by
    have e := coeffEq (6 : Fin 10) (by decide) (fun k hk => early k (by
      change k + 6 = 6 at hk; omega) (by change k + 6 = 6 at hk; omega))
    change C 6 = -d (6 : Fin 10) at e
    rw [e]
    exact neg_ne_zero.mpr d6
  have ratio : columnRatio C 6 1 = 0 := by
    have e := coeffEq (7 : Fin 10) (by decide) (fun k hk => early k (by
      change k + 6 = 7 at hk; omega) (by change k + 6 = 7 at hk; omega))
    change C 7 = -d (7 : Fin 10) at e
    rw [ds 7 (by decide) (by decide), neg_zero] at e
    rw [columnRatio, show 6 + 1 = 7 by rfl, e, zero_div]
  have stop : ((W.mask hA).stopFrom (1 : Fin 2)).val < 3 ∧
      ((S.mask hA).stopFrom (1 : Fin 2)).val < 3 :=
    ⟨Nat.lt_succ_of_lt ((W.mask hA).stopFrom 1).isLt,
      Nat.lt_succ_of_lt ((S.mask hA).stopFrom 1).isLt⟩
  have lead : C 4 ≠ 0 := atFour.trans_ne (neg_ne_zero.mpr one_ne_zero)
  refine ⟨A, hA, hN, W, S, lead, post, ratio, ?_, ?_, ?_⟩
  · intro eq
    have hy : (0 : Fin 2) ∈ (S.mask hA).S :=
      mem_filter.2 ⟨mem_univ _, (Y 22 (by decide)).2 (by decide)⟩
    rw [← eq] at hy
    have := (Y 2 (by decide)).1 (mem_filter.1 hy).2
    omega
  · let R : ℕ → ℕ := fun _ => 0
    let E : Ending (uS hA) (fun _ => C 4) R 0 0 :=
      ⟨uS hA, {0}, ∅, by rw [uS, PowerSeries.coeff_mk, uA_zero],
        ⟨fun i hi => by
          have eq := @Subsingleton.elim (Fin 1) inferInstance i 0
          exact (hi (mem_singleton.2 eq)).elim,
          fun p hp => (notMem_empty p hp).elim⟩, by simp,
        by simp [R, div_self lead]⟩
    have P : CommonEndingPiece A 16 4 R 0 0 2 := by
      refine ⟨le_rfl, ⟨by decide, cut 20 (by decide) (by decide), cut 21 (by decide) (by decide)⟩,
        fun _ _ => ⟨by decide, cut 0 (by decide) (by decide), cut 1 (by decide) (by decide)⟩,
        ?_, ?_, ?_, ?_⟩
      · intro x hx
        have eq : x = 0 := by omega
        subst x
        rw [Y 21 (by decide), Y 5 (by decide)]
        decide
      · intro x hx
        have eq : x = 0 := by omega
        subst x
        rw [X 21 (by decide), X 5 (by decide)]
        decide
      · intro i hi x hx
        have eq : x = 0 := by omega
        subst x
        rw [Y 1 (by decide), Y 21 (by decide)]
        decide
      · intro i hi x hx
        have eq : x = 0 := by omega
        subst x
        rw [X 1 (by decide), X 21 (by decide)]
        decide
    have conclusion := ending_line_to_fresh hA hN H I (4 : Fin 10) R E (by decide)
      (fun _ _ => le_rfl) (fun i hi k hk _ =>
        (Nat.eq_zero_of_le_zero (mem_Icc.1 (mem_coe.1 hi)).2).trans
          (Nat.eq_zero_of_le_zero (mem_Icc.1 (mem_coe.1 hk)).2).symm)
      (dist := 2) (by decide) lead (fun y hy => by
        change y < 4 at hy
        exact early y (by omega) (by omega))
      (fun y _ hy no => early y (by change y ≤ 4 at hy; omega)
        (Ne.symm (no 0 (mem_Icc.2 ⟨le_rfl, le_rfl⟩)))) (Or.inr P)
    simpa [R, C, div_self lead] using conclusion
  · exact whole_force_one_placed hA hN H I (4 : Fin 10) (R := 0) (dist := 2)
      (by decide) (by decide) W S (by decide)
      (fun x hx => by rw [Y _ (by change 22 + x ≤ 28; omega), Y _ (by change 6 + x ≤ 28; omega)]
                      change (22 + x = 0 ∨ 22 + x = 6 ∨ 22 + x = 20 ∨ 22 + x = 22) ↔
                        (6 + x = 0 ∨ 6 + x = 6 ∨ 6 + x = 20 ∨ 6 + x = 22)
                      omega)
      (fun x hx => by rw [X _ (by change 22 + x ≤ 28; omega), X _ (by change 6 + x ≤ 28; omega)]
                      change (22 + x = 7 ∨ 22 + x = 20 ∨ 22 + x = 23 ∨ 22 + x = 28) ↔
                        (6 + x = 7 ∨ 6 + x = 20 ∨ 6 + x = 23 ∨ 6 + x = 28)
                      omega)
      post lead early
      (fun t t0 t2 => by
        change t.val < 2 at t2
        have eq : t = (1 : Fin 2) := Fin.ext (by change t.val = 1; omega)
        subst t
        exact stop)
      1 1 (by decide) (by decide) (by decide) stop (fun t h1 h2 => by omega)
      (by change columnRatio C 6 1 ∈ lettersBefore 3; rw [ratio]; exact zero_mem _)

end SkewExistenceAyb.Forces
