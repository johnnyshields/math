/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.WindowLowRemainderOne

/-!
# Early remainder two

The actual short-history totals force `γ=0`, `κ=1`, `e=s-1` and
`n=(R-1)s+1`.  The only positive split is `(1,1)`; both private legs lie on
the first-post residue, so neither is silently paid.  The anchor equation
below is the true age-`R-a` relation and retains its two private terms.
-/

namespace SkewExistenceAyb.History

open Finset
open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Boxes SkewExistenceAyb.Induction

variable {F B : Diagram} {N m n : ℕ} {h : Coequal F B N}
  {X Y : ℕ → ℕ → HField}

/-- The real totals completely determine the remainder-two parameters. -/
theorem remainder_two_parameters {R s γ e κ : ℕ} (R0 : 0 < R)
    (es : e < s) (γκ : γ < κ) (NR : N = R * s + γ) (nN : n + e = N)
    (split : n + κ = (R - 1) * s + 2) :
    γ = 0 ∧ κ = 1 ∧ e = s - 1 ∧ n = (R - 1) * s + 1 := by
  have step : (R - 1) * s + s = R * s := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  omega

/-- Below the terminal grid total this branch has `s>2`; the positive split
is uniquely `(1,1)` and is exactly on the cost residue. -/
theorem remainder_two_early_split {R s γ e κ τ σ : ℕ} (R0 : 0 < R)
    (es : e < s) (γκ : γ < κ) (NR : N = R * s + γ) (nN : n + e = N)
    (split : n + κ = (R - 1) * s + 2) (early : n + κ < R * s)
    (τ0 : 0 < τ) (σ0 : 0 < σ) (positive : τ + σ = 2) :
    γ = 0 ∧ κ = 1 ∧ e = s - 1 ∧ 2 < s ∧ τ = 1 ∧ σ = 1 := by
  obtain ⟨g, k, e, _⟩ := remainder_two_parameters R0 es γκ NR nN split
  have step : (R - 1) * s + s = R * s := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  omega

/-- The actual regular triples at all starts of the remainder-two row. -/
theorem remainder_two_regular_fit {R s y i : ℕ} (s1 : 1 < s) (NR : N = R * s)
    (y0 : 0 < y) (yR : y < R) (split : n + 1 = (R - 1) * s + 2)
    (start : R - y ≤ i) (finish : i ≤ R - 1) :
    FittedRegular N n R s 0 1 y (i * s + 1) (((R - y) + (R - 1 - i)) * s + 1) := by
  apply early_anchor_regular_fit (by omega) (γ := 0) (by simpa using NR) y0 yR
    (by omega) (by omega) (by omega) (by omega) (by omega) start finish

/-- The true remainder-two coefficient test, keeping all three first-cost
legs at the unique positive split. -/
theorem remainder_two_regular_equation (H : ArrayFacts N m n (ent h.xM) X Y)
    {a R s y i : ℕ} (s1 : 1 < s) (am : a * s = m) (NR : N = R * s)
    (y0 : 0 < y) (yR : y < R) (split : n + 1 = (R - 1) * s + 2)
    (start : R - y ≤ i) (finish : i ≤ R - 1)
    (grid : ∀ u u', u + u' ≤ R * s → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstAllPost X N R s 0 1) :
    let b := i * s + 1
    let c := ((R - y) + (R - 1 - i)) * s + 1
    earlyScore X Y n a R s 1 y b =
      firstPostLeg X Y n R s 1 (y * s) b + firstPostLeg X Y n R s 1 b c +
        firstPostLeg X Y n R s 1 c ((y * s : ℕ) : ℤ) := by
  have fit := remainder_two_regular_fit s1 NR y0 yR split start finish
  obtain ⟨total, yN, bN, cN, pb, pc, yb, bb, cb⟩ := fit
  have row := first_all_post_fitted_row H (by omega) (by omega) (by omega) (by omega)
    (show N = R * s + 0 by omega) am total (by simpa using grid) pb pc yN bN cN first yb bb cb
  exact row

/-- On a true grid location of the grade-zero list, remainder two reads a
real grid/private entry at total `(R-1)s+1`, not a zero-completed joint list. -/
theorem remainder_two_grid_read {R s z : ℕ} (nvalue : n = (R - 1) * s + 1)
    (zR : z ≤ R - 1) :
    cycleY Y n 0 ((z * s : ℕ) : ℤ) = Y (z * s) (((R - 1 - z) * s) + 1) := by
  have sum : z * s + (R - 1 - z) * s = (R - 1) * s := by
    rw [← add_mul, Nat.add_sub_of_le zR]
  unfold cycleY atZ
  simp only [Nat.cast_zero, add_zero]
  have eq : (n : ℤ) - ((z * s : ℕ) : ℤ) = (((R - 1 - z) * s + 1 : ℕ) : ℤ) := by
    have e := congrArg (fun v : ℕ => (v : ℤ)) sum
    have nv := congrArg (fun v : ℕ => (v : ℤ)) nvalue
    push_cast at e nv ⊢
    omega
  rw [eq, ite_eq_left (show 0 ≤ ((z * s : ℕ) : ℤ) ∧
    0 ≤ (((R - 1 - z) * s + 1 : ℕ) : ℤ) by omega), Int.toNat_natCast, Int.toNat_natCast]

/-- The private grade-zero read is an actual array entry, including at the
last physical start. -/
theorem remainder_two_private_read {R s i : ℕ}
    (nvalue : n = (R - 1) * s + 1) (iR : i ≤ R - 1) :
    cycleY Y n 0 (((i * s + 1 : ℕ) : ℤ)) =
      Y (i * s + 1) ((R - 1 - i) * s) := by
  have sum : i * s + (R - 1 - i) * s = (R - 1) * s := by
    rw [← add_mul, Nat.add_sub_of_le iR]
  unfold cycleY atZ
  simp only [Nat.cast_zero, add_zero]
  have eq : (n : ℤ) - (((i * s + 1 : ℕ) : ℤ)) =
      (((R - 1 - i) * s : ℕ) : ℤ) := by
    have e := congrArg (fun v : ℕ => (v : ℤ)) sum
    have nv := congrArg (fun v : ℕ => (v : ℤ)) nvalue
    push_cast at e nv ⊢
    omega
  rw [eq, ite_eq_left (show 0 ≤ (((i * s + 1 : ℕ) : ℤ)) ∧
    0 ≤ (((R - 1 - i) * s : ℕ) : ℤ) by omega), Int.toNat_natCast, Int.toNat_natCast]

/-- The grid-post summand on the unique split, in actual array entries.
The grid reading and the private reading are kept distinct. -/
theorem remainder_two_grid_post_exact {R s y i : ℕ}
    (nvalue : n = (R - 1) * s + 1) (yR : y < R)
    (start : R - y ≤ i) (finish : i ≤ R - 1) :
    firstPostLeg X Y n R s 1 (y * s) (i * s + 1 : ℕ) =
      postCoeff X R s 1 (y * s) *
        (Y (i * s + 1) ((R - 1 - i) * s) -
          Y ((i + y - R) * s) ((R - 1 - (i + y - R)) * s + 1)) := by
  have sum : R ≤ i + y := by omega
  have zR : i + y - R ≤ R - 1 := by omega
  have zs : (i + y - R) * s + R * s = i * s + y * s := by
    rw [← add_mul, Nat.sub_add_cancel sum, add_mul]
  have shifted : (((i * s + 1 : ℕ) : ℤ)) + (((y * s : ℕ) : ℤ)) -
      ((R * s : ℕ) : ℤ) - (1 : ℕ) = (((i + y - R) * s : ℕ) : ℤ) := by
    have e := congrArg (fun v : ℕ => (v : ℤ)) zs
    push_cast at e ⊢
    omega
  have gridread := remainder_two_grid_read (Y := Y) nvalue zR
  have privateread := remainder_two_private_read (Y := Y) nvalue finish
  unfold firstPostLeg
  push_cast at shifted gridread privateread ⊢
  rw [shifted, gridread, privateread]

/-- In the genuine early size range neither the leading grade `n` nor the
current grade `n+1` is a grid/grid simultaneous total. -/
theorem remainder_two_nonjoint_totals {R s : ℕ} (s2 : 2 < s)
    (nvalue : n = (R - 1) * s + 1) :
    ¬s ∣ n ∧ ¬s ∣ n + 1 := by
  constructor
  · intro d
    have d' : s ∣ 1 := by
      rw [nvalue] at d
      exact (Nat.dvd_add_right (dvd_mul_left s (R - 1))).1 d
    exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) d'
  · intro d
    have d' : s ∣ 2 := by
      rw [nvalue] at d
      have : s ∣ (R - 1) * s + 2 := by simpa [add_assoc] using d
      exact (Nat.dvd_add_right (dvd_mul_left s (R - 1))).1 this
    exact (Nat.not_dvd_of_pos_of_lt (by omega) s2) d'

/-- Every direct-score partner degree has the same nonzero residue two,
so the simultaneous list at a grid/grid total is not present on these rows. -/
theorem remainder_two_score_partners_nonjoint {R s : ℕ} (s2 : 2 < s)
    (nvalue : n = (R - 1) * s + 1) :
    ∀ j, ¬s ∣ n + 1 + j * s := by
  have nonjoint := (remainder_two_nonjoint_totals (n := n) s2 nvalue).2
  intro j d
  rw [add_comm] at d
  exact nonjoint ((Nat.dvd_add_right (dvd_mul_left s j)).1 d)

/-- Consequently no direct-score partner at such a degree has two grid
arguments.  This is an arithmetic exclusion, not a completed zero. -/
theorem remainder_two_no_joint_score_entry {R s : ℕ} (s2 : 2 < s)
    (nvalue : n = (R - 1) * s + 1) {j I J : ℕ} (sum : I + J = n + 1 + j * s)
    (gI : s ∣ I) (gJ : s ∣ J) : False :=
  remainder_two_score_partners_nonjoint (n := n) s2 nvalue j (sum ▸ dvd_add gI gJ)

/-- At a physical remainder-two row, each private post has an actual grid
mate; their divided indices sum to `y+1`.  Neither multiplier is presumed
zero on the unique cost residue. -/
theorem remainder_two_private_mates {R s y i : ℕ} (y0 : 0 < y) (yR : y < R)
    (start : R - y ≤ i) (finish : i ≤ R - 1) :
    let j := R - y + (R - 1 - i)
    let b := i * s + 1
    let c := j * s + 1
    postCoeff X R s 1 b = X b ((R - i) * s) ∧
      postCoeff X R s 1 c = X c ((R - j) * s) ∧
      (R - i) + (R - j) = y + 1 := by
  dsimp only
  have jR : R - y + (R - 1 - i) ≤ R := by omega
  have iR : i ≤ R := by omega
  have ib : i * s + (R - i) * s = R * s := by
    rw [← add_mul, Nat.add_sub_of_le iR]
  have jb : (R - y + (R - 1 - i)) * s +
      (R - (R - y + (R - 1 - i))) * s = R * s := by
    rw [← add_mul, Nat.add_sub_of_le jR]
  have bsum : R * s + 1 - (i * s + 1) = (R - i) * s := by omega
  have csum : R * s + 1 - ((R - y + (R - 1 - i)) * s + 1) =
      (R - (R - y + (R - 1 - i))) * s := by omega
  unfold postCoeff
  rw [ite_eq_left (by omega), ite_eq_left (by omega), bsum, csum]
  exact ⟨rfl, rfl, by omega⟩

/-- A nonzero first-post multiplier on a private leg must have a low or
unprotected physical grid mate in the all-argument low-only branch. -/
theorem remainder_two_private_mate_low
    (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s L I x : ℕ} (s1 : 1 < s) (NR : N = R * s)
    (low : LowOnlyAt X N R s L 1) (x0 : 0 < x) (xR : x ≤ R)
    (sum : I + x * s = R * s + 1) (active : postCoeff X R s 1 I ≠ 0) :
    x ≤ L ∨ (L ∣ x ∧ x ≤ R - L) := by
  have mate : R * s + 1 - I = x * s := by omega
  have back : R * s + 1 - x * s = I := by omega
  unfold postCoeff at active
  rw [ite_eq_left (by omega), mate] at active
  have reverse : X (x * s) I ≠ 0 := by
    rw [H.X_skew]
    exact neg_ne_zero.2 active
  have physical : X (x * s) (R * s + 1 - x * s) ≠ 0 := by simpa [back] using reverse
  exact (low_only_active_grid_witness (X := X) (γ := 0) (by omega) (by omega) s1
    (by omega) x0 xR low physical).1

/-- The two private terms in the remainder-two anchor equation can survive
only at the two actual low/unprotected mates displayed here. -/
theorem remainder_two_private_mates_low
    (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s L y i : ℕ} (s1 : 1 < s) (NR : N = R * s)
    (low : LowOnlyAt X N R s L 1) (y0 : 0 < y) (yR : y < R)
    (start : R - y ≤ i) (finish : i ≤ R - 1) :
    let j := R - y + (R - 1 - i)
    let b := i * s + 1
    let c := j * s + 1
    (postCoeff X R s 1 b ≠ 0 →
      R - i ≤ L ∨ (L ∣ R - i ∧ R - i ≤ R - L)) ∧
    (postCoeff X R s 1 c ≠ 0 →
      R - j ≤ L ∨ (L ∣ R - j ∧ R - j ≤ R - L)) := by
  dsimp only
  have jR : R - y + (R - 1 - i) ≤ R - 1 := by omega
  have ib : i * s + (R - i) * s = R * s := by
    rw [← add_mul, Nat.add_sub_of_le (by omega)]
  have jb : (R - y + (R - 1 - i)) * s +
      (R - (R - y + (R - 1 - i))) * s = R * s := by
    rw [← add_mul, Nat.add_sub_of_le (by omega)]
  constructor
  · intro active
    exact remainder_two_private_mate_low H s1 NR low (x := R - i)
      (by omega) (by omega) (by omega) active
  · intro active
    exact remainder_two_private_mate_low H s1 NR low (x := R - (R - y + (R - 1 - i)))
      (by omega) (by omega) (by omega) active

/-- At the actual anchor the age-`R-a` difference equals the sum of the
two private first-post legs.  Both are kept because their residue is the
cost `1`; no homogeneous `q`-period is asserted. -/
theorem remainder_two_anchor_measured
    {Q t D q₀ p l : ℕ} {W' : ℤ → HField}
    (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    (above : Normalized (m + p) m Q p X)
    {R s i : ℕ} (s1 : 1 < s) (sp : s ∣ p) (aR : m / s < R)
    (RP : R - m / s < p / s) (NR : N = R * s)
    (split : n + 1 = (R - 1) * s + 2)
    (grid : ∀ u u', u + u' ≤ R * s → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstAllPost X N R s 0 1)
    (start : R - (m / s - Q / s) ≤ i) (finish : i ≤ R - 1) :
    let a := m / s
    let q := Q / s
    let y := a - q
    let b := i * s + 1
    let c := ((R - y) + (R - 1 - i)) * s + 1
    X (y * s) (q * s) *
      (table Y n 1 s 1 (R - a) ((i : ℤ) - q) -
       table Y n 1 s 1 (R - a) (i : ℤ)) =
      firstPostLeg X Y n R s 1 b c + firstPostLeg X Y n R s 1 c ((y * s : ℕ) : ℤ) := by
  have s0 : 0 < s := by omega
  obtain ⟨P0, q0, Pq, _, big, _⟩ := leadScore_facts data LD pQ lowm mN s0 sp
  set a := m / s with ha
  set q := Q / s with hq
  set y := a - q with hy
  have qa : q < a := by omega
  have y0 : 0 < y := by omega
  have yR : y < R := by omega
  have fit := remainder_two_regular_fit s1 NR y0 yR split start finish
  have row := early_anchor_measured data LD pQ lowm mN pre above s0 sp aR RP (γ := 0) (κ := 1)
    (by omega) (by omega) s1 (by omega) (by simpa using grid) first fit
  dsimp only at row ⊢
  have ay : a - y = q := by omega
  rw [ay] at row
  have r0 := grid_table_read Y n 1 s 1 (R - a) (i : ℤ)
  have r1 := grid_table_shift_read Y n 1 s 1 R a y (by omega) (i : ℤ)
  rw [ay] at r1
  have shift : (i : ℤ) + (y : ℤ) - (a : ℤ) = i - q := by
    rw [hy, Nat.cast_sub qa.le]
    ring
  rw [shift] at r1
  push_cast at row r0 r1 ⊢
  rw [r1, r0] at row
  exact row

/-- The exact missing comparison: at a fitted remainder-two anchor start,
the leading-age `q`-step holds if and only if the two physical private
first-post legs cancel. -/
theorem remainder_two_anchor_step_iff_private_balance
    {Q t D q₀ p l : ℕ} {W' : ℤ → HField}
    (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    (above : Normalized (m + p) m Q p X)
    {R s i : ℕ} (s1 : 1 < s) (sp : s ∣ p) (aR : m / s < R)
    (RP : R - m / s < p / s) (NR : N = R * s)
    (split : n + 1 = (R - 1) * s + 2)
    (grid : ∀ u u', u + u' ≤ R * s → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstAllPost X N R s 0 1)
    (start : R - (m / s - Q / s) ≤ i) (finish : i ≤ R - 1) :
    let a := m / s
    let q := Q / s
    let y := a - q
    let b := i * s + 1
    let c := ((R - y) + (R - 1 - i)) * s + 1
    table Y n 1 s 1 (R - a) ((i : ℤ) - q) = table Y n 1 s 1 (R - a) (i : ℤ) ↔
      firstPostLeg X Y n R s 1 b c + firstPostLeg X Y n R s 1 c ((y * s : ℕ) : ℤ) = 0 := by
  have row := remainder_two_anchor_measured data LD pQ lowm mN pre above s1 sp aR RP NR split
    grid first start finish
  have s0 : 0 < s := by omega
  obtain ⟨P0, q0, Pq, _, big, _⟩ := leadScore_facts data LD pQ lowm mN s0 sp
  have am : m / s * s = m := Nat.div_mul_cancel (sp.trans LD.p_dvd)
  have qs : Q / s * s = Q := Nat.div_mul_cancel (sp.trans pQ)
  have qa : Q / s ≤ m / s := by omega
  have active := remainder_one_anchor_coefficient_ne data pre am qs qa
  dsimp only at row ⊢
  constructor
  · intro eq
    rw [eq, sub_self, mul_zero] at row
    exact row.symm
  · intro zero
    rw [zero] at row
    exact sub_eq_zero.mp ((mul_eq_zero.mp row).resolve_left active)

end SkewExistenceAyb.History
