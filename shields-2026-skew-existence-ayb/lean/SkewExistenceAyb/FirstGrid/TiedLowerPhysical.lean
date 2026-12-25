/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FirstGrid.NonzeroPhaseHighBase

/-!
# The first tied lower physical stage (`subsec:first-grid`)

The first cost above the true zero band is normalized by one actual common
change. The pulse and the previously produced whole rows are kept on that
same transformed pair.
-/

namespace SkewExistenceAyb.FirstGrid

open SkewExistenceAyb.Offsets
open SkewGluing SkewExistenceAyb.Layers SkewRestorationClock.Words
open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Classification Finset Function
open PowerSeries (coeff)

variable {d n a e N : ℕ} {X Y : ℕ → ℕ → HField}

/-- The actual physical rows below the lag survive the initial common
substitution, by triangularity of the coefficient sum. -/
theorem lower_physical_rows_below {F₀ G₀ : Diagram}
    (h : Coequal F₀ G₀ N) (dN : d ≤ N)
    (agree : ∀ i < d, uA h.left i = uA h.right i)
    (Ψ : PowerSeries HField) :
    ∀ x q, x < d → substXY Ψ (ent h.xM) x q = 0 := by
  intro x q xd
  unfold substXY
  refine sum_eq_zero fun p hp => sum_eq_zero fun r hr => ?_
  have px := mem_range.1 hp
  rw [OneShort.rows_below_lag h dN agree (by omega) r, mul_zero]

/-- The true nonzero first leading coefficient has an actual interior
repeat at `(P+1)d`; no new physical pivot is postulated. -/
theorem lower_repeated_interior {K : Type*} [Field K] [NeZero d]
    {Y : ℕ → ℕ → K} {B : ℤ → K} {M P : ℕ}
    (skew : ∀ x q, Y x q = -Y q x) (grid : n = M * d)
    (three : 3 ≤ P) (div : P ∣ M) (lt : P < M)
    (sample : ∀ i ≤ M, B i = Y (n - i * d) (i * d))
    (period : ∀ z, B (z + P) = B z) (first : B 1 ≠ 0) :
    ∃ A, d < A ∧ A < n - d ∧ Y A (n - A) ≠ 0 := by
  have d0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have PM : 2 * P ≤ M := by
    have gap : P ∣ M - P := Nat.dvd_sub div dvd_rfl
    have lower := Nat.le_of_dvd (by omega : 0 < M - P) gap
    omega
  have PM' : P + 2 < M := by omega
  set A := (P + 1) * d with hA
  have dA : d < A := by
    have mult := Nat.mul_lt_mul_of_pos_right (show 1 < P + 1 by omega) d0
    dsimp [A]
    omega
  have An : A < n - d := by
    have mult := Nat.mul_lt_mul_of_pos_right PM' d0
    have key : (P + 1) * d + d = (P + 2) * d := by ring
    rw [grid]
    dsimp [A]
    omega
  have perB : B ((P + 1 : ℕ) : ℤ) = B 1 := by
    simpa [Nat.cast_add, add_comm] using period (1 : ℤ)
  have valB : B ((P + 1 : ℕ) : ℤ) = Y (n - A) A := by
    simpa only [← hA] using sample (P + 1) (by omega)
  have yn : Y (n - A) A ≠ 0 := by
    intro z
    have zz := valB.trans z
    rw [perB] at zz
    exact first zz
  refine ⟨A, dA, An, ?_⟩
  rw [skew]
  exact neg_ne_zero.2 yn

 
/-- Before the first unsettled lower grade, the two physical stopped powers
give the real whole post rows through `d+e`. The only interior input is an
actual leading comparison pivot; it can be supplied by the earlier periodic
leading support, not by a current-grade assumption. -/
theorem lower_first_physical_post {F₀ G₀ : Diagram} {N n d e A : ℕ}
    (h : Coequal F₀ G₀ N) {Ψ : PowerSeries HField}
    (zero : PowerSeries.constantCoeff Ψ = 0) (one : coeff 1 Ψ = 1)
    (span_eq : N = n + e) (e0 : 0 < e) (ed : e < d) (dn : d ∣ n)
    (double : 2 * d + 1 ≤ n)
    (below : VanishesBelow (ent h.xM) N n)
    (grid : ∀ i j, i + j = n → substXY Ψ (ent h.xM) i j ≠ 0 → d ∣ i)
    (band : ∀ i j, n < i + j → i + j ≤ n + e → substXY Ψ (ent h.xM) i j = 0)
    (pivot : substXY Ψ (ent h.xM) d (n - d) ≠ 0)
    (agree : ∀ i < d, uA h.left i = uA h.right i)
    (ne : uA h.left d ≠ uA h.right d)
    (dA : d < A) (An : A < n - d)
    (activeA : substXY Ψ (ent h.xM) A (n - A) ≠ 0) :
    (∀ l, 0 < l → l ≤ e → ∀ j, ent h.xM (d + l) j = 0) ∧
      ∀ x j, d < x → x ≤ d + e → substXY Ψ (ent h.xM) x j = 0 := by
  have bz : ∀ i j, i + j < n → ent h.xM i j = 0 := fun i j ij =>
    below i j (by omega) (by omega) ij
  have diag : ∀ i j, i + j = n → substXY Ψ (ent h.xM) i j = ent h.xM i j :=
    fun i j ij => substXY_diag zero one bz ij
  have lead : ∀ i j, i + j ≤ N → substXY Ψ (ent h.xM) i j =
      if i + j = n then ent h.xM i j else 0 := by
    intro i j ij
    split_ifs with eq
    · exact diag i j eq
    · rcases lt_or_gt_of_ne eq with lt | gt
      · exact substXY_eq_zero bz lt
      · exact band i j gt (by omega)
  have active : ent h.xM d (n - d) ≠ 0 := by
    rwa [diag d (n - d) (by omega)] at pivot
  have least : ∀ i < d, ent h.xM i (n - i) = 0 := fun i id =>
    OneShort.rows_below_lag h (by omega) agree id _
  have period : ∀ i ≤ n, ent h.xM i (n - i) ≠ 0 → d ∣ i := by
    intro i in' nz
    exact grid i (n - i) (by omega) (by rwa [diag i (n - i) (by omega)])
  have square : ∀ i j, i + d ≤ n → j + d ≤ n → n < i + j → i + j ≤ n + e →
      substXY Ψ (ent h.xM) i j = 0 := by
    intro i j _ _ lo hi
    exact band i j lo hi
  have actualA : ent h.xM A (n - A) ≠ 0 := by
    rwa [diag A (n - A) (by omega)] at activeA
  have norm : ∀ u, 0 < u → u ≤ e → substXY Ψ (ent h.xM) (n - d) (d + u) = 0 := by
    intro u u0 ue
    exact band _ _ (by omega) (by omega)
  exact natural_post_rows h zero one span_eq e0 ed dn double below lead active least period
    agree ne ed square dA An actualA norm

 
/-- The physical pulse interval gives the true negative cycle blank using
only positive pairs of the actual first component. -/
theorem lower_pulse_negative [NeZero d]
    (four : 4 * d ≤ n) (a0 : 0 < a) (ae : a ≤ e) (ed : e < d)
    (skewX : ∀ i j, X i j = -X j i) {F : ZMod d → HField}
    (values : ∀ i, 0 < i → i < n + a → X (n + a - i) i = F i)
    (odd : ∀ z, F ((a : ZMod d) - z) = -F z)
    (profile : ℤ → HField)
    (slice : ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a → X u v = profile (-(u : ℤ)))
    (physical_blank : ∀ z : ℤ, -(e : ℤ) ≤ z → z ≤ -(a : ℤ) - 1 → profile z = 0) :
    ∀ r : ℕ, 0 < r → r ≤ e - a → F (-(r : ZMod d)) = 0 := by
  intro r r0 re
  have physical : X (a + r) (n - r) = 0 := by
    rw [slice (a + r) (n - r) (by omega) (by omega) (by omega)]
    apply physical_blank <;> push_cast <;> omega
  have value := values (a + r) (by omega) (by omega)
  rw [show n + a - (a + r) = n - r by omega, Nat.cast_add, skewX,
    physical, neg_zero] at value
  have o := odd (-(r : ZMod d))
  rw [sub_neg_eq_add, ← value] at o
  exact neg_eq_zero.mp o.symm

 
/-- The literal fresh coefficient at the first unsettled lower grade,
using only the raw comparison grid and its actual nonzero pivot. -/
theorem lower_first_anchor [NeZero d]
    (four : 4 * d ≤ n) (dn : d ∣ n) (ed : e + 1 < d)
    (below : ∀ x q, x + q < n → Y x q = 0)
    (grid : ∀ x q, x + q = n → Y x q ≠ 0 → d ∣ x)
    (pivot : Y (n - d) d ≠ 0) :
    ∃ θ : HField, substXY (shift θ (e + 1)) Y (n - d) (d + (e + 1)) = 0 := by
  have d0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have off : ¬d ∣ e + 1 := Nat.not_dvd_of_pos_of_lt (by omega) ed
  have src : Y (n - d - (e + 1)) (d + (e + 1)) = 0 := by
    by_contra nz
    have first := grid _ _ (by omega) nz
    have other : d ∣ d + (e + 1) := by
      have h := Nat.dvd_sub dn first
      rwa [show n - (n - d - (e + 1)) = d + (e + 1) by omega] at h
    exact off ((Nat.dvd_add_right (dvd_rfl : d ∣ d)).1 other)
  have dne : (d : HField) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have slope : (d : HField) * Y (n - d) d ≠ 0 := mul_ne_zero dne pivot
  let θ : HField := -Y (n - d) (d + (e + 1)) / ((d : HField) * Y (n - d) d)
  refine ⟨θ, ?_⟩
  have f := substXY_shift_at θ (s := e + 1) (by omega) below
    (i := n - d) (j := d + (e + 1)) (by omega)
  rw [show d + (e + 1) - (e + 1) = d by omega, src, mul_zero, zero_add] at f
  rw [f]
  dsimp [θ]
  field_simp
  ring

/-- Whole rows below the physical lag survive a common postcomposition of
any order, without a cutoff on the column. -/
theorem lower_preserve_low_rows (rowbelow : ∀ x q, x < d → Y x q = 0)
    (θ : HField) (s : ℕ) :
    ∀ x q, x < d → substXY (shift θ s) Y x q = 0 := by
  intro x q xd
  unfold substXY
  refine sum_eq_zero fun p hp => sum_eq_zero fun r hr => ?_
  have px := mem_range.1 hp
  rw [rowbelow p r (by omega), mul_zero]

 
/-- At the first lower grade, the whole previously obtained post rows
`d<x≤d+e` persist on every column, not just on one diagonal. -/
theorem lower_first_post_rows [NeZero d]
    (rowbelow : ∀ x q, x < d → Y x q = 0)
    (post : ∀ x q, d < x → x ≤ d + e → Y x q = 0)
    (θ : HField) :
    ∀ x q, d < x → x ≤ d + e → substXY (shift θ (e + 1)) Y x q = 0 := by
  intro x q dx xe
  unfold substXY
  refine sum_eq_zero fun p hp => sum_eq_zero fun r hr => ?_
  have px := mem_range.1 hp
  rcases lt_trichotomy p d with lt | eq | gt
  · rw [rowbelow p r lt, mul_zero]
  · subst p
    rw [powC_shift θ (e + 1) (show x < d + (e + 1) by omega),
      ite_eq_right (by omega), zero_mul, zero_mul]
  · rw [post p r gt (by omega), mul_zero]

/-- The inherited whole post rows directly give the exact `TiedData.post`
field at the first unsettled lower grade after its common change. -/
theorem lower_first_post_at_grade [NeZero d]
    (a0 : 0 < a)
    (rowbelow : ∀ x q, x < d → Y x q = 0)
    (post : ∀ x q, d < x → x ≤ d + e → Y x q = 0)
    (θ : HField) :
    ∀ x q, d < x → x + a ≤ d + (e + 1) → x + q = n + (e + 1) →
      substXY (shift θ (e + 1)) Y x q = 0 := by
  intro x q dx bound total
  exact lower_first_post_rows rowbelow post θ x q dx (by omega)

 
/-- Any later common change above an already proved row cutoff preserves
those actual whole rows, independently of its action on later rows. -/
theorem lower_preserve_post_prefix [NeZero d]
    (rowbelow : ∀ x q, x < d → Y x q = 0)
    {c s : ℕ} (cs : c < s)
    (post : ∀ x q, d < x → x ≤ d + c → Y x q = 0)
    (θ : HField) :
    ∀ x q, d < x → x ≤ d + c → substXY (shift θ s) Y x q = 0 := by
  intro x q dx xc
  unfold substXY
  refine sum_eq_zero fun p hp => sum_eq_zero fun r hr => ?_
  have px := mem_range.1 hp
  rcases lt_trichotomy p d with lt | eq | gt
  · rw [rowbelow p r lt, mul_zero]
  · subst p
    rw [powC_shift θ s (show x < d + s by omega),
      ite_eq_right (by omega), zero_mul, zero_mul]
  · rw [post p r gt (by omega), mul_zero]

/-- Every later change of order above the first pulse cost preserves the
actual pulse, its profile, and every lower total literally. -/
theorem lower_preserve_pulse (belowX : ∀ x q, x + q < n → X x q = 0)
    (belowY : ∀ x q, x + q < n → Y x q = 0)
    {s : ℕ} (s0 : 0 < s) (as : a < s) (θ : HField)
    (profile : ℤ → HField)
    (slice : ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a → X u v = profile (-(u : ℤ))) :
    (∀ i j, i + j < n + s → substXY (shift θ s) X i j = X i j ∧
      substXY (shift θ s) Y i j = Y i j) ∧
    ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a →
      substXY (shift θ s) X u v = profile (-(u : ℤ)) := by
  refine ⟨?_, ?_⟩
  · intro i j total
    exact ⟨substXY_eq_of_lt θ s0 belowX total, substXY_eq_of_lt θ s0 belowY total⟩
  · intro u v u0 v0 total
    rw [substXY_eq_of_lt θ s0 belowX (by omega)]
    exact slice u v u0 v0 total

 
/-- A common change at `e+1` simultaneously normalizes the actual anchor,
retains every earlier coefficient and post row, and leaves the complete
positive-pair pulse slice (hence all of its physical blanks) unchanged. -/
theorem lower_first_stage [NeZero d]
    (four : 4 * d ≤ n) (dn : d ∣ n) (ae : a ≤ e) (ed : e + 1 < d)
    (belowX : ∀ x q, x + q < n → X x q = 0)
    (belowY : ∀ x q, x + q < n → Y x q = 0)
    (grid : ∀ x q, x + q = n → Y x q ≠ 0 → d ∣ x)
    (pivot : Y (n - d) d ≠ 0)
    (rowbelow : ∀ x q, x < d → Y x q = 0)
    (post : ∀ x q, d < x → x ≤ d + e → Y x q = 0)
    (profile : ℤ → HField)
    (slice : ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a → X u v = profile (-(u : ℤ))) :
    ∃ θ : HField,
      substXY (shift θ (e + 1)) Y (n - d) (d + (e + 1)) = 0 ∧
      (∀ i j, i + j < n + (e + 1) →
        substXY (shift θ (e + 1)) X i j = X i j ∧
        substXY (shift θ (e + 1)) Y i j = Y i j) ∧
      (∀ x q, d < x → x ≤ d + e → substXY (shift θ (e + 1)) Y x q = 0) ∧
      ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a →
        substXY (shift θ (e + 1)) X u v = profile (-(u : ℤ)) := by
  obtain ⟨θ, anchor⟩ := lower_first_anchor four dn ed belowY grid pivot
  refine ⟨θ, anchor, ?_, lower_first_post_rows rowbelow post θ, ?_⟩
  · intro i j total
    exact ⟨substXY_eq_of_lt θ (by omega) belowX total,
      substXY_eq_of_lt θ (by omega) belowY total⟩
  · intro u v u0 v0 total
    rw [substXY_eq_of_lt θ (by omega) belowX (by omega)]
    exact slice u v u0 v0 total

/-- The common first-grade change preserves the actual site equations and
old support, because the pulse cost precedes `e+1`. -/
theorem lower_first_site_arrays
    (S : SiteArrays d n a N X Y) (ae : a ≤ e)
    (belowX : ∀ x q, x + q < n → X x q = 0) (θ : HField) :
    SiteArrays d n a N (substXY (shift θ (e + 1)) X)
      (substXY (shift θ (e + 1)) Y) := by
  refine ⟨?_, S.d_n, S.a_pos, S.a_lt, S.fit, ?_, ?_⟩
  · refine ⟨substXY_skew _ _ S.X_skew, substXY_skew _ _ S.Y_skew, ?_, ?_⟩
    · intro x hx y hy z hz
      exact polarized_subst (constantCoeff_shift θ (e + 1)) X Y S.polarized hx hy hz
    · intro i j total
      exact substXY_eq_zero S.Y_below total
  · exact substXY_row_zero _ _ S.X_row
  · intro x q total nz
    apply S.X_old x q total
    rwa [substXY_eq_of_lt θ (by omega) belowX (by omega)] at nz

/-- At the first grade, the entire active-lower contract is produced:
every positive predecessor multiplier is actually zero by the true band. -/
theorem lower_first_active [NeZero d]
    (S : SiteArrays d n a N X Y) (ae : a ≤ e)
    (belowX : ∀ x q, x + q < n → X x q = 0)
    (grid : ∀ x q, x + q = n → Y x q ≠ 0 → d ∣ x)
    (band : ∀ x q, n < x + q → x + q ≤ n + e → Y x q = 0)
    (θ : HField) :
    ActiveLowerGrades d n a N (e + 1)
      (substXY (shift θ (e + 1)) X) (substXY (shift θ (e + 1)) Y) := by
  have bandlift : ∀ g v, 0 < g → g < e + 1 →
      lift (substXY (shift θ (e + 1)) Y) n g v = 0 := by
    intro g v g0 ge
    unfold lift zEntry
    split_ifs with c
    swap
    · rfl
    rw [Int.toNat_natCast, substXY_eq_of_lt θ (by omega) S.Y_below (by omega)]
    exact band _ _ (by omega) (by omega)
  refine ⟨lower_first_site_arrays S ae belowX θ, ?_, ?_, ?_⟩
  · intro x q total nz
    apply grid x q total
    rwa [substXY_eq_of_lt θ (by omega) S.Y_below (by omega)] at nz
  · intro g v g0 gs off nz
    exact absurd (bandlift g v g0 gs) nz
  · intro g v g0 gs off nz
    exact absurd (bandlift g v g0 gs) nz

/-- The physical low and post rows provide the entire regular base at the
first unsettled lower grade. The actual singular residue is excluded. -/
theorem lower_first_base [NeZero d]
    (S : SiteArrays d n a N X Y) (four : 4 * d ≤ n) (ae : a ≤ e)
    (_ed : e + 1 < d)
    (rowbelow : ∀ x q, x < d → Y x q = 0)
    (post : ∀ x q, d < x → x ≤ d + e → Y x q = 0) (θ : HField) :
    ∀ i : ℕ, 0 < i → i ≤ d → (i : ZMod d) ≠ a →
      (i : ZMod d) ≠ a - ((e + 1 : ℕ) : ZMod d) →
      lift (substXY (shift θ (e + 1)) Y) n (e + 1) (n + a - i) = 0 := by
  have := S.a_pos
  have := S.a_lt
  intro i i0 id ia ir
  have value : lift (substXY (shift θ (e + 1)) Y) n (e + 1) (n + a - i) =
      substXY (shift θ (e + 1)) Y (e + 1 + i - a) (n + a - i) := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + (e + 1 : ℕ) - (n + a - i : ℕ)).toNat =
        e + 1 + i - a by omega]
  rw [value]
  by_cases low : e + 1 + i - a < d
  · exact lower_preserve_low_rows rowbelow θ (e + 1) _ _ low
  have neq : e + 1 + i - a ≠ d := by
    intro h
    apply ir
    have eq : d + a = e + 1 + i := by omega
    have z := congrArg (Nat.cast : ℕ → ZMod d) eq
    push_cast at z
    rw [ZMod.natCast_self] at z
    push_cast
    linear_combination -z
  exact lower_first_post_rows rowbelow post θ _ _ (by omega) (by omega)

/-- Every actual off-off entry at the first unsettled lower grade vanishes.
This proof requires no future `TiedData.norm` or `TiedData.post` fields. -/
theorem lower_first_off_off [NeZero d] [NeZero (2 : HField)]
    (S : SiteArrays d n a N X Y) (four : 4 * d ≤ n) (ae : a ≤ e)
    (ed : e + 1 < d)
    (belowX : ∀ x q, x + q < n → X x q = 0)
    (grid : ∀ x q, x + q = n → Y x q ≠ 0 → d ∣ x)
    (band : ∀ x q, n < x + q → x + q ≤ n + e → Y x q = 0)
    (rowbelow : ∀ x q, x < d → Y x q = 0)
    (post : ∀ x q, d < x → x ≤ d + e → Y x q = 0)
    {F : ZMod d → HField} (cycle : OddCycle F (a : ZMod d))
    (values : ∀ i, 0 < i → i < n + a → X (n + a - i) i = F i)
    (θ : HField) {x q : ℕ} (sum : x + q = n + (e + 1))
    (ox : ¬d ∣ x) (oq : ¬d ∣ q) :
    substXY (shift θ (e + 1)) Y x q = 0 := by
  have := S.a_pos
  have := S.a_lt
  have L := lower_first_active S ae belowX grid band θ
  have base := lower_first_base S four ae ed rowbelow post θ
  have sample : ∀ i, 0 < i → i < n + a →
      substXY (shift θ (e + 1)) X (n + a - i) i = F i := by
    intro i i0 iA
    rw [substXY_eq_of_lt θ (by omega) belowX (by omega)]
    exact values i i0 iA
  by_cases xd : x < d
  · exact lower_preserve_low_rows rowbelow θ (e + 1) x q xd
  have xgt : d < x := by
    have : x ≠ d := fun h => ox (h ▸ dvd_rfl)
    omega
  by_cases qd : q < d
  · rw [substXY_skew _ _ S.Y_skew, lower_preserve_low_rows rowbelow θ (e + 1) q x qd,
      neg_zero]
  have qgt : d < q := by
    have : q ≠ d := fun h => oq (h ▸ dvd_rfl)
    omega
  have n0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.d_n
  have qA : q ≤ n + a := by omega
  have ci : ((n + a - q : ℕ) : ZMod d) = a - q := by
    rw [Nat.cast_sub qA, Nat.cast_add, n0, zero_add]
  have r1 : ((n + a - q : ℕ) : ZMod d) ≠ a := by
    rw [ci]
    intro c
    exact oq ((ZMod.natCast_eq_zero_iff _ _).1 (by linear_combination -c))
  have r2 : ((n + a - q : ℕ) : ZMod d) ≠ a - (e + 1 : ℕ) := by
    rw [ci]
    intro c
    refine ox ((ZMod.natCast_eq_zero_iff _ _).1 ?_)
    have eq := congrArg (Nat.cast : ℕ → ZMod d) sum
    rw [Nat.cast_add, Nat.cast_add, n0, zero_add] at eq
    linear_combination eq + c
  have out := L.regular_vanish (by omega) cycle sample base
    (i := n + a - q) (by omega) (by omega) (by omega) r1 r2
  unfold lift zEntry at out
  rwa [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
    show ((n : ℤ) + (e + 1 : ℕ) - (n + a - (n + a - q) : ℕ)).toNat = x by omega,
    show n + a - (n + a - q) = q by omega] at out

 
/-- The first unsettled lower grade is sealed on the actual changed pair:
its anchor, exact post-field, regular off-off entries, earlier coefficients,
and the entire proper pulse are all produced together. -/
theorem lower_first_sealed_regular [NeZero d] [NeZero (2 : HField)]
    (S : SiteArrays d n a N X Y) (four : 4 * d ≤ n) (ae : a ≤ e)
    (ed : e + 1 < d)
    (belowX : ∀ x q, x + q < n → X x q = 0)
    (grid : ∀ x q, x + q = n → Y x q ≠ 0 → d ∣ x)
    (band : ∀ x q, n < x + q → x + q ≤ n + e → Y x q = 0)
    (pivot : Y (n - d) d ≠ 0)
    (rowbelow : ∀ x q, x < d → Y x q = 0)
    (post : ∀ x q, d < x → x ≤ d + e → Y x q = 0)
    {F : ZMod d → HField} (cycle : OddCycle F (a : ZMod d))
    (values : ∀ i, 0 < i → i < n + a → X (n + a - i) i = F i)
    (profile : ℤ → HField)
    (slice : ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a → X u v = profile (-(u : ℤ))) :
    ∃ θ : HField,
      substXY (shift θ (e + 1)) Y (n - d) (d + (e + 1)) = 0 ∧
      (∀ x q, d < x → x + a ≤ d + (e + 1) → x + q = n + (e + 1) →
        substXY (shift θ (e + 1)) Y x q = 0) ∧
      (∀ x q, x + q = n + (e + 1) → ¬d ∣ x → ¬d ∣ q →
        substXY (shift θ (e + 1)) Y x q = 0) ∧
      (∀ i j, i + j < n + (e + 1) →
        substXY (shift θ (e + 1)) X i j = X i j ∧
        substXY (shift θ (e + 1)) Y i j = Y i j) ∧
      ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a →
        substXY (shift θ (e + 1)) X u v = profile (-(u : ℤ)) := by
  obtain ⟨θ, anchor, keep, post', pulse'⟩ :=
    lower_first_stage four S.d_n ae ed belowX S.Y_below grid pivot rowbelow post profile slice
  refine ⟨θ, anchor, ?_, ?_, keep, pulse'⟩
  · exact lower_first_post_at_grade S.a_pos rowbelow post θ
  · intro x q total ox oq
    exact lower_first_off_off S four ae ed belowX grid band rowbelow post cycle values θ
      total ox oq

 
/-- The actual first lower stage from the two physical matrices: the
repeated leading pivot gives the genuine stopped-power rows, then one
common change normalizes grade `e+1` and preserves those rows and the
already-fixed pulse. -/
theorem physical_first_lower_stage {F₀ G₀ : Diagram} {N n d a e M P : ℕ}
    {F : ZMod d → HField} {B : ℤ → HField} [NeZero d]
    (h : Coequal F₀ G₀ N) {Ψ : PowerSeries HField}
    (zero : PowerSeries.constantCoeff Ψ = 0) (one : coeff 1 Ψ = 1)
    (span_eq : N = n + e) (a0 : 0 < a) (ae : a ≤ e) (ed : e + 1 < d)
    (four : 4 * d ≤ n) (nM : n = M * d)
    (three : 3 ≤ P) (pdiv : P ∣ M) (pM : P < M)
    (belowX : VanishesBelow (ent h.turn.xM) N n)
    (belowY : VanishesBelow (ent h.xM) N n)
    (agree : ∀ i < d, uA h.left i = uA h.right i)
    (ne : uA h.left d ≠ uA h.right d)
    (grid : ∀ i j, i + j = n → substXY Ψ (ent h.xM) i j ≠ 0 → d ∣ i)
    (band : ∀ i j, n < i + j → i + j ≤ n + e → substXY Ψ (ent h.xM) i j = 0)
    (sample : ∀ i ≤ M, B i = substXY Ψ (ent h.xM) (n - i * d) (i * d))
    (periodB : ∀ z, B (z + P) = B z) (firstB : B 1 ≠ 0)
    (values : ∀ i, 0 < i → i < n + a →
      substXY Ψ (ent h.turn.xM) (n + a - i) i = F i)
    (odd : ∀ z, F ((a : ZMod d) - z) = -F z)
    (profile : ℤ → HField) (profile_period : Periodic profile (d : ℤ))
    (slice : ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a →
      substXY Ψ (ent h.turn.xM) u v = profile (-(u : ℤ)))
    (physical_blank : ∀ z : ℤ, -(e : ℤ) ≤ z → z ≤ -(a : ℤ) - 1 → profile z = 0) :
    ∃ θ : HField,
      (∀ l, 0 < l → l ≤ e → ∀ j, ent h.xM (d + l) j = 0) ∧
      substXY (shift θ (e + 1)) (substXY Ψ (ent h.xM))
        (n - d) (d + (e + 1)) = 0 ∧
      (∀ i j, i + j < n + (e + 1) →
        substXY (shift θ (e + 1)) (substXY Ψ (ent h.turn.xM)) i j =
            substXY Ψ (ent h.turn.xM) i j ∧
          substXY (shift θ (e + 1)) (substXY Ψ (ent h.xM)) i j =
            substXY Ψ (ent h.xM) i j) ∧
      (∀ x q, x < d → substXY (shift θ (e + 1)) (substXY Ψ (ent h.xM)) x q = 0) ∧
      (∀ x q, d < x → x ≤ d + e →
        substXY (shift θ (e + 1)) (substXY Ψ (ent h.xM)) x q = 0) ∧
      (∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a →
        substXY (shift θ (e + 1)) (substXY Ψ (ent h.turn.xM)) u v =
          profile (-(u : ℤ))) ∧
      (∀ r : ℕ, 0 < r → r ≤ e - a →
        substXY (shift θ (e + 1)) (substXY Ψ (ent h.turn.xM)) (a + r) (n - r) = 0) ∧
      (∀ i, 0 < i → i < n + a →
        substXY (shift θ (e + 1)) (substXY Ψ (ent h.turn.xM)) (n + a - i) i = F i) ∧
      (∀ r : ℕ, 0 < r → r ≤ e - a → F (-(r : ZMod d)) = 0) ∧
      Periodic profile (d : ℤ) := by
  have d0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have dn : d ∣ n := by rw [nM]; exact dvd_mul_left d M
  have rawX : ∀ i j, i + j < n → ent h.turn.xM i j = 0 := fun i j ij =>
    belowX i j (by omega) (by omega) ij
  have rawY : ∀ i j, i + j < n → ent h.xM i j = 0 := fun i j ij =>
    belowY i j (by omega) (by omega) ij
  have loX : ∀ i j, i + j < n → substXY Ψ (ent h.turn.xM) i j = 0 :=
    fun _ _ total => substXY_eq_zero rawX total
  have loY : ∀ i j, i + j < n → substXY Ψ (ent h.xM) i j = 0 :=
    fun _ _ total => substXY_eq_zero rawY total
  have skewY := substXY_skew Ψ (ent h.xM) h.ent_skew
  have skewX := substXY_skew Ψ (ent h.turn.xM) h.turn.ent_skew
  have samp1 := sample 1 (by omega)
  have p1 : substXY Ψ (ent h.xM) (n - d) d ≠ 0 := by
    intro z
    simp only [Nat.one_mul, Int.natCast_one] at samp1
    rw [z] at samp1
    exact firstB samp1
  have p2 : substXY Ψ (ent h.xM) d (n - d) ≠ 0 := by
    rw [skewY]
    exact neg_ne_zero.2 p1
  obtain ⟨A, dA, An, activeA⟩ :=
    lower_repeated_interior skewY nM three pdiv pM sample periodB firstB
  have physical := lower_first_physical_post h zero one span_eq (by omega) (by omega) dn
    (by omega) belowY grid band p2 agree ne dA An activeA
  have rows := lower_physical_rows_below h (d := d) (by omega) agree Ψ
  obtain ⟨θ, anchor, keep, post', pulse'⟩ :=
    lower_first_stage (X := substXY Ψ (ent h.turn.xM)) (Y := substXY Ψ (ent h.xM))
      four dn ae ed loX loY grid p1 rows physical.2 profile slice
  have blanks := lower_pulse_negative (X := substXY Ψ (ent h.turn.xM)) four a0 ae
    (by omega) skewX values odd profile slice physical_blank
  refine ⟨θ, physical.1, anchor, keep, lower_preserve_low_rows rows θ (e + 1),
    post', pulse', ?_, ?_, blanks, profile_period⟩
  · intro r r0 re
    rw [pulse' (a + r) (n - r) (by omega) (by omega) (by omega)]
    apply physical_blank <;> push_cast <;> omega
  · intro i i0 iA
    rw [(keep (n + a - i) i (by omega)).1]
    exact values i i0 iA

 
/-- If the initial zero band already reaches `d-1`, the inherited true
low rows and whole post rows produce *all* lower normalization and post
fields of `TiedData`; no lower-grade induction remains in this case. -/
theorem full_band_completes_tied {K : Type*} [Field K]
    {X Y : ℕ → ℕ → K} {F : ZMod d → K} {B : ℤ → K} {M P : ℕ}
    (S : SiteArrays d n a N X Y) (ae : a ≤ e) (last : e + 1 = d) (four : 4 * d ≤ n)
    (Xbelow : ∀ x q, x + q < n → X x q = 0)
    (lead : ∀ x q, x + q = n → Y x q ≠ 0 → d ∣ x)
    (grid : n = M * d) (three : 3 ≤ P) (pdiv : P ∣ M) (pM : P < M)
    (rowbelow : ∀ x q, x < d → Y x q = 0)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (band : ∀ x q, n < x + q → x + q ≤ n + e → Y x q = 0)
    (disjoint : ∀ x q, x + q = n → X x q ≠ 0 → Y x q = 0)
    (cycle : OddCycle F (a : ZMod d))
    (values : ∀ i, 0 < i → i < n + a → X (n + a - i) i = F i)
    (sample : ∀ i ≤ M, B i = zEntry Y (n - i * d : ℕ) (i * d : ℕ))
    (odd : ∀ z, B (-z) = -B z)
    (period : ∀ z, B (z + P) = B z) (first : B 1 ≠ 0)
    (active : ∀ i ≤ M, X (n - i * d) (i * d) ≠ 0 → P ∣ i) :
    TiedData d n a e N M P X Y F B := by
  have := S.a_pos
  refine ⟨S, ae, Xbelow, lead, grid, three, pdiv, pM, ?_, band, ?_, ?_,
    disjoint, cycle, values, sample, odd, period, first, active⟩
  · intro x q xd total
    exact rowbelow x q xd
  · intro h h0 hd
    exact band _ _ (by omega) (by omega)
  · intro h x q hd dx bound total
    apply post x q dx
    omega

 
end SkewExistenceAyb.FirstGrid
