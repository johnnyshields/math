/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FirstGrid.NonzeroPhaseHighBase

/-!
# Physical inputs to the high-grade induction (`subsec:first-grid`)

The pulse blank is read at an actual positive pair, and the two physical
post-row powers are obtained from the earlier tied data on the same table.
-/

namespace SkewExistenceAyb.FirstGrid

open SkewExistenceAyb.Offsets
open SkewGluing SkewExistenceAyb.Layers SkewRestorationClock.Words
open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Classification Finset Function
open PowerSeries (coeff)

variable {K : Type*} [Field K]
variable {d n a e N M P : ℕ} {X Y : ℕ → ℕ → K}
variable {F : ZMod d → K} {B : ℤ → K}

/-- The actual positive-pair pulse reading and its earlier physical
negative interval imply the cycle blank of `eq:common-small`. -/
theorem pulse_negative_blank [NeZero d]
    (D : TiedData d n a e N M P X Y F B) (ed : e < d)
    (profile : ℤ → K) (per : Periodic profile (d : ℤ))
    (slice : ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a → X u v = profile (-(u : ℤ)))
    (physical_blank : ∀ z : ℤ, -(e : ℤ) ≤ z → z ≤ -(a : ℤ) - 1 → profile z = 0) :
    ∀ r : ℕ, 0 < r → r ≤ e - a → F (-(r : ZMod d)) = 0 := by
  have := D.a_pos
  have := D.M4
  intro r r0 re
  let j := d - r
  have j0 : 0 < j := by dsimp [j]; omega
  have jn : j < n + a := by dsimp [j]; omega
  have cast : (j : ZMod d) = -(r : ZMod d) := by
    dsimp [j]
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
  have value := D.values j j0 jn
  have read := slice (n + a - j) j (by omega) j0 (by omega)
  rw [read, cast] at value
  have idx : -((n + a - j : ℕ) : ℤ) = -(a : ℤ) - r + (1 - (M : ℤ)) * d := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, D.grid, Nat.cast_mul]
    dsimp [j]
    rw [Nat.cast_sub (by omega)]
    ring
  have shift : profile (-(a : ℤ) - r + (1 - (M : ℤ)) * d) =
      profile (-(a : ℤ) - r) := by
    simpa using per.int_mul (1 - (M : ℤ)) (-(a : ℤ) - r)
  rw [idx, shift] at value
  have z := physical_blank (-(a : ℤ) - r) (by omega) (by omega)
  rw [z] at value
  exact value.symm

/-- The actual pulse zeros at positive pairs imply both positive and
negative cycle blanks, without using a nonproper zero-phase lift. -/
theorem pulse_blank_from_positive_pairs [NeZero d]
    (D : TiedData d n a e N M P X Y F B) (ed : e < d)
    (physical : ∀ r : ℕ, 0 < r → r ≤ e - a → X (a + r) (n - r) = 0) :
    ∀ r : ℕ, 0 < r → r ≤ e - a →
      F ((a : ZMod d) + r) = 0 ∧ F (-(r : ZMod d)) = 0 := by
  have := D.a_pos
  have := D.M4
  intro r r0 re
  have read := D.values (a + r) (by omega) (by omega)
  have positive : F ((a : ZMod d) + r) = 0 := by
    rw [show n + a - (a + r) = n - r by omega, Nat.cast_add] at read
    rw [D.X_skew, physical r r0 re, neg_zero] at read
    exact read.symm
  have odd := D.cycle.odd (-(r : ZMod d))
  rw [sub_neg_eq_add, positive] at odd
  exact ⟨positive, neg_eq_zero.mp odd.symm⟩

/-- The earlier negative physical profile interval is read at the actual
positive pairs `(a+r,n-r)`. -/
theorem pulse_positive_pairs_from_profile
    (D : TiedData d n a e N M P X Y F B) (ed : e < d)
    (profile : ℤ → K)
    (slice : ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a → X u v = profile (-(u : ℤ)))
    (physical_blank : ∀ z : ℤ, -(e : ℤ) ≤ z → z ≤ -(a : ℤ) - 1 → profile z = 0) :
    ∀ r : ℕ, 0 < r → r ≤ e - a → X (a + r) (n - r) = 0 := by
  have := D.a_pos
  have := D.M4
  intro r r0 re
  rw [slice (a + r) (n - r) (by omega) (by omega) (by omega)]
  apply physical_blank <;> push_cast <;> omega

 
/-- The true physical lag rows remain zero after any common substitution:
the triangular coefficient sum never reads above the requested row. -/
theorem tied_physical_rows_below {F₀ G₀ : Diagram} {N d : ℕ}
    (h : Coequal F₀ G₀ N) (dN : d ≤ N)
    (agree : ∀ i < d, uA h.left i = uA h.right i)
    (Ψ : PowerSeries HField) :
    ∀ x q, x < d → substXY Ψ (ent h.xM) x q = 0 := by
  intro x q xd
  unfold substXY
  refine sum_eq_zero fun p hp => sum_eq_zero fun r hr => ?_
  have px := mem_range.1 hp
  rw [OneShort.rows_below_lag h dN agree (by omega) r, mul_zero]

 
/-- The two physical powers produce the whole post rows already from the
tied lower-stage data. An actual interior pivot is obtained from `B(1)`
by its given period; it is not an additional existence premise. -/
theorem tied_natural_post_rows {F₀ G₀ : Diagram} {N n d a e M P : ℕ}
    {X : ℕ → ℕ → HField} {F : ZMod d → HField} {B : ℤ → HField}
    [NeZero d] [NeZero (2 : HField)]
    (h : Coequal F₀ G₀ N) {Ψ : PowerSeries HField}
    (zero : PowerSeries.constantCoeff Ψ = 0) (one : coeff 1 Ψ = 1)
    (D : TiedData d n a e N M P X (substXY Ψ (ent h.xM)) F B)
    (rowbelow : ∀ x q, x < d → substXY Ψ (ent h.xM) x q = 0)
    (span_eq : N = n + e) (ed : e < d)
    (below : VanishesBelow (ent h.xM) N n)
    (agree : ∀ i < d, uA h.left i = uA h.right i)
    (ne : uA h.left d ≠ uA h.right d) :
    (∀ l, 0 < l → l < d → ∀ j, ent h.xM (d + l) j = 0) ∧
      ∀ x j, d < x → x < 2 * d → substXY Ψ (ent h.xM) x j = 0 := by
  have := D.a_pos
  have := D.a_le
  have := D.M4
  have d0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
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
      · exact D.Y_below i j lt
      · exact D.grades i j gt (by omega)
  have active : ent h.xM d (n - d) ≠ 0 := by
    rw [← diag d (n - d) (by omega)]
    exact D.pivot
  have least : ∀ i < d, ent h.xM i (n - i) = 0 := by
    intro i id
    rw [← diag i (n - i) (by omega)]
    exact rowbelow i _ id
  have period : ∀ i ≤ n, ent h.xM i (n - i) ≠ 0 → d ∣ i := by
    intro i in' nz
    exact D.lead i (n - i) (by omega) (by rwa [diag i (n - i) (by omega)])
  have cd : d - 1 < d := by omega
  have square : ∀ i j, i + d ≤ n → j + d ≤ n → n < i + j → i + j ≤ n + (d - 1) →
      substXY Ψ (ent h.xM) i j = 0 := by
    intro i j id jd lo hi
    by_contra nz
    have sup := (D.settled (h := i + j - n) (by omega) (by omega)).support i j (by omega) nz
    rcases sup.2 with cap | cap <;> omega
  have PM : 2 * P ≤ M := by
    have hP := D.P_lt
    have div : P ∣ M - P := Nat.dvd_sub D.P_M dvd_rfl
    have lower := Nat.le_of_dvd (by omega : 0 < M - P) div
    omega
  have PM' : P + 2 < M := by have := D.three; omega
  set A := (P + 1) * d with hA
  have dA : d < A := by
    have mult := Nat.mul_lt_mul_of_pos_right (show 1 < P + 1 by have := D.three; omega) d0
    dsimp [A]
    omega
  have An : A < n - d := by
    have mult := Nat.mul_lt_mul_of_pos_right PM' d0
    have key : (P + 1) * d + d = (P + 2) * d := by ring
    rw [D.grid]
    dsimp [A]
    omega
  have Ale : A ≤ n := by omega
  have perB : B ((P + 1 : ℕ) : ℤ) = B 1 := by
    simpa [Nat.cast_add, add_comm] using D.periodic (1 : ℤ)
  have sample := D.sample (P + 1) (by omega)
  have valB : B ((P + 1 : ℕ) : ℤ) =
      substXY Ψ (ent h.xM) (n - A) A := by
    unfold zEntry at sample
    simpa only [Int.natCast_nonneg, and_self, ↓reduceIte, Int.toNat_natCast, ← hA] using sample
  have yn : substXY Ψ (ent h.xM) (n - A) A ≠ 0 := by
    intro z
    have zz := valB.trans z
    rw [perB] at zz
    exact D.first zz
  have ya : substXY Ψ (ent h.xM) A (n - A) ≠ 0 := by
    rw [D.Y_skew]
    exact neg_ne_zero.2 yn
  have activeA : ent h.xM A (n - A) ≠ 0 := by
    rwa [diag A (n - A) (by omega)] at ya
  have result := natural_post_rows h zero one span_eq (by omega) ed D.d_n (by omega) below lead
    active least period agree ne cd square dA An activeA
    (fun u u0 uc => D.norm u u0 (by omega))
  refine ⟨?_, ?_⟩
  · intro l l0 ld j
    exact result.1 l l0 (by omega) j
  · intro x j dx x2
    exact result.2 x j dx (by omega)

 
/-- One actual change above `d` preserves the tied lower-stage structure,
the whole low rows, and the whole post rows. -/
theorem tied_fresh_transport [NeZero d]
    {X Y : ℕ → ℕ → HField} {F : ZMod d → HField} {B : ℤ → HField}
    (D : TiedData d n a e N M P X Y F B)
    (rowbelow : ∀ x q, x < d → Y x q = 0)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    {s : ℕ} (ds : d < s) (es : e < s) (θ : HField) :
    TiedData d n a e N M P (substXY (shift θ s) X) (substXY (shift θ s) Y) F B ∧
      (∀ x q, x < d → substXY (shift θ s) Y x q = 0) ∧
      (∀ x q, d < x → x < 2 * d → substXY (shift θ s) Y x q = 0) ∧
      ∀ i j, i + j < n + s →
        substXY (shift θ s) X i j = X i j ∧ substXY (shift θ s) Y i j = Y i j := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  have d0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have s0 : 0 < s := by omega
  have keepX : ∀ i j, i + j < n + s → substXY (shift θ s) X i j = X i j :=
    fun _ _ total => substXY_eq_of_lt θ s0 D.X_below total
  have keepY : ∀ i j, i + j < n + s → substXY (shift θ s) Y i j = Y i j :=
    fun _ _ total => substXY_eq_of_lt θ s0 D.Y_below total
  have rows : ∀ x q, x < 2 * d → x ≠ d → substXY (shift θ s) Y x q = 0 := by
    intro x q x2 xd
    unfold substXY
    refine sum_eq_zero fun p hp => sum_eq_zero fun r hr => ?_
    have px := mem_range.1 hp
    rcases lt_trichotomy p d with lt | eq | gt
    · rw [rowbelow p r lt, mul_zero]
    · subst p
      rw [powC_shift θ s (show x < d + s by omega), ite_eq_right (by omega),
        zero_mul, zero_mul]
    · rw [post p r gt (by omega), mul_zero]
  refine ⟨?_, (fun x q xd => rows x q (by omega) (by omega)),
    (fun x q dx x2 => rows x q x2 (by omega)),
    fun i j total => ⟨keepX i j total, keepY i j total⟩⟩
  refine ⟨?_, D.a_le, ?_, ?_, D.grid, D.three, D.P_M, D.P_lt,
    ?_, ?_, ?_, ?_, ?_, D.cycle, ?_, ?_, D.odd, D.periodic, D.first, ?_⟩
  · refine ⟨?_, D.d_n, D.a_pos, D.a_lt, D.fit, ?_, ?_⟩
    · refine ⟨substXY_skew _ _ D.X_skew, substXY_skew _ _ D.Y_skew, ?_, ?_⟩
      · intro x hx y hy z hz
        exact polarized_subst (constantCoeff_shift θ s) X Y D.polarized hx hy hz
      · intro i j ij
        rw [keepY i j (by omega)]
        exact D.Y_below i j ij
    · exact substXY_row_zero _ _ D.X_row
    · intro x r total nz
      apply D.X_old x r total
      rwa [keepX x r (by omega)] at nz
  · intro x r total
    rw [keepX x r (by omega)]
    exact D.X_below x r total
  · intro x q total nz
    apply D.lead x q total
    rwa [keepY x q (by omega)] at nz
  · intro x q xd total
    rw [keepY x q (by omega)]
    exact D.lag x q xd total
  · intro x q lo hi
    rw [keepY x q (by omega)]
    exact D.grades x q lo hi
  · intro h h0 hd
    rw [keepY _ _ (by omega)]
    exact D.norm h h0 hd
  · intro h x q hd dx bound total
    rw [keepY x q (by omega)]
    exact D.post h x q hd dx bound total
  · intro x q total nz
    rw [keepY x q (by omega)]
    exact D.disjoint x q total (by rwa [keepX x q (by omega)] at nz)
  · intro i i0 iA
    rw [keepX _ _ (by omega)]
    exact D.values i i0 iA
  · intro i hi
    have hi' : i * d ≤ n := by
      have mult := Nat.mul_le_mul_right d hi
      rw [D.grid]
      omega
    have orig := D.sample i hi
    unfold zEntry at orig ⊢
    simp only [Int.natCast_nonneg, and_self, ↓reduceIte, Int.toNat_natCast] at orig ⊢
    rw [keepY (n - i * d) (i * d) (by omega)]
    exact orig
  · intro i hi nz
    apply D.active i hi
    rwa [keepX _ _ (by
      have h : i * d ≤ n := by
        have mult := Nat.mul_le_mul_right d hi
        rw [D.grid]
        omega
      omega)] at nz

 
/-- The literal fresh slope and its nonzero multiplier already follow from
the tied lower-stage data, before `UpperData` has been constructed. -/
theorem tied_fresh_anchor [NeZero d]
    {X Y : ℕ → ℕ → HField} {F : ZMod d → HField} {B : ℤ → HField}
    (D : TiedData d n a e N M P X Y F B)
    {s : ℕ} (ds : d < s) (s2 : s < 2 * d) :
    ∃ θ : HField, substXY (shift θ s) Y (n - d) (d + s) = 0 := by
  have := D.M4
  have off : ¬d ∣ s := by
    intro div
    have div' : d ∣ s - d := Nat.dvd_sub div dvd_rfl
    have z := Nat.eq_zero_of_dvd_of_lt div' (by omega : s - d < d)
    omega
  have src : Y (n - d - s) (d + s) = 0 := by
    by_contra nz
    have first := D.lead _ _ (by omega) nz
    have other : d ∣ d + s := by
      have h := Nat.dvd_sub D.d_n first
      rwa [show n - (n - d - s) = d + s by omega] at h
    exact off ((Nat.dvd_add_right (dvd_rfl : d ∣ d)).1 other)
  have pivot : Y (n - d) d ≠ 0 := by
    rw [D.Y_skew]
    exact neg_ne_zero.2 D.pivot
  have dne : (d : HField) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have slope : (d : HField) * Y (n - d) d ≠ 0 := mul_ne_zero dne pivot
  let θ : HField := -Y (n - d) (d + s) / ((d : HField) * Y (n - d) d)
  refine ⟨θ, ?_⟩
  have f := substXY_shift_at θ (s := s) (by omega) D.Y_below
    (i := n - d) (j := d + s) (by omega)
  rw [show d + s - s = d by omega, src, mul_zero, zero_add] at f
  rw [f]
  dsimp [θ]
  field_simp
  ring

/-- Changes at the intermediate costs `d+1,...,d+a-1`, performed
successively on the current actual arrays. -/
inductive IntermediatePostcomposition (d a : ℕ) (X₀ Y₀ : ℕ → ℕ → HField) :
    (ℕ → ℕ → HField) → (ℕ → ℕ → HField) → Prop
  | refl : IntermediatePostcomposition d a X₀ Y₀ X₀ Y₀
  | step {X' Y' : ℕ → ℕ → HField} (chain : IntermediatePostcomposition d a X₀ Y₀ X' Y')
      (t : ℕ) (t0 : 0 < t) (ta : t < a) (θ : HField) :
      IntermediatePostcomposition d a X₀ Y₀
        (substXY (shift θ (d + t)) X') (substXY (shift θ (d + t)) Y')

/-- The intermediate normalization is constructed from tied lower-stage
data, preserving the actual lower grades and whole physical rows. -/
theorem tied_intermediate_prefix [NeZero d]
    {X Y : ℕ → ℕ → HField} {F : ZMod d → HField} {B : ℤ → HField}
    (D : TiedData d n a e N M P X Y F B)
    (rowbelow : ∀ x q, x < d → Y x q = 0)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (ed : e < d) :
    ∀ k, k < a → ∃ X' Y' : ℕ → ℕ → HField,
      IntermediatePostcomposition d a X Y X' Y' ∧
      TiedData d n a e N M P X' Y' F B ∧
      (∀ x q, x < d → Y' x q = 0) ∧
      (∀ x q, d < x → x < 2 * d → Y' x q = 0) ∧
      (∀ t, 0 < t → t ≤ k → Y' (n - d) (d + (d + t)) = 0) ∧
      ∀ i j, i + j < n + (d + 1) → X' i j = X i j ∧ Y' i j = Y i j := by
  have := D.a_pos
  have := D.a_le
  have := D.a_lt
  have := D.M4
  have d0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  intro k
  induction k with
  | zero =>
    intro ka
    refine ⟨X, Y, IntermediatePostcomposition.refl, D, rowbelow, post, ?_, ?_⟩
    · intro t t0 tk
      omega
    · intro i j total
      exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro ka
    obtain ⟨X', Y', chain, data, low', post', norms, keep⟩ := ih (by omega)
    obtain ⟨θ, anchor⟩ := tied_fresh_anchor data (s := d + (k + 1)) (by omega) (by omega)
    have trans := tied_fresh_transport data low' post' (s := d + (k + 1))
      (by omega) (by omega) θ
    refine ⟨_, _, IntermediatePostcomposition.step chain (k + 1) (by omega) ka θ,
      trans.1, trans.2.1, trans.2.2.1, ?_, ?_⟩
    · intro t t0 tk
      by_cases eq : t = k + 1
      · subst t
        exact anchor
      · rw [((trans.2.2.2) (n - d) (d + (d + t)) (by omega)).2]
        exact norms t t0 (by omega)
    · intro i j total
      have h1 := (trans.2.2.2) i j (by omega)
      have h2 := keep i j total
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

 
/-- From the settled tied lower-stage table and actual whole rows, the
intermediate changes construct `UpperData`; its `high` field is the actual
post row, and `norm_high` is constructed stage by stage. -/
theorem tied_construct_upper [NeZero d]
    {X Y : ℕ → ℕ → HField} {F : ZMod d → HField} {B : ℤ → HField}
    (D : TiedData d n a e N M P X Y F B)
    (rowbelow : ∀ x q, x < d → Y x q = 0)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (ed : e < d) :
    ∃ X' Y' : ℕ → ℕ → HField,
      IntermediatePostcomposition d a X Y X' Y' ∧
      UpperData d n a e N M P X' Y' F B ∧
      (∀ x q, d < x → x < 2 * d → Y' x q = 0) ∧
      ∀ i j, i + j < n + (d + 1) → X' i j = X i j ∧ Y' i j = Y i j := by
  have := D.a_pos
  have := D.M4
  obtain ⟨X', Y', chain, data, low, post', norms, keep⟩ :=
    tied_intermediate_prefix D rowbelow post ed (a - 1) (by omega)
  have upper : UpperData d n a e N M P X' Y' F B := by
    refine ⟨data, low, ?_, ?_⟩
    · intro s x q ds sa dx x2 total
      exact post' x q dx x2
    · intro s ds sa
      have t0 : 0 < s - d := by omega
      have ta : s - d ≤ a - 1 := by omega
      have v := norms (s - d) t0 ta
      rwa [show d + (s - d) = s by omega] at v
  exact ⟨X', Y', chain, upper, post', keep⟩

 
/-- Physical matched rows, the actual pulse blank, intermediate
normalization, and the complete high-grade induction on the same sequence
of arrays. No high normalization or interior pivot is an input. -/
theorem physical_tied_high_assembly {F₀ G₀ : Diagram} {N n d a e M P : ℕ}
    {X : ℕ → ℕ → HField} {F : ZMod d → HField} {B : ℤ → HField}
    [NeZero d] [NeZero (2 : HField)]
    (h : Coequal F₀ G₀ N) {Ψ : PowerSeries HField}
    (zero : PowerSeries.constantCoeff Ψ = 0) (one : coeff 1 Ψ = 1)
    (D : TiedData d n a e N M P X (substXY Ψ (ent h.xM)) F B)
    (rowbelow : ∀ x q, x < d → substXY Ψ (ent h.xM) x q = 0)
    (span_eq : N = n + e) (ed : e < d)
    (below : VanishesBelow (ent h.xM) N n)
    (agree : ∀ i < d, uA h.left i = uA h.right i)
    (ne : uA h.left d ≠ uA h.right d)
    (profile : ℤ → HField) (per : Periodic profile (d : ℤ))
    (slice : ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a → X u v = profile (-(u : ℤ)))
    (physical_blank : ∀ z : ℤ, -(e : ℤ) ≤ z → z ≤ -(a : ℤ) - 1 → profile z = 0) :
    (∀ l, 0 < l → l < d → ∀ j, ent h.xM (d + l) j = 0) ∧
    ∃ X₁ Y₁ X₂ Y₂ : ℕ → ℕ → HField,
      IntermediatePostcomposition d a X (substXY Ψ (ent h.xM)) X₁ Y₁ ∧
      HigherPostcomposition d a e X₁ Y₁ X₂ Y₂ ∧
      UpperData d n a e N M P X₂ Y₂ F B ∧
      (∀ x q, d < x → x < 2 * d → Y₂ x q = 0) ∧
      (∀ i j, i + j < n + (d + 1) →
        X₂ i j = X i j ∧ Y₂ i j = substXY Ψ (ent h.xM) i j) ∧
      (∀ s, 0 < s → s ≤ d + e → s ≠ d → Y₂ (n - d) (d + s) = 0) ∧
      (∀ b, a ≤ b → b ≤ e → ∀ x q,
        x + q = n + (d + b) → Y₂ x q ≠ 0 → x = d ∨ q = d) ∧
      ∀ b, a ≤ b → b ≤ e → ∀ j,
        ¬d ∣ n + a - j → ¬d ∣ j + (d + b) → j + d + (d + b) ≤ n + a →
        X₂ (n + a - j) (j + (d + b)) =
          X₂ (n + a - (j + d)) (j + d + (d + b)) := by
  have := D.a_pos
  have blank := pulse_negative_blank D ed profile per slice physical_blank
  have rows := tied_natural_post_rows h zero one D rowbelow span_eq ed below agree ne
  obtain ⟨X₁, Y₁, chain1, upper, post1, keep1⟩ :=
    tied_construct_upper D rowbelow rows.2 ed
  obtain ⟨X₂, Y₂, chain2, data, post2, keep2, norms, caps, steps⟩ :=
    normalized_high_complete_all_phases upper post1 ed blank
  refine ⟨rows.1, X₁, Y₁, X₂, Y₂, chain1, chain2, data, post2, ?_, norms, caps, steps⟩
  intro i j total
  have h1 := keep1 i j total
  have h2 := keep2 i j (by omega)
  exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

 
/-- Paper-scope tied high grades from the physical lag and pulse reading:
the low rows, whole post rows, all intermediate/high normalizations, and
the proper cycle blank are derived on the actual sequence of tables. -/
theorem physical_tied_high_from_lag {F₀ G₀ : Diagram} {N n d a e M P : ℕ}
    {X : ℕ → ℕ → HField} {F : ZMod d → HField} {B : ℤ → HField}
    [NeZero d] [NeZero (2 : HField)]
    (h : Coequal F₀ G₀ N) {Ψ : PowerSeries HField}
    (zero : PowerSeries.constantCoeff Ψ = 0) (one : coeff 1 Ψ = 1)
    (D : TiedData d n a e N M P X (substXY Ψ (ent h.xM)) F B)
    (span_eq : N = n + e) (ed : e < d)
    (below : VanishesBelow (ent h.xM) N n)
    (agree : ∀ i < d, uA h.left i = uA h.right i)
    (ne : uA h.left d ≠ uA h.right d)
    (profile : ℤ → HField) (per : Periodic profile (d : ℤ))
    (slice : ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a → X u v = profile (-(u : ℤ)))
    (physical_blank : ∀ z : ℤ, -(e : ℤ) ≤ z → z ≤ -(a : ℤ) - 1 → profile z = 0) :
    (∀ l, 0 < l → l < d → ∀ j, ent h.xM (d + l) j = 0) ∧
    ∃ X₁ Y₁ X₂ Y₂ : ℕ → ℕ → HField,
      IntermediatePostcomposition d a X (substXY Ψ (ent h.xM)) X₁ Y₁ ∧
      HigherPostcomposition d a e X₁ Y₁ X₂ Y₂ ∧
      UpperData d n a e N M P X₂ Y₂ F B ∧
      (∀ x q, d < x → x < 2 * d → Y₂ x q = 0) ∧
      (∀ i j, i + j < n + (d + 1) →
        X₂ i j = X i j ∧ Y₂ i j = substXY Ψ (ent h.xM) i j) ∧
      (∀ s, 0 < s → s ≤ d + e → s ≠ d → Y₂ (n - d) (d + s) = 0) ∧
      (∀ b, a ≤ b → b ≤ e → ∀ x q,
        x + q = n + (d + b) → Y₂ x q ≠ 0 → x = d ∨ q = d) ∧
      ∀ b, a ≤ b → b ≤ e → ∀ j,
        ¬d ∣ n + a - j → ¬d ∣ j + (d + b) → j + d + (d + b) ≤ n + a →
        X₂ (n + a - j) (j + (d + b)) =
          X₂ (n + a - (j + d)) (j + d + (d + b)) := by
  have := D.M4
  have := D.a_pos
  have rows := tied_physical_rows_below h (d := d) (by have := D.fit; omega) agree Ψ
  exact physical_tied_high_assembly h zero one D rows span_eq ed below agree ne
    profile per slice physical_blank

 
/-- The same physical assembly with **both** input arrays literally the two
coequal coefficient tables under the same initial substitution. -/
theorem physical_tied_high_two_matrices {F₀ G₀ : Diagram} {N n d a e M P : ℕ}
    {F : ZMod d → HField} {B : ℤ → HField}
    [NeZero d] [NeZero (2 : HField)]
    (h : Coequal F₀ G₀ N) {Ψ : PowerSeries HField}
    (zero : PowerSeries.constantCoeff Ψ = 0) (one : coeff 1 Ψ = 1)
    (D : TiedData d n a e N M P (substXY Ψ (ent h.turn.xM))
      (substXY Ψ (ent h.xM)) F B)
    (span_eq : N = n + e) (ed : e < d)
    (below : VanishesBelow (ent h.xM) N n)
    (agree : ∀ i < d, uA h.left i = uA h.right i)
    (ne : uA h.left d ≠ uA h.right d)
    (profile : ℤ → HField) (per : Periodic profile (d : ℤ))
    (slice : ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a →
      substXY Ψ (ent h.turn.xM) u v = profile (-(u : ℤ)))
    (physical_blank : ∀ z : ℤ, -(e : ℤ) ≤ z → z ≤ -(a : ℤ) - 1 → profile z = 0) :
    (∀ l, 0 < l → l < d → ∀ j, ent h.xM (d + l) j = 0) ∧
    ∃ X₁ Y₁ X₂ Y₂ : ℕ → ℕ → HField,
      IntermediatePostcomposition d a (substXY Ψ (ent h.turn.xM))
        (substXY Ψ (ent h.xM)) X₁ Y₁ ∧
      HigherPostcomposition d a e X₁ Y₁ X₂ Y₂ ∧
      UpperData d n a e N M P X₂ Y₂ F B ∧
      (∀ x q, d < x → x < 2 * d → Y₂ x q = 0) ∧
      (∀ i j, i + j < n + (d + 1) →
        X₂ i j = substXY Ψ (ent h.turn.xM) i j ∧ Y₂ i j = substXY Ψ (ent h.xM) i j) ∧
      (∀ s, 0 < s → s ≤ d + e → s ≠ d → Y₂ (n - d) (d + s) = 0) ∧
      (∀ b, a ≤ b → b ≤ e → ∀ x q,
        x + q = n + (d + b) → Y₂ x q ≠ 0 → x = d ∨ q = d) ∧
      ∀ b, a ≤ b → b ≤ e → ∀ j,
        ¬d ∣ n + a - j → ¬d ∣ j + (d + b) → j + d + (d + b) ≤ n + a →
        X₂ (n + a - j) (j + (d + b)) =
          X₂ (n + a - (j + d)) (j + d + (d + b)) := by
  exact physical_tied_high_from_lag h zero one D span_eq ed below agree ne
    profile per slice physical_blank

 
end SkewExistenceAyb.FirstGrid
