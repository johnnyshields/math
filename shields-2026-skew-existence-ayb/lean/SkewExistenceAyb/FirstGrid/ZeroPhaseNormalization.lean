/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FirstGrid.ZeroPhaseHighStep
import SkewExistenceAyb.Cases.SameLifts

/-!
# Fresh postcomposition at higher grades (`subsec:tied-first`)

The normalization is performed on the current pair of actual arrays, not
on a fixed unchanging table. The resulting pair must be passed to the next
step.
-/

namespace SkewExistenceAyb.FirstGrid

open SkewExistenceAyb.Offsets
open SkewGluing SkewExistenceAyb.Layers SkewRestorationClock.Words
open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Classification Finset
open PowerSeries (coeff)

variable {d n a e N M P s : ℕ}
variable {X Y : ℕ → ℕ → HField} {F : ZMod d → HField} {B : ℤ → HField}

/-- The second leading source of the fresh coefficient is off the grid
at every higher cost below `2d`. -/
theorem fresh_alternate_source [NeZero d]
    (D : UpperData d n a e N M P X Y F B)
    (s0 : 0 < s) (s2 : s < 2 * d) (sd : s ≠ d) :
    Y (n - d - s) (d + s) = 0 := by
  have := D.M4
  have := D.a_pos
  have off : ¬d ∣ s := by
    intro div
    rcases lt_or_gt_of_ne sd with small | big
    · have z := Nat.eq_zero_of_dvd_of_lt div small
      omega
    · have div' : d ∣ s - d := Nat.dvd_sub div dvd_rfl
      have z := Nat.eq_zero_of_dvd_of_lt div' (by omega : s - d < d)
      omega
  by_contra nz
  have first := D.lead _ _ (by omega) nz
  have other : d ∣ d + s := by
    have h := Nat.dvd_sub D.d_n first
    rwa [show n - (n - d - s) = d + s by omega] at h
  exact off ((Nat.dvd_add_right (dvd_rfl : d ∣ d)).1 other)

/-- The fresh slope is exactly `d * V₀(n-d)`; both source positions are
actual leading entries. -/
theorem fresh_anchor_formula [NeZero d]
    (D : UpperData d n a e N M P X Y F B)
    (s0 : 0 < s) (s2 : s < 2 * d) (sd : s ≠ d) (θ : HField) :
    substXY (shift θ s) Y (n - d) (d + s) =
      Y (n - d) (d + s) + θ * (d : HField) * Y (n - d) d := by
  have := D.M4
  have src := fresh_alternate_source D s0 s2 sd
  have f := substXY_shift_at θ (s := s) (by omega) D.Y_below
    (i := n - d) (j := d + s) (by omega)
  rw [show d + s - s = d by omega, src, mul_zero, zero_add] at f
  simpa [mul_assoc] using f

/-- The fresh slope is nonzero, so this literal postcomposition normalizes
one current anchor. -/
theorem fresh_anchor_exists [NeZero d]
    (D : UpperData d n a e N M P X Y F B)
    (s0 : 0 < s) (s2 : s < 2 * d) (sd : s ≠ d) :
    ∃ θ : HField, substXY (shift θ s) Y (n - d) (d + s) = 0 := by
  have := D.M4
  have pivot : Y (n - d) d ≠ 0 := by
    rw [D.Y_skew]
    exact neg_ne_zero.2 D.toTiedData.pivot
  have d0 : (d : HField) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have slope : (d : HField) * Y (n - d) d ≠ 0 := mul_ne_zero d0 pivot
  refine ⟨-Y (n - d) (d + s) / ((d : HField) * Y (n - d) d), ?_⟩
  rw [fresh_anchor_formula D s0 s2 sd]
  field_simp
  ring

/-- One fresh postcomposition preserves both current arrays at every total
strictly below `n+s`, including all earlier `V` grades and the pulse when
`a<s`. -/
theorem fresh_preserves_lower (D : UpperData d n a e N M P X Y F B)
    (s0 : 0 < s) (θ : HField) {i j : ℕ} (ij : i + j < n + s) :
    substXY (shift θ s) X i j = X i j ∧ substXY (shift θ s) Y i j = Y i j :=
  ⟨substXY_eq_of_lt θ (by omega) D.X_below ij,
    substXY_eq_of_lt θ (by omega) D.Y_below ij⟩

/-- At the first movable old-component total, both-private entries do not
move: each possible leading source lies on the old `d`-grid. -/
theorem fresh_old_total_private [NeZero d]
    (D : UpperData d n a e N M P X Y F B)
    (s0 : 0 < s) (θ : HField) {i j : ℕ} (ij : i + j = n + s)
    (oi : ¬d ∣ i) (oj : ¬d ∣ j) : substXY (shift θ s) X i j = X i j := by
  have := D.a_pos
  have f := substXY_shift_at θ (s := s) (by omega) D.X_below (i := i) (j := j) ij
  have left : ((i - s : ℕ) : HField) * X (i - s) j = 0 := by
    by_cases fit : s ≤ i
    · have z : X (i - s) j = 0 := by
        by_contra nz
        exact oj ((D.X_old (i - s) j (by omega) nz).2)
      rw [z, mul_zero]
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, zero_mul]
  have right : ((j - s : ℕ) : HField) * X i (j - s) = 0 := by
    by_cases fit : s ≤ j
    · have z : X i (j - s) = 0 := by
        by_contra nz
        exact oi ((D.X_old i (j - s) (by omega) nz).1)
      rw [z, mul_zero]
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, zero_mul]
  rw [left, right, add_zero, mul_zero, add_zero] at f
  exact f

/-- At costs at least `d`, the real zero rows below and immediately above
the lag survive on every column, not only below the current total. -/
theorem fresh_preserves_rows [NeZero d]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (ds : d ≤ s) (θ : HField) {x q : ℕ} (x2 : x < 2 * d) (xd : x ≠ d) :
    substXY (shift θ s) Y x q = 0 := by
  unfold substXY
  refine sum_eq_zero fun p hp => sum_eq_zero fun r hr => ?_
  have px := mem_range.1 hp
  rcases lt_trichotomy p d with lt | eq | gt
  · rw [D.below p r lt, mul_zero]
  · subst p
    rw [powC_shift θ s (show x < d + s by omega), ite_eq_right (by omega),
      zero_mul, zero_mul]
  · rw [post p r gt (by omega), mul_zero]

/-- The pulse and every earlier regular list remain literally unchanged;
the only older list that may move is the total-`n+s` one. -/
theorem fresh_pulse_and_lists (D : UpperData d n a e N M P X Y F B)
    (s0 : 0 < s) (as : a < s) (θ : HField) :
    (∀ i j, i + j = n + a → substXY (shift θ s) X i j = X i j) ∧
    (∀ v i j, a + v < s → i + j = n + a + v →
      substXY (shift θ s) X i j = X i j) ∧
    (∀ g i j, g < s → i + j = n + g → substXY (shift θ s) Y i j = Y i j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j sum
    exact (fresh_preserves_lower D s0 θ (by omega)).1
  · intro v i j before sum
    exact (fresh_preserves_lower D s0 θ (by omega)).1
  · intro g i j before sum
    exact (fresh_preserves_lower D s0 θ (by omega)).2

/-- Exact change of the exceptional older `Z^{s-a}` list. Its two
correction terms are actual leading-total old-component coefficients. -/
theorem fresh_exceptional_list_formula
    (D : UpperData d n a e N M P X Y F B)
    (s0 : 0 < s) (as : a < s) (θ : HField) {j : ℕ} (jA : j ≤ n + a) :
    substXY (shift θ s) X (n + a - j) (j + (s - a)) =
      X (n + a - j) (j + (s - a)) +
        θ * ((((n + a - j) - s : ℕ) : HField) *
          X ((n + a - j) - s) (j + (s - a)) +
          (((j + (s - a)) - s : ℕ) : HField) *
          X (n + a - j) ((j + (s - a)) - s)) := by
  apply substXY_shift_at θ (s := s) (by omega) D.X_below
  omega

 
/-- At the only older list that can move, the regular comparison remains
unchanged on both genuine private pairs. -/
theorem fresh_exceptional_regular [NeZero d]
    (D : UpperData d n a e N M P X Y F B)
    (s0 : 0 < s) (as : a < s) (θ : HField) {j : ℕ}
    (oj : ¬d ∣ n + a - j) (partner : ¬d ∣ j + (s - a))
    (room : j + d + (s - a) ≤ n + a) :
    substXY (shift θ s) X (n + a - j) (j + (s - a)) = X (n + a - j) (j + (s - a)) ∧
    substXY (shift θ s) X (n + a - (j + d)) (j + d + (s - a)) =
      X (n + a - (j + d)) (j + d + (s - a)) := by
  have := D.M4
  have oj' : ¬d ∣ n + a - (j + d) := by
    intro div
    apply oj
    have h := dvd_add div (dvd_rfl : d ∣ d)
    rwa [show n + a - (j + d) + d = n + a - j by omega] at h
  have partner' : ¬d ∣ j + d + (s - a) := by
    intro div
    apply partner
    have h := Nat.dvd_sub div (dvd_rfl : d ∣ d)
    rwa [show j + d + (s - a) - d = j + (s - a) by omega] at h
  exact ⟨fresh_old_total_private D s0 θ (by omega) oj partner,
    fresh_old_total_private D s0 θ (by omega) oj' partner'⟩

 
/-- A higher postcomposition transports the entire actual `UpperData`
structure and the real whole post rows to the next pair of arrays. -/
theorem fresh_upper_data [NeZero d]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (das : d + a ≤ s) (es : e < s) (θ : HField) :
    UpperData d n a e N M P (substXY (shift θ s) X) (substXY (shift θ s) Y) F B ∧
      (∀ x q, d < x → x < 2 * d → substXY (shift θ s) Y x q = 0) := by
  have := D.a_pos
  have := D.M4
  have d0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have s0 : 0 < s := by omega
  have ds : d ≤ s := by omega
  have as : a < s := by omega
  have keepX : ∀ i j, i + j < n + s → substXY (shift θ s) X i j = X i j :=
    fun _ _ h => (fresh_preserves_lower D s0 θ h).1
  have keepY : ∀ i j, i + j < n + s → substXY (shift θ s) Y i j = Y i j :=
    fun _ _ h => (fresh_preserves_lower D s0 θ h).2
  have rows : ∀ x q, x < 2 * d → x ≠ d → substXY (shift θ s) Y x q = 0 :=
    fun _ _ x2 xd => fresh_preserves_rows D post ds θ x2 xd
  refine ⟨?_, fun x q dx x2 => rows x q x2 (by omega)⟩
  refine { toTiedData := ?_, below := ?_, high := ?_, norm_high := ?_ }
  · refine ⟨?_, D.a_le, ?_, ?_, D.grid, D.three, D.P_M, D.P_lt,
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
  · intro x q xd
    exact rows x q (by omega) (by omega)
  · intro g x q dg ga dx x2 total
    rw [keepY x q (by omega)]
    exact D.high g x q dg ga dx x2 total
  · intro g dg ga
    rw [keepY _ _ (by omega)]
    exact D.norm_high g dg ga

 
/-- A single high-grade stage returns the new actual pair, the fresh
anchor, the transported induction data, and preservation below the cost. -/
theorem fresh_normalize_one [NeZero d]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (das : d + a ≤ s) (es : e < s) (s2 : s < 2 * d) :
    ∃ θ : HField,
      UpperData d n a e N M P (substXY (shift θ s) X) (substXY (shift θ s) Y) F B ∧
      (∀ x q, d < x → x < 2 * d → substXY (shift θ s) Y x q = 0) ∧
      substXY (shift θ s) Y (n - d) (d + s) = 0 ∧
      ∀ i j, i + j < n + s →
        substXY (shift θ s) X i j = X i j ∧ substXY (shift θ s) Y i j = Y i j := by
  have := D.a_pos
  have d0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  obtain ⟨θ, anchor⟩ := fresh_anchor_exists D (s := s) (by omega) s2 (by omega)
  have transport := fresh_upper_data D post das es θ
  exact ⟨θ, transport.1, transport.2, anchor,
    fun _ _ total => fresh_preserves_lower D (by omega) θ total⟩

/-- An explicit finite chain of actual common postcompositions; each step
uses a grade between `d+a` and `d+e`. -/
inductive HigherPostcomposition (d a e : ℕ) (X₀ Y₀ : ℕ → ℕ → HField) :
    (ℕ → ℕ → HField) → (ℕ → ℕ → HField) → Prop
  | refl : HigherPostcomposition d a e X₀ Y₀ X₀ Y₀
  | step {X' Y' : ℕ → ℕ → HField} (chain : HigherPostcomposition d a e X₀ Y₀ X' Y')
      (b : ℕ) (ab : a ≤ b) (be : b ≤ e) (θ : HField) :
      HigherPostcomposition d a e X₀ Y₀
        (substXY (shift θ (d + b)) X') (substXY (shift θ (d + b)) Y')

 
/-- Successive actual postcompositions normalize the whole prefix
`d+a,...,d+a+k` while preserving the lower input arrays and every previous
anchor. The intermediate tables are carried by `HigherPostcomposition`. -/
theorem fresh_chain_prefix [NeZero d]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (ed : e < d) :
    ∀ k, a + k ≤ e → ∃ X' Y' : ℕ → ℕ → HField,
      HigherPostcomposition d a e X Y X' Y' ∧
      UpperData d n a e N M P X' Y' F B ∧
      (∀ x q, d < x → x < 2 * d → Y' x q = 0) ∧
      (∀ b, a ≤ b → b ≤ a + k → Y' (n - d) (d + (d + b)) = 0) ∧
      ∀ i j, i + j < n + (d + a) → X' i j = X i j ∧ Y' i j = Y i j := by
  have := D.a_pos
  have := D.a_le
  have := D.M4
  have d0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  intro k
  induction k with
  | zero =>
    intro ke
    obtain ⟨θ, data, post', anchor, keep⟩ :=
      fresh_normalize_one D post (s := d + a) (by omega) (by omega) (by omega)
    refine ⟨_, _, HigherPostcomposition.step HigherPostcomposition.refl a (by omega) (by omega) θ,
      data, post', ?_, ?_⟩
    · intro b ab bk
      have eq : b = a := by omega
      subst b
      exact anchor
    · intro i j total
      exact keep i j total
  | succ k ih =>
    intro ke
    obtain ⟨X', Y', chain, data, post', norms, keep⟩ := ih (by omega)
    obtain ⟨θ, data', post'', anchor, keep'⟩ :=
      fresh_normalize_one data post' (s := d + (a + (k + 1)))
        (by omega) (by omega) (by omega)
    refine ⟨_, _, HigherPostcomposition.step chain (a + (k + 1)) (by omega) (by omega) θ,
      data', post'', ?_, ?_⟩
    · intro b ab bk
      by_cases eq : b = a + (k + 1)
      · subst b
        exact anchor
      · rw [(keep' (n - d) (d + (d + b)) (by omega)).2]
        exact norms b ab (by omega)
    · intro i j total
      have h1 := keep' i j (by omega)
      have h2 := keep i j total
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

 
/-- The inherited lower normalizations and the newly constructed higher
ones together cover every positive cost except `d` through `d+e`. -/
theorem upper_normalizations_all
    (D : UpperData d n a e N M P X Y F B)
    (norms : ∀ b, a ≤ b → b ≤ e → Y (n - d) (d + (d + b)) = 0) :
    ∀ s, 0 < s → s ≤ d + e → s ≠ d → Y (n - d) (d + s) = 0 := by
  intro s s0 se sd
  by_cases small : s < d
  · exact D.norm s s0 small
  have ds : d < s := by omega
  by_cases below : s < d + a
  · exact D.norm_high s ds below
  have eq : s = d + (s - d) := by omega
  rw [eq]
  exact norms (s - d) (by omega) (by omega)

 
/-- There is a finite chain of genuine common postcompositions yielding the
whole high normalization family and, on the resulting actual arrays, the
zero-phase cap support and regular steps through `d+e`. -/
theorem normalized_zero_high_complete [NeZero d]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (ed : e < d) (zero : F 0 = 0)
    (blank : ∀ r : ℕ, 0 < r → r ≤ e - a → F (-(r : ZMod d)) = 0) :
    ∃ X' Y' : ℕ → ℕ → HField,
      HigherPostcomposition d a e X Y X' Y' ∧
      UpperData d n a e N M P X' Y' F B ∧
      (∀ x q, d < x → x < 2 * d → Y' x q = 0) ∧
      (∀ i j, i + j < n + (d + a) → X' i j = X i j ∧ Y' i j = Y i j) ∧
      (∀ b, a ≤ b → b ≤ e → Y' (n - d) (d + (d + b)) = 0) ∧
      (∀ s, 0 < s → s ≤ d + e → s ≠ d → Y' (n - d) (d + s) = 0) ∧
      (∀ b, a ≤ b → b ≤ e → ∀ x q,
        x + q = n + (d + b) → Y' x q ≠ 0 → x = d ∨ q = d) ∧
      ∀ b, a ≤ b → b ≤ e → ∀ j,
        ¬d ∣ n + a - j → ¬d ∣ j + (d + b) → j + d + (d + b) ≤ n + a →
        X' (n + a - j) (j + (d + b)) =
          X' (n + a - (j + d)) (j + d + (d + b)) := by
  have := D.a_le
  obtain ⟨X', Y', chain, data, post', norms, keep⟩ :=
    fresh_chain_prefix D post ed (e - a) (by omega)
  have norms' : ∀ b, a ≤ b → b ≤ e → Y' (n - d) (d + (d + b)) = 0 := by
    intro b ab be
    exact norms b ab (by omega)
  refine ⟨X', Y', chain, data, post', keep, norms', ?_, ?_, ?_⟩
  · exact upper_normalizations_all data norms'
  · exact zero_high_complete data post' ed zero blank norms'
  · intro b ab be j oj partner room
    exact zero_high_complete_step data post' ed zero blank norms' ab be oj partner room

 
end SkewExistenceAyb.FirstGrid
