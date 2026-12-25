/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.LongProfileLetters

/-!
# Moving arms in long domains

Near either end of a long domain, a strict moving arm is read in its actual smallest
containing domain. These comparisons use the inherited lists and the two actual gauges.
-/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb.Columns SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Placements
  SkewGluing SkewRestorationClock.Words
open PowerSeries (coeff)

variable {F G D : Diagram} {N b c d a l : ℕ} [NeZero b] [NeZero d]
  {Fu : ℕ → ZMod b → HField}

/-- No wide domain contains an interval near either true end of a measured word. -/
theorem long_no_wide_near (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) {x j p w : ℕ}
    (near : x < b ∨ N - j < b) : ¬ Wide F (b + c) x j p w := by
  intro W
  obtain ⟨E, I⟩ := exists_itemWord h.left W.1 W.2.1
  obtain ⟨ap, phase, _, _, _⟩ := long_item_alignment h S growth I W.1 W.2.2.1
  have endfit : p + w < N := h.span_left ▸ W.2.1
  have np := (long_item_measurements h S).1
  have rest : b ∣ N - (p + w) := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    rw [Nat.cast_sub endfit.le, Nat.cast_add, np,
      (ZMod.natCast_eq_zero_iff _ _).2 ap, zero_add, phase, sub_self]
  have pbig := Nat.le_of_dvd W.1.one_le ap
  have rbig := Nat.le_of_dvd (by omega : 0 < N - (p + w)) rest
  have left := W.2.2.2.1
  have right := W.2.2.2.2
  rcases near with near | near <;> omega

/-- A near-end entry belongs to the current domain, including a leaf's true terminal. -/
theorem long_near_domEntry (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) {x j : ℕ} (near : x < b ∨ N - j < b) :
    domEntry (b + c) F h.left x j = ent (cM h.left h.span_left) x (N - j) :=
  domEntry_root h.left h.span_left (fun _ _ => long_no_wide_near h S growth near)

omit [NeZero b] in
private theorem high_item_entry (I : ItemOf F a l D) (hA : IsConnectedSkew F)
    (hN : span F = N) {x j : ℕ} (x0 : 0 < x) (xj : x < j) (jl : j < l)
    (near : x < b ∨ l - j < b) (high : c < j - x)
    (ν : ∀ s, 0 < s → s < b → coeff s (I.nu hA) = 0)
    (μ : ∀ s, 0 < s → s < b → coeff s (I.mu hA) = 0)
    (reach : ∀ p q, p ≤ x → j ≤ q → q ≤ l → b + c < q - p →
      ent (cM I.connected I.span_eq) p (l - q) = 0) :
    ent (cM hA hN) (a + x) (N - (a + j)) =
      ent (cM I.connected I.span_eq) x (l - j) := by
  obtain ⟨y, hy⟩ : ∃ y, y = l - j := ⟨_, rfl⟩
  have hj : j = l - y := by omega
  rw [hj, ← Nat.add_sub_assoc (by omega : y ≤ l), I.local_block hA hN (x := x) (y := y)
      (by omega) (by omega),
    show l - (l - y) = y by omega, Finset.sum_eq_single x, Finset.sum_eq_single y]
  · have hn : coeff 0 (I.nu hA) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, (constantCoeff_nu I hA).1]
    have hm : coeff 0 (I.mu hA) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, (constantCoeff_nu I hA).2]
    rw [Nat.sub_self, Nat.sub_self, hn, hm, ite_eq_right (by omega), sub_zero, one_mul, one_mul]
  · intro q hq hqy
    have hq' := Finset.mem_range.1 hq
    by_cases small : y - q < b
    · rw [μ _ (by omega) small, mul_zero, zero_mul]
    · have z := reach x (l - q) le_rfl (by omega) (by omega) (by omega)
      rw [show l - (l - q) = q by omega] at z
      rw [z, ite_eq_right (by omega), sub_zero, mul_zero]
  · simp
  · intro p hp hpx
    have hp' := Finset.mem_range.1 hp
    refine Finset.sum_eq_zero fun q hq => ?_
    have hq' := Finset.mem_range.1 hq
    by_cases small : x - p < b
    · rw [ν _ (by omega) small, zero_mul, zero_mul]
    by_cases hqy : q = y
    · subst hqy
      have z := reach p (l - q) (by omega) (by omega) (by omega) (by omega)
      rw [show l - (l - q) = q by omega] at z
      rw [z, ite_eq_right (by omega), sub_zero, mul_zero]
    by_cases small' : y - q < b
    · rw [μ _ (by omega) small', mul_zero, zero_mul]
    have z := reach p (l - q) (by omega) (by omega) (by omega) (by omega)
    rw [show l - (l - q) = q by omega] at z
    have hpq : ¬(p = 0 ∧ q = 0) := by
      rintro ⟨rfl, rfl⟩
      omega
    rw [z, ite_eq_right hpq, sub_zero, mul_zero]
  · simp

/-- At high reach, for a strict interval close to either end of a long child, the parent
kernel and the canonical deepest-domain entry agree. The child's measured lists are inherited,
and wide children are excluded by their actual alignment, not by a leaf-closing hypothesis. -/
theorem long_kernel_near_domEntry (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) (I : ItemOf F a l D)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (wide : b + c < l)
    {x j : ℕ} (x0 : 0 < x) (xj : x < j) (jl : j < l)
    (near : x < b ∨ l - j < b) (high : c < j - x) :
    ent (cM h.left h.span_left) (a + x) (N - (a + j)) =
      domEntry (b + c) F h.left (a + x) (a + j) := by
  obtain ⟨_, lc, bl, ν, μ⟩ := long_item_alignment h S growth I pos wide
  have rr : h.turn.ReachLE c := fun i j _ _ ij => S.reach i j (by omega)
  obtain ⟨D', M, -⟩ := h.turn.reach_match_item rr I pos (by omega)
  have child := long_domain_lists h S M bl lc ν μ
  have W : Wide F (b + c) (a + x) (a + j) a l :=
    ⟨pos, I.lt_span, wide, by omega, by omega⟩
  let J := itemWord_spec h.left W.1 W.2.1
  have childRoot : ∀ p q, p ≤ x → j ≤ q → q ≤ l →
      ent (cM I.connected I.span_eq) p (l - q) =
        domEntry (b + c) D I.connected p q := by
    intro p q px jq ql
    exact (long_near_domEntry M.coequal.turn child growth (by omega : p < b ∨ l - q < b)).symm
  have short : ∀ p q, p ≤ x → j ≤ q → q ≤ l → b + c < q - p →
      ent (cM I.connected I.span_eq) p (l - q) = 0 := by
    intro p q px jq ql big
    rw [childRoot p q px jq ql]
    exact domEntry_large I.connected (by rw [I.span_eq]; omega) (by omega)
  have eq := high_item_entry I h.left h.span_left x0 xj jl near high ν μ short
  rw [domEntry_item h.left (by omega) W,
    show a + x - a = x by omega, show a + j - a = j by omega,
    domEntry_congr J.connected I.connected J.span_eq I.span_eq (fun k hk => ?_) xj,
    long_near_domEntry M.coequal.turn child growth near]
  · exact eq
  · exact ⟨(J.wordX_eq k hk).trans (I.wordX_eq k hk).symm,
      (J.wordY_eq k hk).trans (I.wordY_eq k hk).symm⟩

/-- The weighted difference of two clipped moving arms is the weighted difference of their
actual canonical entries. The two placements may use different parent words and different
children. In particular the retained endpoint is not replaced by a cropped-board endpoint. -/
theorem long_weighted_near_arms
    {F₁ G₁ D₁ F₂ G₂ D₂ : Diagram} {N₁ N₂ a₁ a₂ l₁ l₂ x₁ x₂ j₁ j₂ : ℕ}
    (h₁ : Coequal F₁ G₁ N₁) (h₂ : Coequal F₂ G₂ N₂)
    (S₁ : ShorterLists h₁ 0 b c d Fu) (S₂ : ShorterLists h₂ 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b)
    (I₁ : ItemOf F₁ a₁ l₁ D₁) (I₂ : ItemOf F₂ a₂ l₂ D₂)
    (pos₁ : IsPositiveItem (wordX F₁) (wordY F₁) a₁ (a₁ + l₁))
    (pos₂ : IsPositiveItem (wordX F₂) (wordY F₂) a₂ (a₂ + l₂))
    (wide₁ : b + c < l₁) (wide₂ : b + c < l₂)
    (x₁0 : 0 < x₁) (x₁j₁ : x₁ < j₁) (j₁l₁ : j₁ < l₁)
    (x₂0 : 0 < x₂) (x₂j₂ : x₂ < j₂) (j₂l₂ : j₂ < l₂)
    (near₁ : x₁ < b ∨ l₁ - j₁ < b) (near₂ : x₂ < b ∨ l₂ - j₂ < b)
    (high₁ : c < j₁ - x₁) (high₂ : c < j₂ - x₂) (weight : HField) :
    weight *
      (ent (cM h₁.left h₁.span_left) (a₁ + x₁) (N₁ - (a₁ + j₁)) -
       ent (cM h₂.left h₂.span_left) (a₂ + x₂) (N₂ - (a₂ + j₂))) =
    weight *
      (domEntry (b + c) F₁ h₁.left (a₁ + x₁) (a₁ + j₁) -
       domEntry (b + c) F₂ h₂.left (a₂ + x₂) (a₂ + j₂)) := by
  rw [long_kernel_near_domEntry h₁ S₁ growth I₁ pos₁ wide₁ x₁0 x₁j₁ j₁l₁ near₁ high₁,
    long_kernel_near_domEntry h₂ S₂ growth I₂ pos₂ wide₂ x₂0 x₂j₂ j₂l₂ near₂ high₂]

/-- In the high descent, a previously compared higher reach kills a pair of weighted clipped
arms. The comparison is invoked on the canonical entries of the original word; the two arms
may lie in different long children, and their actual retained endpoints are kept. -/
theorem long_weighted_arms_of_higher
    {E D₁ D₂ : Diagram} {a₀ l₀ a₁ l₁ a₂ l₂ x₁ x₂ j₁ j₂ U : ℕ}
    (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b)
    (I₀ : ItemOf F a₀ l₀ E)
    (pos₀ : IsPositiveItem (wordX F) (wordY F) a₀ (a₀ + l₀))
    (wide₀ : b + c < l₀) (left : 2 * b ≤ a₀) (right : a₀ + l₀ + 2 * b ≤ N)
    (I₁ : ItemOf F a₁ l₁ D₁) (I₂ : ItemOf F a₂ l₂ D₂)
    (pos₁ : IsPositiveItem (wordX F) (wordY F) a₁ (a₁ + l₁))
    (pos₂ : IsPositiveItem (wordX F) (wordY F) a₂ (a₂ + l₂))
    (wide₁ : b + c < l₁) (wide₂ : b + c < l₂)
    (x₁0 : 0 < x₁) (x₁j₁ : x₁ < j₁) (j₁l₁ : j₁ < l₁)
    (x₂0 : 0 < x₂) (x₂j₂ : x₂ < j₂) (j₂l₂ : j₂ < l₂)
    (near₁ : x₁ < b ∨ l₁ - j₁ < b) (near₂ : x₂ < b ∨ l₂ - j₂ < b)
    (reach₁ : j₁ - x₁ = U) (reach₂ : j₂ - x₂ = U) (high : c < U)
    (same : ((a₁ + x₁ : ℕ) : ZMod b) = a₂ + x₂)
    (off : ((a₁ + x₁ : ℕ) : ZMod d) ≠ 0 ∨
      ((a₁ + x₁ : ℕ) : ZMod d) + U ≠ c)
    (cmp : PairCompared S.dvd N c
      (fun T x => domEntry (b + c) F h.left x (x + T)) U) (weight : HField) :
    weight * (ent (cM h.left h.span_left) (a₁ + x₁) (N - (a₁ + j₁)) -
      ent (cM h.left h.span_left) (a₂ + x₂) (N - (a₂ + j₂))) = 0 := by
  have fit₁ : a₁ + l₁ < N := h.span_left ▸ I₁.lt_span
  have fit₂ : a₂ + l₂ < N := h.span_left ▸ I₂.lt_span
  have rel := long_domain_relocation h S growth I₀ pos₀ wide₀ left right
  have large : ∀ T z, b + c < T →
      domEntry (b + c) F h.left z (z + T) = 0 :=
    fun _ _ big => long_canonical_large h.left h.span_left big
  have eq := compared_any S.dvd rel large high (OffGrid c U) cmp
    (show a₁ + x₁ + c < N by omega) (show a₂ + x₂ + c < N by omega)
    (by simpa only [Nat.cast_add] using same) off
  rw [show a₁ + x₁ + U = a₁ + j₁ by omega,
      show a₂ + x₂ + U = a₂ + j₂ by omega] at eq
  rw [long_kernel_near_domEntry h S growth I₁ pos₁ wide₁ x₁0 x₁j₁ j₁l₁ near₁ (by omega),
    long_kernel_near_domEntry h S growth I₂ pos₂ wide₂ x₂0 x₂j₂ j₂l₂ near₂ (by omega),
    eq, sub_self, mul_zero]

/-- The same higher-reach step when one arm clips a long child and the other is read at an
actual end of the parent. The latter may end at a leaf closing; no leaf value is replaced. -/
theorem long_weighted_mixed_arms_of_higher
    {E D₁ : Diagram} {a₀ l₀ a₁ l₁ x₁ j₁ x₂ j₂ U : ℕ}
    (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b)
    (I₀ : ItemOf F a₀ l₀ E)
    (pos₀ : IsPositiveItem (wordX F) (wordY F) a₀ (a₀ + l₀))
    (wide₀ : b + c < l₀) (left : 2 * b ≤ a₀) (right : a₀ + l₀ + 2 * b ≤ N)
    (I₁ : ItemOf F a₁ l₁ D₁)
    (pos₁ : IsPositiveItem (wordX F) (wordY F) a₁ (a₁ + l₁)) (wide₁ : b + c < l₁)
    (x₁0 : 0 < x₁) (x₁j₁ : x₁ < j₁) (j₁l₁ : j₁ < l₁)
    (near₁ : x₁ < b ∨ l₁ - j₁ < b) (near₂ : x₂ < b ∨ N - j₂ < b)
    (x₂j₂ : x₂ < j₂) (j₂N : j₂ ≤ N)
    (reach₁ : j₁ - x₁ = U) (reach₂ : j₂ - x₂ = U) (high : c < U)
    (same : ((a₁ + x₁ : ℕ) : ZMod b) = x₂)
    (off : ((a₁ + x₁ : ℕ) : ZMod d) ≠ 0 ∨
      ((a₁ + x₁ : ℕ) : ZMod d) + U ≠ c)
    (cmp : PairCompared S.dvd N c
      (fun T x => domEntry (b + c) F h.left x (x + T)) U) (weight : HField) :
    weight * (ent (cM h.left h.span_left) (a₁ + x₁) (N - (a₁ + j₁)) -
      ent (cM h.left h.span_left) x₂ (N - j₂)) = 0 := by
  have fit₁ : a₁ + l₁ < N := h.span_left ▸ I₁.lt_span
  have rel := long_domain_relocation h S growth I₀ pos₀ wide₀ left right
  have large : ∀ T z, b + c < T →
      domEntry (b + c) F h.left z (z + T) = 0 :=
    fun _ _ big => long_canonical_large h.left h.span_left big
  have eq := compared_any S.dvd rel large high (OffGrid c U) cmp
    (show a₁ + x₁ + c < N by omega) (show x₂ + c < N by omega) same off
  rw [show a₁ + x₁ + U = a₁ + j₁ by omega, show x₂ + U = j₂ by omega] at eq
  rw [long_kernel_near_domEntry h S growth I₁ pos₁ wide₁ x₁0 x₁j₁ j₁l₁ near₁ (by omega),
    ← long_near_domEntry h S growth near₂, eq, sub_self, mul_zero]

omit [NeZero b] in
/-- On a clipped opening axis, the first moving-arm multiplier itself vanishes. -/
theorem long_first_axis_multiplier {u : ℕ} {x r : ZMod b} (axis : x = u) :
    Fu u (x + r) - Fu u (r + u) = 0 := by
  rw [axis, add_comm (u : ZMod b), sub_self]

/-- At the least step an actual whole leaf extreme remains in its parent, but its first-arm
multiplier is zero. The alignment is obtained from the physical lists, not assumed. -/
theorem long_leaf_first_extreme (h : Coequal F G N) (S : ShorterLists h 0 b c b Fu)
    (I : ItemOf F a (b + c) D)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + (b + c)))
    (u : ℕ) (r : ZMod b) :
    (Fu u ((a + u : ℕ) + r) - Fu u (r + u)) *
      entryAt h.left h.span_left (b + c) a = 0 := by
  have aligned := (leaf_calibration h S I pos).1
  have axis : ((a + u : ℕ) : ZMod b) = u := by
    rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 aligned, zero_add]
  rw [long_first_axis_multiplier axis, zero_mul]

omit [NeZero b] [NeZero d] in
/-- On a clipped closing axis, shifted skewness kills the second multiplier, provided the
grade is one of the measured grades. -/
theorem long_second_axis_multiplier (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    {u : ℕ} (ub : u < b) {x r : ZMod b} {T : ℕ}
    (axis : x + T + r + u = c) :
    Fu u (x + T - c + u) + Fu u (r + u) = 0 := by
  have arg : x + T - c + u = (u : ZMod b) - (r + u) := by
    linear_combination axis
  have reflected : Fu u ((u : ZMod b) - (r + u)) = -Fu u (r + u) := by
    simpa using S.reflect u ub (r + u)
  rw [arg, reflected, neg_add_cancel]

/-- The second weighted occurrence of an aligned leaf extreme also vanishes by reflection.
The extreme is the parent's actual entry, not a zero assigned to the leaf's terminal. -/
theorem long_leaf_second_extreme (h : Coequal F G N) (S : ShorterLists h 0 b c b Fu)
    (I : ItemOf F a (b + c) D)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + (b + c)))
    {u T : ℕ} (ub : u < b) (x r : ZMod b)
    (landing : x + T + r + u = ((a + (b + c) : ℕ) : ZMod b)) :
    (Fu u (x + T - c + u) + Fu u (r + u)) *
      entryAt h.left h.span_left (b + c) a = 0 := by
  have aligned := (leaf_calibration h S I pos).1
  have last : ((a + (b + c) : ℕ) : ZMod b) = c := by
    simp only [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 aligned,
      ZMod.natCast_self, zero_add]
  rw [last] at landing
  rw [long_second_axis_multiplier h S ub landing, zero_mul]

omit [NeZero b] in
/-- Every canonical arm above the cutoff is zero; a whole leaf extreme at reach `b+c`
is deliberately not discarded. -/
theorem long_high_tail_zero (hA : IsConnectedSkew F) (hN : span F = N)
    {T u x : ℕ} (high : c < T) (ub : b ≤ u) :
    domEntry (b + c) F hA x (x + (T + u)) = 0 :=
  long_canonical_large hA hN (by omega)

end SkewExistenceAyb.Offsets
