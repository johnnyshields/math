/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.LongProtectedArms
import SkewExistenceAyb.FullDiagonal.Smallest

/-!
# Cross-domain moving arms

The local coordinates of two independently selected long derivative domains map their
protected row and column back to the same ambient word. Measured moving-arm terms are
transported to the ambient canonical array without selecting new placements.
-/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb.Columns SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Placements
  SkewGluing SkewRestorationClock.Words

variable {F G D : Diagram} {N b c d a l : ℕ} [NeZero b] [NeZero d]
  {Fu : ℕ → ZMod b → HField}

/-- The actual opening of a long domain is a `b`-multiple. Translating its local start,
tested row, and tested column preserves both physical sites and their residues. -/
theorem long_cross_coordinates (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) (I : ItemOf F a l D)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (wide : b + c < l)
    {x T t : ℕ} (fit : c ≤ x + t) :
    ((a + x : ℕ) : ZMod b) = x ∧
    a + (x + t - c) = (a + x) + t - c ∧
    a + (x + T) = (a + x) + T ∧
    (((a + x) + t - c : ℕ) : ZMod b) = (x + t - c : ℕ) ∧
    (((a + x) + T : ℕ) : ZMod b) = (x + T : ℕ) := by
  have aligned := (long_item_alignment h S growth I pos wide).1
  have az : (a : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 aligned
  have row : a + (x + t - c) = (a + x) + t - c := by omega
  refine ⟨by rw [Nat.cast_add, az, zero_add], row, by omega, ?_, ?_⟩
  · rw [← row, Nat.cast_add, az, zero_add]
  · rw [show a + x + T = a + (x + T) by omega, Nat.cast_add, az, zero_add]

omit [NeZero b] in
/-- An arm that fits in a real long item has the same canonical entry in that item and in
the ambient word. The item is not assumed to be the deepest one containing the arm. -/
theorem long_cross_domEntry (hA : IsConnectedSkew F) (I : ItemOf F a l D)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (wide : b + c < l)
    {p q : ℕ} (pq : p < q) (ql : q ≤ l) :
    domEntry (b + c) D I.connected p q = domEntry (b + c) F hA (a + p) (a + q) := by
  have W : Wide F (b + c) (a + p) (a + q) a l :=
    ⟨pos, I.lt_span, wide, by omega, by omega⟩
  let J := itemWord_spec hA W.1 W.2.1
  rw [domEntry_item hA (by omega) W,
    show a + p - a = p by omega, show a + q - a = q by omega,
    domEntry_congr J.connected I.connected J.span_eq I.span_eq (fun k hk => ?_) pq]
  exact ⟨(J.wordX_eq k hk).trans (I.wordX_eq k hk).symm,
    (J.wordY_eq k hk).trans (I.wordY_eq k hk).symm⟩

omit [NeZero b] in
/-- A canonical interval ending past a word is zero, with its actual padded endpoint. -/
private theorem long_cross_pad (hA : IsConnectedSkew F) {p q : ℕ}
    (outside : span F ≤ q) : domEntry (b + c) F hA p q = 0 := by
  rw [domEntry_root hA rfl (fun a l W => by
    have hfit := W.2.1
    have hend := W.2.2.2.2
    omega), Nat.sub_eq_zero_of_le outside]
  exact ent_cM_col_zero hA rfl p

omit [NeZero b] in
/-- The right moving end may leave a long domain. Then the local padded entry and the
ambient entry crossing its actual closing cut both vanish. -/
theorem long_cross_domEntry_right (hA : IsConnectedSkew F) (I : ItemOf F a l D)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (wide : b + c < l)
    {p q : ℕ} (pq : p < q) (pl : p < l) :
    domEntry (b + c) D I.connected p q = domEntry (b + c) F hA (a + p) (a + q) := by
  by_cases fit : q ≤ l
  · exact long_cross_domEntry hA I pos wide pq fit
  have localzero : domEntry (b + c) D I.connected p q = 0 := by
    apply long_cross_pad I.connected
    rw [I.span_eq]
    omega
  have ambientzero : domEntry (b + c) F hA (a + p) (a + q) = 0 := by
    by_cases fit' : a + q ≤ span F
    · exact domEntry_cut hA I.cut_right (by omega) (by omega) fit'
    · exact long_cross_pad hA (by omega)
  rw [localzero, ambientzero]

/-- Each measured arm in a real long derivative domain transports to the ambient canonical
entry with its original protected endpoint. An arm leaving the right end crosses the actual
closing cut. The matching and the lists are obtained from the physical long item. -/
theorem long_cross_measured_arm {D' : Diagram} (h : Coequal F G N)
    (S : ShorterLists h 0 b c d Fu) (growth : OffsetGrowth Fu 0 d b)
    (M : Matched (D := D) (D' := D') h.turn a l)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (wide : b + c < l)
    {x T t u : ℕ} (Tbig : c < T) (t0 : 0 < t) (tb : t ≤ b) (ub : u < b)
    (shiftfit : c ≤ x + t)
    (firstfit : x + T ≤ l) (rowfit : x + t - c < l)
    (priv : ((x + t - c : ℕ) : ZMod b) ≠ 0)
    (colpriv : ((x + T : ℕ) : ZMod b) ≠ c)
    (deepest : ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
      p + w < span D → b + c < w →
      ¬ (p < x + t - c ∧ x + t - c < p + w ∧ p < x + T ∧ x + T < p + w)) :
    let A := Fu u ((x : ZMod b) + ((t : ZMod b) - c)) - Fu u (((t : ZMod b) - c) + u)
    let B := Fu u ((x : ZMod b) + T - c + u) + Fu u (((t : ZMod b) - c) + u)
    A * ent (cM M.left.connected M.left.span_eq) (x - u) (l - (x + T)) +
      B * ent (cM M.left.connected M.left.span_eq) (x + t - c)
        (l - ((x + t - c) + T + u)) =
    A * domEntry (b + c) F h.left (a + x - u) (a + (x + T)) +
      B * domEntry (b + c) F h.left (a + (x + t - c))
        (a + ((x + t - c) + T + u)) := by
  obtain ⟨aligned, lc, bl, ν, μ⟩ := long_item_alignment h S growth M.left pos wide
  have child := long_domain_lists h S M bl lc ν μ
  have first :
      (Fu u ((x : ZMod b) + ((t : ZMod b) - c)) - Fu u (((t : ZMod b) - c) + u)) *
        ent (cM M.left.connected M.left.span_eq) (x - u) (l - (x + T)) =
      (Fu u ((x : ZMod b) + ((t : ZMod b) - c)) - Fu u (((t : ZMod b) - c) + u)) *
        domEntry (b + c) F h.left (a + x - u) (a + (x + T)) := by
    by_cases ux : u ≤ x
    · have eq := long_protected_first M.coequal.turn child growth Tbig t0 tb ux shiftfit
        priv colpriv deepest
      have move := long_cross_domEntry h.left M.left pos wide
        (p := x - u) (q := x + T) (by omega) firstfit
      rw [show a + (x - u) = a + x - u by omega] at move
      rw [← move]
      exact eq
    · have ab : b ≤ a := Nat.le_of_dvd pos.one_le aligned
      have afit : a + l < N := h.span_left ▸ M.left.lt_span
      have cutzero : domEntry (b + c) F h.left (a + x - u) (a + (x + T)) = 0 :=
        domEntry_cut h.left M.left.cut_left (by omega) (by omega)
          (by rw [h.span_left]; omega)
      rw [Nat.sub_eq_zero_of_le (by omega : x ≤ u), ent_cM_row_zero, cutzero, mul_zero]
  have second := long_protected_second M.coequal.turn child growth Tbig t0 tb ub shiftfit
    priv colpriv deepest
  have move₂ := long_cross_domEntry_right h.left M.left pos wide
    (p := x + t - c) (q := (x + t - c) + T + u) (by omega) rowfit
  dsimp only
  rw [← move₂]
  exact congrArg₂ (· + ·) first second

/-- The measured moving summand for two distinct physical derivative domains. The two
local starts need not be equal: their actual ambient starts are congruent. Both original
tested rows and columns are retained when the terms are read in the one ambient array. -/
theorem long_cross_pair_summand
    {D₁ E₁ D₂ E₂ : Diagram} {a₁ l₁ a₂ l₂ x₁ x₂ T t u : ℕ}
    (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b)
    (M₁ : Matched (D := D₁) (D' := E₁) h.turn a₁ l₁)
    (M₂ : Matched (D := D₂) (D' := E₂) h.turn a₂ l₂)
    (pos₁ : IsPositiveItem (wordX F) (wordY F) a₁ (a₁ + l₁))
    (pos₂ : IsPositiveItem (wordX F) (wordY F) a₂ (a₂ + l₂))
    (wide₁ : b + c < l₁) (wide₂ : b + c < l₂)
    (Tbig : c < T) (t0 : 0 < t) (tb : t ≤ b) (ub : u < b)
    (fit₁ : c ≤ x₁ + t) (fit₂ : c ≤ x₂ + t)
    (first₁ : x₁ + T ≤ l₁) (first₂ : x₂ + T ≤ l₂)
    (row₁ : x₁ + t - c < l₁) (row₂ : x₂ + t - c < l₂)
    (same : ((a₁ + x₁ : ℕ) : ZMod b) = ((a₂ + x₂ : ℕ) : ZMod b))
    (priv : (((a₁ + x₁) + t - c : ℕ) : ZMod b) ≠ 0)
    (colpriv : (((a₁ + x₁) + T : ℕ) : ZMod b) ≠ c)
    (deep₁ : ∀ p w, IsPositiveItem (wordX D₁) (wordY D₁) p (p + w) →
      p + w < span D₁ → b + c < w →
      ¬ (p < x₁ + t - c ∧ x₁ + t - c < p + w ∧ p < x₁ + T ∧ x₁ + T < p + w))
    (deep₂ : ∀ p w, IsPositiveItem (wordX D₂) (wordY D₂) p (p + w) →
      p + w < span D₂ → b + c < w →
      ¬ (p < x₂ + t - c ∧ x₂ + t - c < p + w ∧ p < x₂ + T ∧ x₂ + T < p + w)) :
    let X := a₁ + x₁
    let Y := a₂ + x₂
    let A := Fu u ((X : ZMod b) + ((t : ZMod b) - c)) - Fu u (((t : ZMod b) - c) + u)
    let B := Fu u ((X : ZMod b) + T - c + u) + Fu u (((t : ZMod b) - c) + u)
    A * (ent (cM M₁.left.connected M₁.left.span_eq) (x₁ - u) (l₁ - (x₁ + T)) -
      ent (cM M₂.left.connected M₂.left.span_eq) (x₂ - u) (l₂ - (x₂ + T))) +
    B * (ent (cM M₁.left.connected M₁.left.span_eq) (x₁ + t - c)
        (l₁ - ((x₁ + t - c) + T + u)) -
      ent (cM M₂.left.connected M₂.left.span_eq) (x₂ + t - c)
        (l₂ - ((x₂ + t - c) + T + u))) =
    A * (domEntry (b + c) F h.left (X - u) (X + T) -
      domEntry (b + c) F h.left (Y - u) (Y + T)) +
    B * (domEntry (b + c) F h.left (X + t - c) (X + t - c + T + u) -
      domEntry (b + c) F h.left (Y + t - c) (Y + t - c + T + u)) := by
  have coord₁ := long_cross_coordinates h S growth M₁.left pos₁ wide₁ (T := T) fit₁
  have coord₂ := long_cross_coordinates h S growth M₂.left pos₂ wide₂ (T := T) fit₂
  have local_same : (x₁ : ZMod b) = x₂ := coord₁.1.symm.trans (same.trans coord₂.1)
  have priv₁ : ((x₁ + t - c : ℕ) : ZMod b) ≠ 0 := by rwa [coord₁.2.2.2.1] at priv
  have priv₂ : ((x₂ + t - c : ℕ) : ZMod b) ≠ 0 := by
    intro bad
    apply priv₁
    rw [Nat.cast_sub fit₂, Nat.cast_add, ← local_same, ← Nat.cast_add, ← Nat.cast_sub fit₁] at bad
    exact bad
  have col₁ : ((x₁ + T : ℕ) : ZMod b) ≠ c := by rwa [coord₁.2.2.2.2] at colpriv
  have col₂ : ((x₂ + T : ℕ) : ZMod b) ≠ c := by
    intro bad
    apply col₁
    simp only [Nat.cast_add] at bad ⊢
    rwa [local_same]
  have one := long_cross_measured_arm h S growth M₁ pos₁ wide₁ Tbig t0 tb ub fit₁ first₁
    row₁ priv₁ col₁ deep₁
  have two := long_cross_measured_arm h S growth M₂ pos₂ wide₂ Tbig t0 tb ub fit₂ first₂
    row₂ priv₂ col₂ deep₂
  dsimp only at one two ⊢
  rw [← local_same] at two
  rw [coord₁.1]
  have q₁ : a₁ + (x₁ + T) = a₁ + x₁ + T := by omega
  have q₂ : a₂ + (x₂ + T) = a₂ + x₂ + T := by omega
  have r₁ : a₁ + (x₁ + t - c) = a₁ + x₁ + t - c := by omega
  have r₂ : a₂ + (x₂ + t - c) = a₂ + x₂ + t - c := by omega
  have s₁ : a₁ + (x₁ + t - c + T + u) = a₁ + x₁ + t - c + T + u := by omega
  have s₂ : a₂ + (x₂ + t - c + T + u) = a₂ + x₂ + t - c + T + u := by omega
  rw [q₁, r₁, s₁] at one
  rw [q₂, r₂, s₂] at two
  linear_combination one - two

/-- The entire measured-grade moving sum for two physical long derivative domains, as one
ambient canonical sum. This includes grade zero and retains the same pair at every grade. -/
theorem long_cross_pair_sum
    {D₁ E₁ D₂ E₂ : Diagram} {a₁ l₁ a₂ l₂ x₁ x₂ T t : ℕ}
    (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b)
    (M₁ : Matched (D := D₁) (D' := E₁) h.turn a₁ l₁)
    (M₂ : Matched (D := D₂) (D' := E₂) h.turn a₂ l₂)
    (pos₁ : IsPositiveItem (wordX F) (wordY F) a₁ (a₁ + l₁))
    (pos₂ : IsPositiveItem (wordX F) (wordY F) a₂ (a₂ + l₂))
    (wide₁ : b + c < l₁) (wide₂ : b + c < l₂)
    (Tbig : c < T) (t0 : 0 < t) (tb : t ≤ b)
    (fit₁ : c ≤ x₁ + t) (fit₂ : c ≤ x₂ + t)
    (first₁ : x₁ + T ≤ l₁) (first₂ : x₂ + T ≤ l₂)
    (row₁ : x₁ + t - c < l₁) (row₂ : x₂ + t - c < l₂)
    (same : ((a₁ + x₁ : ℕ) : ZMod b) = ((a₂ + x₂ : ℕ) : ZMod b))
    (priv : (((a₁ + x₁) + t - c : ℕ) : ZMod b) ≠ 0)
    (colpriv : (((a₁ + x₁) + T : ℕ) : ZMod b) ≠ c)
    (deep₁ : ∀ p w, IsPositiveItem (wordX D₁) (wordY D₁) p (p + w) →
      p + w < span D₁ → b + c < w →
      ¬ (p < x₁ + t - c ∧ x₁ + t - c < p + w ∧ p < x₁ + T ∧ x₁ + T < p + w))
    (deep₂ : ∀ p w, IsPositiveItem (wordX D₂) (wordY D₂) p (p + w) →
      p + w < span D₂ → b + c < w →
      ¬ (p < x₂ + t - c ∧ x₂ + t - c < p + w ∧ p < x₂ + T ∧ x₂ + T < p + w)) :
    let X := a₁ + x₁
    let Y := a₂ + x₂
    let A := fun u => Fu u ((X : ZMod b) + ((t : ZMod b) - c)) -
      Fu u (((t : ZMod b) - c) + u)
    let B := fun u => Fu u ((X : ZMod b) + T - c + u) +
      Fu u (((t : ZMod b) - c) + u)
    let P₁ := fun u => ent (cM M₁.left.connected M₁.left.span_eq) (x₁ - u) (l₁ - (x₁ + T))
    let P₂ := fun u => ent (cM M₂.left.connected M₂.left.span_eq) (x₂ - u) (l₂ - (x₂ + T))
    let Q₁ := fun u => ent (cM M₁.left.connected M₁.left.span_eq) (x₁ + t - c)
      (l₁ - ((x₁ + t - c) + T + u))
    let Q₂ := fun u => ent (cM M₂.left.connected M₂.left.span_eq) (x₂ + t - c)
      (l₂ - ((x₂ + t - c) + T + u))
    let C := fun z u => domEntry (b + c) F h.left (z - u) (z + T)
    let D := fun z u => domEntry (b + c) F h.left (z + t - c) (z + t - c + T + u)
    (∑ u ∈ Finset.range b, (A u * (P₁ u - P₂ u) + B u * (Q₁ u - Q₂ u))) =
      ∑ u ∈ Finset.range b, (A u * (C X u - C Y u) + B u * (D X u - D Y u)) := by
  dsimp only
  refine Finset.sum_congr rfl fun u hu => ?_
  have ub := Finset.mem_range.mp hu
  exact long_cross_pair_summand h S growth M₁ M₂ pos₁ pos₂ wide₁ wide₂ Tbig t0 tb ub
    fit₁ fit₂ first₁ first₂ row₁ row₂ same priv colpriv deep₁ deep₂

/-- Fitted high derivatives in two long domains agree through the same physical root
representative. The required profiles, gauges and letter cutoff come from the original
measurements; the representative and all endpoints must fit their actual domains. -/
theorem long_cross_derivative
    {D₁ E₁ D₂ E₂ : Diagram} {a₁ l₁ a₂ l₂ T t i i₁ i₂ : ℕ}
    (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b)
    (M₁ : Matched (D := D₁) (D' := E₁) h.turn a₁ l₁)
    (M₂ : Matched (D := D₂) (D' := E₂) h.turn a₂ l₂)
    (pos₁ : IsPositiveItem (wordX F) (wordY F) a₁ (a₁ + l₁))
    (pos₂ : IsPositiveItem (wordX F) (wordY F) a₂ (a₂ + l₂))
    (wide₁ : b + c < l₁) (wide₂ : b + c < l₂)
    (Tc : c < T) (Tt : T ≤ t) (tb : t ≤ b)
    (i0 : 0 < i) (i₁0 : 0 < i₁) (i₂0 : 0 < i₂)
    (same₁ : (i : ZMod b) = i₁) (same₂ : (i : ZMod b) = i₂)
    (off : t = T → (i : ZMod b) ≠ 0)
    (fi : t - T ≤ i + c) (fi₁ : t - T ≤ i₁ + c) (fi₂ : t - T ≤ i₂ + c)
    (in_ : i + c < N + (t - T)) (in₁ : i₁ + c < l₁ + (t - T))
    (in₂ : i₂ + c < l₂ + (t - T)) (iN : i ≤ N) (i₁l : i₁ ≤ l₁) (i₂l : i₂ ≤ l₂) :
    let al₁ := long_item_alignment h S growth M₁.left pos₁ wide₁
    let al₂ := long_item_alignment h S growth M₂.left pos₂ wide₂
    let child₁ := long_domain_lists h S M₁ al₁.2.2.1 al₁.2.1 al₁.2.2.2.1 al₁.2.2.2.2
    let child₂ := long_domain_lists h S M₂ al₂.2.2.1 al₂.2.1 al₂.2.2.2.1 al₂.2.2.2.2
    (M₁.coequal.turn.turn.board (0 + c) child₁.reach).deriv
        i₁ (l₁ + (t - T) - (0 + c) - i₁) (l₁ - t) =
      (M₂.coequal.turn.turn.board (0 + c) child₂.reach).deriv
        i₂ (l₂ + (t - T) - (0 + c) - i₂) (l₂ - t) := by
  obtain ⟨_, lc₁, bl₁, ν₁, μ₁⟩ := long_item_alignment h S growth M₁.left pos₁ wide₁
  obtain ⟨_, lc₂, bl₂, ν₂, μ₂⟩ := long_item_alignment h S growth M₂.left pos₂ wide₂
  have one := long_derivative_in_domain h S growth M₁ bl₁ lc₁ ν₁ μ₁ Tc Tt tb i0 i₁0 same₁
    off fi fi₁ in_ in₁ iN i₁l
  have two := long_derivative_in_domain h S growth M₂ bl₂ lc₂ ν₂ μ₂ Tc Tt tb i0 i₂0 same₂
    off fi fi₂ in_ in₂ iN i₂l
  exact one.symm.trans two

end SkewExistenceAyb.Offsets
