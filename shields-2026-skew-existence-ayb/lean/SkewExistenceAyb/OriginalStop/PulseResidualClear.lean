/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boxes.GridStep
import SkewExistenceAyb.Layers.PositiveExcess
import SkewExistenceAyb.Layers.Separation

/-!
# The mixed residual at the pulse total

The elementary equation is `eq:polarized`, restricted to the tested totals.  Subtracting
one homogeneous pulse produces a locally polarized residual, not a new common substitution.
-/

namespace SkewExistenceAyb.OriginalStop

open Finset SkewGluing SkewExistenceAyb SkewExistenceAyb.Layers

/-- The actual lifted pulse on its physical total; all other totals are zero. -/
noncomputable def pulseSlice {L : ℕ} [NeZero L] (T : Strip HField L) (n a : ℕ)
    (i j : ℕ) : HField :=
  if i + j = n + a then T.lift ((n : ℤ) - i) else 0

/-- The lifted pulse has no coefficient on an older or later total. -/
theorem pulseSlice_support {L : ℕ} [NeZero L] (T : Strip HField L) {n a i j : ℕ}
    (off : i + j ≠ n + a) : pulseSlice T n a i j = 0 := ite_eq_right off

/-- The physical lifted pulse is skew, including on both axes. -/
theorem pulseSlice_skew {L : ℕ} [NeZero L] (T : Strip HField L) {n a : ℕ}
    (A : T.A = n) (sigma : T.σ = a) :
    ∀ i j, pulseSlice T n a i j = -pulseSlice T n a j i := by
  intro i j
  unfold pulseSlice
  by_cases h : i + j = n + a
  · have h' : j + i = n + a := by omega
    rw [ite_eq_left h, ite_eq_left h']
    have e := T.lift_odd ((n : ℤ) - i)
    rw [A, sigma] at e
    have eq : (n : ℤ) - a - ((n : ℤ) - i) = (n : ℤ) - j := by omega
    rw [eq] at e
    rw [e, neg_neg]
  · have h' : j + i ≠ n + a := by omega
    rw [ite_eq_right h, ite_eq_right h', neg_zero]

/-- The physical lift vanishes on the true axes. -/
theorem pulseSlice_row {L : ℕ} [NeZero L] (T : Strip HField L) {n a : ℕ}
    (A : T.A = n) : ∀ j, pulseSlice T n a 0 j = 0 := by
  intro j
  unfold pulseSlice
  split_ifs with h
  · unfold Strip.lift
    rw [A]
    simp
  · rfl

/-- At the pulse cost, the extended list is exactly the lift, also when the
first physical exponent is beyond the total. -/
theorem pulseSlice_xx {L : ℕ} [NeZero L] (T : Strip HField L) {m n H a i : ℕ}
    (mn : m + H = n) (sigma : T.σ = a) :
    Boxes.xx (pulseSlice T n a) m i (H + a) = T.lift ((n : ℤ) - i) := by
  unfold Boxes.xx
  by_cases fit : i ≤ m + (H + a)
  · rw [ite_eq_left fit]
    unfold pulseSlice
    rw [ite_eq_left (by omega : i + (m + (H + a) - i) = n + a)]
  · rw [ite_eq_right fit]
    unfold Strip.lift
    rw [sigma, ite_eq_right (by omega : ¬(-(a : ℤ) < (n : ℤ) - i ∧ (n : ℤ) - i < T.A))]

/-- The genuine leading diagonal, zero outside its positive exponent interval. -/
noncomputable def leadingSlice (Y : ℕ → ℕ → HField) (n : ℕ) (s : ℤ) : HField :=
  if 0 < s ∧ s < n then diagList Y n s.toNat else 0

/-- Complementary strip coordinates agree with the actual leading diagonal,
including the two axes and the range beyond the total. -/
theorem leadingSlice_eq_yy {Y : ℕ → ℕ → HField} {n i : ℕ}
    (skew : ∀ i j, Y i j = -Y j i) (row : ∀ j, Y 0 j = 0) :
    leadingSlice Y n ((n : ℤ) - i) = -Boxes.yy Y n i 0 := by
  unfold leadingSlice Boxes.yy
  by_cases h : 0 < i ∧ i < n
  · rw [ite_eq_left (by omega : 0 < (n : ℤ) - i ∧ (n : ℤ) - i < n),
      ite_eq_left (by omega : i ≤ n + 0), diagList,
      show ((n : ℤ) - i).toNat = n - i by omega, ite_eq_left (by omega : n - i ≤ n),
      show n - (n - i) = i by omega, skew, Nat.add_zero]
  · rw [ite_eq_right (by omega : ¬(0 < (n : ℤ) - i ∧ (n : ℤ) - i < n))]
    by_cases hn : i ≤ n
    · rw [ite_eq_left (by omega : i ≤ n + 0)]
      rcases (show i = 0 ∨ i = n by omega) with rfl | rfl
      · rw [row, neg_zero]
      · simp only [Nat.add_zero, Nat.sub_self]
        rw [skew, row, neg_zero, neg_zero]
    · rw [ite_eq_right (by omega : ¬i ≤ n + 0), neg_zero]

/-- The actual polarized coefficient at the three exponent positions. -/
noncomputable def localPolar (X Y : ℕ → ℕ → HField) (a b c : ℕ) : HField :=
  (∑ s ∈ range (b + 1), X a s * Y (b - s) c + ∑ s ∈ range (a + 1), X s b * Y c (a - s)) +
  (∑ s ∈ range (c + 1), X b s * Y (c - s) a + ∑ s ∈ range (b + 1), X s c * Y a (b - s)) +
  (∑ s ∈ range (a + 1), X c s * Y (a - s) b + ∑ s ∈ range (c + 1), X s a * Y b (c - s))

/-- Polarization is linear in the residual reading, with the other table fixed. -/
theorem localPolar_sub (X P Y : ℕ → ℕ → HField) (a b c : ℕ) :
    localPolar (fun i j => X i j - P i j) Y a b c =
      localPolar X Y a b c - localPolar P Y a b c := by
  simp only [localPolar, sub_mul, sum_sub_distrib]
  ring

/-- A slice of total `m+r` cannot meet a list vanishing below `n` at a lower
coefficient total. All three arguments are actual exponents in the box. -/
theorem localPolar_pulse_below {N m n r : ℕ} {P Y : ℕ → ℕ → HField}
    (support : ∀ i j, i + j ≠ m + r → P i j = 0)
    (lowY : ∀ i j, i ≤ N → j ≤ N → i + j < n → Y i j = 0)
    {a b c : ℕ} (aN : a ≤ N) (bN : b ≤ N) (cN : c ≤ N)
    (total : a + b + c < m + n + r) : localPolar P Y a b c = 0 := by
  have first : ∀ a b c : ℕ, a ≤ N → b ≤ N → c ≤ N → a + b + c < m + n + r →
      (∑ s ∈ range (b + 1), P a s * Y (b - s) c) = 0 := by
    intro a b c ha hb hc hsum
    apply sum_eq_zero
    intro s hs
    have sb : s ≤ b := by have := mem_range.1 hs; omega
    by_cases h : a + s = m + r
    · rw [lowY (b - s) c (by omega) hc (by omega), mul_zero]
    · rw [support a s h, zero_mul]
  have second : ∀ a b c : ℕ, a ≤ N → b ≤ N → c ≤ N → a + b + c < m + n + r →
      (∑ s ∈ range (a + 1), P s b * Y c (a - s)) = 0 := by
    intro a b c ha hb hc hsum
    apply sum_eq_zero
    intro s hs
    have sa : s ≤ a := by have := mem_range.1 hs; omega
    by_cases h : s + b = m + r
    · rw [lowY c (a - s) hc (by omega) (by omega), mul_zero]
    · rw [support s b h, zero_mul]
  unfold localPolar
  rw [first a b c aN bN cN total, second a b c aN bN cN total,
    first b c a bN cN aN (by omega), second b c a bN cN aN (by omega),
    first c a b cN aN bN (by omega), second c a b cN aN bN (by omega)]
  ring

/-- Subtracting a slice homogeneous against `Y` at the current total gives precisely
the local polarization needed at every tested total through that grade. -/
theorem localPolar_residual_bounded {N m n r : ℕ} {X P Y : ℕ → ℕ → HField}
    (actual : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N, localPolar X Y a b c = 0)
    (support : ∀ i j, i + j ≠ m + r → P i j = 0)
    (lowY : ∀ i j, i ≤ N → j ≤ N → i + j < n → Y i j = 0)
    (homogeneous : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N,
      a + b + c = m + n + r → localPolar P Y a b c = 0) :
    ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N, a + b + c ≤ m + n + r →
      localPolar (fun i j => X i j - P i j) Y a b c = 0 := by
  intro a ha b hb c hc bound
  rw [localPolar_sub, actual a ha b hb c hc, zero_sub, neg_eq_zero]
  rcases lt_or_eq_of_le bound with lt | eq
  · exact localPolar_pulse_below support lowY ha hb hc lt
  · exact homogeneous a ha b hb c hc eq

/-- The residual preserves the actual table at all totals preceding the pulse. -/
theorem residual_before {m r : ℕ} {X P : ℕ → ℕ → HField}
    (support : ∀ i j, i + j ≠ m + r → P i j = 0) {i j : ℕ}
    (before : i + j < m + r) : X i j - P i j = X i j := by
  rw [support i j (by omega), sub_zero]

/-- Below the pulse, the pre-normalization column certificates remain valid; at
its grade the residual has zero anchor exactly when the actual anchor was set
to the lifted pulse. No normalization above this grade is asserted. -/
theorem residual_column_normalized {m Q p r : ℕ} {Xold X P : ℕ → ℕ → HField}
    (Qm : Q ≤ m)
    (oldnorm : ∀ s, 1 ≤ s → s < r → ¬p ∣ s → Xold (m - Q) (Q + s) = 0)
    (agree : ∀ i j, i + j < m + r → X i j = Xold i j)
    (support : ∀ i j, i + j ≠ m + r → P i j = 0)
    (anchor : X (m - Q) (Q + r) = P (m - Q) (Q + r)) :
    ∀ s, 1 ≤ s → s ≤ r → ¬p ∣ s →
      X (m - Q) (Q + s) - P (m - Q) (Q + s) = 0 := by
  intro s s0 sr off
  rcases lt_or_eq_of_le sr with lt | rfl
  · rw [residual_before support (by omega), agree _ _ (by omega), oldnorm s s0 lt off]
  · exact sub_eq_zero.mpr anchor

/-- An actual reduced pair supplies the polarized equations without asserting
that the residual itself comes from a change of variable. -/
theorem residual_bounded_of_reduced {N m n r : ℕ} {X P Y : ℕ → ℕ → HField}
    (R : Boxes.Reduced N m n X Y)
    (support : ∀ i j, i + j ≠ m + r → P i j = 0)
    (homogeneous : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N,
      a + b + c = m + n + r → localPolar P Y a b c = 0) :
    ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N, a + b + c ≤ m + n + r →
      localPolar (fun i j => X i j - P i j) Y a b c = 0 := by
  apply localPolar_residual_bounded
    (fun a ha b hb c hc => R.pol a ha b hb c hc) support R.belowY homogeneous

/-- The older `Prepared` column data is needed only strictly below the new cost;
at the cost itself it is replaced by equality of the two actual anchors. -/
theorem residual_column_of_prepared {N m Q p r : ℕ} {Xold X P : ℕ → ℕ → HField}
    (Qm : Q ≤ m) (rN : m + r ≤ N) (oldnorm : Boxes.Normalized N m Q p Xold)
    (agree : ∀ i j, i + j < m + r → X i j = Xold i j)
    (support : ∀ i j, i + j ≠ m + r → P i j = 0)
    (anchor : X (m - Q) (Q + r) = P (m - Q) (Q + r)) :
    ∀ s, 1 ≤ s → s ≤ r → ¬p ∣ s →
      X (m - Q) (Q + s) - P (m - Q) (Q + s) = 0 := by
  apply residual_column_normalized Qm
    (fun s hs sr off => oldnorm s hs off (by omega)) agree support anchor

/-- At a simultaneous old-grid total, there are no mixed pairs. Therefore the
off-off vanishing clears the entire current grade while preserving the earlier grid. -/
theorem clear_simultaneous_grade {N m L r : ℕ} {Z : ℕ → ℕ → HField}
    (Lm : L ∣ m) (Lr : L ∣ r)
    (old : Boxes.Grid N L (m + r) Z)
    (off : ∀ i j, i + j = m + r → ¬L ∣ i → ¬L ∣ j → Z i j = 0) :
    Boxes.Grid N L (m + r + 1) Z := by
  intro i j iN jN sum ne
  by_cases h : i + j < m + r
  · exact old i j iN jN h ne
  have eq : i + j = m + r := by omega
  have div : L ∣ i + j := eq ▸ dvd_add Lm Lr
  by_cases di : L ∣ i
  · exact ⟨di, (Nat.dvd_add_right di).1 div⟩
  · have dj : ¬L ∣ j := fun d => di ((Nat.dvd_add_left d).1 div)
    exact False.elim (ne (off i j eq di dj))

/-- A residual of a single pulse inherits the earlier grid. -/
theorem residual_old_grid {N m L r : ℕ} {X P : ℕ → ℕ → HField}
    (support : ∀ i j, i + j ≠ m + r → P i j = 0)
    (old : Boxes.Grid N L (m + r) X) :
    Boxes.Grid N L (m + r) (fun i j => X i j - P i j) := by
  intro i j hi hj sum ne
  change X i j - P i j ≠ 0 at ne
  exact old i j hi hj sum (by rwa [residual_before support sum] at ne)

/-- Subtracting a strictly later pulse preserves every field of the old leading
profile, including the actual first diagonal of the residual. -/
theorem residual_profile {N m n L r : ℕ} {X P Y : ℕ → ℕ → HField}
    {C : ZMod L → HField} (rpos : 0 < r)
    (support : ∀ i j, i + j ≠ m + r → P i j = 0)
    (profile : Boxes.Profile N m n X Y L C) :
    Boxes.Profile N m n (fun i j => X i j - P i j) Y L C := by
  refine ⟨profile.least, profile.odd, profile.dvd_m, profile.three, ?_, profile.value, profile.blank⟩
  intro i j hi hj total ne
  change X i j - P i j ≠ 0 at ne
  exact profile.grid i j hi hj total (by
    rw [support i j (by omega), sub_zero] at ne
    exact ne)

/-- The simultaneous branch consumes the literal residual, without assigning a
value to any simultaneous old-grid pair. -/
theorem residual_simultaneous_clear {N m L r : ℕ} {X P : ℕ → ℕ → HField}
    (Lm : L ∣ m) (Lr : L ∣ r)
    (support : ∀ i j, i + j ≠ m + r → P i j = 0)
    (old : Boxes.Grid N L (m + r) X)
    (off : ∀ i j, i + j = m + r → ¬L ∣ i → ¬L ∣ j → X i j - P i j = 0) :
    Boxes.Grid N L (m + r + 1) (fun i j => X i j - P i j) :=
  clear_simultaneous_grade Lm Lr (residual_old_grid support old) off

/-- A pulse supported at the single current total has no earlier `xx` entry. -/
theorem slice_xx_below {m r w i : ℕ} {P : ℕ → ℕ → HField}
    (support : ∀ i j, i + j ≠ m + r → P i j = 0) (wr : w < r) :
    Boxes.xx P m i w = 0 := by
  unfold Boxes.xx
  split_ifs with fit
  · rw [support i (m + w - i) (by omega)]
  · rfl

/-- On the current total the polarized coefficient of a single pulse is the
negative of its actual three-term homogeneous equation against the first `Y` slice. -/
theorem slice_polar_eq_triple {N m n r a b c : ℕ} {P Y : ℕ → ℕ → HField}
    (skewP : ∀ i j, P i j = -P j i) (skewY : ∀ i j, Y i j = -Y j i)
    (support : ∀ i j, i + j ≠ m + r → P i j = 0)
    (belowY : ∀ i j, i ≤ N → j ≤ N → i + j < n → Y i j = 0)
    (aN : a ≤ N) (bN : b ≤ N) (cN : c ≤ N)
    (total : a + b + c = m + n + r) :
    localPolar P Y a b c =
      -(Boxes.xx P m a r * (Boxes.yy Y n b 0 + Boxes.yy Y n c 0) +
        Boxes.xx P m b r * (Boxes.yy Y n c 0 + Boxes.yy Y n a 0) +
        Boxes.xx P m c r * (Boxes.yy Y n a 0 + Boxes.yy Y n b 0)) := by
  have belowP : ∀ i j, i ≤ N → j ≤ N → i + j < m → P i j = 0 :=
    fun i j _ _ h => support i j (by omega)
  unfold localPolar
  rw [Boxes.pol_ext_local (r := r) skewP skewY belowP belowY aN bN cN total,
    Boxes.pol_ext_local (r := r) skewP skewY belowP belowY bN cN aN (by omega),
    Boxes.pol_ext_local (r := r) skewP skewY belowP belowY cN aN bN (by omega),
    ← neg_add, ← neg_add, ← sum_add_distrib, ← sum_add_distrib]
  rw [sum_eq_single r]
  · simp only [Nat.sub_self]
    congr 1
    ring
  · intro w hw ne
    have wr : w < r := by have := mem_range.1 hw; omega
    rw [slice_xx_below support wr (i := a), slice_xx_below support wr (i := b),
      slice_xx_below support wr (i := c)]
    ring
  · intro h
    exact False.elim (h (mem_range.2 (by omega)))

/-- Actual homogeneous triple tests discharge the local polarization premise of
the pulse-subtracted equation, without asserting any equation above the pulse. -/
theorem slice_homogeneous_polar {N m n r : ℕ} {P Y : ℕ → ℕ → HField}
    (skewP : ∀ i j, P i j = -P j i) (skewY : ∀ i j, Y i j = -Y j i)
    (support : ∀ i j, i + j ≠ m + r → P i j = 0)
    (belowY : ∀ i j, i ≤ N → j ≤ N → i + j < n → Y i j = 0)
    (triple : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N, a + b + c = m + n + r →
      Boxes.xx P m a r * (Boxes.yy Y n b 0 + Boxes.yy Y n c 0) +
      Boxes.xx P m b r * (Boxes.yy Y n c 0 + Boxes.yy Y n a 0) +
      Boxes.xx P m c r * (Boxes.yy Y n a 0 + Boxes.yy Y n b 0) = 0) :
    ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N, a + b + c = m + n + r →
      localPolar P Y a b c = 0 := by
  intro a ha b hb c hc sum
  rw [slice_polar_eq_triple skewP skewY support belowY ha hb hc sum,
    triple a ha b hb c hc sum, neg_zero]

/-- The actual pulse-subtracted pair satisfies the local two-box equation at
every fitting tested grade. -/
theorem residual_two_box {N m n r v a b c : ℕ} {X P Y : ℕ → ℕ → HField}
    (R : Boxes.Reduced N m n X Y)
    (skewP : ∀ i j, P i j = -P j i)
    (support : ∀ i j, i + j ≠ m + r → P i j = 0)
    (homogeneous : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N,
      a + b + c = m + n + r → localPolar P Y a b c = 0)
    (vr : v ≤ r) (aN : a ≤ N) (bN : b ≤ N) (cN : c ≤ N)
    (total : a + b + c = m + n + v) :
    ∑ w ∈ range (v + 1), (Boxes.xx (fun i j => X i j - P i j) m a w *
        (Boxes.yy Y n b (v - w) + Boxes.yy Y n c (v - w)) +
      Boxes.xx (fun i j => X i j - P i j) m b w *
        (Boxes.yy Y n c (v - w) + Boxes.yy Y n a (v - w)) +
      Boxes.xx (fun i j => X i j - P i j) m c w *
        (Boxes.yy Y n a (v - w) + Boxes.yy Y n b (v - w))) = 0 := by
  refine Boxes.two_box_ext_local (N := N) (m := m) (n := n) (r := v) ?_ R.skewY
    ?_ R.belowY aN bN cN total ?_
  · intro i j
    rw [R.skewX i j, skewP i j]
    ring
  · intro i j hi hj low
    rw [support i j (by omega), sub_zero]
    exact R.belowX i j hi hj low
  · exact residual_bounded_of_reduced R support homogeneous a aN b bN c cN (by omega)

/-- All reusable certificates for local mixed clearing are carried by the
literal residual, with the old column data separate from the new anchor. -/
theorem residual_local_certificates {N m n L p Q r : ℕ} {Xold X P Y : ℕ → ℕ → HField}
    {C : ZMod L → HField} (R : Boxes.Reduced N m n X Y)
    (rpos : 0 < r) (Qm : Q ≤ m) (rN : m + r ≤ N)
    (support : ∀ i j, i + j ≠ m + r → P i j = 0)
    (homogeneous : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N,
      a + b + c = m + n + r → localPolar P Y a b c = 0)
    (oldnorm : Boxes.Normalized N m Q p Xold)
    (agree : ∀ i j, i + j < m + r → X i j = Xold i j)
    (anchor : X (m - Q) (Q + r) = P (m - Q) (Q + r))
    (profile : Boxes.Profile N m n X Y L C)
    (grid : Boxes.Grid N L (m + r) X) :
    (∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N, a + b + c ≤ m + n + r →
      localPolar (fun i j => X i j - P i j) Y a b c = 0) ∧
    Boxes.Profile N m n (fun i j => X i j - P i j) Y L C ∧
    Boxes.Grid N L (m + r) (fun i j => X i j - P i j) ∧
    (∀ s, 1 ≤ s → s ≤ r → ¬p ∣ s →
      X (m - Q) (Q + s) - P (m - Q) (Q + s) = 0) :=
  ⟨residual_bounded_of_reduced R support homogeneous,
    residual_profile rpos support profile, residual_old_grid support grid,
    residual_column_of_prepared Qm rN oldnorm agree support anchor⟩

/-- The mixed residual clears at the current grade on the true box, from the
actual homogeneous pulse tests and the old column certificates. -/
theorem clear_pulse_residual_stop {F B : Diagram} {N m n Q t D q₀ p l L r : ℕ}
    {W : ℤ → HField} {h : Coequal F B N} (S : Boxes.StopSetting h m n Q t D q₀ p l W)
    {Xbase Xold X P Y : ℕ → ℕ → HField} [NeZero L] {C : ZMod L → HField}
    (basis : Boxes.Basis N m n L l p Xbase Y C W)
    (R : Boxes.Reduced N m n X Y) (rpos : 0 < r) (rN : r ≤ N - m) (Qm : Q ≤ m)
    (diag : ∀ i j, i ≤ N → j ≤ N → i + j = m → X i j = ent h.xM i j)
    (skewP : ∀ i j, P i j = -P j i) (rowP : ∀ j, P 0 j = 0)
    (support : ∀ i j, i + j ≠ m + r → P i j = 0)
    (triple : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N, a + b + c = m + n + r →
      Boxes.xx P m a r * (Boxes.yy Y n b 0 + Boxes.yy Y n c 0) +
      Boxes.xx P m b r * (Boxes.yy Y n c 0 + Boxes.yy Y n a 0) +
      Boxes.xx P m c r * (Boxes.yy Y n a 0 + Boxes.yy Y n b 0) = 0)
    (oldnorm : Boxes.Normalized N m Q p Xold)
    (agree : ∀ i j, i + j < m + r → X i j = Xold i j)
    (anchor : X (m - Q) (Q + r) = P (m - Q) (Q + r))
    (grid : Boxes.Grid N L (m + r) X)
    (off : ∀ i j, i + j = m + r → ¬L ∣ i → ¬L ∣ j → X i j - P i j = 0) :
    Boxes.Grid N L (m + r + 1) (fun i j => X i j - P i j) := by
  have homogeneous := slice_homogeneous_polar skewP R.skewY support R.belowY triple
  have ctrl : Boxes.LocalControl N m n r (fun i j => X i j - P i j) Y := by
    refine ⟨?_, R.skewY, ?_, R.rowY, ?_⟩
    · intro i j
      rw [R.skewX i j, skewP i j]
      ring
    · intro j
      simp only [R.rowX j, rowP j, sub_self]
    · intro v vr a ha b hb c hc total
      exact residual_two_box R skewP support homogeneous vr ha hb hc total
  apply Boxes.clear_grade_stop S basis ctrl ?_ ?_ (by omega) rN
    (residual_old_grid support grid) off
  · intro i j hi hj total
    rw [support i j (by omega), sub_zero]
    exact diag i j hi hj total
  · exact residual_column_of_prepared Qm (by omega) oldnorm agree support anchor

/-- The mixed residual clearing in the general two-box setting. -/
theorem clear_pulse_residual {F B : Diagram} {N m n Q t D q₀ p l L r : ℕ}
    {W : ℤ → HField} {h : Coequal F B N} (S : Boxes.Setting h m n Q t D q₀ p l W)
    {Xbase Xold X P Y : ℕ → ℕ → HField} [NeZero L] {C : ZMod L → HField}
    (basis : Boxes.Basis N m n L l p Xbase Y C W)
    (R : Boxes.Reduced N m n X Y) (rpos : 0 < r) (rN : r ≤ N - m) (Qm : Q ≤ m)
    (diag : ∀ i j, i ≤ N → j ≤ N → i + j = m → X i j = ent h.xM i j)
    (skewP : ∀ i j, P i j = -P j i) (rowP : ∀ j, P 0 j = 0)
    (support : ∀ i j, i + j ≠ m + r → P i j = 0)
    (triple : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N, a + b + c = m + n + r →
      Boxes.xx P m a r * (Boxes.yy Y n b 0 + Boxes.yy Y n c 0) +
      Boxes.xx P m b r * (Boxes.yy Y n c 0 + Boxes.yy Y n a 0) +
      Boxes.xx P m c r * (Boxes.yy Y n a 0 + Boxes.yy Y n b 0) = 0)
    (oldnorm : Boxes.Normalized N m Q p Xold)
    (agree : ∀ i j, i + j < m + r → X i j = Xold i j)
    (anchor : X (m - Q) (Q + r) = P (m - Q) (Q + r))
    (grid : Boxes.Grid N L (m + r) X)
    (off : ∀ i j, i + j = m + r → ¬L ∣ i → ¬L ∣ j → X i j - P i j = 0) :
    Boxes.Grid N L (m + r + 1) (fun i j => X i j - P i j) :=
  clear_pulse_residual_stop S.stopSetting basis R rpos rN Qm diag skewP rowP support triple
    oldnorm agree anchor grid off

/-- A stage depends on the two first diagonals, not on later normalization.
This transports its literal cycle and divisors to the postcomposed actual pair. -/
theorem stage_of_first_diagonals {N m n t q₀ l L : ℕ}
    {X Y X' Y' : ℕ → ℕ → HField} {C : ZMod L → HField}
    (St : Boxes.Stage N m n t q₀ l L X Y C)
    (firstX : ∀ i j, i ≤ N → j ≤ N → i + j = m → X' i j = X i j)
    (firstY : ∀ i j, i ≤ N → j ≤ N → i + j = n → Y' i j = Y i j)
    (nN : n ≤ N) :
    Boxes.Stage N m n t q₀ l L X' Y' C := by
  refine ⟨?_, St.dvd, St.q₀_dvd, St.t_lt, St.reduced⟩
  have P := St.profile
  refine ⟨P.least, P.odd, P.dvd_m, P.three, ?_, ?_, P.blank⟩
  · intro i j hi hj total ne
    exact P.grid i j hi hj total (by rwa [firstX i j hi hj total] at ne)
  · intro j j0 jn off
    have value := P.value j j0 jn off
    unfold diagList at value ⊢
    rw [ite_eq_left (by omega : j ≤ n)] at value ⊢
    rw [firstY j (n - j) (by omega) (by omega) (by omega)]
    exact value

/-- `lem:positive-excess` gives the actual pulse triple on the whole fitting box.
The `C`-identity is the identification of the strip's leading list with the
actual `Y` diagonal, including axes and absent exponents. -/
theorem pulseSlice_homogeneous {L : ℕ} [NeZero L] (T : Strip HField L)
    {m n H a e : ℕ} {Y : ℕ → ℕ → HField}
    (A : T.A = n) (sigma : T.σ = a) (width : T.w = e) (mn : m + H = n)
    (leading : ∀ i ≤ n + e, T.C ((n : ℤ) - i) = -Boxes.yy Y n i 0) :
    ∀ i ≤ n + e, ∀ j ≤ n + e, ∀ k ≤ n + e, i + j + k = m + n + (H + a) →
      Boxes.xx (pulseSlice T n a) m i (H + a) * (Boxes.yy Y n j 0 + Boxes.yy Y n k 0) +
      Boxes.xx (pulseSlice T n a) m j (H + a) * (Boxes.yy Y n k 0 + Boxes.yy Y n i 0) +
      Boxes.xx (pulseSlice T n a) m k (H + a) * (Boxes.yy Y n i 0 + Boxes.yy Y n j 0) = 0 := by
  intro i hi j hj k hk total
  have h := T.lift_homogeneous cyclicSeparation ((n : ℤ) - i) ((n : ℤ) - j) ((n : ℤ) - k)
    (by rw [width]; omega) (by rw [A]; omega)
    (by rw [width]; omega) (by rw [A]; omega)
    (by rw [width]; omega) (by rw [A]; omega)
    (by rw [A, sigma]; omega)
  unfold Triple at h
  rw [leading i hi, leading j hj, leading k hk] at h
  rw [pulseSlice_xx T mn sigma, pulseSlice_xx T mn sigma, pulseSlice_xx T mn sigma]
  linear_combination -h

/-- The positive-excess lift is the entire actual proper pulse at an off-grid
cost: after the old anchor is matched, the local mixed clearing recovers both
exceptional residue classes. -/
theorem clear_actual_pulse_stop {F B : Diagram} {m n H a e Q t D q₀ p l L : ℕ}
    {W : ℤ → HField} {h : Coequal F B (n + e)}
    (S : Boxes.StopSetting h m n Q t D q₀ p l W) [NeZero L]
    {C : ZMod L → HField} {Xbase Xold X Y : ℕ → ℕ → HField}
    (basis : Boxes.Basis (n + e) m n L l p Xbase Y C W)
    (R : Boxes.Reduced (n + e) m n X Y)
    (T : Strip HField L) (A : T.A = n) (sigma : T.σ = a) (width : T.w = e)
    (mn : m + H = n) (rpos : 0 < H + a) (rN : m + (H + a) ≤ n + e)
    (Qm : Q ≤ m) (offCost : ¬L ∣ H + a)
    (leading : T.C = leadingSlice Y n)
    (diag : ∀ i j, i ≤ n + e → j ≤ n + e → i + j = m → X i j = ent h.xM i j)
    (oldnorm : Boxes.Normalized (n + e) m Q p Xold)
    (agree : ∀ i j, i + j < m + (H + a) → X i j = Xold i j)
    (anchor : X (m - Q) (Q + (H + a)) =
      pulseSlice T n a (m - Q) (Q + (H + a)))
    (grid : Boxes.Grid (n + e) L (m + (H + a)) X)
    (regular : ∀ i j, i + j = n + a → ¬L ∣ i → ¬L ∣ j →
      X i j = T.lift ((n : ℤ) - i)) :
    ∀ i ≤ n + e, ∀ j ≤ n + e, i + j = n + a →
      X i j = T.lift ((n : ℤ) - i) := by
  have support : ∀ i j, i + j ≠ m + (H + a) → pulseSlice T n a i j = 0 := by
    intro i j ne
    apply pulseSlice_support
    omega
  have off : ∀ i j, i + j = m + (H + a) → ¬L ∣ i → ¬L ∣ j →
      X i j - pulseSlice T n a i j = 0 := by
    intro i j total oi oj
    have eq : i + j = n + a := by omega
    rw [regular i j eq oi oj]
    unfold pulseSlice
    rw [ite_eq_left eq, sub_self]
  have cleared := clear_pulse_residual_stop S basis R rpos (by omega) Qm diag
    (pulseSlice_skew T A sigma) (pulseSlice_row T A) support
    (pulseSlice_homogeneous T A sigma width mn (by
      intro i hi
      rw [leading]
      exact leadingSlice_eq_yy R.skewY R.rowY))
    oldnorm agree anchor grid off
  intro i hi j hj sum
  have residual : X i j - pulseSlice T n a i j = 0 := by
    by_contra ne
    have div := cleared i j hi hj (by omega) ne
    have dr : L ∣ H + a := (Nat.dvd_add_right basis.prof.dvd_m).1 (by
      have := dvd_add div.1 div.2
      simpa [sum, ← mn, Nat.add_assoc] using this)
    exact offCost dr
  have eq := sub_eq_zero.mp residual
  unfold pulseSlice at eq
  rw [ite_eq_left sum] at eq
  exact eq

/-- The actual pulse clearing in the general two-box setting. -/
theorem clear_actual_pulse {F B : Diagram} {m n H a e Q t D q₀ p l L : ℕ}
    {W : ℤ → HField} {h : Coequal F B (n + e)}
    (S : Boxes.Setting h m n Q t D q₀ p l W) [NeZero L]
    {C : ZMod L → HField} {Xbase Xold X Y : ℕ → ℕ → HField}
    (basis : Boxes.Basis (n + e) m n L l p Xbase Y C W)
    (R : Boxes.Reduced (n + e) m n X Y)
    (T : Strip HField L) (A : T.A = n) (sigma : T.σ = a) (width : T.w = e)
    (mn : m + H = n) (rpos : 0 < H + a) (rN : m + (H + a) ≤ n + e)
    (Qm : Q ≤ m) (offCost : ¬L ∣ H + a)
    (leading : T.C = leadingSlice Y n)
    (diag : ∀ i j, i ≤ n + e → j ≤ n + e → i + j = m → X i j = ent h.xM i j)
    (oldnorm : Boxes.Normalized (n + e) m Q p Xold)
    (agree : ∀ i j, i + j < m + (H + a) → X i j = Xold i j)
    (anchor : X (m - Q) (Q + (H + a)) =
      pulseSlice T n a (m - Q) (Q + (H + a)))
    (grid : Boxes.Grid (n + e) L (m + (H + a)) X)
    (regular : ∀ i j, i + j = n + a → ¬L ∣ i → ¬L ∣ j →
      X i j = T.lift ((n : ℤ) - i)) :
    ∀ i ≤ n + e, ∀ j ≤ n + e, i + j = n + a →
      X i j = T.lift ((n : ℤ) - i) :=
  clear_actual_pulse_stop S.stopSetting basis R T A sigma width mn rpos rN Qm offCost
    leading diag oldnorm agree anchor grid regular

end SkewExistenceAyb.OriginalStop
