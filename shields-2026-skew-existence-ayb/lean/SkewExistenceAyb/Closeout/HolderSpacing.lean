/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Layers.HolderPaper
import SkewExistenceAyb.Prefix.Closing

/-!
# `lem:holder-price` with the spacing `p`

`holder_item1` and `holder_item2` ask for the price strips with their diagonals.  Here the strips
are those of `eq:price-strips`, and the diagonals and the bound `b ≤ K` follow as in the paper
from `1 < b ≤ p`, `p` a divisor of the support of the first diagonal.
-/

namespace SkewExistenceAyb.Closeout

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.Layers Finset
open PowerSeries (coeff constantCoeff)

variable {F G : Diagram} {N : ℕ}

/-- The price strips of `eq:price-strips` at the row `x`: `0 ≤ j < i < b`. -/
def StrictStrip (N H b x : ℕ) (X' : ℕ → ℕ → HField) : Prop :=
  ∀ i j, i < b → j < i → X' (x + i) (N - H - x - j) = 0

/-- The diagonal of a price strip is the leading spacing. -/
private theorem price_of_strict (h : Coequal F G N) {H b x p : ℕ} {T : PowerSeries HField}
    (T0 : constantCoeff T = 1) {X' : ℕ → ℕ → HField}
    (below : ∀ r c, r + c < N - H → X' r c = 0)
    (subs : ∀ r ≤ N, ∀ c ≤ N, ent h.xM r c = SkewExistenceAyb.Slab.subst T X' r c)
    (spacing : ∀ q, ent h.xM q (N - H - q) ≠ 0 → p ∣ q) (bp : b ≤ p) (px : p ∣ x)
    (room : x + b ≤ N - H) (strip : StrictStrip N H b x X') : PriceStrip N H b x X' := by
  intro i j i0 ib ji
  rcases ji.lt_or_eq with c | rfl
  · exact strip i j ib c
  have lead : ent h.xM (x + j) (N - H - (x + j)) = X' (x + j) (N - H - (x + j)) := by
    rw [subs _ (by omega) _ (by omega)]
    unfold SkewExistenceAyb.Slab.subst
    rw [sum_eq_single (x + j), sum_eq_single (N - H - (x + j))]
    · rw [SkewExistenceAyb.Slab.coeff_phi_pow_self T0,
        SkewExistenceAyb.Slab.coeff_phi_pow_self T0, mul_one, mul_one]
    · intro c hc ne
      rw [mem_range] at hc
      rw [below (x + j) c (by omega), zero_mul, zero_mul]
    · exact fun c => absurd (self_mem_range_succ _) c
    · intro r hr ne
      rw [mem_range] at hr
      refine sum_eq_zero fun c hc => ?_
      rw [mem_range] at hc
      rw [below r c (by omega), zero_mul, zero_mul]
    · exact fun c => absurd (self_mem_range_succ _) c
  rw [show N - H - x - j = N - H - (x + j) by omega, ← lead]
  by_contra ne
  have := (Nat.dvd_add_right px).1 (spacing _ ne)
  exact absurd (Nat.le_of_dvd i0 this) (by omega)

/-- **`lem:holder-price`, item 1**, with the strips of `eq:price-strips` and `b ≤ p`. -/
theorem holder_item1_spacing {a H K b p : ℕ} {T : PowerSeries HField} {D : Diagram}
    (h : Coequal F G N) (I : ItemOf F a (H + K) D) (T0 : constantCoeff T = 1) (H0 : 0 < H)
    (K0 : 0 < K) (bp : b ≤ p)
    (spacing : ∀ q, ent h.xM q (N - H - q) ≠ 0 → p ∣ q)
    (active : ent h.xM a (N - H - a) ≠ 0) (first : ∀ i < a, ent h.xM i (N - H - i) = 0)
    (X' : ℕ → ℕ → HField) (below : ∀ r c, r + c < N - H → X' r c = 0)
    (subs : ∀ r ≤ N, ∀ c ≤ N, ent h.xM r c = SkewExistenceAyb.Slab.subst T X' r c)
    (strip₀ : StrictStrip N H b 0 X') (strip₁ : StrictStrip N H b a X')
    (strip₂ : StrictStrip N H b (N - H - a - K) X') :
    (∀ E (J : ItemOf F a (H + K) E), ∀ i < b,
        coeff i (J.nu h.left) = coeff i (T ^ a) ∧
          coeff i (J.mu h.left) = coeff i (T ^ (N - H - a - K))) ∧
      (∀ E (J : ItemOf G a (H + K) E), ∀ i < b,
        coeff i (J.nu h.right) = coeff i (T ^ a) ∧
          coeff i (J.mu h.right) = coeff i (T ^ (N - H - a - K))) ∧
      (a ≠ N - H - a - K → ∀ k, 0 < k → k < b → coeff k T = 0) := by
  have a1 := I.one_le
  have room : a + (H + K) < N := h.span_left ▸ I.lt_span
  have vX : VanishesBelow (ent h.xM) N (N - H) := by
    intro r c hr hc lt
    rw [subs r hr c hc]
    unfold SkewExistenceAyb.Slab.subst
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
    rw [mem_range] at hi hj
    rw [below i j (by omega), zero_mul, zero_mul]
  have dl : ∀ q ≤ N - H, diagList (ent h.xM) (N - H) q = ent h.xM q (N - H - q) := by
    intro q hq
    unfold diagList
    rw [ite_eq_left hq]
  have pos : IsPositiveItem (wordX F) (wordY F) a (a + (H + K)) := by
    have cwD := closedWord_wordX_wordY I.connected
    refine ⟨a1, by omega, I.cut_left.2, I.cut_right.2, fun k k1 k2 => ?_⟩
    have p := cwD.height_pos (k - a) (by rw [I.span_eq]; omega)
    have cut : heightB F (a - 1) = 1 := I.cut_left.2
    have e : heightB F k = heightB F (a - 1) + wordHeight (wordX D) (wordY D) (k - a) := by
      unfold heightB wordHeight
      rw [show k + 1 = (a - 1 + 1) + (k - a + 1) by omega, sum_range_add]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [I.wordX_eq i (by omega), I.wordY_eq i (by omega), show a - 1 + 1 + i = a + i by omega]
    change 1 < heightB F k
    omega
  have aN : a ≤ N - H := by omega
  have dspacing : ∀ q, diagList (ent h.xM) (N - H) q ≠ 0 → p ∣ q := by
    intro q hq
    by_cases c : q ≤ N - H
    · rw [dl q c] at hq
      exact spacing q hq
    · exact absurd (by unfold diagList; rw [ite_eq_right c]) hq
  obtain ⟨l, Hl, -, pK, -, unique, matched⟩ := h.width_dvd (m := N - H) (p := p) (by omega) H0
    vX (u := a) a1 (by omega) (by rw [dl a aN]; exact active) (fun i hi => by
      rw [dl i (by omega)]
      exact first i hi) dspacing
  have lK : H + K = l := by
    have := (unique a (a + (H + K)) ⟨Or.inl pos, by omega, le_rfl, by omega⟩).2
    omega
  subst lK
  rw [Nat.add_sub_cancel_left] at pK
  obtain ⟨D₀, D', M, ends⟩ := matched (by omega)
  have end_eq : ent h.xM (a + K) (N - H - a - K) = -ent h.xM a (N - H - a) := by
    have e := ends.end_eq
    rw [show H + K - H = K by omega, dl a aN] at e
    unfold diagList at e
    rw [ite_eq_left (by omega), show N - H - (a + K) = N - H - a - K by omega] at e
    exact e
  have turnX : ent h.xM (N - H - a - K) (a + K) = ent h.xM a (N - H - a) := by
    rw [h.ent_skew (N - H - a - K) (a + K), end_eq, neg_neg]
  have le : a ≤ N - H - a - K := by
    by_contra c
    have z := first (N - H - a - K) (by omega)
    rw [show N - H - (N - H - a - K) = a + K by omega, turnX] at z
    exact active z
  have pa : p ∣ a := spacing a active
  have pz : p ∣ N - H - a - K := spacing _ (by
    rw [show N - H - (N - H - a - K) = a + K by omega, turnX]
    exact active)
  have pleK : p ≤ K := Nat.le_of_dvd K0 pK
  have plea : p ≤ a := Nat.le_of_dvd a1 pa
  have s₀ := price_of_strict h T0 below subs spacing bp (dvd_zero p) (by omega) strip₀
  have s₁ := price_of_strict h T0 below subs spacing bp pa (by omega) strip₁
  have s₂ := price_of_strict h T0 below subs spacing bp pz (by omega) strip₂
  exact holder_item1 h I T0 H0 K0 (by omega) active first X' below subs s₀ s₁ s₂

/-- **`lem:holder-price`, item 2**, with the strips of `eq:price-strips` and `b ≤ p`. -/
theorem holder_item2_spacing {a H b p : ℕ} {T : PowerSeries HField} {D : Diagram}
    (h : Coequal F G N) (I : ItemOf F a H D) (T0 : constantCoeff T = 1) (bH : b ≤ H)
    (bp : b ≤ p) (spacing : ∀ q, ent h.xM q (N - H - q) ≠ 0 → p ∣ q)
    (exact_width : ∀ b' e, h.Covers a H b' e → b' = a ∧ e = a + H)
    (active : ent h.xM a (N - H - a) ≠ 0) (first : ∀ i < a, ent h.xM i (N - H - i) = 0)
    (X' : ℕ → ℕ → HField) (below : ∀ r c, r + c < N - H → X' r c = 0)
    (subs : ∀ r ≤ N, ∀ c ≤ N, ent h.xM r c = SkewExistenceAyb.Slab.subst T X' r c)
    (strip₁ : StrictStrip N H b a X') (strip₂ : StrictStrip N H b (N - a - H) X')
    (lH : ℕ+) (hlH : (lH : ℕ) = H)
    (miss : ∀ s < b, dh lH (uA h.left s) = 0 ∧ dh lH (uA h.right s) = 0 ∧
      dh lH (uA (halfTurn h).left s) = 0 ∧ dh lH (uA (halfTurn h).right s) = 0) :
    ∀ s, 0 < s → s < b → coeff s T = 0 ∧
      (∀ E (J : ItemOf F a H E), uA J.connected s = uA h.left s) ∧
      (∀ E (J : ItemOf G a H E), uA J.connected s = uA h.right s) ∧
      (∀ E (J : ItemOf (rotate F) (N - a - H) H E),
        uA J.connected s = uA (halfTurn h).left s) ∧
      (∀ E (J : ItemOf (rotate G) (N - a - H) H E),
        uA J.connected s = uA (halfTurn h).right s) := by
  have a1 := I.one_le
  have room : a + H < N := h.span_left ▸ I.lt_span
  have z0e : N - H - a = N - a - H := by omega
  have az : a ≤ N - a - H := by
    by_contra c
    have z := first (N - a - H) (by omega)
    rw [show N - H - (N - a - H) = a by omega, h.ent_skew, neg_eq_zero, ← z0e] at z
    exact active z
  have pa : p ∣ a := spacing a active
  have pz : p ∣ N - a - H := spacing _ (by
    rw [show N - H - (N - a - H) = a by omega, h.ent_skew, neg_ne_zero, ← z0e]
    exact active)
  have s₁ : b ≠ 0 → PriceStrip N H b a X' := fun b0 => by
    have := Nat.le_of_dvd a1 pa
    exact price_of_strict h T0 below subs spacing bp pa (by omega) strip₁
  intro s s0 sb
  have ple : p ≤ a := Nat.le_of_dvd a1 pa
  have s₂ : PriceStrip N H b (N - a - H) X' :=
    price_of_strict h T0 below subs spacing bp pz (by omega) strip₂
  exact holder_item2 h I T0 bH exact_width active first X' below subs (s₁ (by omega)) s₂ lH hlH
    miss s s0 sb

end SkewExistenceAyb.Closeout
