/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.LagMarker.Subst
import SkewExistenceAyb.Coefficient.Spans

/-!
# The continuation past the head, and the grid test

The rest of `lem:lag-marker` of `shields-2026-skew-existence-ayb.tex`.  With the tests through `s`
the union word `W` at offset `D` has the input of the word at the origin through degree `s`, so
every item opened at an offset `l ≤ s` is the same in `W`, in `F` and in `G`.  A visible grid on a
divisor `g` of `D` with `δ, ω < g` gives the empty visible rows and the far border tests.
-/

namespace SkewExistenceAyb.LagMarker

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Layers SkewExistenceAyb.Caps
open PowerSeries (coeff)

variable {F G A B : Diagram} {N D s l : ℕ}

private theorem exists_itemEnd (hA : IsConnectedSkew A) (l1 : 1 ≤ l) (lA : l < span A)
    (cut : IsCut A (l - 1)) : ∃ e, ItemEnd A l e := by
  rcases exists_item_of_cut (closedWord_wordX_wordY hA) l1 lA cut.2 with h | ⟨b, hb, h⟩
  · exact ⟨l, ⟨lA, h.2.2⟩, Or.inl rfl⟩
  · exact ⟨b, ⟨hb, h.ret⟩, Or.inr h⟩

/-- **Equal inputs give equal items.**  Two connected words whose inputs agree through `s` have the
same letters through `s`, and the same item at every opening `l ≤ s`. -/
theorem item_of_inputs (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (agree : ∀ k ≤ s, uA hA k = uA hB k) (sA : s < span A) (sB : s < span B)
    (l1 : 1 ≤ l) (ls : l ≤ s) (cut : IsCut A (l - 1)) :
    ∃ e, ItemEnd A l e ∧ ItemEnd B l e ∧
      ∀ k ≤ e, wordX B k = wordX A k ∧ wordY B k = wordY A k := by
  have masks := (labels_eq_iff.1 (labels_of_uA_eq hA hB sA sB agree))
  have words : ∀ k ≤ s, wordX B k = wordX A k ∧ wordY B k = wordY A k := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | k0
    · rw [wordX_zero, wordX_zero, wordY_zero, wordY_zero]
      exact ⟨rfl, rfl⟩
    have t := masks k hk
    rw [Nat.zero_add] at t
    have bit : ∀ {C : Diagram}, IsConnectedSkew C → s < span C →
        (k ∈ boundaryY C ↔ wordY C k = 1) ∧ (k ∈ boundaryX C ↔ wordX C k = 1) ∧
          (wordX C k = 0 ∨ wordX C k = 1) ∧ (wordY C k = 0 ∨ wordY C k = 1) := by
      intro C hC sC
      have b := (closedWord_wordX_wordY hC).binary k k0 (by omega)
      unfold boundaryY boundaryX
      rw [mem_filter, mem_filter, mem_range]
      exact ⟨and_iff_right (by omega), and_iff_right (by omega), b.1, b.2⟩
    obtain ⟨y, x, xb, yb⟩ := bit hA sA
    obtain ⟨y', x', xb', yb'⟩ := bit hB sB
    rw [y, y', x, x'] at t
    omega
  have cutB : IsCut B (l - 1) := by
    refine ⟨by omega, ?_⟩
    rw [← cut.2]
    unfold heightB wordHeight
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [(words i (by omega)).1, (words i (by omega)).2]
  obtain ⟨eA, endA⟩ := exists_itemEnd hA l1 (by omega) cut
  obtain ⟨eB, endB⟩ := exists_itemEnd hB l1 (by omega) cutB
  have same : eA = eB ∧ ∀ k ≤ eA, wordX B k = wordX A k ∧ wordY B k = wordY A k := by
    by_contra c
    have differ : eA ≠ eB ∨ ∃ k, l ≤ k ∧ k ≤ eA ∧
        ¬ (wordX B k = wordX A k ∧ wordY B k = wordY A k) := by
      by_cases e : eA = eB
      swap
      · exact Or.inl e
      refine Or.inr ?_
      by_contra d
      refine c ⟨e, fun k hk => ?_⟩
      rcases Nat.lt_or_ge k l with q | q
      · exact words k (by omega)
      · by_contra w
        exact d ⟨k, q, hk, w⟩
    obtain ⟨-, -, unit⟩ := first_coefficient_spans hA hB l1 cut
      (fun k hk => words k (by omega)) endA endB differ
    exact unit.ne_zero (by rw [agree l ls, sub_self])
  exact ⟨eA, endA, same.1 ▸ endB, same.2⟩

/-- **`lem:lag-marker`(2), the continuation.**  With the tests through `s < D`, the union word at
offset `D` has the input of `F` and of `G` through `s`, and every item opened at an offset
`l ≤ s` is the same in all three. -/
theorem lag_marker_continuation (h : Coequal F G N) {J₀ : ℕ} (hD : 0 < D) (hJ : J₀ < D)
    (hs : s < D)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (visible : ∀ i c, D < i → i ≤ D + max J₀ s → i ≤ c → c ≤ N →
      substXY φ (ent h.xM) i (N - c) = 0)
    (input : substXY φ (ent h.xM) D (N - (D + J₀)) ≠ 0)
    (last : ∀ a < N - (D + J₀), substXY φ (ent h.xM) D a = 0)
    (far : ∀ y, D + J₀ < y → y ≤ D + s → y + (D + J₀) ≤ N →
      substXY φ (ent h.xM) (y + D) (N - (y + (D + J₀))) = 0)
    (vertical : ∀ j, 0 < j → j ≤ s → substXY φ (ent h.xM) (D + j) (N - (D + J₀)) = 0)
    (transverse : ∀ j, 0 < j → j ≤ s → substXY φ (ent h.xM) D (N - (D + J₀) + j) = 0) :
    ∃ (e : ℕ) (W : Diagram) (hW : IsConnectedSkew W),
      D + max J₀ s ≤ e ∧ IsCut F e ∧ IsCut G e ∧ span W = e - D + 1 ∧
      (∀ k ≤ e - D, wordX W k = min (wordX F (D + k)) (wordX G (D + k)) ∧
        wordY W k = max (wordY F (D + k)) (wordY G (D + k))) ∧
      (∀ k ≤ s, uA hW k = uA h.left k ∧ uA h.right k = uA h.left k) ∧
      ∀ l, 1 ≤ l → l ≤ s → IsCut F (l - 1) → ∃ e', e' ≤ e - D ∧
        ItemEnd F l e' ∧ ItemEnd G l e' ∧ ItemEnd W l e' ∧
        ∀ k ≤ e', wordX W k = wordX F k ∧ wordY W k = wordY F k ∧
          wordX G k = wordX F k ∧ wordY G k = wordY F k := by
  classical
  obtain ⟨-, rows⟩ := lag_marker_tests_subst h hD hJ hs low ne h0 h1 visible input last far
    vertical transverse
  have msJ : max J₀ s < D := max_lt hJ hs
  obtain ⟨e, W, hW, he, cF, cG, sW, letters, -, -, RD, -, eq⟩ :=
    lag_polynomial_union h (δ := s) hD hJ hs low ne h0 h1 visible input last
      (fun y a b c => far y a (by omega) c)
  have sF : span F = N := h.span_left
  have sG : span G = N := h.span_right
  have eN : e < N := sF ▸ cF.1
  have Δ0 : coeff D (uS h.right * (uS h.left)⁻¹) ≠ 0 := by
    rw [RD]
    exact sub_ne_zero.mpr (Ne.symm ne)
  -- the quotient of the union word has no term of order `1, …, s`
  have zero : ∀ j, 0 < j → j ≤ s → coeff j (uS hW * (uS h.left)⁻¹) = 0 := by
    intro j j0 js
    have r := (h.row_eq_zero_iff (i := D + j) (by omega) (by omega)).1 (rows j j0 js).2.1
    have z := zlog_sub h hD low (D + j) (by omega)
    rw [r, sub_self, eq_comm] at z
    have R0 := (mul_eq_zero.mp z).resolve_left (Nat.cast_ne_zero.mpr (by omega))
    rw [(eq j js).1] at R0
    exact (mul_eq_zero.mp R0).resolve_left Δ0
  have W1 : ∀ k ≤ s, uA hW k = uA h.left k := by
    intro k hk
    have dvd : (PowerSeries.X : PowerSeries HField) ^ (s + 1)
        ∣ uS hW * (uS h.left)⁻¹ - 1 := by
      refine PowerSeries.X_pow_dvd_iff.2 fun j hj => ?_
      rw [map_sub, PowerSeries.coeff_one]
      split_ifs with j0
      · rw [j0, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
          PowerSeries.constantCoeff_inv, constantCoeff_uS_one, constantCoeff_uS_one, inv_one,
          mul_one, sub_self]
      · rw [zero j (by omega) (by omega), sub_zero]
    have e1 : uS hW - uS h.left = (uS hW * (uS h.left)⁻¹ - 1) * uS h.left := by
      rw [sub_mul, one_mul, mul_assoc,
        PowerSeries.inv_mul_cancel _ (constantCoeff_uS h.left), mul_one]
    have := PowerSeries.X_pow_dvd_iff.1 (dvd.mul_right (uS h.left)) k (by omega)
    rwa [← e1, map_sub, sub_eq_zero, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at this
  have G1 : ∀ k ≤ s, uA h.right k = uA h.left k := fun k hk => (low k (by omega)).symm
  refine ⟨e, W, hW, he, cF, cG, sW, letters, fun k hk => ⟨W1 k hk, G1 k hk⟩,
    fun l l1 ls cut => ?_⟩
  have se : s ≤ e - D := by omega
  obtain ⟨eF, endF, endW, wW⟩ := item_of_inputs h.left hW (s := s)
    (fun k hk => (W1 k hk).symm) (by omega) (by omega) l1 ls cut
  obtain ⟨eG, endF', endG, wG⟩ := item_of_inputs h.left h.right (s := s)
    (fun k hk => (G1 k hk).symm) (by omega) (by omega) l1 ls cut
  have uniq : eG = eF := by
    have one : ∀ {a b : ℕ}, ItemEnd F l a → ItemEnd F l b → a ≤ b := by
      intro a b ha hb
      rcases ha.2 with q | q
      · exact q ▸ hb.le
      by_contra c
      rcases hb.2 with q' | q'
      · have := q.above l le_rfl q.lt
        have r : wordHeight (wordX F) (wordY F) l = 1 := q' ▸ hb.1.2
        omega
      · have := q.above b (by have := q'.lt; omega) (by omega)
        have r : wordHeight (wordX F) (wordY F) b = 1 := hb.1.2
        omega
    exact le_antisymm (one endF' endF) (one endF endF')
  subst uniq
  have end_le : eG ≤ e - D := by
    have cw := closedWord_wordX_wordY hW
    have last' := cw.height_pred
    rw [sW, show e - D + 1 - 1 = e - D by omega] at last'
    rcases endW.2 with q | q
    · omega
    by_contra c
    have := q.above (e - D) (by omega) (by omega)
    omega
  refine ⟨eG, end_le, endF, endG, endW, fun k hk => ?_⟩
  exact ⟨(wW k hk).1, (wW k hk).2, (wG k hk).1, (wG k hk).2⟩

/-- **The continuation on the turned arrow.**  The hypotheses of `lag_marker_continuation` pass to
the turned pair, so the union word of the turns at offset `D`, which reads the heads at
`N - (D + J₀)`, continues as the turned words do at their origin. -/
theorem lag_marker_continuation_turn (h : Coequal F G N) {J₀ : ℕ} (hD : 0 < D) (hJ : J₀ < D)
    (hs : s < D)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (visible : ∀ i c, D < i → i ≤ D + max J₀ s → i ≤ c → c ≤ N →
      substXY φ (ent h.xM) i (N - c) = 0)
    (input : substXY φ (ent h.xM) D (N - (D + J₀)) ≠ 0)
    (last : ∀ a < N - (D + J₀), substXY φ (ent h.xM) D a = 0)
    (far : ∀ y, D + J₀ < y → y ≤ D + s → y + (D + J₀) ≤ N →
      substXY φ (ent h.xM) (y + D) (N - (y + (D + J₀))) = 0)
    (vertical : ∀ j, 0 < j → j ≤ s → substXY φ (ent h.xM) (D + j) (N - (D + J₀)) = 0)
    (transverse : ∀ j, 0 < j → j ≤ s → substXY φ (ent h.xM) D (N - (D + J₀) + j) = 0) :
    ∃ (e : ℕ) (W : Diagram) (hW : IsConnectedSkew W),
      D + max J₀ s ≤ e ∧ IsCut (rotate F) e ∧ IsCut (rotate G) e ∧ span W = e - D + 1 ∧
      (∀ k ≤ e - D, wordX W k = min (wordX (rotate F) (D + k)) (wordX (rotate G) (D + k)) ∧
        wordY W k = max (wordY (rotate F) (D + k)) (wordY (rotate G) (D + k))) ∧
      (∀ k ≤ s, uA hW k = uA h.rot.left k ∧ uA h.rot.right k = uA h.rot.left k) ∧
      ∀ l, 1 ≤ l → l ≤ s → IsCut (rotate F) (l - 1) → ∃ e', e' ≤ e - D ∧
        ItemEnd (rotate F) l e' ∧ ItemEnd (rotate G) l e' ∧ ItemEnd W l e' ∧
        ∀ k ≤ e', wordX W k = wordX (rotate F) k ∧ wordY W k = wordY (rotate F) k ∧
          wordX (rotate G) k = wordX (rotate F) k ∧
          wordY (rotate G) k = wordY (rotate F) k := by
  have vis' : ∀ i c, D < i → i ≤ D + J₀ → i ≤ c → c ≤ N →
      substXY φ (ent h.xM) i (N - c) = 0 := fun i c a b d e => visible i c a (by omega) d e
  obtain ⟨-, -, -, -, input', -⟩ := head_of_subst h hD (show D ≤ D + J₀ by omega) (by omega) low
    ne h0 h1 vis' input last
  obtain ⟨lowT, neT⟩ := turned_lag h hD (by
    have := h.span_left
    have c : D + J₀ < N := by
      by_contra c
      apply input'
      rw [show N - (D + J₀) = 0 by omega, ent_column_zero]
    omega) low input'
  exact lag_marker_continuation h.rot hD hJ hs lowT neT h0 h1
    (fun i c a b d e => by rw [substXY_rot h, visible i c a b d e, neg_zero])
    (by rw [substXY_rot h]; exact neg_ne_zero.2 input)
    (fun a ha => by rw [substXY_rot h, last a ha, neg_zero])
    (fun y a b c => by rw [substXY_rot h, far y a b c, neg_zero])
    (fun j a b => by rw [substXY_rot h, vertical j a b, neg_zero])
    (fun j a b => by rw [substXY_rot h, transverse j a b, neg_zero])

/-- **A visible grid gives the extra tests.**  If the visible substituted entries vanish on the
rows off `g ℤ`, where `g ∣ D` and `ω, δ < g`, then the visible rows `D < i ≤ D + max ω δ` are empty
and the far border tests hold. -/
theorem tests_of_grid (h : Coequal F G N) {J₀ δ g : ℕ} (φ : PowerSeries HField)
    (hg : g ∣ D) (hJ : J₀ < g) (hδ : δ < g)
    (grid : ∀ i c, ¬g ∣ i → i ≤ c → c ≤ N → substXY φ (ent h.xM) i (N - c) = 0) :
    (∀ i c, D < i → i ≤ D + max J₀ δ → i ≤ c → c ≤ N → substXY φ (ent h.xM) i (N - c) = 0) ∧
      ∀ y, D + J₀ < y → y ≤ D + δ → y + (D + J₀) ≤ N →
        substXY φ (ent h.xM) (y + D) (N - (y + (D + J₀))) = 0 := by
  have off : ∀ k t, g ∣ k → 0 < t → t < g → ¬g ∣ k + t := by
    intro k t hk t0 tg d
    exact absurd (Nat.le_of_dvd t0 ((Nat.dvd_add_right hk).1 d)) (by omega)
  refine ⟨fun i c a b d e => grid i c ?_ d e, fun y a b c => grid (y + D) _ ?_ (by omega) c⟩
  · rw [show i = D + (i - D) by omega]
    exact off D _ hg (by omega) (by omega)
  · rw [show y + D = (D + D) + (y - D) by omega]
    exact off (D + D) _ (dvd_add hg hg) (by omega) (by omega)

end SkewExistenceAyb.LagMarker
