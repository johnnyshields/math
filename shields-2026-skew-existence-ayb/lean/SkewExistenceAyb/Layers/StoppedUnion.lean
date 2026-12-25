/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Layers.StoppedPower
import SkewExistenceAyb.Boundary.SortedTerm

/-!
# The union word of a stopped comparison

The word of `lem:stopped-power`: the inputs of either word and the tests of both, from offset `a`
through the true stop, capped by a fall.  The homogeneous solution with unit head forces every
prefix to have positive excess (at a first return to zero the balanced square is invertible), so
that with excess one at the stop this is a connected word.
-/

namespace SkewExistenceAyb.Layers

open SkewGluing SkewRestorationClock.Words Matrix Finset
open PowerSeries (coeff X)

/-- The positions through `k` which are inputs of the union. -/
def unionInputs (F G : Diagram) (a k : ℕ) : Finset ℕ :=
  (range (k + 1)).filter fun i => a + i ∈ boundaryY F ∨ a + i ∈ boundaryY G

/-- The positive positions through `k` which are tests of both words. -/
def commonTests (F G : Diagram) (a k : ℕ) : Finset ℕ :=
  (range (k + 1)).filter fun i => 1 ≤ i ∧ a + i ∈ boundaryX F ∧ a + i ∈ boundaryX G

theorem card_filter_le_of {s : Finset ℕ} {m : ℕ} (hs : s.card = m) (i : Fin m) (n : ℕ)
    (h : s.orderEmbOfFin hs i ≤ n) : (i : ℕ) + 1 ≤ (s.filter (· ≤ n)).card := by
  have sub : (Finset.Iic i).image (s.orderEmbOfFin hs) ⊆ s.filter (· ≤ n) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
    rw [mem_Iic] at hj
    exact mem_filter.2 ⟨s.orderEmbOfFin_mem hs j,
      ((s.orderEmbOfFin hs).monotone hj).trans h⟩
  have := card_le_card sub
  rwa [card_image_of_injective _ (s.orderEmbOfFin hs).injective, Fin.card_Iic] at this

theorem card_filter_ge_of {s : Finset ℕ} {m : ℕ} (hs : s.card = m) (i : Fin m) (n : ℕ)
    (h : n < s.orderEmbOfFin hs i) : (s.filter (· ≤ n)).card ≤ i := by
  have sub : s.filter (· ≤ n) ⊆ (Finset.Iio i).image (s.orderEmbOfFin hs) := by
    intro x hx
    rw [mem_filter] at hx
    obtain ⟨j, hj⟩ : ∃ j, s.orderEmbOfFin hs j = x := by
      have : x ∈ Set.range (s.orderEmbOfFin hs) := by
        rw [range_orderEmbOfFin]; exact hx.1
      exact this
    refine mem_image.2 ⟨j, mem_Iio.2 ?_, hj⟩
    by_contra hij
    have := (s.orderEmbOfFin hs).monotone (not_lt.1 hij)
    omega
  have := card_le_card sub
  rwa [card_image_of_injective _ (s.orderEmbOfFin hs).injective, Fin.card_Iio] at this

/-- **No return to zero.**  A solution of the homogeneous system with unit head, supported on the
union inputs and killed by the common tests through `e`, forces positive excess through `e`. -/
theorem excess_pos (F G : Diagram) (a e : ℕ) (q : ℕ → HField) (h0 : q 0 = 1)
    (supp : ∀ j ≤ e, ¬(a + j ∈ boundaryY F ∨ a + j ∈ boundaryY G) → q j = 0)
    (test : ∀ m, 1 ≤ m → m ≤ e → a + m ∈ boundaryX F → a + m ∈ boundaryX G → heat q m = 0)
    (k : ℕ) (hk : k ≤ e) : (commonTests F G a k).card < (unionInputs F G a k).card := by
  have zeroY : 0 ∈ unionInputs F G a 0 := by
    refine mem_filter.2 ⟨mem_range.2 one_pos, ?_⟩
    by_contra h
    have := supp 0 (Nat.zero_le _) h
    rw [h0] at this
    exact one_ne_zero this
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_contra hcon
    push Not at hcon
    have k0 : k ≠ 0 := by
      rintro rfl
      have : commonTests F G a 0 = ∅ := filter_eq_empty_iff.2 fun i hi => by
        rw [mem_range] at hi; omega
      rw [this, card_empty] at hcon
      exact absurd (card_pos.2 ⟨0, zeroY⟩) (by omega)
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have prev := ih k' (by omega) (by omega)
    have stepX : (commonTests F G a k').card ≤ (commonTests F G a (k' + 1)).card :=
      card_le_card (filter_subset_filter _ (range_mono (by omega)))
    have stepX' : (commonTests F G a (k' + 1)).card ≤ (commonTests F G a k').card + 1 := by
      unfold commonTests
      rw [range_add_one (n := k' + 1), filter_insert]
      split_ifs
      · exact card_insert_le _ _
      · omega
    have stepY : (unionInputs F G a k').card ≤ (unionInputs F G a (k' + 1)).card :=
      card_le_card (filter_subset_filter _ (range_mono (by omega)))
    have bal : (unionInputs F G a (k' + 1)).card = (commonTests F G a (k' + 1)).card := by omega
    set sy := unionInputs F G a (k' + 1) with hsy
    set sx := commonTests F G a (k' + 1) with hsx
    set m := sx.card with hm
    have hsm : sy.card = m := bal
    set x : Fin m → ℕ := fun i => sx.orderEmbOfFin hm.symm i with hx
    set y : Fin m → ℕ := fun i => sy.orderEmbOfFin hsm i with hy
    have below : ∀ (s : Finset ℕ) (n : ℕ), n ≤ k' + 1 → ∀ (p : ℕ → Prop) [DecidablePred p],
        ((range (k' + 1 + 1)).filter p).filter (· ≤ n) = (range (n + 1)).filter p := by
      intro s n hn p _
      ext i
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨⟨-, h⟩, h'⟩; exact ⟨by omega, h⟩
      · rintro ⟨h, h'⟩; exact ⟨⟨by omega, h'⟩, by omega⟩
    have le : ∀ i, y i ≤ x i := by
      intro i
      by_contra hlt
      rw [not_le] at hlt
      have xm : x i ∈ sx := sx.orderEmbOfFin_mem hm.symm i
      have xk : x i ≤ k' + 1 := by
        have := (mem_filter.1 xm).1
        rw [mem_range] at this
        omega
      have c1 := card_filter_le_of hm.symm i (x i) le_rfl
      have c2 := card_filter_ge_of hsm i (x i) hlt
      have e1 : sx.filter (· ≤ x i) = commonTests F G a (x i) := below sx (x i) xk _
      have e2 : sy.filter (· ≤ x i) = unionInputs F G a (x i) := below sy (x i) xk _
      rw [e1] at c1
      rw [e2] at c2
      rcases lt_or_eq_of_le xk with h | h
      · have := ih (x i) h (by omega)
        omega
      · rw [h, ← hsx] at c1
        rw [h, ← hsy] at c2
        omega
    have det := jtDet_ne_zero (x := x) (y := y) (sx.orderEmbOfFin hm.symm).strictMono
      (sy.orderEmbOfFin hsm).strictMono le
    set M : Matrix (Fin m) (Fin m) HField :=
      (Matrix.of fun i j : Fin m => hh ((x i : ℤ) - y j)).map (algebraMap Lambda HField) with hM
    have Mdet : M.det ≠ 0 := by
      have := (algebraMap Lambda HField).map_det (Matrix.of fun i j : Fin m => hh ((x i : ℤ) - y j))
      rw [RingHom.mapMatrix_apply] at this
      rw [hM, ← this]
      exact (map_ne_zero_iff _ (IsFractionRing.injective Lambda HField)).mpr det
    have sys : M *ᵥ (fun j => q (y j)) = 0 := by
      funext i
      have xm : x i ∈ sx := sx.orderEmbOfFin_mem hm.symm i
      have xmem := mem_filter.1 xm
      rw [mem_range] at xmem
      have t := test (x i) xmem.2.1 (by omega) xmem.2.2.1 xmem.2.2.2
      have entry : ∀ j, M i j * q (y j) = if y j ≤ x i then hK (x i - y j) * q (y j) else 0 := by
        intro j
        simp only [hM, map_apply, of_apply]
        split_ifs with h
        · rw [hh, if_neg (by omega), hK, show ((x i : ℤ) - y j).toNat = x i - y j by omega]
        · rw [hh_of_neg (by omega), map_zero, zero_mul]
      change ∑ j, M i j * q (y j) = 0
      simp only [entry]
      have image : univ.image y = sy := image_orderEmbOfFin_univ sy hsm
      have inj : Set.InjOn y (univ : Finset (Fin m)) :=
        fun p _ p' _ h => (sy.orderEmbOfFin hsm).injective h
      have reindex : ∑ j, (if y j ≤ x i then hK (x i - y j) * q (y j) else 0)
          = ∑ z ∈ sy, if z ≤ x i then hK (x i - z) * q z else 0 := by
        rw [← image, sum_image inj]
      rw [reindex, ← sum_filter]
      unfold heat at t
      rw [← t]
      refine sum_subset (fun z hz => ?_) (fun z hz hz' => ?_)
      · rw [mem_filter] at hz
        exact mem_range.2 (by omega)
      · rw [mem_range] at hz
        have : ¬(a + z ∈ boundaryY F ∨ a + z ∈ boundaryY G) := fun h => by
          apply hz'
          exact mem_filter.2 ⟨mem_filter.2 ⟨mem_range.2 (by omega), h⟩, by omega⟩
        rw [supp z (by omega) this, mul_zero]
    have v := Matrix.eq_zero_of_mulVec_eq_zero Mdet sys
    have z0 : 0 ∈ sy := filter_subset_filter _ (range_mono (by omega)) zeroY
    obtain ⟨j, hj⟩ : ∃ j, sy.orderEmbOfFin hsm j = 0 := by
      have : 0 ∈ Set.range (sy.orderEmbOfFin hsm) := by rw [range_orderEmbOfFin]; exact z0
      exact this
    have := congrFun v j
    change q (sy.orderEmbOfFin hsm j) = 0 at this
    rw [hj, h0] at this
    exact one_ne_zero this

/-- **The union word.**  With excess one through `e`, the union of the two words from offset `a`,
capped by a fall, is a connected word of span `e + 1` which is stopped in the comparison. -/
theorem exists_union (F G : Diagram) (a e : ℕ) (q : ℕ → HField) (h0 : q 0 = 1)
    (supp : ∀ j ≤ e, ¬(a + j ∈ boundaryY F ∨ a + j ∈ boundaryY G) → q j = 0)
    (test : ∀ m, 1 ≤ m → m ≤ e → a + m ∈ boundaryX F → a + m ∈ boundaryX G → heat q m = 0)
    (proper : ∀ m, 1 ≤ m → m ≤ e → a + m ∈ boundaryX F → a + m ∈ boundaryX G →
      a + m ≠ span F ∧ a + m ≠ span G)
    (one : (unionInputs F G a e).card = (commonTests F G a e).card + 1) :
    ∃ W : Diagram, IsConnectedSkew W ∧ span W = e + 1 ∧ Stopped F G W a ∧
      (∀ k ≤ e, k ∈ boundaryY W ↔ a + k ∈ boundaryY F ∨ a + k ∈ boundaryY G) ∧
      (∀ k, 1 ≤ k → k ≤ e →
        (k ∈ boundaryX W ↔ a + k ∈ boundaryX F ∧ a + k ∈ boundaryX G)) := by
  set Y' : ℕ → ℤ := fun k =>
    if k = 0 then 1 else if k ≤ e then
      (if a + k ∈ boundaryY F ∨ a + k ∈ boundaryY G then 1 else 0) else 0 with hY
  set X' : ℕ → ℤ := fun k =>
    if k = 0 then 0 else if k ≤ e then
      (if a + k ∈ boundaryX F ∧ a + k ∈ boundaryX G then 1 else 0) else 1 with hX
  have pos := excess_pos F G a e q h0 supp test
  have zeroY : a + 0 ∈ boundaryY F ∨ a + 0 ∈ boundaryY G := by
    by_contra h
    have := supp 0 (Nat.zero_le _) h
    rw [h0] at this
    exact one_ne_zero this
  have height : ∀ k ≤ e, wordHeight X' Y' k
      = (unionInputs F G a k).card - (commonTests F G a k).card := by
    intro k hk
    have cY : ((unionInputs F G a k).card : ℤ) = ∑ i ∈ range (k + 1), Y' i := by
      unfold unionInputs
      rw [card_filter, Nat.cast_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      simp only [hY]
      by_cases h : i = 0
      · subst h; rw [if_pos zeroY, if_pos rfl, Nat.cast_one]
      · rw [if_neg h, if_pos (by omega : i ≤ e)]
        split_ifs <;> simp
    have cX : ((commonTests F G a k).card : ℤ) = ∑ i ∈ range (k + 1), X' i := by
      unfold commonTests
      rw [card_filter, Nat.cast_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      simp only [hX]
      by_cases h : i = 0
      · subst h; rw [if_neg (by omega), if_pos rfl, Nat.cast_zero]
      · rw [if_neg h, if_pos (by omega : i ≤ e)]
        have : 1 ≤ i := by omega
        simp only [this, true_and]
        split_ifs <;> simp
    rw [wordHeight, sum_sub_distrib, cY, cX]
  have word : ClosedWord (e + 1) X' Y' := by
    refine ⟨by omega, ?_, ?_, fun k h1 h2 => ?_, fun k hk => ?_, ?_⟩
    · simp [hX, hY]
    · simp [hX, hY]
    · simp only [hX, hY, if_neg (show k ≠ 0 by omega), if_pos (show k ≤ e by omega)]
      constructor <;> split_ifs <;> simp
    · rw [height k (by omega)]
      have := pos k (by omega)
      omega
    · rw [wordHeight_succ, height e le_rfl, one]
      simp [hX, hY]
  obtain ⟨W, hW, hs, hw, -⟩ := exists_connectedSkew_of_closedWord word
  have memY : ∀ k ≤ e, k ∈ boundaryY W ↔ a + k ∈ boundaryY F ∨ a + k ∈ boundaryY G := by
    intro k hk
    unfold boundaryY
    rw [mem_filter, mem_range, hs, (hw k (by omega)).2]
    simp only [hY]
    by_cases h : k = 0
    · subst h
      simp only [if_true, and_true]
      exact ⟨fun _ => zeroY, fun _ => by omega⟩
    rw [if_neg h, if_pos hk]
    split_ifs with c
    · exact ⟨fun _ => c, fun _ => ⟨by omega, rfl⟩⟩
    · exact ⟨fun h => absurd h.2 (by norm_num), fun h => absurd h c⟩
  have memX : ∀ k, 1 ≤ k → k ≤ e →
      (k ∈ boundaryX W ↔ a + k ∈ boundaryX F ∧ a + k ∈ boundaryX G) := by
    intro k k1 ke
    unfold boundaryX
    rw [mem_filter, mem_range, hs, (hw k (by omega)).1]
    simp only [hX, if_neg (show k ≠ 0 by omega), if_pos ke]
    split_ifs with c
    · exact ⟨fun _ => c, fun _ => ⟨by omega, rfl⟩⟩
    · exact ⟨fun h => absurd h.2 (by norm_num), fun h => absurd h c⟩
  refine ⟨W, hW, hs, ⟨fun k hk hne => ?_, fun k hk h => ?_⟩, memY, memX⟩
  · unfold boundaryX at hk
    rw [mem_filter, mem_range, hs] at hk
    have ke : k ≤ e := by omega
    have h1 := hk.2
    rw [(hw k (by omega)).1] at h1
    simp only [hX, if_pos ke] at h1
    split_ifs at h1 with c0 c
    · exact absurd h1 (by norm_num)
    · have := proper k (by omega) ke c.1 c.2
      exact ⟨⟨c.1, this.1⟩, c.2, this.2⟩
    · exact absurd h1 (by norm_num)
  · rw [hs] at hk
    exact (memY k (by omega)).2 h

/-- **`lem:stopped-power` with the union constructed.**  The stop is at relative position `e`,
with `s ≤ e < D + w`, the common tests through it proper for both words, and the union of excess
one there.
Then the union with the same continuation, capped by a fall, is a connected word `W` whose input
is `T U_F` through `s`. -/
theorem stopped_power_union {F G : Diagram} (hF : IsConnectedSkew F) (hG : IsConnectedSkew G)
    (D a w s e : ℕ) (ℓ : ℕ+) (hℓ : (ℓ : ℕ) = a + w) (B : HField)
    (T : PowerSeries HField) (hB : B ≠ 0) (hT : coeff 0 T = 1) (hsD : s < D)
    (lag : ∀ k < D, uA hG k = uA hF k)
    (cut : ∀ k < a, coeff k (qS hF ℓ) = 0)
    (low : ∀ k < a, coeff k (qS hG ℓ - qS hF ℓ) = 0)
    (series : ∀ i ≤ s, coeff (a + i) (qS hG ℓ - qS hF ℓ) = B * coeff i T)
    (hse : s ≤ e) (heD : e < D + w)
    (proper : ∀ m, 1 ≤ m → m ≤ e → a + m ∈ boundaryX F → a + m ∈ boundaryX G →
      a + m ≠ span F ∧ a + m ≠ span G)
    (one : (unionInputs F G a e).card = (commonTests F G a e).card + 1) :
    ∃ (W : Diagram) (hW : IsConnectedSkew W), span W = e + 1 ∧ Stopped F G W a ∧
      (∀ k ≤ e, k ∈ boundaryY W ↔ a + k ∈ boundaryY F ∨ a + k ∈ boundaryY G) ∧
      (∀ k, 1 ≤ k → k ≤ e →
        (k ∈ boundaryX W ↔ a + k ∈ boundaryX F ∧ a + k ∈ boundaryX G)) ∧
      ∀ k ≤ s, uA hW k = coeff k (T * uS hF) := by
  obtain ⟨q, h0, -, supp, test⟩ :=
    deriv_solution hF hG D a w s ℓ hℓ B T hB hT hsD lag cut low series
  obtain ⟨W, hW, hs, stop, memY, memX⟩ := exists_union F G a e q h0
    (fun j _ h => by rw [not_or] at h; exact supp j h.1 h.2)
    (fun m _ hm h1 h2 => test m (by omega) h1 (proper m ‹1 ≤ m› hm h1 h2).1 h2 (proper m ‹1 ≤ m› hm h1 h2).2)
    proper one
  exact ⟨W, hW, hs, stop, memY, memX, fun k hk =>
    stopped_power hF hG hW D a w s ℓ hℓ B T hB hT hsD lag cut low series stop (by omega)
      (by omega) k hk⟩

end SkewExistenceAyb.Layers
