/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.Rank
import SkewExistenceAyb.Forces.HeadSolves

/-!
# The data of `lem:head-rank` for the two top comparisons

`A = U` is an initial mask with its unit `u`.  Against `B = I`, a free head, the data need only
balance.  Against `B = L = (U')^*`, the turn of an initial mask with unit `v`, the deleted column
is paired with the reversal of `v`.

* `initial_square`: the weak square of an initial mask.
* `free_head_data`, `terminal_head_data`: `HeadRankData` for the two comparisons.
* `contains_of_visible`: `(U')^* ⊂ U` from agreement of the visible entries.
* `gain_of_column_differences`: for a free head of a word, at most one gain when the column
  differences vanish off one column.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
open PowerSeries (coeff)

variable {n : ℕ}

/-- **The weak square of an initial mask**: without the input `0` it is a balanced weak mask. -/
theorem initial_square {S P : Finset (Fin (n + 1))} (total : S.card = P.card + 1)
    {u : PowerSeries HField} (u0 : coeff 0 u = 1) (mem : vec n u ∈ homog S P) :
    ∃ W : WeakMask n, W.S = S.erase 0 ∧ W.P = P ∧ (0 : Fin (n + 1)) ∈ S := by
  have head : vec n u 0 = 1 := by
    change coeff (0 : Fin (n + 1)).val u = 1
    rwa [Fin.val_zero]
  have v0 : vec n u 0 ≠ 0 := by rw [head]; exact one_ne_zero
  have pos := head_forces_excess mem v0
  have h0 : (0 : Fin (n + 1)) ∈ S := by_contra fun c => v0 ((mem_homog.1 mem).1 0 c)
  refine ⟨⟨S.erase 0, P, by rw [card_erase_of_mem h0, total, Nat.add_sub_cancel], fun k => ?_⟩,
    rfl, rfl, h0⟩
  have m : (0 : Fin (n + 1)) ∈ S.filter (· ≤ k) := mem_filter.2 ⟨h0, Fin.zero_le _⟩
  rw [filter_erase, card_erase_of_mem m]
  have := pos k
  omega

private theorem unit_inv_diag {u : PowerSeries HField} (u0 : coeff 0 u = 1)
    (i : Fin (n + 1)) : toep n u⁻¹ i i ≠ 0 := by
  rw [toep, of_apply, ite_eq_left le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, u0, _root_.inv_one]
  exact one_ne_zero

private theorem toep_lower (f : PowerSeries HField) (i j : Fin (n + 1)) (h : i < j) :
    toep n f i j = 0 := by
  rw [toep, of_apply, ite_eq_right (not_le.2 h)]

/-- The input condition of `HeadRankData` for the initial mask: `M_{1/u} u = e_0`. -/
private theorem input_condition {S P : Finset (Fin (n + 1))} {u : PowerSeries HField}
    (u0 : coeff 0 u = 1) (mem : vec n u ∈ homog S P) :
    ∃ x : Fin (n + 1) → HField, (∀ y, y ∉ S → x y = 0) ∧
      (∀ p ∈ P, (heatSquare n *ᵥ x) p = 0) ∧ (∀ z ∈ ({0} : Finset (Fin (n + 1))), x z ≠ 0) ∧
      ∀ y, y ∉ ({0} : Finset (Fin (n + 1))) → (toep n u⁻¹ *ᵥ x) y = 0 := by
  refine ⟨vec n u, (mem_homog.1 mem).1, (mem_homog.1 mem).2, fun z hz => ?_, fun y hy => ?_⟩
  · rw [mem_singleton.1 hz]
    change coeff (0 : Fin (n + 1)).val u ≠ 0
    rw [Fin.val_zero, u0]
    exact one_ne_zero
  · have uc : PowerSeries.constantCoeff u ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, u0]
      exact one_ne_zero
    rw [toep_mulVec_vec, PowerSeries.inv_mul_cancel _ uc, vec, PowerSeries.coeff_one,
      ite_eq_right]
    exact fun c => hy (mem_singleton.2 (Fin.ext c))

/-- **`lem:head-rank`, `U → I`**: the data for an initial mask against a balanced free head. -/
theorem free_head_data {S P : Finset (Fin (n + 1))} (total : S.card = P.card + 1)
    {u : PowerSeries HField} (u0 : coeff 0 u = 1) (mem : vec n u ∈ homog S P)
    (I : WeakMask n) (W : WeakMask n) (WS : W.S = S.erase 0) (WP : W.P = P)
    (h0 : (0 : Fin (n + 1)) ∈ S) {E : Matrix (Fin (n + 1)) (Fin (n + 1)) HField}
    (hE : ∀ i j, i < j → E i j = 0) (hE' : ∀ i, E i i ≠ 0) :
    HeadRankData (heatSquare n) (toep n u⁻¹) E W.inverse I.inverse S P I.S I.P {0} ∅ 0 where
  hT := heatSquare_lower
  hD := toep_lower _
  hD' := unit_inv_diag u0
  hE := hE
  hE' := hE'
  squareA := by
    have h := W.isPaddedInverse
    rwa [WS, WP, ← sdiff_singleton_eq_erase] at h
  squareB := by
    rw [sdiff_empty]
    exact I.isPaddedInverse
  head z hz := by
    rw [mem_singleton.1 hz]
    exact ⟨rfl, h0⟩
  balA := by rw [card_singleton, total]
  term z hz := absurd hz (notMem_empty z)
  balB h := absurd h.symm (singleton_ne_empty _)
  input _ := input_condition u0 mem
  unit h := absurd h.symm (singleton_ne_empty _)

/-- **`lem:head-rank`, `U → L = (U')^*`.** -/
theorem terminal_head_data {S P S' P' : Finset (Fin (n + 1))} (total : S.card = P.card + 1)
    {u v : PowerSeries HField} (u0 : coeff 0 u = 1) (mem : vec n u ∈ homog S P)
    (v0 : coeff 0 v = 1) (mem' : vec n v ∈ homog S' P')
    (W W' : WeakMask n) (WS : W.S = S.erase 0) (WP : W.P = P) (h0 : (0 : Fin (n + 1)) ∈ S)
    (WS' : W'.S = S'.erase 0) (WP' : W'.P = P') (h0' : (0 : Fin (n + 1)) ∈ S') :
    HeadRankData (heatSquare n) (toep n u⁻¹) (toep n v⁻¹) W.inverse W'.turn.inverse S P
      (turnSet P') (turnSet S') {0} {Fin.last n} (Fin.last n) := by
  have lastS : Fin.last n ∈ turnSet S' := by
    rw [mem_turnSet, Fin.rev_last]
    exact h0'
  have turnErase : turnSet S' \ {Fin.last n} = turnSet (S'.erase 0) := by
    ext x
    rw [mem_sdiff, mem_singleton, mem_turnSet, mem_turnSet, mem_erase, and_comm]
    refine and_congr_left fun _ => ?_
    rw [Ne, Fin.rev_eq_iff, Fin.rev_zero]
  have vc : PowerSeries.constantCoeff v ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, v0]
    exact one_ne_zero
  set w : Fin (n + 1) → HField := fun x => coeff x.rev.val v with hw
  have rv : ∀ x : Fin (n + 1), x.rev.val = n - x.val := fun x => by
    rw [Fin.val_rev]
    omega
  -- the reversal of `v` pairs through a lower Toeplitz matrix
  have pair : ∀ (f : PowerSeries HField) (s : Fin (n + 1)),
      (w ᵥ* toep n f) s = coeff s.rev.val (f * v) := by
    intro f s
    have h : (toep n f *ᵥ vec n v) s.rev = coeff s.rev.val (f * v) := by
      rw [toep_mulVec_vec]
      rfl
    rw [← h]
    change ∑ x, w x * toep n f x s = ∑ y, toep n f s.rev y * vec n v y
    rw [← Equiv.sum_comp Fin.revPerm fun y => toep n f s.rev y * vec n v y]
    refine sum_congr rfl fun x _ => ?_
    have anti : toep n f x s = toep n f s.rev x.rev := by
      simp only [toep, of_apply, Fin.rev_le_rev]
      refine if_congr Iff.rfl (congrArg (fun k => coeff k f) ?_) rfl
      have := x.isLt
      have := s.isLt
      rw [rv, rv]
      omega
    rw [anti, mul_comm]
    rfl
  exact
    { hT := heatSquare_lower
      hD := toep_lower _
      hD' := unit_inv_diag u0
      hE := toep_lower _
      hE' := unit_inv_diag v0
      squareA := by
        have h := W.isPaddedInverse
        rwa [WS, WP, ← sdiff_singleton_eq_erase] at h
      squareB := by
        have h := W'.turn.isPaddedInverse
        change IsPaddedInverse (heatSquare n) (turnSet W'.P) (turnSet W'.S) W'.turn.inverse at h
        rwa [WS', WP', ← turnErase] at h
      head := fun z hz => by
        rw [mem_singleton.1 hz]
        exact ⟨rfl, h0⟩
      balA := by rw [card_singleton, total]
      term := fun z hz => ⟨mem_singleton.1 hz, lastS⟩
      balB := fun _ => by
        rw [filter_true_of_mem fun x _ => Fin.le_last x,
          filter_true_of_mem fun x _ => Fin.le_last x, turnErase, card_turnSet, card_turnSet,
          ← WP', ← WS']
        exact W'.card_eq.symm
      input := fun _ => input_condition u0 mem
      unit := fun _ => by
        refine ⟨w, fun x hx => ?_, ?_, fun s hs => ?_, fun y hy => ?_⟩
        · exact (mem_homog.1 mem').1 _ fun c => hx (mem_turnSet.2 c)
        · change coeff (Fin.last n).rev.val v ≠ 0
          rw [Fin.rev_last, Fin.val_zero, v0]
          exact one_ne_zero
        · rw [heatSquare_eq_toep, pair]
          have t := (mem_homog.1 mem').2 _ (mem_turnSet.1 hs)
          rwa [heatSquare_eq_toep, toep_mulVec_vec] at t
        · rw [pair, PowerSeries.inv_mul_cancel _ vc, PowerSeries.coeff_one, ite_eq_right]
          intro c
          exact hy (Fin.rev_injective (Fin.ext (by rw [Fin.rev_last]; exact c))) }

/-- **`(U')^* ⊂ U`.**  If the visible retained entries of the `U` and `L = (U')^*` squares, with
their common multipliers, agree, then `L` is contained in `U`. -/
theorem contains_of_visible {S P S' P' : Finset (Fin (n + 1))} (total : S.card = P.card + 1)
    (total' : S'.card = P'.card + 1) {u v : PowerSeries HField} (u0 : coeff 0 u = 1)
    (mem : vec n u ∈ homog S P) (v0 : coeff 0 v = 1) (mem' : vec n v ∈ homog S' P') :
    ∃ W W' : WeakMask n, W.S = S.erase 0 ∧ W.P = P ∧ W'.S = S'.erase 0 ∧ W'.P = P' ∧
      ((∀ i j : Fin (n + 1), i ≤ j → i ≠ 0 → j ≠ Fin.last n →
          (toep n u⁻¹ * W'.turn.inverse * toep n v⁻¹) i j
            = (toep n u⁻¹ * W.inverse * toep n v⁻¹) i j) →
        Contains (turnSet P') (turnSet S') S P) := by
  obtain ⟨W, WS, WP, h0⟩ := initial_square total u0 mem
  obtain ⟨W', WS', WP', h0'⟩ := initial_square total' v0 mem'
  refine ⟨W, W', WS, WP, WS', WP', fun agree => ?_⟩
  refine contains_of_agree (terminal_head_data total u0 mem v0 mem' W W' WS WP h0 WS' WP' h0')
    fun i j ij hi hj => ?_
  rw [Matrix.sub_apply, agree i j ij (by simpa using hi) (by simpa using hj), sub_self]

/-- Two padded inverses of one square are equal. -/
theorem paddedInverse_unique {m : ℕ} {K : Type*} [Field K] {T L L' : Matrix (Fin m) (Fin m) K}
    {S P : Finset (Fin m)} (h : IsPaddedInverse T S P L) (h' : IsPaddedInverse T S P L') :
    L = L' := by
  ext x y
  by_cases hy : y ∈ P
  swap
  · rw [show L x y = 0 from by_contra fun c => hy (h.support _ _ c).2,
      show L' x y = 0 from by_contra fun c => hy (h'.support _ _ c).2]
  have z : (fun x => L x y - L' x y) = 0 := by
    refine eq_zero_of_paddedInverse h _ (fun s hs => ?_) (fun p hp => ?_)
    · rw [show L s y = 0 from by_contra fun c => hs (h.support _ _ c).1,
        show L' s y = 0 from by_contra fun c => hs (h'.support _ _ c).1, sub_zero]
    · have a : ∑ s, T p s * L s y = if p = y then 1 else 0 := h.right p hp y hy
      have b : ∑ s, T p s * L' s y = if p = y then 1 else 0 := h'.right p hp y hy
      change ∑ s, T p s * (L s y - L' s y) = 0
      simp only [mul_sub, sum_sub_distrib]
      rw [a, b, sub_self]
  exact sub_eq_zero.1 (congrFun z x)

/-- **The gain bound of a free head of a word.**  `c_y` are read on the window `[0, n]`: if the
visible column differences `[C]_{G+i,G+j} - [C]_{i,j}`, `0 < i ≤ j`, vanish off the column
`col`, the free head has at most one gain over the initial mask. -/
theorem gain_of_column_differences {A : Diagram} {N G : ℕ} (hA : IsConnectedSkew A)
    (hN : span A = N) (G0 : 0 < G) (cut₀ : IsCut A (G - 1)) (cut₁ : IsCut A (G + n))
    (h : G + n < N) (cut : IsCut A n) (col : Fin (n + 1))
    (column : ∀ i j : Fin (n + 1), i ≤ j → i ≠ 0 → j ≠ col →
      kernelEntry hA hN (G + i.val) (G + j.val) = kernelEntry hA hN i.val j.val) :
    (gapS A G n \ gapS A 0 n).card + (gapP A 0 n \ gapP A G n).card ≤ 1 := by
  have u0 : coeff 0 (uS hA) = 1 := by
    rw [uS, PowerSeries.coeff_mk, uA_zero]
  have v0 : coeff 0 (uS (isConnectedSkew_rotate hA)) = 1 := by
    rw [uS, PowerSeries.coeff_mk, uA_zero]
  have nN : n < span A := cut.1
  have mem : vec n (uS hA) ∈ homog (gapS A 0 n) (gapP A 0 n) := by
    refine (vec_mem_homog_iff _ _ _).2 ⟨fun x hx => ?_, fun p hp => ?_⟩
    · rw [uS, PowerSeries.coeff_mk]
      refine (isInput_uA hA).support _ fun c => hx (mem_filter.2 ⟨mem_univ _, ?_⟩)
      rwa [zero_add]
    · rw [coeff_hS_mul_uS]
      have q := (mem_filter.1 hp).2
      rw [zero_add] at q
      refine vA_test hA q ?_
      have := p.isLt
      omega
  have total : (gapS A 0 n).card = (gapP A 0 n).card + 1 := by
    have e := heightB_eq_card hA nN.le
    rw [cut.2] at e
    have count : ∀ T : Finset ℕ, (univ.filter fun x : Fin (n + 1) => 0 + x.val ∈ T).card
        = (T.filter (· ≤ n)).card := by
      intro T
      refine card_bij (fun x _ => x.val) (fun x hx => ?_) (fun a _ b _ q => Fin.ext q)
        fun y hy => ?_
      · have := x.isLt
        have q := (mem_filter.1 hx).2
        rw [zero_add] at q
        exact mem_filter.2 ⟨q, by omega⟩
      · obtain ⟨yT, yn⟩ := mem_filter.1 hy
        exact ⟨⟨y, by omega⟩, mem_filter.2 ⟨mem_univ _, by rwa [zero_add]⟩, rfl⟩
    unfold gapS gapP
    rw [count, count]
    omega
  obtain ⟨W, WS, WP, h0⟩ := initial_square total u0 mem
  set I := gapMask hA G0 cut₀ cut₁ with hI
  have data := free_head_data total u0 mem I W WS WP h0
    (E := toep n (uS (isConnectedSkew_rotate hA))⁻¹) (toep_lower _) (unit_inv_diag v0)
  refine gain_le_one_of_column data col fun i j ij hi _ hj => ?_
  have i0 : i ≠ 0 := by simpa using hi
  -- the two columns of the word
  obtain ⟨L, block, entry⟩ := initial_entry hA hN cut (by omega) j
  have same : L = W.inverse := by
    refine paddedInverse_unique block ?_
    have q := W.isPaddedInverse
    rw [WS, WP] at q
    have e : initialS A n = (gapS A 0 n).erase 0 := by
      ext x
      rw [mem_erase]
      change x ∈ univ.filter _ ↔ x ≠ 0 ∧ x ∈ univ.filter _
      rw [mem_filter, mem_filter, zero_add]
      have : x.val ≠ 0 ↔ x ≠ 0 := by
        rw [Ne, Ne, Fin.ext_iff, Fin.val_zero]
      tauto
    rwa [e]
  have head := head_entry hA hN G0 cut₀ cut₁ h j i
  have init := entry i
  rw [column i j ij i0 hj, init, same] at head
  have col_ : ∀ M : Matrix (Fin (n + 1)) (Fin (n + 1)) HField,
      (toep n (uS hA)⁻¹ *ᵥ -(M *ᵥ columnForcing hA n j)) i
        = -(toep n (uS hA)⁻¹ * M * toep n (uS (isConnectedSkew_rotate hA))⁻¹) i j := by
    intro M
    rw [mulVec_neg, Pi.neg_apply, mulVec_mulVec]
    rfl
  rw [col_, col_, neg_inj] at head
  rw [Matrix.sub_apply, ← head, sub_self]

end SkewExistenceAyb.Forces
