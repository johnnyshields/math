/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.SortForm.Classes

/-!
# Undoing a sort by repartition

`subsec:reverse-sort`: "Undo the sort.  The static masks return as whole constant classes.  The two
parts of the selected donor are transported separately by `b`, by `eq:donor` and subtraction.  The
signals are independent after repartition since no occupied entry is copied."

* `ratio_of_repartition`: data obtained from the signals of `D` by rearranging its positions are
  independent data of `A`; if the aligned ratio `S` of `D → E` carries them into the support of
  `B`, then the ratio of `A → B` vanishes exactly where `S` does.
* `unsort_of_sortOp`: for the sorts of two slots, `S` carries the repartitioned data into the
  support of `B` as soon as `M_S D_{wA} - D_{wB} M_S` kills the donor series of every class.
-/

namespace SkewExistenceAyb.PhaseCoords.SortForm

open PowerSeries Finset MvPolynomial SkewGluing SkewRestorationClock.Words
open SkewRestorationClock.Domino SkewExistenceAyb.Grids SkewExistenceAyb.Induction
open private specialize_input injective_of_ports num from SkewExistenceAyb.Induction.Quotient

/-- **The repartition.**  `πA`, `πB` are involutions of the positions of each label up to `N`,
fixing both ends, which carry the support of `A`, `B` to that of `D`, `E`.  If `S`, with head one,
carries the rearranged signals of `D` into the support of `B`, then the ratio of `A → B` and `S`
have the same zeros. -/
theorem ratio_of_repartition {A B D : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (hD : IsConnectedSkew D) (co : cellSchur A = cellSchur B) {N : ℕ}
    (sA : span A = N) (sD : span D = N) (S : HField⟦X⟧) (S0 : constantCoeff S = 1)
    (πA : Label → ℕ → ℕ) (le : ∀ l, ∀ k ≤ N, πA l k ≤ N) (inv : ∀ l, ∀ k ≤ N, πA l (πA l k) = k)
    (zero : ∀ l, πA l 0 = 0) (top : ∀ l, πA l N = N)
    (bitA : ∀ l, ∀ k ≤ N, bit A l k = bit D l (πA l k))
    (carry : ∀ l, ∀ k ≤ N, bit B l k = 0 →
      coeff k (S * mk fun j => if j < N then signal hD l (πA l j) else 0) = 0) :
    ∀ j ≤ N, coeff j (ratio hA hB) = 0 ↔ coeff j S = 0 := by
  classical
  have sB : span B = N := (coequal_invariants hA hB co).1.symm.trans sA
  have N0 : 0 < N := sA ▸ (closedWord_wordX_wordY hA).pos
  have lt : ∀ l, ∀ k < N, πA l k < N := by
    intro l k hk
    refine lt_of_le_of_ne (le l k hk.le) fun c => ?_
    have := congrArg (πA l) c
    rw [inv l k hk.le, top] at this
    omega
  set a : Label → ℕ → HField := fun l j => if j < N then signal hD l (πA l j) else 0 with ha
  have head : ∀ l, a l 0 = 1 := fun l => by
    simp only [ha, ite_eq_left N0, zero]
    exact signal_zero hD l
  have atop : ∀ l k, N ≤ k → a l k = 0 := fun l k hk => by
    simp only [ha, ite_eq_right (show ¬k < N by omega)]
  have sup : ∀ l, ∀ j < span A, bit A l j = 0 → a l j = 0 := by
    intro l j hj h
    rw [sA] at hj
    simp only [ha, ite_eq_left hj]
    exact signal_eq_zero_of_bit hD (sD.symm ▸ lt l j hj) (bitA l j hj.le ▸ h)
  -- the data are a rearrangement of the native coordinates of `D`
  have ind : AlgebraicIndependent ℚ
      (Sum.elim (fun j : inPos A => a .Y j.1) (fun j : outPos A => a .X j.1)) := by
    have mi : ∀ j : inPos A, πA .Y j.1 ∈ inPos D ∧ j.1 < N := by
      rintro ⟨j, hj⟩
      obtain ⟨j0, hj⟩ := mem_erase.1 hj
      obtain ⟨h1, h2⟩ := mem_filter.1 hj
      have jN : j < N := by
        refine lt_of_le_of_ne (by have := mem_range.1 h1; omega) fun c => ?_
        rw [c, ← sA, wordY_span hA] at h2
        exact zero_ne_one h2
      have pj := lt .Y j jN
      have p0 : πA .Y j ≠ 0 := fun c => by
        have := congrArg (πA .Y) c
        rw [inv .Y j jN.le, zero] at this
        exact j0 this
      have b : bit D .Y (πA .Y j) = 1 := by
        rw [← bitA .Y j jN.le]
        exact h2
      exact ⟨mem_erase.2 ⟨p0, mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_lt (sD.symm ▸ pj)), b⟩⟩,
        jN⟩
    have mo : ∀ j : outPos A, πA .X j.1 ∈ outPos D ∧ j.1 < N := by
      rintro ⟨j, hj⟩
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hj
      rw [mem_Ioo, sA] at h1
      have pj := lt .X j h1.2
      have p0 : πA .X j ≠ 0 := fun c => by
        have := congrArg (πA .X) c
        rw [inv .X j h1.2.le, zero] at this
        omega
      have bA : bit A .X j = 1 := by
        have w : wordX A j ≠ 1 := fun c => h2 (mem_filter.2 ⟨mem_range.2 (by omega), c⟩)
        have b := bit_binary hA .X (k := j) (by omega)
        simp only [bit, SkewRestorationClock.Words.support] at b ⊢
        omega
      have b : bit D .X (πA .X j) = 1 := by rw [← bitA .X j h1.2.le, bA]
      refine ⟨mem_sdiff.2 ⟨mem_Ioo.2 ⟨Nat.pos_of_ne_zero p0, by rw [sD]; exact pj⟩, fun m => ?_⟩,
        h1.2⟩
      have := (mem_filter.1 m).2
      change 1 - wordX D (πA .X j) = 1 at b
      rw [this, sub_self] at b
      exact zero_ne_one b
    set e : inPos A ⊕ outPos A → inPos D ⊕ outPos D :=
      Sum.map (fun j => ⟨πA .Y j.1, (mi j).1⟩) (fun j => ⟨πA .X j.1, (mo j).1⟩) with he
    have einj : Function.Injective e := by
      refine Function.Injective.sumMap (fun x y h => Subtype.ext ?_) fun x y h => Subtype.ext ?_
      · have := congrArg (πA .Y) (Subtype.ext_iff.1 h)
        rwa [inv .Y _ (mi x).2.le, inv .Y _ (mi y).2.le] at this
      · have := congrArg (πA .X) (Subtype.ext_iff.1 h)
        rwa [inv .X _ (mo x).2.le, inv .X _ (mo y).2.le] at this
    have eq : Sum.elim (fun j : inPos A => a .Y j.1) (fun j : outPos A => a .X j.1)
        = coords hD ∘ e := by
      funext j
      rcases j with j | j
      · simp only [Sum.elim_inl, Function.comp_apply, he, Sum.map_inl, coords, ha,
          ite_eq_left (mi j).2]
        rfl
      · simp only [Sum.elim_inr, Function.comp_apply, he, Sum.map_inr, coords, ha,
          ite_eq_left (mo j).2]
        rfl
    rw [eq]
    exact (coords_algebraicIndependent hD).comp e einj
  obtain ⟨R, R0, zeros, carryR⟩ := exists_specialized_ratio hA hB co a head
    (fun l k hk => atop l k (sA ▸ hk)) sup ind
  -- the specialized proper system of `B` has one solution
  set U : HField⟦X⟧ := mk (a .Y) with hU
  have U0 : constantCoeff U = 1 := by rw [hU, constantCoeff_mk, head]
  have hUi : U⁻¹ * U = 1 := PowerSeries.inv_mul_cancel _ (U0 ▸ one_ne_zero)
  set H := mk (a .X) * U⁻¹ with hH
  set h : ℕ → HField := fun k => coeff k H with hh
  have Hmk : mk h = H := PowerSeries.ext fun k => by rw [coeff_mk]
  have HU : H * U = mk (a .X) := by rw [hH, mul_assoc, hUi, mul_one]
  have h0 : h 0 = 1 := by
    have := congrArg (coeff 0) HU
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, U0, mul_one, coeff_mk, head] at this
    change coeff 0 H = 1
    rw [coeff_zero_eq_constantCoeff_apply]
    exact this
  set φ : Lambda →+* HField := (aeval fun k : ℕ+ => h k).toRingHom with hφ
  have φh : ∀ k, φ (hPos k) = h k := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [hPos_zero, map_one, h0]
    · rw [hPos, dite_eq_left hk]
      exact aeval_X _ _
  obtain ⟨T⟩ := nonempty_seats hB
  have δ : φ T.properDet ≠ 0 := by
    have mem : T.properDet ∈ supported ℚ (lettersBelow (span A)) := by
      rw [sA, ← sB]
      exact T.properDet_mem
    exact injective_of_ports hA (u := a .Y) (v := a .X) (head .Y) (head .X)
      (fun k hk hn => by
        refine sup .Y k hk ?_
        rcases bit_binary hA .Y (k := k) (by omega) with x | x
        · exact x
        exact absurd (mem_filter.2 ⟨mem_range.2 (by omega), by
          simpa [bit, SkewRestorationClock.Words.support] using x⟩) hn)
      (fun k hk hm => by
        refine sup .X k hk ?_
        have := (mem_filter.1 hm).2
        simp only [bit, SkewRestorationClock.Words.support]
        omega) ind h (Hmk.symm ▸ HU) mem T.properDet_ne_zero
  have solve : ∀ Z : HField⟦X⟧, constantCoeff Z = 1 →
      (∀ l, ∀ k ≤ N, bit B l k = 0 → coeff k (Z * mk (a l)) = 0) →
      ∀ k < N, coeff k (Z * U) = φ (num T k) / φ T.properDet := by
    intro Z Z0 hc k hk
    set u : ℕ → HField := fun k => if k < N then coeff k (Z * U) else 0 with hu
    have key := specialize_input T φ δ (u := u) (fun j hj => by
      by_cases jN : j < N
      swap
      · simp only [hu, ite_eq_right jN]
      simp only [hu, ite_eq_left jN]
      refine hc .Y j jN.le ?_
      rcases bit_binary hB .Y (k := j) (by omega) with x | x
      · exact x
      exact absurd (mem_filter.2 ⟨mem_range.2 (by omega), by
        simpa [bit, SkewRestorationClock.Words.support] using x⟩) hj) (by
      simp only [hu, ite_eq_left N0]
      rw [coeff_zero_eq_constantCoeff_apply, map_mul, Z0, U0, mul_one]) (fun j hj hjN => by
      have jN : j < N := by
        have := mem_range.1 (mem_filter.1 hj).1
        omega
      have b : bit B .X j = 0 := by
        have := (mem_filter.1 hj).2
        simp only [bit, SkewRestorationClock.Words.support]
        omega
      have e : ∑ m ∈ range (j + 1), φ (hPos (j - m)) * u m = coeff j (Z * mk (a .X)) := by
        have e1 : coeff j (H * (Z * U)) = coeff j (Z * mk (a .X)) := by
          rw [mul_left_comm, HU]
        rw [← e1, mul_comm H, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine sum_congr rfl fun m hm => ?_
        rw [mem_range] at hm
        rw [φh, mul_comm]
        simp only [hu, ite_eq_left (show m < N by omega)]
        rfl
      rw [e]
      exact hc .X j jN.le b) k
    simpa only [hu, ite_eq_left hk] using key
  have eqR := solve R R0 fun l k hk b => carryR l k (sA.symm ▸ hk) b
  have eqS := solve S S0 carry
  -- `R` and `S` agree through `N`
  have agree : (X : HField⟦X⟧) ^ (N + 1) ∣ (R - S) * U := by
    rw [X_pow_dvd_iff]
    intro k hk
    rw [sub_mul, map_sub, sub_eq_zero]
    rcases (show k < N ∨ k = N by omega) with hk | rfl
    · rw [eqR k hk, eqS k hk]
    have b : bit B .Y k = 0 := by
      rw [← sB]
      exact bit_span hB .Y
    rw [hU, carryR .Y k (sA.symm ▸ le_rfl) b, carry .Y k le_rfl b]
  have d := agree.mul_right U⁻¹
  rw [mul_assoc, mul_comm U, hUi, mul_one, X_pow_dvd_iff] at d
  intro j hj
  have e := d j (by omega)
  rw [map_sub, sub_eq_zero] at e
  rw [← e]
  exact (zeros j (sA.symm ▸ hj)).symm

end SkewExistenceAyb.PhaseCoords.SortForm
