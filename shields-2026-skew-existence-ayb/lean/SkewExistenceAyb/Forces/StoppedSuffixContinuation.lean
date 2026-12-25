/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: lean/SkewExistenceAyb/Boundary/Letters.lean (closed-prefix realization)
-- TODO-COPIED: lean/SkewExistenceAyb/Forces/StoppedSuffixUnequal.lean (post-row restriction)
-- TODO-COPIED: lean/SkewExistenceAyb/Forces/StoppedSuffixCurrent.lean (rank and derivative steps)
import SkewExistenceAyb.Forces.StoppedSuffixCurrent

/-!
# Vacant continuation after an actual cut

Continue the actual short word through a prescribed farther relative length by
vacant steps at height one, then close it. This constructs a separate connected
word, not a later cut of the original diagram.
-/
namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.History SkewExistenceAyb.LagMarker
open PowerSeries (coeff)

/-- A real connected continuation agrees with the original through its cut,
then has only vacant letters through `q`; its closing is at `q + 1`. -/
theorem exists_vacant_continuation {A : Diagram} (hA : IsConnectedSkew A)
    {c q : ℕ} (cut : IsCut A c) (cq : c ≤ q) :
    ∃ (E : Diagram) (hE : IsConnectedSkew E), span E = q + 1 ∧
      (∀ k ≤ c, wordX E k = wordX A k ∧ wordY E k = wordY A k) ∧
      (∀ k, c < k → k ≤ q → wordX E k = 0 ∧ wordY E k = 0) ∧
      (∀ k, c ≤ k → k ≤ q → IsCut E k) ∧
      (∀ i ≤ c, uA hE i = uA hA i) := by
  have cw := closedWord_wordX_wordY hA
  set X : ℕ → ℤ := fun k => if k ≤ c then wordX A k else if k = q + 1 then 1 else 0 with hX
  set Y : ℕ → ℤ := fun k => if k ≤ c then wordY A k else 0 with hY
  have low : ∀ k ≤ c, X k = wordX A k ∧ Y k = wordY A k := by
    intro k hk
    simp [hX, hY, hk]
  have vac : ∀ k, c < k → k ≤ q → X k = 0 ∧ Y k = 0 := by
    intro k hk hq
    simp [hX, hY, show ¬ k ≤ c by omega, show k ≠ q + 1 by omega]
  have hl : ∀ k ≤ c, wordHeight X Y k = wordHeight (wordX A) (wordY A) k := by
    intro k hk
    refine sum_congr rfl fun i hi => ?_
    have ik := mem_range.1 hi
    rw [(low i (by omega)).1, (low i (by omega)).2]
  have hh : ∀ k, c ≤ k → k ≤ q → wordHeight X Y k = 1 := by
    intro k ck kq
    induction k with
    | zero =>
      have : c = 0 := by omega
      subst c
      rw [hl 0 (by omega)]
      exact cut.2
    | succ k ih =>
      by_cases h : c = k + 1
      · subst c
        rw [hl _ le_rfl]
        exact cut.2
      · rw [wordHeight_succ, ih (by omega) (by omega), (vac (k + 1) (by omega) (by omega)).1,
          (vac (k + 1) (by omega) (by omega)).2]
        norm_num
  have hend : wordHeight X Y (q + 1) = 0 := by
    rw [wordHeight_succ, hh q cq le_rfl]
    simp [hX, hY, show ¬ q + 1 ≤ c by omega]
  have closed : ClosedWord (q + 1) X Y := by
    refine ⟨by omega, ?_, ?_, fun k h1 h2 => ?_, fun k hk => ?_, hend⟩
    · simpa [(low 0 (by omega)).1, (low 0 (by omega)).2] using cw.cap_zero
    · simp [hX, hY, show ¬ q + 1 ≤ c by omega]
    · by_cases kc : k ≤ c
      · rw [(low k kc).1, (low k kc).2]
        exact cw.binary k h1 (by have := cut.1; omega)
      · rw [(vac k (by omega) (by omega)).1, (vac k (by omega) (by omega)).2]
        simp
    · by_cases kc : k ≤ c
      · rw [hl k kc]
        exact cw.height_pos k (by have := cut.1; omega)
      · rw [hh k (by omega) (by omega)]
        exact one_pos
  obtain ⟨E, hE, hs, words, -⟩ := exists_connectedSkew_of_closedWord closed
  have eqword : ∀ k ≤ c, wordX E k = wordX A k ∧ wordY E k = wordY A k := by
    intro k hk
    have h := words k (by omega)
    rw [(low k hk).1, (low k hk).2] at h
    exact h
  have eqvac : ∀ k, c < k → k ≤ q → wordX E k = 0 ∧ wordY E k = 0 := by
    intro k hk hq
    have h := words k (by omega)
    rw [(vac k hk hq).1, (vac k hk hq).2] at h
    exact h
  refine ⟨E, hE, hs, eqword, eqvac, ?_, ?_⟩
  · intro k ck kq
    refine ⟨by omega, ?_⟩
    change wordHeight (wordX E) (wordY E) k = 1
    rw [← hh k ck kq]
    refine sum_congr rfl fun i hi => ?_
    have wi := words i (by have := mem_range.1 hi; omega)
    rw [wi.1, wi.2]
  · set v : ℕ → HField := fun i => if i ≤ c then uA hA i else 0
    have hv : IsInput E v := by
      refine ⟨fun k hk => ?_, by simp [v, uA_zero], fun k hk hkN => ?_⟩
      · by_cases kc : k ≤ c
        · simp only [v, ite_eq_left kc]
          refine (isInput_uA hA).support k fun hm => hk ?_
          simp only [boundaryY, mem_filter, mem_range] at hm ⊢
          exact ⟨by omega, by rw [(eqword k kc).2]; exact hm.2⟩
        · simp [v, kc]
      · simp only [boundaryX, mem_filter, mem_range] at hk
        by_cases kc : k ≤ c
        · have e : heat v k = heat (uA hA) k := sum_congr rfl fun j hj => by
            have := mem_range.1 hj
            simp [v, show j ≤ c by omega]
          rw [e]
          refine (isInput_uA hA).test k ?_ (by have := cut.1; omega)
          simp only [boundaryX, mem_filter, mem_range]
          exact ⟨by have := cut.1; omega, by rw [← (eqword k kc).1]; exact hk.2⟩
        · have := (eqvac k (by omega) (by omega)).1
          rw [this] at hk
          exact False.elim (zero_ne_one hk.2)
    intro i hi
    rw [← eq_uA hE hv]
    simp [v, hi]

/-- Any cut in the unchanged prefix remains a cut of the continuation. -/
theorem continuation_cut {A E : Diagram} {c k : ℕ}
    (words : ∀ i ≤ c, wordX E i = wordX A i ∧ wordY E i = wordY A i)
    (inside : k < span E) (kc : k ≤ c) (cut : IsCut A k) : IsCut E k := by
  refine ⟨inside, ?_⟩
  change wordHeight (wordX E) (wordY E) k = 1
  rw [← cut.2]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  rw [(words i (by omega)).1, (words i (by omega)).2]

/-- Equal actual letters on a gap give exactly the same weak mask. -/
theorem continuation_gap_masks {A E : Diagram} (hA : IsConnectedSkew A)
    (hE : IsConnectedSkew E) {s n : ℕ} (s0 : 0 < s)
    (a0 : IsCut A (s - 1)) (a1 : IsCut A (s + n))
    (e0 : IsCut E (s - 1)) (e1 : IsCut E (s + n))
    (words : ∀ i ≤ s + n, wordX E i = wordX A i ∧ wordY E i = wordY A i) :
    (gapMask hE s0 e0 e1).S = (gapMask hA s0 a0 a1).S ∧
    (gapMask hE s0 e0 e1).P = (gapMask hA s0 a0 a1).P := by
  have eS : (gapMask hE s0 e0 e1).S = (gapMask hA s0 a0 a1).S := by
    ext x
    have k := x.isLt
    simp only [gapMask, gapS, mem_filter, mem_univ, true_and,
      boundaryY, mem_range]
    rw [(words (s + x.val) (by omega)).2]
    constructor <;> intro h <;> exact ⟨by have := e1.1; have := a1.1; omega, h.2⟩
  have eP : (gapMask hE s0 e0 e1).P = (gapMask hA s0 a0 a1).P := by
    ext x
    have k := x.isLt
    simp only [gapMask, gapP, mem_filter, mem_univ, true_and,
      boundaryX, mem_range]
    rw [(words (s + x.val) (by omega)).1]
    constructor <;> intro h <;> exact ⟨by have := e1.1; have := a1.1; omega, h.2⟩
  exact ⟨eS, eP⟩

/-- Thus the short inverse is exactly preserved, not reconstructed. -/
theorem continuation_gap_inverse {A E : Diagram} (hA : IsConnectedSkew A)
    (hE : IsConnectedSkew E) {s n : ℕ} (s0 : 0 < s)
    (a0 : IsCut A (s - 1)) (a1 : IsCut A (s + n))
    (e0 : IsCut E (s - 1)) (e1 : IsCut E (s + n))
    (words : ∀ i ≤ s + n, wordX E i = wordX A i ∧ wordY E i = wordY A i) :
    (gapMask hE s0 e0 e1).inverse = (gapMask hA s0 a0 a1).inverse := by
  obtain ⟨eS, eP⟩ := continuation_gap_masks hA hE s0 a0 a1 e0 e1 words
  refine paddedInverse_unique (gapMask hE s0 e0 e1).isPaddedInverse ?_
  rw [eS, eP]
  exact (gapMask hA s0 a0 a1).isPaddedInverse

/-- Vacancies produce no selected inputs or tests on the padded columns. -/
theorem continuation_vacant_mask {E : Diagram} (hE : IsConnectedSkew E)
    {s n N : ℕ} (s0 : 0 < s) (e0 : IsCut E (s - 1)) (eN : IsCut E (s + N))
    (vacancy : ∀ k, s + n < k → k ≤ s + N → wordX E k = 0 ∧ wordY E k = 0)
    (j : Fin (N + 1)) (nj : n < j.val) :
    j ∉ (gapMask hE s0 e0 eN).S ∧ j ∉ (gapMask hE s0 e0 eN).P := by
  have v := vacancy (s + j.val) (by omega) (by have := j.isLt; omega)
  simp [gapMask, gapS, gapP, boundaryY, boundaryX, v.1, v.2]

/-- A common capped prefix has exactly the same power series through its cap. -/
theorem continuation_capped_input {A E : Diagram} (hA : IsConnectedSkew A)
    (hE : IsConnectedSkew E) {c τ : ℕ} (τc : τ ≤ c + 1)
    (same : ∀ i ≤ c, uA hE i = uA hA i) :
    (PowerSeries.trunc τ (uS hE) : PowerSeries HField) =
      (PowerSeries.trunc τ (uS hA) : PowerSeries HField) := by
  ext i
  simp only [Polynomial.coeff_coe, PowerSeries.coeff_trunc, uS, PowerSeries.coeff_mk]
  split_ifs with hi
  · exact same i (by omega)
  · rfl

/-- Capped equality also transports the force and every post row before the
cap, even though the two complete input series may differ afterwards. -/
theorem continuation_unit_transport {A E : Diagram} (hA : IsConnectedSkew A)
    (hE : IsConnectedSkew E) {c τ n : ℕ} (τc : τ ≤ c + 1)
    (same : ∀ i ≤ c, uA hE i = uA hA i)
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) HField)
    (w : Fin (n + 1)) (wτ : w.val < τ) (η : HField) :
    (∀ l, postForce (uS hE) τ l = postForce (uS hA) τ l) ∧
    postRow (uS hE) L w η = postRow (uS hA) L w η := by
  have inv : ∀ j < τ, coeff j (uS hE)⁻¹ = coeff j (uS hA)⁻¹ := by
    intro j hj
    have h1 : toep j (uS hE) = toep j (uS hA) :=
      toep_congr fun k hk => by
        simp only [uS, PowerSeries.coeff_mk]
        exact same k (by omega)
    have h2 := toep_inv_congr (constantCoeff_uS hE) (constantCoeff_uS hA) h1
    have h3 := congrFun (congrFun h2 (Fin.last j)) 0
    simpa [toep] using h3
  constructor
  · intro l
    unfold postForce
    refine sum_congr rfl fun k hk => ?_
    have := mem_range.1 hk
    rw [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, same k (by omega)]
  · funext y
    simp only [postRow, mul_apply]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    simp only [toep, of_apply]
    split_ifs with hx
    · rw [inv (w.val - x.val) (by omega)]
    · rfl

private theorem continuation_factor_zero {N : ℕ} (u : PowerSeries HField)
    (w : Fin (N + 1)) (η : HField) {x : Fin (N + 1)} (hx : w.val < x.val) :
    rowFactor u w η x = 0 := by
  have x0 : x ≠ 0 := fun e => by
    have := congrArg Fin.val e
    rw [Fin.val_zero] at this
    omega
  rw [rowFactor, ite_eq_right x0, sub_zero, toep, of_apply,
    ite_eq_right (show ¬x ≤ w from fun c => by
      have : x.val ≤ w.val := c
      omega)]

/-- The continued row restricts to the original short row for any common unit. -/
theorem continuation_postRow {A E : Diagram} (hA : IsConnectedSkew A)
    (hE : IsConnectedSkew E) {s n N : ℕ} (s0 : 0 < s) (nN : n < N)
    (a0 : IsCut A (s - 1)) (a1 : IsCut A (s + n))
    (e0 : IsCut E (s - 1)) (e1 : IsCut E (s + n))
    (eN : IsCut E (s + N))
    (words : ∀ i ≤ s + n, wordX E i = wordX A i ∧ wordY E i = wordY A i)
    (u : PowerSeries HField) (η : HField) (w y : Fin (n + 1)) :
    postRow u (gapMask hE s0 e0 eN).inverse ⟨w.val, by omega⟩ η ⟨y.val, by omega⟩ =
      postRow u (gapMask hA s0 a0 a1).inverse w η y := by
  have inverse : ∀ x y : Fin (n + 1),
      (gapMask hE s0 e0 eN).inverse ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ =
        (gapMask hA s0 a0 a1).inverse x y := by
    intro x y
    rw [gapMask_inverse hE rfl s0 e0 eN eN.1,
      ← gapMask_inverse hE rfl s0 e0 e1 e1.1,
      continuation_gap_inverse hA hE s0 a0 a1 e0 e1 words]
  rw [postRow_eq_sum, postRow_eq_sum]
  symm
  refine Fintype.sum_of_injective (Fin.castLE (by omega : n + 1 ≤ N + 1))
    (Fin.castLE_injective _) _ _ (fun x hx => ?_) (fun x => ?_)
  · have : ¬x.val < n + 1 := fun c => hx ⟨⟨x.val, c⟩, Fin.ext rfl⟩
    have wx : (⟨w.val, by omega⟩ : Fin (N + 1)).val < x.val := by
      change w.val < x.val
      have := w.isLt
      omega
    rw [continuation_factor_zero u ⟨w.val, by omega⟩ η wx, zero_mul]
  · have f : rowFactor u w η x =
        rowFactor u ⟨w.val, by omega⟩ η (Fin.castLE (by omega : n + 1 ≤ N + 1) x) := by
      have z : (x = 0) = (Fin.castLE (by omega : n + 1 ≤ N + 1) x = 0) := by
        simp only [Fin.ext_iff, Fin.val_castLE, Fin.val_zero]
      simp only [rowFactor, z, toep, of_apply, Fin.le_def, Fin.val_castLE]
    rw [f]
    congr 1
    symm
    change (gapMask hE s0 e0 eN).inverse ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ =
      (gapMask hA s0 a0 a1).inverse x y
    exact inverse x y

/-- No column past the original stop is read from the extended short row. -/
theorem continuation_postRow_tail {E : Diagram} (hE : IsConnectedSkew E)
    {s n N : ℕ} (s0 : 0 < s) (nN : n < N)
    (e0 : IsCut E (s - 1)) (e1 : IsCut E (s + n))
    (eN : IsCut E (s + N)) (u : PowerSeries HField) (η : HField)
    (w : Fin (n + 1)) (y : Fin (N + 1)) (ny : n < y.val) :
    postRow u (gapMask hE s0 e0 eN).inverse ⟨w.val, by omega⟩ η y = 0 := by
  have st : (gapMask hE s0 e0 eN).IsStop ⟨n, by omega⟩ :=
    (gapMask_isStop_iff hE s0 e0 eN _).2 e1
  rw [postRow_eq_sum]
  apply sum_eq_zero
  intro x _
  by_cases xn : x.val ≤ n
  · rw [inverse_eq_zero_of_stop _ _ st x y (Fin.le_def.2 xn) (Fin.lt_def.2 ny), mul_zero]
  · rw [continuation_factor_zero u ⟨w.val, by omega⟩ η (by
      change w.val < x.val
      have := w.isLt
      omega), zero_mul]

/-- A genuine unequal-stop branch: construct the longer continuation, preserve
the capped input, both short masks and their inverse, and identify all short and
padded post-row columns. The final closing is strictly beyond the retained gap. -/
theorem exists_unequal_vacant_branch {A : Diagram} (hA : IsConnectedSkew A)
    {s n N τ : ℕ} (s0 : 0 < s) (nN : n < N) (τcap : τ ≤ s + n + 1)
    (a0 : IsCut A (s - 1)) (a1 : IsCut A (s + n)) :
    ∃ (E : Diagram) (hE : IsConnectedSkew E)
      (e0 : IsCut E (s - 1)) (e1 : IsCut E (s + n))
      (eN : IsCut E (s + N)),
      span E = s + N + 1 ∧
      (∀ k ≤ s + n, wordX E k = wordX A k ∧ wordY E k = wordY A k) ∧
      (∀ k, s + n < k → k ≤ s + N → wordX E k = 0 ∧ wordY E k = 0) ∧
      (∀ i ≤ s + n, uA hE i = uA hA i) ∧
      (PowerSeries.trunc τ (uS hE) : PowerSeries HField) =
        (PowerSeries.trunc τ (uS hA) : PowerSeries HField) ∧
      (gapMask hE s0 e0 e1).S = (gapMask hA s0 a0 a1).S ∧
      (gapMask hE s0 e0 e1).P = (gapMask hA s0 a0 a1).P ∧
      (gapMask hE s0 e0 e1).inverse = (gapMask hA s0 a0 a1).inverse ∧
      (∀ j : Fin (N + 1), n < j.val →
        j ∉ (gapMask hE s0 e0 eN).S ∧ j ∉ (gapMask hE s0 e0 eN).P) ∧
      (∀ (u : PowerSeries HField) (η : HField) (w y : Fin (n + 1)),
        postRow u (gapMask hE s0 e0 eN).inverse ⟨w.val, by omega⟩ η ⟨y.val, by omega⟩ =
          postRow u (gapMask hA s0 a0 a1).inverse w η y) ∧
      (∀ (u : PowerSeries HField) (η : HField) (w : Fin (n + 1))
        (y : Fin (N + 1)), n < y.val →
        postRow u (gapMask hE s0 e0 eN).inverse ⟨w.val, by omega⟩ η y = 0) := by
  obtain ⟨E, hE, hs, words, vacancy, cuts, inputs⟩ :=
    exists_vacant_continuation hA a1 (show s + n ≤ s + N by omega)
  have e0 : IsCut E (s - 1) :=
    continuation_cut words (by rw [hs]; omega) (by omega) a0
  have e1 : IsCut E (s + n) := cuts _ le_rfl (by omega)
  have eN : IsCut E (s + N) := cuts _ (by omega) le_rfl
  have masks := continuation_gap_masks hA hE s0 a0 a1 e0 e1 words
  refine ⟨E, hE, e0, e1, eN, hs, words, vacancy, inputs,
    continuation_capped_input hA hE τcap inputs, masks.1, masks.2,
    continuation_gap_inverse hA hE s0 a0 a1 e0 e1 words, ?_, ?_, ?_⟩
  · intro j hj
    exact continuation_vacant_mask hE s0 e0 eN vacancy j hj
  · intro u η w y
    exact continuation_postRow hA hE s0 nN a0 a1 e0 e1 eN words u η w y
  · intro u η w y hy
    exact continuation_postRow_tail hE s0 nN e0 e1 eN u η w y hy

private theorem continuation_toep_inv_low {n : ℕ} (u : PowerSeries HField) (u0 : coeff 0 u = 1) :
    (∀ i j : Fin (n + 1), i < j → toep n u⁻¹ i j = 0) ∧
      (∀ i : Fin (n + 1), toep n u⁻¹ i i = 1) := by
  refine ⟨fun i j h => by rw [toep, of_apply, ite_eq_right (not_le.2 h)], fun i => ?_⟩
  rw [toep, of_apply, ite_eq_left le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, u0, _root_.inv_one]

private theorem continuation_postRow_sub {n : ℕ} (u : PowerSeries HField) (u0 : coeff 0 u = 1)
    (L₁ L₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) HField) (w : Fin (n + 1)) (η : HField) :
    (toep n u⁻¹ * (L₂ - L₁)) 0 = (L₂ - L₁) 0 ∧
      (fun j => (toep n u⁻¹ * (L₂ - L₁)) w j - η * (toep n u⁻¹ * (L₂ - L₁)) 0 j)
        = fun j => postRow u L₂ w η j - postRow u L₁ w η j := by
  obtain ⟨D0, D1⟩ := continuation_toep_inv_low (n := n) u u0
  have Z0 : (toep n u⁻¹ * (L₂ - L₁)) 0 = (L₂ - L₁) 0 := by
    funext j
    rw [mul_apply, sum_eq_single 0]
    · rw [D1, one_mul]
    · exact fun b _ hb => by rw [D0 0 b (Fin.pos_of_ne_zero hb), zero_mul]
    · exact fun c => absurd (mem_univ _) c
  refine ⟨Z0, funext fun j => ?_⟩
  have e : (toep n u⁻¹ : Matrix _ _ HField) * (L₂ - L₁)
      = toep n u⁻¹ * L₂ - toep n u⁻¹ * L₁ := Matrix.mul_sub _ _ _
  rw [Z0, e, Matrix.sub_apply]
  simp only [postRow, Matrix.sub_apply]
  ring

/-- The post-support rank and scalar step works for arbitrary two weak masks,
including masks from different actual continuations. Support is an explicit
hypothesis; it is not inferred from low force by the same-diagram theorem. -/
theorem continuation_rows_equal_of_support {n τ δ : ℕ} (u : PowerSeries HField)
    (u0 : coeff 0 u = 1) (W₁ W₂ : WeakMask n) (w : Fin (n + 1)) (η : HField)
    (support : ∀ j : Fin (n + 1), δ ≤ j.val →
      postRow u W₁.inverse w η j = postRow u W₂.inverse w η j)
    (scalar : ∑ y, (postRow u W₂.inverse w η y - postRow u W₁.inverse w η y)
      * postForce u τ y.val = 0)
    (rows : ∀ i : Fin (n + 1), i ≠ 0 → i.val < δ → ∃ c : HField,
      (toep n u⁻¹ * (W₂.inverse - W₁.inverse)) i =
        c • (toep n u⁻¹ * (W₂.inverse - W₁.inverse)) 0)
    (zero : ((W₂.inverse - W₁.inverse) *ᵥ fun l => postForce u τ l.val) 0 = 0 →
      (toep n u⁻¹ * (W₂.inverse - W₁.inverse)) 0 = 0) :
    postRow u W₁.inverse w η = postRow u W₂.inverse w η := by
  obtain ⟨D0, D1⟩ := continuation_toep_inv_low (n := n) u u0
  obtain ⟨Z0, B⟩ := continuation_postRow_sub u u0 W₁.inverse W₂.inverse w η
  set Z := toep n u⁻¹ * (W₂.inverse - W₁.inverse) with hZ
  set R : Fin (n + 1) → HField :=
    fun l => postRow u W₂.inverse w η l - postRow u W₁.inverse w η l with hR
  have mem : R ∈ Submodule.span HField (Z '' {i | i.val < δ}) := by
    rw [← B]
    refine mem_span_rows_of_visible_minimal _ (fun i j => i ≤ j)
      (fun W h => rank_le_of_visible W₁.isPaddedInverse W₂.isPaddedInverse W₁.card_eq D0
        (fun i => by rw [D1]; exact one_ne_zero) W h)
      δ (fun i j hi hij => le_trans hi hij) w η fun j hj => ?_
    rw [congrFun B j, hR]
    dsimp only
    rw [support j hj, sub_self]
  have line : Submodule.span HField (Z '' {i | i.val < δ}) ≤ Submodule.span HField {Z 0} := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    rcases eq_or_ne i 0 with rfl | i0
    · exact Submodule.mem_span_singleton_self _
    · obtain ⟨c, hc⟩ := rows i i0 hi
      exact Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (line mem)
  change c • Z 0 = R at hc
  have R0 : R = 0 := by
    by_cases lam : ((W₂.inverse - W₁.inverse) *ᵥ fun l => postForce u τ l.val) 0 = 0
    · rw [← hc, zero lam, smul_zero]
    · have e : R ⬝ᵥ (fun l : Fin (n + 1) => postForce u τ l.val) = 0 := scalar
      rw [← hc, smul_dotProduct, smul_eq_mul, Z0] at e
      rw [← hc, (mul_eq_zero.1 e).resolve_right lam, zero_smul]
  funext l
  exact (sub_eq_zero.1 (congrFun R0 l)).symm

/-- First-item separation supplies the zero-amplitude case for arbitrary masks
sharing the actual capped prefix. -/
theorem continuation_row_zero_of_psi {A : Diagram} (hA : IsConnectedSkew A)
    {n τ : ℕ} (τ0 : 0 < τ) (before : IsCut A (τ - 1)) (W₁ W₂ : WeakMask n)
    (lam : ((W₂.inverse - W₁.inverse) *ᵥ fun l => postForce (uS hA) τ l.val) 0 = 0) :
    (toep n (uS hA)⁻¹ * (W₂.inverse - W₁.inverse)) 0 = 0 := by
  have u0 : coeff 0 (uS hA) = 1 := by rw [uS, PowerSeries.coeff_mk, uA_zero]
  obtain ⟨SU, PU, excess, supp, test, positive⟩ := prefix_of_word hA τ0 before
  have e := row_zero_of_psi τ0 excess (uS hA) u0 supp test positive W₁ W₂ lam
  have Z0 := (continuation_postRow_sub (uS hA) u0 W₁.inverse W₂.inverse 0 0).1
  rw [Z0]
  funext j
  rw [Matrix.sub_apply, e, sub_self, Pi.zero_apply]

/-- The derivative ending does not require the two weak masks to come from
one diagram. This is the common-mask-independent part of the paper's proof. -/
theorem continuation_rows_end_of_equal {A : Diagram} (hA : IsConnectedSkew A)
    {n τ m : ℕ} (τ0 : 0 < τ) (before : IsCut A (τ - 1)) (τm : τ ≤ m)
    (W₁ W₂ : WeakMask n) (w : Fin (n + 1)) (wτ : w.val < τ)
    (η : HField) (hη : η ∈ lettersBefore m)
    (lam : ((W₂.inverse - W₁.inverse) *ᵥ fun l => postForce (uS hA) τ l.val) 0 ≠ 0)
    (equal : postRow (uS hA) W₁.inverse w η = postRow (uS hA) W₂.inverse w η) :
    ∀ l : Fin (n + 1), m ≤ l.val → postRow (uS hA) W₁.inverse w η l = 0 := by
  set u := uS hA with hu_def
  set H := postRow u W₁.inverse w η with hH
  have u0 : coeff 0 u = 1 := by rw [hu_def, uS, PowerSeries.coeff_mk, uA_zero]
  have hu : ∀ k < τ, coeff k u ∈ lettersBefore τ := by
    obtain ⟨P, hP, hPs, -, hPu⟩ := exists_prefix hA before
    intro k hk a ha
    rw [hu_def, uS, PowerSeries.coeff_mk, ← hPu k (by omega)]
    exact dh_uA hP (by omega) k
  have inv := unit_inv_low u u0 hu
  have row0 : (W₂.inverse - W₁.inverse) 0 ≠ 0 := fun c => lam (by
    change (W₂.inverse - W₁.inverse) 0 ⬝ᵥ _ = 0
    rw [c, zero_dotProduct])
  obtain ⟨y, hy⟩ := Function.ne_iff.1 row0
  intro l hl
  induction hk : n + 1 - l.val using Nat.strong_induction_on generalizing l with
  | _ k ih =>
    subst hk
    have beyond : ∀ p : Fin (n + 1), l.val < p.val → H p = 0 := fun p hp => by
      have := p.isLt
      exact ih (n + 1 - p.val) (by omega) p (by omega) rfl
    set ℓ : ℕ+ := ⟨l.val, by omega⟩ with hℓ
    have hℓv : (ℓ : ℕ) = l.val := rfl
    have low : ∀ k ≤ w.val, dh ℓ (coeff k u⁻¹) = 0 :=
      fun k hk => inv k (by omega) ℓ (by omega)
    have collapse : ∀ W : WeakMask n,
        (∑ q, (∑ p, H p * toep n (PowerSeries.X ^ (ℓ : ℕ)) p q) * W.inverse q y)
          = H l * W.inverse 0 y := by
      intro W
      rw [sum_eq_single 0]
      · rw [sum_eq_single l]
        · rw [toep_X_pow, ite_eq_left (by rw [Fin.val_zero, Nat.zero_add, hℓv]), mul_one]
        · intro p _ pl
          rw [toep_X_pow, ite_eq_right (fun c => pl (Fin.ext (by
            rw [c, Fin.val_zero, Nat.zero_add, hℓv]))), mul_zero]
        · exact fun c => absurd (mem_univ _) c
      · intro q _ q0
        have : 0 < q.val := Fin.pos_of_ne_zero q0
        rw [sum_eq_zero fun p _ => ?_, zero_mul]
        rw [toep_X_pow]
        split_ifs with c
        · rw [beyond p (by omega), zero_mul]
        · rw [mul_zero]
      · exact fun c => absurd (mem_univ _) c
    have d₁ := dh_etaRow W₁.isPaddedInverse u w η ℓ low (hη ℓ (by omega)) y
    have d₂ := dh_etaRow W₂.isPaddedInverse u w η ℓ low (hη ℓ (by omega)) y
    rw [← equal] at d₂
    have e := d₂.symm.trans d₁
    rw [neg_inj, collapse W₁, collapse W₂] at e
    have : H l * (W₂.inverse - W₁.inverse) 0 y = 0 := by
      rw [Matrix.sub_apply, mul_sub, e, sub_self]
    exact (mul_eq_zero.1 this).resolve_right hy

/-- With the cross-word support gate explicitly supplied, the original scalar
and multiple-row hypotheses give equality and both strict endings. -/
theorem continuation_endings_of_support {A : Diagram} (hA : IsConnectedSkew A)
    {n τ δ : ℕ} (τ0 : 0 < τ) (before : IsCut A (τ - 1))
    (W₁ W₂ : WeakMask n) (w : Fin (n + 1)) (wτ : w.val < τ)
    (η : HField) (hη : η ∈ lettersBefore (τ + δ))
    (support : ∀ j : Fin (n + 1), δ ≤ j.val →
      postRow (uS hA) W₁.inverse w η j = postRow (uS hA) W₂.inverse w η j)
    (scalar : ∑ y, (postRow (uS hA) W₂.inverse w η y -
      postRow (uS hA) W₁.inverse w η y) * postForce (uS hA) τ y.val = 0)
    (rows : ∀ i : Fin (n + 1), i ≠ 0 → i.val < δ → ∃ c : HField,
      (toep n (uS hA)⁻¹ * (W₂.inverse - W₁.inverse)) i =
        c • (toep n (uS hA)⁻¹ * (W₂.inverse - W₁.inverse)) 0)
    (lam : ((W₂.inverse - W₁.inverse) *ᵥ fun l => postForce (uS hA) τ l.val) 0 ≠ 0) :
    (postRow (uS hA) W₁.inverse w η = postRow (uS hA) W₂.inverse w η) ∧
    (∀ l : Fin (n + 1), τ + δ ≤ l.val →
      postRow (uS hA) W₁.inverse w η l = 0) ∧
    (η ∈ lettersBefore τ → ∀ l : Fin (n + 1), τ ≤ l.val →
      postRow (uS hA) W₁.inverse w η l = 0) := by
  have u0 : coeff 0 (uS hA) = 1 := by rw [uS, PowerSeries.coeff_mk, uA_zero]
  have equal := continuation_rows_equal_of_support (uS hA) u0 W₁ W₂ w η support scalar rows
    (continuation_row_zero_of_psi hA τ0 before W₁ W₂)
  exact ⟨equal,
    continuation_rows_end_of_equal hA τ0 before (by omega) W₁ W₂ w wτ η hη lam equal,
    fun hη₀ => continuation_rows_end_of_equal hA τ0 before (by omega)
      W₁ W₂ w wτ η hη₀ lam equal⟩

end SkewExistenceAyb.Forces
