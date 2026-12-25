/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.Edits
import SkewExistenceAyb.Induction.Orientation

/-!
# `app:edits`: the window and the heights between the cut and the edits

The input through a height-one date is determined by the words up to it.  With the lag this gives
the common window of the two words at both ends, and height at least two between the window and
the edited sites.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words PowerSeries

variable {A B : Diagram}

/-- **The input through a cut is determined by the prefix**: two words agreeing on `[0, c]`, with
height one at `c`, have inputs agreeing on `[0, c]`. -/
theorem uA_eq_of_cut (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) {c : ℕ}
    (hcA : c < span A) (hcB : c < span B) (h1 : heightB A c = 1)
    (hw : ∀ k ≤ c, wordX B k = wordX A k ∧ wordY B k = wordY A k) :
    ∀ k ≤ c, uA hB k = uA hA k := by
  have cw := closedWord_wordX_wordY hA
  set X' : ℕ → ℤ := fun k => if k = c + 1 then 1 else wordX A k with hX'
  set Y' : ℕ → ℤ := fun k => if k = c + 1 then 0 else wordY A k with hY'
  have height : ∀ k ≤ c, wordHeight X' Y' k = wordHeight (wordX A) (wordY A) k := by
    intro k hk
    refine Finset.sum_congr rfl fun i hi => ?_
    have : i ≠ c + 1 := by have := Finset.mem_range.mp hi; omega
    simp only [hX', hY', ite_eq_right this]
  have hend : wordHeight X' Y' (c + 1) = 0 := by
    have : wordHeight X' Y' (c + 1) = wordHeight X' Y' c + (Y' (c + 1) - X' (c + 1)) := by
      unfold wordHeight
      rw [Finset.sum_range_succ]
    have h1' : wordHeight (wordX A) (wordY A) c = 1 := h1
    rw [this, height c le_rfl, h1']
    simp [hX', hY']
  have cw' : ClosedWord (c + 1) X' Y' := by
    refine ⟨by omega, ?_, by simp [hX', hY'], ?_, ?_, hend⟩
    · simp only [hX', hY', ite_eq_right (show 0 ≠ c + 1 by omega)]
      exact cw.cap_zero
    · intro k hk1 hk2
      simp only [hX', hY', ite_eq_right (show k ≠ c + 1 by omega)]
      exact cw.binary_le (by omega)
    · intro k hk
      rw [height k (by omega)]
      exact cw.height_pos k (by omega)
  obtain ⟨P, hP, hsP, hwP, -⟩ := exists_connectedSkew_of_closedWord cw'
  have main : ∀ (C : Diagram) (hC : IsConnectedSkew C), c < span C →
      (∀ k ≤ c, wordX C k = wordX A k ∧ wordY C k = wordY A k) →
      ∀ k ≤ c, uA hC k = uA hP k := by
    intro C hC hcC hwC
    have hu : IsInput P (fun k => if k ≤ c then uA hC k else 0) := by
      refine ⟨fun k hk => ?_, by simp [uA_zero], fun k hk hne => ?_⟩
      · split
        next hkc =>
          refine (isInput_uA hC).support k fun hm => hk ?_
          simp only [boundaryY, Finset.mem_filter, Finset.mem_range] at hm ⊢
          refine ⟨by omega, ?_⟩
          rw [(hwP k (by omega)).2]
          simp only [hY', ite_eq_right (show k ≠ c + 1 by omega), ← (hwC k hkc).2]
          exact hm.2
        next => rfl
      · simp only [boundaryX, Finset.mem_filter, Finset.mem_range, hsP] at hk
        have hkc : k ≤ c := by omega
        have hx : wordX C k = 1 := by
          have h2 := hk.2
          rw [(hwP k (by omega)).1] at h2
          simp only [hX', ite_eq_right (show k ≠ c + 1 by omega)] at h2
          rw [(hwC k hkc).1]; exact h2
        have e : heat (fun j => if j ≤ c then uA hC j else 0) k = heat (uA hC) k := by
          unfold heat
          refine Finset.sum_congr rfl fun j hj => ?_
          have := Finset.mem_range.mp hj
          change hK (k - j) * (if j ≤ c then uA hC j else 0) = _
          rw [ite_eq_left (show j ≤ c by omega)]
        rw [e]
        refine vA_test hC ?_ (by omega)
        simp only [boundaryX, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hx⟩
    intro k hk
    have := congrFun (eq_uA hP hu) k
    rwa [ite_eq_left hk] at this
  intro k hk
  rw [main B hB hcB hw k hk, main A hA hcA (fun _ _ => ⟨rfl, rfl⟩) k hk]

/-- `q` is the lag of the pair: the first index at which the inputs differ. -/
structure IsLag (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) (q : ℕ) : Prop where
  lt_span : q < span A
  agree : ∀ i < q, uA hB i = uA hA i
  differ : uA hB q ≠ uA hA q

/-- **Height at least two past the lag**, as long as the two words agree. -/
theorem two_le_heightB (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) (hs : span A = span B)
    {q k : ℕ} (hq : IsLag hA hB q) (hqk : q ≤ k) (hk : k < span A)
    (hw : ∀ i ≤ k, wordX B i = wordX A i ∧ wordY B i = wordY A i) : 2 ≤ heightB A k := by
  have hpos : 0 < heightB A k := (closedWord_wordX_wordY hA).height_pos k hk
  have : heightB A k ≠ 1 := fun h1 =>
    hq.differ (uA_eq_of_cut hA hB hk (hs ▸ hk) h1 hw q hqk)
  omega

/-- **The words agree below the lag.** -/
theorem word_eq_of_lt_lag (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) (hs : span A = span B)
    {q : ℕ} (hq : IsLag hA hB q) {k : ℕ} (hk : k < q) :
    wordX B k = wordX A k ∧ wordY B k = wordY A k := by
  have hkN : k < span A := hk.trans hq.lt_span
  have cA := closedWord_wordX_wordY hA
  have cB : ClosedWord (span A) (wordX B) (wordY B) := hs ▸ closedWord_wordX_wordY hB
  have hv : vA hB k = vA hA k := by
    unfold vA heat
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.mp hj
    rw [hq.agree j (by omega)]
  have hX : k ∈ boundaryX A ↔ k ∈ boundaryX B := by
    rw [← vA_eq_zero_iff hA hkN, ← vA_eq_zero_iff hB (hs ▸ hkN), hv]
  have hY : k ∈ boundaryY A ↔ k ∈ boundaryY B := by
    rw [← uA_ne_zero_iff hA, ← uA_ne_zero_iff hB, hq.agree k hk]
  simp only [boundaryX, boundaryY, Finset.mem_filter, Finset.mem_range, ← hs,
    Nat.lt_succ_of_le hkN.le, true_and] at hX hY
  have b1 := cA.binary_le hkN.le
  have b2 := cB.binary_le hkN.le
  omega

/-- **The turned pair has the same lag** (`lem:paired-input`). -/
theorem IsLag.rotate (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (h : cellSchur A = cellSchur B) {q : ℕ} (hq : IsLag hA hB q) :
    IsLag (isConnectedSkew_rotate hA) (isConnectedSkew_rotate hB) q := by
  have hs : span A = span B := (coequal_invariants hA hB h).1
  have key : ∀ b ≤ span A, (LagLt (isConnectedSkew_rotate hA) (isConnectedSkew_rotate hB) b ↔
      LagLt hA hB b) := by
    intro b hb
    rw [lagLt_iff_not_dvd, lagLt_iff_not_dvd]
    refine not_congr ?_
    have hW : (X : PowerSeries HField) ^ b ∣
        PowerSeries.mk (pairedW hA) - PowerSeries.mk (pairedW hB) := by
      rw [X_pow_dvd_iff]
      intro d hd
      rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        paired_input hA hB h (by omega), sub_self]
    rw [mk_pairedW, mk_pairedW] at hW
    have unit : ∀ {C : Diagram} (hC : IsConnectedSkew C), IsUnit (PowerSeries.mk (uA hC)) := by
      intro C hC
      rw [isUnit_iff_constantCoeff, PowerSeries.constantCoeff_mk, uA_zero]
      exact isUnit_one
    constructor
    · intro hd
      have : (X : PowerSeries HField) ^ b ∣
          PowerSeries.mk (uA (isConnectedSkew_rotate hA)) *
            (PowerSeries.mk (uA hB) - PowerSeries.mk (uA hA)) := by
        have := dvd_neg.mpr (dvd_add (hd.mul_left (PowerSeries.mk (uA hB))) hW)
        convert this using 1
        ring
      exact (unit (isConnectedSkew_rotate hA)).dvd_mul_left.mp this
    · intro hd
      have : (X : PowerSeries HField) ^ b ∣ PowerSeries.mk (uA hB) *
          (PowerSeries.mk (uA (isConnectedSkew_rotate hB))
            - PowerSeries.mk (uA (isConnectedSkew_rotate hA))) := by
        have := dvd_neg.mpr
          (dvd_add hW (hd.mul_left (PowerSeries.mk (uA (isConnectedSkew_rotate hA)))))
        convert this using 1
        ring
      exact (unit hB).dvd_mul_left.mp this
  have hq' := hq.lt_span
  have low : ¬ LagLt (isConnectedSkew_rotate hA) (isConnectedSkew_rotate hB) q := by
    rw [key q hq'.le]
    rintro ⟨i, hi, hne⟩
    exact hne (hq.agree i hi)
  have high : LagLt (isConnectedSkew_rotate hA) (isConnectedSkew_rotate hB) (q + 1) := by
    rw [key (q + 1) hq']
    exact ⟨q, by omega, hq.differ⟩
  have agree : ∀ i < q, uA (isConnectedSkew_rotate hB) i = uA (isConnectedSkew_rotate hA) i :=
    fun i hi => by_contra fun hne => low ⟨i, hi, hne⟩
  refine ⟨by rw [span_rotate]; exact hq', agree, fun he => ?_⟩
  obtain ⟨i, hi, hne⟩ := high
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
  · exact hne (agree i hi')
  · exact hne he

/-- The height of the turn at `k` is the height at `N - 1 - k`. -/
theorem heightB_rotate (hA : IsConnectedSkew A) {k : ℕ} (hk : k < span A) :
    heightB (rotate A) k = heightB A (span A - 1 - k) := by
  have cA := closedWord_wordX_wordY hA
  have h0 : wordHeight (wordX A) (wordY A) (span A) = 0 := cA.height_span
  set c : ℕ → ℤ := fun i => wordY A i - wordX A i with hc
  have e : heightB (rotate A) k = ∑ i ∈ Finset.range (k + 1), -c (span A - i) := by
    unfold heightB wordHeight
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiN : i ≤ span A := by have := Finset.mem_range.mp hi; omega
    have hX := word_rotate hA .X hiN
    have hY := word_rotate hA .Y hiN
    change wordX (rotate A) i = wordY A (span A - i) at hX
    change wordY (rotate A) i = wordX A (span A - i) at hY
    rw [hX, hY, hc]; ring
  have split : ∑ i ∈ Finset.range (span A + 1), c i
      = ∑ i ∈ Finset.range (span A - k), c i
        + ∑ i ∈ Finset.range (k + 1), c (span A - i) := by
    rw [show span A + 1 = (span A - k) + (k + 1) by omega, Finset.sum_range_add]
    congr 1
    rw [← Finset.sum_range_reflect (fun i => c (span A - i)) (k + 1)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    congr 1
    omega
  have h1 : ∑ i ∈ Finset.range (span A + 1), c i = 0 := h0
  have h2 : heightB A (span A - 1 - k) = ∑ i ∈ Finset.range (span A - k), c i := by
    unfold heightB wordHeight
    rw [show span A - 1 - k + 1 = span A - k by omega]
  rw [e, h2, Finset.sum_neg_distrib]
  omega

end SkewExistenceAyb.Induction
