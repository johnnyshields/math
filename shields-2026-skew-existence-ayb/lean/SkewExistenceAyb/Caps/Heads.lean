/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Caps.Labels
import SkewExistenceAyb.Boundary.Active
import SkewExistenceAyb.Boundary.Pivot

/-!
# The two weak heads of `lem:cap-input`

The row of the contrast at the lag, the union and intersection of the weak heads at `t` and at
`n - t`, and the reversal of their order.  Here `n = N - c`, so `n - t = N - (t + c)`.
-/

namespace SkewExistenceAyb.Caps

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.Layers Finset Matrix
open PowerSeries (coeff X)

variable {F G P : Diagram} {N t c : ℕ}

/-- Inputs of `F` below the lag do not involve a letter of index at least `t + c`. -/
theorem dh_uA_low {A P : Diagram} (hA : IsConnectedSkew A) (hP : IsConnectedSkew P)
    (C : Cap A P t c) {ℓ : ℕ+} (hℓ : t + c ≤ (ℓ : ℕ)) {k : ℕ} (hk : k < t) :
    dh ℓ (uA hA k) = 0 := by
  obtain ⟨w, low, -, value⟩ := cap_solve hA hP C
  rw [value k (by omega), low k hk, mul_zero, add_zero]
  exact dh_uA hP (by rw [C.span_P]; exact hℓ) k

theorem uA_agree {A P : Diagram} (hA : IsConnectedSkew A) (hP : IsConnectedSkew P)
    (C : Cap A P t c) {k : ℕ} (hk : k < t) : uA hA k = uA hP k := by
  obtain ⟨w, low, -, value⟩ := cap_solve hA hP C
  rw [value k (by omega), low k hk, mul_zero, add_zero]

/-- The coefficient of `∂_{h_ℓ} log U_A` at a degree below which `U_A` misses the letter. -/
theorem coeff_qS_of_low {A : Diagram} (hA : IsConnectedSkew A) {ℓ : ℕ+} {p : ℕ}
    (low : ∀ j < p, dh ℓ (uA hA j) = 0) : coeff p (qS hA ℓ) = dh ℓ (uA hA p) := by
  have c0 : PowerSeries.constantCoeff (uS hA)⁻¹ = 1 := by
    rw [PowerSeries.constantCoeff_inv, uS, PowerSeries.constantCoeff_mk, uA_zero, inv_one]
  unfold qS
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
    sum_eq_zero fun j hj => by
      rw [mem_range] at hj
      rw [dS, PowerSeries.coeff_mk, uS, PowerSeries.coeff_mk, low j hj, zero_mul], zero_add,
    Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, c0, mul_one, dS,
    PowerSeries.coeff_mk, uS, PowerSeries.coeff_mk]

/-! ### The row of the contrast at the lag -/

/-- **The row of the contrast at the lag.**  With a true lag `t` and the two cut heads, row `t` of
the contrast starts at column `n - t` with a nonzero entry: it is the first support at total `n`,
and the last input of `S[t]` is `t + c`. -/
theorem row_lag (h : Coequal F G N) (hP : IsConnectedSkew P) (capF : Cap F P t c)
    (capG : Cap G P t c) (room : t + c < N) (lag : uA h.left t ≠ uA h.right t) :
    (∀ a < N - (t + c), ent h.xM t a = 0) ∧ ent h.xM t (N - (t + c)) ≠ 0 := by
  have ht := capF.pos
  obtain ⟨wF, lF, cF, vF⟩ := cap_solve h.left hP capF
  obtain ⟨wG, lG, cG, vG⟩ := cap_solve h.right hP capG
  set α := wG t - wF t with hα
  have diff : uA h.right t - uA h.left t = α * chi hP := by
    rw [vG t (by omega), vF t (by omega), hα]; ring
  have α0 : α ≠ 0 := by
    intro z
    rw [z, zero_mul, sub_eq_zero] at diff
    exact lag diff.symm
  have const : ∀ ℓ : ℕ+, t + c ≤ (ℓ : ℕ) → dh ℓ α = 0 := fun ℓ hℓ => by
    have hc : c < (ℓ : ℕ) := by omega
    rw [hα, sub_eq_add_neg, dh_add, dh_neg, cG ℓ hc t (by omega), cF ℓ hc t (by omega), neg_zero,
      add_zero]
  have row : ∀ ℓ : ℕ+, t + c ≤ (ℓ : ℕ) → (ℓ : ℕ) ≤ N →
      α * dh ℓ (chi hP) = ∑ a ∈ range (N - ℓ + 1),
        ent h.xM t a * coeff (N - ℓ - a) (wS h.left) := by
    intro ℓ hℓ hℓN
    have r := h.log_row ℓ hℓN (i := t) (by omega)
    have low : ∀ i < t, uA h.left i = uA h.right i := fun i hi => by
      rw [uA_agree h.left hP capF hi, uA_agree h.right hP capG hi]
    rw [coeff_qS_sub h.left h.right low, diff, dh_mul, const ℓ hℓ, zero_mul, zero_add] at r
    exact r
  have w0 : coeff 0 (wS h.left) = 1 := by
    rw [coeff_wS, pairedW, sum_range_one, uA_zero, uA_zero, mul_one]
  have zero : ∀ a < N - (t + c), ent h.xM t a = 0 := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      intro ha
      obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ+, (ℓ : ℕ) = N - a := ⟨⟨N - a, by omega⟩, rfl⟩
      have r := row ℓ (by omega) (by omega)
      rw [show N - (ℓ : ℕ) = a by omega, sum_range_succ, Nat.sub_self, w0, mul_one,
        sum_eq_zero fun b hb => by
          rw [mem_range] at hb
          rw [ih b hb (by omega), zero_mul], zero_add,
        dh_chi hP (by rw [capF.span_P]; omega),
        if_neg (by rw [capF.span_P]; omega), mul_zero] at r
      exact r.symm
  refine ⟨zero, fun z => ?_⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ+, (ℓ : ℕ) = t + c := ⟨⟨t + c, by omega⟩, rfl⟩
  have r := row ℓ (by omega) (by omega)
  rw [hℓ, sum_range_succ, Nat.sub_self, w0, mul_one, z,
    sum_eq_zero fun b hb => by
      rw [mem_range] at hb
      rw [zero b hb, zero_mul], add_zero,
    dh_chi hP (by rw [capF.span_P]; omega), if_pos (by rw [capF.span_P]; omega),
    mul_one] at r
  exact α0 r

/-! ### The intersection of the heads is the end piece -/

/-- The labels of the end piece are the common labels of the two heads. -/
theorem labels_inter {F G P : Diagram} (hF : IsConnectedSkew F) (hG : IsConnectedSkew G)
    (hP : IsConnectedSkew P) (capF : Cap F P t c) (capG : Cap G P t c)
    (one : ∑ i ∈ range (c + 1), gain F G (t + i) = 1) :
    labels P t c = labels F t c ∩ labels G t c := by
  have ht := capF.pos
  have sF := capF.span_F
  have sG := capG.span_F
  have sP := capF.span_P
  have cF := card_head hF (p := t) (c := c) ht sF.le capF.cut_before capF.cut_after
  have cI : (labels F t c ∩ labels G t c).card = c := by
    have cG := card_head hG (p := t) (c := c) ht sG.le capG.cut_before capG.cut_after
    have g := sum_gain F G t c
    rw [one] at g
    have s := card_sdiff_add_card_inter (labels G t c) (labels F t c)
    rw [← g, cG, inter_comm] at s
    omega
  have cP : (labels P t c).card = c := by
    have bal := height_interval hP (a := t) (e := c) ht (by omega)
    have cw := closedWord_wordX_wordY hP
    have e0 : heightB P (t + c) = 0 := sP ▸ cw.height_span
    have e1 : heightB P (t - 1) = 1 := by
      rw [← capF.cut_before]
      unfold heightB wordHeight
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [(capF.agree i (by omega)).1, (capF.agree i (by omega)).2]
    rw [e0, e1] at bal
    have := card_labels P t c
    omega
  refine eq_of_subset_of_card_le ?_ (by omega)
  have sub : ∀ {A : Diagram}, Cap A P t c → labels P t c ⊆ labels A t c := by
    intro A C q hq
    obtain ⟨i, b⟩ := q
    have hi : i ≤ c := le_of_mem_labels hq
    cases b
    · rw [mem_labels_false] at hq ⊢
      refine ⟨hi, fun h => hq.2 ?_⟩
      rcases hi.lt_or_eq with lt | rfl
      · exact C.tests (t + i) (by omega) (by omega) h
      · unfold boundaryX
        rw [mem_filter, mem_range, sP]
        refine ⟨by omega, ?_⟩
        rw [← sP]
        exact (closedWord_wordX_wordY hP).cap_span.2
    · rw [mem_labels_true] at hq ⊢
      exact ⟨hi, C.inputs _ hq.2⟩
  exact subset_inter (sub capF) (sub capG)

/-! ### The rows of the contrast which vanish by themselves -/

/-- Inputs of `F` through `t + c` do not involve a letter of index above `t + c`. -/
theorem dh_uA_high {A P : Diagram} (hA : IsConnectedSkew A) (hP : IsConnectedSkew P)
    (C : Cap A P t c) {ℓ : ℕ+} (hℓ : t + c < (ℓ : ℕ)) {k : ℕ} (hk : k ≤ t + c) :
    dh ℓ (uA hA k) = 0 := by
  obtain ⟨w, -, cw, value⟩ := cap_solve hA hP C
  have sP := C.span_P
  rw [value k hk, dh_add, dh_mul, dh_uA hP (by omega), cw ℓ (by omega) k hk,
    dh_chi hP (by omega), ite_eq_right (by omega)]
  simp

/-- A row of the contrast is zero before column `M` when the log derivatives which see only
those columns vanish on it. -/
theorem ent_zero_of_qS (h : Coequal F G N) {i : ℕ} (hi : i ≤ N) {M : ℕ} (hM : M ≤ N)
    (z : ∀ ℓ : ℕ+, (ℓ : ℕ) ≤ N → N - (ℓ : ℕ) < M →
      coeff i (qS h.right ℓ) - coeff i (qS h.left ℓ) = 0) :
    ∀ a < M, ent h.xM i a = 0 := by
  have w0 : coeff 0 (wS h.left) = 1 := by
    rw [coeff_wS, pairedW, sum_range_one, uA_zero, uA_zero, mul_one]
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro ha
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ+, (ℓ : ℕ) = N - a := ⟨⟨N - a, by omega⟩, rfl⟩
    have r := h.log_row ℓ (by omega) (i := i) hi
    rw [z ℓ (by omega) (by omega), show N - (ℓ : ℕ) = a by omega, sum_range_succ, Nat.sub_self,
      w0, mul_one, sum_eq_zero fun b hb => by
        rw [mem_range] at hb
        rw [ih b hb (by omega), zero_mul], zero_add] at r
    exact r.symm

/-- The rows of the contrast below the lag vanish. -/
theorem rows_below (h : Coequal F G N) (hP : IsConnectedSkew P) (capF : Cap F P t c)
    (capG : Cap G P t c) (room : t + c < N) : ∀ a < t, ∀ b < N, ent h.xM a b = 0 := by
  intro a ha
  refine ent_zero_of_qS h (by omega) le_rfl fun ℓ _ _ => ?_
  rw [coeff_qS_sub h.left h.right (fun i hi => by
      rw [uA_agree h.left hP capF (by omega), uA_agree h.right hP capG (by omega)]),
    uA_agree h.left hP capF ha, uA_agree h.right hP capG ha, sub_self, dh_zero]

/-- The rows `t + i`, `i ≤ c`, of the contrast vanish before column `n - t`; in particular the
diagonal entries `Y_{t+i,n-t-i}`, `0 < i`, are zero. -/
theorem rows_heads (h : Coequal F G N) (hP : IsConnectedSkew P) (capF : Cap F P t c)
    (capG : Cap G P t c) (room : t + c < N) :
    ∀ i ≤ c, ∀ a < N - (t + c), ent h.xM (t + i) a = 0 := by
  intro i hi
  refine ent_zero_of_qS h (by omega) (Nat.sub_le _ _) fun ℓ _ hℓ => ?_
  have high : ℓ.val > t + c := by change t + c < (ℓ : ℕ); omega
  have zero : ∀ {A : Diagram} (hA : IsConnectedSkew A), Cap A P t c →
      coeff (t + i) (qS hA ℓ) = 0 := fun hA C => by
    rw [coeff_qS_of_low hA fun j hj => dh_uA_high hA hP C high (by omega),
      dh_uA_high hA hP C high (by omega)]
  rw [zero h.right capG, zero h.left capF, sub_self]

/-! ### The union of the heads -/

/-- **The stopped union of the two heads.**  It is a word of span `c + 1` whose mask is the union
of the two masks and whose input is `T U_F` through `c`, where `T` is the response
`Y_{t+i,n-t} / Y_{t,n-t}`. -/
theorem union_word (h : Coequal F G N) (hP : IsConnectedSkew P) (capF : Cap F P t c)
    (capG : Cap G P t c) (ct : c < t) (room : t + c < N)
    (lag : ∀ k < t, uA h.right k = uA h.left k) (lead : ent h.xM t (N - (t + c)) ≠ 0)
    (one : ∑ i ∈ range (c + 1), gain F G (t + i) = 1) :
    ∃ (W : Diagram) (hW : IsConnectedSkew W), span W = c + 1 ∧
      labels W 0 c = labels F t c ∪ labels G t c ∧
      ∀ k ≤ c, uA hW k = coeff k (PowerSeries.mk (fun i =>
        ent h.xM (t + i) (N - (t + c)) / ent h.xM t (N - (t + c))) * uS h.left) := by
  have ht := capF.pos
  have sF := capF.span_F
  have sG := capG.span_F
  set ℓ : ℕ+ := ⟨t + c, by omega⟩ with hℓ
  have hℓv : (ℓ : ℕ) = t + c := rfl
  set B := ent h.xM t (N - (t + c)) with hB
  set T : PowerSeries HField := PowerSeries.mk fun i => ent h.xM (t + i) (N - (t + c)) / B with hT
  have T0 : coeff 0 T = 1 := by
    rw [hT, PowerSeries.coeff_mk, add_zero, ← hB, div_self lead]
  have w0 : coeff 0 (wS h.left) = 1 := by
    rw [coeff_wS, pairedW, sum_range_one, uA_zero, uA_zero, mul_one]
  have cut : ∀ k < t, coeff k (qS h.left ℓ) = 0 := fun k hk => by
    rw [coeff_qS_of_low h.left fun j hj => dh_uA_low h.left hP capF (by omega) (by omega),
      dh_uA_low h.left hP capF (by omega) hk]
  have low : ∀ k < t, coeff k (qS h.right ℓ - qS h.left ℓ) = 0 := fun k hk => by
    rw [map_sub, coeff_qS_sub h.left h.right fun i hi => (lag i (by omega)).symm, lag k hk,
      sub_self, dh_zero]
  have series : ∀ i ≤ c, coeff (t + i) (qS h.right ℓ - qS h.left ℓ) = B * coeff i T := by
    intro i hi
    have r := h.log_row ℓ (by omega) (i := t + i) (by omega)
    rw [map_sub, r, hℓv, sum_range_succ, Nat.sub_self, w0, mul_one, sum_eq_zero fun a ha => by
      rw [mem_range] at ha
      rw [rows_heads h hP capF capG room i hi a ha, zero_mul], zero_add, hT, PowerSeries.coeff_mk,
      mul_div_cancel₀ _ lead]
  have head : ¬(t ∈ boundaryX F ∧ t ∈ boundaryX G) := by
    rintro ⟨x, y⟩
    obtain ⟨q, q0, -, -, test⟩ := deriv_solution h.left h.right t t c c ℓ hℓv B T lead
      T0 ct lag cut low series
    have e := test 0 (by omega) x (by omega) y (by omega)
    rw [heat, sum_range_one, q0, mul_one] at e
    exact one_ne_zero ((show hK (0 - 0) = 1 by simp [hK]).symm.trans e)
  obtain ⟨W, hW, sW, -, wY, wX, wu⟩ := stopped_power_weak h.left h.right t t c c c ℓ hℓv B T lead
    T0 ct lag cut low series le_rfl le_rfl (by omega) sF capG.span_F capF.cut_before
    capF.cut_after one (fun i h1 h2 => absurd h1 (not_lt.2 h2))
  refine ⟨W, hW, sW, ?_, wu⟩
  ext ⟨i, b⟩
  rw [mem_union]
  cases b
  · rw [mem_labels_false, mem_labels_false, mem_labels_false, zero_add, ← and_or_left]
    refine and_congr_right fun hi => ?_
    rcases Nat.eq_zero_or_pos i with rfl | i0
    · have z : 0 ∉ boundaryX W := by
        unfold boundaryX
        rw [mem_filter, wordX_zero]
        exact fun c' => zero_ne_one c'.2
      rw [add_zero, iff_true_intro z, true_iff]
      exact not_and_or.1 head
    · rw [wX i i0 hi, not_and_or]
  · rw [mem_labels_true, mem_labels_true, mem_labels_true, zero_add, ← and_or_left]
    exact and_congr_right fun hi => wY i hi

/-- **The union of the two weak heads.**  When the response `Y_{t+i,n-t}`, `0 < i ≤ c`, vanishes,
the union of the masks is the mask of the initial fragment. -/
theorem labels_union (h : Coequal F G N) (hP : IsConnectedSkew P) (capF : Cap F P t c)
    (capG : Cap G P t c) (ct : c < t) (room : t + c < N)
    (lag : ∀ k < t, uA h.right k = uA h.left k) (lead : ent h.xM t (N - (t + c)) ≠ 0)
    (response : ∀ i, 0 < i → i ≤ c → ent h.xM (t + i) (N - (t + c)) = 0)
    (one : ∑ i ∈ range (c + 1), gain F G (t + i) = 1) :
    labels F t c ∪ labels G t c = labels F 0 c := by
  have sF := capF.span_F
  obtain ⟨W, hW, sW, e, wu⟩ := union_word h hP capF capG ct room lag lead one
  rw [← e]
  refine labels_of_uA_eq hW h.left (by omega) (by omega) fun k hk => ?_
  have T1 : ∀ j < c + 1, coeff j (PowerSeries.mk (fun i =>
      ent h.xM (t + i) (N - (t + c)) / ent h.xM t (N - (t + c))) - 1) = 0 := by
    intro j hj
    rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    split_ifs with j0
    · rw [j0, add_zero, div_self lead, sub_self]
    · rw [response j (by omega) (by omega), zero_div, sub_self]
  have d := (PowerSeries.X_pow_dvd_iff.2 T1).mul_right (uS h.left)
  have z := PowerSeries.X_pow_dvd_iff.1 d k (by omega)
  rw [sub_mul, one_mul, map_sub, sub_eq_zero] at z
  rw [wu k hk, z, uS, PowerSeries.coeff_mk]

/-- Conversely the response vanishes when the union is the initial mask. -/
theorem response_of_union (h : Coequal F G N) (hP : IsConnectedSkew P) (capF : Cap F P t c)
    (capG : Cap G P t c) (ct : c < t) (room : t + c < N)
    (lag : ∀ k < t, uA h.right k = uA h.left k) (lead : ent h.xM t (N - (t + c)) ≠ 0)
    (one : ∑ i ∈ range (c + 1), gain F G (t + i) = 1)
    (union : labels F t c ∪ labels G t c = labels F 0 c) :
    ∀ i, 0 < i → i ≤ c → ent h.xM (t + i) (N - (t + c)) = 0 := by
  intro i i0 ic
  have sF := capF.span_F
  obtain ⟨W, hW, sW, e, wu⟩ := union_word h hP capF capG ct room lag lead one
  have cutW : heightB W c = 1 := by
    have cw := closedWord_wordX_wordY hW
    have e0 := cw.height_span
    rw [sW] at e0
    have last := cw.cap_span
    rw [sW] at last
    rw [wordHeight_succ, last.1, last.2] at e0
    unfold heightB
    omega
  have same := uA_eq_of_labels hW h.left (c := c) (by omega) (by omega) cutW (e.trans union)
  have d : X ^ (c + 1) ∣ (PowerSeries.mk (fun i =>
      ent h.xM (t + i) (N - (t + c)) / ent h.xM t (N - (t + c))) - 1) * uS h.left :=
    PowerSeries.X_pow_dvd_iff.2 fun k hk => by
      rw [sub_mul, one_mul, map_sub, ← wu k (by omega), same k (by omega), uS,
        PowerSeries.coeff_mk, sub_self]
  have d' := d.mul_right (uS h.left)⁻¹
  rw [mul_assoc, PowerSeries.mul_inv_cancel _ (uS_ne_zero h.left), mul_one] at d'
  have z := PowerSeries.X_pow_dvd_iff.1 d' i (by omega)
  rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one, ite_eq_right (by omega), sub_zero,
    div_eq_zero_iff] at z
  exact z.resolve_right lead

end SkewExistenceAyb.Caps
