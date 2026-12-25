/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.SortForm.Layout
import SkewExistenceAyb.Grids.Minimal
import SkewExistenceAyb.Grids.ShortenAux
import SkewExistenceAyb.Boundary.CutWindowBridge
import SkewExistenceAyb.PhaseCoords.SortOperator

/-!
# From balanced padding to an actual connected sort

`subsec:sort` and `subsec:reverse-sort`. The padding preserves the support of the age multiplier,
and an unchanged difference in the first aligned age witnesses the retained lag after a sort.
The common chart of the sorted pair is a separate conclusion of the minimal-counterexample argument.
-/

set_option linter.style.longFile 1700

namespace SkewExistenceAyb.PhaseCoords.SortForm
open PowerSeries Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Grids
open SkewExistenceAyb.Induction SkewExistenceAyb.Classification
/-- The first supported shift is the lag. -/
theorem lag_of_first_supported {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    {j : ℕ} (j0 : 0 < j) (jN : j < span A) (hj : coeff j (ratio hA hB) ≠ 0)
    (low : ∀ i, 0 < i → i < j → coeff i (ratio hA hB) = 0) : IsLag hA hB j := by
  have cz : ∀ i < j, coeff i (ratio hA hB - 1) = 0 := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | h
    · rw [map_sub, constantCoeff_ratio, coeff_one]
      simp
    · rw [map_sub, coeff_one, ite_eq_right h.ne', low i h hi, sub_self]
  have prod (i : ℕ) : coeff i ((ratio hA hB - 1) * mk (uA hA)) = uA hB i - uA hA i := by
    rw [sub_mul, ratio_mul, one_mul, map_sub, coeff_mk, coeff_mk]
  refine ⟨jN, ?_, ?_⟩
  · intro i hi
    rw [← sub_eq_zero, ← prod, mul_comm, coeff_mul_of_vanishing (fun k hk => cz k (hk.trans hi)),
      cz i hi, mul_zero]
  · intro zero
    have h := coeff_mul_of_vanishing (G := mk (uA hA)) cz
    rw [mul_comm, prod, constantCoeff_mk, uA_zero, one_mul, map_sub, coeff_one,
      ite_eq_right j0.ne', sub_zero, zero, sub_self] at h
    exact hj h.symm

/-- A common cut gives a lower bound on the lag. A differing bit gives an upper bound; if no
grid boundary strictly between them is a cut, the lower bound is the lag. -/
theorem lag_of_cut_and_grid_difference {A B : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (co : cellSchur A = cellSchur B) {q j k : ℕ}
    (j0 : 0 < j) (jN : j < span A) (kN : k < span A)
    (agreeWords : ∀ i < j, wordX B i = wordX A i ∧ wordY B i = wordY A i)
    (cut : heightB A (j - 1) = 1) (grid : ∀ n ≤ span A, ¬q ∣ n → coeff n (ratio hA hB) = 0)
    (noCuts : ∀ n, q ∣ n → j < n → n ≤ k → heightB A (n - 1) ≠ 1)
    (diff : ∃ l, bit A l k ≠ bit B l k) : IsLag hA hB j := by
  have sAB := (coequal_invariants hA hB co).1
  have agree : ∀ i < j, uA hB i = uA hA i := fun i hi =>
    uA_eq_of_cut hA hB (by omega) (sAB ▸ (show j - 1 < span A by omega)) cut
      (fun n hn => agreeWords n (by omega)) i (by omega)
  have hne : ¬IsTranslate A B := by
    rintro ⟨t, rfl⟩
    obtain ⟨l, h⟩ := diff
    cases l
    · exact h (by change 1 - wordX A k = 1 - wordX _ k; rw [wordX_translate hA t kN.le])
    · exact h (wordY_translate hA t kN.le).symm
  obtain ⟨d, d0, dN, hd, du, dl⟩ := exists_first_coeff_ratio hA hB co hne
  have jd : j ≤ d := by by_contra! z; exact du (agree d z)
  have qd : q ∣ d := not_not.mp fun h => hd (grid d dN.le h)
  have dk : d ≤ k := by
    by_contra! z
    have eq := word_eq_of_lt_lag hA hB sAB ⟨dN, dl, du⟩ z
    obtain ⟨l, h⟩ := diff
    cases l
    · apply h
      change 1 - wordX A k = 1 - wordX B k
      rw [eq.1]
    · exact h eq.2.symm
  have eq : d = j := by
    by_contra z
    exact noCuts d qd (by omega) dk (cutAtLag A B hA hB co d ⟨dN, dl, du⟩)
  exact eq ▸ ⟨dN, dl, du⟩
private theorem padded_block_height (C A : Diagram) (p J t v n : ℕ)
    (L : List (Option (Label × ℕ))) (nd : L.reduceOption.Nodup) (hlen : J + L.length ≤ n)
    (bits : ∀ l s, s < n → bit A l (v + s) = padBit C p J L l t s) :
    heightTo A (v + n) - heightTo A v =
      2 * J + L.length + ∑ x ∈ L.reduceOption.toFinset, bit C x.1 (p * t + x.2) - n := by
  classical
  unfold heightTo
  rw [sum_range_add, add_sub_cancel_left]
  have block : ∀ s < n, wordY A (v + s) - wordX A (v + s) =
      blockInc J L.length (fun i => (L[i]?.join).elim 0 (fun x => bit C x.1 (p * t + x.2))) s := by
    intro s hs
    have h := padBit_inc C p J L t s
    rw [← bits .Y s hs, ← bits .X s hs] at h
    change wordY A (v + s) + (1 - wordX A (v + s)) - 1 = _ at h
    linear_combination h
  rw [sum_congr rfl fun s hs => block s (mem_range.1 hs)]
  nth_rw 1 [← Nat.add_sub_of_le hlen]
  rw [sum_blockInc_falls, sum_items L nd, Nat.cast_sub hlen]
  push_cast
  ring
private theorem same_padding_heights {C A : Diagram} {p q F M w : ℕ}
    (wp : w < p) (Fq : F < q)
    (LF LS : List (Option (Label × ℕ))) (ndF : LF.reduceOption.Nodup)
    (ndS : LS.reduceOption.Nodup) (roomF : 2 * p + 1 + LF.length < F)
    (roomS : F + (2 * p + 1 + LS.length) < q)
    (subF : LF.reduceOption.toFinset ⊆ fullSlots w)
    (subS : LS.reduceOption.toFinset ⊆ shortSlots p w) (const : Label → ℕ → ℤ)
    (constF : ∀ t ≤ M, ∀ x ∈ fullSlots w \ LF.reduceOption.toFinset,
      bit C x.1 (p * t + x.2) = const x.1 x.2)
    (constS : ∀ t < M, ∀ x ∈ shortSlots p w \ LS.reduceOption.toFinset,
      bit C x.1 (p * t + x.2) = const x.1 x.2)
    (lenF : (F : ℤ) = 2 * (2 * (p : ℤ) + 1) + LF.length + (w + 1 : ℕ) -
      ∑ x ∈ fullSlots w \ LF.reduceOption.toFinset, const x.1 x.2)
    (lenS : (q : ℤ) - F = 2 * (2 * (p : ℤ) + 1) + LS.length + ((p : ℤ) - 1 - w) -
      ∑ x ∈ shortSlots p w \ LS.reduceOption.toFinset, const x.1 x.2)
    (full : ∀ t ≤ M, ∀ l s, s < F →
      bit A l (q * t + s) = padBit C p (2 * p + 1) LF l t s)
    (short : ∀ t < M, ∀ l s, F + s < q →
      bit A l (q * t + (F + s)) = padBit C p (2 * p + 1) LS l t s) :
    (∀ t ≤ M, heightTo A (q * t) = heightTo C (p * t)) ∧
      ∀ t ≤ M, heightTo A (q * t + F) = heightTo C (p * t + (w + 1)) := by
  classical
  have f (t : ℕ) (ht : t ≤ M) :
      heightTo A (q * t + F) - heightTo A (q * t) =
        heightTo C (p * t + (w + 1)) - heightTo C (p * t) := by
    rw [padded_block_height C A p _ t _ F LF ndF roomF.le (full t ht),
      heightTo_full, ← sum_sdiff subF, sum_congr rfl (constF t ht), lenF]
    push_cast
    ring
  have s (t : ℕ) (ht : t < M) :
      heightTo A (q * (t + 1)) - heightTo A (q * t + F) =
        heightTo C (p * (t + 1)) - heightTo C (p * t + (w + 1)) := by
    have e : q * t + F + (q - F) = q * (t + 1) := by rw [mul_add, mul_one, add_assoc]; omega
    rw [← e, padded_block_height C A p (2 * p + 1) t _ (q - F) LS ndS (by omega) (fun l u hu => by
      rw [add_assoc]
      exact short t ht l u (by omega)), heightTo_short C wp, ← sum_sdiff subS,
      sum_congr rfl (constS t ht), Nat.cast_sub Fq.le, lenS]
    push_cast
    ring
  have E : ∀ t ≤ M, heightTo A (q * t) = heightTo C (p * t) := by
    intro t
    induction t with
    | zero => intro _; simp [heightTo]
    | succ t ih =>
      intro ht
      have e := ih (by omega)
      have hh := f t (by omega)
      have ee := s t (by omega)
      linarith
  exact ⟨E, fun t ht => by linarith [E t ht, f t ht]⟩
/-- The actual balanced padding, with its original and padded age coordinates. -/
structure SortPadding (N p : ℕ) (C C' : Diagram)
    (LF LS : List (Option (Label × ℕ))) where
  q : ℕ
  F : ℕ
  A : Diagram
  B : Diagram
  counterexample : Counterexample N A B q
  fullRoom : 2 * p + 1 + LF.length < F
  shortRoom : F + (2 * p + 1 + LS.length) < q
  spanA : span A = q * (span C / p) + (F - 1)
  spanB : span B = span A
  fullBits : ∀ l t s, s < F → q * t + s ≤ span A →
    bit A l (q * t + s) = padBit C p (2 * p + 1) LF l t s ∧
    bit B l (q * t + s) = padBit C' p (2 * p + 1) LF l t s
  shortBits : ∀ l t s, F + s < q → q * t + (F + s) ≤ span A →
    bit A l (q * t + (F + s)) = padBit C p (2 * p + 1) LS l t s ∧
    bit B l (q * t + (F + s)) = padBit C' p (2 * p + 1) LS l t s
  ageHeight : ∀ t ≤ span C / p,
    heightTo A (q * t) = heightTo C (p * t) ∧ heightTo B (q * t) = heightTo C' (p * t)
  fullHeight : ∀ t ≤ span C / p,
    heightTo A (q * t + F) = heightTo C (p * t + (span C % p + 1)) ∧
      heightTo B (q * t + F) = heightTo C' (p * t + (span C % p + 1))

/-- Produce the actual padded words, their exact coarse pitch and their retained lag in ages. -/
theorem exists_sortPadding {N p : ℕ} {C C' : Diagram} (h : Counterexample N C C' p)
    (LF LS : List (Option (Label × ℕ)))
    (ndF : LF.reduceOption.Nodup) (ndS : LS.reduceOption.Nodup)
    (memF : ∀ x, some x ∈ LF ↔ x ∈ varying C C' p ∧ x.2 ≤ span C % p)
    (memS : ∀ x, some x ∈ LS ↔ x ∈ varying C C' p ∧ span C % p < x.2) :
    ∃ P : SortPadding N p C C' LF LS, ∃ a, IsLag h.left h.right (p * a) ∧
      IsLag P.counterexample.left P.counterexample.right (P.q * a) := by
  classical
  have p0 : 0 < p := by have := h.one_lt; omega
  have M0 := h.blocks_pos
  have oneF : ∀ x, some x ∈ LF → x.2 ≤ span C % p := fun x hx => ((memF x).1 hx).2
  have oneS : ∀ x, some x ∈ LS → span C % p < x.2 ∧ x.2 < p := fun x hx =>
    ⟨((memS x).1 hx).2, (mem_varying.1 ((memS x).1 hx).1).1⟩
  have fixed : ∀ l r, r < p → some (l, r) ∉ LF → some (l, r) ∉ LS →
      (bit C l r = 0 ∨ bit C l r = 1) ∧ ∀ t, p * t + r ≤ span C →
        bit C l (p * t + r) = bit C l r ∧ bit C' l (p * t + r) = bit C l r := by
    intro l r hr hf hs
    have con : SlotConstant C C' p (l, r) := by
      by_contra nc
      have v := mem_varying.2 ⟨hr, nc⟩
      rcases le_or_gt r (span C % p) with le | gt
      · exact hf ((memF _).2 ⟨v, le⟩)
      · exact hs ((memS _).2 ⟨v, gt⟩)
    obtain ⟨b, hb⟩ := con
    have e : bit C l r = b := by simpa using (hb 0 (Nat.zero_le _)).1
    have rp : r ≤ span C := by
      have le := (Nat.le_div_iff_mul_le p0).1 (show 1 ≤ span C / p by omega)
      omega
    refine ⟨PhaseCoords.bit_binary h.left l rp, fun t ht => ?_⟩
    rw [e]
    exact hb t ((age_le_horizon p0 hr M0).2 ht)
  obtain ⟨q, F, A, B, hA, hB, F0, Fq, roomF, roomS, lenF, lenS, sA, sB, bF, bS, co, ne,
    support, grid, template⟩ := exists_padded_formula h.left h.right h.coequal h.nonliteral p0
      h.grid LF LS ndF ndS oneF oneS (fun l r => bit C l r) fixed
  have q0 : 0 < q := by omega
  have blocks : span A / q = span C / p := by
    rw [sA, Nat.mul_add_div q0, Nat.div_eq_of_lt (by omega : F - 1 < q), add_zero]
  have div : gridDivisor hA hB = q := by
    have qdvd : q ∣ gridDivisor hA hB := dvd_gridDivisor fun j hj h' =>
      not_not.mp fun n => h' (grid j hj n)
    obtain ⟨m, eq⟩ := qdvd
    have dvd : p * m ∣ p := by
      conv_rhs => rw [← h.divisor]
      refine dvd_gridDivisor fun j hj hz => ?_
      rcases Nat.eq_zero_or_pos j with rfl | j0
      · exact dvd_zero _
      have ep : p ∣ j := not_not.mp fun n => hz (h.grid j hj n)
      obtain ⟨a, rfl⟩ := ep
      have aM : a ≤ span C / p := (Nat.le_div_iff_mul_le p0).2 (by rwa [mul_comm])
      have fit := Nat.mul_le_mul_left q aM
      have qa := gridDivisor_dvd (hA := hA) (hB := hB) (i := q * a)
        (Nat.mul_pos q0 (Nat.pos_of_mul_pos_left j0)) (by omega) (fun z => hz ((support a aM).1 z))
      rw [eq] at qa
      exact Nat.mul_dvd_mul_left p (Nat.dvd_of_mul_dvd_mul_left q0 qa)
    have : m ∣ 1 := Nat.dvd_of_mul_dvd_mul_left p0 (by simpa using dvd)
    rw [eq, Nat.dvd_one.1 this, mul_one]
  let CE : Counterexample N A B q := ⟨hA, hB, co, ne, div, by omega, blocks ▸ h.blocks,
    fun tm => h.noTemplate (template tm)⟩
  obtain ⟨j, j0, jN, hj, du, dl⟩ := exists_first_coeff_ratio h.left h.right h.coequal h.nonliteral
  obtain ⟨a, rfl⟩ := h.divisor ▸ gridDivisor_dvd j0 jN.le hj
  have aM : a ≤ span C / p := (Nat.le_div_iff_mul_le p0).2 (by rw [mul_comm]; exact jN.le)
  have qaN : q * a < span A := by
    have le := Nat.mul_le_mul_left q aM
    omega
  let M := span C / p
  let w := span C % p
  have wp : w < p := Nat.mod_lt _ p0
  have base : p * M + w = span C := Nat.div_add_mod _ _
  have subF : LF.reduceOption.toFinset ⊆ fullSlots w := fun x hx =>
    mem_fullSlots.2 (oneF x (List.reduceOption_mem_iff.1 (List.mem_toFinset.1 hx)))
  have subS : LS.reduceOption.toFinset ⊆ shortSlots p w := fun x hx =>
    mem_shortSlots.2 (oneS x (List.reduceOption_mem_iff.1 (List.mem_toFinset.1 hx)))
  have field (x : Label × ℕ)
      (bound : x.2 < p) (cF : x.2 ≤ w → x ∉ LF.reduceOption.toFinset)
      (cS : w < x.2 → x ∉ LS.reduceOption.toFinset) (t : ℕ) (ht : p * t + x.2 ≤ span C) :
      bit C x.1 (p * t + x.2) = bit C x.1 x.2 ∧ bit C' x.1 (p * t + x.2) = bit C x.1 x.2 := by
    have nf : some x ∉ LF := fun m => by
      have e := oneF x m
      exact cF e (List.mem_toFinset.2 (List.reduceOption_mem_iff.2 m))
    have ns : some x ∉ LS := fun m => by
      have e := (oneS x m).1
      exact cS e (List.mem_toFinset.2 (List.reduceOption_mem_iff.2 m))
    exact (fixed x.1 x.2 bound nf ns).2 t ht
  have cF (t : ℕ) (ht : t ≤ M) (x : Label × ℕ)
      (hx : x ∈ fullSlots w \ LF.reduceOption.toFinset) :=
    field x
      ((mem_fullSlots.1 (mem_sdiff.1 hx).1).trans_lt wp) (fun _ => (mem_sdiff.1 hx).2)
      (fun e => False.elim ((not_lt_of_ge (mem_fullSlots.1 (mem_sdiff.1 hx).1)) e)) t (by
        have r := mem_fullSlots.1 (mem_sdiff.1 hx).1
        have le := Nat.mul_le_mul_left p ht
        omega)
  have cS (t : ℕ) (ht : t < M) (x : Label × ℕ)
      (hx : x ∈ shortSlots p w \ LS.reduceOption.toFinset) :=
    field x (mem_shortSlots.1 (mem_sdiff.1 hx).1).2
      (fun e => False.elim ((not_le_of_gt (mem_shortSlots.1 (mem_sdiff.1 hx).1).1) e))
      (fun _ => (mem_sdiff.1 hx).2) t (by
        have r := (mem_shortSlots.1 (mem_sdiff.1 hx).1).2
        have le := Nat.mul_le_mul_left p (show t + 1 ≤ M by omega)
        rw [mul_add, mul_one] at le
        omega)
  have full (t : ℕ) (ht : t ≤ M) (l : Label) (s : ℕ) (hs : s < F) :=
    bF l t s hs (by
      have le : q * t ≤ q * (span C / p) := Nat.mul_le_mul_left q ht
      rw [sA]
      omega)
  have short (t : ℕ) (ht : t < M) (l : Label) (s : ℕ) (hs : F + s < q) :=
    bS l t s hs (by
      have le : q * (t + 1) ≤ q * (span C / p) :=
        Nat.mul_le_mul_left q (show t + 1 ≤ M by omega)
      rw [mul_add, mul_one] at le
      rw [sA]
      omega)
  have heightsA := same_padding_heights wp Fq LF LS ndF ndS roomF roomS subF subS
    (fun l r => bit C l r) (fun t ht x hx => (cF t ht x hx).1)
    (fun t ht x hx => (cS t ht x hx).1) lenF lenS (fun t ht l s hs => (full t ht l s hs).1)
    (fun t ht l s hs => (short t ht l s hs).1)
  have heightsB := same_padding_heights wp Fq LF LS ndF ndS roomF roomS subF subS
    (fun l r => bit C l r) (fun t ht x hx => (cF t ht x hx).2)
    (fun t ht x hx => (cS t ht x hx).2) lenF lenS (fun t ht l s hs => (full t ht l s hs).2)
    (fun t ht l s hs => (short t ht l s hs).2)
  refine ⟨⟨q, F, A, B, CE, roomF, roomS, sA, sB.trans sA.symm, bF, bS,
    (fun t ht => ⟨heightsA.1 t ht, heightsB.1 t ht⟩),
    (fun t ht => ⟨heightsA.2 t ht, heightsB.2 t ht⟩)⟩,
    a, ⟨jN, dl, du⟩, lag_of_first_supported hA hB (Nat.mul_pos q0 (Nat.pos_of_mul_pos_left j0)) qaN
      (fun z => hj ((support a aM).1 z)) ?_⟩
  intro i i0 hi
  by_cases qi : q ∣ i
  swap
  · exact grid i (hi.trans qaN).le qi
  obtain ⟨t, rfl⟩ := qi
  have ta : t < a := Nat.lt_of_mul_lt_mul_left hi
  have iz : p * t ≠ 0 := Nat.ne_of_gt (Nat.mul_pos p0 (Nat.pos_of_mul_pos_left i0))
  -- Compare the two normalized inputs below the old lag.
  have hz : coeff (p * t) (ratio h.left h.right - 1) = 0 := by
    have ht : p * t < p * a := Nat.mul_lt_mul_of_pos_left ta p0
    let U := mk (uA h.left)
    have prod : (X : HField⟦X⟧) ^ (p * a) ∣ (ratio h.left h.right - 1) * U := by
      refine X_pow_dvd_iff.mpr fun n hn => ?_
      rw [sub_mul, ratio_mul, one_mul, map_sub, coeff_mk, coeff_mk, dl n hn, sub_self]
    have cancel := prod.mul_right U⁻¹
    have un : U * U⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [U, constantCoeff_mk, uA_zero])
    rw [mul_assoc, un, mul_one, X_pow_dvd_iff] at cancel
    exact cancel _ ht
  rw [map_sub, coeff_one, ite_eq_right iz, sub_zero] at hz
  exact (support t (ta.le.trans aM)).2 hz
/-- The first age with a different occupied slot is determined by the two original words. -/
theorem exists_first_differing_age {C C' : Diagram} {p : ℕ} (hC : IsConnectedSkew C)
    (hC' : IsConnectedSkew C') (co : cellSchur C = cellSchur C')
    (ne : ¬IsTranslate C C') (p0 : 0 < p) :
    ∃ a, (∀ k < p * a, ∀ l, bit C l k = bit C' l k) ∧
      ∃ l r, r < p ∧ p * a + r < span C ∧ bit C l (p * a + r) ≠ bit C' l (p * a + r) := by
  classical
  have spanEq := (coequal_invariants hC hC' co).1
  have nonempty : ∃ k, k < span C ∧ ∃ l, bit C l k ≠ bit C' l k := by
    by_contra! hall
    refine ne (eq_translate_of_window_words hC hC' (p := span C) (w := 0)
      (span_pos hC) (by simp) (by simp [spanEq]) ?_ ?_)
    · intro k _ hk
      have hx := hall k hk .X
      change 1 - wordX C k = 1 - wordX C' k at hx
      exact ⟨by omega, hall k hk .Y⟩
    · intro k _ hk
      simp only [add_zero] at hk
      have hx := hall k hk .X
      change 1 - wordX C k = 1 - wordX C' k at hx
      exact ⟨by omega, hall k hk .Y⟩
  let k := Nat.find nonempty
  have hk := Nat.find_spec nonempty
  have kg : p * (k / p) + k % p = k := Nat.div_add_mod _ _
  refine ⟨k / p, fun i hi l => ?_, ?_⟩
  · by_contra nc
    exact Nat.find_min nonempty (show i < k by omega) ⟨by omega, l, nc⟩
  · obtain ⟨l, hl⟩ := hk.2
    exact ⟨l, k % p, Nat.mod_lt _ p0, kg.symm ▸ hk.1, kg.symm ▸ hl⟩

/-- The height at a complete-age boundary is unchanged by an equal-age two-slot sort. -/
theorem heightTo_eq_of_same_age_sort {A D : Diagram} {p r₁ r₂ : ℕ}
    (r₁p : r₁ < p) (r₂p : r₂ < p) (ne : r₁ ≠ r₂)
    (DX : ∀ k ≤ span A, bit D .X k = bit A .X k)
    (DY : ∀ k ≤ span A, bit D .Y k =
      if k < span A ∧ k % p = r₁ then min (bit A .Y k) (bit A .Y (k / p * p + r₂))
      else if k < span A ∧ k % p = r₂ then max (bit A .Y (k / p * p + r₁)) (bit A .Y k)
      else bit A .Y k) :
    ∀ t, p * t ≤ span A → heightTo D (p * t) = heightTo A (p * t) := by
  have p0 := Nat.zero_lt_of_lt r₁p
  have form : ∀ t r, r < p → (p * t + r) % p = r ∧ (p * t + r) / p = t := by
    intro t r hr
    rw [Nat.mul_comm p t, Nat.mul_add_mod', Nat.mod_eq_of_lt hr]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ p0, Nat.div_eq_of_lt hr, zero_add]
    exact ⟨rfl, rfl⟩
  have block (t : ℕ) (ht : p * t + p ≤ span A) :
      ∑ r ∈ range p, (bit D .Y (p * t + r) - bit A .Y (p * t + r)) = 0 := by
    let f (r : ℕ) := bit D .Y (p * t + r) - bit A .Y (p * t + r)
    change ∑ r ∈ range p, f r = 0
    have bits (r : ℕ) (hr : r < p) : bit D .Y (p * t + r) =
        if r = r₁ then min (bit A .Y (p * t + r)) (bit A .Y (p * t + r₂))
        else if r = r₂ then max (bit A .Y (p * t + r₁)) (bit A .Y (p * t + r))
        else bit A .Y (p * t + r) := by
      rw [DY _ (by omega), (form t r hr).1, (form t r hr).2, mul_comm t p]
      simp only [show p * t + r < span A by omega, true_and]
    have sub : ({r₁, r₂} : Finset ℕ) ⊆ range p := by
      intro r h
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl
      · exact mem_range.2 r₁p
      · exact mem_range.2 r₂p
    rw [← sum_subset sub (fun r hr hr' => ?_), sum_pair ne]
    · dsimp [f]
      rw [bits r₁ r₁p, bits r₂ r₂p, ite_eq_left rfl, ite_eq_right ne.symm, ite_eq_left rfl]
      omega
    · dsimp [f]
      rw [mem_range] at hr
      have n₁ : r ≠ r₁ := fun e => hr' (by subst r; simp)
      have n₂ : r ≠ r₂ := fun e => hr' (by subst r; simp)
      rw [bits r hr, ite_eq_right n₁, ite_eq_right n₂, sub_self]
  intro t
  induction t with
  | zero => simp [heightTo]
  | succ t ih =>
    intro ht
    rw [mul_add, mul_one] at ht
    rw [mul_add, mul_one, heightTo, heightTo, sum_range_add, sum_range_add, ← heightTo, ← heightTo,
      ih (by omega)]
    congr 1
    rw [← sub_eq_zero, ← sum_sub_distrib, ← block t ht]
    refine sum_congr rfl fun r hr => ?_
    rw [mem_range] at hr
    have hx := DX (p * t + r) (by omega)
    change 1 - wordX D (p * t + r) = 1 - wordX A (p * t + r) at hx
    change _ = wordY D _ - wordY A _
    omega

/-- An equal-age sort retains the lag if an unaltered slot differs in the first differing age.
That age need not be the lag age: all intervening complete-age cuts are checked. -/
theorem lag_of_same_age_sort {A B D E : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (hD : IsConnectedSkew D) (hE : IsConnectedSkew E)
    (coAB : cellSchur A = cellSchur B) (coDE : cellSchur D = cellSchur E)
    {p r₁ r₂ a b k : ℕ} (r₁p : r₁ < p) (r₂p : r₂ < p) (ne : r₁ ≠ r₂)
    (sD : span D = span A) (sE : span E = span A)
    (lag : IsLag hA hB (p * a)) (ab : a ≤ b)
    (before : ∀ n < p * b, ∀ l, bit A l n = bit B l n)
    (kN : k < span A) (kb : k < p * (b + 1))
    (outside : ∃ l, (l = .Y → k % p ≠ r₁ ∧ k % p ≠ r₂) ∧ bit A l k ≠ bit B l k)
    (DX : ∀ n ≤ span A, bit D .X n = bit A .X n)
    (EX : ∀ n ≤ span A, bit E .X n = bit B .X n)
    (DY : ∀ n ≤ span A, bit D .Y n =
      if n < span A ∧ n % p = r₁ then min (bit A .Y n) (bit A .Y (n / p * p + r₂))
      else if n < span A ∧ n % p = r₂ then max (bit A .Y (n / p * p + r₁)) (bit A .Y n)
      else bit A .Y n)
    (EY : ∀ n ≤ span A, bit E .Y n =
      if n < span A ∧ n % p = r₁ then min (bit B .Y n) (bit B .Y (n / p * p + r₂))
      else if n < span A ∧ n % p = r₂ then max (bit B .Y (n / p * p + r₁)) (bit B .Y n)
      else bit B .Y n)
    (grid : ∀ j ≤ span D, ¬p ∣ j → coeff j (ratio hD hE) = 0) : IsLag hD hE (p * a) := by
  have j0 : 0 < p * a := Nat.pos_of_ne_zero fun z => lag.differ (by rw [z, uA_zero, uA_zero])
  have jN := lag.lt_span
  have sAB := (coequal_invariants hA hB coAB).1
  have height (t : ℕ) (ht : p * t ≤ span A) (t0 : 0 < p * t) :
      heightB D (p * t - 1) = heightB A (p * t - 1) := by
    have eq := heightTo_eq_of_same_age_sort r₁p r₂p ne DX DY t ht
    nth_rw 1 [show p * t = p * t - 1 + 1 by omega] at eq
    nth_rw 2 [show p * t = p * t - 1 + 1 by omega] at eq
    exact eq
  have cut := (height a jN.le j0).trans (cutAtLag A B hA hB coAB (p * a) lag)
  have oldWords : ∀ n < p * b, wordX B n = wordX A n ∧ wordY B n = wordY A n := by
    intro n hn
    have hx := before n hn .X
    change 1 - wordX A n = 1 - wordX B n at hx
    exact ⟨by omega, (before n hn .Y).symm⟩
  have newWords : ∀ n < p * a, wordX E n = wordX D n ∧ wordY E n = wordY D n := by
    intro n hn
    have nN : n < span A := hn.trans jN
    have nb := hn.trans_le (Nat.mul_le_mul_left p ab)
    have partner (r : ℕ) (rp : r < p) : n / p * p + r < p * b := by
      have db : n / p < b := (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt rp)).2
        (by rw [mul_comm]; exact nb)
      have step := Nat.mul_le_mul_right p (show n / p + 1 ≤ b by omega)
      rw [add_mul, one_mul, mul_comm b] at step
      omega
    have hx := (DX n nN.le).trans ((before n nb .X).trans (EX n nN.le).symm)
    change 1 - wordX D n = 1 - wordX E n at hx
    refine ⟨by omega, ?_⟩
    change bit E .Y n = bit D .Y n
    rw [DY n nN.le, EY n nN.le, before n nb .Y, before _ (partner r₁ r₁p) .Y,
      before _ (partner r₂ r₂p) .Y]
  refine lag_of_cut_and_grid_difference hD hE coDE j0 (sD.symm ▸ jN) (sD.symm ▸ kN)
    newWords cut grid ?_ ?_
  · intro n hn an nk c
    obtain ⟨t, rfl⟩ := hn
    have old := (height t (nk.trans kN.le) (by omega)).symm.trans c
    have tb : p * t ≤ p * b := by
      by_contra! big
      have bt : b < t := Nat.lt_of_mul_lt_mul_left big
      have le := Nat.mul_le_mul_left p (show b + 1 ≤ t by omega)
      omega
    exact lag.differ (uA_eq_of_cut hA hB (by omega) (sAB ▸ (show p * t - 1 < span A by omega))
      old (fun n hn => oldWords n (by omega)) (p * a) (by omega))
  · obtain ⟨l, slot, h⟩ := outside
    refine ⟨l, ?_⟩
    cases l
    · rwa [DX _ kN.le, EX _ kN.le]
    · obtain ⟨h₁, h₂⟩ := slot rfl
      rwa [DY _ kN.le, EY _ kN.le, ite_eq_right (fun h => h₁ h.2),
        ite_eq_right (fun h => h₂ h.2), ite_eq_right (fun h => h₁ h.2),
        ite_eq_right (fun h => h₂ h.2)]

/-- A requested item in either family becomes a strictly interior first-label slot.
Its entire list, including the last actual visit, is unchanged by padding. -/
theorem SortPadding.item {N p : ℕ} {C C' : Diagram}
    {LF LS : List (Option (Label × ℕ))} (P : SortPadding N p C C' LF LS)
    (short : Bool) {i : ℕ} {x : Label × ℕ}
    (hi : (if short then LS else LF)[i]? = some (some x)) :
    let r := (if short then P.F else 0) + (2 * p + 1 + i)
    0 < r ∧ r < P.q ∧
      (if short then P.F ≤ r else r < P.F - 1) ∧
      ∀ t, P.q * t + r ≤ span P.A →
        bit P.A .Y (P.q * t + r) = bit C x.1 (p * t + x.2) ∧
        bit P.B .Y (P.q * t + r) = bit C' x.1 (p * t + x.2) := by
  cases short <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hi ⊢
  · have len := (List.getElem?_eq_some_iff.1 hi).1
    have hF := P.fullRoom
    have hS := P.shortRoom
    have hf : 2 * p + 1 + i < P.F := by omega
    refine ⟨by omega, by omega, by omega, fun t ht => ?_⟩
    have h := P.fullBits .Y t _ hf ht
    simpa only [padBit, show ¬2 * p + 1 + i < 2 * p + 1 by omega,
      show 2 * p + 1 + i < 2 * p + 1 + LF.length by omega, ↓reduceIte,
      Nat.add_sub_cancel_left, hi, Option.join_some] using h
  · have len := (List.getElem?_eq_some_iff.1 hi).1
    have hS := P.shortRoom
    have hq : P.F + (2 * p + 1 + i) < P.q := by omega
    refine ⟨by omega, hq, by omega, fun t ht => ?_⟩
    have h := P.shortBits .Y t _ hq ht
    simpa only [padBit, show ¬2 * p + 1 + i < 2 * p + 1 by omega,
      show 2 * p + 1 + i < 2 * p + 1 + LS.length by omega, ↓reduceIte,
      Nat.add_sub_cancel_left, hi, Option.join_some] using h

/-- Agreement through complete original ages is preserved by the actual padding, even though
the physical positions and the number of constant slots change. -/
theorem SortPadding.agree_before_age {N p : ℕ} {C C' : Diagram}
    {LF LS : List (Option (Label × ℕ))} (P : SortPadding N p C C' LF LS) {b : ℕ}
    (valid : ∀ x, some x ∈ LF ∨ some x ∈ LS → x.2 < p)
    (agree : ∀ k < p * b, ∀ l, bit C l k = bit C' l k) :
    ∀ k ≤ span P.A, k < P.q * b → ∀ l, bit P.A l k = bit P.B l k := by
  intro k hk kb l
  have q0 : 0 < P.q := by have := P.counterexample.one_lt; omega
  let t := k / P.q
  let s := k % P.q
  have dec : P.q * t + s = k := Nat.div_add_mod _ _
  have sq := Nat.mod_lt k q0
  have tb : t < b := (Nat.div_lt_iff_lt_mul q0).mpr (by rw [mul_comm]; exact kb)
  have block (L : List (Option (Label × ℕ))) (incl : ∀ x, some x ∈ L → x.2 < p) (z : ℕ) :
      padBit C p (2 * p + 1) L l t z = padBit C' p (2 * p + 1) L l t z := by
    unfold padBit
    by_cases head : z < 2 * p + 1
    · rw [ite_eq_left head, ite_eq_left head]
    by_cases item : z < 2 * p + 1 + L.length
    swap
    · simp [head, item]
    rw [ite_eq_right head, ite_eq_right head, ite_eq_left item, ite_eq_left item]
    cases h : (L[z - (2 * p + 1)]?).join with
    | none => rfl
    | some x =>
      have rp := incl x (List.mem_of_getElem? (Option.join_eq_some_iff.1 h))
      have step := Nat.mul_le_mul_left p (show t + 1 ≤ b by omega)
      rw [mul_add, mul_one] at step
      change (if l = .Y then bit C x.1 (p * t + x.2) else 1) =
        if l = .Y then bit C' x.1 (p * t + x.2) else 1
      rw [agree (p * t + x.2) (by omega) x.1]
  by_cases sf : s < P.F
  · have b' := P.fullBits l t s sf (dec.symm ▸ hk)
    rw [dec] at b'
    rw [b'.1, b'.2, block LF (fun x hx => valid x (.inl hx))]
  · have e : P.F + (s - P.F) = s := by omega
    have b' := P.shortBits l t (s - P.F) (by rw [e]; exact sq) (by rwa [e, dec])
    rw [e, dec] at b'
    rw [b'.1, b'.2, block LS (fun x hx => valid x (.inr hx))]

/-- The actual equal-age sort of the padded pair, with the retained lag. -/
structure SameAgeSorted {N p : ℕ} {C C' : Diagram}
    {LF LS : List (Option (Label × ℕ))} (P : SortPadding N p C C' LF LS)
    (r₁ r₂ a : ℕ) where
  D : Diagram
  E : Diagram
  hD : IsConnectedSkew D
  hE : IsConnectedSkew E
  spanD : span D = span P.A
  spanE : span E = span P.A
  coequal : cellSchur D = cellSchur E
  grid : ∀ j ≤ span D, ¬P.q ∣ j → coeff j (ratio hD hE) = 0
  lag : IsLag hD hE (P.q * a)
  DX : ∀ n ≤ span P.A, bit D .X n = bit P.A .X n
  EX : ∀ n ≤ span P.A, bit E .X n = bit P.B .X n
  DY : ∀ n ≤ span P.A, bit D .Y n =
    if n < span P.A ∧ n % P.q = r₁ then min (bit P.A .Y n) (bit P.A .Y (n / P.q * P.q + r₂))
    else if n < span P.A ∧ n % P.q = r₂ then max (bit P.A .Y (n / P.q * P.q + r₁)) (bit P.A .Y n)
    else bit P.A .Y n
  EY : ∀ n ≤ span P.A, bit E .Y n =
    if n < span P.A ∧ n % P.q = r₁ then min (bit P.B .Y n) (bit P.B .Y (n / P.q * P.q + r₂))
    else if n < span P.A ∧ n % P.q = r₂ then max (bit P.B .Y (n / P.q * P.q + r₁)) (bit P.B .Y n)
    else bit P.B .Y n

/-- Actual connected same-horizon sorted operands, on the padded grid and with the old lag
in ages. The sort must leave an outside difference in the first differing age. -/
theorem SortPadding.exists_same_age_sort {N p : ℕ} {C C' : Diagram}
    {LF LS : List (Option (Label × ℕ))} (P : SortPadding N p C C' LF LS)
    {r₁ r₂ a b k : ℕ} (r₂0 : 0 < r₂) (lt : r₂ < r₁) (r₁q : r₁ < P.q)
    (inside : r₁ < P.F - 1 ∨ P.F ≤ r₂)
    (lag : IsLag P.counterexample.left P.counterexample.right (P.q * a)) (ab : a ≤ b)
    (before : ∀ n < P.q * b, ∀ l, bit P.A l n = bit P.B l n)
    (kN : k < span P.A) (kb : k < P.q * (b + 1))
    (outside : ∃ l, (l = .Y → k % P.q ≠ r₁ ∧ k % P.q ≠ r₂) ∧ bit P.A l k ≠ bit P.B l k) :
    Nonempty (SameAgeSorted P r₁ r₂ a) := by
  have hF := P.fullRoom
  have hS := P.shortRoom
  have Fq : P.F - 1 < P.q := by omega
  have sMod : span P.A % P.q = P.F - 1 := by
    rw [P.spanA, mul_comm P.q, Nat.mul_add_mod', Nat.mod_eq_of_lt Fq]
  have end₁ : span P.A % P.q ≠ r₁ := by
    rw [sMod]
    rcases inside with h | h <;> omega
  have end₂ : span P.A % P.q ≠ r₂ := by
    rw [sMod]
    rcases inside with h | h <;> omega
  have hor (r : ℕ) (rq : r < P.q) (t : ℕ) :
      P.q * t + r < span P.A ↔
        t < span C / p ∨ t = span C / p ∧ r < P.F - 1 := by
    rw [P.spanA]
    constructor
    · intro h
      rcases lt_trichotomy t (span C / p) with lt' | eq | gt
      · exact .inl lt'
      · exact .inr ⟨eq, by rwa [eq, add_lt_add_iff_left] at h⟩
      · have step := Nat.mul_le_mul_left P.q (show span C / p + 1 ≤ t by omega)
        rw [mul_add, mul_one] at step
        omega
    · rintro (lt' | ⟨rfl, lt'⟩)
      · have step := Nat.mul_le_mul_left P.q (show t + 1 ≤ span C / p by omega)
        rw [mul_add, mul_one] at step
        omega
      · omega
  have same (t : ℕ) : P.q * t + r₁ < span P.A ↔ P.q * t + r₂ < span P.A := by
    rw [hor r₁ r₁q t, hor r₂ (lt.trans r₁q) t]
    have eq : r₁ < P.F - 1 ↔ r₂ < P.F - 1 := by
      rcases inside with h | h
      · exact iff_of_true h (lt.trans h)
      · exact iff_of_false (by omega) (by omega)
    rw [eq]
  obtain ⟨D, E, hD, hE, sD, sE, DX, EX, DY, EY, co, grid'⟩ :=
    sort_same_horizon P.counterexample.left P.counterexample.right P.counterexample.coequal
      rfl r₁q lt r₂0 end₁ end₂ same P.counterexample.grid
  have gg : ∀ j ≤ span D, ¬P.q ∣ j → coeff j (ratio hD hE) = 0 := fun j hj => grid' j (sD ▸ hj)
  exact ⟨⟨D, E, hD, hE, sD, sE, co, gg,
    lag_of_same_age_sort P.counterexample.left P.counterexample.right hD hE P.counterexample.coequal
      co r₁q (lt.trans r₁q) lt.ne' sD sE lag ab before kN kb outside DX EX DY EY gg,
    DX, EX, DY, EY⟩⟩

/-- The two same-horizon operands can be sorted in their prescribed order after padding.
The age and the retained difference are read on the original words. The selection hypothesis
says exactly that the first differing original age has a differing slot outside the two operands. -/
theorem exists_same_age_sort_from_minimal {N p : ℕ} {C C' : Diagram} (h : IsMinimal N C C' p)
    (LF LS : List (Option (Label × ℕ))) (ndF : LF.reduceOption.Nodup) (ndS : LS.reduceOption.Nodup)
    (memF : ∀ x, some x ∈ LF ↔ x ∈ varying C C' p ∧ x.2 ≤ span C % p)
    (memS : ∀ x, some x ∈ LS ↔ x ∈ varying C C' p ∧ span C % p < x.2)
    (short : Bool) {i j : ℕ} {x y : Label × ℕ} (ji : j < i)
    (xi : (if short then LS else LF)[i]? = some (some x))
    (yj : (if short then LS else LF)[j]? = some (some y))
    (survives : ∀ b, (∀ k < p * b, ∀ l, bit C l k = bit C' l k) →
      (∃ l r, r < p ∧ p * b + r < span C ∧ bit C l (p * b + r) ≠ bit C' l (p * b + r)) →
      ∃ z : Label × ℕ, z ≠ x ∧ z ≠ y ∧ z.2 < p ∧ p * b + z.2 < span C ∧
        bit C z.1 (p * b + z.2) ≠ bit C' z.1 (p * b + z.2)) :
    ∃ (P : SortPadding N p C C' LF LS) (a : ℕ),
      IsLag h.left h.right (p * a) ∧
      Nonempty (SameAgeSorted P ((if short then P.F else 0) + (2 * p + 1 + i))
        ((if short then P.F else 0) + (2 * p + 1 + j)) a) := by
  classical
  have p0 : 0 < p := by have := h.one_lt; omega
  obtain ⟨P, a, oldLag, padLag⟩ := exists_sortPadding h.toCounterexample LF LS ndF ndS memF memS
  obtain ⟨b, early, difference⟩ :=
    exists_first_differing_age h.left h.right h.coequal h.nonliteral p0
  obtain ⟨z, zx, zy, zp, zN, changeZ⟩ := survives b early difference
  let r₁ := (if short then P.F else 0) + (2 * p + 1 + i)
  let r₂ := (if short then P.F else 0) + (2 * p + 1 + j)
  have xi' := P.item short xi
  have yj' := P.item short yj
  have lr : r₂ < r₁ := by dsimp [r₁, r₂]; omega
  have inside : r₁ < P.F - 1 ∨ P.F ≤ r₂ := by
    cases he : short
    · exact .inl (by simpa [r₁, he] using xi'.2.2.1)
    · exact .inr (by simp [r₂, he])
  have ab : a ≤ b := by
    by_contra! bad
    have le := Nat.mul_le_mul_left p (show b + 1 ≤ a by omega)
    rw [mul_add, mul_one] at le
    have eq := word_eq_of_lt_lag h.left h.right h.toCounterexample.spans.symm oldLag
      (show p * b + z.2 < p * a by omega)
    apply changeZ
    cases z.1
    · change 1 - wordX C (p * b + z.2) = 1 - wordX C' (p * b + z.2)
      rw [eq.1]
    · exact eq.2.symm
  have zvar : z ∈ varying C C' p := by
    refine mem_varying.2 ⟨zp, ?_⟩
    rintro ⟨c, hc⟩
    have hh := hc b ((age_le_horizon p0 zp h.toCounterexample.blocks_pos).2 zN.le)
    exact changeZ (hh.1.trans hh.2.symm)
  have existsZ : ∃ (s : Bool) (u : ℕ), (if s then LS else LF)[u]? = some (some z) ∧
      (s = true → span C % p < z.2) := by
    have get (L : List (Option (Label × ℕ))) (hm : some z ∈ L) :
        L[L.idxOf (some z)]? = some (some z) := by
      rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 hm), List.getElem_idxOf]
    rcases le_or_gt z.2 (span C % p) with hz | hz
    · exact ⟨false, _, get LF ((memF z).2 ⟨zvar, hz⟩), fun h => by contradiction⟩
    · exact ⟨true, _, get LS ((memS z).2 ⟨zvar, hz⟩), fun _ => hz⟩
  obtain ⟨s, u, getZ, zs⟩ := existsZ
  let r := (if s then P.F else 0) + (2 * p + 1 + u)
  have zr := P.item s getZ
  have age : b ≤ span C / p := (Nat.le_div_iff_mul_le p0).2 (by rw [mul_comm]; omega)
  have kN : P.q * b + r < span P.A := by
    rw [P.spanA]
    rcases age.lt_or_eq with lo | eq
    · have step := Nat.mul_le_mul_left P.q (show b + 1 ≤ span C / p by omega)
      rw [mul_add, mul_one] at step
      exact (Nat.add_lt_add_left zr.2.1 _).trans_le (by omega)
    · have hz : s = false := by
        cases hs : s
        · rfl
        · have lt := zs hs
          have m := Nat.div_add_mod (span C) p
          rw [eq] at zN
          omega
      have hr : r < P.F - 1 := by simpa [r, hz] using zr.2.2.1
      rw [eq]
      exact Nat.add_lt_add_left hr _
  have distinct : r ≠ r₁ ∧ r ≠ r₂ := by
    rcases eq_or_ne s short with eq | neS
    · have i' : u ≠ i := by
        intro same
        have eq' : some (some z) = some (some x) := getZ.symm.trans (by simpa [eq, same] using xi)
        exact zx (Option.some.inj (Option.some.inj eq'))
      have j' : u ≠ j := by
        intro same
        have eq' : some (some z) = some (some y) := getZ.symm.trans (by simpa [eq, same] using yj)
        exact zy (Option.some.inj (Option.some.inj eq'))
      simp only [r, r₁, r₂, eq]
      exact ⟨fun he => i' (by omega), fun he => j' (by omega)⟩
    · have zFit := zr.2.2.1
      have xFit := xi'.2.2.1
      have yFit := yj'.2.2.1
      cases hs : s <;> cases ht : short
      all_goals simp [hs, ht, r, r₁, r₂] at neS zFit xFit yFit ⊢
      all_goals omega
  have qb : P.q * b + r < P.q * (b + 1) := by
    rw [mul_add, mul_one]
    exact Nat.add_lt_add_left zr.2.1 _
  have rq : (P.q * b + r) % P.q = r := by
    rw [mul_comm P.q, Nat.mul_add_mod', Nat.mod_eq_of_lt zr.2.1]
  have outside : ∃ l, (l = .Y → (P.q * b + r) % P.q ≠ r₁ ∧ (P.q * b + r) % P.q ≠ r₂) ∧
      bit P.A l (P.q * b + r) ≠ bit P.B l (P.q * b + r) := by
    refine ⟨.Y, fun _ => rq.symm ▸ distinct, ?_⟩
    have hz := zr.2.2.2 b kN.le
    rw [hz.1, hz.2]
    exact changeZ
  exact ⟨P, a, oldLag, P.exists_same_age_sort yj'.1 lr xi'.2.1 inside padLag ab
    (fun n hn => P.agree_before_age (fun z hz =>
      hz.elim (fun hy => (mem_varying.1 ((memF z).1 hy).1).1)
        (fun hy => (mem_varying.1 ((memS z).1 hy).1).1)) early n (by
          have le := Nat.mul_le_mul_left P.q age
          rw [P.spanA]
          omega) hn) kN qb outside⟩

private theorem heightTo_sub (A : Diagram) {u v : ℕ} (uv : u ≤ v) :
    heightTo A v - heightTo A u = ∑ i ∈ range (v - u), (wordY A (u + i) - wordX A (u + i)) := by
  unfold heightTo
  nth_rw 1 [← Nat.add_sub_of_le uv]
  rw [sum_range_add, add_sub_cancel_left]
private theorem heightTo_mono_on {A : Diagram} {u v : ℕ} (uv : u ≤ v)
    (le : ∀ j, u ≤ j → j < v → wordX A j ≤ wordY A j) : heightTo A u ≤ heightTo A v := by
  rw [← sub_nonneg, heightTo_sub A uv]
  exact sum_nonneg fun i hi => sub_nonneg.mpr (le _ (by omega) (by have := mem_range.mp hi; omega))

private theorem heightTo_anti_on {A : Diagram} {u v : ℕ} (uv : u ≤ v)
    (le : ∀ j, u ≤ j → j < v → wordY A j ≤ wordX A j) : heightTo A v ≤ heightTo A u := by
  rw [← sub_nonpos, heightTo_sub A uv]
  exact sum_nonpos fun i hi => sub_nonpos.mpr (le _ (by omega) (by have := mem_range.mp hi; omega))

private theorem padded_rise {C A : Diagram} {p J t u s : ℕ} {L : List (Option (Label × ℕ))}
    (hs : s < J) (bits : ∀ l, bit A l (u + s) = padBit C p J L l t s) :
    wordY A (u + s) - wordX A (u + s) = 1 := by
  have y := (bits .Y).trans (show padBit C p J L .Y t s = 1 by simp [padBit, hs])
  have x := (bits .X).trans (show padBit C p J L .X t s = 1 by simp [padBit, hs])
  change 1 - wordX A (u + s) = 1 at x
  change wordY A (u + s) = 1 at y
  omega

private theorem padded_rises_or_items {C A : Diagram} (hA : IsConnectedSkew A)
    {p J t u s : ℕ} {L : List (Option (Label × ℕ))}
    (hs : s < J + L.length) (hk : u + s ≤ span A)
    (bits : ∀ l, bit A l (u + s) = padBit C p J L l t s) :
    wordX A (u + s) ≤ wordY A (u + s) := by
  by_cases head : s < J
  · have := padded_rise head bits
    omega
  have hx := bits .X
  have hy := bits .Y
  rw [padBit, ite_eq_right head, ite_eq_left hs] at hx hy
  cases h : L[s - J]?.join with
  | none =>
    rw [h] at hx hy
    change 1 - wordX A (u + s) = 0 at hx
    change wordY A (u + s) = 1 at hy
    omega
  | some x =>
    rw [h] at hx
    change 1 - wordX A (u + s) = 1 at hx
    have := (closedWord_wordX_wordY hA).binary_le hk
    omega

private theorem padded_falls {C A : Diagram} {p J t u s : ℕ} {L : List (Option (Label × ℕ))}
    (hs : J + L.length ≤ s) (bits : ∀ l, bit A l (u + s) = padBit C p J L l t s) :
    wordY A (u + s) ≤ wordX A (u + s) := by
  have x := bits .X
  have y := bits .Y
  have hJ : ¬s < J := by omega
  have hn : ¬s < J + L.length := by omega
  rw [padBit, ite_eq_right hJ, ite_eq_right hn] at x y
  change 1 - wordX A (u + s) = 0 at x
  change wordY A (u + s) = 0 at y
  omega

private theorem straddle_card_le_one {A : Diagram} {q r₁ r₂ n : ℕ}
    (lt : r₂ < r₁) : (straddle A q r₁ r₂ 1 n).card ≤ 1 := by
  refine card_le_one.mpr fun i hi j hj => ?_
  rw [straddle, mem_filter, mem_range] at hi hj
  have ie : i / q * q + r₁ = i := hi.2.1 ▸ Nat.div_add_mod' i q
  have je : j / q * q + r₁ = j := hj.2.1 ▸ Nat.div_add_mod' j q
  rcases lt_trichotomy (i / q) (j / q) with lo | eq | up
  · have le := Nat.mul_le_mul_right q (show i / q + 1 ≤ j / q by omega)
    have := hi.2.2.1
    omega
  · rw [← je, ← ie, eq]
  · have le := Nat.mul_le_mul_right q (show j / q + 1 ≤ i / q by omega)
    have := hj.2.2.1
    omega

/-- The `straddle` condition for the directed sort follows from the original short-slot
occupation and the old complete-age boundary height. Between the moved positions, the padding
either has its full initial buffer, or lies above the intervening boundary. -/
theorem SortPadding.directed_room {N p : ℕ} {C C' : Diagram}
    {LF LS : List (Option (Label × ℕ))} (P : SortPadding N p C C' LF LS) (p0 : 0 < p)
    {i j : ℕ} {x y : Label × ℕ} (xi : LS[i]? = some (some x)) (yj : LF[j]? = some (some y))
    (safeA : ∀ t < span C / p, bit C x.1 (p * t + x.2) = 1 → 1 < heightTo C (p * (t + 1)))
    (safeB : ∀ t < span C / p, bit C' x.1 (p * t + x.2) = 1 → 1 < heightTo C' (p * (t + 1))) :
    let r₁ := P.F + (2 * p + 1 + i)
    let r₂ := 2 * p + 1 + j
    (∀ n < span P.A, ((straddle P.A P.q r₁ r₂ 1 n).card : ℤ) <
      wordHeight (wordX P.A) (wordY P.A) n) ∧
    ∀ n < span P.A, ((straddle P.B P.q r₁ r₂ 1 n).card : ℤ) <
      wordHeight (wordX P.B) (wordY P.B) n := by
  let J := 2 * p + 1
  let r₁ := P.F + (J + i)
  let r₂ := J + j
  let M := span C / p
  have q0 : 0 < P.q := by have := P.counterexample.one_lt; omega
  have hF := P.fullRoom
  have hS := P.shortRoom
  have jsize := (List.getElem?_eq_some_iff.1 yj).1
  have order : r₂ < r₁ := by dsimp [r₁, r₂, J]; omega
  have xi' := P.item true (by simpa using xi)
  have room (U V : Diagram) (hU : IsConnectedSkew U) (sU : span U = span P.A)
      (f : ∀ l t s, s < P.F → P.q * t + s ≤ span P.A →
        bit U l (P.q * t + s) = padBit V p J LF l t s)
      (s : ∀ l t s, P.F + s < P.q → P.q * t + (P.F + s) ≤ span P.A →
        bit U l (P.q * t + (P.F + s)) = padBit V p J LS l t s)
      (matchBit : ∀ t, P.q * t + r₁ ≤ span P.A →
        bit U .Y (P.q * t + r₁) = bit V x.1 (p * t + x.2))
      (height : ∀ t ≤ M, heightTo U (P.q * t) = heightTo V (p * t))
      (safe : ∀ t < M, bit V x.1 (p * t + x.2) = 1 → 1 < heightTo V (p * (t + 1))) :
      ∀ n < span P.A, ((straddle U P.q r₁ r₂ 1 n).card : ℤ) <
        wordHeight (wordX U) (wordY U) n := by
    intro n hn
    have c1 : ((straddle U P.q r₁ r₂ 1 n).card : ℤ) ≤ 1 := by
      exact_mod_cast straddle_card_le_one (A := U) (n := n) order
    by_cases hempty : straddle U P.q r₁ r₂ 1 n = ∅
    · rw [hempty, card_empty, Nat.cast_zero]
      exact (closedWord_wordX_wordY hU).height_pos n (sU.symm ▸ hn)
    obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.2 hempty
    rw [straddle, mem_filter, mem_range] at hk
    let t := k / P.q
    let b := P.q * (t + 1)
    let start := P.q * t + P.F
    have ke : P.q * t + r₁ = k := hk.2.1 ▸ Nat.div_add_mod k P.q
    have kn : k ≤ n := by omega
    have nJ : n < b + r₂ := by simpa [b, t, mul_comm P.q] using hk.2.2.1
    have tM : t < M := by
      by_contra! he
      have lm : P.q * (span C / p) ≤ P.q * t := Nat.mul_le_mul_left P.q he
      have fit : P.q * t + r₁ < span P.A := ke.symm ▸ kn.trans_lt hn
      rw [P.spanA] at fit
      have ri : P.F ≤ r₁ := by dsimp [r₁]; omega
      omega
    have bN : b ≤ span P.A := by
      have e : P.q * (t + 1) ≤ P.q * (span C / p) :=
        Nat.mul_le_mul_left P.q (show t + 1 ≤ M by omega)
      rw [P.spanA]
      exact e.trans (Nat.le_add_right _ _)
    have above : 1 < heightTo U b := by
      rw [height (t + 1) (by omega)]
      apply safe t tM
      rw [← matchBit t (ke.symm ▸ kn.trans hn.le), ke]
      exact hk.2.2.2.1
    rw [← heightTo_succ_eq]
    suffices h : 1 < heightTo U (n + 1) by omega
    by_cases nb : b ≤ n
    · refine above.trans_le (heightTo_mono_on (by omega) fun z bz zn => ?_)
      let u := z - b
      have zu : b + u = z := by omega
      have ur : u < r₂ := by omega
      change u < J + j at ur
      have uj : u < J + LF.length := ur.trans_le (Nat.add_le_add_left jsize.le _)
      have uf : u < P.F := by change u < 2 * p + 1 + LF.length at uj; omega
      rw [← zu]
      exact padded_rises_or_items hU uj (by rw [zu, sU]; omega)
        (fun l => f l (t + 1) u uf (by rw [← show b = P.q * (t + 1) from rfl, zu]; omega))
    by_cases nI : n + 1 ≤ start + (J + LS.length)
    · have st : start + J ≤ n := by
        have e := ke.symm.trans (show P.q * t + r₁ = start + (J + i) by dsimp [r₁, start]; omega)
        omega
      refine lt_of_lt_of_le ?_ (heightTo_mono_on (by omega : start + J ≤ n + 1)
        fun z zs zn => ?_)
      · have e := heightTo_sub U (Nat.le_add_right start J)
        rw [sum_congr rfl (g := fun _ => (1 : ℤ)) (fun u hu => ?_)] at e
        · have pz : 0 < start := by dsimp [start]; omega
          have pos := heightTo_pos hU pz (sU.symm ▸ (show start ≤ span P.A by omega))
          simp only [sum_const, card_range, Nat.add_sub_cancel_left, nsmul_eq_mul, mul_one] at e
          change heightTo U (start + J) - heightTo U start = (J : ℤ) at e
          have J1 : 1 < J := by dsimp [J]; omega
          omega
        · have hu' : u < J := by
            have hh := mem_range.1 hu
            omega
          have fit : P.F + u < P.q := by dsimp [J] at hu'; omega
          refine padded_rise (C := V) (p := p) (t := t) (L := LS) hu' fun l => ?_
          rw [show start + u = P.q * t + (P.F + u) by dsimp [start]; omega]
          exact s l t u fit (by dsimp [start] at st; omega)
      · let u := z - start
        have zu : start + u = z := by omega
        have ui : u < J + LS.length := by omega
        have uq : P.F + u < P.q := by dsimp [J] at ui; omega
        rw [← zu]
        exact padded_rises_or_items hU ui (by rw [zu, sU]; omega) (fun l => by
          rw [show start + u = P.q * t + (P.F + u) by dsimp [start]; omega]
          exact s l t u uq (by dsimp [start] at zu; omega))
    · refine above.trans_le (heightTo_anti_on (by omega) fun z nz zb => ?_)
      let u := z - start
      have zu : start + u = z := by omega
      have uJ : J + LS.length ≤ u := by omega
      have uq : P.F + u < P.q := by
        have eb : b = P.q * t + P.q := by simp [b, mul_add]
        dsimp [start] at zu
        omega
      rw [← zu]
      exact padded_falls uJ (fun l => by
        rw [show start + u = P.q * t + (P.F + u) by dsimp [start]; omega]
        have fit : P.q * t + (P.F + u) = z := by simpa [start, add_assoc] using zu
        exact s l t u uq (fit.symm ▸ zb.le.trans bN))
  exact ⟨room P.A C P.counterexample.left rfl (fun l t s hh hk => (P.fullBits l t s hh hk).1)
      (fun l t s hh hk => (P.shortBits l t s hh hk).1) (fun t ht => (xi'.2.2.2 t ht).1)
      (fun t ht => (P.ageHeight t ht).1) safeA,
    room P.B C' P.counterexample.right P.spanB (fun l t s hh hk => (P.fullBits l t s hh hk).2)
      (fun l t s hh hk => (P.shortBits l t s hh hk).2) (fun t ht => (xi'.2.2.2 t ht).2)
      (fun t ht => (P.ageHeight t ht).2) safeB⟩

/-- The connected forward directed sort of a short slot into a full slot. -/
structure DirectedSorted {N p : ℕ} {C C' : Diagram}
    {LF LS : List (Option (Label × ℕ))} (P : SortPadding N p C C' LF LS) (r₁ r₂ : ℕ) where
  D : Diagram
  E : Diagram
  hD : IsConnectedSkew D
  hE : IsConnectedSkew E
  spanD : span D = span P.A
  spanE : span E = span P.A
  coequal : cellSchur D = cellSchur E
  grid : ∀ j ≤ span D, ¬P.q ∣ j → coeff j (ratio hD hE) = 0
  DX : ∀ n ≤ span P.A, bit D .X n = bit P.A .X n
  EX : ∀ n ≤ span P.A, bit E .X n = bit P.B .X n
  DY : ∀ n ≤ span P.A, bit D .Y n =
    if n < span P.A ∧ n % P.q = r₁ then min (bit P.A .Y n) (bit P.A .Y ((n / P.q + 1) * P.q + r₂))
    else if n < span P.A ∧ n % P.q = r₂ ∧ 1 ≤ n / P.q then
      max (bit P.A .Y ((n / P.q - 1) * P.q + r₁)) (bit P.A .Y n)
    else bit P.A .Y n
  EY : ∀ n ≤ span P.A, bit E .Y n =
    if n < span P.A ∧ n % P.q = r₁ then min (bit P.B .Y n) (bit P.B .Y ((n / P.q + 1) * P.q + r₂))
    else if n < span P.A ∧ n % P.q = r₂ ∧ 1 ≤ n / P.q then
      max (bit P.B .Y ((n / P.q - 1) * P.q + r₁)) (bit P.B .Y n)
    else bit P.B .Y n

/-- The original height threshold at occupied short visits suffices for the directed sort
to exist on the padded diagrams. Parity can be specified by the positions in the two lists. -/
theorem SortPadding.exists_directed_sort {N p : ℕ} {C C' : Diagram}
    {LF LS : List (Option (Label × ℕ))} (P : SortPadding N p C C' LF LS) (p0 : 0 < p)
    {i j : ℕ} {x y : Label × ℕ} (xi : LS[i]? = some (some x)) (yj : LF[j]? = some (some y))
    (safeA : ∀ t < span C / p, bit C x.1 (p * t + x.2) = 1 → 1 < heightTo C (p * (t + 1)))
    (safeB : ∀ t < span C / p, bit C' x.1 (p * t + x.2) = 1 → 1 < heightTo C' (p * (t + 1))) :
    Nonempty (DirectedSorted P (P.F + (2 * p + 1 + i)) (2 * p + 1 + j)) := by
  let r₁ := P.F + (2 * p + 1 + i)
  let r₂ := 2 * p + 1 + j
  have r₁F : P.F ≤ r₁ := Nat.le_add_right _ _
  have r₁0 : 0 < r₁ := by dsimp [r₁]; omega
  have r₂0 : 0 < r₂ := by dsimp [r₂]; omega
  have r₁q : r₁ < P.q := by
    have il := (List.getElem?_eq_some_iff.1 xi).1
    have room := P.shortRoom
    dsimp [r₁]; omega
  have r₂F : r₂ < P.F - 1 := by
    have jl := (List.getElem?_eq_some_iff.1 yj).1
    have room := P.fullRoom
    dsimp [r₂]; omega
  have r₂q : r₂ < P.q := r₂F.trans (by omega)
  have ne : r₁ ≠ r₂ := by omega
  have sMod : span P.A % P.q = P.F - 1 := by
    have := P.shortRoom
    rw [P.spanA, mul_comm P.q, Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
  have end₁ : span P.A % P.q ≠ r₁ := by rw [sMod]; omega
  have end₂ : span P.A % P.q ≠ r₂ := by rw [sMod]; omega
  have same (t : ℕ) : P.q * t + r₁ < span P.A ↔ P.q * (t + 1) + r₂ < span P.A := by
    have e₁ : P.q * t + r₁ < span P.A ↔ t < span C / p := by
      rw [P.spanA]
      constructor
      · intro lt
        by_contra! ge
        have he := Nat.mul_le_mul_left P.q ge
        omega
      · intro lt
        have he := Nat.mul_le_mul_left P.q (show t + 1 ≤ span C / p by omega)
        rw [mul_add, mul_one] at he
        omega
    have e₂ : P.q * (t + 1) + r₂ < span P.A ↔ t < span C / p := by
      rw [P.spanA]
      constructor
      · intro lt
        by_contra! ge
        have he := Nat.mul_le_mul_left P.q (show span C / p + 1 ≤ t + 1 by omega)
        rw [mul_add, mul_one] at he
        omega
      · intro lt
        have he := Nat.mul_le_mul_left P.q (show t + 1 ≤ span C / p by omega)
        omega
    exact e₁.trans e₂.symm
  have room := P.directed_room p0 xi yj safeA safeB
  obtain ⟨D, E, hD, hE, sD, sE, DX, EX, DY, EY, co, grid⟩ :=
    exists_sort P.counterexample.left P.counterexample.right P.counterexample.coequal
      (r₁ := r₁) (r₂ := r₂) (e := 1) rfl r₁q r₂q ne r₁0 r₂0 end₁ end₂ same
      P.counterexample.grid room.1 room.2
  exact ⟨⟨D, E, hD, hE, sD, sE, co, fun n hn => grid n (sD ▸ hn), DX, EX, DY, EY⟩⟩

/-- A forward directed sort preserves the height at a cut separating whole aligned rows. -/
theorem heightTo_eq_of_directed_cut {A D : Diagram} {q r₁ r₂ c : ℕ}
    (r₁q : r₁ < q) (r₂q : r₂ < q) (ne : r₁ ≠ r₂) (cN : c ≤ span A)
    (paired : ∀ t, q * t + r₁ < c ↔ q * (t + 1) + r₂ < c)
    (DX : ∀ n ≤ span A, bit D .X n = bit A .X n)
    (DY : ∀ n ≤ span A, bit D .Y n =
      if n < span A ∧ n % q = r₁ then min (bit A .Y n) (bit A .Y ((n / q + 1) * q + r₂))
      else if n < span A ∧ n % q = r₂ ∧ 1 ≤ n / q then
        max (bit A .Y ((n / q - 1) * q + r₁)) (bit A .Y n)
      else bit A .Y n) : heightTo D c = heightTo A c := by
  let I (k : ℕ) := (k / q - 1) * q + r₁
  let J (k : ℕ) := (k / q + 1) * q + r₂
  have q0 := Nat.zero_lt_of_lt r₁q
  have md (t r : ℕ) (hr : r < q) : (t * q + r) % q = r ∧ (t * q + r) / q = t := by
    constructor
    · rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hr]
    · rw [add_comm, Nat.add_mul_div_right _ _ q0, Nat.div_eq_of_lt hr, zero_add]
  have rleft (k) : I k % q = r₁ := (md _ _ r₁q).1
  have rright (k) : J k % q = r₂ ∧ 1 ≤ J k / q := by
    change (_ % q = r₂ ∧ 1 ≤ ((k / q + 1) * q + r₂) / q)
    rw [(md _ _ r₂q).1, (md _ _ r₂q).2]
    exact ⟨rfl, Nat.le_add_left _ _⟩
  have IJ {k} (hr : k % q = r₁) : I (J k) = k := by
    dsimp [I, J]
    rw [(md _ _ r₂q).2, Nat.add_sub_cancel, ← hr, Nat.div_add_mod']
  have JI {k} (hr : k % q = r₂) (hk : 1 ≤ k / q) : J (I k) = k := by
    dsimp [J, I]
    rw [(md _ _ r₁q).2, Nat.sub_add_cancel hk, ← hr, Nat.div_add_mod']
  have Jc {k} (hk : k < c) (hr : k % q = r₁) : J k < c := by
    have e := (paired (k / q)).1 (by rw [mul_comm, ← hr, Nat.div_add_mod']; exact hk)
    rwa [mul_comm] at e
  have Ic {k} (hk : k < c) (hr : k % q = r₂) (he : 1 ≤ k / q) : I k < c := by
    have e := (paired (k / q - 1)).2 (by
      rw [Nat.sub_add_cancel he, mul_comm, ← hr, Nat.div_add_mod']; exact hk)
    rwa [mul_comm] at e
  let L := (range c).filter (fun i => i % q = r₁)
  let R := (range c).filter (fun i => i % q = r₂ ∧ 1 ≤ i / q)
  let d (i : ℕ) := bit A .Y i - min (bit A .Y i) (bit A .Y (J i))
  have sums : ∑ i ∈ R, d (I i) = ∑ i ∈ L, d i := by
    refine sum_bij' (fun i _ => I i) (fun i _ => J i) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi
      rw [show R = _ from rfl, mem_filter, mem_range] at hi
      exact mem_filter.2 ⟨mem_range.2 (Ic hi.1 hi.2.1 hi.2.2), rleft i⟩
    · intro i hi
      rw [show L = _ from rfl, mem_filter, mem_range] at hi
      exact mem_filter.2 ⟨mem_range.2 (Jc hi.1 hi.2), rright i⟩
    · intro i hi
      exact (fun h => JI h.1 h.2) (mem_filter.1 hi).2
    · intro i hi
      exact IJ (mem_filter.1 hi).2
  have delta : ∀ n ∈ range c,
      (wordY D n - wordX D n) - (wordY A n - wordX A n) =
        (if n % q = r₂ ∧ 1 ≤ n / q then d (I n) else 0) -
        (if n % q = r₁ then d n else 0) := by
    intro n hn
    have nc := mem_range.mp hn
    have nN : n < span A := nc.trans_le cN
    have xn := DX n nN.le
    change 1 - wordX D n = 1 - wordX A n at xn
    have eqX : wordX D n = wordX A n := by omega
    rw [eqX, show wordY D n - wordX A n - (wordY A n - wordX A n) =
      bit D .Y n - bit A .Y n by change _ = wordY D n - wordY A n; ring]
    rw [DY n nN.le]
    by_cases left : n % q = r₁
    · have nright : ¬(n % q = r₂ ∧ 1 ≤ n / q) := fun r => ne (left.symm.trans r.1)
      rw [ite_eq_left ⟨nN, left⟩, ite_eq_right nright, ite_eq_left left]
      dsimp [d, J]
      ring
    rw [ite_eq_right (fun h => left h.2), ite_eq_right left]
    by_cases right : n % q = r₂ ∧ 1 ≤ n / q
    · rw [ite_eq_left ⟨nN, right⟩, ite_eq_left right, sub_zero]
      dsimp only [d]
      rw [JI right.1 right.2]
      change max (bit A .Y (I n)) (bit A .Y n) - bit A .Y n =
        bit A .Y (I n) - min (bit A .Y (I n)) (bit A .Y n)
      omega
    · rw [ite_eq_right (fun h => right h.2), ite_eq_right right, sub_self, sub_self]
  unfold heightTo
  rw [← sub_eq_zero, ← sum_sub_distrib, sum_congr rfl delta, sum_sub_distrib,
    ← sum_filter, ← sum_filter, sums, sub_self]

/-- The cuts before aligned rows are the cuts between the full and short padded blocks. -/
theorem DirectedSorted.height_at_aligned_cut {N p : ℕ} {C C' : Diagram}
    {LF LS : List (Option (Label × ℕ))} {P : SortPadding N p C C' LF LS} {r₁ r₂ : ℕ}
    (S : DirectedSorted P r₁ r₂) (r₁q : r₁ < P.q) (r₂0 : 0 < r₂)
    (order : r₂ < P.F) (r₁F : P.F ≤ r₁) {t : ℕ} (ht : P.q * t + P.F ≤ span P.A) :
    heightTo S.D (P.q * t + P.F) = heightTo P.A (P.q * t + P.F) ∧
      heightTo S.E (P.q * t + P.F) = heightTo P.B (P.q * t + P.F) := by
  have paired (i : ℕ) : P.q * i + r₁ < P.q * t + P.F ↔
      P.q * (i + 1) + r₂ < P.q * t + P.F := by
    constructor
    · intro h
      have it : i < t := by
        by_contra! h'
        have e := Nat.mul_le_mul_left P.q h'
        omega
      have e := Nat.mul_le_mul_left P.q (show i + 1 ≤ t by omega)
      omega
    · intro h
      have it : i < t := by
        by_contra! h'
        have e := Nat.mul_le_mul_left P.q (show t + 1 ≤ i + 1 by omega)
        rw [mul_add, mul_one] at e
        omega
      have e := Nat.mul_le_mul_left P.q (show i + 1 ≤ t by omega)
      rw [mul_add, mul_one] at e
      omega
  have lt := order.trans_le r₁F
  exact ⟨heightTo_eq_of_directed_cut r₁q (lt.trans r₁q) lt.ne' ht paired S.DX S.DY,
    heightTo_eq_of_directed_cut r₁q (lt.trans r₁q) lt.ne'
      (P.spanB.symm ▸ ht) paired (fun n hn => S.EX n (P.spanB ▸ hn))
      (fun n hn => by rw [P.spanB] at hn ⊢; exact S.EY n hn)⟩

private theorem turned_bits_eq {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    {n : ℕ} (hs : span A = span B) (hn : n ≤ span A)
    (agree : ∀ l, bit A l (span A - n) = bit B l (span A - n)) :
    ∀ l, bit (rotate A) l n = bit (rotate B) l n := by
  intro l
  rw [bit_rotate hA hn, bit_rotate hB (hs ▸ hn), ← hs, agree]

private theorem unturn_bits_eq {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    {n : ℕ} (hs : span A = span B) (hn : n ≤ span A)
    (agree : ∀ l, bit (rotate A) l (span A - n) = bit (rotate B) l (span A - n)) :
    ∀ l, bit A l n = bit B l n := by
  intro l
  have eq := agree l.swap
  rw [bit_rotate hA (Nat.sub_le _ _), bit_rotate hB (hs ▸ Nat.sub_le _ _),
    ← hs, Label.swap_swap, Nat.sub_sub_self hn] at eq
  omega

/-- The directed sort retains the lag when the first differing aligned row still differs.
The difference may be on a sorted operand. -/
theorem DirectedSorted.lag_on_turn_of_difference {N p : ℕ} {C C' : Diagram}
    {LF LS : List (Option (Label × ℕ))} {P : SortPadding N p C C' LF LS} {r₁ r₂ a b k : ℕ}
    (S : DirectedSorted P r₁ r₂) (r₁q : r₁ < P.q) (r₂0 : 0 < r₂)
    (order : r₂ < P.F) (r₁F : P.F ≤ r₁)
    (oldLag : IsLag P.counterexample.left P.counterexample.right (P.q * a))
    (ab : a ≤ b) (row : P.q * b ≤ k) (kb : k < P.q * (b + 1)) (kN : k < span P.A)
    (before : ∀ n < P.q * b, ∀ l, bit (rotate P.A) l n = bit (rotate P.B) l n)
    (diff : ∃ l, bit (rotate S.D) l k ≠ bit (rotate S.E) l k) :
    IsLag (isConnectedSkew_rotate S.hD) (isConnectedSkew_rotate S.hE) (P.q * a) := by
  let M := span C / p
  have q0 := Nat.zero_lt_of_lt r₁q
  have F0 : 0 < P.F := r₂0.trans order
  have Fq : P.F < P.q := by have := P.shortRoom; omega
  have qN : span P.A + 1 = P.q * M + P.F := by
    rw [P.spanA]
    change P.q * M + (P.F - 1) + 1 = P.q * M + P.F
    omega
  have bM : b ≤ M := by
    by_contra! big
    have le := Nat.mul_le_mul_left P.q (show M + 1 ≤ b by omega)
    rw [mul_add, mul_one] at le
    omega
  let c := P.q * (M - b) + P.F
  have cEq : c + P.q * b = span P.A + 1 := by
    rw [qN, show c = P.q * (M - b) + P.F from rfl]
    have e := congrArg (P.q * ·) (Nat.sub_add_cancel bM)
    rw [mul_add] at e
    omega
  have oldAgree : ∀ n, c ≤ n → n ≤ span P.A → ∀ l, bit P.A l n = bit P.B l n :=
    fun n cn hn => unturn_bits_eq P.counterexample.left P.counterexample.right
      P.spanB.symm hn (before _ (by omega))
  have paired (i : ℕ) : P.q * i + r₁ < c ↔ P.q * (i + 1) + r₂ < c := by
    change P.q * i + r₁ < P.q * (M - b) + P.F ↔
      P.q * (i + 1) + r₂ < P.q * (M - b) + P.F
    constructor
    · intro h
      have it : i < M - b := by
        by_contra! ge
        have := Nat.mul_le_mul_left P.q ge
        omega
      have := Nat.mul_le_mul_left P.q (show i + 1 ≤ M - b by omega)
      omega
    · intro h
      have it : i < M - b := by
        by_contra! ge
        have e := Nat.mul_le_mul_left P.q (show M - b + 1 ≤ i + 1 by omega)
        rw [mul_add, mul_one] at e
        omega
      have e := Nat.mul_le_mul_left P.q (show i + 1 ≤ M - b by omega)
      rw [mul_add, mul_one] at e
      omega
  have newAgree : ∀ n, c ≤ n → n ≤ span P.A → ∀ l, bit S.D l n = bit S.E l n := by
    intro n cn hn l
    cases l
    · rw [S.DX n hn, S.EX n hn, oldAgree n cn hn]
    rw [S.DY n hn, S.EY n hn, oldAgree n cn hn]
    split_ifs with left right
    · let J := (n / P.q + 1) * P.q + r₂
      have back : n / P.q * P.q + r₁ = n := left.2 ▸ Nat.div_add_mod' n P.q
      have Jc : c ≤ J := by
        by_contra! bad
        have lt := (paired (n / P.q)).2 (by rw [mul_comm]; exact bad)
        rw [mul_comm, back] at lt
        omega
      by_cases hJ : J ≤ span P.A
      · rw [oldAgree J Jc hJ]
      · have J0 : J ≠ 0 := by
          have pos : 0 < span P.A := SkewRestorationClock.Words.span_pos P.counterexample.left
          omega
        have ea : ¬J < span P.A := by omega
        have eb : ¬J < span P.B := by rw [P.spanB]; omega
        have eJ : bit P.A .Y J = bit P.B .Y J := by
          change wordY P.A J = wordY P.B J
          simp [wordY, J0, ea, eb]
        change min _ (bit P.A .Y J) = min _ (bit P.B .Y J)
        rw [eJ]
    · let I := (n / P.q - 1) * P.q + r₁
      have back : n / P.q * P.q + r₂ = n := right.2.1 ▸ Nat.div_add_mod' n P.q
      have Ic : c ≤ I := by
        by_contra! bad
        have lt := (paired (n / P.q - 1)).1 (by rw [mul_comm]; exact bad)
        rw [Nat.sub_add_cancel right.2.2, mul_comm, back] at lt
        omega
      have In : I ≤ span P.A := by
        have le := Nat.mul_le_mul_right P.q (show n / P.q - 1 + 1 ≤ n / P.q by
          have hh := right.2.2
          omega)
        rw [add_mul, one_mul] at le
        have last := Nat.div_mul_le_self n P.q
        change (n / P.q - 1) * P.q + r₁ ≤ span P.A
        omega
      rw [oldAgree I Ic In]
    · rfl
  let hA' := isConnectedSkew_rotate P.counterexample.left
  let hB' := isConnectedSkew_rotate P.counterexample.right
  let hD' := isConnectedSkew_rotate S.hD
  let hE' := isConnectedSkew_rotate S.hE
  have sa' : span (rotate P.A) = span P.A := span_rotate
  have sb' : span (rotate P.B) = span P.A := span_rotate.trans P.spanB
  have sd' : span (rotate S.D) = span P.A := span_rotate.trans S.spanD
  have se' : span (rotate S.E) = span P.A := span_rotate.trans S.spanE
  have rotated :=
    oldLag.rotate P.counterexample.left P.counterexample.right P.counterexample.coequal
  have jN : P.q * a < span P.A := oldLag.lt_span
  have j0 : 0 < P.q * a :=
    Nat.pos_of_ne_zero fun z => oldLag.differ (by rw [z, uA_zero, uA_zero])
  have turnHeight (n : ℕ) (nd : P.q ∣ n) (n0 : 0 < n) (nN : n < span P.A) :
      heightB (rotate S.E) (n - 1) = heightB (rotate P.B) (n - 1) := by
    obtain ⟨t, rfl⟩ := nd
    have tM : t ≤ M := by
      by_contra! bad
      have := Nat.mul_le_mul_left P.q (show M + 1 ≤ t by omega)
      rw [mul_add, mul_one] at this
      omega
    have age := congrArg (P.q * ·) (Nat.sub_add_cancel tM)
    rw [mul_add] at age
    have off : P.q * (M - t) + P.F = span P.A - P.q * t + 1 := by omega
    have eq := (S.height_at_aligned_cut r₁q r₂0 order r₁F (t := M - t) (by rw [off]; omega)).2
    rw [off, heightTo_succ_eq, heightTo_succ_eq] at eq
    rw [heightB_rotate S.hE (by rw [S.spanE]; omega),
      heightB_rotate P.counterexample.right (by rw [P.spanB]; omega), S.spanE, P.spanB,
      show span P.A - 1 - (P.q * t - 1) = span P.A - P.q * t by omega]
    exact eq
  have newTurn : ∀ n < P.q * b, ∀ l, bit (rotate S.D) l n = bit (rotate S.E) l n := by
    intro n hn
    have bN : P.q * b ≤ span P.A := row.trans kN.le
    refine turned_bits_eq S.hD S.hE (S.spanD.trans S.spanE.symm)
      (S.spanD.symm ▸ (hn.trans_le bN).le) ?_
    rw [S.spanD]
    exact newAgree _ (by omega) (Nat.sub_le _ _)
  have wordPair : ∀ {U V : Diagram} {n : ℕ}, (∀ l, bit U l n = bit V l n) →
      wordX U n = wordX V n ∧ wordY U n = wordY V n := by
    intro U V n eq
    have hx := eq .X
    change 1 - wordX U n = 1 - wordX V n at hx
    exact ⟨by omega, eq .Y⟩
  have co' : cellSchur (rotate S.E) = cellSchur (rotate S.D) := by
    rw [cellSchur_rotate, cellSchur_rotate, S.coequal]
  have coAB' : cellSchur (rotate P.A) = cellSchur (rotate P.B) := by
    rw [cellSchur_rotate, cellSchur_rotate, P.counterexample.coequal]
  have grid : ∀ n ≤ span (rotate S.E), ¬P.q ∣ n → coeff n (ratio hE' hD') = 0 := by
    intro n hn nd
    have hn' : n ≤ span S.D := S.spanD.symm ▸ (se' ▸ hn)
    exact (paired_ratio S.hD S.hE S.coequal hn').symm.trans (S.grid n hn' nd)
  suffices backLag : IsLag hE' hD' (P.q * a) from
    ⟨sd'.symm ▸ jN, fun i hi => (backLag.agree i hi).symm, backLag.differ.symm⟩
  refine lag_of_cut_and_grid_difference hE' hD' co' j0 (se'.symm ▸ jN)
    (se'.symm ▸ kN) (fun n hn => wordPair (newTurn n (hn.trans_le (Nat.mul_le_mul_left P.q ab))))
    ((turnHeight (P.q * a) (dvd_mul_right _ _) j0 jN).trans
      (cutAtLag (rotate P.B) (rotate P.A) hB' hA' coAB'.symm (P.q * a)
        ⟨sb'.symm ▸ jN, fun i hi => (rotated.agree i hi).symm, rotated.differ.symm⟩))
    grid (fun n nd an nk eq => ?_) ?_
  · have nb : n ≤ P.q * b := by
      obtain ⟨t, rfl⟩ := nd
      by_contra! more
      have bt : b < t := Nat.lt_of_mul_lt_mul_left more
      exact (not_le_of_gt kb) ((Nat.mul_le_mul_left _ (show b + 1 ≤ t by omega)).trans nk)
    have nN := nk.trans_lt kN
    have old := (turnHeight n nd (by omega) nN).symm.trans eq
    exact rotated.differ.symm (uA_eq_of_cut hB' hA' (sb'.symm ▸ (show n - 1 < span P.A by omega))
      (sa'.symm ▸ (show n - 1 < span P.A by omega)) old
      (fun i hi => wordPair (before i (by omega))) (P.q * a) (by omega))
  · obtain ⟨l, hd⟩ := diff
    exact ⟨l, hd.symm⟩

/-- An outside difference in the first relevant row suffices to retain the directed lag. -/
theorem DirectedSorted.lag_on_turn {N p : ℕ} {C C' : Diagram}
    {LF LS : List (Option (Label × ℕ))} {P : SortPadding N p C C' LF LS} {r₁ r₂ a b k : ℕ}
    (S : DirectedSorted P r₁ r₂) (r₁q : r₁ < P.q) (r₂0 : 0 < r₂)
    (order : r₂ < P.F) (r₁F : P.F ≤ r₁)
    (oldLag : IsLag P.counterexample.left P.counterexample.right (P.q * a))
    (ab : a ≤ b) (row : P.q * b ≤ k) (kb : k < P.q * (b + 1)) (kN : k < span P.A)
    (before : ∀ n < P.q * b, ∀ l, bit (rotate P.A) l n = bit (rotate P.B) l n)
    (outside : ∃ l, (l = .X → (span P.A - k) % P.q ≠ r₁ ∧ (span P.A - k) % P.q ≠ r₂) ∧
      bit (rotate P.A) l k ≠ bit (rotate P.B) l k) :
    IsLag (isConnectedSkew_rotate S.hD) (isConnectedSkew_rotate S.hE) (P.q * a) := by
  apply S.lag_on_turn_of_difference r₁q r₂0 order r₁F oldLag ab row kb kN before
  obtain ⟨l, condition, diff⟩ := outside
  refine ⟨l, fun he => diff ?_⟩
  have left := bit_rotate S.hD (k := k) (S.spanD.symm ▸ kN.le) l
  have right := bit_rotate S.hE (k := k) (S.spanE.symm ▸ kN.le) l
  have oldA := bit_rotate P.counterexample.left kN.le l
  have oldB := bit_rotate P.counterexample.right (P.spanB.symm ▸ kN.le) l
  rw [S.spanD] at left
  rw [S.spanE] at right
  rw [P.spanB] at oldB
  rw [left, right] at he
  rw [oldA, oldB]
  let u := span P.A - k
  have uN : u ≤ span P.A := Nat.sub_le _ _
  cases l
  · obtain ⟨left, right⟩ := condition rfl
    change 1 - bit S.D .Y u = 1 - bit S.E .Y u at he
    rw [S.DY u uN, S.EY u uN, ite_eq_right (fun h => left h.2),
      ite_eq_right (fun h => right h.2.1), ite_eq_right (fun h => left h.2),
      ite_eq_right (fun h => right h.2.1)] at he
    exact he
  · change 1 - bit S.D .X u = 1 - bit S.E .X u at he
    rw [S.DX u uN, S.EX u uN] at he
    exact he

/-- An original common prefix in the turned reading remains common after padding. The complete
turned ages are precisely the reversed rows consisting of a short block and the next full block. -/
theorem SortPadding.agree_turn_before_age {N p : ℕ} {C C' : Diagram}
    {LF LS : List (Option (Label × ℕ))} (P : SortPadding N p C C' LF LS)
    (hC : IsConnectedSkew C) (hC' : IsConnectedSkew C') (spanEq : span C = span C')
    (p0 : 0 < p) {b : ℕ} (bM : b ≤ span C / p)
    (memF : ∀ x, some x ∈ LF → x.2 ≤ span C % p)
    (memS : ∀ x, some x ∈ LS → span C % p < x.2 ∧ x.2 < p)
    (before : ∀ n < p * b, ∀ l, bit (rotate C) l n = bit (rotate C') l n) :
    ∀ n < P.q * b, ∀ l, bit (rotate P.A) l n = bit (rotate P.B) l n := by
  let M := span C / p
  let w := span C % p
  have wp : w < p := Nat.mod_lt _ p0
  have q0 : 0 < P.q := by have := P.counterexample.one_lt; omega
  have F0 : 0 < P.F := by have := P.fullRoom; omega
  have oldSpan : p * M + w = span C := Nat.div_add_mod _ _
  have newSpan : P.q * M + P.F = span P.A + 1 := by rw [P.spanA]; change _ = P.q * M + _ + 1; omega
  have cutOld : p * (M - b) + (w + 1) + p * b = span C + 1 := by
    have eq : p * ((M - b) + b) = p * M := congrArg (p * ·) (Nat.sub_add_cancel bM)
    rw [mul_add] at eq
    omega
  have cutNew : P.q * (M - b) + P.F + P.q * b = span P.A + 1 := by
    have eq : P.q * ((M - b) + b) = P.q * M := congrArg (P.q * ·) (Nat.sub_add_cancel bM)
    rw [mul_add] at eq
    omega
  intro n hn
  have nb : n ≤ span P.A := by
    have le : P.q * b ≤ P.q * M := Nat.mul_le_mul_left _ bM
    omega
  refine turned_bits_eq P.counterexample.left P.counterexample.right P.spanB.symm nb ?_
  let k := span P.A - n
  let t := k / P.q
  let s := k % P.q
  have dec : P.q * t + s = k := Nat.div_add_mod _ _
  have sq : s < P.q := Nat.mod_lt _ q0
  have kN : k ≤ span P.A := Nat.sub_le _ _
  have row : P.q * (M - b) + P.F ≤ k := by omega
  have tb : M - b ≤ t := by
    by_contra! lo
    have le := Nat.mul_le_mul_left P.q (show t + 1 ≤ M - b by omega)
    rw [mul_add, mul_one] at le
    omega
  have tM : t ≤ M := by
    by_contra! gt
    have le := Nat.mul_le_mul_left P.q (show M + 1 ≤ t by omega)
    rw [mul_add, mul_one] at le
    have := P.shortRoom
    omega
  have agree (j : ℕ) (hj : j ≤ span C) (fit : p * (M - b) + (w + 1) ≤ j) (l : Label) :
      bit C l j = bit C' l j :=
    unturn_bits_eq hC hC' spanEq hj (before _ (by omega)) l
  have block (L : List (Option (Label × ℕ))) (z : ℕ) (l : Label)
      (h : ∀ x, some x ∈ L → bit C x.1 (p * t + x.2) = bit C' x.1 (p * t + x.2)) :
      padBit C p (2 * p + 1) L l t z = padBit C' p (2 * p + 1) L l t z := by
    unfold padBit
    by_cases first : z < 2 * p + 1
    · simp [first]
    by_cases fits : z < 2 * p + 1 + L.length
    swap
    · simp [first, fits]
    rw [ite_eq_right first, ite_eq_right first, ite_eq_left fits, ite_eq_left fits]
    cases r : (L[z - (2 * p + 1)]?).join with
    | none => rfl
    | some x =>
      change (if l = .Y then bit C x.1 (p * t + x.2) else 1) =
        (if l = .Y then bit C' x.1 (p * t + x.2) else 1)
      rw [h x (List.mem_of_getElem? (Option.join_eq_some_iff.1 r))]
  intro l
  by_cases sf : s < P.F
  · have h' := P.fullBits l t s sf (dec.symm ▸ kN)
    rw [dec] at h'
    rw [h'.1, h'.2, block LF s l (fun x hx => ?_)]
    have xr := memF x hx
    have le := Nat.mul_le_mul_left p tM
    have gt : M - b < t := by
      by_contra! e
      have ee : t = M - b := by omega
      rw [ee] at dec
      omega
    have ge := Nat.mul_le_mul_left p (show (M - b) + 1 ≤ t by omega)
    rw [mul_add, mul_one] at ge
    exact agree _ (by omega) (by omega) x.1
  · have e : P.F + (s - P.F) = s := by omega
    have h' := P.shortBits l t (s - P.F) (by rw [e]; exact sq) (by rwa [e, dec])
    rw [e, dec] at h'
    rw [h'.1, h'.2, block LS (s - P.F) l (fun x hx => ?_)]
    obtain ⟨xr, xp⟩ := memS x hx
    have lt : t < M := by
      by_contra! e
      have ee : t = M := by omega
      rw [ee] at dec
      omega
    have le := Nat.mul_le_mul_left p (show t + 1 ≤ M by omega)
    rw [mul_add, mul_one] at le
    have ge := Nat.mul_le_mul_left p tb
    exact agree _ (by omega) (by omega) x.1
/-- An unchanged differing item in a reversed aligned row gives the outside-difference witness
for `DirectedSorted.lag_on_turn`. The original full visit has age `M - b`; the original short
visit has age `M - b - 1`. -/
theorem SortPadding.outside_turn_at_age {N p : ℕ} {C C' : Diagram}
    {LF LS : List (Option (Label × ℕ))} (P : SortPadding N p C C' LF LS)
    (short : Bool) {i b t r₁ r₂ : ℕ} {x : Label × ℕ}
    (get : (if short then LS else LF)[i]? = some (some x))
    (age : t + b + (if short then 1 else 0) = span C / p)
    (diff : bit C x.1 (p * t + x.2) ≠ bit C' x.1 (p * t + x.2))
    (avoid₁ : (if short then P.F else 0) + (2 * p + 1 + i) ≠ r₁)
    (avoid₂ : (if short then P.F else 0) + (2 * p + 1 + i) ≠ r₂) :
    ∃ k, P.q * b ≤ k ∧ k < P.q * (b + 1) ∧ k < span P.A ∧
      ∃ l, (l = .X → (span P.A - k) % P.q ≠ r₁ ∧ (span P.A - k) % P.q ≠ r₂) ∧
        bit (rotate P.A) l k ≠ bit (rotate P.B) l k := by
  let r := (if short then P.F else 0) + (2 * p + 1 + i)
  obtain ⟨r0, rq, rs, bits⟩ := P.item short get
  change r < P.q at rq
  change 0 < r at r0
  let j := P.q * t + r
  let k := span P.A - j
  have bounds : j ≤ span P.A ∧ P.q * b ≤ k ∧ k < P.q * (b + 1) := by
    cases s : short
    · have rr : r < P.F - 1 := by simpa [r, s] using rs
      have h := congrArg (P.q * ·) age
      simp only [s, Bool.false_eq_true, ↓reduceIte, add_zero, mul_add] at h
      have hs := P.spanA
      change P.q * t + r ≤ span P.A ∧ P.q * b ≤ span P.A - (P.q * t + r) ∧
        span P.A - (P.q * t + r) < P.q * (b + 1)
      rw [mul_add, mul_one]
      have room := P.shortRoom
      omega
    · have rr : P.F ≤ r := by simp [r, s]
      have h := congrArg (P.q * ·) age
      simp only [s, ↓reduceIte, mul_add, mul_one] at h
      have hs := P.spanA
      change P.q * t + r ≤ span P.A ∧ P.q * b ≤ span P.A - (P.q * t + r) ∧
        span P.A - (P.q * t + r) < P.q * (b + 1)
      rw [mul_add, mul_one]
      omega
  have kj : span P.A - k = j := by omega
  have ep : j % P.q = r := by dsimp [j]; rw [mul_comm P.q, Nat.mul_add_mod', Nat.mod_eq_of_lt rq]
  have kN : k < span P.A := by dsimp [k, j]; omega
  refine ⟨k, bounds.2.1, bounds.2.2, kN, .X, fun _ => ?_, ?_⟩
  · rw [kj, ep]
    exact ⟨avoid₁, avoid₂⟩
  · rw [bit_rotate P.counterexample.left kN.le,
      bit_rotate P.counterexample.right (P.spanB.symm ▸ kN.le), P.spanB, kj]
    have carry := bits t bounds.1
    rw [show Label.X.swap = .Y from rfl, carry.1, carry.2]
    intro e
    apply diff
    omega
end SkewExistenceAyb.PhaseCoords.SortForm
