/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.Minimal
import SkewExistenceAyb.Grids.ShortenAux

/-!
# The two shortenings of `subsec:sort`

Two full slots `P ≠ Q` are moved to the short family: `P` loses its first bit and `Q` its last one.

* If `P` starts in zero and `Q` ends in one, this is division by the age variable and truncation.
* If `Q ⊆ P`, both start in one and `Q` ends in zero, the pair of signals `(Q, P)` is replaced by
  `Q mod T ^ M` and `(P - c Q) / T`.

`IsMinimal.no_shortening`: in a minimal counterexample neither applies to a pair of which one list
is nonconstant, provided the new heights are positive.
-/

open private sig_eq_zero exists_coord from SkewExistenceAyb.Induction.Quotient

namespace SkewExistenceAyb.Grids

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
open SkewExistenceAyb.Induction PowerSeries Finset

variable {C D E : Diagram}

/-! ### The shortening -/

theorem sum_getElem?_elim {α : Type*} (L : List α) (g : α → ℤ) :
    ∑ i ∈ range L.length, (L[i]?).elim 0 g = (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, sum_range_succ']
    simp only [List.getElem?_cons_succ, ih, List.getElem?_cons_zero, Option.elim_some,
      List.map_cons, List.sum_cons, add_comm]

theorem coeff_mul_mk_congr (R : PowerSeries HField) {f g : ℕ → HField} {t : ℕ}
    (h : ∀ j ≤ t, f j = g j) : coeff t (R * mk f) = coeff t (R * mk g) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  rw [coeff_mk, coeff_mk, h x.2 (by omega)]

/-- A gridded multiplier acts on the positions of one residue as on the age series. -/
theorem coeff_age (R : PowerSeries HField) {p m : ℕ} (p0 : 0 < p)
    (grid : ∀ j ≤ m, coeff j R ≠ 0 → p ∣ j) (a : ℕ → HField) {t r : ℕ} (h : p * t + r ≤ m)
    (hr : r < p) :
    coeff (p * t + r) (R * mk a)
      = coeff t ((mk fun n => coeff (p * n) R) * mk fun j => a (p * j + r)) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_mk]
  have sub : (range (t + 1)).image (p * ·) ⊆ range (p * t + r + 1) := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hx
    rw [mem_range] at hn ⊢
    have := Nat.mul_le_mul_left p (show n ≤ t by omega)
    omega
  rw [← sum_subset sub (fun j hj hn => ?_), sum_image (fun x _ y _ e =>
    Nat.eq_of_mul_eq_mul_left p0 e)]
  · refine sum_congr rfl fun n hn => ?_
    rw [mem_range] at hn
    have h1 : p * (t - n) + p * n = p * t := by rw [← mul_add, Nat.sub_add_cancel (by omega)]
    rw [show p * t + r - p * n = p * (t - n) + r by omega]
  · rw [mem_range] at hj
    by_cases c : coeff j R = 0
    · rw [c, zero_mul]
    obtain ⟨n, rfl⟩ := grid j (by omega) c
    refine absurd (mem_image.2 ⟨n, mem_range.2 ?_, rfl⟩) hn
    refine Nat.lt_succ_of_le (not_lt.1 fun c' => ?_)
    have := Nat.mul_le_mul_left p (show t + 1 ≤ n by omega)
    rw [mul_add, mul_one] at this
    omega

set_option maxHeartbeats 2000000 in
-- one construction with many local definitions
/-- **The two shortenings fail in a minimal counterexample.**  `P ≠ Q` are full slots; `P` starts
with `e` and `Q` ends with `1 - e` on both words.  For `e = 0` this is the first shortening.  For
`e = 1` it is the second one: `Q` also starts with one, is contained in `P` on both words, and the
new heights are positive.  Then neither list is nonconstant. -/
theorem IsMinimal.no_shortening {N p : ℕ} (h : IsMinimal N D E p) {P Q : Label × ℕ}
    (PQ : P ≠ Q) (Pw : P.2 ≤ span D % p) (Qw : Q.2 ≤ span D % p) (e : ℤ)
    (headD : bit D P.1 P.2 = e) (headE : bit E P.1 P.2 = e)
    (lastD : bit D Q.1 (p * (span D / p) + Q.2) = 1 - e)
    (lastE : bit E Q.1 (p * (span D / p) + Q.2) = 1 - e)
    (nest : e = 1 → ∀ C, C = D ∨ C = E → bit C Q.1 Q.2 = 1 ∧
      ∀ t ≤ span D / p, bit C Q.1 (p * t + Q.2) = 1 → bit C P.1 (p * t + P.2) = 1)
    (pos : e = 1 → ∀ C, C = D ∨ C = E →
      (∀ t, 0 < t → t ≤ span D / p → 2 ≤ heightTo C (p * t) + bit C P.1 (p * t + P.2)) ∧
      ∀ t < span D / p, bit C Q.1 (p * t + Q.2) < heightTo C (p * t + (span D % p + 1)))
    (varies : ¬SlotConstant D E p P ∨ ¬SlotConstant D E p Q) : False := by
  classical
  have p0 : 0 < p := by have := h.one_lt; omega
  have M0 := h.blocks_pos
  have hD := h.left
  have hE := h.right
  have co := h.coequal
  have sE : span E = span D := h.spans
  have hgrid := h.grid
  set m := span D with hm
  set M := m / p with hM
  set w := m % p with hw
  have dec : p * M + w = m := Nat.div_add_mod _ _
  have wp : w < p := Nat.mod_lt _ p0
  have pM : p ≤ p * M := Nat.le_mul_of_pos_right p M0
  have m0 : 0 < m := by omega
  have e01 : e = 0 ∨ e = 1 := headD ▸ bit_binary hD P.1 (show P.2 ≤ span D by omega)
  have mono : ∀ a b : ℕ, a ≤ b → p * a ≤ p * b := fun a b c => Nat.mul_le_mul_left p c
  -- the slots
  set SF := fullSlots w with hSF
  set SS := shortSlots p w with hSS
  have PSF : P ∈ SF := mem_fullSlots.2 Pw
  have QSF : Q ∈ SF := mem_fullSlots.2 Qw
  set lF := (SF \ {P, Q}).toList with hlF
  set lS : List ((Label × ℕ) × ℕ) := SS.toList.map (·, 0) ++ [(P, 1), (Q, 0)] with hlS
  have memF : ∀ x, x ∈ lF ↔ x.2 ≤ w ∧ x ≠ P ∧ x ≠ Q := fun x => by
    rw [hlF, mem_toList, mem_sdiff, mem_insert, mem_singleton, hSF, mem_fullSlots, not_or]
  have memS : ∀ y, y ∈ lS ↔ (w < y.1.2 ∧ y.1.2 < p ∧ y.2 = 0) ∨ y = (P, 1) ∨ y = (Q, 0) := by
    intro y
    simp only [hlS, List.mem_append, List.mem_map, mem_toList, hSS, mem_shortSlots,
      List.mem_cons, List.not_mem_nil, or_false]
    refine or_congr_left ⟨?_, fun ⟨a, b, c⟩ => ⟨y.1, ⟨a, b⟩, Prod.ext rfl c.symm⟩⟩
    rintro ⟨x, ⟨a, b⟩, rfl⟩
    exact ⟨a, b, rfl⟩
  set J := 2 with hJ
  set nF := lF.length with hnF
  set nS := lS.length with hnS
  set fF := J + w with hfF
  set fS := J + (p - w) with hfS
  set F := J + nF + fF with hF
  set S := J + nS + fS with hS
  set q := F + S with hq
  have q0 : 0 < q := by omega
  set m' := q * M + (F - 1) with hm'
  -- the values of the items
  set bg : Diagram → Label → ℕ → ℤ := fun C l k => if k ≤ m then bit C l k else 0 with hbg
  set u : Diagram → ℕ → ℕ → ℤ := fun C t i =>
    (lF[i]?).elim 0 fun x => bg C x.1 (p * t + x.2) with hu
  set v : Diagram → ℕ → ℕ → ℤ := fun C t i =>
    (lS[i]?).elim 0 fun y => bg C y.1.1 (p * (t + y.2) + y.1.2) with hv
  have bg01 : ∀ C : Diagram, IsConnectedSkew C → span C = m → ∀ l k,
      bg C l k = 0 ∨ bg C l k = 1 := by
    intro C hC sC l k
    simp only [hbg]
    split_ifs with c
    · exact bit_binary hC l (sC.symm ▸ c)
    · exact Or.inl rfl
  have bgin : ∀ (C : Diagram) l k, k ≤ m → bg C l k = bit C l k := fun C l k c => by
    simp only [hbg, ite_eq_left c]
  have inF : ∀ (r t : ℕ), r ≤ w → t ≤ M → p * t + r ≤ m := fun r t hr ht => by
    have := mono t M ht
    omega
  have inS : ∀ (r t : ℕ), r < p → t < M → p * t + r ≤ m := fun r t hr ht => by
    have := mono (t + 1) M (by omega)
    rw [mul_add, mul_one] at this
    omega
  have sumF : ∀ (C : Diagram) (t : ℕ), t ≤ M → ∑ i ∈ range nF, u C t i
      = ∑ x ∈ SF, bit C x.1 (p * t + x.2) - bit C P.1 (p * t + P.2)
        - bit C Q.1 (p * t + Q.2) := by
    intro C t ht
    rw [hnF, sum_getElem?_elim, hlF, sum_map_toList, sum_sdiff_eq_sub
      (insert_subset PSF (singleton_subset_iff.2 QSF)), sum_pair PQ,
      sum_congr rfl fun x hx => bgin C x.1 _ (inF _ t (mem_fullSlots.1 hx) ht),
      bgin C _ _ (inF _ t Pw ht), bgin C _ _ (inF _ t Qw ht)]
    ring
  have sumS : ∀ (C : Diagram) (t : ℕ), t < M → ∑ i ∈ range nS, v C t i
      = ∑ x ∈ SS, bit C x.1 (p * t + x.2) + bit C P.1 (p * (t + 1) + P.2)
        + bit C Q.1 (p * t + Q.2) := by
    intro C t ht
    rw [hnS, sum_getElem?_elim, hlS, List.map_append, List.sum_append, List.map_map,
      sum_map_toList]
    simp only [Function.comp_def, add_zero, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    rw [sum_congr rfl fun x hx => bgin C x.1 _ (inS _ t (mem_shortSlots.1 hx).2 ht),
      bgin C _ _ (inF _ (t + 1) Pw (by omega)), bgin C _ _ (inF _ t Qw (by omega))]
    ring
  -- the new words
  have word : ∀ (C : Diagram), IsConnectedSkew C → span C = m → C = D ∨ C = E →
      bit C P.1 P.2 = e → bit C Q.1 (p * M + Q.2) = 1 - e →
      ∃ A : Diagram, IsConnectedSkew A ∧ span A = m' ∧
        (∀ l t s, s < F → q * t + s ≤ span A → bit A l (q * t + s) = layerBit J nF (u C) l t s) ∧
        (∀ l t s, F + s < q → q * t + (F + s) ≤ span A →
          bit A l (q * t + (F + s)) = layerBit J nS (v C) l t s) := by
    intro C hC sC CDE head last
    set Eh : ℕ → ℤ := fun t => heightTo C (p * t) + bit C P.1 (p * t + P.2) - e with hEh
    set Hh : ℕ → ℤ := fun t =>
      heightTo C (p * t + (w + 1)) + 1 - e - bit C Q.1 (p * t + Q.2) with hHh
    have Hm : heightTo C (p * M + (w + 1)) = 0 := by
      rw [show p * M + (w + 1) = span C + 1 by omega]
      exact heightTo_end hC
    refine exists_layered_word J nF nS fF fS M (by omega) (by omega) (u C) (v C) ?_ ?_ Eh Hh
      ?_ ?_ ?_ ?_ ?_ ?_ hF hS hq
    · intro t i
      simp only [hu]
      rcases lF[i]? with _ | x
      · exact Or.inl rfl
      · exact bg01 C hC sC _ _
    · intro t i
      simp only [hv]
      rcases lS[i]? with _ | y
      · exact Or.inl rfl
      · exact bg01 C hC sC _ _
    · simp only [hEh, mul_zero, zero_add]
      rw [head, show heightTo C 0 = 0 from rfl]
      ring
    · intro t ht
      have a := heightTo_full C p w t
      rw [← hSF] at a
      simp only [hEh, hHh]
      rw [sumF C t ht, a]
      push_cast [hfF]
      ring
    · intro t ht
      have a := heightTo_short C wp t
      rw [← hSS] at a
      simp only [hEh, hHh]
      rw [sumS C t ht, a, hfS]
      push_cast [Nat.cast_sub wp.le]
      ring
    · intro t ht
      simp only [hHh]
      rcases e01 with c | c
      · have a := heightTo_pos hC (n := p * t + (w + 1)) (by omega)
          (by
            have := mono (t + 1) M (by omega)
            rw [mul_add, mul_one] at this
            omega)
        have b := bit_binary hC Q.1 (k := p * t + Q.2) (sC.symm ▸ inF _ t Qw ht.le)
        omega
      · have := (pos c C CDE).2 t ht
        omega
    · simp only [hHh]
      rw [Hm, last]
      ring
    · intro t ht t0
      simp only [hEh]
      rcases e01 with c | c
      · have a := heightTo_pos hC (n := p * t) (Nat.mul_pos p0 t0)
          (by have := inF 0 t (by omega) ht; omega)
        have b := bit_binary hC P.1 (k := p * t + P.2) (sC.symm ▸ inF _ t Pw ht)
        omega
      · have := (pos c C CDE).1 t t0 ht
        omega
  obtain ⟨A, hA, sA, bAF, bAS⟩ := word D hD rfl (Or.inl rfl) headD lastD
  obtain ⟨B, hB, sB, bBF, bBS⟩ := word E hE sE (Or.inr rfl) headE lastE
  -- the places of the slots
  set off : Label × ℕ → ℕ := fun x =>
    if x = P then F + (J + lS.idxOf (P, 1)) else if x = Q then F + (J + lS.idxOf (Q, 0))
    else if x.2 ≤ w then J + lF.idxOf x else F + (J + lS.idxOf (x, 0)) with hoff
  set δ : Label × ℕ → ℕ := fun x => if x = P then 1 else 0 with hδ
  set H' : Label × ℕ → ℕ := fun x =>
    if x.2 ≤ w ∧ x ≠ P ∧ x ≠ Q then M else M - 1 with hH'
  have get : ∀ {β : Type} [BEq β] [LawfulBEq β] (L : List β) (y : β), y ∈ L →
      L.idxOf y < L.length ∧ L[L.idxOf y]? = some y := by
    intro β _ _ L y hy
    have c := List.idxOf_lt_length_iff.2 hy
    exact ⟨c, by rw [List.getElem?_eq_getElem c, List.getElem_idxOf]⟩
  have place : ∀ x : Label × ℕ, x.2 < p →
      (x.2 ≤ w ∧ x ≠ P ∧ x ≠ Q ∧ ∃ i < nF, lF[i]? = some x ∧ off x = J + i) ∨
      (¬(x.2 ≤ w ∧ x ≠ P ∧ x ≠ Q) ∧ ∃ i < nS, lS[i]? = some (x, δ x) ∧ off x = F + (J + i)) := by
    intro x hx
    by_cases xP : x = P
    · have mem : ((P, 1) : (Label × ℕ) × ℕ) ∈ lS := (memS _).2 (Or.inr (Or.inl rfl))
      refine Or.inr ⟨fun c => c.2.1 xP, lS.idxOf (P, 1), (get lS _ mem).1, ?_, ?_⟩
      · simp only [hδ, ite_eq_left xP]
        rw [(get lS _ mem).2, xP]
      · simp only [hoff, ite_eq_left xP]
    by_cases xQ : x = Q
    · have mem : ((Q, 0) : (Label × ℕ) × ℕ) ∈ lS := (memS _).2 (Or.inr (Or.inr rfl))
      refine Or.inr ⟨fun c => c.2.2 xQ, lS.idxOf (Q, 0), (get lS _ mem).1, ?_, ?_⟩
      · simp only [hδ, ite_eq_right xP]
        rw [(get lS _ mem).2, xQ]
      · simp only [hoff, ite_eq_right xP, ite_eq_left xQ]
    by_cases xw : x.2 ≤ w
    · have mem : x ∈ lF := (memF x).2 ⟨xw, xP, xQ⟩
      exact Or.inl ⟨xw, xP, xQ, lF.idxOf x, (get lF _ mem).1, (get lF _ mem).2,
        by simp only [hoff, ite_eq_right xP, ite_eq_right xQ, ite_eq_left xw]⟩
    · have mem : (x, 0) ∈ lS := (memS _).2 (Or.inl ⟨by simp only []; omega, hx, rfl⟩)
      refine Or.inr ⟨fun c => xw c.1, lS.idxOf (x, 0), (get lS _ mem).1, ?_, ?_⟩
      · simp only [hδ, ite_eq_right xP]
        exact (get lS _ mem).2
      · simp only [hoff, ite_eq_right xP, ite_eq_right xQ, ite_eq_right xw]
  have obnd : ∀ x : Label × ℕ, x.2 < p → J ≤ off x ∧ off x < q := by
    intro x hx
    rcases place x hx with ⟨-, -, -, i, hi, -, c⟩ | ⟨-, i, hi, -, c⟩ <;> omega
  have offinj : ∀ x y : Label × ℕ, x.2 < p → y.2 < p → off x = off y → x = y := by
    intro x y hx hy c
    rcases place x hx with ⟨-, -, -, i, hi, gi, ci⟩ | ⟨-, i, hi, gi, ci⟩ <;>
      rcases place y hy with ⟨-, -, -, j, hj, gj, cj⟩ | ⟨-, j, hj, gj, cj⟩
    · have : i = j := by omega
      rw [this, gj] at gi
      exact (Option.some.inj gi).symm
    · omega
    · omega
    · have : i = j := by omega
      rw [this, gj] at gi
      exact ((Prod.mk.inj (Option.some.inj gi)).1).symm
  -- the items
  have item : ∀ x : Label × ℕ, x.2 < p → ∀ i ≤ H' x,
      q * i + off x < m' ∧ p * (i + δ x) + x.2 ≤ m ∧
      bit A .Y (q * i + off x) = bit D x.1 (p * (i + δ x) + x.2) ∧
      bit B .Y (q * i + off x) = bit E x.1 (p * (i + δ x) + x.2) := by
    intro x hx i hi
    rcases place x hx with ⟨xw, xP, xQ, k, hk, gk, ck⟩ | ⟨short, k, hk, gk, ck⟩
    · have iM : i ≤ M := by
        simp only [hH', ite_eq_left (show x.2 ≤ w ∧ x ≠ P ∧ x ≠ Q from ⟨xw, xP, xQ⟩)] at hi
        exact hi
      have d0 : δ x = 0 := by simp only [hδ, ite_eq_right xP]
      have lt : q * i + off x < m' := by
        have := Nat.mul_le_mul_left q iM
        omega
      have le := inF _ i xw iM
      have lb : ∀ (C : Diagram), layerBit J nF (u C) .Y i (J + k) = bit C x.1 (p * i + x.2) := by
        intro C
        rw [layerBit, ite_eq_right (show ¬J + k < J by omega),
          ite_eq_left (show J + k < J + nF by omega), ite_eq_left rfl, Nat.add_sub_cancel_left]
        simp only [hu, gk, Option.elim_some]
        exact bgin C _ _ le
      rw [d0, add_zero]
      refine ⟨lt, le, ?_, ?_⟩
      · rw [ck, bAF _ _ _ (by omega) (by omega), lb]
      · rw [ck, bBF _ _ _ (by omega) (by rw [sB]; omega), lb]
    · have iM : i < M := by
        simp only [hH', ite_eq_right short] at hi
        omega
      have lt : q * i + off x < m' := by
        have := Nat.mul_le_mul_left q (show i + 1 ≤ M by omega)
        have := (obnd x hx).2
        rw [mul_add, mul_one] at *
        omega
      have le : p * (i + δ x) + x.2 ≤ m := by
        simp only [hδ]
        split_ifs with c
        · exact inF _ _ (c ▸ Pw) (by omega)
        · exact inS _ _ hx iM
      have lb : ∀ (C : Diagram), layerBit J nS (v C) .Y i (J + k)
          = bit C x.1 (p * (i + δ x) + x.2) := by
        intro C
        rw [layerBit, ite_eq_right (show ¬J + k < J by omega),
          ite_eq_left (show J + k < J + nS by omega), ite_eq_left rfl, Nat.add_sub_cancel_left]
        simp only [hv, gk, Option.elim_some]
        exact bgin C _ _ le
      refine ⟨lt, le, ?_, ?_⟩
      · rw [ck, bAS _ _ _ (by omega) (by omega), lb]
      · rw [ck, bBS _ _ _ (by omega) (by rw [sB]; omega), lb]
  have HP : H' P = M - 1 := by
    simp only [hH']
    exact ite_eq_right fun c => c.2.1 rfl
  have HQ : H' Q = M - 1 := by
    simp only [hH']
    exact ite_eq_right fun c => c.2.2 rfl
  have hor : ∀ x : Label × ℕ, x ≠ P → x ≠ Q → x.2 < p → H' x = horizon m p x.2 := by
    intro x xP xQ _
    simp only [hH', horizon, ← hw, ← hM]
    by_cases c : x.2 ≤ w
    · rw [ite_eq_left ⟨c, xP, xQ⟩, ite_eq_left c]
    · rw [ite_eq_right fun d => c d.1, ite_eq_right c]
  have Pp : P.2 < p := by omega
  have Qp : Q.2 < p := by omega
  have PQ' : Q ≠ P := Ne.symm PQ
  have dP : δ P = 1 := by simp [hδ]
  have dne : ∀ x, x ≠ P → δ x = 0 := fun x c => by simp [hδ, c]
  -- the data on `D`
  set φ : ℕ → ℕ → HField := fun o j => sig hA .Y (q * j + o) with hφ
  set γ : Label × ℕ → HField := fun x => if x.2 = 0 then φ (off x) 0 else 1 with hγ
  set αQ : ℕ → HField := fun j =>
    if j < M then φ (off Q) j / γ Q else if j = M then (1 - (e : HField)) * sig hA .Y 1
    else 0 with hαQ
  set μ : HField := if e = 0 then 0 else if P.2 = 0 then 1 else sig hA .X 1 with hμ
  set lam : HField := if e = 0 then 1 else αQ 0 with hlam
  set αP : ℕ → HField := fun j =>
    if j = 0 then μ else if j ≤ M then (φ (off P) (j - 1) + μ * αQ j) / lam else 0 with hαP
  set α : Label × ℕ → ℕ → HField := fun x j =>
    if x = P then αP j else if x = Q then αQ j
    else if j ≤ H' x then φ (off x) j / γ x else 0 with hα
  set a : Label → ℕ → HField := fun l j => if j < m then α (l, j % p) (j / p) else 0 with ha
  have αPe : α P = αP := funext fun j => by simp only [hα, ite_eq_left]
  have αQe : α Q = αQ := funext fun j => by simp only [hα, ite_eq_right PQ', ite_eq_left]
  have αne : ∀ x j, x ≠ P → x ≠ Q → α x j = if j ≤ H' x then φ (off x) j / γ x else 0 :=
    fun x j c d => by simp only [hα, ite_eq_right c, ite_eq_right d]
  have zeroA : ∀ (x : Label × ℕ), x.2 < p → ∀ i ≤ H' x,
      bit D x.1 (p * (i + δ x) + x.2) = 0 → φ (off x) i = 0 := by
    intro x hx i hi h0
    obtain ⟨lt, -, bA, -⟩ := item x hx i hi
    exact sig_eq_zero hA (sA.symm ▸ lt) (show bit A _ _ = 0 from bA.trans h0)
  have γ0 : ∀ x : Label × ℕ, x.2 < p → x ≠ P → γ x ≠ 0 := by
    intro x hx xP
    simp only [hγ]
    split_ifs with c
    swap
    · exact one_ne_zero
    have le : 0 ≤ H' x := Nat.zero_le _
    obtain ⟨lt, -, bA, -⟩ := item x hx 0 le
    simp only [dne x xP, add_zero, mul_zero, zero_add, c, bit_zero] at bA
    rw [mul_zero, zero_add] at lt
    have o0 : 0 < off x := by have := (obnd x hx).1; omega
    obtain ⟨k, hk, -⟩ := exists_coord hA (l := .Y) o0 (sA.symm ▸ lt) bA
    simp only [hφ, mul_zero, zero_add]
    exact hk ▸ (coords_algebraicIndependent hA).ne_zero k
  have Qhead : e = 1 → bit D Q.1 Q.2 = 1 := fun c => (nest c D (Or.inl rfl)).1
  have lam0 : lam ≠ 0 := by
    simp only [hlam]
    split_ifs with c
    · exact one_ne_zero
    have c1 : e = 1 := e01.resolve_left c
    have h0 : (0 : ℕ) ≤ H' Q := Nat.zero_le _
    obtain ⟨lt, -, bA, -⟩ := item Q Qp 0 h0
    simp only [dne Q PQ', add_zero, mul_zero, zero_add, Qhead c1] at bA
    rw [mul_zero, zero_add] at lt
    have o0 : 0 < off Q := by have := (obnd Q Qp).1; omega
    obtain ⟨k, hk, -⟩ := exists_coord hA (l := .Y) o0 (sA.symm ▸ lt) bA
    have : φ (off Q) 0 ≠ 0 := by
      simp only [hφ, mul_zero, zero_add]
      exact hk ▸ (coords_algebraicIndependent hA).ne_zero k
    simp only [hαQ, ite_eq_left M0]
    exact div_ne_zero this (γ0 Q Qp PQ')
  -- the data vanish from the span on
  have μe0 : e = 0 → μ = 0 := fun c => by simp only [hμ, ite_eq_left c]
  have αQM1 : e = 1 → αQ M = 0 := fun c => by
    simp only [hαQ, lt_irrefl, ite_false, ite_true, c, Int.cast_one, sub_self, zero_mul]
  have vanish : ∀ (x : Label × ℕ), x.2 < p → ∀ j, m ≤ p * j + x.2 → α x j = 0 := by
    intro x hx j hj
    by_cases xP : x = P
    · subst xP
      rw [αPe]
      simp only [hαP]
      split_ifs with j0 jM
      · rw [j0, mul_zero, zero_add] at hj
        omega
      swap
      · rfl
      have jM' : j = M := by
        by_contra c
        have := inS x.2 j hx (by omega)
        have := mono (j + 1) M (by omega)
        rw [mul_add, mul_one] at this
        omega
      have r1 : p * M + x.2 = m := by
        have := inF x.2 M Pw le_rfl
        rw [jM'] at hj
        omega
      have z : φ (off x) (j - 1) = 0 := by
        refine zeroA x Pp _ (by rw [HP]; omega) ?_
        rw [dP, show j - 1 + 1 = M by omega, r1, hm, bit_span hD]
      have : μ * αQ j = 0 := by
        rcases e01 with c | c
        · rw [μe0 c, zero_mul]
        · rw [jM', αQM1 c, mul_zero]
      rw [z, this, add_zero, zero_div]
    by_cases xQ : x = Q
    · subst xQ
      rw [αQe]
      simp only [hαQ]
      split_ifs with j0 jM
      · have := inS x.2 j hx j0
        have := mono (j + 1) M (by omega)
        rw [mul_add, mul_one] at this
        omega
      swap
      · rfl
      rcases e01 with c | c
      · rw [c] at lastD
        have r2 : p * M + x.2 = m := by
          have := inF x.2 M Qw le_rfl
          rw [jM] at hj
          omega
        rw [r2, hm, bit_span hD] at lastD
        omega
      · rw [c, Int.cast_one, sub_self, zero_mul]
    rw [αne x j xP xQ]
    split_ifs with c
    swap
    · rfl
    have le := (item x hx j c).2.1
    rw [dne x xP, add_zero] at le
    have e1 : p * j + x.2 = span D := by rw [← hm]; omega
    have z := zeroA x hx j c (by rw [dne x xP, add_zero, e1, bit_span hD])
    rw [z, zero_div]
  have αa : ∀ (x : Label × ℕ), x.2 < p → ∀ j, α x j = a x.1 (p * j + x.2) := by
    intro x hx j
    have d1 : (p * j + x.2) % p = x.2 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
    have d2 : (p * j + x.2) / p = j := by
      rw [Nat.mul_add_div p0, Nat.div_eq_of_lt hx, add_zero]
    simp only [ha, d1, d2]
    split_ifs with c
    · rfl
    · exact vanish x hx j (by omega)
  have head : ∀ l, a l 0 = 1 := by
    intro l
    have h0 := αa (l, 0) p0 0
    rw [mul_zero, zero_add] at h0
    simp only [] at h0
    rw [← h0]
    by_cases xP : (l, 0) = P
    · have c1 : e = 1 := by
        rw [← headD, ← xP]
        exact bit_zero D l
      have P0 : P.2 = 0 := by rw [← xP]
      rw [xP, αPe]
      simp only [hαP, ite_true, hμ, ite_eq_right (show e ≠ 0 by omega), ite_eq_left P0]
    have gl : γ (l, 0) = φ (off (l, 0)) 0 := by simp [hγ]
    have g0 := γ0 (l, 0) p0 xP
    by_cases xQ : (l, 0) = Q
    · rw [xQ, αQe]
      simp only [hαQ, ite_eq_left M0]
      rw [← xQ, gl]
      exact div_self (gl ▸ g0)
    rw [αne _ _ xP xQ, ite_eq_left (Nat.zero_le _), gl]
    exact div_self (gl ▸ g0)
  have top : ∀ l, ∀ j, span D ≤ j → a l j = 0 := fun l j c => by
    simp only [ha, ite_eq_right (show ¬j < m by omega)]
  have supNP : ∀ (x : Label × ℕ), x.2 < p → x ≠ P → ∀ j, p * j + x.2 < m →
      bit D x.1 (p * j + x.2) = 0 → α x j = 0 := by
    intro x hx xP j lt h0
    by_cases xQ : x = Q
    · subst xQ
      rw [αQe]
      simp only [hαQ]
      split_ifs with j0 jM
      · rw [zeroA x hx j (by rw [HQ]; omega) (by rw [dne x xP, add_zero]; exact h0), zero_div]
      swap
      · rfl
      rcases e01 with c | c
      · rw [← jM, h0, c] at lastD
        omega
      · rw [c, Int.cast_one, sub_self, zero_mul]
    rw [αne x j xP xQ]
    split_ifs with c
    swap
    · rfl
    rw [zeroA x hx j c (by rw [dne x xP, add_zero]; exact h0), zero_div]
  have sup : ∀ l, ∀ j < span D, bit D l j = 0 → a l j = 0 := by
    intro l j lt h0
    have r : j % p < p := Nat.mod_lt _ p0
    have ej : p * (j / p) + j % p = j := Nat.div_add_mod _ _
    have h1 := αa (l, j % p) r (j / p)
    simp only [] at h1
    rw [ej] at h1
    rw [← h1]
    by_cases xP : (l, j % p) = P
    swap
    · exact supNP _ r xP _ (by simp only []; omega) (by simp only []; rw [ej]; exact h0)
    have l1 : P.1 = l := by rw [← xP]
    have r1 : P.2 = j % p := by rw [← xP]
    rw [xP, αPe]
    simp only [hαP]
    split_ifs with j0 jM
    · apply μe0
      rw [j0, mul_zero, zero_add] at ej
      rw [← headD, l1, r1, ej]
      exact h0
    swap
    · rfl
    have z : φ (off P) (j / p - 1) = 0 := by
      refine zeroA P Pp _ (by rw [HP]; omega) ?_
      have jp : j / p - 1 + 1 = j / p := Nat.sub_add_cancel (Nat.pos_of_ne_zero j0)
      rw [dP, jp, l1, r1, ej]
      exact h0
    have : μ * αQ (j / p) = 0 := by
      rcases e01 with c | c
      · rw [μe0 c, zero_mul]
      have le := inF Q.2 (j / p) Qw jM
      have q0' : bit D Q.1 (p * (j / p) + Q.2) = 0 := by
        rcases bit_binary hD Q.1 (hm ▸ le) with d | d
        · exact d
        have := (nest c D (Or.inl rfl)).2 _ jM d
        rw [l1, r1, ej, h0] at this
        omega
      rcases le.lt_or_eq with d | d
      · have := supNP Q Qp PQ' _ d q0'
        rw [αQe] at this
        rw [this, mul_zero]
      · have := vanish Q Qp (j / p) d.ge
        rw [αQe] at this
        rw [this, mul_zero]
    rw [z, this, add_zero, zero_div]
  -- their independence
  have ind : AlgebraicIndependent ℚ
      (Sum.elim (fun j : inPos D => a .Y j.1) (fun j : outPos D => a .X j.1)) := by
    set K := (slots p).filter (fun x => x.2 = 0 ∧ x ≠ P) with hK
    set psn : (Label × ℕ) → ℕ → Label × ℕ := fun x t =>
      if x = P then (if t = 0 then (.X, 1) else (.Y, q * (t - 1) + off P))
      else if x = Q ∧ t = M then (.Y, 1) else (.Y, q * t + off x) with hpsn
    set key : (inPos D ⊕ outPos D) ⊕ K → (Label × ℕ) × ℕ :=
      Sum.elim (Sum.elim (fun j => ((.Y, j.1 % p), j.1 / p)) (fun j => ((.X, j.1 % p), j.1 / p)))
        (fun x => (x.1, 0)) with hkey
    have inD : ∀ j ∈ inPos D, 0 < j ∧ j < m ∧ bit D .Y j = 1 := by
      intro j hj
      obtain ⟨h0, hm'⟩ := mem_erase.mp hj
      obtain ⟨hr, h1⟩ := mem_filter.mp hm'
      obtain ⟨T⟩ := nonempty_seats hD
      obtain ⟨i, hi⟩ := T.mem_boundaryY.mp hm'
      have := T.y_lt i
      exact ⟨by omega, by omega, h1⟩
    have outD : ∀ j ∈ outPos D, 0 < j ∧ j < m ∧ bit D .X j = 1 := by
      intro j hj
      obtain ⟨hm', hn⟩ := mem_sdiff.mp hj
      rw [mem_Ioo, ← hm] at hm'
      refine ⟨hm'.1, hm'.2, ?_⟩
      rcases bit_binary hD .X (k := j) (by omega) with c | c
      swap
      · exact c
      simp only [bit, SkewRestorationClock.Words.support] at c
      exact absurd (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩) hn
    have native : ∀ (l : Label) (j : ℕ), 0 < j → j < m → bit D l j = 1 →
        (j / p ≤ M) ∧ p * (j / p) + j % p < m ∧ j % p < p ∧
          bit D l (p * (j / p) + j % p) = 1 := by
      intro l j j0 jm h1
      have ej : p * (j / p) + j % p = j := Nat.div_add_mod _ _
      refine ⟨?_, by omega, Nat.mod_lt _ p0, by rw [ej]; exact h1⟩
      exact Nat.div_le_div_right jm.le
    have rise : ∀ l, bit A l 1 = 1 := by
      intro l
      have := bAF l 0 1 (by omega) (by rw [sA]; have := Nat.mul_pos q0 M0; omega)
      rw [mul_zero, zero_add] at this
      rw [this]
      exact ite_eq_left (by omega)
    have one_lt : 1 < span A := by
      have := Nat.mul_pos q0 M0
      omega
    have valid : ∀ i, (key i).1.2 < p ∧ (key i).2 ≤ M ∧
        0 < (psn (key i).1 (key i).2).2 ∧ (psn (key i).1 (key i).2).2 < span A ∧
        bit A (psn (key i).1 (key i).2).1 (psn (key i).1 (key i).2).2 = 1 := by
      have main : ∀ (x : Label × ℕ) (t : ℕ), x.2 < p → t ≤ M → p * t + x.2 < m →
          bit D x.1 (p * t + x.2) = 1 → 0 < (psn x t).2 ∧ (psn x t).2 < span A ∧
            bit A (psn x t).1 (psn x t).2 = 1 := by
        intro x t hx tM lt h1
        have o2 := (obnd x hx).1
        simp only [hpsn]
        split_ifs with xP t0 xQ
        · exact ⟨by omega, one_lt, rise _⟩
        · subst xP
          have le : t - 1 ≤ H' x := by rw [HP]; omega
          obtain ⟨l1, -, bA, -⟩ := item x hx _ le
          rw [dP, show t - 1 + 1 = t by omega, h1] at bA
          exact ⟨by simp only []; omega, sA.symm ▸ l1, bA⟩
        · exact ⟨by omega, one_lt, rise _⟩
        · have le : t ≤ H' x := by
            by_cases xQ' : x = Q
            · rw [xQ', HQ]
              have : t ≠ M := fun c => xQ ⟨xQ', c⟩
              omega
            · rw [hor x xP xQ' hx]
              exact (age_le_horizon p0 hx M0).2 lt.le
          obtain ⟨l1, -, bA, -⟩ := item x hx _ le
          rw [dne x xP, add_zero, h1] at bA
          exact ⟨by simp only []; omega, sA.symm ▸ l1, bA⟩
      rintro ((j | j) | x)
      · obtain ⟨j0, jm, h1⟩ := inD j.1 j.2
        obtain ⟨tM, lt, r, b⟩ := native .Y j.1 j0 jm h1
        exact ⟨r, tM, main _ _ r tM lt b⟩
      · obtain ⟨j0, jm, h1⟩ := outD j.1 j.2
        obtain ⟨tM, lt, r, b⟩ := native .X j.1 j0 jm h1
        exact ⟨r, tM, main _ _ r tM lt b⟩
      · obtain ⟨xs, x0, xP⟩ := mem_filter.1 x.2
        have r := mem_slots.1 xs
        refine ⟨r, Nat.zero_le _, main x.1 0 r (Nat.zero_le _) (by omega) ?_⟩
        rw [mul_zero, zero_add, x0, bit_zero]
    have psninj : ∀ (x y : Label × ℕ) (t t' : ℕ), x.2 < p → y.2 < p →
        psn x t = psn y t' → x = y ∧ t = t' := by
      intro x y t t' hx hy c
      have dq : ∀ t t' o o' : ℕ, o < q → o' < q → q * t + o = q * t' + o' →
          t = t' ∧ o = o' := by
        intro t t' o o' ho ho' d
        have h1 := congrArg (· / q) d
        have h2 := congrArg (· % q) d
        simp only [Nat.mul_add_div q0, Nat.div_eq_of_lt ho, Nat.div_eq_of_lt ho',
          add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt ho, Nat.mod_eq_of_lt ho'] at h1 h2
        exact ⟨h1, h2⟩
      have ox := obnd x hx
      have oy := obnd y hy
      have oP := obnd P Pp
      simp only [hpsn] at c
      split_ifs at c with c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
      all_goals
        have l := (Prod.mk.inj c).1
        have o := (Prod.mk.inj c).2
      all_goals first
        | exact absurd l (by decide)
        | (exfalso; omega)
        | skip
      all_goals first
        | exact ⟨c1.trans (by assumption : y = P).symm, by omega⟩
        | (obtain ⟨a1, a2⟩ := dq _ _ _ _ oP.2 oP.2 o
           exact ⟨c1.trans (by assumption : y = P).symm, by omega⟩)
        | (obtain ⟨a1, a2⟩ := dq _ _ _ _ oP.2 oy.2 o
           exact absurd (offinj _ _ Pp hy a2).symm (by assumption))
        | (obtain ⟨a1, a2⟩ := dq _ _ _ _ ox.2 oP.2 o
           exact absurd (offinj _ _ hx Pp a2) (by assumption))
        | (obtain ⟨a1, a2⟩ := dq _ _ _ _ ox.2 oy.2 o
           exact ⟨offinj _ _ hx hy a2, a1⟩)
        | exact ⟨(by assumption : x = Q ∧ t = M).1.trans (by assumption : y = Q ∧ t' = M).1.symm,
            (by assumption : x = Q ∧ t = M).2.trans (by assumption : y = Q ∧ t' = M).2.symm⟩
    have keyinj : Function.Injective key := by
      have dj : ∀ j j' : ℕ, j % p = j' % p → j / p = j' / p → j = j' := fun j j' c d => by
        rw [← Nat.div_add_mod j p, ← Nat.div_add_mod j' p, c, d]
      have z : ∀ j : ℕ, 0 < j → j % p = 0 → j / p = 0 → False := fun j j0 c d => by
        have := Nat.div_add_mod j p
        rw [c, d, mul_zero, add_zero] at this
        omega
      have x0 : ∀ x : K, x.1.2 = 0 := fun x => (mem_filter.1 x.2).2.1
      rintro ((j | j) | x) ((j' | j') | x') c <;>
        simp only [hkey, Sum.elim_inl, Sum.elim_inr] at c <;>
        obtain ⟨c1, c2⟩ := Prod.mk.inj c
      · rw [Subtype.ext (dj _ _ (Prod.mk.inj c1).2 c2)]
      · exact absurd (Prod.mk.inj c1).1 (by decide)
      · exact (z _ (inD _ j.2).1 ((congrArg Prod.snd c1).trans (x0 x')) c2).elim
      · exact absurd (Prod.mk.inj c1).1 (by decide)
      · rw [Subtype.ext (dj _ _ (Prod.mk.inj c1).2 c2)]
      · exact (z _ (outD _ j.2).1 ((congrArg Prod.snd c1).trans (x0 x')) c2).elim
      · exact (z _ (inD _ j'.2).1 ((congrArg Prod.snd c1).symm.trans (x0 x)) c2.symm).elim
      · exact (z _ (outD _ j'.2).1 ((congrArg Prod.snd c1).symm.trans (x0 x)) c2.symm).elim
      · rw [Subtype.ext c1]
    refine data_independent hA a (fun x : K => γ x.1)
      (fun i => psn (key i).1 (key i).2) (fun i j c => ?_) (fun i => (valid i).2.2) fun i => ?_
    · obtain ⟨c1, c2⟩ := psninj _ _ _ _ (valid i).1 (valid j).1 c
      exact keyinj (Prod.ext c1 c2)
    set R := Algebra.adjoin ℚ (Set.range (Sum.elim
      (Sum.elim (fun j : inPos D => a .Y j.1) (fun j : outPos D => a .X j.1))
      (fun x : K => γ x.1))) with hR
    have gen : ∀ k, Sum.elim
        (Sum.elim (fun j : inPos D => a .Y j.1) (fun j : outPos D => a .X j.1))
        (fun x : K => γ x.1) k ∈ R := fun k => Algebra.subset_adjoin ⟨k, rfl⟩
    have amem : ∀ l j, a l j ∈ R := by
      intro l j
      by_cases jm : j < m
      swap
      · rw [top l j (by omega)]; exact zero_mem _
      rcases Nat.eq_zero_or_pos j with j0 | j0
      · rw [j0, head]; exact one_mem _
      rcases bit_binary hD l (k := j) (by omega) with c | c
      · rw [sup l j (hm ▸ jm) c]; exact zero_mem _
      cases l
      · have : j ∈ outPos D := by
          refine mem_sdiff.2 ⟨mem_Ioo.2 ⟨j0, hm ▸ jm⟩, fun d => ?_⟩
          have := (mem_filter.1 d).2
          simp only [bit, SkewRestorationClock.Words.support] at c
          omega
        exact gen (Sum.inl (Sum.inr ⟨j, this⟩))
      · have : j ∈ inPos D := by
          refine mem_erase.2 ⟨by omega, mem_filter.2 ⟨mem_range.2 (by omega), c⟩⟩
        exact gen (Sum.inl (Sum.inl ⟨j, this⟩))
    have αmem : ∀ x : Label × ℕ, x.2 < p → ∀ j, α x j ∈ R := fun x hx j => by
      rw [αa x hx]; exact amem _ _
    have γmem : ∀ x : Label × ℕ, x.2 < p → x ≠ P → γ x ∈ R := by
      intro x hx xP
      by_cases c : x.2 = 0
      · have : x ∈ K := mem_filter.2 ⟨mem_slots.2 hx, c, xP⟩
        exact gen (Sum.inr ⟨x, this⟩)
      · simp only [hγ, ite_eq_right c]; exact one_mem _
    have μmem : μ ∈ R := by
      have := αmem P Pp 0
      rw [αPe] at this
      simpa only [hαP, ite_true] using this
    have lmem : lam ∈ R := by
      simp only [hlam]
      split_ifs
      · exact one_mem _
      · have := αmem Q Qp 0
        rwa [αQe] at this
    have main : ∀ (x : Label × ℕ) (t : ℕ), x.2 < p → t ≤ M → p * t + x.2 < m →
        0 < p * t + x.2 → bit D x.1 (p * t + x.2) = 1 →
        sig hA (psn x t).1 (psn x t).2 ∈ R := by
      intro x t hx tM lt j0 h1
      simp only [hpsn]
      split_ifs with xP t0 xQ
      · -- the dropped head
        subst xP
        have c1 : e = 1 := by
          rw [← headD]
          rw [t0, mul_zero, zero_add] at h1
          exact h1
        have P0 : x.2 ≠ 0 := by
          rw [t0, mul_zero, zero_add] at j0
          omega
        have : sig hA .X 1 = μ := by
          simp only [hμ, ite_eq_right (show e ≠ 0 by omega), ite_eq_right P0]
        exact this ▸ μmem
      · subst xP
        have e1 : φ (off x) (t - 1) = lam * αP t - μ * αQ t := by
          simp only [hαP, ite_eq_right t0, ite_eq_left tM]
          field_simp
          ring
        change φ (off x) (t - 1) ∈ R
        rw [e1]
        have a1 := αmem x hx t
        have a2 := αmem Q Qp t
        rw [αPe] at a1
        rw [αQe] at a2
        exact sub_mem (mul_mem lmem a1) (mul_mem μmem a2)
      · have c0 : e = 0 := by
          rw [xQ.1, xQ.2] at h1
          omega
        have : sig hA .Y 1 = αQ M := by
          simp only [hαQ, lt_irrefl, ite_false, ite_true, c0, Int.cast_zero, sub_zero, one_mul]
        rw [this, ← αQe]
        exact αmem Q Qp M
      · have le : t ≤ H' x := by
          by_cases xQ' : x = Q
          · rw [xQ', HQ]
            have : t ≠ M := fun c => xQ ⟨xQ', c⟩
            omega
          · rw [hor x xP xQ' hx]
            exact (age_le_horizon p0 hx M0).2 lt.le
        have e1 : φ (off x) t = γ x * α x t := by
          have g := γ0 x hx xP
          by_cases xQ' : x = Q
          · have tM' : t < M := by
              rw [xQ', HQ] at le
              omega
            rw [xQ', αQe]
            simp only [hαQ, ite_eq_left tM']
            rw [xQ'] at g
            field_simp
          · rw [αne x t xP xQ', ite_eq_left le]
            field_simp
        change φ (off x) t ∈ R
        rw [e1]
        exact mul_mem (γmem x hx xP) (αmem x hx t)
    rcases i with (j | j) | x
    · obtain ⟨j0, jm, h1⟩ := inD j.1 j.2
      obtain ⟨tM, lt, r, b⟩ := native .Y j.1 j0 jm h1
      exact main _ _ r tM lt (by
        simp only [hkey, Sum.elim_inl, Nat.div_add_mod]
        exact j0) b
    · obtain ⟨j0, jm, h1⟩ := outD j.1 j.2
      obtain ⟨tM, lt, r, b⟩ := native .X j.1 j0 jm h1
      exact main _ _ r tM lt (by
        simp only [hkey, Sum.elim_inl, Sum.elim_inr, Nat.div_add_mod]
        exact j0) b
    · obtain ⟨xs, x0, xP⟩ := mem_filter.1 x.2
      change sig hA (psn x.1 0).1 (psn x.1 0).2 ∈ R
      have : psn x.1 0 = (.Y, off x.1) := by
        simp only [hpsn, ite_eq_right xP, ite_eq_right (show ¬(x.1 = Q ∧ 0 = M) by omega),
          mul_zero, zero_add]
      rw [this]
      have : sig hA .Y (off x.1) = γ x.1 := by
        simp only [hγ, ite_eq_left x0, hφ, mul_zero, zero_add]
      change sig hA .Y (off x.1) ∈ R
      rw [this]
      exact γmem x.1 (mem_slots.1 xs) xP
  obtain ⟨R, R00, Rz, Rsup⟩ := exists_specialized_ratio hD hE co a head top sup ind
  rw [← hm] at Rz Rsup
  have Rgrid : ∀ j ≤ m, coeff j R ≠ 0 → p ∣ j := fun j hj h0 => by
    by_contra c
    exact h0 ((Rz j hj).2 (hgrid j hj c))
  set R0 : PowerSeries HField := PowerSeries.mk (fun n => coeff (p * n) R) with hR0
  have r00 : constantCoeff R0 = 1 := by
    rw [hR0, constantCoeff_mk, mul_zero, coeff_zero_eq_constantCoeff_apply, R00]
  have Esup : ∀ (x : Label × ℕ), x.2 < p → ∀ t, p * t + x.2 ≤ m →
      bit E x.1 (p * t + x.2) = 0 → coeff t (R0 * PowerSeries.mk (α x)) = 0 := by
    intro x hx t le h0
    have := Rsup x.1 _ le h0
    rw [coeff_age R p0 Rgrid _ le hx] at this
    rw [show α x = fun j => a x.1 (p * j + x.2) from funext (αa x hx)]
    exact this
  have zeroSeries : ∀ (l : Label) (s t : ℕ), q * t + s < span A →
      (∀ j ≤ t, bit A l (q * j + s) = 0) →
      coeff t (R0 * PowerSeries.mk fun j => sig hA l (q * j + s)) = 0 := by
    intro l s t lt h0
    rw [coeff_mul_mk_congr R0 (g := fun _ => 0) fun j hj => ?_]
    · rw [show (PowerSeries.mk fun _ : ℕ => (0 : HField)) = 0 by ext; simp, mul_zero, map_zero]
    have := Nat.mul_le_mul_left q hj
    exact sig_eq_zero hA (by omega) (show bit A _ _ = 0 from h0 j hj)
  have scaled : ∀ (x : Label × ℕ), x.2 < p → ∀ (t : ℕ) (c : HField),
      (∀ j ≤ t, φ (off x) j = c * α x j) → coeff t (R0 * PowerSeries.mk (α x)) = 0 →
      coeff t (R0 * PowerSeries.mk (φ (off x))) = 0 := by
    intro x _ t c hc h0
    rw [coeff_mul_mk_congr R0 (g := fun j => c * α x j) hc,
      show (PowerSeries.mk fun j => c * α x j) = C c * PowerSeries.mk (α x)
        by ext; simp [coeff_C_mul],
      mul_left_comm, coeff_C_mul, h0, mul_zero]
  have itemLow : ∀ (x : Label × ℕ), x.2 < p → ∀ t ≤ H' x,
      bit E x.1 (p * (t + δ x) + x.2) = 0 → coeff t (R0 * PowerSeries.mk (φ (off x))) = 0 := by
    intro x hx t ht h0
    by_cases xP : x = P
    swap
    · rw [dne x xP, add_zero] at h0
      have le := (item x hx t ht).2.1
      rw [dne x xP, add_zero] at le
      refine scaled x hx t (γ x) (fun j hj => ?_) (Esup x hx t le h0)
      have g := γ0 x hx xP
      by_cases xQ : x = Q
      · have jM : j < M := by
          rw [xQ, HQ] at ht
          omega
        rw [xQ, αQe]
        simp only [hαQ, ite_eq_left jM]
        rw [xQ] at g
        field_simp
      · rw [αne x j xP xQ, ite_eq_left (hj.trans ht)]
        field_simp
    subst xP
    rw [dP] at h0
    rw [HP] at ht
    have tM : t + 1 ≤ M := by omega
    have le := inF x.2 (t + 1) Pw tM
    have A1 : coeff (t + 1) (R0 * PowerSeries.mk αP) = 0 := by
      have := Esup x hx (t + 1) le h0
      rwa [αPe] at this
    have A2 : μ * coeff (t + 1) (R0 * PowerSeries.mk αQ) = 0 := by
      rcases e01 with c | c
      · rw [μe0 c, zero_mul]
      have le2 := inF Q.2 (t + 1) Qw tM
      have qz : bit E Q.1 (p * (t + 1) + Q.2) = 0 := by
        rcases bit_binary hE Q.1 (sE.symm ▸ le2) with d | d
        · exact d
        have := (nest c E (Or.inr rfl)).2 _ tM d
        rw [h0] at this
        omega
      have := Esup Q Qp (t + 1) le2 qz
      rw [αQe] at this
      rw [this, mul_zero]
    have e1 : coeff (t + 1) (R0 * (X * PowerSeries.mk (φ (off x))))
        = coeff (t + 1) (R0 * (C lam * PowerSeries.mk αP - C μ * PowerSeries.mk αQ)) := by
      have e2 : ∀ j ≤ t + 1, coeff j (X * PowerSeries.mk (φ (off x)))
          = coeff j (C lam * PowerSeries.mk αP - C μ * PowerSeries.mk αQ) := by
        intro j hj
        rw [map_sub, coeff_C_mul, coeff_C_mul, coeff_mk, coeff_mk]
        cases j with
        | zero =>
          rw [coeff_zero_X_mul]
          simp only [hαP, ite_true]
          rcases e01 with c | c
          · rw [μe0 c]; ring
          · have : lam = αQ 0 := by simp only [hlam, ite_eq_right (show e ≠ 0 by omega)]
            rw [this]; ring
        | succ j =>
          rw [coeff_succ_X_mul, coeff_mk]
          simp only [hαP, ite_eq_right (Nat.succ_ne_zero j),
            ite_eq_left (show j + 1 ≤ M by omega), Nat.add_sub_cancel]
          field_simp
          ring
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine sum_congr rfl fun y hy => ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hy
      rw [e2 y.2 (by omega)]
    rw [mul_left_comm, coeff_succ_X_mul, mul_sub, map_sub, mul_left_comm, coeff_C_mul,
      mul_left_comm R0 (C μ), coeff_C_mul, A1, mul_zero, A2, sub_zero] at e1
    exact e1
  -- transport
  have last : ∀ l, ∀ t ≤ M, bit A l (q * t + (F - 1)) = 0 := by
    intro l t ht
    have := Nat.mul_le_mul_left q ht
    rw [bAF l t (F - 1) (by omega) (by omega), layerBit,
      ite_eq_right (show ¬F - 1 < J by omega), ite_eq_right (show ¬F - 1 < J + nF by omega)]
  have low : ∀ l s, s < q → ∀ t, q * t + s < span A → bit B l (q * t + s) = 0 →
      coeff t (R0 * PowerSeries.mk fun j => sig hA l (q * j + s)) = 0 := by
    intro l s sq t lt h0
    have tM : t ≤ M := by
      by_contra c
      have := Nat.mul_le_mul_left q (show M + 1 ≤ t by omega)
      rw [mul_add, mul_one] at this
      omega
    by_cases sF : s < F
    · rw [bBF l t s sF (by omega)] at h0
      unfold layerBit at h0
      by_cases c1 : s < J
      · rw [ite_eq_left c1] at h0
        exact absurd h0 one_ne_zero
      rw [ite_eq_right c1] at h0
      by_cases c2 : s < J + nF
      · rw [ite_eq_left c2] at h0
        by_cases c3 : l = .Y
        swap
        · rw [ite_eq_right c3] at h0
          exact absurd h0 one_ne_zero
        rw [ite_eq_left c3] at h0
        subst c3
        have il : s - J < nF := by omega
        set x := lF[s - J] with hx
        have gx : lF[s - J]? = some x := List.getElem?_eq_getElem il
        have mx := (memF x).1 (List.getElem_mem il)
        have xp : x.2 < p := by omega
        have ox : off x = s := by
          simp only [hoff, ite_eq_right mx.2.1, ite_eq_right mx.2.2, ite_eq_left mx.1]
          rw [hx, (nodup_toList _).idxOf_getElem (s - J) il]
          omega
        have Hx : H' x = M := by
          simp only [hH', ite_eq_left mx]
        simp only [hu, gx, Option.elim_some] at h0
        rw [bgin E _ _ (inF _ t mx.1 tM)] at h0
        have := itemLow x xp t (Hx.symm ▸ tM) (by rw [dne x mx.2.1, add_zero]; exact h0)
        rwa [ox] at this
      · refine zeroSeries l s t lt fun j hj => ?_
        have := Nat.mul_le_mul_left q hj
        rw [bAF l j s sF (by omega), layerBit, ite_eq_right c1, ite_eq_right c2]
    · obtain ⟨s', rfl⟩ : ∃ s', s = F + s' := ⟨s - F, by omega⟩
      have tM' : t < M := by
        by_contra c
        have : t = M := by omega
        subst this
        omega
      rw [bBS l t s' (by omega) (by omega)] at h0
      unfold layerBit at h0
      by_cases c1 : s' < J
      · rw [ite_eq_left c1] at h0
        exact absurd h0 one_ne_zero
      rw [ite_eq_right c1] at h0
      by_cases c2 : s' < J + nS
      · rw [ite_eq_left c2] at h0
        by_cases c3 : l = .Y
        swap
        · rw [ite_eq_right c3] at h0
          exact absurd h0 one_ne_zero
        rw [ite_eq_left c3] at h0
        subst c3
        have il : s' - J < nS := by omega
        set y := lS[s' - J] with hy
        have gy : lS[s' - J]? = some y := List.getElem?_eq_getElem il
        have my := (memS y).1 (List.getElem_mem il)
        have nd : lS.Nodup := by
          rw [hlS]
          refine List.Nodup.append ((nodup_toList _).map
            fun a b c => (Prod.mk.inj c).1) ?_ ?_
          · simp [PQ]
          · intro z hz hz'
            obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
            have sx := mem_shortSlots.1 (mem_toList.1 hx)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz'
            have : x = P ∨ x = Q :=
              hz'.imp (fun c => (Prod.mk.inj c).1) fun c => (Prod.mk.inj c).1
            rcases this with c | c <;> rw [c] at sx <;> omega
        have idx : lS.idxOf y = s' - J := nd.idxOf_getElem (s' - J) il
        have facts : y.1.2 < p ∧ y.2 = δ y.1 ∧ off y.1 = F + s' ∧ H' y.1 = M - 1 := by
          rcases my with ⟨a1, a2, a3⟩ | c | c
          · have nP : y.1 ≠ P := fun c => by rw [c] at a1; omega
            have nQ : y.1 ≠ Q := fun c => by rw [c] at a1; omega
            have ey : (y.1, 0) = y := Prod.ext rfl a3.symm
            refine ⟨a2, by rw [dne _ nP, a3], ?_, ?_⟩
            · simp only [hoff, ite_eq_right nP, ite_eq_right nQ,
                ite_eq_right (show ¬y.1.2 ≤ w by omega), ey, idx]
              omega
            · simp only [hH']
              exact ite_eq_right fun d => by omega
          · have e1 : y.1 = P := by rw [c]
            have e2 : y.2 = 1 := by rw [c]
            refine ⟨e1 ▸ Pp, by rw [e1, dP, e2], ?_, e1 ▸ HP⟩
            simp only [hoff, ite_eq_left e1]
            rw [← c, idx]
            omega
          · have e1 : y.1 = Q := by rw [c]
            have e2 : y.2 = 0 := by rw [c]
            refine ⟨e1 ▸ Qp, by rw [e1, dne Q PQ', e2], ?_, e1 ▸ HQ⟩
            simp only [hoff, e1, ite_eq_right PQ', ite_true]
            rw [show ((Q, 0) : (Label × ℕ) × ℕ) = y from c.symm, idx]
            omega
        obtain ⟨yp, ey, ox, Hx⟩ := facts
        have ht : t ≤ H' y.1 := by omega
        have le := (item y.1 yp t ht).2.1
        simp only [hv, gy, Option.elim_some] at h0
        rw [ey, bgin E _ _ le] at h0
        have := itemLow y.1 yp t ht h0
        rwa [ox] at this
      · refine zeroSeries l _ t lt fun j hj => ?_
        have := Nat.mul_le_mul_left q hj
        rw [bAS l j s' (by omega) (by omega), layerBit, ite_eq_right c1, ite_eq_right c2]
  obtain ⟨coAB, hratio⟩ := coequal_of_ages hA hB q0 (show F - 1 < q by omega) sA sB R0 r00
    last low
  have zeros : ∀ n ≤ M,
      (coeff (q * n) (ratio hA hB) = 0 ↔ coeff (p * n) (ratio hD hE) = 0) := by
    intro n hn
    have := Nat.mul_le_mul_left q hn
    have := mono n M hn
    rw [hratio _ (by omega), coeff_expand_mul, hR0, coeff_mk]
    exact Rz _ (by omega)
  have offq : ∀ k ≤ span A, ¬q ∣ k → coeff k (ratio hA hB) = 0 := fun k hk c => by
    rw [hratio k hk, coeff_expand_of_not_dvd q q0.ne' R0 c]
  have dv : span A / q = M := by
    rw [sA, Nat.mul_add_div q0, Nat.div_eq_of_lt (show F - 1 < q by omega), add_zero]
  have md : span A % q = F - 1 := by
    rw [sA, Nat.mul_add_mod, Nat.mod_eq_of_lt (show F - 1 < q by omega)]
  have neAB : ¬IsTranslate A B := by
    intro c
    obtain ⟨j, j0, jm, hj, -⟩ := exists_first_coeff_ratio hD hE co h.nonliteral
    have pj : p ∣ j := by
      by_contra d
      exact hj (hgrid j (by omega) d)
    obtain ⟨n, rfl⟩ := pj
    have nM : n ≤ M := by
      rw [hM, Nat.le_div_iff_mul_le p0, mul_comm]
      omega
    have n0 : 0 < n := Nat.pos_of_mul_pos_left j0
    have := Nat.mul_le_mul_left q nM
    have h0 := coeff_ratio_of_isTranslate hA hB c (k := q * n) (Nat.mul_pos q0 n0)
    exact hj ((zeros n nM).1 h0)
  have hdiv : gridDivisor hA hB = q := by
    have h1 : q ∣ gridDivisor hA hB := by
      refine dvd_gridDivisor fun k hk c => ?_
      by_contra d
      exact c (offq k hk d)
    obtain ⟨k, hk⟩ := h1
    have h2 : p * k ∣ p := by
      conv_rhs => rw [← h.divisor]
      refine dvd_gridDivisor fun j hj c => ?_
      rcases Nat.eq_zero_or_pos j with rfl | j0
      · exact dvd_zero _
      have pj : p ∣ j := by
        by_contra d
        exact c (hgrid j hj d)
      obtain ⟨n, rfl⟩ := pj
      have nM : n ≤ M := by
        rw [hM, Nat.le_div_iff_mul_le p0, mul_comm]
        exact hj
      have n0 : 0 < n := Nat.pos_of_mul_pos_left j0
      have le : q * n ≤ span A := by
        have := Nat.mul_le_mul_left q nM
        omega
      have := gridDivisor_dvd (hA := hA) (hB := hB) (Nat.mul_pos q0 n0) le
        fun z => c ((zeros n nM).1 z)
      rw [hk] at this
      exact Nat.mul_dvd_mul_left p (Nat.dvd_of_mul_dvd_mul_left q0 this)
    have : p * k ∣ p * 1 := by rwa [mul_one]
    rw [hk, Nat.dvd_one.1 (Nat.dvd_of_mul_dvd_mul_left p0 this), mul_one]
  -- the slots of the new pair
  have horA : ∀ x : Label × ℕ, x.2 < p → horizon (span A) q (off x) = H' x := by
    intro x hx
    unfold horizon
    rw [md, dv]
    simp only [hH']
    rcases place x hx with ⟨xw, xP, xQ, k, hk, -, c⟩ | ⟨short, k, hk, -, c⟩
    · rw [ite_eq_left (show off x ≤ F - 1 by omega), ite_eq_left ⟨xw, xP, xQ⟩]
    · rw [ite_eq_right (show ¬off x ≤ F - 1 by omega), ite_eq_right short]
  have horD : ∀ x : Label × ℕ, x.2 < p → ∀ t ≤ H' x, t + δ x ≤ horizon m p x.2 := by
    intro x hx t ht
    exact (age_le_horizon p0 hx M0).2 (item x hx t ht).2.1
  have constA : ∀ x : Label × ℕ, x.2 < p → SlotConstant D E p x →
      SlotConstant A B q (.Y, off x) := by
    intro x hx ⟨c, hc⟩
    refine ⟨c, fun t ht => ?_⟩
    rw [horA x hx] at ht
    obtain ⟨-, -, bA, bB⟩ := item x hx t ht
    obtain ⟨c1, c2⟩ := hc _ (horD x hx t ht)
    exact ⟨bA.trans c1, bB.trans c2⟩
  have inside : ∀ s < q, ∀ t ≤ horizon (span A) q s, q * t + s ≤ span A := fun s hs t ht =>
    (age_le_horizon q0 hs (dv ▸ M0)).1 ht
  have img : varying A B q ⊆ (varying D E p).image fun x => (Label.Y, off x) := by
    rintro ⟨l, s⟩ hv
    obtain ⟨sq, nc⟩ := mem_varying.1 hv
    by_contra un
    refine nc ?_
    have isItem : ∀ x : Label × ℕ, x.2 < p → l = .Y → off x = s → False := by
      intro x hx hl hs
      refine un (mem_image.2 ⟨x, mem_varying.2 ⟨hx, fun c => ?_⟩, by rw [hl, hs]⟩)
      exact nc (hl ▸ hs ▸ constA x hx c)
    have key : ∀ (n : ℕ) (w1 : Diagram → ℕ → ℕ → ℤ) (s0 : ℕ),
        (l = .Y → J ≤ s0 → s0 < J + n → False) →
        ∃ c : ℤ, ∀ t, layerBit J n (w1 D) l t s0 = c ∧ layerBit J n (w1 E) l t s0 = c := by
      intro n w1 s0 hn
      unfold layerBit
      by_cases c1 : s0 < J
      · exact ⟨1, fun t => by simp only [ite_eq_left c1, and_self]⟩
      by_cases c2 : s0 < J + n
      · have lx : l ≠ .Y := fun c => hn c (by omega) c2
        exact ⟨1, fun t => by simp only [ite_eq_right c1, ite_eq_left c2, ite_eq_right lx,
          and_self]⟩
      · exact ⟨0, fun t => by simp only [ite_eq_right c1, ite_eq_right c2, and_self]⟩
    by_cases sF : s < F
    · obtain ⟨c, hc⟩ := key nF u s fun hl h1 h2 => by
        have il : s - J < nF := by omega
        have mx := (memF _).1 (List.getElem_mem il)
        refine isItem (lF[s - J]) (by omega) hl ?_
        simp only [hoff, ite_eq_right mx.2.1, ite_eq_right mx.2.2, ite_eq_left mx.1]
        rw [(nodup_toList _).idxOf_getElem (s - J) il]
        omega
      refine ⟨c, fun t ht => ?_⟩
      have le := inside s sq t ht
      rw [bAF l t s sF le, bBF l t s sF (by rw [sB, ← sA]; exact le)]
      exact hc t
    · obtain ⟨s', rfl⟩ : ∃ s', s = F + s' := ⟨s - F, by omega⟩
      obtain ⟨c, hc⟩ := key nS v s' fun hl h1 h2 => by
        have il : s' - J < nS := by omega
        have my := (memS _).1 (List.getElem_mem il)
        have yp : (lS[s' - J]).1.2 < p := by
          rcases my with ⟨-, a2, -⟩ | c | c
          · exact a2
          · rw [c]; exact Pp
          · rw [c]; exact Qp
        rcases place _ yp with ⟨xw, xP, xQ, -⟩ | ⟨-, k, hk, gk, ck⟩
        · rcases my with ⟨a1, -, -⟩ | c | c
          · omega
          · exact xP (by rw [c])
          · exact xQ (by rw [c])
        refine isItem (lS[s' - J]).1 yp hl ?_
        have ey : ((lS[s' - J]).1, δ (lS[s' - J]).1) = lS[s' - J] := by
          refine Prod.ext rfl ?_
          rcases my with ⟨a1, -, a3⟩ | c | c
          · rw [a3]
            exact dne _ fun c => by rw [c] at a1; omega
          · rw [c]; exact dP
          · rw [c]; exact dne _ PQ'
        have nd : lS.Nodup := by
          rw [hlS]
          refine List.Nodup.append ((nodup_toList _).map
            fun a b c => (Prod.mk.inj c).1) (by simp [PQ]) fun z hz hz' => ?_
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
          have sx := mem_shortSlots.1 (mem_toList.1 hx)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz'
          have : x = P ∨ x = Q :=
              hz'.imp (fun c => (Prod.mk.inj c).1) fun c => (Prod.mk.inj c).1
          rcases this with c | c <;> rw [c] at sx <;> omega
        have : k = s' - J := by
          rw [ey] at gk
          have h3 : lS[k]? = lS[s' - J]? := by rw [gk, List.getElem?_eq_getElem il]
          exact (List.Nodup.getElem?_inj hk nd).1 h3
        omega
      refine ⟨c, fun t ht => ?_⟩
      have le := inside _ sq t ht
      rw [bAS l t s' (by omega) le, bBS l t s' (by omega) (by rw [sB, ← sA]; exact le)]
      exact hc t
  -- the new pair is a counterexample
  have noT : ¬CommonTemplate q A B := by
    rintro ⟨-, T, cardT, hT⟩
    have vT : varying A B q ⊆ T := by
      rintro ⟨l, s⟩ hv
      obtain ⟨sq, nc⟩ := mem_varying.1 hv
      by_contra c
      obtain ⟨c0, hc⟩ := hT l s sq c
      refine nc ⟨if l = .X then 1 - c0 else c0, fun t ht => ?_⟩
      have le := inside s sq t ht
      obtain ⟨h1, h2⟩ := hc _ le (by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt sq])
      cases l
      · change wordX A (q * t + s) = c0 at h1
        change wordX B (q * t + s) = c0 at h2
        change 1 - wordX A (q * t + s) = 1 - c0 ∧ 1 - wordX B (q * t + s) = 1 - c0
        rw [h1, h2]
        exact ⟨rfl, rfl⟩
      · exact ⟨h1, h2⟩
    have card2 : (varying A B q).card ≤ 2 := (card_le_card vT).trans cardT
    have two := two_le_sum_indicator hA q0 (dv ▸ M0)
    rw [md, dv] at two
    set ind : Label × ℕ → ℤ := fun y => bit A y.1 y.2 - bit A y.1 (q * M + y.2) with hind
    have fin : ∀ y ∈ fullSlots (F - 1), y.2 < q := fun y hy => by
      have := mem_fullSlots.1 hy
      omega
    have indv : ∀ y ∈ fullSlots (F - 1), ind y ≤ if y ∈ varying A B q then 1 else 0 := by
      intro y hy
      have yq := fin y hy
      have yw := mem_fullSlots.1 hy
      have le : q * M + y.2 ≤ span A := by omega
      split_ifs with c
      · have a1 := bit_binary hA y.1 (k := y.2) (by omega)
        have a2 := bit_binary hA y.1 le
        simp only [hind]
        omega
      have con : SlotConstant A B q y := by
        by_contra d
        exact c (mem_varying.2 ⟨yq, d⟩)
      obtain ⟨c0, hc⟩ := con
      have hr : horizon (span A) q y.2 = M := by
        unfold horizon
        rw [md, dv, ite_eq_left yw]
      have a1 := (hc 0 (Nat.zero_le _)).1
      have a2 := (hc M hr.ge).1
      rw [mul_zero, zero_add] at a1
      simp only [hind, a1, a2, sub_self, le_refl]
    have sum2 : ∑ y ∈ fullSlots (F - 1), ind y
        ≤ ((fullSlots (F - 1)).filter (· ∈ varying A B q)).card := by
      refine (sum_le_sum indv).trans (le_of_eq ?_)
      rw [sum_ite, sum_const_zero, add_zero, sum_const]
      simp
    have sub2 : (fullSlots (F - 1)).filter (· ∈ varying A B q) ⊆ varying A B q :=
      fun y hy => (mem_filter.1 hy).2
    have cardf : 2 ≤ ((fullSlots (F - 1)).filter (· ∈ varying A B q)).card := by
      exact_mod_cast two.trans sum2
    have eqv := eq_of_subset_of_card_le sub2 (card2.trans cardf)
    have S2 : ∑ y ∈ fullSlots (F - 1), ind y = 2 := by
      refine le_antisymm (sum2.trans ?_) two
      exact_mod_cast (card_le_card sub2).trans card2
    have shortc : ∀ x : Label × ℕ, x.2 < p → H' x = M - 1 →
        ¬(x.2 ≤ w ∧ x ≠ P ∧ x ≠ Q) → SlotConstant A B q (.Y, off x) := by
      intro x hx _ short
      by_contra c
      have v : (Label.Y, off x) ∈ varying A B q := mem_varying.2 ⟨(obnd x hx).2, c⟩
      rw [← eqv] at v
      have := mem_fullSlots.1 (mem_filter.1 v).1
      rcases place x hx with ⟨xw, xP, xQ, -⟩ | ⟨-, k, -, -, ck⟩
      · exact short ⟨xw, xP, xQ⟩
      simp only [] at this
      omega
    have values : ∀ x : Label × ℕ, x.2 < p → H' x = M - 1 →
        ¬(x.2 ≤ w ∧ x ≠ P ∧ x ≠ Q) → ∃ c : ℤ, ∀ t < M,
          bit D x.1 (p * (t + δ x) + x.2) = c ∧ bit E x.1 (p * (t + δ x) + x.2) = c := by
      intro x hx Hx short
      obtain ⟨c, hc⟩ := shortc x hx Hx short
      refine ⟨c, fun t ht => ?_⟩
      have le : t ≤ H' x := by omega
      obtain ⟨-, -, bA, bB⟩ := item x hx t le
      obtain ⟨c1, c2⟩ := hc t (by rw [horA x hx]; exact le)
      exact ⟨bA.symm.trans c1, bB.symm.trans c2⟩
    obtain ⟨cQ, hcQ⟩ := values Q Qp HQ fun c => c.2.2 rfl
    obtain ⟨cP, hcP⟩ := values P Pp HP fun c => c.2.1 rfl
    have Q0 := hcQ 0 M0
    rw [dne Q PQ', add_zero, mul_zero, zero_add] at Q0
    rcases e01 with c | c
    swap
    · have cQ1 : cQ = 1 := by rw [← Q0.1, Qhead c]
      refine false_of_full_one hD hE co h.nonliteral p0 hgrid M0 Qw (fun t ht => ?_)
        (fun t ht => ?_) (by rw [lastD, c, sub_self]) (by rw [lastE, c, sub_self])
      · have := (hcQ t ht).1
        rw [dne Q PQ', add_zero] at this
        rw [this, cQ1]
      · have := (hcQ t ht).2
        rw [dne Q PQ', add_zero] at this
        rw [this, cQ1]
    -- the first shortening
    set indD : Label × ℕ → ℤ := fun x => bit D x.1 x.2 - bit D x.1 (p * M + x.2) with hindD
    have twoD := two_le_sum_indicator hD p0 M0
    rw [← hm, ← hw, ← hM, ← hSF] at twoD
    have SA : ∑ y ∈ fullSlots (F - 1), ind y
        = ∑ i ∈ range nF, u D 0 i - ∑ i ∈ range nF, u D M i := by
      have e1 : ∑ y ∈ fullSlots (F - 1), ind y
          = ∑ s ∈ range F, (blockInc J nF (u D 0) s - blockInc J nF (u D M) s) := by
        rw [fullSlots, show F - 1 + 1 = F by omega, sum_product_right]
        refine sum_congr rfl fun s hs => ?_
        rw [mem_range] at hs
        have at0 : ∀ l, bit A l s = layerBit J nF (u D) l 0 s := fun l => by
          have := bAF l 0 s hs (by rw [mul_zero, zero_add]; omega)
          rwa [mul_zero, zero_add] at this
        have atM : ∀ l, bit A l (q * M + s) = layerBit J nF (u D) l M s := fun l =>
          bAF l M s hs (by omega)
        rw [sum_pair (by decide), ← layerBit_inc, ← layerBit_inc]
        simp only [hind, at0, atM]
        ring
      rw [e1, sum_sub_distrib, hF, sum_blockInc_falls, sum_blockInc_falls]
      ring
    have SD : ∑ y ∈ fullSlots (F - 1), ind y = (∑ x ∈ SF, indD x) - indD P - indD Q := by
      rw [SA, sumF D 0 (Nat.zero_le _), sumF D M le_rfl]
      simp only [hindD, mul_zero, zero_add, sum_sub_distrib]
      ring
    have P1 := hcP (M - 1) (by omega)
    rw [dP, show M - 1 + 1 = M by omega] at P1
    have iP : indD P = -cP := by
      simp only [hindD]
      rw [headD, c, P1.1, zero_sub]
    have iQ : indD Q = cQ - 1 := by
      simp only [hindD]
      rw [Q0.1, lastD, c, sub_zero]
    have bP : cP = 0 ∨ cP = 1 := P1.1 ▸ bit_binary hD P.1 (hm ▸ inF _ M Pw le_rfl)
    have bQ : cQ = 0 ∨ cQ = 1 := Q0.1 ▸ bit_binary hD Q.1 (k := Q.2) (by omega)
    rw [S2, iP, iQ] at SD
    have twoD' : 2 ≤ ∑ x ∈ SF, indD x := twoD
    have cP0 : cP = 0 := by omega
    have cQ1 : cQ = 1 := by omega
    have constP : SlotConstant D E p P := by
      refine ⟨0, fun t ht => ?_⟩
      rcases Nat.eq_zero_or_pos t with t0 | t0
      · rw [t0, mul_zero, zero_add, headD, headE, c]
        exact ⟨rfl, rfl⟩
      have tM : t ≤ M := by
        rw [← hm] at ht
        unfold horizon at ht
        split_ifs at ht <;> omega
      have := hcP (t - 1) (by omega)
      rwa [dP, show t - 1 + 1 = t by omega, cP0] at this
    have constQ : SlotConstant D E p Q := by
      refine ⟨1, fun t ht => ?_⟩
      have tM : t ≤ M := by
        rw [← hm] at ht
        unfold horizon at ht
        split_ifs at ht <;> omega
      rcases tM.lt_or_eq with tlt | tq
      · have := hcQ t tlt
        rwa [dne Q PQ', add_zero, cQ1] at this
      · rw [tq, lastD, lastE, c, sub_zero]
        exact ⟨rfl, rfl⟩
    exact varies.elim (fun d => d constP) fun d => d constQ
  have CE : Counterexample N A B q :=
    { left := hA, right := hB, coequal := coAB, nonliteral := neAB, divisor := hdiv
      one_lt := by omega
      blocks := dv ▸ h.blocks
      noTemplate := noT }
  -- and it is shorter
  have len : ∀ (F G : Diagram) (r : ℕ), listLength F G r
      = ∑ x ∈ varying F G r, (horizon (span F) r x.2 + 1) := fun F G r =>
    sum_congr rfl fun x _ => by rw [horizon_eq_lastAge]
  have shorter : listLength A B q < listLength D E p := by
    rw [len, len, ← hm]
    have le : ∀ x ∈ varying D E p, H' x ≤ horizon m p x.2 := by
      intro x hx
      have := horD x (mem_varying.1 hx).1 (H' x) le_rfl
      omega
    have strict : ∀ x, x = P ∨ x = Q → H' x + 1 < horizon m p x.2 + 1 := by
      intro x hx
      have xw : x.2 ≤ w := by
        rcases hx with c | c
        · rw [c]; exact Pw
        · rw [c]; exact Qw
      have Hx : H' x = M - 1 := by
        rcases hx with c | c
        · rw [c]; exact HP
        · rw [c]; exact HQ
      unfold horizon
      rw [ite_eq_left (hw ▸ xw), ← hM, Hx]
      omega
    calc ∑ y ∈ varying A B q, (horizon (span A) q y.2 + 1)
        ≤ ∑ y ∈ (varying D E p).image fun x => (Label.Y, off x), (horizon (span A) q y.2 + 1) :=
          sum_le_sum_of_subset img
      _ ≤ ∑ x ∈ varying D E p, (horizon (span A) q (off x) + 1) :=
          sum_image_le_of_nonneg fun _ _ => Nat.zero_le _
      _ = ∑ x ∈ varying D E p, (H' x + 1) :=
          sum_congr rfl fun x hx => by rw [horA x (mem_varying.1 hx).1]
      _ < ∑ x ∈ varying D E p, (horizon m p x.2 + 1) := by
          refine sum_lt_sum (fun x hx => Nat.succ_le_succ (le x hx)) ?_
          rcases varies with c | c
          · exact ⟨P, mem_varying.2 ⟨Pp, c⟩, strict P (Or.inl rfl)⟩
          · exact ⟨Q, mem_varying.2 ⟨Qp, c⟩, strict Q (Or.inr rfl)⟩
  have := h.minLength A B q CE dv
  omega

end SkewExistenceAyb.Grids
