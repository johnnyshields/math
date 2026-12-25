/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.Layered
import SkewExistenceAyb.Grids.ShortenAux
import SkewExistenceAyb.Grids.Shorten

/-!
# Equal populations of the slots

`eq:slot-ranks`: if the ratio of a coequal pair lives on the `p`-grid, every labeled slot (a label
and a residue modulo `p`) has the same number of occupied positions on the two words.

**Differs from the paper's route.**  The paper compares the ranks of two projections on the space of
log-ratio variations.  Here all slots are placed as items of new words, the chosen slot under the
label `Y` and every other one under the label `X`.  The new pair is coequal by slot transport, and
coequal words have the same number of occupied positions under each label.
-/

namespace SkewExistenceAyb.Grids

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
open SkewExistenceAyb.Induction PowerSeries Finset

/-- **Exchanging the two support labels** at any set of positions gives connected words: the height
increments are unchanged. -/
theorem exists_exchanged {A : Diagram} (hA : IsConnectedSkew A) (σ : ℕ → Prop) [DecidablePred σ] :
    ∃ B : Diagram, IsConnectedSkew B ∧ span B = span A ∧
      ∀ l k, k ≤ span A → bit B l k = bit A (if σ k then l.swap else l) k := by
  have cw := closedWord_wordX_wordY hA
  set X' : ℕ → ℤ := fun k => if σ k then 1 - wordY A k else wordX A k with hX'
  set Y' : ℕ → ℤ := fun k => if σ k then 1 - wordX A k else wordY A k with hY'
  have inc : ∀ k, Y' k - X' k = wordY A k - wordX A k := fun k => by
    simp only [hX', hY']
    split_ifs <;> ring
  have ht : ∀ k, wordHeight X' Y' k = wordHeight (wordX A) (wordY A) k := fun k =>
    sum_congr rfl fun i _ => inc i
  have closed : ClosedWord (span A) X' Y' := by
    refine ⟨cw.pos, ?_, ?_, fun k hk hk2 => ?_, fun k hk => ?_, ?_⟩
    · have := cw.cap_zero
      simp only [hX', hY']
      split_ifs <;> omega
    · have := cw.cap_span
      simp only [hX', hY']
      split_ifs <;> omega
    · have := cw.binary k hk hk2
      simp only [hX', hY']
      split_ifs <;> omega
    · rw [ht]; exact cw.height_pos k hk
    · rw [ht]; exact cw.height_span
  obtain ⟨B, hB, sB, wB, -⟩ := exists_connectedSkew_of_closedWord closed
  refine ⟨B, hB, sB, fun l k hk => ?_⟩
  obtain ⟨e1, e2⟩ := wB k hk
  by_cases c : σ k
  · rw [ite_eq_left c]
    cases l <;> simp only [bit, Label.swap, SkewRestorationClock.Words.support]
    · rw [e1]; simp only [hX', ite_eq_left c]; ring
    · rw [e2]; simp only [hY', ite_eq_left c]
  · rw [ite_eq_right c]
    cases l <;> simp only [bit, SkewRestorationClock.Words.support]
    · rw [e1]; simp only [hX', ite_eq_right c]
    · rw [e2]; simp only [hY', ite_eq_right c]

/-- The number of occupied positions under the label `Y`. -/
theorem sum_bit_Y {A : Diagram} (hA : IsConnectedSkew A) :
    ∑ k ∈ range (span A + 1), bit A .Y k = (boundaryY A).card := by
  have : ∀ k ∈ range (span A + 1), bit A .Y k = if wordY A k = 1 then 1 else 0 := by
    intro k hk
    rw [mem_range] at hk
    have := (closedWord_wordX_wordY hA).binary_le (k := k) (by omega)
    simp only [bit, SkewRestorationClock.Words.support]
    split_ifs <;> omega
  rw [sum_congr rfl this, sum_boole]
  congr 2

variable {D E : Diagram}

/-- **`eq:slot-ranks`**: the slots of a gridded coequal pair have the same populations on the two
words. -/
theorem slot_counts (hD : IsConnectedSkew D) (hE : IsConnectedSkew E)
    (co : cellSchur D = cellSchur E) {p : ℕ} (p0 : 0 < p)
    (hgrid : ∀ j ≤ span D, ¬p ∣ j → coeff j (ratio hD hE) = 0)
    (l0 : Label) {r0 : ℕ} (hr0 : r0 < p) :
    ∑ k ∈ range (span D + 1) with k % p = r0, bit D l0 k
      = ∑ k ∈ range (span D + 1) with k % p = r0, bit E l0 k := by
  classical
  have sE : span E = span D := (coequal_invariants hD hE co).1.symm
  set m := span D with hm
  have m0 : 0 < m := span_pos hD
  set M := m / p with hM
  set w := m % p with hw
  have dec : p * M + w = m := Nat.div_add_mod _ _
  have wp : w < p := Nat.mod_lt _ p0
  have mono : ∀ a b : ℕ, a ≤ b → p * a ≤ p * b := fun a b c => Nat.mul_le_mul_left p c
  set lF := (fullSlots w).toList with hlF
  set lS := (shortSlots p w).toList with hlS
  set nF := lF.length with hnF
  set nS := lS.length with hnS
  set fF := 1 + (w + 1) with hfF
  set fS := 1 + (p - 1 - w) with hfS
  set F := 1 + nF + fF with hF
  set S := 1 + nS + fS with hS
  set q := F + S with hq
  have q0 : 0 < q := by omega
  set m' := q * M + (F - 1) with hm'
  set bg : Diagram → Label → ℕ → ℤ := fun C l k => if k ≤ m then bit C l k else 0 with hbg
  set u : Diagram → ℕ → ℕ → ℤ := fun C t i =>
    (lF[i]?).elim 0 fun x => bg C x.1 (p * t + x.2) with hu
  set v : Diagram → ℕ → ℕ → ℤ := fun C t i =>
    (lS[i]?).elim 0 fun x => bg C x.1 (p * t + x.2) with hv
  have bg01 : ∀ C : Diagram, IsConnectedSkew C → span C = m → ∀ l k,
      bg C l k = 0 ∨ bg C l k = 1 := by
    intro C hC sC l k
    simp only [hbg]
    split_ifs with c
    · exact bit_binary hC l (sC.symm ▸ c)
    · exact Or.inl rfl
  have inF : ∀ (r t : ℕ), r ≤ w → t ≤ M → p * t + r ≤ m := fun r t hr ht => by
    have := mono t M ht
    omega
  have inS : ∀ (r t : ℕ), r < p → t < M → p * t + r ≤ m := fun r t hr ht => by
    have := mono (t + 1) M (by omega)
    rw [mul_add, mul_one] at this
    omega
  have sumF : ∀ (C : Diagram) (t : ℕ), t ≤ M →
      ∑ i ∈ range nF, u C t i = ∑ x ∈ fullSlots w, bit C x.1 (p * t + x.2) := by
    intro C t ht
    rw [hnF, sum_getElem?_elim, hlF, sum_map_toList]
    refine sum_congr rfl fun x hx => ?_
    simp only [hbg, ite_eq_left (inF _ t (mem_fullSlots.1 hx) ht)]
  have sumS : ∀ (C : Diagram) (t : ℕ), t < M →
      ∑ i ∈ range nS, v C t i = ∑ x ∈ shortSlots p w, bit C x.1 (p * t + x.2) := by
    intro C t ht
    rw [hnS, sum_getElem?_elim, hlS, sum_map_toList]
    refine sum_congr rfl fun x hx => ?_
    simp only [hbg, ite_eq_left (inS _ t (mem_shortSlots.1 hx).2 ht)]
  have word : ∀ (C : Diagram), IsConnectedSkew C → span C = m →
      ∃ A : Diagram, IsConnectedSkew A ∧ span A = m' ∧
        (∀ l t s, s < F → q * t + s ≤ span A → bit A l (q * t + s) = layerBit 1 nF (u C) l t s) ∧
        (∀ l t s, F + s < q → q * t + (F + s) ≤ span A →
          bit A l (q * t + (F + s)) = layerBit 1 nS (v C) l t s) := by
    intro C hC sC
    have Hm : heightTo C (p * M + (w + 1)) = 0 := by
      rw [show p * M + (w + 1) = span C + 1 by omega]
      exact heightTo_end hC
    refine exists_layered_word 1 nF nS fF fS M one_pos (by omega) (u C) (v C) ?_ ?_
      (fun t => heightTo C (p * t)) (fun t => heightTo C (p * t + (w + 1)))
      (by simp [heightTo]) ?_ ?_ ?_ Hm ?_ hF hS hq
    · intro t i
      simp only [hu]
      rcases lF[i]? with _ | x
      exacts [Or.inl rfl, bg01 C hC sC _ _]
    · intro t i
      simp only [hv]
      rcases lS[i]? with _ | x
      exacts [Or.inl rfl, bg01 C hC sC _ _]
    · intro t ht
      rw [sumF C t ht, heightTo_full C p w t, hfF]
      push_cast
      ring
    · intro t ht
      rw [sumS C t ht, heightTo_short C wp t, hfS]
      push_cast [Nat.cast_sub (show w ≤ p - 1 by omega), Nat.cast_sub (show 1 ≤ p from p0)]
      ring
    · intro t ht
      exact heightTo_pos hC (by omega) (by
        have := mono (t + 1) M ht
        rw [mul_add, mul_one] at this
        omega)
    · intro t ht t0
      exact heightTo_pos hC (Nat.mul_pos p0 t0) (by have := inF 0 t (by omega) ht; omega)
  -- the places of the slots
  set x0 : Label × ℕ := (l0, r0) with hx0
  set off : Label × ℕ → ℕ := fun x =>
    if x.2 ≤ w then 1 + lF.idxOf x else F + (1 + lS.idxOf x) with hoff
  have get : ∀ (L : List (Label × ℕ)) x, x ∈ L →
      L.idxOf x < L.length ∧ L[L.idxOf x]? = some x := by
    intro L x hx
    have c := List.idxOf_lt_length_iff.2 hx
    exact ⟨c, by rw [List.getElem?_eq_getElem c, List.getElem_idxOf]⟩
  have place : ∀ x : Label × ℕ, x.2 < p →
      (x.2 ≤ w ∧ ∃ i < nF, lF[i]? = some x ∧ off x = 1 + i) ∨
      (w < x.2 ∧ ∃ i < nS, lS[i]? = some x ∧ off x = F + (1 + i)) := by
    intro x hx
    by_cases c : x.2 ≤ w
    · have mem : x ∈ lF := by rw [hlF, mem_toList]; exact mem_fullSlots.2 c
      exact Or.inl ⟨c, _, (get lF x mem).1, (get lF x mem).2, by simp only [hoff, ite_eq_left c]⟩
    · have mem : x ∈ lS := by rw [hlS, mem_toList]; exact mem_shortSlots.2 ⟨by omega, hx⟩
      exact Or.inr ⟨by omega, _, (get lS x mem).1, (get lS x mem).2,
        by simp only [hoff, ite_eq_right c]⟩
  have obnd : ∀ x : Label × ℕ, x.2 < p → 0 < off x ∧ off x < q ∧ (x.2 ≤ w → off x < F - 1) ∧
      (w < x.2 → F ≤ off x) := by
    intro x hx
    rcases place x hx with ⟨c, i, hi, -, e⟩ | ⟨c, i, hi, -, e⟩ <;> omega
  have offinj : ∀ x y : Label × ℕ, x.2 < p → y.2 < p → off x = off y → x = y := by
    intro x y hx hy e
    rcases place x hx with ⟨c, i, hi, gi, ei⟩ | ⟨c, i, hi, gi, ei⟩ <;>
      rcases place y hy with ⟨c', j, hj, gj, ej⟩ | ⟨c', j, hj, gj, ej⟩
    · rw [show i = j by omega, gj] at gi
      exact (Option.some.inj gi).symm
    · omega
    · omega
    · rw [show i = j by omega, gj] at gi
      exact (Option.some.inj gi).symm
  have mle : ∀ (x : Label × ℕ) (t : ℕ), x.2 < p → (q * t + off x ≤ m' ↔ p * t + x.2 ≤ m) := by
    intro x t hx
    obtain ⟨-, oq, oF, oS⟩ := obnd x hx
    have monoq : ∀ a b : ℕ, a ≤ b → q * a ≤ q * b := fun a b c => Nat.mul_le_mul_left q c
    by_cases c : x.2 ≤ w
    · have := oF c
      have key : t ≤ M ↔ p * t + x.2 ≤ m := by
        refine ⟨inF _ t c, fun h => not_lt.1 fun d => ?_⟩
        have := mono (M + 1) t d
        rw [mul_add, mul_one] at this
        omega
      rw [← key]
      refine ⟨fun h => not_lt.1 fun d => ?_, fun h => ?_⟩
      · have := monoq (M + 1) t d
        rw [mul_add, mul_one] at this
        omega
      · have := monoq t M h
        omega
    · have := oS (by omega)
      have key : t < M ↔ p * t + x.2 ≤ m := by
        refine ⟨inS _ t hx, fun h => not_le.1 fun d => ?_⟩
        have := mono M t d
        omega
      rw [← key]
      refine ⟨fun h => not_le.1 fun d => ?_, fun h => ?_⟩
      · have := monoq M t d
        omega
      · have := monoq (t + 1) M h
        rw [mul_add, mul_one] at this
        omega
  have mlt : ∀ (x : Label × ℕ) (t : ℕ), x.2 < p → p * t + x.2 < m → q * t + off x < m' := by
    intro x t hx h
    refine lt_of_le_of_ne ((mle x t hx).2 h.le) fun c => ?_
    obtain ⟨-, oq, oF, oS⟩ := obnd x hx
    have h1 := congrArg (· % q) c
    simp only [hm', Nat.mul_add_mod, Nat.mod_eq_of_lt oq,
      Nat.mod_eq_of_lt (show F - 1 < q by omega)] at h1
    by_cases d : x.2 ≤ w
    · have := oF d
      omega
    · have := oS (by omega)
      omega
  -- the label under which a slot is placed
  set lab : Label → ℕ → Label := fun l r => if (l, r) = x0 then .Y else .X with hlab
  set σ : ℕ → Prop := fun k => ∃ x ∈ slots p, x ≠ x0 ∧ k % q = off x with hσ
  have new : ∀ (C : Diagram), IsConnectedSkew C → span C = m →
      ∃ B : Diagram, IsConnectedSkew B ∧ span B = m' ∧
        (∀ l r t, r < p → p * t + r ≤ m →
          bit B (lab l r) (q * t + off (l, r)) = bit C l (p * t + r)) ∧
        ∀ (l : Label) (k : ℕ), k ≤ m' → (∀ l1 r, r < p → ¬(lab l1 r = l ∧ off (l1, r) = k % q)) →
          bit B l k = if k % q < F then (if k % q < 1 + nF then 1 else 0)
            else (if k % q - F < 1 + nS then 1 else 0) := by
    intro C hC sC
    obtain ⟨A, hA, sA, bF, bS⟩ := word C hC sC
    obtain ⟨B, hB, sB, bB⟩ := exists_exchanged hA σ
    refine ⟨B, hB, sB.trans sA, fun l r t hr h => ?_, fun l k hk hun => ?_⟩
    · set x : Label × ℕ := (l, r) with hx
      have xp : x.2 < p := hr
      have le : q * t + off x ≤ m' := (mle x t xp).2 h
      have md : (q * t + off x) % q = off x := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (obnd x xp).2.1]
      -- the value of the item under `Y`
      have val : bit A .Y (q * t + off x) = bit C l (p * t + r) := by
        rcases place x xp with ⟨c, i, hi, gi, e⟩ | ⟨c, i, hi, gi, e⟩
        · rw [e, bF .Y t (1 + i) (by omega) (by omega), layerBit,
            ite_eq_right (show ¬1 + i < 1 by omega), ite_eq_left (show 1 + i < 1 + nF by omega),
            ite_eq_left rfl, Nat.add_sub_cancel_left]
          simp only [hu, gi, Option.elim_some, hbg, hx, ite_eq_left h]
        · rw [e, bS .Y t (1 + i) (by omega) (by omega), layerBit,
            ite_eq_right (show ¬1 + i < 1 by omega), ite_eq_left (show 1 + i < 1 + nS by omega),
            ite_eq_left rfl, Nat.add_sub_cancel_left]
          simp only [hv, gi, Option.elim_some, hbg, hx, ite_eq_left h]
      rw [bB _ _ (sA.symm ▸ le)]
      have σx : σ (q * t + off x) ↔ x ≠ x0 := by
        simp only [hσ, md]
        refine ⟨fun ⟨y, hy, ne, e⟩ => ?_, fun ne => ⟨x, mem_slots.2 xp, ne, rfl⟩⟩
        rwa [offinj x y xp (mem_slots.1 hy) e]
      by_cases c : x = x0
      · rw [ite_eq_right (fun d => (σx.1 d) c)]
        simp only [hlab, ← hx, ite_eq_left c]
        exact val
      · rw [ite_eq_left (σx.2 c)]
        simp only [hlab, ← hx, ite_eq_right c]
        exact val
    · have hk' : q * (k / q) + k % q = k := Nat.div_add_mod _ _
      have sq : k % q < q := Nat.mod_lt _ q0
      rw [bB _ _ (sA.symm ▸ hk)]
      set l' := if σ k then l.swap else l with hl'
      -- at an item the label `l'` is the companion one
      have comp : ∀ x : Label × ℕ, x.2 < p → off x = k % q → l' = .X := by
        intro x xp e
        have σk : σ k ↔ x ≠ x0 := by
          simp only [hσ]
          refine ⟨fun ⟨y, hy, ne, e'⟩ => ?_, fun ne => ⟨x, mem_slots.2 xp, ne, e.symm⟩⟩
          rwa [offinj x y xp (mem_slots.1 hy) (e.trans e')]
        have nl := hun x.1 x.2 xp
        by_cases c : x = x0
        · rw [hl', ite_eq_right fun d => (σk.1 d) c]
          cases l
          · rfl
          · exact absurd ⟨by simp only [hlab, ite_eq_left c], e⟩ nl
        · rw [hl', ite_eq_left (σk.2 c)]
          cases l
          · exact absurd ⟨by simp only [hlab, ite_eq_right c], e⟩ nl
          · rfl
      by_cases sF : k % q < F
      · rw [ite_eq_left sF]
        conv_lhs => rw [← hk']
        rw [bF l' _ _ sF (by rw [hk', sA]; exact hk), layerBit]
        by_cases c1 : k % q < 1
        · rw [ite_eq_left c1, ite_eq_left (by omega : k % q < 1 + nF)]
        rw [ite_eq_right c1]
        by_cases c2 : k % q < 1 + nF
        swap
        · rw [ite_eq_right c2, ite_eq_right c2]
        rw [ite_eq_left c2, ite_eq_left c2]
        have il : k % q - 1 < nF := by omega
        have mem := mem_fullSlots.1 (mem_toList.1 (List.getElem_mem il))
        have : l' = .X := by
          refine comp (lF[k % q - 1]) (by omega) ?_
          simp only [hoff, ite_eq_left mem]
          rw [(nodup_toList _).idxOf_getElem (k % q - 1) il]
          omega
        rw [this, ite_eq_right (by decide : (Label.X : Label) ≠ .Y)]
      · rw [ite_eq_right sF]
        obtain ⟨s, hs⟩ : ∃ s, k % q = F + s := ⟨k % q - F, by omega⟩
        rw [hs, Nat.add_sub_cancel_left]
        conv_lhs => rw [← hk', hs]
        rw [bS l' _ _ (by omega) (by rw [← hs, hk', sA]; exact hk), layerBit]
        by_cases c1 : s < 1
        · rw [ite_eq_left c1, ite_eq_left (by omega : s < 1 + nS)]
        rw [ite_eq_right c1]
        by_cases c2 : s < 1 + nS
        swap
        · rw [ite_eq_right c2, ite_eq_right c2]
        rw [ite_eq_left c2, ite_eq_left c2]
        have il : s - 1 < nS := by omega
        have mem := mem_shortSlots.1 (mem_toList.1 (List.getElem_mem il))
        have : l' = .X := by
          refine comp (lS[s - 1]) mem.2 ?_
          simp only [hoff, ite_eq_right (show ¬(lS[s - 1]).2 ≤ w by omega)]
          rw [(nodup_toList _).idxOf_getElem (s - 1) il]
          omega
        rw [this, ite_eq_right (by decide : (Label.X : Label) ≠ .Y)]
  obtain ⟨A, hA, sA, pA, rA⟩ := new D hD rfl
  obtain ⟨B, hB, sB, pB, rB⟩ := new E hE sE
  have rest : ∀ (l : Label) (k k' : ℕ), k ≤ m' → k' ≤ m' →
      (∀ l1 r, r < p → ¬(lab l1 r = l ∧ off (l1, r) = k % q)) → k % q = k' % q →
      bit B l k = bit A l k' := by
    intro l k k' hk hk' hun e
    rw [rB l k hk hun, rA l k' hk' (e ▸ hun), e]
  obtain ⟨coAB, -⟩ := slot_transport hD hE co p0 q0 hgrid lab (fun l r => off (l, r))
    (fun l r hr => (obnd (l, r) hr).2.1)
    (fun l r l' r' hr hr' _ e => by
      have := offinj (l, r) (l', r') hr hr' e
      exact Prod.mk.inj this)
    (fun l r hr h => absurd h (obnd (l, r) hr).1.ne')
    (fun l r t hr => mle (l, r) t hr) (fun l r t hr => mlt (l, r) t hr) hA hB sA sB pA pB rest
  -- equal numbers of occupied positions under `Y`
  have counts : ∑ k ∈ range (m' + 1), (bit A .Y k - bit B .Y k) = 0 := by
    rw [sum_sub_distrib, ← sA, sum_bit_Y hA, sA, ← sB, sum_bit_Y hB,
      (coequal_invariants hA hB coAB).2.2.2, sub_self]
  set T := (range (m + 1)).filter (fun k => k % p = r0) with hT
  have x0p : x0.2 < p := hr0
  have lab0 : lab l0 r0 = .Y := by simp [hlab, hx0]
  have img : ∑ k ∈ range (m' + 1), (bit A .Y k - bit B .Y k)
      = ∑ k ∈ T, (bit D l0 k - bit E l0 k) := by
    have at0 : ∀ k ∈ T, p * (k / p) + r0 = k ∧ k ≤ m := by
      intro k hk
      obtain ⟨h1, h2⟩ := mem_filter.1 hk
      rw [mem_range] at h1
      exact ⟨h2 ▸ Nat.div_add_mod _ _, by omega⟩
    set g : ℕ → ℕ := fun k => q * (k / p) + off x0 with hg
    have ginj : Set.InjOn g (T : Set ℕ) := by
      intro a ha b hb e
      have h1 := congrArg (· / q) e
      simp only [hg, Nat.mul_add_div q0, Nat.div_eq_of_lt (obnd x0 x0p).2.1, add_zero] at h1
      rw [← (at0 a ha).1, ← (at0 b hb).1, h1]
    have sub : T.image g ⊆ range (m' + 1) := by
      intro y hy
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hy
      have := (mle x0 (k / p) x0p).2 (by
        change p * (k / p) + r0 ≤ m
        rw [(at0 k hk).1]; exact (at0 k hk).2)
      exact mem_range.2 (Nat.lt_succ_of_le this)
    rw [← sum_subset sub (fun k hk nk => ?_), sum_image ginj]
    · refine sum_congr rfl fun k hk => ?_
      obtain ⟨e, le⟩ := at0 k hk
      have a := pA l0 r0 (k / p) hr0 (e.symm ▸ le)
      have b := pB l0 r0 (k / p) hr0 (e.symm ▸ le)
      rw [lab0, e] at a b
      simp only [hg, ← a, ← b, hx0]
    · rw [mem_range] at hk
      rw [sub_eq_zero]
      refine (rest .Y k k (by omega) (by omega) (fun l1 r hr ⟨e1, e2⟩ => ?_) rfl).symm
      have : (l1, r) = x0 := by
        by_contra c
        simp only [hlab, ite_eq_right c] at e1
        exact Label.noConfusion e1
      rw [this] at e2
      have hk' : q * (k / q) + off x0 = k := by rw [e2]; exact Nat.div_add_mod _ _
      have le := (mle x0 (k / q) x0p).1 (by omega)
      change p * (k / q) + r0 ≤ m at le
      refine nk (mem_image.2 ⟨p * (k / q) + r0, ?_, ?_⟩)
      · refine mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr0]
      · simp only [hg, Nat.mul_add_div p0, Nat.div_eq_of_lt hr0, add_zero]
        exact hk'
  rw [img, sum_sub_distrib, sub_eq_zero] at counts
  exact counts

end SkewExistenceAyb.Grids
