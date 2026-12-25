/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.Coequal
import SkewExistenceAyb.Induction.Orientation

/-!
# `app:edits`: the edited comparisons are not turns, and the overlap

Neither edited pair is a half-turn pair, so each is literal or a nonrotation pair of smaller span,
to which `E_{<N}` applies.  On the overlap the four masks are the common mask with one or three of
the four sites added (`eq:edit-overlap`).
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words

private abbrev supp (A : Diagram) (l : Label) (i : ℕ) : ℤ :=
  SkewRestorationClock.Words.support (wordX A) (wordY A) l i

private theorem supp_rotate {A : Diagram} (hA : IsConnectedSkew A) (l : Label) {i : ℕ}
    (hi : i ≤ span A) : supp (rotate A) l i = 1 - supp A l.swap (span A - i) := by
  have r := support_rotate hA hi
  cases l
  exacts [r.2, r.1]

private theorem supp_eq_of_word {A B : Diagram} (l : Label) {i j : ℕ}
    (h : wordX A i = wordX B j ∧ wordY A i = wordY B j) : supp A l i = supp B l j := by
  cases l <;> simp only [supp, SkewRestorationClock.Words.support, h.1, h.2]

/-- **An edited pair is not a half-turn pair** (`subsec:terminal-products`): `C = D*` would leave
at most one loss between `F` and `G*`. -/
theorem not_turn_edits {F G C D : Diagram} (hF : IsConnectedSkew F) (hG : IsConnectedSkew G)
    (hC : IsConnectedSkew C) (h : cellSchur F = cellSchur G)
    (hne : ¬ IsTranslate F (rotate G)) {q : ℕ} (hqN : q < span F) {x w : Label × ℕ}
    (hqx : q ≤ x.2) (hxw : x.2 ≤ w.2) (hwL : w.2 ≤ span F - q)
    (hx0 : supp G x.1 x.2 = 0) (hw1 : supp F w.1 w.2 = 1)
    (wings : ∀ i ≤ span F, i < q ∨ span F - q < i → wordX G i = wordX F i ∧ wordY G i = wordY F i)
    (rC : IsRemoval F C w.1 w.2 (span F - q))
    (rD : IsAddition G D x.1 x.2 q (span F - q)) : ¬ IsTranslate (rotate C) D := by
  rintro ⟨v, hv⟩
  obtain ⟨hs, -, -, -⟩ := coequal_invariants hF hG h
  have hG' := isConnectedSkew_rotate hG
  have hsG' : span (rotate G) = span F := by rw [span_rotate, hs]
  set N := span F with hN
  set L := N - q with hL
  have hxN : x.2 ≤ N := by omega
  -- through `L`, `F` and `G*` differ only at the two edited sites
  have low : ∀ m i, i ≤ L → supp F m i - (if (m, i) = w then 1 else 0)
      = supp (rotate G) m i - (if (m, i) = (x.1.swap, N - x.2) then 1 else 0) := by
    intro m i hi
    have hk : L - i ≤ L := Nat.sub_le _ _
    have eC : supp C m i = supp F m i - (if (m, i) = w then 1 else 0) := by
      have r := rC.2 i hi
      have bit : supp F w.1 w.2 = 1 := hw1
      unfold supp at bit ⊢
      obtain ⟨wl, wi⟩ := w
      simp only [Prod.mk.injEq]
      cases m <;> cases wl <;>
        simp only [SkewRestorationClock.Words.support, r.1, r.2, removeX, removeY,
          reduceCtorEq, and_true, and_false, false_and, true_and, ite_false, sub_zero]
          at bit ⊢ <;>
        (split <;> first | omega | (subst_vars; omega))
    have eD : supp C m i = 1 - supp D m.swap (L - i) := by
      have hDc : IsConnectedSkew (rotate C) := isConnectedSkew_rotate hC
      have hkC : L - i ≤ span (rotate C) := by rw [span_rotate, rC.1]; exact hk
      have t : supp D m.swap (L - i) = supp (rotate C) m.swap (L - i) := by
        refine supp_eq_of_word _ ⟨?_, ?_⟩
        · rw [hv, wordX_translate hDc v hkC]
        · rw [hv, wordY_translate hDc v hkC]
      rw [t, supp_rotate hC _ (by rw [rC.1]; exact hk), rC.1,
        show L - (L - i) = i by omega, show m.swap.swap = m by cases m <;> rfl]
      ring
    have eG : supp D m.swap (L - i)
        = supp G m.swap (N - i) + (if (m, i) = (x.1.swap, N - x.2) then 1 else 0) := by
      have r := rD.2 (L - i) hk
      have e : q + (L - i) = N - i := by omega
      have site : N - i = x.2 ↔ i = N - x.2 := by omega
      have bit : supp G x.1 x.2 = 0 := hx0
      unfold supp at bit ⊢
      obtain ⟨xl, xi⟩ := x
      simp only [Prod.mk.injEq] at bit site ⊢
      cases m <;> cases xl <;>
        simp only [Label.swap, SkewRestorationClock.Words.support, r.1, r.2, addX, addY, e, site,
          reduceCtorEq, and_true, and_false, false_and, true_and, ite_false, add_zero]
          at bit ⊢ <;>
        (split <;> first | omega | (rename_i hh; rw [site.mpr hh]; omega))
    have eR : supp (rotate G) m i = 1 - supp G m.swap (N - i) := by
      rw [supp_rotate hG m (by omega), ← hs]
    omega
  -- hence they agree below `q`, and above `L` by symmetry
  have small : ∀ m i, i < q → supp F m i = supp (rotate G) m i := by
    intro m i hi
    have := low m i (by omega)
    have h1 : (m, i) ≠ w := fun e => by
      have := congrArg Prod.snd e; dsimp only at this; omega
    have h2 : (m, i) ≠ (x.1.swap, N - x.2) := fun e => by
      have := congrArg Prod.snd e; dsimp only at this; omega
    rw [ite_eq_right h1, ite_eq_right h2] at this
    omega
  have big : ∀ m i, L < i → i ≤ N → supp F m i = supp (rotate G) m i := by
    intro m i hi hiN
    have hj : N - i < q := by omega
    have a := small m.swap (N - i) hj
    have back : N - (N - i) = i := by omega
    have r1 : supp (rotate G) m.swap (N - i) = 1 - supp G m i := by
      rw [supp_rotate hG _ (by omega), ← hs, back,
        show m.swap.swap = m by cases m <;> rfl]
    have r2 : supp (rotate G) m i = 1 - supp G m.swap (N - i) := by
      rw [supp_rotate hG m (by omega), ← hs]
    have w1 := supp_eq_of_word (A := G) (B := F) m (wings i hiN (Or.inr hi))
    have w2 := supp_eq_of_word (A := G) (B := F) m.swap
      (wings (N - i) (by omega) (Or.inl hj))
    omega
  have sub : losses F (rotate G) ⊆ {w} := by
    rintro ⟨m, i⟩ hm
    rw [mem_losses] at hm
    obtain ⟨hi, h1, h0⟩ := hm
    change supp F m i = 1 at h1
    change supp (rotate G) m i = 0 at h0
    rw [Finset.mem_singleton]
    by_contra hw
    have hiN : i ≤ N := by omega
    by_cases hiL : i ≤ L
    · have := low m i hiL
      rw [ite_eq_right hw] at this
      split at this <;> omega
    · have := big m i (by omega) hiN
      omega
  have two := two_le_card_losses hF hG' (h.trans (cellSchur_rotate G).symm) hne
  have := Finset.card_le_card sub
  rw [Finset.card_singleton] at this
  omega

/-- **The overlap** (`eq:edit-overlap`): with `K` the common mask, the first word is `K` with `x`
and `w` added and the second is `K` with `y` and `z` added. -/
theorem support_eq_overlap {F G : Diagram} (hF : IsConnectedSkew F) (hG : IsConnectedSkew G)
    (hs : span F = span G) {x w y z : Label × ℕ} (hxw : x ≠ w) (hyz : y ≠ z)
    (h1 : losses F G = {x, w}) (h2 : losses G F = {y, z}) (l : Label) {i : ℕ} (hi : i ≤ span F) :
    supp F l i = min (supp F l i) (supp G l i) + (if (l, i) = x then 1 else 0)
        + (if (l, i) = w then 1 else 0) ∧
      supp G l i = min (supp F l i) (supp G l i) + (if (l, i) = y then 1 else 0)
        + (if (l, i) = z then 1 else 0) := by
  have bF : supp F l i = 0 ∨ supp F l i = 1 :=
    support_binary (closedWord_wordX_wordY hF) l hi
  have bG : supp G l i = 0 ∨ supp G l i = 1 :=
    support_binary (closedWord_wordX_wordY hG) l (show i ≤ span G by omega)
  have mF : (l, i) ∈ losses F G ↔ supp F l i = 1 ∧ supp G l i = 0 := by
    rw [mem_losses]; exact and_iff_right (by omega)
  have mG : (l, i) ∈ losses G F ↔ supp G l i = 1 ∧ supp F l i = 0 := by
    rw [mem_losses]; exact and_iff_right (by omega)
  rw [h1, Finset.mem_insert, Finset.mem_singleton] at mF
  rw [h2, Finset.mem_insert, Finset.mem_singleton] at mG
  have ex : ¬ ((l, i) = x ∧ (l, i) = w) := fun e => hxw (e.1.symm.trans e.2)
  have ey : ¬ ((l, i) = y ∧ (l, i) = z) := fun e => hyz (e.1.symm.trans e.2)
  constructor <;> split_ifs <;> simp_all <;> omega

/-- **The edited comparisons under `E_{<N}`**: for a two-loss nonrotation pair with ordered sites,
each edited pair is literal or a nonrotation pair of smaller span. -/
theorem edited_pairs {F G : Diagram} (hn : IsNonrotationPair F G) {q : ℕ}
    (hq : IsLag hn.left hn.right q) {x w y z : Label × ℕ} (hxw : x ≠ w) (hyz : y ≠ z)
    (h1 : losses F G = {x, w}) (h2 : losses G F = {y, z}) (hxy : x.2 ≤ y.2) (hyz' : y.2 ≤ z.2)
    (hzw : z.2 ≤ w.2) :
    (∃ C D : Diagram, IsRemoval F C w.1 w.2 (span F - q) ∧
      IsAddition G D x.1 x.2 q (span F - q) ∧ (IsTranslate C D ∨ IsNonrotationPair C D)) ∧
    ∃ C' D' : Diagram, IsRemoval G C' z.1 z.2 (span F - q) ∧
      IsAddition F D' y.1 y.2 q (span F - q) ∧ (IsTranslate C' D' ∨ IsNonrotationPair C' D') := by
  have hF := hn.left
  have hG := hn.right
  have h := hn.coequal
  obtain ⟨hq0, hqN, qx, wL, -⟩ := edit_heights cutAtLag hF hG h hq hxw hyz h1 h2 hxy hyz' hzw
  have hs : span F = span G := (coequal_invariants hF hG h).1
  have bit : ∀ {A B : Diagram} {v : Label × ℕ}, v ∈ losses A B →
      supp A v.1 v.2 = 1 ∧ supp B v.1 v.2 = 0 := fun hv => (mem_losses.mp hv).2
  have mw := bit (h1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w) : w ∈ losses F G)
  have mx := bit (h1 ▸ Finset.mem_insert_self x {w} : x ∈ losses F G)
  have my := bit (h2 ▸ Finset.mem_insert_self y {z} : y ∈ losses G F)
  have mz := bit (h2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z) : z ∈ losses G F)
  have wings : ∀ i ≤ span F, i < q ∨ span F - q < i →
      wordX G i = wordX F i ∧ wordY G i = wordY F i := by
    intro i hiN hi
    refine word_eq_of_no_loss hF hG hs hiN fun l => ?_
    rw [h1, h2]
    constructor <;> intro hm <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hm <;>
      rcases hm with e | e <;> have := congrArg Prod.snd e <;> dsimp only at this <;> omega
  have hne1 : ¬ IsTranslate F (rotate G) := by
    rintro ⟨v, hv⟩
    have := congrArg SkewGluing.rotate hv
    rw [SkewGluing.rotate_rotate, rotate_translate_eq] at this
    exact hn.not_turn ⟨-v, this⟩
  have hne2 : ¬ IsTranslate G (rotate F) := by
    rintro ⟨v, hv⟩
    refine hn.not_turn ⟨-v, ?_⟩
    rw [hv, SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
  obtain ⟨⟨C, D, hC, hD, rC, rD, e1⟩, C', D', hC', hD', rC', rD', e2⟩ :=
    edited_comparisons hF hG h hq hxw hyz h1 h2 hxy hyz' hzw
  have pair : ∀ {A B : Diagram}, IsConnectedSkew A → IsConnectedSkew B →
      cellSchur A = cellSchur B → ¬ IsTranslate (rotate A) B →
      IsTranslate A B ∨ IsNonrotationPair A B := by
    intro A B hA hB e ht
    by_cases hl : IsTranslate A B
    · exact Or.inl hl
    · exact Or.inr ⟨hA, hB, e, hl, ht⟩
  refine ⟨⟨C, D, rC, rD, pair hC hD e1 ?_⟩, C', D', rC', rD', pair hC' hD' e2 ?_⟩
  · exact not_turn_edits hF hG hC h hne1 hqN qx (by omega) wL mx.2 mw.1 wings rC rD
  · have := not_turn_edits hG hF hC' h.symm hne2 (q := q) (x := y) (w := z) (by omega)
      (by omega) hyz' (by omega) my.2 mz.1
      (fun i hi hc => by
        have := wings i (by omega) (by omega)
        exact ⟨this.1.symm, this.2.symm⟩)
      (by rw [← hs]; exact rC') (by rw [← hs]; exact rD')
    exact this

end SkewExistenceAyb.Induction
