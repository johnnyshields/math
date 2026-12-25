/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.OppositeMixed

/-!
# `subsec:absolute`: both edited comparisons nonliteral

The templates of the two relocations at the common pitch `g`, placed at their absolute addresses,
have the same two variable residues, which gives a common template at `g` on the two parents.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words Finset

private abbrev ab (A : Diagram) (l : Label) (i : ℕ) : ℤ :=
  SkewRestorationClock.Words.support (wordX A) (wordY A) l i

private theorem ab_bin {A : Diagram} (hA : IsConnectedSkew A) (l : Label) {i : ℕ}
    (hi : i ≤ span A) : ab A l i = 0 ∨ ab A l i = 1 :=
  support_binary (closedWord_wordX_wordY hA) l hi

private theorem removal_supp {F C : Diagram} {v : Label × ℕ} {c : ℕ} (h : IsRemoval F C v.1 v.2 c)
    (hbit : ab F v.1 v.2 = 1) (l : Label) {i : ℕ} (hi : i ≤ c) :
    ab C l i = ab F l i - if (l, i) = v then 1 else 0 := by
  obtain ⟨vl, vi⟩ := v
  have r := h.2 i hi
  unfold ab at hbit ⊢
  simp only [Prod.mk.injEq] at hbit ⊢
  cases l <;> cases vl <;>
    simp only [SkewRestorationClock.Words.support, r.1, r.2, removeX, removeY, reduceCtorEq,
      and_true, and_false, false_and, true_and, ite_false, sub_zero] at hbit ⊢ <;>
    (split <;> first | omega | (subst_vars; omega))

private theorem addition_supp {G D : Diagram} {v : Label × ℕ} {q c : ℕ}
    (h : IsAddition G D v.1 v.2 q c) (hbit : ab G v.1 v.2 = 0) (l : Label) {k : ℕ} (hk : k ≤ c) :
    ab D l k = ab G l (q + k) + if (l, q + k) = v then 1 else 0 := by
  obtain ⟨vl, vi⟩ := v
  have r := h.2 k hk
  unfold ab at hbit ⊢
  simp only [Prod.mk.injEq] at hbit ⊢
  cases l <;> cases vl <;>
    simp only [SkewRestorationClock.Words.support, r.1, r.2, addX, addY, reduceCtorEq,
      and_true, and_false, false_and, true_and, ite_false, add_zero] at hbit ⊢ <;>
    (split <;> first | omega | (rename_i e; rw [e]; omega))

/-- The two sides of a template at `g`: equal variable sets of two elements, the head and tail of
the variable strings, the two cuts, and equal constants elsewhere. -/
private theorem template_data {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    {g L : ℕ} (hg : 2 ≤ g) (hgL : 2 * g ≤ L) (hsA : span A = L) (ht : CommonTemplate g A B) :
    ∃ V : Finset (Label × ℕ), V.card = 2 ∧
      (∀ v ∈ V, v.2 ≤ L % g ∧ v.2 < g ∧ ab A v.1 v.2 = 1 ∧ ab B v.1 v.2 = 1 ∧
        ab A v.1 (L / g * g + v.2) = 0 ∧ ab B v.1 (L / g * g + v.2) = 0) ∧
      heightB A (g - 1) = 1 ∧ heightB B (L - g) = 1 ∧
      ∀ l, ∀ r < g, (l, r) ∉ V → ∀ i ≤ L,
        i % g = r → ab A l i = ab A l r ∧ ab B l i = ab A l r := by
  have hsB : span B = L := ht.1.symm.trans hsA
  have hM : 2 ≤ L / g := (Nat.le_div_iff_mul_le (by omega)).mpr hgL
  have hw : L % g < g := Nat.mod_lt _ (by omega)
  have hL : L = L / g * g + L % g := (Nat.div_add_mod' L g).symm
  obtain ⟨⟨cA, vA', cutA, -⟩, -⟩ :=
    two_positions hA hg hM hw (hsA.trans hL) ht.card_variesSet_le
  obtain ⟨⟨cB, vB', -, cutB⟩, -⟩ :=
    two_positions hB hg hM hw (hsB.trans hL) ht.symm.card_variesSet_le
  obtain ⟨-, S, hS, hc⟩ := ht
  have inS : ∀ (E : Diagram), span E = L →
      (∀ (l : Label) (r : ℕ), r < g → (l, r) ∉ S → ∃ c : ℤ, ∀ i ≤ L, i % g = r →
        word (wordX E) (wordY E) l i = c) → diagramVariesSet E g ⊆ S := by
    intro E hE hcE v hv
    obtain ⟨hr, hvar⟩ := mem_variesSet.mp hv
    by_contra hvS
    obtain ⟨c, hc'⟩ := hcE v.1 v.2 hr hvS
    refine not_varies_iff.mpr (fun i j hi hj hir hjr => ?_) hvar
    rw [hc' i (by omega) hir, hc' j (by omega) hjr]
  have eA : diagramVariesSet A g = S :=
    eq_of_subset_of_card_le (inS A hsA fun l r hr hv => by
      obtain ⟨c, hc⟩ := hc l r hr hv
      exact ⟨c, fun i hi hir => (hc i (by omega) hir).1⟩) (by omega)
  have eB : diagramVariesSet B g = S :=
    eq_of_subset_of_card_le (inS B hsB fun l r hr hv => by
      obtain ⟨c, hc⟩ := hc l r hr hv
      exact ⟨c, fun i hi hir => (hc i (by omega) hir).2⟩) (by omega)
  refine ⟨S, by rw [← eA]; exact cA, fun v hv => ?_, cutA, hsB ▸ cutB, ?_⟩
  · have a := vA' v (eA ▸ hv)
    have b := vB' v (eB ▸ hv)
    exact ⟨a.1, lt_of_le_of_lt a.1 hw, a.2.1, b.2.1, a.2.2, b.2.2⟩
  · intro l r hr hv i hi hir
    obtain ⟨c, hc⟩ := hc l r hr hv
    have h1 := hc i (by omega) hir
    have h2 := hc r (by omega) (Nat.mod_eq_of_lt hr)
    have e1 : word (wordX A) (wordY A) l i = word (wordX A) (wordY A) l r :=
      h1.1.trans h2.1.symm
    have e2 : word (wordX B) (wordY B) l i = word (wordX A) (wordY A) l r :=
      h1.2.trans h2.1.symm
    cases l <;> simp only [word] at e1 e2 <;>
      simp only [ab, SkewRestorationClock.Words.support, e1, e2, and_self]

set_option maxHeartbeats 1600000 in
-- one long bookkeeping argument over the four words
/-- **The parents have a common template** (`subsec:absolute`): from common templates at `g` on
the two edited pairs. -/
theorem commonTemplate_parents {F G C C' D D' : Diagram} (hF : IsConnectedSkew F)
    (hG : IsConnectedSkew G) (hC : IsConnectedSkew C) (hC' : IsConnectedSkew C')
    (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D') (hs : span G = span F) {q g : ℕ}
    (hg : 2 ≤ g) {x w y z : Label × ℕ} (hxw : x ≠ w) (hyz : y ≠ z) (h1 : losses F G = {x, w})
    (h2 : losses G F = {y, z}) (bx : q ≤ x.2 ∧ x.2 ≤ span F - q)
    (bw : q ≤ w.2 ∧ w.2 ≤ span F - q) (by' : q ≤ y.2 ∧ y.2 ≤ span F - q)
    (bz : q ≤ z.2 ∧ z.2 ≤ span F - q) (hqN : q ≤ span F) (hgL : 2 * g ≤ span F - q)
    (rC : IsRemoval F C w.1 w.2 (span F - q)) (rC' : IsRemoval G C' z.1 z.2 (span F - q))
    (rD : IsAddition G D x.1 x.2 q (span F - q)) (rD' : IsAddition F D' y.1 y.2 q (span F - q))
    (tL : CommonTemplate g C C') (tR : CommonTemplate g D D') : CommonTemplate g F G := by
  set N := span F with hN
  set L := N - q with hL
  have g0 : 0 < g := by omega
  have bit : ∀ {A B : Diagram} {v : Label × ℕ}, v ∈ losses A B →
      ab A v.1 v.2 = 1 ∧ ab B v.1 v.2 = 0 := fun hv => (mem_losses.mp hv).2
  have mx := bit (h1 ▸ mem_insert_self x {w} : x ∈ losses F G)
  have mw := bit (h1 ▸ mem_insert_of_mem (mem_singleton_self w) : w ∈ losses F G)
  have my := bit (h2 ▸ mem_insert_self y {z} : y ∈ losses G F)
  have mz := bit (h2 ▸ mem_insert_of_mem (mem_singleton_self z) : z ∈ losses G F)
  have nxy : x ≠ y := fun e => by
    have := my.2; rw [← e] at this; exact one_ne_zero (mx.1.symm.trans this)
  have nxz : x ≠ z := fun e => by
    have := mz.2; rw [← e] at this; exact one_ne_zero (mx.1.symm.trans this)
  have nwy : w ≠ y := fun e => by
    have := my.2; rw [← e] at this; exact one_ne_zero (mw.1.symm.trans this)
  have nwz : w ≠ z := fun e => by
    have := mz.2; rw [← e] at this; exact one_ne_zero (mw.1.symm.trans this)
  -- the four words through the common mask
  have overlap : ∀ (l : Label), ∀ i ≤ N,
      ab F l i = min (ab F l i) (ab G l i) + (if (l, i) = x then 1 else 0)
          + (if (l, i) = w then 1 else 0) ∧
        ab G l i = min (ab F l i) (ab G l i) + (if (l, i) = y then 1 else 0)
          + (if (l, i) = z then 1 else 0) := fun l i hi =>
    support_eq_overlap hF hG (hN ▸ hs.symm) hxw hyz h1 h2 l hi
  have eC := fun (l : Label) (i : ℕ) (hi : i ≤ L) => removal_supp rC mw.1 l hi
  have eC' := fun (l : Label) (i : ℕ) (hi : i ≤ L) => removal_supp rC' mz.1 l hi
  have eD := fun (l : Label) (k : ℕ) (hk : k ≤ L) => addition_supp rD mx.2 l hk
  have eD' := fun (l : Label) (k : ℕ) (hk : k ≤ L) => addition_supp rD' my.2 l hk
  obtain ⟨S, Sc, Sv, cutC, -, Sk⟩ := template_data hC hC' hg hgL rC.1 tL
  obtain ⟨T, Tc, Tv, -, cutD', Tk⟩ := template_data hD hD' hg hgL rD.1 tR
  -- the residue of an absolute date on the right
  set shift : Label × ℕ → Label × ℕ := fun v => (v.1, (q + v.2) % g) with hshift
  set R := T.image shift with hR
  have Rc : R.card = 2 := by
    rw [hR, card_image_of_injOn, Tc]
    intro a ha b hb e
    have a2 := (Tv a ha).2.1
    have b2 := (Tv b hb).2.1
    have e1 : a.1 = b.1 := (Prod.mk.injEq _ _ _ _).mp e |>.1
    have e2 : (q + a.2) % g = (q + b.2) % g := (Prod.mk.injEq _ _ _ _).mp e |>.2
    have : a.2 % g = b.2 % g := Nat.ModEq.add_left_cancel' q e2
    rw [Nat.mod_eq_of_lt a2, Nat.mod_eq_of_lt b2] at this
    exact Prod.ext e1 this
  have relQ : ∀ i, q ≤ i → ∀ r, (i - q) % g = r → i % g = (q + r) % g := by
    intro i hi r hr
    rw [← hr, Nat.add_mod_mod, Nat.add_sub_cancel' hi]
  have relQ' : ∀ i, q ≤ i → ∀ r < g, i % g = (q + r) % g → (i - q) % g = r := by
    intro i hi r hr e
    have h0 : (q + (i - q)) % g = (q + r) % g := by rw [Nat.add_sub_cancel' hi]; exact e
    have : (i - q) % g = r % g := Nat.ModEq.add_left_cancel' q h0
    rwa [Nat.mod_eq_of_lt hr] at this
  -- an edit on the left lies in a variable class, and likewise on the right
  have leftS : ∀ v : Label × ℕ, v.2 ≤ L → ab C v.1 v.2 ≠ ab C' v.1 v.2 → (v.1, v.2 % g) ∈ S := by
    intro v hv hne
    by_contra h
    have := Sk v.1 (v.2 % g) (Nat.mod_lt _ g0) h v.2 hv rfl
    exact hne (this.1.trans this.2.symm)
  have rightR : ∀ v : Label × ℕ, q ≤ v.2 → v.2 ≤ N →
      v.2 - q ≤ L → ab D v.1 (v.2 - q) ≠ ab D' v.1 (v.2 - q) → (v.1, v.2 % g) ∈ R := by
    intro v hq _ hv hne
    have : (v.1, (v.2 - q) % g) ∈ T := by
      by_contra h
      have := Tk v.1 _ (Nat.mod_lt _ g0) h (v.2 - q) hv rfl
      exact hne (this.1.trans this.2.symm)
    refine mem_image.mpr ⟨_, this, ?_⟩
    rw [hshift]
    exact Prod.ext rfl (relQ v.2 hq _ rfl).symm
  -- the values of `C`, `C'`, `D`, `D'` at a date of the overlap
  have four : ∀ (l : Label) (i : ℕ), q ≤ i → i ≤ L →
      ab C l i = min (ab F l i) (ab G l i) + (if (l, i) = x then 1 else 0) ∧
      ab C' l i = min (ab F l i) (ab G l i) + (if (l, i) = y then 1 else 0) ∧
      ab D l (i - q) = min (ab F l i) (ab G l i) + (if (l, i) = y then 1 else 0)
        + (if (l, i) = z then 1 else 0) + (if (l, i) = x then 1 else 0) ∧
      ab D' l (i - q) = min (ab F l i) (ab G l i) + (if (l, i) = x then 1 else 0)
        + (if (l, i) = w then 1 else 0) + (if (l, i) = y then 1 else 0) := by
    intro l i hi hiL
    have o := overlap l i (by omega)
    have d := eD l (i - q) (by omega)
    have d' := eD' l (i - q) (by omega)
    rw [Nat.add_sub_cancel' hi] at d d'
    refine ⟨?_, ?_, ?_, ?_⟩
    · have c := eC l i hiL
      omega
    · have c := eC' l i hiL
      omega
    · omega
    · omega
  -- the overlap is at least one period long
  have long : q + g ≤ L := by
    have xC : ab C x.1 x.2 = 1 := by
      have := eC x.1 x.2 bx.2
      rw [ite_eq_right (by rw [Prod.mk.eta]; exact hxw), sub_zero] at this
      exact this.trans mx.1
    have xC' : ab C' x.1 x.2 = 0 := by
      have := eC' x.1 x.2 bx.2
      rw [ite_eq_right (by rw [Prod.mk.eta]; exact nxz), sub_zero] at this
      exact this.trans mx.2
    have xS := leftS x bx.2 (by rw [xC, xC']; exact one_ne_zero)
    have t := Sv _ xS
    have tl : ab C x.1 (L / g * g + x.2 % g) = 0 := t.2.2.2.2.1
    have hx : x.2 = x.2 / g * g + x.2 % g := (Nat.div_add_mod' x.2 g).symm
    have ne : x.2 / g ≠ L / g := fun e => by
      rw [← e, ← hx, xC] at tl
      exact one_ne_zero tl
    have lt : x.2 / g < L / g := lt_of_le_of_ne (Nat.div_le_div_right bx.2) ne
    have : (x.2 / g + 1) * g ≤ L / g * g := Nat.mul_le_mul_right g lt
    have e2 := Nat.div_add_mod' L g
    have : x.2 % g ≤ L % g := t.1
    rw [Nat.add_mul, Nat.one_mul] at *
    omega
  -- no edit in the first or in the last window
  have notfirst : ∀ v ∈ ({x, w, y, z} : Finset (Label × ℕ)), g ≤ v.2 := by
    intro v hv
    by_contra hlt
    have vr : v.2 % g = v.2 := Nat.mod_eq_of_lt (by omega)
    have vL : v.2 ≤ L := by
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      exacts [bx.2, bw.2, by'.2, bz.2]
    have vq : q ≤ v.2 := by
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      exacts [bx.1, bw.1, by'.1, bz.1]
    have f4 := four v.1 v.2 vq vL
    have o := overlap v.1 v.2 (by omega)
    have low : ab C v.1 v.2 = 0 ∨ ab C' v.1 v.2 = 0 := by
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · right
        rw [f4.2.1, ite_eq_right (by rw [Prod.mk.eta]; exact nxy), mx.2, min_eq_right]
        · ring
        · rw [mx.1]; exact zero_le_one
      · left
        rw [f4.1, ite_eq_right (by rw [Prod.mk.eta]; exact hxw.symm), mw.2, min_eq_right]
        · ring
        · rw [mw.1]; exact zero_le_one
      · left
        rw [f4.1, ite_eq_right (by rw [Prod.mk.eta]; exact nxy.symm), my.2, min_eq_left]
        · ring
        · rw [my.1]; exact zero_le_one
      · right
        rw [f4.2.1, ite_eq_right (by rw [Prod.mk.eta]; exact hyz.symm), mz.2, min_eq_left]
        · ring
        · rw [mz.1]; exact zero_le_one
    have inS : (v.1, v.2 % g) ∈ S := by
      by_contra h
      have k := Sk v.1 (v.2 % g) (Nat.mod_lt _ g0) h v.2 vL rfl
      have e : ab C v.1 v.2 = ab C' v.1 v.2 := k.1.trans k.2.symm
      -- an edit outside the left variable classes is one of `w`, `z`, which vary on the right
      have inR : (v.1, v.2 % g) ∈ R := by
        refine rightR v vq (by omega) (by omega) fun hd => ?_
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact h (leftS _ vL (by
            rw [f4.1, f4.2.1, ite_eq_left (Prod.mk.eta), ite_eq_right
              (by rw [Prod.mk.eta]; exact nxy)]
            omega))
        · rw [f4.2.2.1, f4.2.2.2, ite_eq_right (show (v.1, v.2) ≠ y by exact nwy),
            ite_eq_right (show (v.1, v.2) ≠ z by exact nwz),
            ite_eq_right (show (v.1, v.2) ≠ x by exact hxw.symm),
            ite_eq_left (Prod.mk.eta)] at hd
          omega
        · exact h (leftS _ vL (by
            rw [f4.1, f4.2.1, ite_eq_left (Prod.mk.eta), ite_eq_right
              (by rw [Prod.mk.eta]; exact nxy.symm)]
            omega))
        · rw [f4.2.2.1, f4.2.2.2, ite_eq_right (show (v.1, v.2) ≠ y by exact hyz.symm),
            ite_eq_left (show (v.1, v.2) = v by rfl),
            ite_eq_right (show (v.1, v.2) ≠ x by exact nxz.symm),
            ite_eq_right (show (v.1, v.2) ≠ w by exact nwz.symm)] at hd
          omega
      obtain ⟨t, tT, et⟩ := mem_image.mp inR
      have t2 := (Tv t tT).2.1
      have t1 : t.1 = v.1 := (Prod.mk.injEq _ _ _ _).mp et |>.1
      have t3 : (q + t.2) % g = v.2 % g := (Prod.mk.injEq _ _ _ _).mp et |>.2
      -- the head of the right string is at or before `v`
      have head := Tv t tT
      have pos : q + t.2 ≤ v.2 := by
        have e1 := relQ' v.2 vq t.2 t2 t3.symm
        have := Nat.mod_le (v.2 - q) g
        omega
      have : q + t.2 = v.2 := by
        have d : g ∣ v.2 - (q + t.2) := Nat.dvd_of_mod_eq_zero
          (Nat.sub_mod_eq_zero_of_mod_eq t3.symm)
        have := Nat.eq_zero_of_dvd_of_lt d (by omega)
        omega
      have hd1 : ab D v.1 (v.2 - q) = 1 := by
        rw [show v.2 - q = t.2 by omega, ← t1]; exact head.2.2.1
      have hd2 : ab D' v.1 (v.2 - q) = 1 := by
        rw [show v.2 - q = t.2 by omega, ← t1]; exact head.2.2.2.1
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact h (leftS _ vL (by
          rw [f4.1, f4.2.1, ite_eq_left (Prod.mk.eta), ite_eq_right
            (by rw [Prod.mk.eta]; exact nxy)]
          omega))
      · rw [f4.2.2.1, ite_eq_right (show (v.1, v.2) ≠ y by exact nwy),
          ite_eq_right (show (v.1, v.2) ≠ z by exact nwz),
          ite_eq_right (show (v.1, v.2) ≠ x by exact hxw.symm), mw.2, min_eq_right] at hd1
        · omega
        · rw [mw.1]; exact zero_le_one
      · exact h (leftS _ vL (by
          rw [f4.1, f4.2.1, ite_eq_left (Prod.mk.eta), ite_eq_right
            (by rw [Prod.mk.eta]; exact nxy.symm)]
          omega))
      · rw [f4.2.2.2, ite_eq_right (show (v.1, v.2) ≠ y by exact hyz.symm),
          ite_eq_right (show (v.1, v.2) ≠ x by exact nxz.symm),
          ite_eq_right (show (v.1, v.2) ≠ w by exact nwz.symm), mz.2, min_eq_left] at hd2
        · omega
        · rw [mz.1]; exact zero_le_one
    have t := Sv _ inS
    rw [vr] at t
    rcases low with l0 | l0
    · exact one_ne_zero (t.2.2.1.symm.trans l0)
    · exact one_ne_zero (t.2.2.2.1.symm.trans l0)
  have notlast : ∀ v ∈ ({x, w, y, z} : Finset (Label × ℕ)), v.2 + g ≤ N := by
    intro v hv
    by_contra hlt
    have vL : v.2 ≤ L := by
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      exacts [bx.2, bw.2, by'.2, bz.2]
    have vq : q ≤ v.2 := by
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      exacts [bx.1, bw.1, by'.1, bz.1]
    have f4 := four v.1 v.2 vq vL
    -- one on the right, at a date which is the last of its class there
    have high : ab D v.1 (v.2 - q) = 1 ∨ ab D' v.1 (v.2 - q) = 1 := by
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · left
        rw [f4.2.2.1, ite_eq_right (show (v.1, v.2) ≠ y by exact nxy),
          ite_eq_right (show (v.1, v.2) ≠ z by exact nxz),
          ite_eq_left (show (v.1, v.2) = v by rfl), mx.2, min_eq_right]
        · ring
        · rw [mx.1]; exact zero_le_one
      · right
        rw [f4.2.2.2, ite_eq_right (show (v.1, v.2) ≠ x by exact hxw.symm),
          ite_eq_left (show (v.1, v.2) = v by rfl),
          ite_eq_right (show (v.1, v.2) ≠ y by exact nwy), mw.2, min_eq_right]
        · ring
        · rw [mw.1]; exact zero_le_one
      · left
        rw [f4.2.2.1, ite_eq_left (show (v.1, v.2) = v by rfl),
          ite_eq_right (show (v.1, v.2) ≠ z by exact hyz),
          ite_eq_right (show (v.1, v.2) ≠ x by exact nxy.symm), my.2, min_eq_left]
        · ring
        · rw [my.1]; exact zero_le_one
      · left
        rw [f4.2.2.1, ite_eq_right (show (v.1, v.2) ≠ y by exact hyz.symm),
          ite_eq_left (show (v.1, v.2) = v by rfl),
          ite_eq_right (show (v.1, v.2) ≠ x by exact nxz.symm), mz.2, min_eq_left]
        · ring
        · rw [mz.1]; exact zero_le_one
    have inR : (v.1, v.2 % g) ∈ R := by
      by_contra h
      -- then the date lies in a left variable class, and the right word is constant one there
      have nd : ab D v.1 (v.2 - q) = ab D' v.1 (v.2 - q) := by
        by_contra hne
        exact h (rightR v vq (by omega) (by omega) hne)
      have nT : (v.1, (v.2 - q) % g) ∉ T := fun m => h (mem_image.mpr ⟨_, m, by
        rw [hshift]; exact Prod.ext rfl (relQ v.2 vq _ rfl).symm⟩)
      have one : ab D v.1 (v.2 - q) = 1 := by
        rcases high with a | a
        exacts [a, nd.trans a]
      have inS : (v.1, v.2 % g) ∈ S := by
        by_contra hS
        have ec : ab C v.1 v.2 = ab C' v.1 v.2 := by
          by_contra hne
          exact hS (leftS v vL hne)
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · rw [f4.1, f4.2.1, ite_eq_left (Prod.mk.eta), ite_eq_right
            (by rw [Prod.mk.eta]; exact nxy)] at ec
          omega
        · rw [f4.2.2.1, f4.2.2.2, ite_eq_right (show (v.1, v.2) ≠ y by exact nwy),
            ite_eq_right (show (v.1, v.2) ≠ z by exact nwz),
            ite_eq_right (show (v.1, v.2) ≠ x by exact hxw.symm),
            ite_eq_left (show (v.1, v.2) = v by rfl)] at nd
          omega
        · rw [f4.1, f4.2.1, ite_eq_left (Prod.mk.eta), ite_eq_right
            (by rw [Prod.mk.eta]; exact nxy.symm)] at ec
          omega
        · rw [f4.2.2.1, f4.2.2.2, ite_eq_right (show (v.1, v.2) ≠ y by exact hyz.symm),
            ite_eq_left (show (v.1, v.2) = v by rfl),
            ite_eq_right (show (v.1, v.2) ≠ x by exact nxz.symm),
            ite_eq_right (show (v.1, v.2) ≠ w by exact nwz.symm)] at nd
          omega
      -- the last left representative of the class
      have t := Sv _ inS
      set i := L / g * g + v.2 % g with hi
      have iL : i ≤ L := by
        have := Nat.div_add_mod' L g
        have := t.1
        dsimp only at this
        omega
      have iq : q ≤ i := by
        have := Nat.div_add_mod' L g
        have := Nat.mod_lt L g0
        omega
      have ir : i % g = v.2 % g := by
        rw [hi, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]
      have rr : (i - q) % g = (v.2 - q) % g := by
        refine relQ' i iq _ (Nat.mod_lt _ g0) ?_
        rw [ir, relQ v.2 vq _ rfl]
      have Dc := Tk v.1 _ (Nat.mod_lt _ g0) nT
      have d1 := (Dc (i - q) (by omega) rr).1
      have d2 := (Dc (i - q) (by omega) rr).2
      have d3 := (Dc (v.2 - q) (by omega) rfl).1
      have a1 : ab D v.1 (i - q) = 1 := d1.trans (d3.symm.trans one)
      have a2 : ab D' v.1 (i - q) = 1 := d2.trans (d3.symm.trans one)
      have c1 : ab C v.1 i = 0 := t.2.2.2.2.1
      have c2 : ab C' v.1 i = 0 := t.2.2.2.2.2
      have g4 := four v.1 i iq iL
      rw [g4.1] at c1
      rw [g4.2.1] at c2
      rw [g4.2.2.1] at a1
      rw [g4.2.2.2] at a2
      have bin : 0 ≤ min (ab F v.1 i) (ab G v.1 i) := by
        have a := ab_bin hF v.1 (i := i) (by omega)
        have b := ab_bin hG v.1 (i := i) (by omega)
        omega
      have ex : ¬ ((v.1, i) = z ∧ (v.1, i) = w) := fun e => nwz (e.2.symm.trans e.1)
      split_ifs at c1 c2 a1 a2 <;> first | omega | exact ex ⟨by assumption, by assumption⟩
    obtain ⟨t, tT, et⟩ := mem_image.mp inR
    have tv := Tv t tT
    have t1 : t.1 = v.1 := (Prod.mk.injEq _ _ _ _).mp et |>.1
    have t3 : (q + t.2) % g = v.2 % g := (Prod.mk.injEq _ _ _ _).mp et |>.2
    have rr := relQ' v.2 vq t.2 tv.2.1 t3.symm
    have last : v.2 - q = L / g * g + t.2 := by
      have e1 := Nat.div_add_mod' (v.2 - q) g
      rw [rr] at e1
      have le : (v.2 - q) / g ≤ L / g := Nat.div_le_div_right (by omega)
      rcases le.lt_or_eq with h | h
      · have : ((v.2 - q) / g + 1) * g ≤ L / g * g := Nat.mul_le_mul_right g h
        rw [Nat.add_mul, Nat.one_mul] at this
        have := Nat.div_add_mod' L g
        have := Nat.mod_lt L g0
        have := tv.1
        omega
      · rw [h] at e1
        omega
    rcases high with a | a
    · rw [last, ← t1] at a
      exact one_ne_zero (a.symm.trans tv.2.2.2.2.1)
    · rw [last, ← t1] at a
      exact one_ne_zero (a.symm.trans tv.2.2.2.2.2)
  -- the parents agree with `C` on the first window and with `D'` on the last one
  have firstF : ∀ (l : Label), ∀ i < g, ab F l i = ab C l i ∧ ab G l i = ab C' l i := by
    intro l i hi
    have iL : i ≤ L := by omega
    have n : ∀ v ∈ ({x, w, y, z} : Finset (Label × ℕ)), (l, i) ≠ v := fun v hv e => by
      have := notfirst v hv
      rw [← e] at this
      dsimp only at this
      omega
    have c := eC l i iL
    have c' := eC' l i iL
    rw [ite_eq_right (n w (by simp)), sub_zero] at c
    rw [ite_eq_right (n z (by simp)), sub_zero] at c'
    exact ⟨c.symm, c'.symm⟩
  have lastF : ∀ (l : Label) (i : ℕ), N < i + g → i ≤ N → ab F l i = ab D' l (i - q) ∧
      ab G l i = ab D l (i - q) := by
    intro l i hi hiN
    have iq : q ≤ i := by omega
    have n : ∀ v ∈ ({x, w, y, z} : Finset (Label × ℕ)), (l, i) ≠ v := fun v hv e => by
      have := notlast v hv
      rw [← e] at this
      dsimp only at this
      omega
    have d := eD l (i - q) (by omega)
    have d' := eD' l (i - q) (by omega)
    rw [Nat.add_sub_cancel' iq] at d d'
    rw [ite_eq_right (n x (by simp)), add_zero] at d
    rw [ite_eq_right (n y (by simp)), add_zero] at d'
    exact ⟨d'.symm, d.symm⟩
  -- the last date of a class
  set lp : ℕ → ℕ := fun r => N - (N - r) % g with hlp
  have lp1 : ∀ r < g, N < lp r + g ∧ lp r ≤ N ∧ lp r % g = r := by
    intro r hr
    have m := Nat.mod_lt (N - r) g0
    have e := Nat.mod_add_div (N - r) g
    have rN : r ≤ N := by omega
    refine ⟨by rw [hlp]; dsimp only; omega, Nat.sub_le _ _, ?_⟩
    have : lp r = r + g * ((N - r) / g) := by rw [hlp]; dsimp only; omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  -- on a class outside both variable sets the parents are one constant
  have outside : ∀ (l : Label) (r : ℕ), r < g → (l, r) ∉ S → (l, r) ∉ R →
      ∀ i ≤ N, i % g = r → ab F l i = ab C l r ∧ ab G l i = ab C l r := by
    intro l r hr nS nR i hi hir
    set r' := (r + (g - q % g)) % g with hr'
    have r'g : r' < g := Nat.mod_lt _ g0
    have qr : (q + r') % g = r := by
      have e := Nat.mod_add_div q g
      have m := Nat.mod_lt q g0
      have eq : q + (r + (g - q % g)) = r + g * (q / g + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [hr', Nat.add_mod_mod, eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    have nT : (l, r') ∉ T := fun m => nR (mem_image.mpr ⟨_, m, by
      rw [hshift]; exact Prod.ext rfl qr⟩)
    have cC := Sk l r hr nS
    have cD := Tk l r' r'g nT
    have notx : ∀ (j : ℕ), j % g = r → (l, j) ≠ x ∧ (l, j) ≠ y ∧ (l, j) ≠ w ∧ (l, j) ≠ z := by
      intro j hj
      have key : ∀ v ∈ ({x, y} : Finset (Label × ℕ)), (l, j) ≠ v := by
        intro v hv e
        have vS : (v.1, v.2 % g) ∈ S := by
          simp only [mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl
          · refine leftS _ bx.2 ?_
            have f := four v.1 v.2 bx.1 bx.2
            rw [f.1, f.2.1, ite_eq_left (Prod.mk.eta), ite_eq_right
              (by rw [Prod.mk.eta]; exact nxy)]
            omega
          · refine leftS _ by'.2 ?_
            have f := four v.1 v.2 by'.1 by'.2
            rw [f.1, f.2.1, ite_eq_left (Prod.mk.eta), ite_eq_right
              (by rw [Prod.mk.eta]; exact nxy.symm)]
            omega
        rw [← e] at vS
        dsimp only at vS
        rw [hj] at vS
        exact nS vS
      have key' : ∀ v ∈ ({w, z} : Finset (Label × ℕ)), (l, j) ≠ v := by
        intro v hv e
        have vR : (v.1, v.2 % g) ∈ R := by
          simp only [mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl
          · refine rightR _ bw.1 (by omega) (by omega) ?_
            have f := four v.1 v.2 bw.1 bw.2
            rw [f.2.2.1, f.2.2.2, ite_eq_right (show (v.1, v.2) ≠ y by exact nwy),
              ite_eq_right (show (v.1, v.2) ≠ z by exact nwz),
              ite_eq_right (show (v.1, v.2) ≠ x by exact hxw.symm),
              ite_eq_left (show (v.1, v.2) = v by rfl)]
            omega
          · refine rightR _ bz.1 (by omega) (by omega) ?_
            have f := four v.1 v.2 bz.1 bz.2
            rw [f.2.2.1, f.2.2.2, ite_eq_right (show (v.1, v.2) ≠ y by exact hyz.symm),
              ite_eq_left (show (v.1, v.2) = v by rfl),
              ite_eq_right (show (v.1, v.2) ≠ x by exact nxz.symm),
              ite_eq_right (show (v.1, v.2) ≠ w by exact nwz.symm)]
            omega
        rw [← e] at vR
        dsimp only at vR
        rw [hj] at vR
        exact nR vR
      exact ⟨key x (by simp), key y (by simp), key' w (by simp), key' z (by simp)⟩
    -- the two constants agree on the overlap
    have eq : ab D l r' = ab C l r := by
      set j := q + (r + (g - q % g)) % g with hj
      have jq : q ≤ j := by omega
      have jL : j ≤ L := by omega
      have jr : j % g = r := qr
      have f := four l j jq jL
      obtain ⟨n1, n2, -, n4⟩ := notx j jr
      rw [ite_eq_right n1] at f
      rw [ite_eq_right n2, ite_eq_right n4] at f
      have c := (cC j jL jr).1
      have d := (cD (j - q) (by omega) (by rw [show j - q = r' by omega,
        Nat.mod_eq_of_lt r'g])).1
      rw [← c, ← d, f.1, f.2.2.1]
      ring
    obtain ⟨n1, n2, n3, n4⟩ := notx i hir
    by_cases hiL : i ≤ L
    · have c := eC l i hiL
      have c' := eC' l i hiL
      rw [ite_eq_right n3, sub_zero] at c
      rw [ite_eq_right n4, sub_zero] at c'
      exact ⟨c.symm.trans (cC i hiL hir).1, c'.symm.trans (cC i hiL hir).2⟩
    · have iq : q ≤ i := by omega
      have d := eD l (i - q) (by omega)
      have d' := eD' l (i - q) (by omega)
      rw [Nat.add_sub_cancel' iq] at d d'
      rw [ite_eq_right n1, add_zero] at d
      rw [ite_eq_right n2, add_zero] at d'
      have rr : (i - q) % g = r' := relQ' i iq r' r'g (by rw [qr, hir])
      have k := cD (i - q) (by omega) rr
      exact ⟨d'.symm.trans (k.2.trans eq), d.symm.trans (k.1.trans eq)⟩
  -- the population drop shows that the two variable sets coincide
  have card : (S ∪ R).card ≤ 2 := by
    have values : ∀ l, ∀ r < g, ab F l r - ab F l (lp r) = if (l, r) ∈ S ∪ R then 1 else 0 := by
      intro l r hr
      obtain ⟨p1, p2, p3⟩ := lp1 r hr
      split
      next hm =>
        have head : ab F l r = 1 := by
          rw [(firstF l r hr).1]
          by_cases hS : (l, r) ∈ S
          · exact (Sv _ hS).2.2.1
          have hR' : (l, r) ∈ R := (mem_union.mp hm).resolve_left hS
          obtain ⟨t, tT, et⟩ := mem_image.mp hR'
          have tv := Tv t tT
          have t1 : t.1 = l := (Prod.mk.injEq _ _ _ _).mp et |>.1
          have t3 : (q + t.2) % g = r := (Prod.mk.injEq _ _ _ _).mp et |>.2
          set j := q + t.2 with hj
          have jL : j ≤ L := by have := tv.2.1; omega
          have jq : q ≤ j := by omega
          have f := four l j jq jL
          have c := (Sk l r hr hS j jL t3)
          have d1 : ab D l (j - q) = 1 := by
            rw [show j - q = t.2 by omega, ← t1]; exact tv.2.2.1
          have d2 : ab D' l (j - q) = 1 := by
            rw [show j - q = t.2 by omega, ← t1]; exact tv.2.2.2.1
          have cc : ab C l j = ab C' l j := c.1.trans c.2.symm
          rw [← c.1, f.1]
          rw [f.1, f.2.1] at cc
          rw [f.2.2.1] at d1
          rw [f.2.2.2] at d2
          have nxy' : ¬ ((l, j) = x ∧ (l, j) = y) := fun e => nxy (e.1.symm.trans e.2)
          have nwz' : ¬ ((l, j) = w ∧ (l, j) = z) := fun e => nwz (e.1.symm.trans e.2)
          split_ifs at cc d1 d2 ⊢ <;> first
            | omega
            | exact absurd ⟨by assumption, by assumption⟩ nxy'
            | exact absurd ⟨by assumption, by assumption⟩ nwz'
        have tail : ab F l (lp r) = 0 := by
          rw [(lastF l (lp r) p1 p2).1]
          have lq : q ≤ lp r := by omega
          by_cases hR' : (l, r) ∈ R
          · obtain ⟨t, tT, et⟩ := mem_image.mp hR'
            have tv := Tv t tT
            have t1 : t.1 = l := (Prod.mk.injEq _ _ _ _).mp et |>.1
            have t3 : (q + t.2) % g = r := (Prod.mk.injEq _ _ _ _).mp et |>.2
            have rr := relQ' (lp r) lq t.2 tv.2.1 (by rw [p3, t3])
            have last : lp r - q = L / g * g + t.2 := by
              have e1 := Nat.div_add_mod' (lp r - q) g
              rw [rr] at e1
              have le : (lp r - q) / g ≤ L / g := Nat.div_le_div_right (by omega)
              rcases le.lt_or_eq with h | h
              · have : ((lp r - q) / g + 1) * g ≤ L / g * g := Nat.mul_le_mul_right g h
                rw [Nat.add_mul, Nat.one_mul] at this
                have := Nat.div_add_mod' L g
                have := Nat.mod_lt L g0
                have := tv.1
                omega
              · rw [h] at e1
                omega
            rw [last, ← t1]; exact tv.2.2.2.2.2
          have hS : (l, r) ∈ S := (mem_union.mp hm).resolve_right hR'
          have t := Sv _ hS
          set i := L / g * g + r with hi
          have iL : i ≤ L := by
            have := Nat.div_add_mod' L g
            have := t.1
            dsimp only at this
            omega
          have iq : q ≤ i := by
            have := Nat.div_add_mod' L g
            have := Nat.mod_lt L g0
            omega
          have ir : i % g = r := by
            rw [hi, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
          have nT : (l, (lp r - q) % g) ∉ T := fun m => hR' (mem_image.mpr ⟨_, m, by
            rw [hshift]; exact Prod.ext rfl ((relQ (lp r) lq _ rfl).symm.trans p3)⟩)
          have rr : (i - q) % g = (lp r - q) % g := by
            refine relQ' i iq _ (Nat.mod_lt _ g0) ?_
            rw [ir, ← relQ (lp r) lq _ rfl, p3]
          have Dc := Tk l _ (Nat.mod_lt _ g0) nT
          have d1 := (Dc (i - q) (by omega) rr).1
          have d2 := (Dc (i - q) (by omega) rr).2
          have d3 := (Dc (lp r - q) (by omega) rfl).2
          rw [d3]
          have c1 : ab C l i = 0 := t.2.2.2.2.1
          have c2 : ab C' l i = 0 := t.2.2.2.2.2
          have g4 := four l i iq iL
          rw [g4.1] at c1
          rw [g4.2.1] at c2
          rw [g4.2.2.1] at d1
          rw [g4.2.2.2] at d2
          have bin : 0 ≤ min (ab F l i) (ab G l i) := by
            have a := ab_bin hF l (i := i) (by omega)
            have b := ab_bin hG l (i := i) (by omega)
            omega
          have nwz' : ¬ ((l, i) = z ∧ (l, i) = w) := fun e => nwz (e.2.symm.trans e.1)
          have e0 := And.intro d1 d2
          split_ifs at c1 c2 e0 <;> first
            | omega
            | exact absurd ⟨by assumption, by assumption⟩ nwz'
        rw [head, tail, sub_zero]
      next hm =>
        rw [mem_union, not_or] at hm
        have o := outside l r hr hm.1 hm.2
        rw [(o r (by omega) (Nat.mod_eq_of_lt hr)).1, (o (lp r) p2 p3).1, sub_self]
    -- the two windows
    have win : ∑ r ∈ range g, ∑ l ∈ ({.X, .Y} : Finset Label), (ab F l r - ab F l (lp r))
        = 2 := by
      have H : ∀ (E : Diagram) (c : ℕ), wordHeight (wordX E) (wordY E) c
          = ∑ i ∈ range (c + 1), (ab E .X i + ab E .Y i - 1) := fun E c =>
        sum_congr rfl fun i _ => by simp only [ab, SkewRestorationClock.Words.support]; ring
      have first : ∑ r ∈ range g, (ab F .X r + ab F .Y r - 1) = 1 := by
        have h : wordHeight (wordX C) (wordY C) (g - 1) = 1 := cutC
        rw [H, show g - 1 + 1 = g by omega] at h
        refine Eq.trans ?_ h
        refine sum_congr rfl fun r hr => ?_
        have := mem_range.mp hr
        rw [(firstF .X r this).1, (firstF .Y r this).1]
      have last : ∑ r ∈ range g, (ab F .X (lp r) + ab F .Y (lp r) - 1) = -1 := by
        have perm : ∑ r ∈ range g, (ab F .X (lp r) + ab F .Y (lp r) - 1)
            = ∑ t ∈ range g, (ab D' .X (L - g + 1 + t) + ab D' .Y (L - g + 1 + t) - 1) := by
          have val : ∀ r ∈ range g, q + (L - g + 1) ≤ lp r := fun r hr => by
            have := lp1 r (mem_range.mp hr)
            omega
          refine sum_bij (fun r _ => lp r - q - (L - g + 1)) (fun r hr => ?_)
            (fun a ha b hb e => ?_) (fun t ht => ?_) (fun r hr => ?_)
          · have := lp1 r (mem_range.mp hr)
            have := val r hr
            exact mem_range.mpr (by omega)
          · have e' : lp a = lp b := by
              have := val a ha
              have := val b hb
              omega
            rw [← (lp1 a (mem_range.mp ha)).2.2, ← (lp1 b (mem_range.mp hb)).2.2, e']
          · have tg := mem_range.mp ht
            set j := q + (L - g + 1 + t) with hj
            refine ⟨j % g, mem_range.mpr (Nat.mod_lt _ g0), ?_⟩
            have p := lp1 (j % g) (Nat.mod_lt _ g0)
            have : lp (j % g) = j := by
              have d : g ∣ (if j ≤ lp (j % g) then lp (j % g) - j else j - lp (j % g)) := by
                split
                · exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq p.2.2)
                · exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq p.2.2.symm)
              have := Nat.eq_zero_of_dvd_of_lt d (by split <;> omega)
              split at this <;> omega
            omega
          · have p := lp1 r (mem_range.mp hr)
            have v := val r hr
            have e : L - g + 1 + (lp r - q - (L - g + 1)) = lp r - q := by omega
            rw [e, (lastF .X (lp r) p.1 p.2.1).1, (lastF .Y (lp r) p.1 p.2.1).1]
        rw [perm]
        have h0 : wordHeight (wordX D') (wordY D') L = 0 := by
          have := (closedWord_wordX_wordY hD').height_span
          rwa [show span D' = L from rD'.1] at this
        have h1' : wordHeight (wordX D') (wordY D') (L - g) = 1 := cutD'
        rw [H, show L + 1 = (L - g + 1) + g by omega, sum_range_add] at h0
        rw [H] at h1'
        omega
      have split : ∀ r, ∑ l ∈ ({.X, .Y} : Finset Label), (ab F l r - ab F l (lp r))
          = (ab F .X r + ab F .Y r - 1) - (ab F .X (lp r) + ab F .Y (lp r) - 1) := fun r => by
        rw [sum_pair (by decide)]; ring
      simp only [split]
      rw [sum_sub_distrib, first, last]
      rfl
    have count : ∑ r ∈ range g, ∑ l ∈ ({.X, .Y} : Finset Label), (ab F l r - ab F l (lp r))
        = ((S ∪ R).card : ℤ) := by
      have sub : S ∪ R ⊆ ({.X, .Y} : Finset Label) ×ˢ range g := by
        intro v hv
        have l2 : v.1 ∈ ({.X, .Y} : Finset Label) := by cases v.1 <;> simp
        rcases mem_union.mp hv with h | h
        · exact mem_product.mpr ⟨l2, mem_range.mpr (Sv v h).2.1⟩
        · obtain ⟨t, -, rfl⟩ := mem_image.mp h
          exact mem_product.mpr ⟨l2, mem_range.mpr (Nat.mod_lt _ g0)⟩
      rw [sum_comm, ← sum_product']
      rw [sum_congr rfl fun v hv => values v.1 v.2 (mem_range.mp (mem_product.mp hv).2),
        sum_boole]
      congr 1
      refine congrArg card (Subset.antisymm (fun v hv => ?_) fun v hv => ?_)
      · exact (mem_filter.mp hv).2
      · exact mem_filter.mpr ⟨sub hv, hv⟩
    rw [win] at count
    omega
  have RS : ∀ v ∈ R, v ∈ S := by
    have e : S = S ∪ R := eq_of_subset_of_card_le subset_union_left (by omega)
    exact fun v hv => e ▸ mem_union_right _ hv
  refine ⟨(hN ▸ hs.symm), S, Sc.le, fun l r hr hv => ?_⟩
  have o := outside l r hr hv fun h => hv (RS _ h)
  have toWord : ∀ (i : ℕ), i ≤ N → i % g = r →
      word (wordX F) (wordY F) l i = word (wordX C) (wordY C) l r ∧
        word (wordX G) (wordY G) l i = word (wordX C) (wordY C) l r := by
    intro i hi hir
    have h := o i hi hir
    cases l <;> simp only [ab, SkewRestorationClock.Words.support] at h <;> simp only [word] <;>
      omega
  exact ⟨_, fun i hi hir => toWord i hi hir⟩

end SkewExistenceAyb.Induction
