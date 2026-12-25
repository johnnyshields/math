/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.SlotCounts

/-!
# `subsec:relocation`: the second property of oriented words

When the two variable slots carry different labels, the fixed part of each label is not constant:
otherwise the complemented reflected swap preserves the template, so the word and the turned mate
agree below the pitch, against the orientation.  In particular such a pitch is at least three.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words Finset

private abbrev sv (A : Diagram) (l : Label) (i : ℕ) : ℤ :=
  SkewRestorationClock.Words.support (wordX A) (wordY A) l i

private theorem sv_bin {A : Diagram} (hA : IsConnectedSkew A) (l : Label) {i : ℕ}
    (hi : i ≤ span A) : sv A l i = 0 ∨ sv A l i = 1 :=
  support_binary (closedWord_wordX_wordY hA) l hi

private theorem sv_word {A B : Diagram} {i j : ℕ} (h : ∀ l, sv A l i = sv B l j) :
    wordX A i = wordX B j ∧ wordY A i = wordY B j := by
  have hX := h .X
  have hY := h .Y
  simp only [sv, SkewRestorationClock.Words.support] at hX hY
  exact ⟨by omega, hY⟩

/-- The common outer of a pair with both variable slots on one label (the mixed marks): charts at
the template pitch with one marked inner and coequal outers.  This is what the first property
needs there; it is not proved. -/
def MixedCommonOuterStatement : Prop :=
  ∀ (C D : Diagram) (f : ℕ), IsNonrotationPair C D → 2 ≤ f → f ≤ span C / 2 →
    CommonTemplate f C D →
    (∃ (l : Label) (a b : ℕ), diagramVariesSet C f = {(l, a), (l, b)}) →
    ∃ χ χ' : Chart, χ.IsProperLegal ∧ χ'.IsProperLegal ∧ χ.IsChartOf C ∧ χ'.IsChartOf D ∧
      χ.period = f ∧ χ'.ω = χ.ω ∧ cellSchur χ.D = cellSchur χ'.D

/-- **The second property**: the fixed part of each label of an oriented word with ordinary slots
is not constant. -/
theorem not_constant_fixed {C : Diagram} (hC : IsConnectedSkew C) {f : ℕ}
    (ho : IsOrientedWord C hC f) (hord : OrdinarySlots C f) (l : Label) (z : ℤ) :
    ¬ ∀ i ≤ span C, (l, i % f) ∉ diagramVariesSet C f → sv C l i = z := by
  intro hz
  obtain ⟨hf2, hfN, D, hD, hn, ht, hlag⟩ := ho
  set N := span C with hN
  set M := N / f with hM
  set w := N % f with hw
  have hwf : w < f := Nat.mod_lt _ (by omega)
  have hNM : N = M * f + w := (Nat.div_add_mod' N f).symm
  have hM2 : 2 ≤ M := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have h2f : 2 * f ≤ N := by
    have : 2 * f ≤ M * f := Nat.mul_le_mul_right f hM2
    omega
  have hsD : span D = N := (coequal_invariants hC hD hn.coequal).1.symm
  have hVC := ht.card_variesSet_le
  have hVD := ht.symm.card_variesSet_le
  obtain ⟨⟨cC, vC, hcut, -⟩, -⟩ := two_positions hC hf2 hM2 hwf (hN ▸ hNM) hVC
  obtain ⟨⟨cD, vD, -, -⟩, -⟩ := two_positions hD hf2 hM2 hwf (hsD ▸ hNM) hVD
  obtain ⟨-, S, hS, hc⟩ := ht
  have inS : ∀ (E : Diagram), (span E = N) →
      (∀ (l : Label) (r : ℕ), r < f → (l, r) ∉ S → ∃ c : ℤ, ∀ i ≤ N, i % f = r →
        word (wordX E) (wordY E) l i = c) → diagramVariesSet E f ⊆ S := by
    intro E hE hcE v hv
    obtain ⟨hr, hvar⟩ := mem_variesSet.mp hv
    by_contra hvS
    obtain ⟨c, hc'⟩ := hcE v.1 v.2 hr hvS
    refine not_varies_iff.mpr (fun i j hi hj hir hjr => ?_) hvar
    rw [hc' i (by omega) hir, hc' j (by omega) hjr]
  have eC : diagramVariesSet C f = S :=
    eq_of_subset_of_card_le (inS C rfl fun l r hr hv => by
      obtain ⟨c, hc⟩ := hc l r hr hv
      exact ⟨c, fun i hi hir => (hc i hi hir).1⟩) (by omega)
  have eD : diagramVariesSet D f = S :=
    eq_of_subset_of_card_le (inS D hsD fun l r hr hv => by
      obtain ⟨c, hc⟩ := hc l r hr hv
      exact ⟨c, fun i hi hir => (hc i hi hir).2⟩) (by omega)
  -- fixed residues carry the same values on the two words
  have same : ∀ (m : Label) (i : ℕ), i ≤ N → (m, i % f) ∉ S → sv D m i = sv C m i := by
    intro m i hi hm
    obtain ⟨c, hc⟩ := hc m (i % f) (Nat.mod_lt _ (by omega)) hm
    have w1 := (hc i hi rfl).1
    have w2 := (hc i hi rfl).2
    cases m <;> simp only [word] at w1 w2 <;>
      simp only [sv, SkewRestorationClock.Words.support, w1, w2]
  -- the slot of each label
  obtain ⟨a, b, hab⟩ := hord
  have slot : ∀ m : Label, ∃ r, ∀ r', (m, r') ∈ S ↔ r' = r := by
    intro m
    cases m
    · exact ⟨a, fun r' => by rw [← eC, hab]; simp⟩
    · exact ⟨b, fun r' => by rw [← eC, hab]; simp⟩
  have inV : ∀ (m : Label) (r : ℕ), (m, r) ∈ S → (m, r) ∈ diagramVariesSet C f :=
    fun m r h => eC ▸ h
  have start : ∀ (m : Label) (r : ℕ), (m, r) ∈ S → r ≤ w ∧ sv C m r = 1 ∧
      sv C m (M * f + r) = 0 := fun m r h => vC _ (inV m r h)
  have startD : ∀ (m : Label) (r : ℕ), (m, r) ∈ S → sv D m (M * f + r) = 0 := fun m r h =>
    (vD (m, r) (eD ▸ h)).2.2
  have head : ∀ (E : Diagram) (m : Label), sv E m 0 = 1 := by
    intro E m
    cases m <;> simp [sv, SkewRestorationClock.Words.support, wordX_zero, wordY_zero]
  have cap : ∀ (E : Diagram), IsConnectedSkew E → span E = N → ∀ m : Label, sv E m N = 0 := by
    intro E hE hs m
    have c := (closedWord_wordX_wordY hE).cap_span
    rw [hs] at c
    cases m <;> simp [sv, SkewRestorationClock.Words.support, c.1, c.2]
  have modf : ∀ r < f, r % f = r := fun r h => Nat.mod_eq_of_lt h
  have Nmod : N % f = w := hw.symm
  -- the first period has `f + 1` occupied labeled sites
  have period : ∑ i ∈ range f, sv C .X i + ∑ i ∈ range f, sv C .Y i = f + 1 := by
    have h1 : wordHeight (wordX C) (wordY C) (f - 1) = 1 := hcut
    unfold wordHeight at h1
    rw [show f - 1 + 1 = f by omega] at h1
    have : ∑ i ∈ range f, sv C .X i + ∑ i ∈ range f, sv C .Y i
        = ∑ i ∈ range f, ((wordY C i - wordX C i) + 1) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by
        simp only [sv, SkewRestorationClock.Words.support]; ring
    rw [this, sum_add_distrib, h1, sum_const, card_range]
    ring
  -- an empty label at slot `0` and a full label at slot `w`
  have shape : ∃ e u : Label, e ≠ u ∧ (∀ r, (e, r) ∈ S ↔ r = 0) ∧ (∀ r, (u, r) ∈ S ↔ r = w) ∧
      (∀ i ≤ N, (e, i % f) ∉ S → sv C e i = 0) ∧ (∀ i ≤ N, (u, i % f) ∉ S → sv C u i = 1) := by
    obtain ⟨o, hlo⟩ : ∃ o : Label, l ≠ o := by
      cases l <;> [exact ⟨.Y, by simp⟩; exact ⟨.X, by simp⟩]
    have sumlo : ∑ i ∈ range f, sv C l i + ∑ i ∈ range f, sv C o i = f + 1 := by
      cases l <;> cases o <;> first | exact absurd rfl hlo | omega
    obtain ⟨p, hp⟩ := slot l
    obtain ⟨q, hq⟩ := slot o
    have hpS := (hp p).mpr rfl
    have hqS := (hq q).mpr rfl
    have hpw := (start _ _ hpS).1
    have hqw := (start _ _ hqS).1
    have fixedl : ∀ i ≤ N, (l, i % f) ∉ S → sv C l i = z := fun i hi h => hz i hi (eC ▸ h)
    have binC : ∀ (m : Label), ∀ i < f, sv C m i = 0 ∨ sv C m i = 1 := fun m i hi =>
      sv_bin hC m (by omega)
    -- the value `z` is `0` or `1`
    obtain ⟨r0, hr0, hr0p⟩ : ∃ r < f, r ≠ p := by
      by_cases h : p = 0
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨0, by omega, Ne.symm h⟩
    have hz01 : z = 0 ∨ z = 1 := by
      have := fixedl r0 (by omega) (by rw [modf r0 hr0, hp]; exact hr0p)
      rw [← this]; exact binC l r0 hr0
    have off : ∀ i < f, i ≠ p → sv C l i = z := fun i hi h =>
      fixedl i (by omega) (by rw [modf i hi, hp]; exact h)
    have pf : p < f := by omega
    have split : ∑ i ∈ range f, sv C l i = sv C l p + (f - 1 : ℤ) * z := by
      rw [← add_sum_erase _ _ (mem_range.mpr pf),
        sum_congr rfl fun i hi => off i (mem_range.mp (mem_of_mem_erase hi)) (ne_of_mem_erase hi),
        sum_const, card_erase_of_mem (mem_range.mpr pf), card_range, nsmul_eq_mul,
        Nat.cast_sub (by omega)]
      rfl
    have sp1 : sv C l p = 1 := (start _ _ hpS).2.1
    rcases hz01 with z0 | z1
    · -- `l` is empty
      have p0 : p = 0 := by
        by_contra h
        have := off 0 (by omega) (Ne.symm h)
        rw [head, z0] at this
        exact one_ne_zero this
      have So : ∑ i ∈ range f, sv C o i = f := by
        rw [split, sp1, z0, mul_zero, add_zero] at sumlo
        omega
      have full : ∀ i < f, sv C o i = 1 := by
        intro i hi
        by_contra h
        have h0 : sv C o i = 0 := by rcases binC o i hi with x | x <;> omega
        have := sum_le_sum (s := (range f).erase i) (f := sv C o) (g := fun _ => (1 : ℤ))
          fun j hj => by
            rcases binC o j (mem_range.mp (mem_of_mem_erase hj)) with x | x <;> omega
        rw [sum_const, card_erase_of_mem (mem_range.mpr hi), card_range] at this
        rw [← add_sum_erase _ _ (mem_range.mpr hi), h0, zero_add] at So
        simp only [nsmul_eq_mul, mul_one, Nat.cast_sub (show 1 ≤ f by omega),
          Nat.cast_one] at this
        omega
      have fullfix : ∀ i ≤ N, (o, i % f) ∉ S → sv C o i = 1 := by
        intro i hi h
        have hr : i % f < f := Nat.mod_lt _ (by omega)
        have nv : (o, i % f) ∉ diagramVariesSet C f := eC ▸ h
        have const := not_varies_iff.mp fun hc => nv (mem_variesSet.mpr ⟨hr, hc⟩)
        have := const i (i % f) hi (by have := Nat.mod_le i f; omega) rfl (Nat.mod_mod _ _)
        have e : sv C o i = sv C o (i % f) := by
          cases o <;> simp only [word] at this <;>
            simp only [sv, SkewRestorationClock.Words.support, this]
        rw [e]; exact full _ hr
      have qw : q = w := by
        by_contra h
        have := fullfix N le_rfl (by rw [Nmod, hq]; exact Ne.symm h)
        rw [cap C hC rfl] at this
        exact one_ne_zero this.symm
      exact ⟨l, o, hlo, fun r => by rw [hp, p0], fun r => by rw [hq, qw],
        fun i hi h => (fixedl i hi h).trans z0, fullfix⟩
    · -- `l` is full
      have pw : p = w := by
        by_contra h
        have := fixedl N le_rfl (by rw [Nmod, hp]; exact Ne.symm h)
        rw [cap C hC rfl, z1] at this
        exact zero_ne_one this
      have So : ∑ i ∈ range f, sv C o i = 1 := by
        rw [split, sp1, z1, mul_one] at sumlo
        omega
      have q0 : q = 0 := by
        by_contra h
        have sq : sv C o q = 1 := (start _ _ hqS).2.1
        have qf : q < f := by omega
        have sub : ({0, q} : Finset ℕ) ⊆ range f := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          exact mem_range.mpr (by omega)
        have := sum_le_sum_of_subset_of_nonneg (f := sv C o) sub fun x hx _ => by
          rcases binC o x (mem_range.mp hx) with y | y <;> omega
        rw [sum_pair (Ne.symm h), head, sq, So] at this
        omega
      have zeros : ∀ i < f, i ≠ 0 → sv C o i = 0 := by
        intro i hi h
        rcases binC o i hi with x | x
        · exact x
        have sub : ({0, i} : Finset ℕ) ⊆ range f := by
          intro y hy
          simp only [mem_insert, mem_singleton] at hy
          exact mem_range.mpr (by omega)
        have := sum_le_sum_of_subset_of_nonneg (f := sv C o) sub fun y hy _ => by
          rcases binC o y (mem_range.mp hy) with t | t <;> omega
        rw [sum_pair (Ne.symm h), head, x, So] at this
        omega
      have emptyfix : ∀ i ≤ N, (o, i % f) ∉ S → sv C o i = 0 := by
        intro i hi h
        have hr : i % f < f := Nat.mod_lt _ (by omega)
        have nv : (o, i % f) ∉ diagramVariesSet C f := eC ▸ h
        have const := not_varies_iff.mp fun hc => nv (mem_variesSet.mpr ⟨hr, hc⟩)
        have := const i (i % f) hi (by have := Nat.mod_le i f; omega) rfl (Nat.mod_mod _ _)
        have e : sv C o i = sv C o (i % f) := by
          cases o <;> simp only [word] at this <;>
            simp only [sv, SkewRestorationClock.Words.support, this]
        rw [e]
        refine zeros _ hr fun h0 => h ?_
        rw [h0, hq, q0]
      exact ⟨o, l, hlo.symm, fun r => by rw [hq, q0], fun r => by rw [hp, pw], emptyfix,
        fun i hi h => (fixedl i hi h).trans z1⟩
  obtain ⟨e, u, heu, se, su, fe, fu⟩ := shape
  -- the turned mate agrees with `C` below the pitch
  have hD' := isConnectedSkew_rotate hD
  have hsD' : span (rotate D) = N := by rw [span_rotate, hsD]
  have turned : ∀ (m m' : Label), m.swap = m' → ∀ i ≤ N,
      sv (rotate D) m i = 1 - sv D m' (N - i) := by
    intro m m' hm i hi
    have r := support_rotate hD (k := i) (by omega)
    rw [hsD] at r
    subst hm
    cases m
    exacts [r.2, r.1]
  have swapeu : e.swap = u ∧ u.swap = e := by
    cases e <;> cases u <;> first | exact absurd rfl heu | exact ⟨rfl, rfl⟩
  have modsub : ∀ i < f, (N - i) % f = if i ≤ w then w - i else f + w - i := by
    intro i hi
    split
    next h =>
      rw [show N - i = w - i + M * f by omega, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega)]
    next h =>
      have e1 : M * f = (M - 1) * f + f := by
        rw [Nat.sub_mul, Nat.one_mul]
        have : f ≤ M * f := Nat.le_mul_of_pos_left f (by omega)
        omega
      rw [show N - i = f + w - i + (M - 1) * f by omega, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega)]
  have agree : ∀ i < f, ∀ m, sv (rotate D) m i = sv C m i := by
    intro i hi m
    have hiN : i ≤ N := by omega
    have hm : m = e ∨ m = u := by
      cases m <;> cases e <;> cases u <;>
        first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl heu
    rcases hm with rfl | rfl
    · rw [turned m u swapeu.1 i hiN]
      by_cases h0 : i = 0
      · rw [h0, Nat.sub_zero, cap D hD hsD, head C]; rfl
      have hne : (u, (N - i) % f) ∉ S := by
        rw [su, modsub i hi]; split <;> omega
      have hne' : (m, i % f) ∉ S := by rw [modf i hi, se]; exact h0
      rw [same u (N - i) (Nat.sub_le _ _) hne, fu (N - i) (Nat.sub_le _ _) hne, fe i hiN hne']
      rfl
    · rw [turned m e swapeu.2 i hiN]
      by_cases hw' : i = w
      · have eS : (e, 0) ∈ S := (se 0).mpr rfl
        have uS : (m, w) ∈ S := (su w).mpr rfl
        rw [hw', show N - w = M * f + 0 by omega, startD e 0 eS, (start m w uS).2.1]
        rfl
      have hne : (e, (N - i) % f) ∉ S := by
        rw [se, modsub i hi]; split <;> omega
      have hne' : (m, i % f) ∉ S := by rw [modf i hi, su]; exact hw'
      rw [same e (N - i) (Nat.sub_le _ _) hne, fe (N - i) (Nat.sub_le _ _) hne, fu i hiN hne']
      rfl
  have words : ∀ k ≤ f - 1, wordX (rotate D) k = wordX C k ∧ wordY (rotate D) k = wordY C k :=
    fun k hk => sv_word (agree k (by omega))
  have eq := uA_eq_of_cut hC hD' (c := f - 1) (by omega) (by omega) hcut words
  obtain ⟨i, hi, hne⟩ := hlag
  exact hne (eq i (by omega))

/-- **An ordinary oriented pitch is at least three.** -/
theorem three_le_of_ordinary {C : Diagram} (hC : IsConnectedSkew C) {f : ℕ}
    (ho : IsOrientedWord C hC f) (hord : OrdinarySlots C f) : 3 ≤ f := by
  have hf := ho.1
  by_contra h
  have f2 : f = 2 := by omega
  obtain ⟨a, b, hab⟩ := hord
  have ha : a < 2 := by
    have : (Label.X, a) ∈ diagramVariesSet C f := by rw [hab]; simp
    have := (mem_variesSet.mp this).1
    omega
  refine not_constant_fixed hC ho ⟨a, b, hab⟩ .X (sv C .X (1 - a)) fun i hi hv => ?_
  have hr : i % f < f := Nat.mod_lt _ (by omega)
  have hia : i % f = 1 - a := by
    have : i % f ≠ a := fun e => hv (by rw [e, hab]; simp)
    omega
  have const := not_varies_iff.mp fun hc => hv (mem_variesSet.mpr ⟨hr, hc⟩)
  have h1 : 1 - a ≤ span C := by have := ho.2.1; omega
  have := const i (1 - a) hi h1 rfl (by rw [hia, Nat.mod_eq_of_lt (by omega)])
  simp only [word] at this
  simp only [sv, SkewRestorationClock.Words.support, this]

end SkewExistenceAyb.Induction
