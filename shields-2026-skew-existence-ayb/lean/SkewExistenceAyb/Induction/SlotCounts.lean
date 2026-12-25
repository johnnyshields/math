/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.Relocation

/-!
# `subsec:relocation`: the first property of oriented words

When the two variable slots of an oriented word carry different labels, each variable string has at
least two zeros and two ones: otherwise the label counts force both strings, on the word and on its
mate alike, and the pair is literal.  Hence the word takes every value twice on each residue class,
and the case `f | e` of the relocation claim follows.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words Finset

private abbrev sp (A : Diagram) (l : Label) (i : ℕ) : ℤ :=
  SkewRestorationClock.Words.support (wordX A) (wordY A) l i

private theorem sp_bin {A : Diagram} (hA : IsConnectedSkew A) (l : Label) {i : ℕ}
    (hi : i ≤ span A) : sp A l i = 0 ∨ sp A l i = 1 :=
  support_binary (closedWord_wordX_wordY hA) l hi

/-- The number of occupied positions of a label is a Schur invariant. -/
theorem sum_support_eq {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (h : cellSchur A = cellSchur B) (l : Label) :
    ∑ i ∈ range (span A + 1), sp A l i = ∑ i ∈ range (span A + 1), sp B l i := by
  obtain ⟨hs, -, hX, hY⟩ := coequal_invariants hA hB h
  have count : ∀ C : Diagram, IsConnectedSkew C → span C = span A →
      ∑ i ∈ range (span A + 1), sp C l i =
        match l with
        | .Y => ((boundaryY C).card : ℤ)
        | .X => (span A + 1 : ℤ) - (boundaryX C).card := by
    intro C hC hsC
    have bin : ∀ (w : ℕ → ℤ), (∀ i ∈ range (span A + 1), w i = 0 ∨ w i = 1) →
        ∑ i ∈ range (span A + 1), w i
          = (((range (span A + 1)).filter fun i => w i = 1).card : ℤ) := by
      intro w hw
      rw [card_filter]
      push_cast
      exact sum_congr rfl fun i hi => by rcases hw i hi with e | e <;> simp [e]
    have cw := closedWord_wordX_wordY hC
    have bX : ∀ i ∈ range (span A + 1), wordX C i = 0 ∨ wordX C i = 1 := fun i hi =>
      (cw.binary_le (by have := mem_range.mp hi; omega)).1
    have bY : ∀ i ∈ range (span A + 1), wordY C i = 0 ∨ wordY C i = 1 := fun i hi =>
      (cw.binary_le (by have := mem_range.mp hi; omega)).2
    cases l
    · simp only [sp, SkewRestorationClock.Words.support, sum_sub_distrib, sum_const, card_range,
        nsmul_eq_mul, mul_one, boundaryX, hsC, bin _ bX]
      push_cast; ring
    · simp only [sp, SkewRestorationClock.Words.support, boundaryY, hsC, bin _ bY]
  rw [count A hA rfl, count B hB hs.symm]
  cases l
  · change (span A + 1 : ℤ) - (boundaryX A).card = (span A + 1 : ℤ) - (boundaryX B).card
    rw [hX]
  · change ((boundaryY A).card : ℤ) = (boundaryY B).card
    rw [hY]

/-- The sum over `[0, M f + w]` splits into the sites of a residue `a <= w` and the rest. -/
private theorem sum_split {f M w a : ℕ} (hw : w < f) (ha : a ≤ w) (u : ℕ → ℤ) :
    ∑ i ∈ range (M * f + w + 1), u i
      = ∑ j ∈ range (M + 1), u (j * f + a)
        + ∑ i ∈ (range (M * f + w + 1)).filter (fun i => ¬ i % f = a), u i := by
  have hf : 0 < f := by omega
  have e : (range (M * f + w + 1)).filter (fun i => i % f = a)
      = (range (M + 1)).image (fun j => j * f + a) := by
    ext i
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hi, hr⟩
      have h1 : i / f * f + a = i := hr ▸ Nat.div_add_mod' i f
      refine ⟨i / f, ?_, h1⟩
      by_contra hc
      have : (M + 1) * f ≤ i / f * f := Nat.mul_le_mul_right f (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    · rintro ⟨j, hj, rfl⟩
      have : j * f ≤ M * f := Nat.mul_le_mul_right f (by omega)
      refine ⟨by omega, ?_⟩
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [← sum_filter_add_sum_filter_not (range (M * f + w + 1)) (fun i => i % f = a), e,
    sum_image]
  intro x _ y _ h
  have : x * f = y * f := by simpa using h
  exact Nat.eq_of_mul_eq_mul_right hf this

/-- A binary string from `1` to `0` with one `1`, or with `M` ones, is determined. -/
theorem string_unique {M : ℕ} {u v : ℕ → ℤ} (hu : ∀ j ≤ M, u j = 0 ∨ u j = 1)
    (hv : ∀ j ≤ M, v j = 0 ∨ v j = 1) (u0 : u 0 = 1) (v0 : v 0 = 1) (uM : u M = 0) (vM : v M = 0)
    (hs : ∑ j ∈ range (M + 1), u j = ∑ j ∈ range (M + 1), v j)
    (hn : ∑ j ∈ range (M + 1), u j = 1 ∨ ∑ j ∈ range (M + 1), u j = M) :
    ∀ j ≤ M, u j = v j := by
  intro j hj
  have key : ∀ w : ℕ → ℤ, (∀ j ≤ M, w j = 0 ∨ w j = 1) → w 0 = 1 → w M = 0 →
      (∑ j ∈ range (M + 1), w j = 1 → ∀ j ≤ M, w j = if j = 0 then 1 else 0) ∧
      (∑ j ∈ range (M + 1), w j = M → ∀ j ≤ M, w j = if j = M then 0 else 1) := by
    intro w hw w0 wM
    constructor
    · intro h j hj
      split
      next e => rw [e, w0]
      next e =>
        rcases hw j hj with h0 | h1
        · exact h0
        have sub : ({0, j} : Finset ℕ) ⊆ range (M + 1) := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          exact mem_range.mpr (by omega)
        have := sum_le_sum_of_subset_of_nonneg (f := w) sub fun x hx _ => by
          have := mem_range.mp hx
          rcases hw x (by omega) with a | a <;> omega
        rw [sum_pair (Ne.symm e), w0, h1, h] at this
        omega
    · intro h j hj
      split
      next e => rw [e, wM]
      next e =>
        rcases hw j hj with h0 | h1
        swap
        · exact h1
        have c : ∑ j ∈ range (M + 1), (1 - w j) = 1 := by
          rw [sum_sub_distrib, sum_const, card_range, h]
          ring
        have sub : ({j, M} : Finset ℕ) ⊆ range (M + 1) := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          exact mem_range.mpr (by omega)
        have := sum_le_sum_of_subset_of_nonneg (f := fun x => 1 - w x) sub fun x hx _ => by
          have := mem_range.mp hx
          rcases hw x (by omega) with a | a <;> omega
        rw [sum_pair e, h0, wM, c] at this
        omega
  rcases hn with h | h
  · rw [(key u hu u0 uM).1 h j hj, (key v hv v0 vM).1 (hs ▸ h) j hj]
  · rw [(key u hu u0 uM).2 h j hj, (key v hv v0 vM).2 (hs ▸ h) j hj]

/-- The two variable slots carry different labels (the ordinary marks). -/
def OrdinarySlots (C : Diagram) (f : ℕ) : Prop :=
  ∃ a b, diagramVariesSet C f = {(Label.X, a), (Label.Y, b)}

/-- **The first property, ordinary marks**: each variable string of an oriented word takes each
value at two sites at least. -/
theorem two_of_each {C : Diagram} (hC : IsConnectedSkew C) {f : ℕ} (ho : IsOrientedWord C hC f)
    (hord : OrdinarySlots C f) :
    3 * f ≤ span C ∧ ∀ v ∈ diagramVariesSet C f, ∀ z : ℤ, z = 0 ∨ z = 1 →
      ∃ i ≤ span C, ∃ j ≤ span C, i ≠ j ∧ i % f = v.2 ∧ j % f = v.2 ∧ sp C v.1 i = z ∧
        sp C v.1 j = z := by
  obtain ⟨hf2, hfN, D, hD, hn, ht, -⟩ := ho
  set N := span C with hN
  set M := N / f with hM
  set w := N % f with hw
  have hwf : w < f := Nat.mod_lt _ (by omega)
  have hNM : N = M * f + w := (Nat.div_add_mod' N f).symm
  have hM2 : 2 ≤ M := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hsD : span D = N := (coequal_invariants hC hD hn.coequal).1.symm
  have hVC := ht.card_variesSet_le
  have hVD := ht.symm.card_variesSet_le
  obtain ⟨⟨cC, vC, -, -⟩, χ, hχ, hch, hper, hwid, hMs, -⟩ :=
    two_positions hC hf2 hM2 hwf (hN ▸ hNM) hVC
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
  have sC : diagramVariesSet C f ⊆ S := inS C rfl fun l r hr hv => by
    obtain ⟨c, hc⟩ := hc l r hr hv
    exact ⟨c, fun i hi hir => (hc i hi hir).1⟩
  have sD : diagramVariesSet D f ⊆ S := inS D hsD fun l r hr hv => by
    obtain ⟨c, hc⟩ := hc l r hr hv
    exact ⟨c, fun i hi hir => (hc i hi hir).2⟩
  have eC : diagramVariesSet C f = S := eq_of_subset_of_card_le sC (by omega)
  have eD : diagramVariesSet D f = S := eq_of_subset_of_card_le sD (by omega)
  obtain ⟨a, b, hab⟩ := hord
  have ma : (Label.X, a) ∈ diagramVariesSet C f := by rw [hab]; simp
  have mb : (Label.Y, b) ∈ diagramVariesSet C f := by rw [hab]; simp
  have haw : a ≤ w := (vC _ ma).1
  have hbw : b ≤ w := (vC _ mb).1
  have site : ∀ r ≤ w, ∀ j ≤ M, j * f + r ≤ N := by
    intro r hr j hj
    have : j * f ≤ M * f := Nat.mul_le_mul_right f hj
    omega
  -- the outer heights: the two strings have `M + 1` ones together
  have total : ∑ j ∈ range (M + 1), sp C .X (j * f + a)
      + ∑ j ∈ range (M + 1), sp C .Y (j * f + b) = M + 1 := by
    obtain ⟨s, t, hph, -, -, hV, hports⟩ :=
      chart_phases hC hχ hch hper hwid hf2 hM2 hwf (hN ▸ hNM) hVC
    have cwD := closedWord_wordX_wordY hχ.1
    have h0 : wordHeight (wordX χ.D) (wordY χ.D) M = 0 := by rw [← hMs]; exact cwD.height_span
    have pair : ∀ j ≤ M, sp C .X (j * f + a) + sp C .Y (j * f + b)
        = 1 + (wordY χ.D j - wordX χ.D j) := by
      intro j hj
      have p := hports j hj
      rw [hab] at hV
      have m1 : (Label.X, a) ∈ portSlots χ.ω.case s t := by rw [← hV]; simp
      have m2 : (Label.Y, b) ∈ portSlots χ.ω.case s t := by rw [← hV]; simp
      cases hcase : χ.ω.case <;> rw [hcase] at p m1 m2 <;>
        simp only [PortEquations, portSlots, mem_insert, mem_singleton, Prod.mk.injEq,
          reduceCtorEq, false_and, true_and, or_false, false_or, or_self] at p m1 m2
      · obtain ⟨p1, p2⟩ := p
        subst m1 m2
        simp only [sp, SkewRestorationClock.Words.support, p1, p2]; ring
      · obtain ⟨p1, p2⟩ := p
        subst m1 m2
        simp only [sp, SkewRestorationClock.Words.support, p1, p2]; ring
    rw [← sum_add_distrib, sum_congr rfl fun j hj => pair j (by
      have := mem_range.mp hj; omega), sum_add_distrib, sum_const, card_range]
    unfold wordHeight at h0
    rw [h0]; simp
  -- the label counts
  have counts : ∀ (l : Label) (r : ℕ), r ≤ w → (l, r) ∈ S →
      (∀ r', (l, r') ∈ S → r' = r) →
      ∑ j ∈ range (M + 1), sp C l (j * f + r) = ∑ j ∈ range (M + 1), sp D l (j * f + r) := by
    intro l r hr hm huniq
    have e := sum_support_eq hC hD hn.coequal l
    rw [← hN, hNM, sum_split hwf hr, sum_split (M := M) hwf hr (fun i => sp D l i)] at e
    have rest : ∑ i ∈ (range (M * f + w + 1)).filter (fun i => ¬ i % f = r), sp C l i
        = ∑ i ∈ (range (M * f + w + 1)).filter (fun i => ¬ i % f = r), sp D l i := by
      refine sum_congr rfl fun i hi => ?_
      rw [mem_filter, mem_range] at hi
      have hnS : (l, i % f) ∉ S := fun h => hi.2 (huniq _ h)
      obtain ⟨c, hc⟩ := hc l (i % f) (Nat.mod_lt _ (by omega)) hnS
      have := hc i (by omega) rfl
      have w1 := this.1
      have w2 := this.2
      cases l <;> simp only [word] at w1 w2 <;>
        simp only [sp, SkewRestorationClock.Words.support, w1, w2]
    rw [rest] at e
    exact add_right_cancel e
  have uX : ∀ r', (Label.X, r') ∈ S → r' = a := by
    intro r' h
    rw [← eC, hab] at h
    simpa using h
  have uY : ∀ r', (Label.Y, r') ∈ S → r' = b := by
    intro r' h
    rw [← eC, hab] at h
    simpa using h
  have nX := counts .X a haw (eC ▸ ma) uX
  have nY := counts .Y b hbw (eC ▸ mb) uY
  -- ends of the strings
  have ends : ∀ (E : Diagram), (∀ v ∈ diagramVariesSet E f, v.2 ≤ w ∧
      support (wordX E) (wordY E) v.1 v.2 = 1 ∧
      support (wordX E) (wordY E) v.1 (M * f + v.2) = 0) → diagramVariesSet E f = S →
      ∀ v ∈ diagramVariesSet C f, sp E v.1 (0 * f + v.2) = 1 ∧ sp E v.1 (M * f + v.2) = 0 := by
    intro E hE eE v hv
    have := hE v (by rw [eE, ← eC]; exact hv)
    rw [Nat.zero_mul, Nat.zero_add]
    exact ⟨this.2.1, this.2.2⟩
  have cX := ends C vC eC _ ma
  have cY := ends C vC eC _ mb
  have dX := ends D vD eD _ ma
  have dY := ends D vD eD _ mb
  have bin : ∀ (E : Diagram), IsConnectedSkew E → span E = N → ∀ (l : Label), ∀ r ≤ w,
      ∀ j ≤ M, sp E l (j * f + r) = 0 ∨ sp E l (j * f + r) = 1 := fun E hE hsE l r hr j hj =>
    sp_bin hE l (by rw [hsE]; exact site r hr j hj)
  -- extreme counts make the pair literal
  have notext : ¬ ((∑ j ∈ range (M + 1), sp C .X (j * f + a)) = 1 ∨
      (∑ j ∈ range (M + 1), sp C .X (j * f + a)) = M) := by
    intro hx
    have hy : (∑ j ∈ range (M + 1), sp C .Y (j * f + b)) = 1 ∨
        (∑ j ∈ range (M + 1), sp C .Y (j * f + b)) = M := by omega
    have eqX := string_unique (bin C hC rfl .X a haw) (bin D hD hsD .X a haw) cX.1 dX.1 cX.2 dX.2
      nX hx
    have eqY := string_unique (bin C hC rfl .Y b hbw) (bin D hD hsD .Y b hbw) cY.1 dY.1 cY.2 dY.2
      nY hy
    have all : ∀ (l : Label), ∀ i ≤ N, sp C l i = sp D l i := by
      intro l i hi
      by_cases hm : (l, i % f) ∈ S
      · have key : ∀ r ≤ w, i % f = r → ∃ j ≤ M, j * f + r = i := by
          intro r hr e
          refine ⟨i / f, ?_, e ▸ Nat.div_add_mod' i f⟩
          exact Nat.div_le_div_right hi
        cases l
        · have e := uX _ hm
          obtain ⟨j, hj, hji⟩ := key a haw e
          rw [← hji]; exact eqX j hj
        · have e := uY _ hm
          obtain ⟨j, hj, hji⟩ := key b hbw e
          rw [← hji]; exact eqY j hj
      · obtain ⟨c, hc⟩ := hc l (i % f) (Nat.mod_lt _ (by omega)) hm
        have w1 := (hc i hi rfl).1
        have w2 := (hc i hi rfl).2
        cases l <;> simp only [word] at w1 w2 <;>
          simp only [sp, SkewRestorationClock.Words.support, w1, w2]
    have bX : boundaryX C = boundaryX D := by
      ext i
      simp only [boundaryX, mem_filter, mem_range, hsD, ← hN]
      refine and_congr_right fun hi => ?_
      have := all .X i (by omega)
      simp only [sp, SkewRestorationClock.Words.support] at this
      omega
    have bY : boundaryY C = boundaryY D := by
      ext i
      simp only [boundaryY, mem_filter, mem_range, hsD, ← hN]
      refine and_congr_right fun hi => ?_
      have := all .Y i (by omega)
      simp only [sp, SkewRestorationClock.Words.support] at this
      omega
    exact hn.not_same (eq_translate_of_boundary hC hD hsD.symm bX bY)
  -- at least one `1` and one `0` in each string
  have range1 : ∀ (l : Label) (r : ℕ), r ≤ w → sp C l (0 * f + r) = 1 → sp C l (M * f + r) = 0 →
      1 ≤ ∑ j ∈ range (M + 1), sp C l (j * f + r) ∧
        ∑ j ∈ range (M + 1), sp C l (j * f + r) ≤ M := by
    intro l r hr h0 h1
    have nn : ∀ j ∈ range (M + 1), 0 ≤ sp C l (j * f + r) ∧ sp C l (j * f + r) ≤ 1 := by
      intro j hj
      have := mem_range.mp hj
      rcases bin C hC rfl l r hr j (by omega) with e | e <;> omega
    constructor
    · have := single_le_sum (f := fun j => sp C l (j * f + r)) (fun j hj => (nn j hj).1)
        (mem_range.mpr (Nat.succ_pos M))
      omega
    · rw [sum_range_succ, h1, add_zero]
      have := sum_le_sum (s := range M) (f := fun j => sp C l (j * f + r)) (g := fun _ => (1 : ℤ))
        fun j hj => (nn j (mem_range.mpr (by have := mem_range.mp hj; omega))).2
      simpa using this
  have rx := range1 .X a haw cX.1 cX.2
  have ry := range1 .Y b hbw cY.1 cY.2
  have hM3 : 3 ≤ M := by omega
  refine ⟨?_, fun v hv z hz => ?_⟩
  · have : 3 * f ≤ M * f := Nat.mul_le_mul_right f hM3
    omega
  have two : ∀ (l : Label) (r : ℕ), r ≤ w → r < f →
      2 ≤ ∑ j ∈ range (M + 1), sp C l (j * f + r) →
      ∑ j ∈ range (M + 1), sp C l (j * f + r) + 1 ≤ M →
      ∃ i ≤ N, ∃ j ≤ N, i ≠ j ∧ i % f = r ∧ j % f = r ∧ sp C l i = z ∧ sp C l j = z := by
    intro l r hr hrf lo hi
    have count : 1 < ((range (M + 1)).filter fun j => sp C l (j * f + r) = z).card := by
      have e : ∑ j ∈ range (M + 1), sp C l (j * f + r)
          = (((range (M + 1)).filter fun j => sp C l (j * f + r) = 1).card : ℤ) := by
        rw [card_filter]
        push_cast
        refine sum_congr rfl fun j hj => ?_
        have := mem_range.mp hj
        rcases bin C hC rfl l r hr j (by omega) with e | e <;> simp [e]
      rcases hz with rfl | rfl
      · have split := card_filter_add_card_filter_not (s := range (M + 1))
          (fun j => sp C l (j * f + r) = 1)
        have eq0 : (range (M + 1)).filter (fun j => ¬ sp C l (j * f + r) = 1)
            = (range (M + 1)).filter fun j => sp C l (j * f + r) = 0 := by
          refine filter_congr fun j hj => ?_
          have := mem_range.mp hj
          rcases bin C hC rfl l r hr j (by omega) with e | e <;> simp [e]
        rw [eq0, card_range] at split
        omega
      · omega
    obtain ⟨j1, h1, j2, h2, hne⟩ := one_lt_card.mp count
    rw [mem_filter, mem_range] at h1 h2
    have m : ∀ j, (j * f + r) % f = r := fun j => by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrf]
    refine ⟨j1 * f + r, site r hr j1 (by omega), j2 * f + r, site r hr j2 (by omega),
      fun e => hne ?_, m j1, m j2, h1.2, h2.2⟩
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < f) (by omega)
  have lo : 2 ≤ ∑ j ∈ range (M + 1), sp C .X (j * f + a) ∧
      ∑ j ∈ range (M + 1), sp C .X (j * f + a) + 1 ≤ M ∧
      2 ≤ ∑ j ∈ range (M + 1), sp C .Y (j * f + b) ∧
      ∑ j ∈ range (M + 1), sp C .Y (j * f + b) + 1 ≤ M := by omega
  rw [hab, mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact two .X a haw (by omega) lo.1 lo.2.1
  · exact two .Y b hbw (by omega) lo.2.2.1 lo.2.2.2

/-- An oriented word with ordinary slots takes every value twice on each residue class. -/
theorem rich_of_ordinary {C : Diagram} (hC : IsConnectedSkew C) {f : ℕ}
    (ho : IsOrientedWord C hC f) (hord : OrdinarySlots C f) : Rich C f := by
  obtain ⟨h3, h2⟩ := two_of_each hC ho hord
  have hf : 2 ≤ f := ho.1
  intro l i hi
  have hr : i % f < f := Nat.mod_lt _ (by omega)
  by_cases hv : (l, i % f) ∈ diagramVariesSet C f
  · obtain ⟨j1, b1, j2, b2, hne, m1, m2, v1, v2⟩ := h2 _ hv (sp C l i) (sp_bin hC l hi)
    by_cases e : j1 = i
    · exact ⟨j2, b2, fun e' => hne (e.trans e'.symm), m2, v2⟩
    · exact ⟨j1, b1, e, m1, v1⟩
  · have const := not_varies_iff.mp fun hc => hv (mem_variesSet.mpr ⟨hr, hc⟩)
    obtain ⟨j, hj, hji, hjm⟩ : ∃ j ≤ span C, j ≠ i ∧ j % f = i % f := by
      by_cases h : i % f = i
      · refine ⟨i % f + f, by omega, by omega, ?_⟩
        rw [Nat.add_mod_right, Nat.mod_mod]
      · exact ⟨i % f, by omega, h, Nat.mod_mod _ _⟩
    refine ⟨j, hj, hji, hjm, ?_⟩
    have := const j i hj hi hjm rfl
    cases l <;> simp only [word] at this <;>
      simp only [SkewRestorationClock.Words.support, this]

/-- **The relocation claim for ordinary marks when one pitch divides the other.** -/
theorem relocation_ordinary_of_dvd {C C' : Diagram} (hC : IsConnectedSkew C)
    (hC' : IsConnectedSkew C') (hs : span C' = span C) {f e : ℕ} (ho : IsOrientedWord C hC f)
    (ho' : IsOrientedWord C' hC' e) (hord : OrdinarySlots C f) (hord' : OrdinarySlots C' e)
    (hfe : f ∣ e ∨ e ∣ f) {x y : Label × ℕ} (h1 : losses C C' ⊆ {x}) (h2 : losses C' C ⊆ {y}) :
    2 ≤ Nat.gcd f e ∧ CommonTemplate (Nat.gcd f e) C C' := by
  have r := rich_of_ordinary hC ho hord
  have r' := rich_of_ordinary hC' ho' hord'
  obtain ⟨hf, -, D, hD, -, ht, -⟩ := ho
  obtain ⟨he, -, D', hD', -, ht', -⟩ := ho'
  exact relocation_of_dvd hC hC' hs hf he hfe ht ht' r' r h1 h2

end SkewExistenceAyb.Induction
