/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.AbsoluteAssembly

/-!
# `subsec:absolute`: a literal edited comparison

With one comparison literal the other has at most two losses of each sign, which forces its
smaller-span chart to be direct.  With both literal the parents have a common template at the lag,
or are turns of one another when the lag is one.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words Finset

private abbrev al (A : Diagram) (l : Label) (i : ℕ) : ℤ :=
  SkewRestorationClock.Words.support (wordX A) (wordY A) l i

private theorem al_bin {A : Diagram} (hA : IsConnectedSkew A) (l : Label) {i : ℕ}
    (hi : i ≤ span A) : al A l i = 0 ∨ al A l i = 1 :=
  support_binary (closedWord_wordX_wordY hA) l hi

private theorem al_word {A B : Diagram} {l : Label} {i j : ℕ} (h : al A l i = al B l j) :
    word (wordX A) (wordY A) l i = word (wordX B) (wordY B) l j := by
  cases l <;> simp only [al, SkewRestorationClock.Words.support] at h <;> simp only [word] <;> omega

private theorem al_of_word {A B : Diagram} {l : Label} {i j : ℕ}
    (h : word (wordX A) (wordY A) l i = word (wordX B) (wordY B) l j) : al A l i = al B l j := by
  cases l <;> simp only [word] at h <;> simp only [al, SkewRestorationClock.Words.support, h]

/-- The varying residues of a word with pitch data are its two slots. -/
private theorem varies_eq {C : Diagram} {f : ℕ} {v1 v2 : Label × ℕ} (d : PitchData C f v1 v2) :
    diagramVariesSet C f = {v1, v2} := by
  have hf : 0 < f := by have := d.lt1; omega
  have vary : ∀ v, v = v1 ∨ v = v2 → v ∈ diagramVariesSet C f := by
    intro v hv
    have vs : v.2 < f := by
      rcases hv with h | h <;> rw [h]
      exacts [d.lt1, d.lt2]
    obtain ⟨i1, a1, -, -, -, m1, -, u1, -⟩ := d.two v hv 1 (Or.inr rfl)
    obtain ⟨i0, a0, -, -, -, m0, -, u0, -⟩ := d.two v hv 0 (Or.inl rfl)
    refine mem_variesSet.mpr ⟨vs, ?_⟩
    by_contra hc
    have const := not_varies_iff.mp hc i1 i0 a1 a0 m1 m0
    exact one_ne_zero (u1.symm.trans ((al_of_word const).trans u0))
  ext v
  rw [mem_insert, mem_singleton]
  constructor
  · intro h
    by_contra hv
    rw [not_or] at hv
    obtain ⟨hr, hvar⟩ := mem_variesSet.mp h
    refine not_varies_iff.mpr (fun i j hi hj hir hjr => ?_) hvar
    have := d.const v.1 i hi j hj (hir.trans hjr.symm)
      (by rw [hir]; exact hv.1) (by rw [hir]; exact hv.2)
    exact al_word this
  · exact fun h => vary v h

/-- **A nonrotation pair of smaller span with at most two losses of each sign has a direct common
template**: the turned reading is impossible. -/
theorem exists_direct_template (hMC : MixedCommonOuterStatement) {N : ℕ} (hE : OrientedBelow N)
    {A B : Diagram} (h : IsNonrotationPair A B) (hN : span A < N)
    (l1 : (losses A B).card ≤ 2) (l2 : (losses B A).card ≤ 2) :
    ∃ f, 2 ≤ f ∧ 2 * f ≤ span A ∧ CommonTemplate f A B := by
  obtain ⟨T, hT, f, hTr, hf, hfN, ht, hlag⟩ := hE (span A) hN A B h rfl
  have h2f : 2 * f ≤ span A := by omega
  rcases hTr with rfl | rfl
  · exact ⟨f, hf, h2f, ht⟩
  exfalso
  have hA := h.left
  have hB := h.right
  set L := span A with hL
  have hsB : span B = L := (coequal_invariants hA hB h.coequal).1.symm
  have hsT : span (rotate B) = L := by rw [span_rotate, hsB]
  have nT := isNonrotationPair_rotate_right h
  have lagAB : LagLt h.left hB f := by
    have e : uA (isConnectedSkew_rotate hT) = uA hB := uA_congr _ _ SkewGluing.rotate_rotate
    unfold LagLt at hlag ⊢
    rwa [e] at hlag
  have oA : IsOrientedWord A hA f := ⟨hf, hfN, _, hT, nT, ht, hlag⟩
  have nT' : IsNonrotationPair (rotate B) A := by
    refine ⟨hT, hA, nT.coequal.symm, fun ⟨v, hv⟩ => nT.not_same ⟨-v, ?_⟩,
      fun ⟨v, hv⟩ => nT.not_turn ⟨v, ?_⟩⟩
    · rw [hv, SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
    · have := congrArg SkewGluing.rotate hv
      rw [rotate_translate_eq, SkewGluing.rotate_rotate] at this
      rw [this, SkewGluing.translate_translate, add_neg_cancel, SkewGluing.translate_zero]
  have oT : IsOrientedWord (rotate B) hT f := by
    refine ⟨hf, by rw [hsT]; exact hfN, A, hA, nT', ht.symm, ?_⟩
    have := (lagLt_rotate_comm hA hT nT.coequal (b := f) (by omega)).mp hlag
    exact this
  obtain ⟨v1, v2, d⟩ := exists_pitchData_of_oriented hMC hA oA (ordinary_or_mixed hA oA)
  obtain ⟨w1, w2, d'⟩ := exists_pitchData_of_oriented hMC hT oT (ordinary_or_mixed hT oT)
  have VA := varies_eq d
  have VT := varies_eq d'
  obtain ⟨⟨cA, -, cut, -⟩, -⟩ := two_positions hA hf (M := L / f) (w := L % f)
    ((Nat.le_div_iff_mul_le (by omega)).mpr h2f) (Nat.mod_lt _ (by omega))
    (Nat.div_add_mod' L f).symm ht.card_variesSet_le
  obtain ⟨⟨cT, -⟩, -⟩ := two_positions hT hf (M := L / f) (w := L % f)
    ((Nat.le_div_iff_mul_le (by omega)).mpr h2f) (Nat.mod_lt _ (by omega))
    (hsT.trans (Nat.div_add_mod' L f).symm) ht.symm.card_variesSet_le
  obtain ⟨-, S, hS, hc⟩ := ht
  have inS : ∀ (E : Diagram), span E = L →
      (∀ (l : Label) (r : ℕ), r < f → (l, r) ∉ S → ∃ c : ℤ, ∀ i ≤ L, i % f = r →
        word (wordX E) (wordY E) l i = c) → diagramVariesSet E f ⊆ S := by
    intro E hEs hcE v hv
    obtain ⟨hr, hvar⟩ := mem_variesSet.mp hv
    by_contra hvS
    obtain ⟨c, hc'⟩ := hcE v.1 v.2 hr hvS
    refine not_varies_iff.mpr (fun i j hi hj hir hjr => ?_) hvar
    rw [hc' i (by omega) hir, hc' j (by omega) hjr]
  have eA : diagramVariesSet A f = S :=
    eq_of_subset_of_card_le (inS A rfl fun l r hr hv => by
      obtain ⟨c, hc⟩ := hc l r hr hv
      exact ⟨c, fun i hi hir => (hc i hi hir).1⟩) (by omega)
  have eT : diagramVariesSet (rotate B) f = S :=
    eq_of_subset_of_card_le (inS _ hsT fun l r hr hv => by
      obtain ⟨c, hc⟩ := hc l r hr hv
      exact ⟨c, fun i hi hir => (hc i hi hir).2⟩) (by omega)
  have Sd : S = {v1, v2} := eA.symm.trans VA
  have Se : S = {w1, w2} := eT.symm.trans VT
  have h3 : 3 * f ≤ L := d.three
  have fL : f ≤ L := by omega
  -- the constants off the slots
  have const : ∀ (l : Label), ∀ r < f, (l, r) ∉ S → ∀ i ≤ L, i % f = r →
      al A l i = al A l r ∧ al (rotate B) l i = al A l r := by
    intro l r hr hv i hi hir
    obtain ⟨c, hc⟩ := hc l r hr hv
    have p := hc i hi hir
    have q := hc r (by omega) (Nat.mod_eq_of_lt hr)
    exact ⟨al_of_word (p.1.trans q.1.symm), al_of_word (p.2.trans q.1.symm)⟩
  -- turning back
  have turn : ∀ (l : Label), ∀ i ≤ L, al B l i = 1 - al (rotate B) l.swap (L - i) := by
    intro l i hi
    have r := support_rotate hB (k := L - i) (by omega)
    rw [hsB, show L - (L - i) = i by omega] at r
    cases l
    · have := r.1
      change al (rotate B) .Y (L - i) = 1 - al B .X i at this
      change al B .X i = 1 - al (rotate B) .Y (L - i)
      omega
    · have := r.2
      change al (rotate B) .X (L - i) = 1 - al B .Y i at this
      change al B .Y i = 1 - al (rotate B) .X (L - i)
      omega
  have refl : ∀ i ≤ L, (L - i) % f = (L - i % f) % f := by
    intro i hi
    have e := Nat.mod_add_div i f
    have le : i % f ≤ L := (Nat.mod_le _ _).trans hi
    have : L - i % f = (L - i) + f * (i / f) := by omega
    rw [this, Nat.add_mul_mod_self_left]
  set tau : Label × ℕ → Label × ℕ := fun v => (v.1.swap, (L - v.2) % f) with htau
  have inv : ∀ v : Label × ℕ, v.2 < f → tau (tau v) = v := by
    intro v hv
    have e1 : v.1.swap.swap = v.1 := by cases v.1 <;> rfl
    have e2 : (L - (L - v.2) % f) % f = v.2 := by
      have a := refl v.2 (by omega)
      rw [Nat.mod_eq_of_lt hv] at a
      have b := refl (L - v.2) (by omega)
      rw [show L - (L - v.2) = v.2 by omega, Nat.mod_eq_of_lt hv] at b
      exact b.symm
    exact Prod.ext e1 e2
  have noself : ∀ v : Label × ℕ, tau v ≠ v := fun v e => by
    have := congrArg Prod.fst e
    cases hv : v.1 <;> simp [htau, hv, Label.swap] at this
  have Slt : ∀ v ∈ S, v.2 < f := fun v hv => by
    rw [← eA] at hv
    exact (mem_variesSet.mp hv).1
  have two : ∀ (E : Diagram) (a b : Label × ℕ), PitchData E f a b → S = {a, b} → span E = L →
      ∀ v ∈ S, ∀ z : ℤ, z = 0 ∨ z = 1 → ∃ i ≤ L, ∃ j ≤ L, i ≠ j ∧ i % f = v.2 ∧ j % f = v.2 ∧
        al E v.1 i = z ∧ al E v.1 j = z := by
    intro E a b dE e sE v hv z hz
    rw [e, mem_insert, mem_singleton] at hv
    obtain ⟨i, hi, j, hj, r⟩ := dE.two v hv z hz
    exact ⟨i, sE ▸ hi, j, sE ▸ hj, r⟩
  -- the disagreements of `A` and `B`
  set Δ := losses A B ∪ losses B A with hΔ
  have Δc : Δ.card ≤ 4 := (card_union_le _ _).trans (by omega)
  have memΔ : ∀ (l : Label), ∀ i ≤ L, al A l i ≠ al B l i → (l, i) ∈ Δ := by
    intro l i hi hne
    have a := al_bin hA l hi
    have b := al_bin hB l (i := i) (by omega)
    rcases a with a | a
    · exact mem_union_right _ (mem_losses.mpr ⟨by omega, by
        change al B l i = 1; omega, a⟩)
    · exact mem_union_left _ (mem_losses.mpr ⟨by omega, a, by change al B l i = 0; omega⟩)
  by_cases meet : ∃ s ∈ S, tau s ∈ S
  swap
  · -- disjoint from the reflected pair: too many disagreements
    push Not at meet
    have mv1 : v1 ∈ S := by rw [Sd]; simp
    have mv2 : v2 ∈ S := by rw [Sd]; simp
    have pair : ∀ σ : Label × ℕ, σ.2 < f → (σ ∈ S ∧ tau σ ∉ S) ∨ (σ ∉ S ∧ tau σ ∈ S) →
        ∃ i j, i ≠ j ∧ i % f = σ.2 ∧ j % f = σ.2 ∧ (σ.1, i) ∈ Δ ∧ (σ.1, j) ∈ Δ := by
      intro σ hσ hcase
      have t2 : (tau σ).2 < f := Nat.mod_lt _ (by omega)
      have cls : ∀ i ≤ L, i % f = σ.2 → (L - i) % f = (tau σ).2 := fun i hi e => by
        rw [refl i hi, e]
      rcases hcase with ⟨inS', out⟩ | ⟨out, inS'⟩
      · -- `B` is constant on the class, `A` varies
        set dv := 1 - al A (tau σ).1 (tau σ).2 with hdv
        have Bc : ∀ i ≤ L, i % f = σ.2 → al B σ.1 i = dv := fun i hi e => by
          rw [turn σ.1 i hi, show σ.1.swap = (tau σ).1 from rfl, hdv,
            (const (tau σ).1 (tau σ).2 t2 out (L - i) (Nat.sub_le _ _) (cls i hi e)).2]
        have dv01 : dv = 0 ∨ dv = 1 := by
          have := al_bin hA (tau σ).1 (i := (tau σ).2) (by omega)
          omega
        obtain ⟨i, hi, j, hj, ij, mi, mj, ai, aj⟩ := two A v1 v2 d Sd rfl σ inS' (1 - dv)
          (by omega)
        exact ⟨i, j, ij, mi, mj, memΔ _ i hi (by rw [ai, Bc i hi mi]; omega),
          memΔ _ j hj (by rw [aj, Bc j hj mj]; omega)⟩
      · -- `A` is constant on the class, `B` varies
        set c := al A σ.1 σ.2 with hcdef
        have c01 : c = 0 ∨ c = 1 := al_bin hA σ.1 (by omega)
        obtain ⟨i, hi, j, hj, ij, mi, mj, ti, tj⟩ := two (rotate B) w1 w2 d' Se hsT (tau σ) inS'
          c c01
        have back : ∀ k ≤ L, k % f = (tau σ).2 → (L - k) % f = σ.2 := fun k hk e => by
          rw [refl k hk, e]
          exact congrArg Prod.snd (inv σ hσ)
        have ev : ∀ k ≤ L, k % f = (tau σ).2 → al (rotate B) (tau σ).1 k = c →
            (σ.1, L - k) ∈ Δ := by
          intro k hk e tk
          refine memΔ _ _ (Nat.sub_le _ _) ?_
          have a := (const σ.1 σ.2 hσ out (L - k) (Nat.sub_le _ _) (back k hk e)).1
          rw [a, turn σ.1 (L - k) (Nat.sub_le _ _), show L - (L - k) = k by omega,
            show σ.1.swap = (tau σ).1 from rfl, tk, ← hcdef]
          omega
        exact ⟨L - i, L - j, fun e => ij (by omega), back i hi mi, back j hj mj,
          ev i hi mi ti, ev j hj mj tj⟩
    have t1 : tau v1 ∉ S := meet v1 mv1
    have t3 : tau v2 ∉ S := meet v2 mv2
    have v12 : v1 ≠ v2 := d.ne
    have tt1 : tau (tau v1) = v1 := inv v1 (Slt v1 mv1)
    have tl : (tau v1).2 < f := Nat.mod_lt _ (by omega)
    obtain ⟨i1, j1, n1, a1, b1, c1, e1⟩ := pair v1 (Slt v1 mv1) (Or.inl ⟨mv1, t1⟩)
    obtain ⟨i2, j2, n2, a2, b2, c2, e2⟩ := pair v2 (Slt v2 mv2) (Or.inl ⟨mv2, t3⟩)
    obtain ⟨i3, j3, n3, a3, b3, c3, e3⟩ := pair (tau v1) tl (Or.inr ⟨t1, by rw [tt1]; exact mv1⟩)
    have d13 : tau v1 ≠ v1 := noself v1
    have d23 : tau v1 ≠ v2 := fun e => t1 (e ▸ mv2)
    -- six distinct disagreements
    have sep : ∀ (σ ρ : Label × ℕ), σ ≠ ρ → ∀ i k : ℕ, i % f = σ.2 → k % f = ρ.2 →
        (σ.1, i) ≠ (ρ.1, k) := by
      intro σ ρ hne i k hi hk e
      have q1 := (Prod.mk.injEq _ _ _ _).mp e
      exact hne (Prod.ext q1.1 (by rw [← hi, ← hk, q1.2]))
    have six : ({(v1.1, i1), (v1.1, j1), (v2.1, i2), (v2.1, j2), ((tau v1).1, i3),
        ((tau v1).1, j3)} : Finset (Label × ℕ)).card = 6 := by
      have ne2 : ∀ (l : Label) (i j : ℕ), i ≠ j → (l, i) ≠ (l, j) := fun l i j h e =>
        h ((Prod.mk.injEq _ _ _ _).mp e).2
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
        card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · rw [mem_singleton]; exact ne2 _ _ _ n3
      · rw [mem_insert, mem_singleton, not_or]
        exact ⟨sep _ _ d23.symm _ _ b2 a3, sep _ _ d23.symm _ _ b2 b3⟩
      · rw [mem_insert, mem_insert, mem_singleton, not_or, not_or]
        exact ⟨ne2 _ _ _ n2, sep _ _ d23.symm _ _ a2 a3, sep _ _ d23.symm _ _ a2 b3⟩
      · rw [mem_insert, mem_insert, mem_insert, mem_singleton, not_or, not_or, not_or]
        exact ⟨sep _ _ v12 _ _ b1 a2, sep _ _ v12 _ _ b1 b2, sep _ _ d13.symm _ _ b1 a3,
          sep _ _ d13.symm _ _ b1 b3⟩
      · rw [mem_insert, mem_insert, mem_insert, mem_insert, mem_singleton, not_or, not_or,
          not_or, not_or]
        exact ⟨ne2 _ _ _ n1, sep _ _ v12 _ _ a1 a2, sep _ _ v12 _ _ a1 b2,
          sep _ _ d13.symm _ _ a1 a3, sep _ _ d13.symm _ _ a1 b3⟩
    have sub : ({(v1.1, i1), (v1.1, j1), (v2.1, i2), (v2.1, j2), ((tau v1).1, i3),
        ((tau v1).1, j3)} : Finset (Label × ℕ)) ⊆ Δ := by
      intro u hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have := card_le_card sub
    omega
  -- the pair of slots is its own reflection
  obtain ⟨s0, ms0, mt0⟩ := meet
  have closedS : ∀ σ ∈ S, tau σ ∈ S := by
    intro σ hσ
    have e : S = {s0, tau s0} := by
      refine (eq_of_subset_of_card_le ?_ ?_).symm
      · intro u hu
        rw [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl
        exacts [ms0, mt0]
      · rw [card_pair (noself s0).symm, ← eA]
        omega
    rw [e, mem_insert, mem_singleton] at hσ
    rcases hσ with rfl | rfl
    · exact mt0
    · rw [inv s0 (Slt s0 ms0)]; exact ms0
  have agree : ∀ (l : Label), ∀ r < f, (l, r) ∉ S → ∀ i ≤ L, i % f = r → al B l i = al A l i := by
    intro l r hr out
    have t2 : (tau (l, r)).2 < f := Nat.mod_lt _ (by omega)
    have out' : tau (l, r) ∉ S := fun h => out (by
      have := closedS _ h
      rwa [inv (l, r) hr] at this)
    set dv := 1 - al A (tau (l, r)).1 (tau (l, r)).2 with hdv
    have Bc : ∀ i ≤ L, i % f = r → al B l i = dv := fun i hi e => by
      rw [turn l i hi, show l.swap = (tau (l, r)).1 from rfl, hdv,
        (const (tau (l, r)).1 (tau (l, r)).2 t2 out' (L - i) (Nat.sub_le _ _)
          (by rw [refl i hi, e])).2]
    have Ac : ∀ i ≤ L, i % f = r → al A l i = al A l r := fun i hi e =>
      (const l r hr out i hi e).1
    intro i hi hir
    rw [Bc i hi hir, Ac i hi hir]
    by_contra hne
    have m : ∀ k ≤ 2, r + k * f ≤ L ∧ (r + k * f) % f = r ∧ (l, r + k * f) ∈ Δ := by
      intro k hk
      have : k * f ≤ 2 * f := Nat.mul_le_mul_right f hk
      have le : r + k * f ≤ L := by omega
      have md : (r + k * f) % f = r := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
      exact ⟨le, md, memΔ l _ le (by rw [Ac _ le md, Bc _ le md]; exact Ne.symm hne)⟩
    have rf : r ≤ L := by omega
    have a01 := al_bin hA l (i := r) rf
    have dv01 : dv = 0 ∨ dv = 1 := by
      have := al_bin hA (tau (l, r)).1 (i := (tau (l, r)).2) (by omega)
      omega
    -- three disagreements of one sign
    have one : ∀ (P Q : Diagram), al P l r = 1 → al Q l r = 0 → (∀ k ≤ 2, al P l (r + k * f) = 1 ∧
        al Q l (r + k * f) = 0) → span P = L → (losses P Q).card ≤ 2 → False := by
      intro P Q _ _ h sP hc'
      have sub : ({(l, r + 0 * f), (l, r + 1 * f), (l, r + 2 * f)} : Finset (Label × ℕ))
          ⊆ losses P Q := by
        intro u hu
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        all_goals
          refine mem_losses.mpr ⟨?_, (h _ (by omega)).1, (h _ (by omega)).2⟩
          omega
      have three : ({(l, r + 0 * f), (l, r + 1 * f), (l, r + 2 * f)}
          : Finset (Label × ℕ)).card = 3 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · rw [mem_singleton, Prod.mk.injEq]; omega
        · rw [mem_insert, mem_singleton, Prod.mk.injEq, Prod.mk.injEq]; omega
      have := card_le_card sub
      omega
    rcases a01 with a0 | a1
    · refine one B A (by rw [Bc r rf (Nat.mod_eq_of_lt hr)]; omega) a0 (fun k hk => ?_) hsB l2
      obtain ⟨le, md, -⟩ := m k hk
      exact ⟨by rw [Bc _ le md]; omega, by rw [Ac _ le md]; exact a0⟩
    · refine one A B a1 (by rw [Bc r rf (Nat.mod_eq_of_lt hr)]; omega) (fun k hk => ?_) rfl l1
      obtain ⟨le, md, -⟩ := m k hk
      exact ⟨by rw [Ac _ le md]; exact a1, by rw [Bc _ le md]; omega⟩
  -- the words agree below the pitch
  have words : ∀ k ≤ f - 1, wordX B k = wordX A k ∧ wordY B k = wordY A k := by
    intro k hk
    have kf : k < f := by omega
    have eq : ∀ l, al B l k = al A l k := by
      intro l
      by_cases hm : (l, k) ∈ S
      swap
      · exact agree l k kf hm k (by omega) (Nat.mod_eq_of_lt kf)
      have mA : (l, k) = v1 ∨ (l, k) = v2 := by
        rwa [Sd, mem_insert, mem_singleton] at hm
      have kw : k ≤ L % f := by
        rcases mA with e | e
        · have := d.le1; rw [← e] at this; exact this
        · have := d.le2; rw [← e] at this; exact this
      have a1 : al A l k = 1 := d.head (l, k) mA
      have mt : tau (l, k) ∈ S := closedS _ hm
      have mT : tau (l, k) = w1 ∨ tau (l, k) = w2 := by
        rwa [Se, mem_insert, mem_singleton] at mt
      have tail := d'.tail _ mT
      have res : (tau (l, k)).2 = L % f - k := by
        change (L - k) % f = L % f - k
        have e := Nat.mod_add_div L f
        have m := Nat.mod_lt L (show 0 < f by omega)
        rw [show L - k = (L % f - k) + f * (L / f) by omega, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega)]
      have site : L - k = L / f * f + (tau (l, k)).2 := by
        rw [res]
        have := Nat.div_add_mod' L f
        omega
      rw [turn l k (by omega), site, a1]
      have t0 : al (rotate B) l.swap (L / f * f + (tau (l, k)).2) = 0 := by
        have := tail
        rw [hsT] at this
        exact this
      rw [t0]; ring
    have X := eq .X
    have Y := eq .Y
    simp only [al, SkewRestorationClock.Words.support] at X Y
    exact ⟨by omega, Y⟩
  have eq := uA_eq_of_cut hA hB (c := f - 1) (by omega) (by omega) cut words
  obtain ⟨i, hi, hne⟩ := lagAB
  exact hne (eq i (by omega))

set_option maxHeartbeats 1600000 in
-- one proof term covering the three literal cases
/-- **`LiteralPhasesStatement`**, from the common outer for mixed marks and `lem:maximal`. -/
theorem literalPhases_of (hMC : MixedCommonOuterStatement) {N : ℕ}
    (hmax : MaximalPitchStatement N) : LiteralPhasesStatement N := by
  intro hE F G C D C' D' hn hN q hq x w y z hxw hyz h1 h2 hxy hyz' hzw _ rC rC' rD rD' hC hD
    hC' hD' eq1 eq2 lit
  have hF := hn.left
  have hG := hn.right
  obtain ⟨hq0, hqN, qx, wL, -⟩ :=
    edit_heights cutAtLag hF hG hn.coequal hq hxw hyz h1 h2 hxy hyz' hzw
  have hs : span F = span G := (coequal_invariants hF hG hn.coequal).1
  set L := span F - q with hL
  have bit : ∀ {A B : Diagram} {v : Label × ℕ}, v ∈ losses A B →
      al A v.1 v.2 = 1 ∧ al B v.1 v.2 = 0 := fun hv => (mem_losses.mp hv).2
  have mx := bit (h1 ▸ mem_insert_self x {w} : x ∈ losses F G)
  have mw := bit (h1 ▸ mem_insert_of_mem (mem_singleton_self w) : w ∈ losses F G)
  have my := bit (h2 ▸ mem_insert_self y {z} : y ∈ losses G F)
  have mz := bit (h2 ▸ mem_insert_of_mem (mem_singleton_self z) : z ∈ losses G F)
  have ne : ∀ {a b : Label × ℕ}, al F a.1 a.2 = 1 → al F b.1 b.2 = 0 → a ≠ b :=
    fun p r e => one_ne_zero (p.symm.trans (e ▸ r))
  have nxy : x ≠ y := ne mx.1 my.2
  have nxz : x ≠ z := ne mx.1 mz.2
  have nwy : w ≠ y := ne mw.1 my.2
  have nwz : w ≠ z := ne mw.1 mz.2
  have ov := fun (l : Label) (i : ℕ) (hi : i ≤ span F) =>
    (show al F l i = min (al F l i) (al G l i) + (if (l, i) = x then 1 else 0)
          + (if (l, i) = w then 1 else 0) ∧
        al G l i = min (al F l i) (al G l i) + (if (l, i) = y then 1 else 0)
          + (if (l, i) = z then 1 else 0) from
      support_eq_overlap hF hG hs hxw hyz h1 h2 l hi)
  have rem : ∀ (A E : Diagram) (v : Label × ℕ), IsRemoval A E v.1 v.2 L → al A v.1 v.2 = 1 →
      ∀ (l : Label), ∀ i ≤ L, al E l i = al A l i - if (l, i) = v then 1 else 0 := by
    intro A E v r hb l i hi
    obtain ⟨vl, vi⟩ := v
    have r' := r.2 i hi
    unfold al at hb ⊢
    simp only [Prod.mk.injEq] at hb ⊢
    cases l <;> cases vl <;>
      simp only [SkewRestorationClock.Words.support, r'.1, r'.2, removeX, removeY, reduceCtorEq,
        and_true, and_false, false_and, true_and, ite_false, sub_zero] at hb ⊢ <;>
      (split <;> first | omega | (subst_vars; omega))
  have add : ∀ (A E : Diagram) (v : Label × ℕ), IsAddition A E v.1 v.2 q L → al A v.1 v.2 = 0 →
      ∀ (l : Label), ∀ k ≤ L, al E l k = al A l (q + k) + if (l, q + k) = v then 1 else 0 := by
    intro A E v r hb l k hk
    obtain ⟨vl, vi⟩ := v
    have r' := r.2 k hk
    unfold al at hb ⊢
    simp only [Prod.mk.injEq] at hb ⊢
    cases l <;> cases vl <;>
      simp only [SkewRestorationClock.Words.support, r'.1, r'.2, addX, addY, reduceCtorEq,
        and_true, and_false, false_and, true_and, ite_false, add_zero] at hb ⊢ <;>
      (split <;> first | omega | (rename_i e; rw [e]; omega))
  have eC := rem F C w rC mw.1
  have eC' := rem G C' z rC' mz.1
  have eD := add G D x rD mx.2
  have eD' := add F D' y rD' my.2
  have sC : span C = L := rC.1
  have sC' : span C' = L := rC'.1
  have sD : span D = L := rD.1
  have sD' : span D' = L := rD'.1
  have LN : L < N := by omega
  have vC : ∀ (l : Label), ∀ i ≤ L,
      al C l i = min (al F l i) (al G l i) + (if (l, i) = x then 1 else 0) := by
    intro l i hi
    have a := eC l i hi
    have b := (ov l i (by omega)).1
    omega
  have vC' : ∀ (l : Label), ∀ i ≤ L,
      al C' l i = min (al F l i) (al G l i) + (if (l, i) = y then 1 else 0) := by
    intro l i hi
    have a := eC' l i hi
    have b := (ov l i (by omega)).2
    omega
  have vD : ∀ (l : Label), ∀ k ≤ L, al D l k = min (al F l (q + k)) (al G l (q + k))
      + (if (l, q + k) = y then 1 else 0) + (if (l, q + k) = z then 1 else 0)
      + (if (l, q + k) = x then 1 else 0) := by
    intro l k hk
    have a := eD l k hk
    have b := (ov l (q + k) (by omega)).2
    omega
  have vD' : ∀ (l : Label), ∀ k ≤ L, al D' l k = min (al F l (q + k)) (al G l (q + k))
      + (if (l, q + k) = x then 1 else 0) + (if (l, q + k) = w then 1 else 0)
      + (if (l, q + k) = y then 1 else 0) := by
    intro l k hk
    have a := eD' l k hk
    have b := (ov l (q + k) (by omega)).1
    omega
  -- a translate has the same masks
  have lit_eq : ∀ (A B : Diagram), IsConnectedSkew A → span A = L → IsTranslate A B →
      ∀ (l : Label), ∀ i ≤ L, al B l i = al A l i := by
    rintro A B hA sA ⟨v, rfl⟩ l i hi
    cases l <;> simp only [al, SkewRestorationClock.Words.support]
    · rw [wordX_translate hA v (by omega)]
    · rw [wordY_translate hA v (by omega)]
  have FM : FirstMarkBelow N := fun n hn' => (hE n hn').firstMarkAt
  have finish : ∀ g, 2 ≤ g → 2 * g ≤ L → CommonTemplate g F G →
      OrientedConclusion F G hn.left := by
    intro g g2 gL t
    obtain ⟨χ, hχ, hch, -⟩ := t.exists_chart hF g2 (by omega)
    exact orientedConclusion_of_chart hmax FM hn hN ⟨χ, hχ, Or.inl hch⟩
  -- one comparison literal: the other has a direct template
  have one : ∀ (A B : Diagram), IsNonrotationPair A B → span A = L → (losses A B).card ≤ 2 →
      (losses B A).card ≤ 2 → ∃ f S, 2 ≤ f ∧ 2 * f ≤ L ∧ S.card ≤ 2 ∧
      (∀ (l : Label), ∀ r < f, (l, r) ∉ S → ∃ c : ℤ, ∀ i ≤ L, i % f = r →
        al A l i = c ∧ al B l i = c) ∧
      (∀ (l : Label), ∀ i ≤ L, al A l i ≠ al B l i → (l, i % f) ∈ (S : Finset (Label × ℕ))) := by
    intro A B p sA l1 l2
    obtain ⟨f, hf, h2f, hsp, S, hS, hc⟩ :=
      exists_direct_template hMC hE p (by omega) l1 l2
    have c' : ∀ (l : Label), ∀ r < f, (l, r) ∉ S → ∃ c : ℤ, ∀ i ≤ L, i % f = r →
        al A l i = c ∧ al B l i = c := by
      intro l r hr hv
      obtain ⟨c, hc⟩ := hc l r hr hv
      by_cases hrL : r ≤ L
      swap
      · exact ⟨0, fun i hi e => absurd ((e ▸ Nat.mod_le i f).trans hi) hrL⟩
      have q0 := hc r (by omega) (Nat.mod_eq_of_lt hr)
      refine ⟨al A l r, fun i hi e => ?_⟩
      have p0 := hc i (by omega) e
      exact ⟨al_of_word (p0.1.trans q0.1.symm), al_of_word (p0.2.trans q0.1.symm)⟩
    refine ⟨f, S, hf, sA ▸ h2f, hS, c', fun l i hi hne => ?_⟩
    by_contra h
    obtain ⟨c, hc⟩ := c' l (i % f) (Nat.mod_lt _ (by omega)) h
    have := hc i hi rfl
    exact hne (this.1.trans this.2.symm)
  -- templates for the two relocations from a slot set carrying all four sites
  have toTemplate : ∀ (f : ℕ) (S : Finset (Label × ℕ)), 0 < f → S.card ≤ 2 →
      ∀ (A B : Diagram), span A = L → span B = L →
      (∀ (l : Label), ∀ r < f, (l, r) ∉ S → ∃ c : ℤ, ∀ i ≤ L, i % f = r →
        al A l i = c ∧ al B l i = c) → CommonTemplate f A B := by
    intro f S _ hS A B sA sB h
    refine ⟨sA.trans sB.symm, S, hS, fun l r hr hv => ?_⟩
    obtain ⟨c, hc⟩ := h l r hr hv
    by_cases hrL : r ≤ L
    swap
    · exact ⟨0, fun i hi e => absurd ((e ▸ Nat.mod_le i f).trans (sA ▸ hi)) hrL⟩
    have q0 := hc r hrL (Nat.mod_eq_of_lt hr)
    refine ⟨word (wordX A) (wordY A) l r, fun i hi e => ?_⟩
    have p0 := hc i (sA ▸ hi) e
    exact ⟨al_word (p0.1.trans q0.1.symm), al_word (p0.2.trans q0.1.symm)⟩
  have zq : q ≤ z.2 := by omega
  have wq : q ≤ w.2 := by omega
  have zL : z.2 ≤ L := by omega
  have yL : y.2 ≤ L := by omega
  have xL : x.2 ≤ L := by omega
  have parents : ∀ g, 2 ≤ g → 2 * g ≤ L → CommonTemplate g C C' → CommonTemplate g D D' →
      OrientedConclusion F G hn.left := fun g g2 gL tL tR =>
    finish g g2 gL (commonTemplate_parents hF hG hC hC' hD hD' hs.symm g2 hxw hyz h1 h2
      ⟨qx, xL⟩ ⟨wq, wL⟩ ⟨by omega, yL⟩ ⟨zq, zL⟩ (by omega) gL rC rC' rD rD' tL tR)
  -- the sites of the overlap, read on the right
  have shiftEq : ∀ (l : Label) (k : ℕ) (v : Label × ℕ), q ≤ v.2 → (l, q + k) = v →
      (l, k) = (v.1, v.2 - q) := by
    intro l k v hv e
    rw [← e]
    exact Prod.ext rfl (show k = q + k - q by omega)
  by_cases litL : IsTranslate C D
  · by_cases litR : IsTranslate C' D'
    swap
    · -- only the first comparison literal
      have CD := lit_eq C D hC sC litL
      have CD' := lit_eq C' D' hC' sC'
      have nturn : ¬ IsTranslate (rotate C') D' := by
        have n2 : ¬ IsTranslate G (rotate F) := by
          rintro ⟨v, hv⟩
          refine hn.not_turn ⟨-v, ?_⟩
          rw [hv, SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
        refine not_turn_edits hG hF hC' hn.coequal.symm n2 (q := q) (x := y) (w := z) (by omega)
          (by omega) hyz' (by omega) my.2 mz.1 (fun i hi hc => ?_)
          (by rw [← hs]; exact rC') (by rw [← hs]; exact rD')
        have e := word_eq_of_no_loss hF hG hs (show i ≤ span F by omega) fun l => by
          rw [h1, h2]
          constructor <;> intro hm <;> simp only [mem_insert, mem_singleton] at hm <;>
            rcases hm with e | e <;> have := congrArg Prod.snd e <;> dsimp only at this <;> omega
        exact ⟨e.1.symm, e.2.symm⟩
      have p : IsNonrotationPair C' D' := ⟨hC', hD', eq2, litR, nturn⟩
      have rel : ∀ (l : Label), ∀ k ≤ L, al D' l k = al C' l k
          + (if (l, k) = x then 1 else 0) - (if (l, k) = y then 1 else 0)
          - (if (l, q + k) = z then 1 else 0) + (if (l, q + k) = w then 1 else 0) := by
        intro l k hk
        have a := vD l k hk
        have b := vD' l k hk
        have c := vC l k hk
        have c' := vC' l k hk
        have d0 := CD l k hk
        omega
      have s1 : losses C' D' ⊆ {y, (z.1, z.2 - q)} := by
        rintro ⟨l, k⟩ hm
        obtain ⟨hk, a, b⟩ := mem_losses.mp hm
        change al C' l k = 1 at a
        change al D' l k = 0 at b
        have := rel l k (by omega)
        rw [mem_insert, mem_singleton]
        by_contra h
        rw [not_or] at h
        have n3 : (l, q + k) ≠ z := fun e => h.2 (shiftEq l k z zq e)
        rw [ite_eq_right h.1, ite_eq_right n3] at this
        split_ifs at this <;> omega
      have s2 : losses D' C' ⊆ {x, (w.1, w.2 - q)} := by
        rintro ⟨l, k⟩ hm
        obtain ⟨hk, a, b⟩ := mem_losses.mp hm
        change al D' l k = 1 at a
        change al C' l k = 0 at b
        have := rel l k (by omega)
        rw [mem_insert, mem_singleton]
        by_contra h
        rw [not_or] at h
        have n3 : (l, q + k) ≠ w := fun e => h.2 (shiftEq l k w wq e)
        rw [ite_eq_right h.1, ite_eq_right n3] at this
        split_ifs at this <;> omega
      have c1 := (card_le_card s1).trans card_le_two
      have c2 := (card_le_card s2).trans card_le_two
      have e1 : losses C' D' = {y, (z.1, z.2 - q)} :=
        eq_of_subset_of_card_le s1 (card_le_two.trans (two_le_card_losses hC' hD' eq2 litR))
      have bal := (losses_balance hC' hD' eq2).1
      have e2 : losses D' C' = {x, (w.1, w.2 - q)} :=
        eq_of_subset_of_card_le s2 (card_le_two.trans
          (bal ▸ two_le_card_losses hC' hD' eq2 litR))
      obtain ⟨f, S, hf, h2f, hS, hc, hd⟩ := one C' D' p sC' c1 c2
      have inS : ∀ v : Label × ℕ, v.2 ≤ L → al C' v.1 v.2 ≠ al D' v.1 v.2 →
          (v.1, v.2 % f) ∈ S := fun v hv hne => hd v.1 v.2 hv hne
      have diff : ∀ v ∈ ({y, (z.1, z.2 - q), x, (w.1, w.2 - q)} : Finset (Label × ℕ)),
          (v.1, v.2 % f) ∈ S := by
        intro v hv
        have mem : v ∈ losses C' D' ∨ v ∈ losses D' C' := by
          rw [e1, e2]
          simp only [mem_insert, mem_singleton] at hv ⊢
          tauto
        rcases mem with m | m
        · obtain ⟨hk, a, b⟩ := mem_losses.mp (show (v.1, v.2) ∈ losses C' D' from m)
          exact inS v (by omega) (by
            change al C' v.1 v.2 = 1 at a
            change al D' v.1 v.2 = 0 at b
            omega)
        · obtain ⟨hk, a, b⟩ := mem_losses.mp (show (v.1, v.2) ∈ losses D' C' from m)
          exact inS v (by omega) (by
            change al D' v.1 v.2 = 1 at a
            change al C' v.1 v.2 = 0 at b
            omega)
      have off : ∀ (l : Label), ∀ r < f, (l, r) ∉ S → ∀ i ≤ L, i % f = r →
          al C l i = al C' l i ∧ al D l i = al C l i := by
        intro l r hr hv i hi e
        have nx : (l, i) ≠ x := fun h => hv (by
          have := diff x (by simp)
          rw [← h] at this; dsimp only at this; rwa [e] at this)
        have ny : (l, i) ≠ y := fun h => hv (by
          have := diff y (by simp)
          rw [← h] at this; dsimp only at this; rwa [e] at this)
        have c := vC l i hi
        have c' := vC' l i hi
        rw [ite_eq_right nx] at c
        rw [ite_eq_right ny] at c'
        exact ⟨c.trans c'.symm, CD l i hi⟩
      refine parents f hf h2f
        (toTemplate f S (by omega) hS C C' sC sC' fun l r hr hv => ?_)
        (toTemplate f S (by omega) hS D D' sD sD' fun l r hr hv => ?_)
      · obtain ⟨c, hc⟩ := hc l r hr hv
        refine ⟨c, fun i hi e => ?_⟩
        exact ⟨(off l r hr hv i hi e).1.trans (hc i hi e).1, (hc i hi e).1⟩
      · obtain ⟨c, hc⟩ := hc l r hr hv
        refine ⟨c, fun i hi e => ?_⟩
        have o := off l r hr hv i hi e
        exact ⟨o.2.trans (o.1.trans (hc i hi e).1), (hc i hi e).2⟩
    · -- both comparisons literal
      have CD := lit_eq C D hC sC litL
      have CD' := lit_eq C' D' hC' sC' litR
      -- `C` drops by one at `y` and at `z`, `C'` at `x` and at `w`
      have dropC : ∀ (l : Label) (i : ℕ), q ≤ i → i ≤ L →
          al C l (i - q) = al C l i + (if (l, i) = y then 1 else 0)
            + (if (l, i) = z then 1 else 0) := by
        intro l i hi hiL
        have a := CD l (i - q) (by omega)
        have b := vD l (i - q) (by omega)
        have c := vC l i hiL
        rw [Nat.add_sub_cancel' hi] at b
        omega
      have dropC' : ∀ (l : Label) (i : ℕ), q ≤ i → i ≤ L →
          al C' l (i - q) = al C' l i + (if (l, i) = x then 1 else 0)
            + (if (l, i) = w then 1 else 0) := by
        intro l i hi hiL
        have a := CD' l (i - q) (by omega)
        have b := vD' l (i - q) (by omega)
        have c := vC' l i hiL
        rw [Nat.add_sub_cancel' hi] at b
        omega
      -- `z = x + q` and `w = y + q`
      have zx : z = (x.1, x.2 + q) ∧ w = (y.1, y.2 + q) := by
        have key : ∀ (l : Label) (i : ℕ), q ≤ i → i ≤ L →
            (if (l, i) = z then (1 : ℤ) else 0) - (if (l, i) = w then 1 else 0)
              = (if (l, i - q) = x then 1 else 0) - (if (l, i - q) = y then 1 else 0) := by
          intro l i hi hiL
          have a := dropC l i hi hiL
          have b := dropC' l i hi hiL
          have c := vC l i hiL
          have c' := vC' l i hiL
          have d0 := vC l (i - q) (by omega)
          have d1 := vC' l (i - q) (by omega)
          have mask : al C l (i - q) - al C' l (i - q) - (al C l i - al C' l i)
              = (if (l, i) = y then 1 else 0) + (if (l, i) = z then 1 else 0)
                - (if (l, i) = x then 1 else 0) - (if (l, i) = w then 1 else 0) := by omega
          have m2 : al C l (i - q) - al C' l (i - q)
              = al F l (i - q) * 0 + min (al F l (i - q)) (al G l (i - q))
                - min (al F l (i - q)) (al G l (i - q))
                + (if (l, i - q) = x then 1 else 0) - (if (l, i - q) = y then 1 else 0) := by
            rw [d0, d1]; ring
          omega
        have zw : ¬ ((z.1, z.2) = w) := fun e => nwz e.symm
        have k1 := key z.1 z.2 zq zL
        have k2 := key w.1 w.2 wq wL
        rw [ite_eq_left (Prod.mk.eta), ite_eq_right zw] at k1
        rw [ite_eq_right (show (w.1, w.2) ≠ z from nwz), ite_eq_left (Prod.mk.eta)] at k2
        have ex : (z.1, z.2 - q) = x := by
          by_contra h
          rw [ite_eq_right h] at k1
          split_ifs at k1 <;> omega
        have ey : (w.1, w.2 - q) = y := by
          by_contra h
          rw [ite_eq_right h] at k2
          split_ifs at k2 <;> omega
        constructor
        · rw [← ex]; exact Prod.ext rfl (show z.2 = z.2 - q + q by omega)
        · rw [← ey]; exact Prod.ext rfl (show w.2 = w.2 - q + q by omega)
      obtain ⟨ez, ew⟩ := zx
      have z1 : z.1 = x.1 := by rw [ez]
      have z2 : z.2 = x.2 + q := by rw [ez]
      have w1 : w.1 = y.1 := by rw [ew]
      have w2 : w.2 = y.2 + q := by rw [ew]
      have q3 : 2 * q ≤ L := by omega
      -- `C` does not increase along a class, so the two drops are in different classes
      have mono : ∀ (l : Label) (a k : ℕ), a + k * q ≤ L → al C l (a + k * q) ≤ al C l a := by
        intro l a k
        induction k with
        | zero => simp
        | succ k ih =>
          intro hk
          have e : a + (k + 1) * q = a + k * q + q := by ring
          have h := dropC l (a + (k + 1) * q) (by omega) hk
          rw [show a + (k + 1) * q - q = a + k * q by omega] at h
          have := ih (by omega)
          split_ifs at h <;> omega
      have apart : (y.1, y.2 % q) ≠ (x.1, x.2 % q) := by
        intro e
        have el := ((Prod.mk.injEq _ _ _ _).mp e).1
        have er := ((Prod.mk.injEq _ _ _ _).mp e).2
        -- two drops on one class would take a binary word down by two
        have yq : q ≤ y.2 := by omega
        have ynz : y.2 ≠ x.2 + q := fun h =>
          hyz (by rw [ez]; exact Prod.ext el h)
        have dy := dropC y.1 y.2 yq yL
        rw [ite_eq_left (Prod.mk.eta),
          ite_eq_right (show (y.1, y.2) ≠ z from hyz)] at dy
        have dz := dropC z.1 z.2 zq zL
        rw [ite_eq_left (Prod.mk.eta),
          ite_eq_right (show (z.1, z.2) ≠ y from fun h => hyz h.symm)] at dz
        rw [z1, z2, Nat.add_sub_cancel] at dz
        rw [el] at dy
        have bin : ∀ i ≤ L, al C x.1 i = 0 ∨ al C x.1 i = 1 := fun i hi =>
          al_bin hC x.1 (by omega)
        have b1 := bin y.2 yL
        have b2 := bin (y.2 - q) (by omega)
        have b3 := bin x.2 xL
        have b4 := bin (x.2 + q) (by omega)
        have ex := Nat.mod_add_div x.2 q
        have ey := Nat.mod_add_div y.2 q
        rcases lt_or_gt_of_ne ynz with h | h
        · have le : y.2 / q ≤ x.2 / q := by
            have : q * (y.2 / q) < q * (x.2 / q + 1) := by rw [mul_add, mul_one]; omega
            exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left this)
          have eq : x.2 = y.2 + (x.2 / q - y.2 / q) * q := by
            have := Nat.mul_le_mul_left q le
            rw [Nat.sub_mul, mul_comm (x.2 / q), mul_comm (y.2 / q)]
            omega
          have m := mono x.1 y.2 (x.2 / q - y.2 / q) (by omega)
          rw [← eq] at m
          omega
        · have le : x.2 / q + 2 ≤ y.2 / q := by
            have : q * (x.2 / q + 1) < q * (y.2 / q) := by rw [mul_add, mul_one]; omega
            have := Nat.lt_of_mul_lt_mul_left this
            omega
          have eq : y.2 - q = x.2 + q + (y.2 / q - (x.2 / q + 2)) * q := by
            have := Nat.mul_le_mul_left q le
            rw [Nat.sub_mul, mul_comm (y.2 / q), mul_comm (x.2 / q + 2), mul_add]
            omega
          have m := mono x.1 (x.2 + q) (y.2 / q - (x.2 / q + 2)) (by omega)
          rw [← eq] at m
          omega
      have q1 : 2 ≤ q := by
        by_contra hlt
        have q1' : q = 1 := by omega
        have lab : y.1 ≠ x.1 := fun h => apart (by rw [h, q1', Nat.mod_one, Nat.mod_one])
        have yq : 1 ≤ y.2 := by omega
        have xq : 1 ≤ x.2 := by omega
        -- between two drops `C` is constant
        have flat : ∀ (l : Label) (a b : ℕ), a ≤ b → b ≤ L →
            (∀ i, a < i → i ≤ b → (l, i) ≠ y ∧ (l, i) ≠ z) → al C l b = al C l a := by
          intro l a b ab
          induction b, ab using Nat.le_induction with
          | base => intros; rfl
          | succ b ab ih =>
            intro bL h
            have d := dropC l (b + 1) (by omega) bL
            obtain ⟨n1, n2⟩ := h (b + 1) (by omega) le_rfl
            rw [ite_eq_right n1, ite_eq_right n2, show b + 1 - q = b by omega] at d
            have := ih (by omega) (fun i hi hib => h i hi (by omega))
            omega
        have offy : ∀ i, (x.1, i) ≠ y := fun i h => lab (congrArg Prod.fst h).symm
        have offz : ∀ i, (y.1, i) ≠ z := fun i h => lab ((congrArg Prod.fst h).trans z1)
        have atz : ∀ i, i ≠ x.2 + 1 → (x.1, i) ≠ z := fun i hi h => by
          have := congrArg Prod.snd h
          dsimp only at this
          omega
        have aty : ∀ i, i ≠ y.2 → (y.1, i) ≠ y := fun i hi h => hi (congrArg Prod.snd h)
        have Cx : al C x.1 x.2 = 1 := by
          have c := vC x.1 x.2 xL
          rw [ite_eq_left (Prod.mk.eta), mx.1, mx.2] at c
          simpa using c
        have Cy : al C y.1 y.2 = 0 := by
          have c := vC y.1 y.2 yL
          rw [ite_eq_right (show (y.1, y.2) ≠ x from nxy.symm), my.1, my.2] at c
          simpa using c
        have Cx' : al C x.1 (x.2 + 1) = 0 := by
          have d := dropC x.1 (x.2 + 1) (by omega) (by omega)
          rw [ite_eq_right (offy _), ite_eq_left (show (x.1, x.2 + 1) = z by rw [ez, q1']),
            show x.2 + 1 - q = x.2 by omega] at d
          omega
        have Cy' : al C y.1 (y.2 - 1) = 1 := by
          have d := dropC y.1 y.2 (by omega) yL
          rw [ite_eq_left (Prod.mk.eta), ite_eq_right (offz _), q1'] at d
          omega
        have FxL : ∀ i ≤ L, al C x.1 i = if i ≤ x.2 then 1 else 0 := by
          intro i hi
          split_ifs with h
          · rw [← Cx]
            exact (flat x.1 i x.2 h xL fun j h1 h2 => ⟨offy _, atz _ (by omega)⟩).symm
          · rw [← Cx']
            exact flat x.1 (x.2 + 1) i (by omega) hi fun j h1 h2 => ⟨offy _, atz _ (by omega)⟩
        have FyL : ∀ i ≤ L, al C y.1 i = if i < y.2 then 1 else 0 := by
          intro i hi
          split_ifs with h
          · rw [← Cy']
            exact (flat y.1 i (y.2 - 1) (by omega) (by omega) fun j h1 h2 =>
              ⟨aty _ (by omega), offz _⟩).symm
          · rw [← Cy]
            exact flat y.1 y.2 i (by omega) hi fun j h1 h2 => ⟨aty _ (by omega), offz _⟩
        have sN : span F = L + 1 := by omega
        have sG : span G = L + 1 := by omega
        have capF := closedWord_wordX_wordY hF
        have capG := closedWord_wordX_wordY hG
        have top : ∀ (A : Diagram), IsConnectedSkew A → span A = L + 1 →
            ∀ l, al A l (L + 1) = 0 := by
          intro A hA sA l
          have c := closedWord_wordX_wordY hA
          have := c.cap_span
          rw [sA] at this
          cases l <;> simp only [al, SkewRestorationClock.Words.support]
          · rw [this.2]; ring
          · exact this.1
        have F1 : ∀ i ≤ L + 1, al F x.1 i = if i ≤ x.2 then 1 else 0 := by
          intro i hi
          rcases hi.lt_or_eq with h | rfl
          swap
          · rw [top F hF sN, ite_eq_right (by omega)]
          have e := eC x.1 i (by omega)
          have nw : (x.1, i) ≠ w := fun h => lab ((congrArg Prod.fst h).trans w1).symm
          rw [ite_eq_right nw, sub_zero] at e
          rw [← e]
          exact FxL i (by omega)
        have F2 : ∀ i ≤ L + 1, al F y.1 i
            = (if i < y.2 then 1 else 0) + (if i = y.2 + 1 then 1 else 0) := by
          intro i hi
          rcases hi.lt_or_eq with h | rfl
          swap
          · rw [top F hF sN, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
          have e := eC y.1 i (by omega)
          have iw : (y.1, i) = w ↔ i = y.2 + 1 := by
            rw [ew, q1', Prod.mk.injEq]
            exact and_iff_right rfl
          rw [if_congr iw rfl rfl] at e
          rw [← FyL i (by omega)]
          omega
        have G1 : ∀ i ≤ L, al G x.1 i
            = (if i < x.2 then 1 else 0) + (if i = x.2 + 1 then 1 else 0) := by
          intro i hi
          have e := eC' x.1 i hi
          have c := vC x.1 i hi
          have c' := vC' x.1 i hi
          rw [ite_eq_right (offy _)] at c'
          have iz : (x.1, i) = z ↔ i = x.2 + 1 := by
            rw [ez, q1', Prod.mk.injEq]
            exact and_iff_right rfl
          have ix : (x.1, i) = x ↔ i = x.2 :=
            ⟨fun h => congrArg Prod.snd h, fun h => h ▸ Prod.mk.eta⟩
          rw [if_congr iz rfl rfl] at e
          rw [if_congr ix rfl rfl] at c
          have f := FxL i hi
          split_ifs at e c f ⊢ <;> omega
        have G2 : ∀ i ≤ L, al G y.1 i = if i ≤ y.2 then 1 else 0 := by
          intro i hi
          have e := eC' y.1 i hi
          have c := vC y.1 i hi
          have c' := vC' y.1 i hi
          rw [ite_eq_right (offz _), sub_zero] at e
          have nx : (y.1, i) ≠ x := fun h => lab (by rw [← h])
          rw [ite_eq_right nx] at c
          have iy : (y.1, i) = y ↔ i = y.2 :=
            ⟨fun h => congrArg Prod.snd h, fun h => h ▸ Prod.mk.eta⟩
          rw [if_congr iy rfl rfl] at c'
          have f := FyL i hi
          split_ifs at c' f ⊢ <;> omega
        -- every label is one of the two
        have two : ∀ l : Label, l = x.1 ∨ l = y.1 := by
          intro l
          have := lab
          revert this
          cases l <;> cases x.1 <;> cases y.1 <;> simp
        have XY : ∀ (g : Label → ℤ), g .X + g .Y = g x.1 + g y.1 := by
          intro g
          have := lab
          revert this
          cases x.1 <;> cases y.1 <;> simp [add_comm]
        -- the count of letters fixes the span
        have N : L = x.2 + y.2 := by
          have total : ∑ i ∈ range (L + 2), (al F .X i + al F .Y i) = L + 2 := by
            have h := capF.height_span
            rw [sN] at h
            simp only [wordHeight] at h
            have e : ∀ i, al F .X i + al F .Y i = 1 + (wordY F i - wordX F i) := fun i => by
              simp only [al, SkewRestorationClock.Words.support]; ring
            simp only [e]
            rw [sum_add_distrib, h]
            simp
          have split : ∑ i ∈ range (L + 2), (al F .X i + al F .Y i)
              = ∑ i ∈ range (L + 2), ((if i ≤ x.2 then (1 : ℤ) else 0)
                + ((if i < y.2 then 1 else 0) + (if i = y.2 + 1 then 1 else 0))) := by
            refine sum_congr rfl fun i hi => ?_
            rw [mem_range] at hi
            rw [XY (fun l => al F l i), F1 i (by omega), F2 i (by omega)]
          have c1 : ∑ i ∈ range (L + 2), (if i ≤ x.2 then (1 : ℤ) else 0) = x.2 + 1 := by
            rw [sum_boole, show (range (L + 2)).filter (fun i => i ≤ x.2) = range (x.2 + 1) by
              ext i; simp only [mem_filter, mem_range]; omega, card_range]
            push_cast; ring
          have c2 : ∑ i ∈ range (L + 2), (if i < y.2 then (1 : ℤ) else 0) = y.2 := by
            rw [sum_boole, show (range (L + 2)).filter (fun i => i < y.2) = range y.2 by
              ext i; simp only [mem_filter, mem_range]; omega, card_range]
          have c3 : ∑ i ∈ range (L + 2), (if i = y.2 + 1 then (1 : ℤ) else 0) = 1 := by
            rw [sum_ite_eq', ite_eq_left (mem_range.mpr (by omega))]
          rw [total, sum_add_distrib, sum_add_distrib, c1, c2, c3] at split
          omega
        -- so `G` is the turn of `F`
        have turnFG : ∀ (l : Label), ∀ i ≤ L + 1, al G l i = al (rotate F) l i := by
          intro l i hi
          have r := support_rotate hF (k := i) (by omega)
          have e : al (rotate F) l i = 1 - al F l.swap (L + 1 - i) := by
            rw [← sN]
            cases l
            exacts [r.2, r.1]
          have sw : x.1.swap = y.1 ∧ y.1.swap = x.1 := by
            have := lab
            revert this
            cases x.1 <;> cases y.1 <;> simp [Label.swap]
          rw [e]
          have zero : ∀ l', al F l' 0 = 1 := by
            intro l'
            have := capF.cap_zero
            cases l' <;> simp only [al, SkewRestorationClock.Words.support]
            · rw [this.2]; ring
            · exact this.1
          rcases hi.lt_or_eq with h | rfl
          swap
          · rw [top G hG sG, Nat.sub_self, zero]; ring
          have iL : i ≤ L := by omega
          rcases two l with rfl | rfl
          · rw [sw.1, F2 _ (by omega), G1 i iL]
            split_ifs <;> omega
          · rw [sw.2, F1 _ (by omega), G2 i iL]
            split_ifs <;> omega
        have sR : span (rotate F) = L + 1 := by rw [span_rotate, sN]
        have tr : IsTranslate (rotate F) G :=
          isTranslate_of_words (isConnectedSkew_rotate hF) hG (by rw [sR, sG]) fun k hk =>
            ⟨al_word (turnFG .X k (by omega)), al_word (turnFG .Y k (by omega))⟩
        exact hn.not_turn tr
      -- outside the two classes the parents are constant
      set S : Finset (Label × ℕ) := {(x.1, x.2 % q), (y.1, y.2 % q)} with hS
      have offS : ∀ (l : Label), ∀ r < q, (l, r) ∉ S → ∀ i, i % q = r →
          (l, i) ≠ x ∧ (l, i) ≠ y ∧ (l, i) ≠ z ∧ (l, i) ≠ w := by
        intro l r _ hv i hi
        rw [hS, mem_insert, mem_singleton, not_or] at hv
        have ne : ∀ (v : Label × ℕ) (m : ℕ), (l, i) = (v.1, m) → m % q = v.2 % q →
            (l, r) = (v.1, v.2 % q) := fun v m e h => by
          have e' := (Prod.mk.injEq _ _ _ _).mp e
          rw [e'.1, ← hi, e'.2, h]
        refine ⟨fun h => hv.1 (ne x x.2 h rfl), fun h => hv.2 (ne y y.2 h rfl),
          fun h => hv.1 (ne x (x.2 + q) (h.trans ez) (Nat.add_mod_right _ _)),
          fun h => hv.2 (ne y (y.2 + q) (h.trans ew) (Nat.add_mod_right _ _))⟩
      have const : ∀ (l : Label), ∀ r < q, (l, r) ∉ S → ∀ i ≤ L + q, i % q = r →
          al F l i = al C l r ∧ al G l i = al C l r := by
        intro l r hr hv i hi hir
        have Cc : ∀ k ≤ L, k % q = r → al C l k = al C l r := by
          intro k
          induction k using Nat.strong_induction_on with
          | _ k ih =>
            intro kL kr
            by_cases hk : k < q
            · rw [Nat.mod_eq_of_lt hk] at kr
              rw [kr]
            have d := dropC l k (by omega) kL
            obtain ⟨-, n2, n3, -⟩ := offS l r hr hv k kr
            rw [ite_eq_right n2, ite_eq_right n3, add_zero, add_zero] at d
            rw [← d]
            exact ih (k - q) (by omega) (by omega)
              (by rw [← Nat.mod_eq_sub_mod (by omega)]; exact kr)
        have C'c : ∀ k ≤ L, k % q = r → al C' l k = al C l r := by
          intro k kL kr
          obtain ⟨n1, n2, -, -⟩ := offS l r hr hv k kr
          have c := vC l k kL
          have c' := vC' l k kL
          rw [ite_eq_right n1] at c
          rw [ite_eq_right n2] at c'
          rw [← Cc k kL kr]
          exact c'.trans c.symm
        by_cases iL : i ≤ L
        · obtain ⟨-, -, n3, n4⟩ := offS l r hr hv i hir
          have e := eC l i iL
          have e' := eC' l i iL
          rw [ite_eq_right n4, sub_zero] at e
          rw [ite_eq_right n3, sub_zero] at e'
          exact ⟨e.symm.trans (Cc i iL hir), e'.symm.trans (C'c i iL hir)⟩
        obtain ⟨k, rfl⟩ : ∃ k, i = q + k := ⟨i - q, by omega⟩
        have kL : k ≤ L := by omega
        have kr : k % q = r := by rwa [Nat.add_mod_left] at hir
        obtain ⟨n1, n2, -, -⟩ := offS l r hr hv (q + k) hir
        have a := eD l k kL
        have a' := eD' l k kL
        rw [ite_eq_right n1, add_zero] at a
        rw [ite_eq_right n2, add_zero] at a'
        refine ⟨?_, ?_⟩
        · exact a'.symm.trans ((CD' l k kL).trans (C'c k kL kr))
        · exact a.symm.trans ((CD l k kL).trans (Cc k kL kr))
      refine finish q q1 q3 ⟨hs, S, card_le_two, fun l r hr hv => ?_⟩
      have rL : r ≤ L := by omega
      have c0 := const l r hr hv r (by omega) (Nat.mod_eq_of_lt hr)
      refine ⟨word (wordX F) (wordY F) l r, fun i hi e => ?_⟩
      have c := const l r hr hv i (by omega) e
      exact ⟨al_word (c.1.trans c0.1.symm), al_word (c.2.trans c0.1.symm)⟩
  · -- only the second comparison literal
    have CD' := lit_eq C' D' hC' sC' (lit.resolve_left litL)
    have nturn : ¬ IsTranslate (rotate C) D := by
      have n1 : ¬ IsTranslate F (rotate G) := by
        rintro ⟨v, hv⟩
        have := congrArg SkewGluing.rotate hv
        rw [rotate_translate_eq, SkewGluing.rotate_rotate] at this
        exact hn.not_turn ⟨-v, this⟩
      refine not_turn_edits hF hG hC hn.coequal n1 (q := q) (x := x) (w := w) (by omega)
        qx (by omega) wL mx.2 mw.1 (fun i hi hc => ?_) rC rD
      have e := word_eq_of_no_loss hF hG hs hi fun l => by
        rw [h1, h2]
        constructor <;> intro hm <;> simp only [mem_insert, mem_singleton] at hm <;>
          rcases hm with e | e <;> have := congrArg Prod.snd e <;> dsimp only at this <;> omega
      exact ⟨e.1, e.2⟩
    have p : IsNonrotationPair C D := ⟨hC, hD, eq1, litL, nturn⟩
    have rel : ∀ (l : Label), ∀ k ≤ L, al D l k = al C l k
        - (if (l, k) = x then 1 else 0) + (if (l, k) = y then 1 else 0)
        + (if (l, q + k) = z then 1 else 0) - (if (l, q + k) = w then 1 else 0) := by
      intro l k hk
      have a := vD l k hk
      have b := vD' l k hk
      have c := vC l k hk
      have c' := vC' l k hk
      have d0 := CD' l k hk
      omega
    have s1 : losses C D ⊆ {x, (w.1, w.2 - q)} := by
      rintro ⟨l, k⟩ hm
      obtain ⟨hk, a, b⟩ := mem_losses.mp hm
      change al C l k = 1 at a
      change al D l k = 0 at b
      have := rel l k (by omega)
      rw [mem_insert, mem_singleton]
      by_contra h
      rw [not_or] at h
      have n3 : (l, q + k) ≠ w := fun e => h.2 (shiftEq l k w wq e)
      rw [ite_eq_right h.1, ite_eq_right n3] at this
      split_ifs at this <;> omega
    have s2 : losses D C ⊆ {y, (z.1, z.2 - q)} := by
      rintro ⟨l, k⟩ hm
      obtain ⟨hk, a, b⟩ := mem_losses.mp hm
      change al D l k = 1 at a
      change al C l k = 0 at b
      have := rel l k (by omega)
      rw [mem_insert, mem_singleton]
      by_contra h
      rw [not_or] at h
      have n3 : (l, q + k) ≠ z := fun e => h.2 (shiftEq l k z zq e)
      rw [ite_eq_right h.1, ite_eq_right n3] at this
      split_ifs at this <;> omega
    have c1 := (card_le_card s1).trans card_le_two
    have c2 := (card_le_card s2).trans card_le_two
    have e1 : losses C D = {x, (w.1, w.2 - q)} :=
      eq_of_subset_of_card_le s1 (card_le_two.trans (two_le_card_losses hC hD eq1 litL))
    have bal := (losses_balance hC hD eq1).1
    have e2 : losses D C = {y, (z.1, z.2 - q)} :=
      eq_of_subset_of_card_le s2 (card_le_two.trans
        (bal ▸ two_le_card_losses hC hD eq1 litL))
    obtain ⟨f, S, hf, h2f, hS, hc, hd⟩ := one C D p sC c1 c2
    have diff : ∀ v ∈ ({x, (w.1, w.2 - q), y, (z.1, z.2 - q)} : Finset (Label × ℕ)),
        (v.1, v.2 % f) ∈ S := by
      intro v hv
      have mem : v ∈ losses C D ∨ v ∈ losses D C := by
        rw [e1, e2]
        simp only [mem_insert, mem_singleton] at hv ⊢
        tauto
      rcases mem with m | m
      · obtain ⟨hk, a, b⟩ := mem_losses.mp (show (v.1, v.2) ∈ losses C D from m)
        exact hd v.1 v.2 (by omega) (by
          change al C v.1 v.2 = 1 at a
          change al D v.1 v.2 = 0 at b
          omega)
      · obtain ⟨hk, a, b⟩ := mem_losses.mp (show (v.1, v.2) ∈ losses D C from m)
        exact hd v.1 v.2 (by omega) (by
          change al D v.1 v.2 = 1 at a
          change al C v.1 v.2 = 0 at b
          omega)
    have off : ∀ (l : Label), ∀ r < f, (l, r) ∉ S → ∀ i ≤ L, i % f = r →
        al C' l i = al C l i ∧ al D' l i = al C l i := by
      intro l r hr hv i hi e
      have nx : (l, i) ≠ x := fun h => hv (by
        have := diff x (by simp)
        rw [← h] at this; dsimp only at this; rwa [e] at this)
      have ny : (l, i) ≠ y := fun h => hv (by
        have := diff y (by simp)
        rw [← h] at this; dsimp only at this; rwa [e] at this)
      have c := vC l i hi
      have c' := vC' l i hi
      rw [ite_eq_right nx] at c
      rw [ite_eq_right ny] at c'
      have o := c'.trans c.symm
      exact ⟨o, (CD' l i hi).trans o⟩
    refine parents f hf h2f
      (toTemplate f S (by omega) hS C C' sC sC' fun l r hr hv => ?_)
      (toTemplate f S (by omega) hS D D' sD sD' fun l r hr hv => ?_)
    · obtain ⟨c, hc⟩ := hc l r hr hv
      refine ⟨c, fun i hi e => ?_⟩
      exact ⟨(hc i hi e).1, (off l r hr hv i hi e).1.trans (hc i hi e).1⟩
    · obtain ⟨c, hc⟩ := hc l r hr hv
      refine ⟨c, fun i hi e => ?_⟩
      exact ⟨(hc i hi e).2, (off l r hr hv i hi e).2.trans (hc i hi e).1⟩

/-- **`lem:losses` and the two-loss templates**, from the two cited statements and
`lem:maximal`. -/
theorem lossesStatement_of_maximal (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) {N : ℕ} (hmax : MaximalPitchStatement N) :
    LossesStatement N :=
  lossesStatement_of hfix hfaith hmax
    (literalPhases_of (mixedCommonOuter_of hfix hfaith) hmax)

end SkewExistenceAyb.Induction
