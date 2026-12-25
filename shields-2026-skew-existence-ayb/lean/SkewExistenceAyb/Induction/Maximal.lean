/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.Quotient
import SkewExistenceAyb.Induction.Lift
import SkewExistenceAyb.Induction.CommonOuter
import SkewExistenceAyb.Boundary.CutWindowBridge

/-!
# `lem:maximal`

A template of largest pitch `f` for a nonrotation pair has `f ∣ ord (U_T / U_A - 1)`, by
`R = S(z^f)`, and its other lag is below `f`: otherwise the turn of the mate is a template too,
and the two outers, of smaller span, have a template of their own which lifts to a larger pitch.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification Finset

private abbrev al (A : Diagram) (l : Label) (i : ℕ) : ℤ :=
  SkewRestorationClock.Words.support (wordX A) (wordY A) l i

private theorem al_word {A B : Diagram} {l : Label} {i j : ℕ} (h : al A l i = al B l j) :
    word (wordX A) (wordY A) l i = word (wordX B) (wordY B) l j := by
  cases l <;> simp only [al, SkewRestorationClock.Words.support] at h <;> simp only [word] <;> omega

private theorem al_of_word {A B : Diagram} {l : Label} {i j : ℕ}
    (h : word (wordX A) (wordY A) l i = word (wordX B) (wordY B) l j) : al A l i = al B l j := by
  cases l <;> simp only [word] at h <;> simp only [al, SkewRestorationClock.Words.support, h]

/-- Diagrams of one span with equal support values are translates. -/
private theorem isTranslate_of_al {A B : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (hs : span A = span B)
    (h : ∀ l, ∀ k ≤ span A, al B l k = al A l k) : IsTranslate A B :=
  isTranslate_of_words hA hB hs fun k hk => ⟨al_word (h .X k hk), al_word (h .Y k hk)⟩

private theorem al_translate {A B : Diagram} (hA : IsConnectedSkew A) (h : IsTranslate A B) :
    ∀ l, ∀ k ≤ span A, al B l k = al A l k := by
  obtain ⟨v, rfl⟩ := h
  intro l k hk
  cases l <;> simp only [al, SkewRestorationClock.Words.support]
  · rw [wordX_translate hA v hk]
  · rw [wordY_translate hA v hk]

private theorem al_turn {A : Diagram} (hA : IsConnectedSkew A) {k N : ℕ} (hN : span A = N)
    (hk : k ≤ N) (l : Label) : al (rotate A) l k = 1 - al A l.swap (N - k) := by
  subst hN
  have r := support_rotate hA hk
  cases l
  exacts [r.2, r.1]

/-- The frame of a chart: the two slots, and the words of every composite on its mark. -/
structure Frame (ω : MarkedInner) (A : Diagram) (f M w : ℕ) (pY pX : Label × ℕ) : Prop where
  /-- The `y` slot lies in the first window. -/
  leY : pY.2 ≤ w
  /-- The `x` slot lies in the first window. -/
  leX : pX.2 ≤ w
  /-- The slots are distinct. -/
  ne : pY ≠ pX
  /-- Every outer of the same span gives a composite of the same span, with the outer words on
  the slots and the words of `A` elsewhere. -/
  comp : ∀ E : Diagram, IsConnectedSkew E → span E = M →
    span (ω.compose E) = M * f + w ∧ IsConnectedSkew (ω.compose E) ∧
    (∀ j ≤ M, al (ω.compose E) pY.1 (j * f + pY.2) = al E .Y j ∧
      al (ω.compose E) pX.1 (j * f + pX.2) = al E .X j) ∧
    ∀ l : Label, ∀ r < f, (l, r) ≠ pY → (l, r) ≠ pX → ∀ k ≤ M * f + w, k % f = r →
      al (ω.compose E) l k = al A l r ∧ al A l k = al A l r

private theorem two_le_card_of_span {E : Diagram} (h : 2 ≤ span E) : 2 ≤ E.card :=
  h.trans card_image_le

/-- The frame of a proper chart. -/
theorem exists_frame (hP : PitchStatement) {χ : Chart} {A : Diagram}
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf A) {f : ℕ} (hf : χ.period = f) :
    ∃ (w : ℕ) (pY pX : Label × ℕ), w < f ∧ 2 ≤ f ∧ 2 ≤ span χ.D ∧
      span A = span χ.D * f + w ∧ χ.ω.width = w ∧ Frame χ.ω A f (span χ.D) w pY pX ∧
      (χ.ω.case = .a → pY.1 = .Y ∧ pX.1 = .X) ∧ (χ.ω.case = .b → pY.1 = .X ∧ pX.1 = .Y) := by
  obtain ⟨hspanA, hM, hf2, hwf⟩ := chart_numbers hχ hch hf
  set M := span χ.D with hMdef
  set w := χ.ω.width with hw
  have hω := hχ.2.2.2
  obtain ⟨hD, hc, hcE, -⟩ := id hχ
  -- the phases of the mark
  have hspanP : span (χ.ω.compose χ.D) = span A := by
    obtain ⟨u, hu⟩ := hch
    rw [hu, span_translate]
    rfl
  have varies : ∀ (ψ : Chart), ψ.IsProperLegal → ψ.ω = χ.ω → ∀ s t : ℕ, χ.ω.HasPhases s t →
      span ψ.D = M → IsConnectedSkew ψ.parent ∧ span ψ.parent = M * f + w ∧
        (∀ j ≤ M, PortEquations χ.ω.case (wordX ψ.parent) (wordY ψ.parent) f s t j
          (wordX ψ.D j) (wordY ψ.D j)) ∧
        diagramVariesSet ψ.parent f = portSlots χ.ω.case s t ∧
        (portSlots χ.ω.case s t).card = 2 := by
    intro ψ hψ e s t hph sψ
    have hC : IsConnectedSkew ψ.parent := hψ.2.2.2.isConnectedSkew_compose hψ.1
    have pf : ψ.period = f := by rw [← hf]; exact congrArg MarkedInner.period e
    have chψ : ψ.IsChartOf ψ.parent := ⟨0, SkewGluing.translate_zero.symm⟩
    have sP : span ψ.parent = M * f + w := by
      have := (chart_numbers hψ chψ pf).1
      rw [sψ, e] at this
      exact this
    have port : ∀ j ≤ M, PortEquations χ.ω.case (wordX ψ.parent) (wordY ψ.parent) f s t j
        (wordX ψ.D j) (wordY ψ.D j) := by
      intro j hj
      have := compose_ports_words hω hf hph hψ.1 (j := j) (by omega)
      rw [Chart.parent, e]
      exact this
    have V : (diagramVariesSet ψ.parent f).card = 2 := (hP _ ψ f ⟨hψ, pf⟩ chψ _ hC rfl).1
    obtain ⟨⟨hs0, hs1, ht0, ht1⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
    have hwZ : (χ.ω.widthZ : ℤ) = (w : ℤ) := rfl
    have sub : portSlots χ.ω.case s t ⊆ diagramVariesSet ψ.parent f := by
      refine portSlots_subset_variesSet (M := M) (x := wordX ψ.D) (y := wordY ψ.D)
        (by omega) (by omega) (by omega) (by omega) (port 0 (by omega)) (port M le_rfl)
        (wordX_zero _) ?_ (wordY_zero _) ?_
      · rw [← sψ]; exact wordX_span hψ.1
      · rw [← sψ]; exact wordY_span hψ.1
    have two : 2 ≤ (portSlots χ.ω.case s t).card := by
      have mixed := (MarkedInner.HasPhases.facts hω hph).2.2.2.1
      cases hc : χ.ω.case <;> rw [hc] at mixed
      · rw [portSlots, card_pair (by simp)]
      · rw [portSlots, card_pair (by simp)]
      all_goals
        have : (s : ℤ) ≠ t := mixed (by simp [AttachCase.IsMixed])
        rw [portSlots, card_pair (by simp; omega)]
    have eq := eq_of_subset_of_card_le sub (V.le.trans two)
    exact ⟨hC, sP, port, eq.symm, eq ▸ V⟩
  obtain ⟨s0, t0, hph0⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs0, hs1, ht0, ht1⟩, -⟩ := MarkedInner.HasPhases.facts hω hph0
  obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hwZ : (χ.ω.widthZ : ℤ) = (w : ℤ) := rfl
  have sw : s ≤ w := by omega
  have tw : t ≤ w := by omega
  -- the two slots, in the order `(y, x)`
  obtain ⟨pY, pX, lY, lX, pair, la, lb, read⟩ : ∃ pY pX : Label × ℕ, pY.2 ≤ w ∧ pX.2 ≤ w ∧
      portSlots χ.ω.case s t = {pY, pX} ∧
      (χ.ω.case = .a → pY.1 = .Y ∧ pX.1 = .X) ∧ (χ.ω.case = .b → pY.1 = .X ∧ pX.1 = .Y) ∧
      ∀ (P E : Diagram), (∀ j ≤ M, PortEquations χ.ω.case (wordX P) (wordY P) f s t j
          (wordX E j) (wordY E j)) →
        ∀ j ≤ M, al P pY.1 (j * f + pY.2) = al E .Y j ∧
          al P pX.1 (j * f + pX.2) = al E .X j := by
    cases hc : χ.ω.case
    · refine ⟨(.Y, t), (.X, s), tw, sw, by rw [portSlots, pair_comm], fun _ => ⟨rfl, rfl⟩,
        by simp, fun P E h j hj => ?_⟩
      have := h j hj
      simp only [PortEquations] at this
      simp only [al, SkewRestorationClock.Words.support]
      omega
    · refine ⟨(.X, t), (.Y, s), tw, sw, rfl, by simp, fun _ => ⟨rfl, rfl⟩,
        fun P E h j hj => ?_⟩
      have := h j hj
      simp only [PortEquations] at this
      simp only [al, SkewRestorationClock.Words.support]
      omega
    · refine ⟨(.X, t), (.X, s), tw, sw, by rw [portSlots, pair_comm], by simp, by simp,
        fun P E h j hj => ?_⟩
      have := h j hj
      simp only [PortEquations] at this
      simp only [al, SkewRestorationClock.Words.support]
      omega
    · refine ⟨(.Y, t), (.Y, s), tw, sw, rfl, by simp, by simp, fun P E h j hj => ?_⟩
      have := h j hj
      simp only [PortEquations] at this
      simp only [al, SkewRestorationClock.Words.support]
      omega
  have base := varies χ hχ rfl s t hph0 rfl
  have ne : pY ≠ pX := by
    intro e
    have := base.2.2.2.2
    rw [pair, e, pair_eq_singleton, card_singleton] at this
    omega
  refine ⟨w, pY, pX, hwf, hf2, hM, hspanA, rfl, ⟨lY, lX, ne, fun E hE sE => ?_⟩, la, lb⟩
  have hψ : (⟨E, χ.ω⟩ : Chart).IsProperLegal :=
    ⟨hE, two_le_card_of_span (sE ▸ hM), hcE, hω⟩
  obtain ⟨hC, sP, port, V, -⟩ := varies ⟨E, χ.ω⟩ hψ rfl s t hph0 sE
  refine ⟨sP, hC, read _ E port, fun l r hr nY nX k hk hkr => ?_⟩
  have out : (l, r) ∉ portSlots χ.ω.case s t := by
    rw [pair, mem_insert, mem_singleton, not_or]
    exact ⟨nY, nX⟩
  have fN : f ≤ M * f + w := by
    have : 1 * f ≤ M * f := Nat.mul_le_mul_right f (by omega)
    omega
  have rr : r % f = r := Nat.mod_eq_of_lt hr
  -- the parent of `χ` is a translate of `A`
  have PA : IsTranslate χ.parent A := hch
  have alP : ∀ m ≤ M * f + w, al A l m = al χ.parent l m := fun m hm =>
    al_translate base.1 PA l m (base.2.1.symm ▸ hm)
  have constP : ∀ (Q : Diagram), span Q = M * f + w → diagramVariesSet Q f
      = portSlots χ.ω.case s t → ∀ m ≤ M * f + w, m % f = r → al Q l m = al Q l r := by
    intro Q sQ VQ m hm hmr
    have nv : ¬ Varies (span Q) f (wordX Q) (wordY Q) l r := fun c =>
      out (VQ ▸ mem_variesSet.mpr ⟨hr, c⟩)
    exact al_of_word (not_varies_iff.mp nv m r (sQ.symm ▸ hm) (by omega) hmr rr)
  have first : al χ.parent l r = al (χ.ω.compose E) l r := by
    refine al_of_word (word_eq_of_lt_period hω hχ.1 hE (IsTranslate.refl _)
      (IsTranslate.refl _) hf hr ?_ ?_ l)
    · have : span χ.parent = M * f + w := base.2.1
      change r < span χ.parent
      omega
    · have : span (χ.ω.compose E) = M * f + w := sP
      omega
  have Ar : al A l r = al χ.parent l r := alP r (by omega)
  refine ⟨?_, ?_⟩
  · have a : al (χ.ω.compose E) l k = al (χ.ω.compose E) l r := constP _ sP V k hk hkr
    rw [a, Ar, first]
  · rw [alP k hk, Ar]
    exact constP _ base.2.1 base.2.2.2.1 k hk hkr

/-- A word with the frame's values is the composite, up to translation. -/
private theorem Frame.isTranslate {ω : MarkedInner} {A T E : Diagram} {f M w : ℕ}
    {pY pX : Label × ℕ} (F : Frame ω A f M w pY pX) (hf : 0 < f) (hwf : w < f)
    (hE : IsConnectedSkew E) (sE : span E = M) (hT : IsConnectedSkew T) (sT : span T = M * f + w)
    (port : ∀ j ≤ M, al T pY.1 (j * f + pY.2) = al E .Y j ∧ al T pX.1 (j * f + pX.2) = al E .X j)
    (off : ∀ l : Label, ∀ r < f, (l, r) ≠ pY → (l, r) ≠ pX → ∀ k ≤ M * f + w, k % f = r →
      al T l k = al A l r) : IsTranslate (ω.compose E) T := by
  obtain ⟨sP, hC, pP, oP⟩ := F.comp E hE sE
  refine isTranslate_of_al hC hT (sP.trans sT.symm) fun l k hk => ?_
  rw [sP] at hk
  have rf : k % f < f := Nat.mod_lt _ hf
  have ek : k / f * f + k % f = k := Nat.div_add_mod' k f
  have slot : ∀ p : Label × ℕ, p.2 ≤ w → (l, k % f) = p → l = p.1 ∧ k = k / f * f + p.2 ∧
      k / f ≤ M := by
    intro p hp e
    obtain ⟨e1, e2⟩ := (Prod.mk.injEq _ _ _ _).mp (e.trans Prod.mk.eta.symm)
    refine ⟨e1, by omega, ?_⟩
    have : k / f * f < (M + 1) * f := by rw [add_mul, one_mul]; omega
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right this)
  by_cases hY : (l, k % f) = pY
  · obtain ⟨e1, e2, e3⟩ := slot pY F.leY hY
    rw [e1, e2]
    exact (port _ e3).1.trans (pP _ e3).1.symm
  by_cases hX : (l, k % f) = pX
  · obtain ⟨e1, e2, e3⟩ := slot pX F.leX hX
    rw [e1, e2]
    exact (port _ e3).2.trans (pP _ e3).2.symm
  rw [off l _ rf hY hX k hk rfl, (oP l _ rf hY hX k hk rfl).1]

/-- The outer with its two words exchanged. -/
private theorem exists_swapped {D : Diagram} (hD : IsConnectedSkew D) :
    ∃ E : Diagram, IsConnectedSkew E ∧ span E = span D ∧
      (∀ j ≤ span D, al E .Y j = al D .X j) ∧ ∀ j ≤ span D, al E .X j = al D .Y j := by
  have h := closedWord_wordX_wordY hD
  have height : ∀ k, wordHeight (fun i => 1 - wordY D i) (fun i => 1 - wordX D i) k
      = wordHeight (wordX D) (wordY D) k := fun k => by
    unfold wordHeight
    exact sum_congr rfl fun i _ => by ring
  have c : ClosedWord (span D) (fun i => 1 - wordY D i) (fun i => 1 - wordX D i) := by
    refine ⟨h.pos, ?_, ?_, fun k k1 kN => ?_, fun k hk => ?_, ?_⟩
    · simp [h.cap_zero.1, h.cap_zero.2]
    · simp [h.cap_span.1, h.cap_span.2]
    · have := h.binary k k1 kN
      omega
    · rw [height]; exact h.height_pos k hk
    · rw [height]; exact h.height_span
  obtain ⟨E, hE, sE, words, -⟩ := exists_connectedSkew_of_closedWord c
  refine ⟨E, hE, sE, fun j hj => ?_, fun j hj => ?_⟩
  · simp only [al, SkewRestorationClock.Words.support, (words j hj).2]
  · simp only [al, SkewRestorationClock.Words.support, (words j hj).1]
    ring

/-- **The two readings of one mark**: a word with a common template with `A` at `f` is a composite
on the mark of the chart of `A`, of a coequal outer. -/
theorem exists_outer (hP : PitchStatement) (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) {χ : Chart} {A T : Diagram}
    (hA : IsConnectedSkew A) (hT : IsConnectedSkew T) (hco : cellSchur A = cellSchur T)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf A) {f : ℕ} (hf : χ.period = f)
    (ht : CommonTemplate f A T) :
    ∃ E : Diagram, IsConnectedSkew E ∧ span E = span χ.D ∧ cellSchur χ.D = cellSchur E ∧
      (⟨E, χ.ω⟩ : Chart).IsProperLegal ∧ (⟨E, χ.ω⟩ : Chart).IsChartOf T := by
  obtain ⟨w, pY, pX, hwf, hf2, hM, hspanA, hwid, F, la, lb⟩ := exists_frame hP hχ hch hf
  set M := span χ.D with hMdef
  have f0 : 0 < f := by omega
  have sT : span T = M * f + w := (coequal_invariants hA hT hco).1.symm.trans hspanA
  have hVA := ht.card_variesSet_le
  have hVT := ht.symm.card_variesSet_le
  obtain ⟨⟨cA, -⟩, -⟩ := two_positions hA hf2 hM hwf hspanA hVA
  obtain ⟨⟨cT, vT, -⟩, χ', hχ', hch', hper', hwid', sD', sE', -, -, iw'⟩ :=
    two_positions hT hf2 hM hwf sT hVT
  obtain ⟨-, S, hS, hc⟩ := ht
  have inS : ∀ (E : Diagram), span E = M * f + w →
      (∀ (l : Label) (r : ℕ), r < f → (l, r) ∉ S → ∃ c : ℤ, ∀ i ≤ M * f + w, i % f = r →
        word (wordX E) (wordY E) l i = c) → diagramVariesSet E f ⊆ S := by
    intro E hE hcE v hv
    obtain ⟨hr, hvar⟩ := mem_variesSet.mp hv
    by_contra hvS
    obtain ⟨c, hc'⟩ := hcE v.1 v.2 hr hvS
    refine not_varies_iff.mpr (fun i j hi hj hir hjr => ?_) hvar
    rw [hc' i (by omega) hir, hc' j (by omega) hjr]
  have eA : diagramVariesSet A f = S :=
    eq_of_subset_of_card_le (inS A hspanA fun l r hr hv => by
      obtain ⟨c, hc⟩ := hc l r hr hv
      exact ⟨c, fun i hi hir => (hc i (by omega) hir).1⟩) (by omega)
  have eT : diagramVariesSet T f = S :=
    eq_of_subset_of_card_le (inS T sT fun l r hr hv => by
      obtain ⟨c, hc⟩ := hc l r hr hv
      exact ⟨c, fun i hi hir => (hc i (by omega) hir).2⟩) (by omega)
  -- the slots of the frame are the varying residues
  have PA : IsTranslate (χ.ω.compose χ.D) A := hch
  obtain ⟨sP, hC, pP, -⟩ := F.comp χ.D hχ.1 rfl
  have slotS : pY ∈ S ∧ pX ∈ S := by
    have mem : ∀ p : Label × ℕ, p.2 ≤ w → al A p.1 p.2 = 1 → al A p.1 (M * f + p.2) = 0 →
        p ∈ S := by
      intro p hp h1 h0
      rw [← eA]
      have ne : word (wordX A) (wordY A) p.1 p.2 ≠ word (wordX A) (wordY A) p.1 (M * f + p.2) := by
        intro e
        have := al_of_word e
        rw [h1, h0] at this
        exact one_ne_zero this
      refine mem_variesSet.mpr ⟨show p.2 < f by omega, p.2, mem_range.mpr (by omega),
        M * f + p.2, mem_range.mpr (by omega), Nat.mod_eq_of_lt (by omega), ?_, ne⟩
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have transfer : ∀ l, ∀ k ≤ M * f + w, al A l k = al (χ.ω.compose χ.D) l k := fun l k hk =>
      al_translate hC PA l k (sP.symm ▸ hk)
    have D0 : al χ.D .Y 0 = 1 ∧ al χ.D .X 0 = 1 := by
      simp [al, SkewRestorationClock.Words.support, wordX_zero, wordY_zero]
    have DM : al χ.D .Y M = 0 ∧ al χ.D .X M = 0 := by
      simp [al, SkewRestorationClock.Words.support, hMdef, wordX_span hχ.1, wordY_span hχ.1]
    have le0 : ∀ p : Label × ℕ, p.2 ≤ w → p.2 ≤ M * f + w := fun p hp => by omega
    refine ⟨mem pY F.leY ?_ ?_, mem pX F.leX ?_ ?_⟩
    · rw [transfer _ _ (le0 pY F.leY), show pY.2 = 0 * f + pY.2 by omega]
      exact (pP 0 (by omega)).1.trans D0.1
    · rw [transfer _ _ (by have := F.leY; omega)]
      exact (pP M le_rfl).1.trans DM.1
    · rw [transfer _ _ (le0 pX F.leX), show pX.2 = 0 * f + pX.2 by omega]
      exact (pP 0 (by omega)).2.trans D0.2
    · rw [transfer _ _ (by have := F.leX; omega)]
      exact (pP M le_rfl).2.trans DM.2
  have Spair : S = {pY, pX} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro u hu
      rw [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl
      exacts [slotS.1, slotS.2]
    · rw [card_pair F.ne]; exact hS
  have offT : ∀ l : Label, ∀ r < f, (l, r) ≠ pY → (l, r) ≠ pX → ∀ k ≤ M * f + w, k % f = r →
      al T l k = al A l r := by
    intro l r hr nY nX k hk hkr
    have out : (l, r) ∉ S := by
      rw [Spair, mem_insert, mem_singleton, not_or]
      exact ⟨nY, nX⟩
    obtain ⟨c, hc⟩ := hc l r hr out
    have fN : f ≤ M * f + w := by
      have : 1 * f ≤ M * f := Nat.mul_le_mul_right f (by omega)
      omega
    have a := (hc r (by omega) (Nat.mod_eq_of_lt hr)).1
    have b := (hc k (by omega) hkr).2
    exact al_of_word (b.trans a.symm)
  -- the inner of the chart of `T` is that of `A`
  obtain ⟨-, χ0, hχ0, hch0, hper0, hwid0, -, sE0, -, -, iw⟩ :=
    two_positions hA hf2 hM hwf hspanA hVA
  have sEχ : span χ.ω.E = f + w := by
    have h := hχ.2.2.2.1.span_eq
    rw [show χ.ω.period = (f : ℤ) from hf, hwid] at h
    exact_mod_cast h
  have window : ∀ (l : Label) (k : ℕ), k ≤ f + w →
      innerSel f M (word (wordX T) (wordY T) l) k
        = innerSel f M (word (wordX A) (wordY A) l) k := by
    intro l k hk
    obtain ⟨i, r, j, hr, hj, hi, hsel⟩ : ∃ i r j, r < f ∧ (j = 0 ∨ j = M) ∧
        (i = j * f + r ∧ i ≤ M * f + w) ∧ ∀ u : ℕ → ℤ, innerSel f M u k = u i := by
      by_cases h : k < f
      · exact ⟨k, k, 0, h, Or.inl rfl, ⟨by omega, by
          have : f ≤ M * f := Nat.le_mul_of_pos_left f (by omega)
          omega⟩, fun u => innerSel_lt h⟩
      have e : (M - 1) * f + k = M * f + (k - f) := by
        have : (M - 1) * f + f = M * f := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
        omega
      refine ⟨M * f + (k - f), k - f, M, ?_, Or.inr rfl, ⟨rfl, by omega⟩, fun u => ?_⟩
      · omega
      rw [innerSel_ge (by omega), e]
    rw [hsel, hsel]
    have modr : i % f = r := by
      rw [hi.1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    refine al_word ?_
    by_cases hm : (l, r) ∈ S
    · have va : al A l r = 1 ∧ al A l (M * f + r) = 0 := by
        obtain ⟨⟨-, vA, -⟩, -⟩ := two_positions hA hf2 hM hwf hspanA hVA
        exact (vA (l, r) (eA.symm ▸ hm)).2
      have vt := (vT (l, r) (eT.symm ▸ hm)).2
      rcases hj with h | h
      · have e : i = r := by rw [hi.1, h, Nat.zero_mul, Nat.zero_add]
        rw [e]; exact vt.1.trans va.1.symm
      · have e : i = M * f + r := by rw [hi.1, h]
        rw [e]; exact vt.2.trans va.2.symm
    · obtain ⟨c, hc⟩ := hc l r hr hm
      have := hc i (by omega) modr
      exact al_of_word (this.2.trans this.1.symm)
  have eqE : ∀ (ψ : Diagram), IsConnectedSkew ψ → span ψ = f + w →
      (∀ k ≤ f + w, wordX ψ k = innerSel f M (wordX A) k ∧ wordY ψ k = innerSel f M (wordY A) k) →
      ∀ (φ : Diagram), IsConnectedSkew φ → span φ = f + w →
      (∀ k ≤ f + w, wordX φ k = innerSel f M (wordX T) k ∧ wordY φ k = innerSel f M (wordY T) k) →
      IsTranslate ψ φ := by
    intro ψ hψ sψ wψ φ hφ sφ wφ
    refine isTranslate_of_words hψ hφ (sψ.trans sφ.symm) fun k hk => ?_
    rw [sψ] at hk
    constructor
    · rw [(wφ k hk).1, (wψ k hk).1]; exact window .X k hk
    · rw [(wφ k hk).2, (wψ k hk).2]; exact window .Y k hk
  have E0 : IsTranslate χ.ω.E χ0.ω.E := by
    -- both inners carry the windows of `A`
    have h := exists_phases_of_charts hP (χ := χ) (χ' := χ) hχ hχ rfl hch hch hf hA hA rfl
    have iwχ : ∀ k ≤ f + w, wordX χ.ω.E k = innerSel f M (wordX A) k ∧
        wordY χ.ω.E k = innerSel f M (wordY A) k :=
      chart_inner_words hA hχ hch hf hwid hf2 hM hwf hspanA
    refine isTranslate_of_words hχ.2.2.2.1.1 hχ0.2.2.2.1.1 (sEχ.trans sE0.symm) fun k hk => ?_
    rw [sEχ] at hk
    exact ⟨(iw.1 k hk).1.trans (iwχ k hk).1.symm, (iw.1 k hk).2.trans (iwχ k hk).2.symm⟩
  have E1 : IsTranslate χ0.ω.E χ'.ω.E :=
    eqE _ hχ0.2.2.2.1.1 sE0 iw.1 _ hχ'.2.2.2.1.1 sE' iw'.1
  obtain ⟨v, hv⟩ : ∃ v, χ'.ω.E = SkewGluing.translate v χ.ω.E := by
    obtain ⟨a, ha⟩ := E0
    obtain ⟨b, hb⟩ := E1
    exact ⟨a + b, by rw [hb, ha, SkewGluing.translate_translate, add_comm]⟩
  set η := χ'.ω.translate (-v) with hη
  have ηleg : η.IsLegal := MarkedInner.isLegal_translate (-v) hχ'.2.2.2
  have ηE : η.E = χ.ω.E := by
    change SkewGluing.translate (-v) χ'.ω.E = χ.ω.E
    rw [hv, SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
  have ηper : η.period = χ.ω.period := by
    change χ'.ω.period = χ.ω.period
    rw [show χ'.ω.period = (f : ℤ) from hper', show χ.ω.period = (f : ℤ) from hf]
  -- a chart of `T` on `η`
  have chη : (⟨χ'.D, η⟩ : Chart).IsChartOf T := by
    obtain ⟨u, hu⟩ := hch'
    have back : χ'.ω = η.translate v := by
      rw [hη, MarkedInner.translate_translate, add_neg_cancel, MarkedInner.translate_zero]
    refine ⟨u + v, ?_⟩
    rw [hu]
    change SkewGluing.translate u (χ'.ω.compose χ'.D) = _
    rw [back, MarkedInner.compose_translate, SkewGluing.translate_translate]
    rfl
  -- hence an outer read on the slots of the frame
  obtain ⟨E, hE, sE, port⟩ : ∃ E : Diagram, IsConnectedSkew E ∧ span E = M ∧
      ∀ j ≤ M, al T pY.1 (j * f + pY.2) = al E .Y j ∧ al T pX.1 (j * f + pX.2) = al E .X j := by
    have legη : (⟨χ'.D, η⟩ : Chart).IsProperLegal := by
      refine ⟨hχ'.1, hχ'.2.1, ?_, ηleg⟩
      rw [show (⟨χ'.D, η⟩ : Chart).ω.E = χ.ω.E from ηE]
      exact hχ.2.2.1
    rcases hfix hχ.2.2.2 ηleg ηE ηper with h | ⟨-, ab⟩
    · -- the same mark
      have leg : (⟨χ'.D, χ.ω⟩ : Chart).IsProperLegal := h ▸ legη
      have ch : (⟨χ'.D, χ.ω⟩ : Chart).IsChartOf T := h ▸ chη
      obtain ⟨-, hC', pP', -⟩ := F.comp χ'.D hχ'.1 sD'
      refine ⟨χ'.D, hχ'.1, sD', fun j hj => ?_⟩
      have le : ∀ p : Label × ℕ, p.2 ≤ w → j * f + p.2 ≤ span (χ.ω.compose χ'.D) := by
        intro p hp
        have := Nat.mul_le_mul_right f hj
        have s := (F.comp χ'.D hχ'.1 sD').1
        omega
      have t := al_translate hC' (show IsTranslate (χ.ω.compose χ'.D) T from ch)
      exact ⟨(t _ _ (le pY F.leY)).trans (pP' j hj).1, (t _ _ (le pX F.leX)).trans (pP' j hj).2⟩
    · -- the other ordinary reading: the outer words are exchanged
      have hcase : (χ.ω.case = .a ∧ η.case = .b) ∨ (χ.ω.case = .b ∧ η.case = .a) := by
        rcases ab with ⟨a, b, -⟩ | ⟨a, b, -⟩
        exacts [Or.inl ⟨a, b⟩, Or.inr ⟨a, b⟩]
      obtain ⟨w', qY, qX, -, -, -, hspT, -, G, ga, gb⟩ := exists_frame hP legη chη
        (f := f) (show η.period = (f : ℤ) from ηper.trans hf)
      change span T = span χ'.D * f + w' at hspT
      change Frame η T f (span χ'.D) w' qY qX at G
      rw [sD'] at hspT G
      have ew : w' = w := by omega
      subst ew
      obtain ⟨sG, hC', pG, oG⟩ := G.comp χ'.D hχ'.1 sD'
      have tr : IsTranslate (η.compose χ'.D) T := chη
      have t := al_translate hC' tr
      -- the slots of the two readings are the same two residues
      have sub : diagramVariesSet T f ⊆ {qY, qX} := by
        intro v hv
        obtain ⟨hr, hvar⟩ := mem_variesSet.mp hv
        by_contra hn
        rw [mem_insert, mem_singleton, not_or] at hn
        refine not_varies_iff.mpr (fun i j hi hj hir hjr => ?_) hvar
        have a := (oG v.1 v.2 hr hn.1 hn.2 i (by omega) hir).2
        have b := (oG v.1 v.2 hr hn.1 hn.2 j (by omega) hjr).2
        exact al_word (a.trans b.symm)
      rw [eT, Spair] at sub
      have labels : pY.1 ≠ qY.1 ∧ pX.1 ≠ qX.1 := by
        rcases hcase with ⟨a, b⟩ | ⟨a, b⟩
        · rw [(la a).1, (la a).2, (gb b).1, (gb b).2]
          exact ⟨by simp, by simp⟩
        · rw [(lb a).1, (lb a).2, (ga b).1, (ga b).2]
          exact ⟨by simp, by simp⟩
      have eY : pY = qX := by
        have := sub (mem_insert_self pY {pX})
        rw [mem_insert, mem_singleton] at this
        exact this.resolve_left fun e => labels.1 (by rw [e])
      have eX : pX = qY := by
        have := sub (mem_insert_of_mem (mem_singleton_self pX))
        rw [mem_insert, mem_singleton] at this
        exact this.resolve_right fun e => labels.2 (by rw [e])
      obtain ⟨E, hE, sE, eY', eX'⟩ := exists_swapped hχ'.1
      refine ⟨E, hE, sE.trans sD', fun j hj => ?_⟩
      have le : ∀ p : Label × ℕ, p.2 ≤ w' → j * f + p.2 ≤ span (η.compose χ'.D) := by
        intro p hp
        have := Nat.mul_le_mul_right f hj
        omega
      have jD : j ≤ span χ'.D := by omega
      refine ⟨?_, ?_⟩
      · rw [eY, t _ _ (le qX G.leX), (pG j hj).2, eY' j jD]
      · rw [eX, t _ _ (le qY G.leY), (pG j hj).1, eX' j jD]
  have off : ∀ l : Label, ∀ r < f, (l, r) ≠ pY → (l, r) ≠ pX → ∀ k ≤ M * f + w, k % f = r →
      al T l k = al A l r := offT
  have tr := F.isTranslate f0 hwf hE sE hT sT port off
  have coE : cellSchur χ.D = cellSchur E := by
    refine hfaith χ.ω hχ.2.2.2 _ _ hχ.1 hE ?_
    have a : cellSchur (χ.ω.compose χ.D) = cellSchur A := by
      obtain ⟨u, hu⟩ := PA
      rw [hu, cellSchur_translate]
    have b : cellSchur (χ.ω.compose E) = cellSchur T := by
      obtain ⟨u, hu⟩ := tr
      rw [hu, cellSchur_translate]
    rw [a, b, hco]
  refine ⟨E, hE, sE, coE, ⟨hE, two_le_card_of_span (sE ▸ hM), hχ.2.2.1, hχ.2.2.2⟩, tr⟩

private theorem uA_of_span_le {A : Diagram} (hA : IsConnectedSkew A) {k : ℕ} (hk : span A ≤ k) :
    uA hA k = 0 := by
  refine (isInput_uA hA).support k fun m => ?_
  obtain ⟨h1, h2⟩ := mem_filter.mp m
  have le := mem_range.mp h1
  have e : k = span A := by omega
  rw [e, wordY_span hA] at h2
  exact zero_ne_one h2

/-- **`lem:maximal`**: the two properties of a template of largest pitch. -/
theorem maximalTemplate_of (hP : PitchStatement) (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) (hFib : PrescribedFiberStatement) (N : ℕ) :
    MaximalTemplateStatement N := by
  intro A B h hN hF hχ0 T hT f hTB hf2 hfle ht hmax
  have hA := h.left
  -- the pair `(A, T)` is again a nonrotation pair
  have coAT : cellSchur A = cellSchur T := by
    rcases hTB with rfl | rfl
    exacts [h.coequal, h.coequal.trans (cellSchur_rotate B).symm]
  have nsame : ¬ IsTranslate A T := by
    rcases hTB with rfl | rfl
    · exact h.not_same
    rintro ⟨v, hv⟩
    have := congrArg SkewGluing.rotate hv
    rw [rotate_translate_eq, SkewGluing.rotate_rotate] at this
    exact h.not_turn ⟨-v, this⟩
  have nturn : ¬ IsTranslate (rotate A) T := by
    rcases hTB with rfl | rfl
    · exact h.not_turn
    rintro ⟨v, hv⟩
    have := congrArg SkewGluing.rotate hv
    rw [rotate_translate_eq, SkewGluing.rotate_rotate, SkewGluing.rotate_rotate] at this
    exact h.not_same ⟨-v, this⟩
  -- the chart of `A` at `f`, and the outer of `T` on the same mark
  obtain ⟨χ, hχ, hch, hper⟩ := ht.exists_chart hA hf2 hfle
  obtain ⟨E, hE, sE, coDE, hψ, chT⟩ := exists_outer hP hfix hfaith hA hT coAT hχ hch hper ht
  obtain ⟨w, pY, pX, hwf, -, hM, hspanA, -, F, -, -⟩ := exists_frame hP hχ hch hper
  set M := span χ.D with hMdef
  have hD := hχ.1
  have f0 : 0 < f := by omega
  have sT : span T = M * f + w := (coequal_invariants hA hT coAT).1.symm.trans hspanA
  -- the words of a chart of the frame
  have reads : ∀ (P Q : Diagram), IsConnectedSkew P → IsConnectedSkew Q → span Q = M →
      IsTranslate (χ.ω.compose Q) P →
      (∀ j ≤ M, al P pY.1 (j * f + pY.2) = al Q .Y j ∧ al P pX.1 (j * f + pX.2) = al Q .X j) ∧
      ∀ l : Label, ∀ r < f, (l, r) ≠ pY → (l, r) ≠ pX → ∀ k ≤ M * f + w, k % f = r →
        al P l k = al A l r ∧ al A l k = al A l r := by
    intro P Q _ hQ sQ tr
    obtain ⟨sC, hC, port, off⟩ := F.comp Q hQ sQ
    have t := al_translate hC tr
    refine ⟨fun j hj => ?_, fun l r hr nY nX k hk hkr => ?_⟩
    · have le : ∀ p : Label × ℕ, p.2 ≤ w → j * f + p.2 ≤ span (χ.ω.compose Q) := by
        intro p hp
        have := Nat.mul_le_mul_right f hj
        omega
      exact ⟨(t _ _ (le pY F.leY)).trans (port j hj).1, (t _ _ (le pX F.leX)).trans (port j hj).2⟩
    · exact ⟨(t _ _ (by omega)).trans (off l r hr nY nX k hk hkr).1,
        (off l r hr nY nX k hk hkr).2⟩
  have rA := reads A χ.D hA hD rfl hch
  have rT := reads T E hT hE sE chT
  have hmaxT : ∀ (T' : Diagram), IsConnectedSkew T' → (T' = B ∨ T' = rotate B) →
      ∀ f', 2 ≤ f' → f' ≤ span A / 2 → CommonTemplate f' A T' → f' ≤ f :=
    fun T' hT' e f' a b c => hmax T' f' hT' e a b c
  constructor
  · -- the other lag is below `f`
    by_contra lag
    have hR : IsConnectedSkew (rotate T) := isConnectedSkew_rotate hT
    have coR : cellSchur A = cellSchur (rotate T) := coAT.trans (cellSchur_rotate T).symm
    have sR : span (rotate T) = M * f + w := by rw [span_rotate, sT]
    have neR : ¬ IsTranslate A (rotate T) := by
      rintro ⟨v, hv⟩
      have := congrArg SkewGluing.rotate hv
      rw [rotate_translate_eq, SkewGluing.rotate_rotate] at this
      exact nturn ⟨-v, this⟩
    have differ : ∃ i, uA hA i ≠ uA hR i := by
      by_contra c
      push Not at c
      exact neR (eq_translate_of_uA_eq hA hR (hspanA.trans sR.symm) (funext c))
    classical
    set d := Nat.find differ with hd
    have fd : f ≤ d := by
      by_contra c
      refine lag ⟨d, by omega, fun e => Nat.find_spec differ e.symm⟩
    have d0 : 0 < d := by omega
    have agree : ∀ i < d, uA hA i = uA hR i := fun i hi => by
      have := Nat.find_min differ hi
      exact not_not.mp this
    have window := (cutWindow A (rotate T) hA hR coR d d0 agree (Nat.find_spec differ)).1
    have eqR : ∀ l : Label, ∀ k ≤ M * f + w, (k < f ∨ M * f + w < k + f) →
        al A l k = al (rotate T) l k := by
      intro l k hk c
      have := window k (by omega) (by omega)
      cases l <;> simp only [al, SkewRestorationClock.Words.support]
      · rw [this.1]
      · rw [this.2]
    have Mf : f ≤ M * f := Nat.le_mul_of_pos_left f (by omega)
    have D0 : al χ.D .Y 0 = 1 ∧ al χ.D .X 0 = 1 := by
      simp [al, SkewRestorationClock.Words.support, wordX_zero, wordY_zero]
    have DM : al χ.D .Y M = 0 ∧ al χ.D .X M = 0 := by
      simp [al, SkewRestorationClock.Words.support, hMdef, wordX_span hD, wordY_span hD]
    have E0 : al E .Y 0 = 1 ∧ al E .X 0 = 1 := by
      simp [al, SkewRestorationClock.Words.support, wordX_zero, wordY_zero]
    have EM : al E .Y M = 0 ∧ al E .X M = 0 := by
      simp [al, SkewRestorationClock.Words.support, ← sE, wordX_span hE, wordY_span hE]
    -- `A` and `T` agree on the first and last windows
    have both : ∀ l : Label, ∀ k ≤ M * f + w, (k < f ∨ M * f + w < k + f) →
        al T l k = al A l k := by
      intro l k hk c
      have rf : k % f < f := Nat.mod_lt _ f0
      have ek : k / f * f + k % f = k := Nat.div_add_mod' k f
      have slot : ∀ p : Label × ℕ, p.2 ≤ w → (l, k % f) = p → l = p.1 ∧
          k = k / f * f + p.2 ∧ (k / f = 0 ∨ k / f = M) := by
        intro p hp e
        obtain ⟨e1, e2⟩ := (Prod.mk.injEq _ _ _ _).mp (e.trans Prod.mk.eta.symm)
        refine ⟨e1, by omega, ?_⟩
        rcases c with c | c
        · exact Or.inl (Nat.div_eq_of_lt c)
        right
        have up : k / f * f < (M + 1) * f := by rw [add_mul, one_mul]; omega
        have lo : (M - 1) * f < k / f * f := by
          have : (M - 1) * f + f = M * f := by
            rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
          omega
        have a := Nat.lt_of_mul_lt_mul_right up
        have b := Nat.lt_of_mul_lt_mul_right lo
        omega
      by_cases hY : (l, k % f) = pY
      · obtain ⟨e1, e2, e3⟩ := slot pY F.leY hY
        rw [e1, e2]
        rcases e3 with e3 | e3 <;> rw [e3]
        · rw [(rT.1 0 (by omega)).1, (rA.1 0 (by omega)).1, E0.1, D0.1]
        · rw [(rT.1 M le_rfl).1, (rA.1 M le_rfl).1, EM.1, DM.1]
      by_cases hX : (l, k % f) = pX
      · obtain ⟨e1, e2, e3⟩ := slot pX F.leX hX
        rw [e1, e2]
        rcases e3 with e3 | e3 <;> rw [e3]
        · rw [(rT.1 0 (by omega)).2, (rA.1 0 (by omega)).2, E0.2, D0.2]
        · rw [(rT.1 M le_rfl).2, (rA.1 M le_rfl).2, EM.2, DM.2]
      rw [(rT.2 l _ rf hY hX k hk rfl).1, (rA.2 l _ rf hY hX k hk rfl).2]
    -- the exchange of labels and `i ↦ w - i` turns one window into the other
    have star : ∀ l : Label, ∀ k < f, al A l k = 1 - al A l.swap (M * f + w - k) := by
      intro l k hk
      rw [eqR l k (by omega) (Or.inl hk), al_turn hT sT (by omega), both _ _ (by omega)
        (Or.inr (by omega))]
    have pair : pX = (pY.1.swap, w - pY.2) := by
      have rY := F.leY
      have one : al A pY.1 pY.2 = 1 := by
        have := (rA.1 0 (by omega)).1
        rw [zero_mul, zero_add, D0.1] at this
        exact this
      have zero : al A pY.1 (M * f + pY.2) = 0 := (rA.1 M le_rfl).1.trans DM.1
      have s1 := star pY.1 pY.2 (by omega)
      rw [one, show M * f + w - pY.2 = M * f + (w - pY.2) by omega] at s1
      set ρ := w - pY.2 with hρ
      have sw : pY.1.swap ≠ pY.1 := by cases pY.1 <;> simp [Label.swap]
      have swsw : pY.1.swap.swap = pY.1 := by cases pY.1 <;> rfl
      by_contra ne
      have nY : (pY.1.swap, ρ) ≠ pY := fun e => sw (congrArg Prod.fst e)
      have md : (M * f + ρ) % f = ρ := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have c := (rA.2 pY.1.swap ρ (by omega) nY (fun e => ne e.symm) (M * f + ρ) (by omega)
        md).2
      have s2 := star pY.1.swap ρ (by omega)
      rw [swsw, show M * f + w - ρ = M * f + pY.2 by omega, zero] at s2
      omega
    have pX1 : pX.1 = pY.1.swap := by rw [pair]
    have pX2 : pX.2 = w - pY.2 := by rw [pair]
    have swsw : ∀ l : Label, l.swap.swap = l := fun l => by cases l <;> rfl
    have sER : span (rotate E) = M := by rw [span_rotate, sE]
    have hER : IsConnectedSkew (rotate E) := isConnectedSkew_rotate hE
    -- so the turn of `T` is read on the same mark, on the turned outer
    have trR : IsTranslate (χ.ω.compose (rotate E)) (rotate T) := by
      refine F.isTranslate f0 hwf hER sER hR sR (fun j hj => ?_) (fun l r hr nY nX k hk hkr => ?_)
      · have rY := F.leY
        have jf := Nat.mul_le_mul_right f hj
        have split : (M - j) * f + j * f = M * f := by
          rw [← add_mul, Nat.sub_add_cancel hj]
        constructor
        · rw [al_turn hT sT (by omega), al_turn hE sE hj, ← pX1,
            show M * f + w - (j * f + pY.2) = (M - j) * f + pX.2 by omega,
            (rT.1 _ (Nat.sub_le _ _)).2]
          rfl
        · have e : pX.1.swap = pY.1 := by rw [pX1, swsw]
          rw [al_turn hT sT (by omega), al_turn hE sE hj, e,
            show M * f + w - (j * f + pX.2) = (M - j) * f + pY.2 by omega,
            (rT.1 _ (Nat.sub_le _ _)).1]
          rfl
      · have rk : r ≤ k := hkr ▸ Nat.mod_le _ _
        have rN : r ≤ M * f + w := by omega
        set ρ := (M * f + w - r) % f with hρ
        have ρf : ρ < f := Nat.mod_lt _ f0
        have md : (M * f + w - k) % f = ρ := by
          have e := Nat.mod_add_div k f
          rw [hkr] at e
          have : M * f + w - r = (M * f + w - k) + f * (k / f) := by omega
          rw [hρ, this, Nat.add_mul_mod_self_left]
        -- a slot in the reflected class comes from a slot
        have refl : ∀ q < f, q ≤ w → ρ = q → r = w - q := by
          intro q _ qw e
          have d := Nat.mod_add_div (M * f + w - r) f
          rw [← hρ, e] at d
          have m : (r + q) % f = w % f := by
            have : (r + q + f * ((M * f + w - r) / f)) % f = (M * f + w) % f := by
              congr 1; omega
            rwa [Nat.add_mul_mod_self_left, Nat.add_comm (M * f), Nat.add_mul_mod_self_right]
              at this
          rw [Nat.mod_eq_of_lt hwf] at m
          have dd := Nat.mod_add_div (r + q) f
          rw [m] at dd
          have : (r + q) / f < 2 := by
            refine (Nat.div_lt_iff_lt_mul f0).mpr ?_
            omega
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp this) with h0 | h1
          · rw [h0, mul_zero] at dd; omega
          · rw [h1, mul_one] at dd; omega
        have nY' : (l.swap, ρ) ≠ pY := by
          intro e
          have e1 : l.swap = pY.1 := congrArg Prod.fst e
          have e2 : ρ = pY.2 := congrArg Prod.snd e
          have := F.leY
          refine nX (Prod.ext ?_ ?_)
          · change l = pX.1
            rw [pX1, ← e1, swsw]
          · change r = pX.2
            rw [pX2]; exact refl _ (by omega) F.leY e2
        have nX' : (l.swap, ρ) ≠ pX := by
          intro e
          have e1 : l.swap = pX.1 := congrArg Prod.fst e
          have e2 : ρ = pX.2 := congrArg Prod.snd e
          have := F.leX
          have := F.leY
          refine nY (Prod.ext ?_ ?_)
          · change l = pY.1
            rw [← swsw l, e1, pX1, swsw]
          · change r = pY.2
            have := refl _ (by omega) F.leX e2
            omega
        rw [al_turn hT sT hk, (rT.2 l.swap ρ ρf nY' nX' _ (Nat.sub_le _ _) md).1,
          star l r hr, (rA.2 l.swap ρ ρf nY' nX' _ (Nat.sub_le _ _) hρ.symm).2]
    -- the outers are a nonrotation pair of smaller span
    have coDR : cellSchur χ.D = cellSchur (rotate E) := coDE.trans (cellSchur_rotate E).symm
    have pairDE : IsNonrotationPair χ.D E := by
      refine ⟨hD, hE, coDE, fun tr => ?_, fun tr => ?_⟩
      · have t := al_translate hD tr
        have trT : IsTranslate (χ.ω.compose χ.D) T := by
          refine F.isTranslate f0 hwf hD rfl hT sT (fun j hj => ?_)
            (fun l r hr nY nX k hk hkr => (rT.2 l r hr nY nX k hk hkr).1)
          rw [(rT.1 j hj).1, (rT.1 j hj).2]
          exact ⟨t _ _ hj, t _ _ hj⟩
        obtain ⟨sC, hC, -, -⟩ := F.comp χ.D hD rfl
        have a := al_translate hC (show IsTranslate (χ.ω.compose χ.D) A from hch)
        have b := al_translate hC trT
        refine nsame (isTranslate_of_al hA hT (hspanA.trans sT.symm) fun l k hk => ?_)
        rw [a l k (by omega), b l k (by omega)]
      · have trD : IsTranslate χ.D (rotate E) := by
          obtain ⟨v, hv⟩ := tr
          refine ⟨-v, ?_⟩
          conv_lhs => rw [hv]
          rw [rotate_translate_eq, SkewGluing.rotate_rotate]
        have t := al_translate hD trD
        have trT : IsTranslate (χ.ω.compose χ.D) (rotate T) := by
          obtain ⟨sC, hC, port, off⟩ := F.comp (rotate E) hER sER
          have t' := al_translate hC trR
          refine F.isTranslate f0 hwf hD rfl hR sR (fun j hj => ?_)
            (fun l r hr nY nX k hk hkr => ?_)
          · have le : ∀ p : Label × ℕ, p.2 ≤ w → j * f + p.2 ≤ span (χ.ω.compose (rotate E)) := by
              intro p hp
              have := Nat.mul_le_mul_right f hj
              omega
            rw [t' _ _ (le pY F.leY), t' _ _ (le pX F.leX), (port j hj).1, (port j hj).2]
            exact ⟨t _ _ hj, t _ _ hj⟩
          · rw [t' l k (by omega)]
            exact (off l r hr nY nX k hk hkr).1
        obtain ⟨sC, hC, -, -⟩ := F.comp χ.D hD rfl
        have a := al_translate hC (show IsTranslate (χ.ω.compose χ.D) A from hch)
        have b := al_translate hC trT
        refine neR (isTranslate_of_al hA hR (hspanA.trans sR.symm) fun l k hk => ?_)
        rw [a l k (by omega), b l k (by omega)]
    have ML : M < span A := by
      have : M * 2 ≤ M * f := Nat.mul_le_mul_left M hf2
      omega
    obtain ⟨ψ, hψ1, hψ2⟩ := hF M (by omega) χ.D E pairDE rfl
    obtain ⟨T', -, k, hT', hk2, hkM, htk⟩ :=
      exists_commonTemplate hP hFib hD hE coDE ⟨ψ, hψ1, hψ2⟩
    have hω : (⟨E, χ.ω⟩ : Chart).ω = χ.ω := rfl
    rcases hT' with rfl | rfl
    · exact not_commonTemplate_outers_of_max hP hχ hψ hω hch chT hper hA hT coAT.symm
        (hmaxT T hT hTB) hk2 hkM htk
    · have hψR : (⟨rotate E, χ.ω⟩ : Chart).IsProperLegal :=
        ⟨hER, two_le_card_of_span (sER ▸ hM), hχ.2.2.1, hχ.2.2.2⟩
      have eR : rotate T = B ∨ rotate T = rotate B := by
        rcases hTB with rfl | rfl
        exacts [Or.inr rfl, Or.inl SkewGluing.rotate_rotate]
      exact not_commonTemplate_outers_of_max hP hχ hψR rfl hch trR hper hA hR coR.symm
        (hmaxT _ hR eR) hk2 hkM htk
  · -- divisibility, from `R = S(z^f)`
    intro i ne below
    have off : ∀ l : Label, ∀ r < f, (l, r) ≠ pY → (l, r) ≠ pX → ∃ c : ℤ,
        ∀ k ≤ M * f + w, k % f = r → al A l k = c ∧ al T l k = c := by
      intro l r hr nY nX
      exact ⟨al A l r, fun k hk hkr =>
        ⟨(rA.2 l r hr nY nX k hk hkr).2, (rT.2 l r hr nY nX k hk hkr).1⟩⟩
    obtain ⟨S, S0, rel, -, -⟩ := port_quotient hA hT hD hE (b := f) (w := w) (M := M) (by omega) hwf
      hspanA sT rfl sE coDE F.leY F.leX F.ne rA.1 rT.1 off
    have iN : i < M * f + w := by
      by_contra c
      refine ne ?_
      rw [uA_of_span_le hT (by omega), uA_of_span_le hA (by omega)]
    have S00 : PowerSeries.coeff 0 S = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, S0]
    have expand : ∀ k < M * f + w, uA hT k
        = ∑ j ∈ range (k / f + 1), PowerSeries.coeff j S * uA hA (k - j * f) := by
      intro k hk
      rw [rel k hk, coeff_expand_mul_sum]
      exact sum_congr rfl fun j _ => by rw [PowerSeries.coeff_mk]
    have zero : ∀ j, 0 < j → j * f < i → PowerSeries.coeff j S = 0 := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        intro j0 ji
        have e := expand (j * f) (by omega)
        rw [below _ ji, Nat.mul_div_cancel _ f0, sum_range_succ, Nat.sub_self, uA_zero,
          mul_one] at e
        have head : ∑ m ∈ range j, PowerSeries.coeff m S * uA hA (j * f - m * f)
            = uA hA (j * f) := by
          rw [sum_eq_single 0]
          · rw [S00, one_mul, zero_mul, Nat.sub_zero]
          · intro m hm m0
            rw [mem_range] at hm
            have := Nat.mul_le_mul_right f hm.le
            rw [ih m hm (Nat.pos_of_ne_zero m0) (by omega), zero_mul]
          · exact fun c => absurd (mem_range.mpr j0) c
        rw [head] at e
        exact left_eq_add.mp e
    by_contra nd
    refine ne ?_
    rw [expand i iN, sum_eq_single 0]
    · rw [S00, one_mul, zero_mul, Nat.sub_zero]
    · intro m hm m0
      rw [mem_range] at hm
      have le : m * f ≤ i := (Nat.le_div_iff_mul_le f0).mp (Nat.lt_succ_iff.mp hm)
      have lt : m * f < i := lt_of_le_of_ne le fun c => nd ⟨m, by rw [← c, mul_comm]⟩
      rw [zero m (Nat.pos_of_ne_zero m0) lt, zero_mul]
    · exact fun c => absurd (mem_range.mpr (Nat.succ_pos _)) c

/-- **`lem:port-quotient`** for two charts in the same reading with coequal parents: the outers
are coequal, and `U_G = S(z^f) U_F` through the true terminal, where `S` carries the first
difference of the inputs of the outers. -/
theorem portQuotient_of_charts (hP : PitchStatement) (hfaith : FaithfulCompositionStatement)
    {χ χ' : Chart} {F G : Diagram} (hF : IsConnectedSkew F) (hG : IsConnectedSkew G)
    (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal) (hω : χ'.ω = χ.ω) (chF : χ.IsChartOf F)
    (chG : χ'.IsChartOf G) (h : cellSchur F = cellSchur G) {f : ℕ} (hf : χ.period = f)
    (f0 : f ≠ 0) :
    cellSchur χ.D = cellSchur χ'.D ∧ ∃ S : PowerSeries HField,
      PowerSeries.constantCoeff S = 1 ∧
      (∀ k < span F, uA hG k
        = PowerSeries.coeff k (PowerSeries.expand f f0 S * PowerSeries.mk (uA hF))) ∧
      ∀ τ, (∀ j < τ, uA hχ.1 j = uA hχ'.1 j) → uA hχ.1 τ ≠ uA hχ'.1 τ →
        (∀ j, 0 < j → j < τ → PowerSeries.coeff j S = 0) ∧ PowerSeries.coeff τ S ≠ 0 := by
  have co := cellSchur_outer_eq hfaith hχ hχ' hω chF chG h
  obtain ⟨w, pY, pX, hwf, -, -, hspanF, -, Fr, -, -⟩ := exists_frame hP hχ chF hf
  have sD' : span χ'.D = span χ.D := (coequal_invariants hχ.1 hχ'.1 co).1.symm
  have sG : span G = span χ.D * f + w := (coequal_invariants hF hG h).1.symm.trans hspanF
  have reads : ∀ (P Q : Diagram), IsConnectedSkew Q → span Q = span χ.D →
      IsTranslate (χ.ω.compose Q) P →
      (∀ j ≤ span χ.D, al P pY.1 (j * f + pY.2) = al Q .Y j ∧
        al P pX.1 (j * f + pX.2) = al Q .X j) ∧
      ∀ l : Label, ∀ r < f, (l, r) ≠ pY → (l, r) ≠ pX → ∀ k ≤ span χ.D * f + w, k % f = r →
        al P l k = al F l r ∧ al F l k = al F l r := by
    intro P Q hQ sQ tr
    obtain ⟨sC, hC, port, off⟩ := Fr.comp Q hQ sQ
    have t := al_translate hC tr
    refine ⟨fun j hj => ?_, fun l r hr nY nX k hk hkr => ?_⟩
    · have le : ∀ p : Label × ℕ, p.2 ≤ w → j * f + p.2 ≤ span (χ.ω.compose Q) := by
        intro p hp
        have := Nat.mul_le_mul_right f hj
        omega
      exact ⟨(t _ _ (le pY Fr.leY)).trans (port j hj).1,
        (t _ _ (le pX Fr.leX)).trans (port j hj).2⟩
    · exact ⟨(t _ _ (by omega)).trans (off l r hr nY nX k hk hkr).1,
        (off l r hr nY nX k hk hkr).2⟩
  have rF := reads F χ.D hχ.1 rfl chF
  have chG' : IsTranslate (χ.ω.compose χ'.D) G := by
    rw [← hω]; exact chG
  have rG := reads G χ'.D hχ'.1 sD' chG'
  obtain ⟨S, S0, rel, lag, -⟩ := port_quotient hF hG hχ.1 hχ'.1 (b := f) (w := w)
    (M := span χ.D) f0 hwf hspanF sG rfl sD' co Fr.leY Fr.leX Fr.ne rF.1 rG.1
    (fun l r hr nY nX => ⟨al F l r, fun k hk hkr =>
      ⟨(rF.2 l r hr nY nX k hk hkr).2, (rG.2 l r hr nY nX k hk hkr).1⟩⟩)
  exact ⟨co, S, S0, fun k hk => rel k (hspanF ▸ hk), lag⟩

/-- **`lem:maximal`** from the cited statements. -/
theorem maximalPitch_of_cited (hP : PitchStatement) (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) (hFib : PrescribedFiberStatement) (N : ℕ) :
    MaximalPitchStatement N :=
  maximalPitch_of hP hFib (maximalTemplate_of hP hfix hfaith hFib N)

end SkewExistenceAyb.Induction
