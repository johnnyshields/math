/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.Lift
import SkewExistenceAyb.Induction.OrdinaryExclusion

/-!
# `subsec:relocation`: mixed marks

With the common outer (`MixedCommonOuterStatement`) oriented words with both variable slots on one
label carry the pitch data, so the relocation claim holds for every mark type when `gcd f e >= 2`.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words Finset

private abbrev sm (A : Diagram) (l : Label) (i : ℕ) : ℤ :=
  SkewRestorationClock.Words.support (wordX A) (wordY A) l i

/-- **The pitch data of an oriented word with mixed slots**, given the common outer. -/
theorem exists_pitchData_mixed (hMC : MixedCommonOuterStatement) {C : Diagram}
    (hC : IsConnectedSkew C) {f : ℕ} (ho : IsOrientedWord C hC f)
    (hmix : ∃ (l : Label) (a b : ℕ), diagramVariesSet C f = {(l, a), (l, b)}) :
    ∃ v1 v2, PitchData C f v1 v2 := by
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
  obtain ⟨⟨cC, vC, -, -⟩, -⟩ := two_positions hC hf2 hM2 hwf (hN ▸ hNM) hVC
  obtain ⟨⟨cD, vD, -, -⟩, -⟩ := two_positions hD hf2 hM2 hwf (hsD ▸ hNM) hVD
  obtain ⟨χ, χ', hχ, hχ', hch, hch', hper, hω, houter⟩ := hMC C D f hn hf2 hfN ht hmix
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
  -- numbers of the chart and the phases
  obtain ⟨hspanF, hM', -, hwidlt⟩ := chart_numbers hχ hch hper
  have hwid : χ.ω.width = w := by
    have e : span χ.D * f + χ.ω.width = M * f + w := hspanF.symm.trans (hN ▸ hNM)
    have := congrArg (fun k => k % f) e
    simp only [Nat.mul_add_mod_self_right] at this
    rwa [Nat.mod_eq_of_lt hwidlt, Nat.mod_eq_of_lt hwf] at this
  have hMs : span χ.D = M := by
    have e : span χ.D * f = M * f := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega) e
  obtain ⟨s, t, hph, -, -, hVs, hports⟩ :=
    chart_phases hC hχ hch hper hwid hf2 hM2 hwf (hN ▸ hNM) hVC
  -- the second word reads its outer at the same phases
  have hper' : χ'.period = f := by rw [← hper]; exact congrArg MarkedInner.period hω
  have hMs' : span χ'.D = M := by
    obtain ⟨h', -, -, -⟩ := chart_numbers hχ' hch' hper'
    rw [hω, hsD] at h'
    have e : span χ'.D * f = M * f := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega) e
  have portsD : ∀ j ≤ M, PortEquations χ.ω.case (wordX D) (wordY D) f s t j
      (wordX χ'.D j) (wordY χ'.D j) := by
    intro j hj
    have hD' := hχ'.1
    obtain ⟨u, hu⟩ := hch'
    have hu' : D = translate u (χ.ω.compose χ'.D) := by rw [hu, Chart.parent, hω]
    have hC'' : IsConnectedSkew (χ.ω.compose χ'.D) := hχ.2.2.2.isConnectedSkew_compose hD'
    have hspanC : span (χ.ω.compose χ'.D) = N := by rw [← hsD, hu', span_translate]
    have h1 := compose_ports_words hχ.2.2.2 hper hph hD' (j := j) (by omega)
    obtain ⟨-, -, -, -, hs1, -, ht1⟩ : True ∧ True ∧ True ∧ True ∧ s ≤ w ∧ True ∧ t ≤ w := by
      obtain ⟨⟨hs0, hs1, ht0, ht1⟩, -, -, -, -, -⟩ := MarkedInner.HasPhases.facts hχ.2.2.2 hph
      have : (χ.ω.widthZ : ℤ) = (w : ℤ) := by unfold MarkedInner.widthZ; rw [hwid]
      exact ⟨trivial, trivial, trivial, trivial, by omega, trivial, by omega⟩
    have hjp : j * f ≤ M * f := Nat.mul_le_mul_right f hj
    have hsN : j * f + s ≤ span (χ.ω.compose χ'.D) := by omega
    have htN : j * f + t ≤ span (χ.ω.compose χ'.D) := by omega
    have e1 : wordX D (j * f + s) = wordX (χ.ω.compose χ'.D) (j * f + s) := by
      rw [hu']; exact wordX_translate hC'' u hsN
    have e2 : wordX D (j * f + t) = wordX (χ.ω.compose χ'.D) (j * f + t) := by
      rw [hu']; exact wordX_translate hC'' u htN
    have e3 : wordY D (j * f + s) = wordY (χ.ω.compose χ'.D) (j * f + s) := by
      rw [hu']; exact wordY_translate hC'' u hsN
    have e4 : wordY D (j * f + t) = wordY (χ.ω.compose χ'.D) (j * f + t) := by
      rw [hu']; exact wordY_translate hC'' u htN
    unfold PortEquations at h1 ⊢
    cases hcase : χ.ω.case <;> simp only [hcase] at h1 ⊢ <;> simp only [e1, e2, e3, e4] <;>
      exact h1
  -- the slot reading the outer `Y` and the slot reading the outer `X`
  obtain ⟨l, a, b, hab⟩ := hmix
  obtain ⟨pY, pX, hVp, hread⟩ : ∃ pY pX : ℕ, diagramVariesSet C f = {(l, pY), (l, pX)} ∧
      ∀ (E : Diagram) (Z : Diagram), (∀ j ≤ M, PortEquations χ.ω.case (wordX E) (wordY E) f s t j
          (wordX Z j) (wordY Z j)) → ∀ j ≤ M,
        sm E l (j * f + pY) = sm Z .Y j ∧ sm E l (j * f + pX) = sm Z .X j := by
    have m1 : (l, a) ∈ portSlots χ.ω.case s t := by rw [← hVs, hab]; simp
    have m2 : (l, b) ∈ portSlots χ.ω.case s t := by rw [← hVs, hab]; simp
    have two : (portSlots χ.ω.case s t).card = 2 := by rw [← hVs]; exact cC
    cases hcase : χ.ω.case <;> rw [hcase] at m1 m2 two hVs
    · exfalso
      have hab' : a = b := by
        cases l <;> simp [portSlots] at m1 m2 <;> omega
      rw [hab'] at hab
      rw [hab, pair_eq_singleton, card_singleton] at cC
      omega
    · exfalso
      have hab' : a = b := by
        cases l <;> simp [portSlots] at m1 m2 <;> omega
      rw [hab'] at hab
      rw [hab, pair_eq_singleton, card_singleton] at cC
      omega
    · have lX : l = .X := by
        cases l
        · rfl
        · simp [portSlots] at m1
      subst lX
      refine ⟨t, s, ?_, fun E Z h j hj => ?_⟩
      · rw [hVs]; ext v; simp [portSlots, or_comm]
      · have p := h j hj
        simp only [PortEquations] at p
        obtain ⟨p1, p2⟩ := p
        constructor
        · change 1 - wordX E (j * f + t) = wordY Z j
          omega
        · change 1 - wordX E (j * f + s) = 1 - wordX Z j
          omega
    · have lY : l = .Y := by
        cases l
        · simp [portSlots] at m1
        · rfl
      subst lY
      refine ⟨t, s, ?_, fun E Z h j hj => ?_⟩
      · rw [hVs]; ext v; simp [portSlots]
      · have p := h j hj
        simp only [PortEquations] at p
        obtain ⟨p1, p2⟩ := p
        exact ⟨p1, p2⟩
  have mY : (l, pY) ∈ diagramVariesSet C f := by rw [hVp]; simp
  have mX : (l, pX) ∈ diagramVariesSet C f := by rw [hVp]; simp
  have neYX : pY ≠ pX := by
    intro e
    rw [hVp, e, pair_eq_singleton, card_singleton] at cC
    omega
  have inV : ∀ v : Label × ℕ, v = (l, pY) ∨ v = (l, pX) → v ∈ diagramVariesSet C f := by
    rintro v (rfl | rfl)
    exacts [mY, mX]
  have ltf : ∀ v, v ∈ diagramVariesSet C f → v.2 < f := fun v h => (mem_variesSet.mp h).1
  have lew : ∀ v, v ∈ diagramVariesSet C f → v.2 ≤ w := fun v h => (vC v h).1
  have site : ∀ r ≤ w, ∀ j ≤ M, j * f + r ≤ N := by
    intro r hr j hj
    have : j * f ≤ M * f := Nat.mul_le_mul_right f hj
    omega
  have readC := hread C χ.D hports
  have readD := hread D χ'.D portsD
  have cwZ := closedWord_wordX_wordY hχ.1
  -- the outer heights
  have pairsum : ∀ j ≤ M, sm C l (j * f + pY) + sm C l (j * f + pX) - 1
      = wordY χ.D j - wordX χ.D j := by
    intro j hj
    rw [(readC j hj).1, (readC j hj).2]
    simp only [sm, SkewRestorationClock.Words.support]; ring
  have sums : ∀ j ≤ M, ∑ i ∈ range (j + 1), (sm C l (i * f + pY) + sm C l (i * f + pX) - 1)
      = wordHeight (wordX χ.D) (wordY χ.D) j := by
    intro j hj
    exact sum_congr rfl fun i hi => pairsum i (by have := mem_range.mp hi; omega)
  have h0 : wordHeight (wordX χ.D) (wordY χ.D) M = 0 := by rw [← hMs]; exact cwZ.height_span
  have total : ∑ j ∈ range (M + 1), sm C l (j * f + pY)
      + ∑ j ∈ range (M + 1), sm C l (j * f + pX) = M + 1 := by
    have := sums M le_rfl
    rw [h0, sum_sub_distrib, sum_add_distrib, sum_const, card_range] at this
    simp only [nsmul_eq_mul, mul_one] at this
    push_cast at this ⊢
    omega
  -- equal counts, from the coequal outers
  have counts : ∀ (m : Label) (r : ℕ),
      (∀ (E Z : Diagram), (∀ j ≤ M, PortEquations χ.ω.case (wordX E) (wordY E) f s t j
          (wordX Z j) (wordY Z j)) → ∀ j ≤ M, sm E l (j * f + r) = sm Z m j) →
      ∑ j ∈ range (M + 1), sm C l (j * f + r) = ∑ j ∈ range (M + 1), sm D l (j * f + r) := by
    intro m r h
    have e := sum_support_eq hχ.1 hχ'.1 houter m
    rw [hMs] at e
    rw [sum_congr rfl fun j hj => h C χ.D hports j (by have := mem_range.mp hj; omega),
      sum_congr rfl fun j hj => h D χ'.D portsD j (by have := mem_range.mp hj; omega)]
    exact e
  have nY := counts .Y pY fun E Z h j hj => (hread E Z h j hj).1
  have nX := counts .X pX fun E Z h j hj => (hread E Z h j hj).2
  have bin : ∀ (E : Diagram), IsConnectedSkew E → span E = N → ∀ r ≤ w,
      ∀ j ≤ M, sm E l (j * f + r) = 0 ∨ sm E l (j * f + r) = 1 := fun E hE hsE r hr j hj =>
    support_binary (closedWord_wordX_wordY hE) l (by rw [hsE]; exact site r hr j hj)
  have ends : ∀ (E : Diagram), (∀ v ∈ diagramVariesSet E f, v.2 ≤ w ∧
      support (wordX E) (wordY E) v.1 v.2 = 1 ∧
      support (wordX E) (wordY E) v.1 (M * f + v.2) = 0) → diagramVariesSet E f = S →
      ∀ v ∈ diagramVariesSet C f, sm E v.1 (0 * f + v.2) = 1 ∧ sm E v.1 (M * f + v.2) = 0 := by
    intro E hE eE v hv
    have := hE v (by rw [eE, ← eC]; exact hv)
    rw [Nat.zero_mul, Nat.zero_add]
    exact ⟨this.2.1, this.2.2⟩
  have cY := ends C vC eC _ mY
  have cX := ends C vC eC _ mX
  have dY := ends D vD eD _ mY
  have dX := ends D vD eD _ mX
  have notext : ¬ (∑ j ∈ range (M + 1), sm C l (j * f + pY) = 1 ∨
      ∑ j ∈ range (M + 1), sm C l (j * f + pY) = M) := by
    intro hx
    have hy : ∑ j ∈ range (M + 1), sm C l (j * f + pX) = 1 ∨
        ∑ j ∈ range (M + 1), sm C l (j * f + pX) = M := by omega
    have eqY := string_unique (bin C hC rfl pY (lew _ mY)) (bin D hD hsD pY (lew _ mY))
      cY.1 dY.1 cY.2 dY.2 nY hx
    have eqX := string_unique (bin C hC rfl pX (lew _ mX)) (bin D hD hsD pX (lew _ mX))
      cX.1 dX.1 cX.2 dX.2 nX hy
    have all : ∀ (m : Label), ∀ i ≤ N, sm C m i = sm D m i := by
      intro m i hi
      by_cases hm : (m, i % f) ∈ S
      · rw [← eC, hVp, mem_insert, mem_singleton, Prod.mk.injEq, Prod.mk.injEq] at hm
        have key : ∀ r, i % f = r → ∃ j ≤ M, j * f + r = i := fun r e =>
          ⟨i / f, Nat.div_le_div_right hi, e ▸ Nat.div_add_mod' i f⟩
        rcases hm with ⟨rfl, e⟩ | ⟨rfl, e⟩
        · obtain ⟨j, hj, hji⟩ := key pY e
          rw [← hji]; exact eqY j hj
        · obtain ⟨j, hj, hji⟩ := key pX e
          rw [← hji]; exact eqX j hj
      · obtain ⟨c, hc⟩ := hc m (i % f) (Nat.mod_lt _ (by omega)) hm
        have w1 := (hc i hi rfl).1
        have w2 := (hc i hi rfl).2
        cases m <;> simp only [word] at w1 w2 <;>
          simp only [sm, SkewRestorationClock.Words.support, w1, w2]
    have bX : boundaryX C = boundaryX D := by
      ext i
      simp only [boundaryX, mem_filter, mem_range, hsD, ← hN]
      refine and_congr_right fun hi => ?_
      have := all .X i (by omega)
      simp only [sm, SkewRestorationClock.Words.support] at this
      omega
    have bY : boundaryY C = boundaryY D := by
      ext i
      simp only [boundaryY, mem_filter, mem_range, hsD, ← hN]
      refine and_congr_right fun hi => ?_
      have := all .Y i (by omega)
      simp only [sm, SkewRestorationClock.Words.support] at this
      omega
    exact hn.not_same (eq_translate_of_boundary hC hD hsD.symm bX bY)
  have range1 : ∀ r ≤ w, sm C l (0 * f + r) = 1 → sm C l (M * f + r) = 0 →
      1 ≤ ∑ j ∈ range (M + 1), sm C l (j * f + r) ∧
        ∑ j ∈ range (M + 1), sm C l (j * f + r) ≤ M := by
    intro r hr h0' h1
    have nn : ∀ j ∈ range (M + 1), 0 ≤ sm C l (j * f + r) ∧ sm C l (j * f + r) ≤ 1 := by
      intro j hj
      have := mem_range.mp hj
      rcases bin C hC rfl r hr j (by omega) with e | e <;> omega
    constructor
    · have := single_le_sum (f := fun j => sm C l (j * f + r)) (fun j hj => (nn j hj).1)
        (mem_range.mpr (Nat.succ_pos M))
      omega
    · rw [sum_range_succ, h1, add_zero]
      have := sum_le_sum (s := range M) (f := fun j => sm C l (j * f + r)) (g := fun _ => (1 : ℤ))
        fun j hj => (nn j (mem_range.mpr (by have := mem_range.mp hj; omega))).2
      simpa using this
  have rY := range1 pY (lew _ mY) cY.1 cY.2
  have rX := range1 pX (lew _ mX) cX.1 cX.2
  have hM3 : 3 ≤ M := by omega
  have two : ∀ r ≤ w, r < f → 2 ≤ ∑ j ∈ range (M + 1), sm C l (j * f + r) →
      ∑ j ∈ range (M + 1), sm C l (j * f + r) + 1 ≤ M → ∀ z : ℤ, z = 0 ∨ z = 1 →
      ∃ i ≤ N, ∃ j ≤ N, i ≠ j ∧ i % f = r ∧ j % f = r ∧ sm C l i = z ∧ sm C l j = z := by
    intro r hr hrf lo hi z hz
    have count : 1 < ((range (M + 1)).filter fun j => sm C l (j * f + r) = z).card := by
      have e : ∑ j ∈ range (M + 1), sm C l (j * f + r)
          = (((range (M + 1)).filter fun j => sm C l (j * f + r) = 1).card : ℤ) := by
        rw [card_filter]
        push_cast
        refine sum_congr rfl fun j hj => ?_
        have := mem_range.mp hj
        rcases bin C hC rfl r hr j (by omega) with e | e <;> simp [e]
      rcases hz with rfl | rfl
      · have split := card_filter_add_card_filter_not (s := range (M + 1))
          (fun j => sm C l (j * f + r) = 1)
        have eq0 : (range (M + 1)).filter (fun j => ¬ sm C l (j * f + r) = 1)
            = (range (M + 1)).filter fun j => sm C l (j * f + r) = 0 := by
          refine filter_congr fun j hj => ?_
          have := mem_range.mp hj
          rcases bin C hC rfl r hr j (by omega) with e | e <;> simp [e]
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
  refine ⟨(l, pY), (l, pX),
    { ne := fun e => neYX (congrArg Prod.snd e)
      lt1 := ltf _ mY
      lt2 := ltf _ mX
      three := by
        have : 3 * f ≤ M * f := Nat.mul_le_mul_right f hM3
        omega
      const := ?_
      two := ?_
      head := fun v hv => by
        have := (vC v (inV v hv)).2.1
        exact this
      tail := fun v hv => by rw [← hN, ← hM]; exact (vC v (inV v hv)).2.2
      strict := fun j hj => by
        rw [← hN, ← hM] at hj
        dsimp only
        rw [sums j (by omega)]
        exact cwZ.height_pos j (by omega)
      closed := by
        rw [← hN, ← hM]
        dsimp only
        rw [sums M le_rfl]
        exact h0
      le1 := lew _ mY
      le2 := lew _ mX }⟩
  · intro m i hi j hj hij n1 n2
    have nv : (m, i % f) ∉ diagramVariesSet C f := by
      rw [hVp, mem_insert, mem_singleton, not_or]
      exact ⟨n1, n2⟩
    have const := not_varies_iff.mp fun hc => nv (mem_variesSet.mpr ⟨Nat.mod_lt _ (by omega), hc⟩)
    have := const i j hi hj rfl hij.symm
    cases m <;> simp only [word] at this <;> simp only [SkewRestorationClock.Words.support, this]
  · rintro v (rfl | rfl) z hz
    · exact two pY (lew _ mY) (ltf _ mY) (by omega) (by omega) z hz
    · exact two pX (lew _ mX) (ltf _ mX) (by omega) (by omega) z hz

/-- A word carrying the pitch data takes every value twice on each residue class. -/
theorem PitchData.rich {C : Diagram} (hC : IsConnectedSkew C) {f : ℕ} {v1 v2 : Label × ℕ}
    (d : PitchData C f v1 v2) : Rich C f := by
  have h3 := d.three
  have hf : 0 < f := by have := d.lt1; omega
  intro l i hi
  have hr : i % f < f := Nat.mod_lt _ hf
  by_cases hv : (l, i % f) = v1 ∨ (l, i % f) = v2
  · have bin : SkewRestorationClock.Words.support (wordX C) (wordY C) l i = 0 ∨
        SkewRestorationClock.Words.support (wordX C) (wordY C) l i = 1 :=
      support_binary (closedWord_wordX_wordY hC) l hi
    obtain ⟨j1, b1, j2, b2, hne, m1, m2, e1, e2⟩ := d.two _ hv _ bin
    by_cases e : j1 = i
    · exact ⟨j2, b2, fun e' => hne (e.trans e'.symm), m2, e2⟩
    · exact ⟨j1, b1, e, m1, e1⟩
  · obtain ⟨j, hj, hji, hjm⟩ : ∃ j ≤ span C, j ≠ i ∧ j % f = i % f := by
      by_cases h : i % f = i
      · refine ⟨i % f + f, by omega, by omega, ?_⟩
        rw [Nat.add_mod_right, Nat.mod_mod]
      · exact ⟨i % f, by omega, h, Nat.mod_mod _ _⟩
    refine ⟨j, hj, hji, hjm, ?_⟩
    have e : (l, j % f) = (l, i % f) := by rw [hjm]
    exact d.const l j hj i hi hjm (fun h => hv (Or.inl (e ▸ h))) (fun h => hv (Or.inr (e ▸ h)))

/-- Every oriented word carries the pitch data, given the common outer for mixed marks. -/
theorem exists_pitchData_of_oriented (hMC : MixedCommonOuterStatement) {C : Diagram}
    (hC : IsConnectedSkew C) {f : ℕ} (ho : IsOrientedWord C hC f)
    (hslots : OrdinarySlots C f ∨
      ∃ (l : Label) (a b : ℕ), diagramVariesSet C f = {(l, a), (l, b)}) :
    ∃ v1 v2, PitchData C f v1 v2 := by
  rcases hslots with h | h
  exacts [exists_pitchData hC ho h, exists_pitchData_mixed hMC hC ho h]

/-- **The relocation claim for every mark type when `gcd f e >= 2`**, given the common outer for
mixed marks. -/
theorem relocation_of_two_le_gcd {C C' : Diagram} (hC : IsConnectedSkew C)
    (hC' : IsConnectedSkew C') (hs : span C' = span C) {f e : ℕ} {v1 v2 w1 w2 : Label × ℕ}
    (d : PitchData C f v1 v2) (d' : PitchData C' e w1 w2) (hg : 2 ≤ Nat.gcd f e)
    {x y : Label × ℕ} (h1 : losses C C' ⊆ {x}) (h2 : losses C' C ⊆ {y}) :
    CommonTemplate (Nat.gcd f e) C C' := by
  have template : ∀ (E : Diagram) (hE : span E = span C) (p : ℕ) (a1 a2 : Label × ℕ),
      IsConnectedSkew E → PitchData E p a1 a2 → CommonTemplate p E E := by
    intro E _ p a1 a2 _ dE
    refine ⟨rfl, {a1, a2}, card_le_two, fun l r hr hv => ?_⟩
    rw [mem_insert, mem_singleton, not_or] at hv
    by_cases hrN : r ≤ span E
    swap
    · exact ⟨0, fun i hi hir => absurd ((hir ▸ Nat.mod_le i p).trans hi) hrN⟩
    refine ⟨word (wordX E) (wordY E) l r, fun i hi hir => ?_⟩
    have mr : r % p = r := Nat.mod_eq_of_lt hr
    have := dE.const l i hi r hrN (by rw [hir, mr]) (by rw [hir]; exact hv.1)
      (by rw [hir]; exact hv.2)
    have e : word (wordX E) (wordY E) l i = word (wordX E) (wordY E) l r := by
      cases l <;> simp only [SkewRestorationClock.Words.support] at this <;> simp only [word] <;>
        omega
    exact ⟨e, e⟩
  by_cases hfe : f ∣ e
  · rw [Nat.gcd_eq_left hfe]
    exact commonTemplate_of_dvd hC hC' hs hfe (template C rfl f v1 v2 hC d) (d'.rich hC') h1 h2
  by_cases hef : e ∣ f
  · rw [Nat.gcd_eq_right hef]
    exact (commonTemplate_of_dvd hC' hC hs.symm hef (template C' hs e w1 w2 hC' d') (d.rich hC)
      h2 h1).symm
  exact relocation_of_gcd hC hC' hs rfl hg hfe hef d d' h1 h2

/-- The two variable slots of an oriented word carry different labels or one label. -/
theorem ordinary_or_mixed {C : Diagram} (hC : IsConnectedSkew C) {f : ℕ}
    (ho : IsOrientedWord C hC f) : OrdinarySlots C f ∨
      ∃ (l : Label) (a b : ℕ), diagramVariesSet C f = {(l, a), (l, b)} := by
  obtain ⟨hf2, hfN, D, hD, -, ht, -⟩ := ho
  have hM2 : 2 ≤ span C / f := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  obtain ⟨⟨two, -⟩, -⟩ := two_positions hC hf2 hM2 (Nat.mod_lt _ (by omega))
    (Nat.div_add_mod' (span C) f).symm ht.card_variesSet_le
  obtain ⟨⟨l1, a⟩, ⟨l2, b⟩, hne, e⟩ := card_eq_two.mp two
  cases l1 <;> cases l2
  · exact Or.inr ⟨_, a, b, e⟩
  · exact Or.inl ⟨a, b, e⟩
  · exact Or.inl ⟨b, a, e.trans (pair_comm _ _)⟩
  · exact Or.inr ⟨_, a, b, e⟩

/-- What remains of the relocation claim for `g = 1`: two oriented words, not both with ordinary
slots, do not differ by one relocation when their pitches are coprime. -/
def MixedCoprimeStatement (N : ℕ) : Prop :=
  OrientedBelow N → ∀ (C C' : Diagram) (hC : IsConnectedSkew C) (hC' : IsConnectedSkew C')
    (f e : ℕ), span C' = span C → span C < N → IsOrientedWord C hC f → IsOrientedWord C' hC' e →
    ¬ (OrdinarySlots C f ∧ OrdinarySlots C' e) → ∀ x y : Label × ℕ, losses C C' = {x} →
      losses C' C = {y} → 2 * Nat.dist x.2 y.2 < span C → 2 ≤ Nat.gcd f e

/-- **The relocation claim, reduced**: to the common outer for mixed marks and the exclusion of
coprime pitches when a mark is mixed. -/
theorem relocationStatement_of (hMC : MixedCommonOuterStatement) {N : ℕ}
    (hcop : MixedCoprimeStatement N) : RelocationStatement N := by
  intro hE C C' hC hC' f e hs hN ho ho' x y h1 h2 hd
  have hg : 2 ≤ Nat.gcd f e := by
    by_cases h : OrdinarySlots C f ∧ OrdinarySlots C' e
    · exact two_le_gcd_ordinary hC hC' hs ho ho' h.1 h.2 h1.le h2.le
    exact hcop hE C C' hC hC' f e hs hN ho ho' h x y h1 h2 hd
  obtain ⟨v1, v2, d⟩ := exists_pitchData_of_oriented hMC hC ho (ordinary_or_mixed hC ho)
  obtain ⟨w1, w2, d'⟩ := exists_pitchData_of_oriented hMC hC' ho' (ordinary_or_mixed hC' ho')
  exact ⟨hg, relocation_of_two_le_gcd hC hC' hs d d' hg h1.le h2.le⟩

end SkewExistenceAyb.Induction
