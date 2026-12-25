/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.MixedPitch
import SkewExistenceAyb.Induction.PortQuotient

/-!
# The common outer for mixed marks

Two words with a common template have charts with the same inner up to translation, since the
inner is read from the first and last windows.  With the fixed-inner mark atlas and fixed-mark
faithfulness this gives the common outer of `subsec:relocation`.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words Finset

/-- The fixed-inner mark atlas (`skew-restoration-clock`, `legal_fixedInner_cases`). -/
def FixedInnerMarkStatement : Prop :=
  ∀ {ω ω' : MarkedInner}, ω.IsLegal → ω'.IsLegal → ω'.E = ω.E → ω'.period = ω.period →
    ω' = ω ∨
      (0 < ω.width ∧
        ((ω.case = .a ∧ ω'.case = .b ∧ ω.v = ω'.v + eCell) ∨
          (ω.case = .b ∧ ω'.case = .a ∧ ω'.v = ω.v + eCell)))

/-- **`MixedCommonOuterStatement`** from the mark atlas and fixed-mark faithfulness. -/
theorem mixedCommonOuter_of (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) : MixedCommonOuterStatement := by
  intro C D f hn hf2 hfN ht hmix
  have hC := hn.left
  have hD := hn.right
  set N := span C with hN
  set M := N / f with hM
  set w := N % f with hw
  have hwf : w < f := Nat.mod_lt _ (by omega)
  have hNM : N = M * f + w := (Nat.div_add_mod' N f).symm
  have hM2 : 2 ≤ M := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hsD : span D = N := (coequal_invariants hC hD hn.coequal).1.symm
  have hVC := ht.card_variesSet_le
  have hVD := ht.symm.card_variesSet_le
  obtain ⟨⟨cC, vC, -, -⟩, χ, hχ, hch, hper, hwid, -⟩ :=
    two_positions hC hf2 hM2 hwf (hN ▸ hNM) hVC
  obtain ⟨⟨-, vD, -, -⟩, χ', hχ', hch', hper', hwid', -⟩ :=
    two_positions hD hf2 hM2 hwf (hsD ▸ hNM) hVD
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
      exact ⟨c, fun i hi hir => (hc i hi hir).2⟩) (by
        have h2 := (two_positions hD hf2 hM2 hwf (hsD ▸ hNM) hVD).1.1
        omega)
  -- the two words agree at the first and last windows
  have window : ∀ (l : Label) (k : ℕ), k ≤ f + w →
      innerSel f M (word (wordX C) (wordY C) l) k
        = innerSel f M (word (wordX D) (wordY D) l) k := by
    intro l k hk
    -- the site read, and its residue
    obtain ⟨i, r, j, hr, hj, hi, hsel⟩ : ∃ i r j, r < f ∧ (j = 0 ∨ j = M) ∧
        (i = j * f + r ∧ i ≤ N) ∧ ∀ u : ℕ → ℤ, innerSel f M u k = u i := by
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
    by_cases hm : (l, r) ∈ S
    · have vc := vC (l, r) (eC ▸ hm)
      have vd := vD (l, r) (eD ▸ hm)
      have sup : SkewRestorationClock.Words.support (wordX C) (wordY C) l i
          = SkewRestorationClock.Words.support (wordX D) (wordY D) l i := by
        rcases hj with h | h
        · have e : i = r := by rw [hi.1, h, Nat.zero_mul, Nat.zero_add]
          rw [e]; exact vc.2.1.trans vd.2.1.symm
        · have e : i = M * f + r := by rw [hi.1, h]
          rw [e]; exact vc.2.2.trans vd.2.2.symm
      cases l <;> simp only [SkewRestorationClock.Words.support] at sup <;> simp only [word] <;>
        omega
    · obtain ⟨c, hc⟩ := hc l r hr hm
      have := hc i hi.2 modr
      rw [this.1, this.2]
  have iw := chart_inner_words hC hχ hch hper hwid hf2 hM2 hwf (hN ▸ hNM)
  have iw' := chart_inner_words hD hχ' hch' hper' hwid' hf2 hM2 hwf (hsD ▸ hNM)
  -- hence the inners are translates
  have hE : IsConnectedSkew χ.ω.E := hχ.2.2.2.1.1
  have hE' : IsConnectedSkew χ'.ω.E := hχ'.2.2.2.1.1
  have spanE : ∀ (ψ : Chart), ψ.IsProperLegal → ψ.period = f → ψ.ω.width = w →
      span ψ.ω.E = f + w := by
    intro ψ hψ hp hwψ
    have h := hψ.2.2.2.1.span_eq
    rw [show ψ.ω.period = (f : ℤ) from hp, hwψ] at h
    exact_mod_cast h
  have sE := spanE χ hχ hper hwid
  have sE' := spanE χ' hχ' hper' hwid'
  have words : ∀ k ≤ f + w, wordX χ'.ω.E k = wordX χ.ω.E k ∧
      wordY χ'.ω.E k = wordY χ.ω.E k := by
    intro k hk
    constructor
    · rw [(iw' k hk).1, (iw k hk).1]; exact (window .X k hk).symm
    · rw [(iw' k hk).2, (iw k hk).2]; exact (window .Y k hk).symm
  obtain ⟨v, hv⟩ : ∃ v, χ'.ω.E = SkewGluing.translate v χ.ω.E := by
    refine eq_translate_of_boundary hE hE' (by rw [sE, sE']) ?_ ?_
    · ext k
      simp only [boundaryX, mem_filter, mem_range, sE, sE']
      refine and_congr_right fun hk => ?_
      rw [(words k (by omega)).1]
    · ext k
      simp only [boundaryY, mem_filter, mem_range, sE, sE']
      refine and_congr_right fun hk => ?_
      rw [(words k (by omega)).2]
  set η := χ'.ω.translate (-v) with hη
  have ηleg : η.IsLegal := MarkedInner.isLegal_translate (-v) hχ'.2.2.2
  have ηE : η.E = χ.ω.E := by
    change SkewGluing.translate (-v) χ'.ω.E = χ.ω.E
    rw [hv, SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
  have ηper : η.period = χ.ω.period := by
    change χ'.ω.period = χ.ω.period
    rw [show χ'.ω.period = (f : ℤ) from hper', show χ.ω.period = (f : ℤ) from hper]
  -- the mark of `C` is mixed, so it is the only one on its inner
  have mixed : χ.ω.case = .c ∨ χ.ω.case = .d := by
    obtain ⟨s, t, -, -, -, hVs, -⟩ :=
      chart_phases hC hχ hch hper hwid hf2 hM2 hwf (hN ▸ hNM) hVC
    obtain ⟨l, a, b, hab⟩ := hmix
    have two : (portSlots χ.ω.case s t).card = 2 := by rw [← hVs]; exact cC
    have m1 : (l, a) ∈ portSlots χ.ω.case s t := by rw [← hVs, hab]; simp
    have m2 : (l, b) ∈ portSlots χ.ω.case s t := by rw [← hVs, hab]; simp
    have ne : a ≠ b := by
      intro e
      rw [hab, e, pair_eq_singleton, card_singleton] at cC
      omega
    cases hcase : χ.ω.case <;> rw [hcase] at m1 m2
    · exfalso
      cases l <;> simp [portSlots] at m1 m2 <;> omega
    · exfalso
      cases l <;> simp [portSlots] at m1 m2 <;> omega
    · exact Or.inl rfl
    · exact Or.inr rfl
  have eη : η = χ.ω := by
    rcases hfix hχ.2.2.2 ηleg ηE ηper with h | ⟨-, h | h⟩
    · exact h
    · rcases mixed with m | m <;> rw [m] at h <;> exact absurd h.1 (by simp)
    · rcases mixed with m | m <;> rw [m] at h <;> exact absurd h.1 (by simp)
  set χ'' : Chart := ⟨χ'.D, χ.ω⟩ with hχ''
  have leg'' : χ''.IsProperLegal := ⟨hχ'.1, hχ'.2.1, hχ.2.2.1, hχ.2.2.2⟩
  have ch'' : χ''.IsChartOf D := by
    obtain ⟨u, hu⟩ := hch'
    have back : χ'.ω = χ.ω.translate v := by
      rw [← eη, hη, MarkedInner.translate_translate, add_neg_cancel, MarkedInner.translate_zero]
    refine ⟨u + v, ?_⟩
    rw [hu]
    change SkewGluing.translate u (χ'.ω.compose χ'.D) = _
    rw [back, MarkedInner.compose_translate, SkewGluing.translate_translate]
    rfl
  exact ⟨χ, χ'', hχ, leg'', hch, ch'', hper, rfl,
    cellSchur_outer_eq hfaith hχ leg'' rfl hch ch'' hn.coequal⟩

end SkewExistenceAyb.Induction
