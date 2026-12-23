/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/Homog/UnitStarts.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.Homog.UnitPole
import SkewRestorationClock.Ribbon.NeutralGen
import SkewRestorationClock.Ribbon.TurnSpan

/-!
# The starts of the units of a board

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`eq:suffix`: "At `a = 0` this prepends a unit or changes nothing"; the isolated unit is
a color of span zero).

The starts of the unit color are `startsColor e 1`.  A position `x` is such a start exactly when `x`
is a row, a column and the weak height before `x` is `0` (`mem_startsUnit_flags`).  Turning the board
reflects the units (`mem_startsUnit_turn`, the case `σ = 0` of `startsColor_turn_iff`).  For the
neutral and the initial head of an alteration `Alt` the starts of units satisfy the suffix statement
`eq:suffix` (`neutral_suffix_lists_unit`) and the count statement (`neutral_count_unit`), including
`a = 0`, where the neutral head may gain a unit at `0`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon.Homog

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon

section Flags

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}

/-- **Units in terms of flags.** -/
theorem mem_startsUnit_flags
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) (x : ℕ) :
    x ∈ startsColor e 1 ↔ x < m + 1 ∧ x ∈ (boardFlags e).1 ∧ x ∈ (boardFlags e).2 ∧
      hAt (boardFlags e) x = 0 := by
  classical
  rw [mem_startsUnit he hweak]
  constructor
  · rintro ⟨c, hc, hec⟩
    refine ⟨by rw [← hc]; exact c.1.2, ?_, ?_, ?_⟩
    · simp only [boardFlags, Finset.mem_image]
      exact ⟨(e c : Fin (m + 1)), (e c).2, hec⟩
    · simp only [boardFlags, Finset.mem_image]
      exact ⟨(c : Fin (m + 1)), c.2, hc⟩
    · rw [hAt_boardFlags e hweak]
      have : cross e x = 0 := cross_zero_of (e := e) (d := x) fun d hd => by
        have := he d c (by omega)
        omega
      rw [this]; rfl
  · rintro ⟨hx, hr, hc, hh⟩
    simp only [boardFlags, Finset.mem_image] at hr hc
    obtain ⟨r, hrI, hrx⟩ := hr
    obtain ⟨c', hc'C, hc'x⟩ := hc
    rw [hAt_boardFlags e hweak] at hh
    have hcross : cross e x = 0 := by exact_mod_cast hh
    obtain ⟨c, hcr⟩ := e.surjective ⟨r, hrI⟩
    have hcr' : ((e c : Fin (m + 1)) : ℕ) = x := by rw [hcr]; exact hrx
    have hcx : ((c : Fin (m + 1)) : ℕ) = x := by
      by_contra hne
      have hw := hweak c
      have hlt : ((c : Fin (m + 1)) : ℕ) < x := by omega
      have := cross_pos_of (e := e) c hlt (by omega)
      omega
    exact ⟨c, hcx, hcr'⟩

/-- **Turning the board reflects the units.** -/
theorem mem_startsUnit_turn
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) (a' : ℕ) :
    a' ∈ startsColor (turnPair e) 1 ↔ ∃ a ∈ startsColor e 1, a ≤ m ∧ a' = m - a := by
  rw [mem_startsUnit (turnPair_mono e he) (turnPair_weak e hweak)]
  constructor
  · rintro ⟨x, hx, hxt⟩
    have hp := turnPair_partner e x
    have hs := congrArg Fin.val (partner_spec e x)
    rw [hp] at hxt
    simp only [Fin.val_rev] at hs hxt
    have h1 := x.1.2
    have hcc := (partner e x).1.2
    refine ⟨((partner e x : C) : Fin (m + 1)).val, ?_, by omega, by omega⟩
    rw [mem_startsUnit he hweak]
    exact ⟨partner e x, rfl, by omega⟩
  · rintro ⟨a, ha, ham, rfl⟩
    rw [mem_startsUnit he hweak] at ha
    obtain ⟨c, hc, hec⟩ := ha
    refine ⟨⟨Fin.rev (e c : Fin (m + 1)), mem_rev_map.mpr (by simp)⟩, ?_, ?_⟩
    · simp only [Fin.val_rev]; omega
    · rw [turnPair_val]
      simp only [Fin.val_rev]; omega

end Flags

section Lists

open Finset in
/-- **The suffix statement and the count for two sets of starts** (`eq:suffix`): the sets agree
beyond `B`, the starts of the neutral set up to `B` are `{0}` or none, and a start at `0` of the
neutral set excludes starts of the initial set up to `B`. -/
theorem suffix_of_sets (SI SN : Finset ℕ) (B L : ℕ) (hsubI : ∀ s ∈ SI, s < L)
    (hsubN : ∀ s ∈ SN, s < L) (h1 : ∀ s, B < s → s < L → (s ∈ SI ↔ s ∈ SN))
    (h2 : ∀ s ∈ SN, s ≤ B → s = 0) (h4 : 0 ∈ SN → ∀ s ∈ SI, B < s) :
    (∀ l : ℕ, 1 ≤ l → l ≤ (SI.sort (· ≤ ·)).length →
      (SI.sort (· ≤ ·)).length < (SN.sort (· ≤ ·)).length + l →
      (SI.sort (· ≤ ·))[l - 1]? =
        (SN.sort (· ≤ ·))[(SN.sort (· ≤ ·)).length + l - (SI.sort (· ≤ ·)).length - 1]?) ∧
    (SN.card ≤ SI.card ∨ (SN.card = SI.card + 1 ∧ 0 ∈ SN)) := by
  classical
  set A := SI.filter (· ≤ B) with hA
  set T := SI.filter (B < ·) with hT
  set Z := SN.filter (· ≤ B) with hZ
  have hTN : SN.filter (B < ·) = T := by
    ext s
    simp only [hT, Finset.mem_filter]
    constructor
    · rintro ⟨hs, hB⟩; exact ⟨(h1 s hB (hsubN s hs)).mpr hs, hB⟩
    · rintro ⟨hs, hB⟩; exact ⟨(h1 s hB (hsubI s hs)).mp hs, hB⟩
  have hSIeq : SI = A ∪ T := by
    ext s
    simp only [hA, hT, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hs
      by_cases hsB : s ≤ B
      · exact Or.inl ⟨hs, hsB⟩
      · exact Or.inr ⟨hs, by omega⟩
    · rintro (⟨hs, -⟩ | ⟨hs, -⟩) <;> exact hs
  have hSNeq : SN = Z ∪ T := by
    rw [← hTN]
    ext s
    simp only [hZ, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hs
      by_cases hsB : s ≤ B
      · exact Or.inl ⟨hs, hsB⟩
      · exact Or.inr ⟨hs, by omega⟩
    · rintro (⟨hs, -⟩ | ⟨hs, -⟩) <;> exact hs
  have hAT : ∀ x ∈ A, ∀ t ∈ T, x < t := fun x hx t ht => by
    simp only [hA, hT, Finset.mem_filter] at hx ht; omega
  have hZT : ∀ x ∈ Z, ∀ t ∈ T, x < t := fun x hx t ht => by
    simp only [hZ, hT, Finset.mem_filter] at hx ht; omega
  have hy : SI.sort (· ≤ ·) = A.sort (· ≤ ·) ++ T.sort (· ≤ ·) := by
    rw [hSIeq]; exact sort_union_of_lt hAT
  have hz : SN.sort (· ≤ ·) = Z.sort (· ≤ ·) ++ T.sort (· ≤ ·) := by
    rw [hSNeq]; exact sort_union_of_lt hZT
  have hZsub : Z ⊆ {0} := fun s hs => by
    simp only [hZ, Finset.mem_filter] at hs
    simpa using h2 s hs.1 hs.2
  have hTsub : T.card ≤ SI.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hdisj : Disjoint A T := Finset.disjoint_left.mpr fun x hx ht => by
    simp only [hA, hT, Finset.mem_filter] at hx ht; omega
  have hcI : SI.card = A.card + T.card := by
    rw [hSIeq, Finset.card_union_of_disjoint hdisj]
  rcases Finset.subset_singleton_iff.mp hZsub with hZe | hZe
  · have hcN : SN.card = T.card := by rw [hSNeq, hZe, Finset.empty_union]
    refine ⟨?_, Or.inl (by omega)⟩
    intro l hl1 hlr hlt
    rw [hy] at hlr
    rw [hy, hz] at hlt ⊢
    rw [hZe] at hlt ⊢
    simp only [List.length_append, Finset.length_sort, Finset.card_empty, Finset.sort_empty,
      List.nil_append, zero_add] at hlr hlt ⊢
    have hl : A.card < l := by omega
    rw [List.getElem?_append_right (by simp [Finset.length_sort]; omega),
      show T.card + l - (A.card + T.card) - 1 = l - 1 - A.card by omega]
    simp [Finset.length_sort]
  · have h0 : 0 ∈ SN := by
      have : 0 ∈ Z := by rw [hZe]; simp
      exact (Finset.mem_filter.mp this).1
    have hAe : A = ∅ := by
      ext s
      simp only [hA, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hs, hsB⟩
      have := h4 h0 s hs
      omega
    have hcN : SN.card = T.card + 1 := by
      rw [hSNeq, hZe, Finset.card_union_of_disjoint]
      · simp; omega
      · rw [Finset.disjoint_left]
        intro x hx ht
        simp only [Finset.mem_singleton] at hx
        simp only [hT, Finset.mem_filter] at ht
        omega
    refine ⟨?_, Or.inr ⟨by rw [hcI, hAe]; simp [hcN], h0⟩⟩
    intro l hl1 hlr hlt
    rw [hy] at hlr
    rw [hy, hz] at hlt ⊢
    simp only [hAe, hZe, List.length_cons, Finset.length_sort, Finset.card_empty,
      Finset.sort_empty, List.nil_append, zero_add, Finset.card_singleton, Finset.sort_singleton,
      List.singleton_append] at hlr hlt ⊢
    rw [show T.card + 1 + l - T.card - 1 = l by omega]
    obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    simp

open Classical in
/-- **`eq:suffix` and the count for units, every alteration point.**  For the initial head `eI` (column
`0` not selected) and the neutral head `eN` of an alteration `Alt` at `a`: the starts of units satisfy
the suffix statement, and `eN` has at most as many units as `eI` unless it gains exactly the unit
`0` (`a = 0`). -/
theorem neutral_unit_lists {w : ℕ} {CI II CN IN : Finset (Fin (w + 1))} (eI : CI ≃ II)
    (eN : CN ≃ IN)
    (heI : ∀ c d : CI, ((c : Fin (w + 1)) : ℕ) < (d : Fin (w + 1)) →
      ((eI c : Fin (w + 1)) : ℕ) < ((eI d : Fin (w + 1)) : ℕ))
    (hwI : ∀ c : CI, ((c : Fin (w + 1)) : ℕ) ≤ ((eI c : Fin (w + 1)) : ℕ))
    (heN : ∀ c d : CN, ((c : Fin (w + 1)) : ℕ) < (d : Fin (w + 1)) →
      ((eN c : Fin (w + 1)) : ℕ) < ((eN d : Fin (w + 1)) : ℕ))
    (hwN : ∀ c : CN, ((c : Fin (w + 1)) : ℕ) ≤ ((eN c : Fin (w + 1)) : ℕ)) {a : ℕ}
    (halt : Alt (boardFlags eI) (boardFlags eN) a) (h0I : (0 : Fin (w + 1)) ∉ CI) :
    (∀ l : ℕ, 1 ≤ l → l ≤ ((startsColor eI 1).sort (· ≤ ·)).length →
      ((startsColor eI 1).sort (· ≤ ·)).length < ((startsColor eN 1).sort (· ≤ ·)).length + l →
      ((startsColor eI 1).sort (· ≤ ·))[l - 1]? =
        ((startsColor eN 1).sort (· ≤ ·))[((startsColor eN 1).sort (· ≤ ·)).length + l -
          ((startsColor eI 1).sort (· ≤ ·)).length - 1]?) ∧
    ((startsColor eN 1).card ≤ (startsColor eI 1).card ∨
      ((startsColor eN 1).card = (startsColor eI 1).card + 1 ∧ 0 ∈ startsColor eN 1)) := by
  have hsub : ∀ {C' I' : Finset (Fin (w + 1))} {e' : C' ≃ I'}
      (he' : ∀ c d : C', ((c : Fin (w + 1)) : ℕ) < (d : Fin (w + 1)) →
        ((e' c : Fin (w + 1)) : ℕ) < ((e' d : Fin (w + 1)) : ℕ))
      (hw' : ∀ c : C', ((c : Fin (w + 1)) : ℕ) ≤ ((e' c : Fin (w + 1)) : ℕ)),
      ∀ s ∈ startsColor e' 1, s < w + 1 := fun he' hw' s hs =>
    ((mem_startsUnit_flags he' hw' s).mp hs).1
  have hcol0 : 0 ∉ (boardFlags eI).2 := by
    simp only [boardFlags, Finset.mem_image, not_exists, not_and]
    intro x hx hx0
    exact h0I (by rwa [show x = 0 from Fin.ext hx0] at hx)
  have hI0 : ∀ k, 0 ≤ hAt (boardFlags eI) k := fun k => by
    rw [hAt_boardFlags eI hwI]; exact Int.natCast_nonneg _
  have hmem : ∀ s, s ∈ startsColor eI 1 ↔ s < w + 1 ∧ s ∈ (boardFlags eI).1 ∧
      s ∈ (boardFlags eI).2 ∧ hAt (boardFlags eI) s = 0 := mem_startsUnit_flags heI hwI
  have hmemN : ∀ s, s ∈ startsColor eN 1 ↔ s < w + 1 ∧ s ∈ (boardFlags eN).1 ∧
      s ∈ (boardFlags eN).2 ∧ hAt (boardFlags eN) s = 0 := mem_startsUnit_flags heN hwN
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · refine suffix_of_sets (startsColor eI 1) (startsColor eN 1) 0 (w + 1) (hsub heI hwI)
      (hsub heN hwN) (fun s hs1 hs2 => ?_) (fun s _ hs => by omega) (fun _ s hs => ?_)
    · rw [hmem, hmemN]
      have hhs := halt.1 s
      have hfl := halt.2 s hs1
      have : ¬ (1 ≤ s ∧ s ≤ 0) := by omega
      rw [ite_eq_right this, add_zero] at hhs
      rw [hhs, hfl.1, hfl.2]
    · have hs0 : s ≠ 0 := by
        rintro rfl
        exact hcol0 ((hmem 0).mp hs).2.2.1
      omega
  · obtain ⟨h0N, h0NI⟩ := alt_pos_zero hwI hwN ha halt h0I
    obtain ⟨B, hB⟩ := exists_posComp_zero eN hwN h0N h0NI
    have haB : a ≤ B := by
      by_contra hn
      have h1 := halt.1 (B + 1)
      rw [hB.2.2.2, ite_eq_left ⟨by omega, by omega⟩] at h1
      have := hI0 (B + 1)
      omega
    refine suffix_of_sets (startsColor eI 1) (startsColor eN 1) B (w + 1) (hsub heI hwI)
      (hsub heN hwN) (fun s hs1 hs2 => ?_) (fun s hs hsB => ?_) (fun h0 s hs => ?_)
    · rw [hmem, hmemN]
      have hhs := halt.1 s
      have hfl := halt.2 s (by omega)
      have : ¬ (1 ≤ s ∧ s ≤ a) := by omega
      rw [ite_eq_right this, add_zero] at hhs
      rw [hhs, hfl.1, hfl.2]
    · by_contra hne
      obtain ⟨-, -, -, hz⟩ := (hmemN s).mp hs
      have := hB.2.2.1 (s - 1) (by omega) (by omega)
      rw [show s - 1 + 1 = s by omega] at this
      omega
    · exfalso
      obtain ⟨-, h1, -, -⟩ := (hmemN 0).mp h0
      simp only [boardFlags, Finset.mem_image] at h1
      obtain ⟨r, hr, hr0⟩ := h1
      exact h0NI (by rwa [show r = 0 from Fin.ext hr0] at hr)

end Lists

end SkewRestorationClock.Ribbon.Homog
