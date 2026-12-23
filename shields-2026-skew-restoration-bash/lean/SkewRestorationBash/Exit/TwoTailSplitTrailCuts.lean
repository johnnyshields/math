/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitPinCut
import SkewRestorationBash.Exit.TwoTailSplitCounts

/-!
# The cut before the last end component at the first interior pin

The first interior pin of a split-zero source has the words of the mark with row `s` and column
`t` deleted.  Its prefix height vanishes before the start `a` of the last end component, so the
forward source has a physical square cut before `p + a`; the turned pin words are the reflection
of those, whose prefix height before `a = w - b` is the difference of the total and of the prefix
height at the end `b` of the first end component, both zero, so the turned source has the same cut.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction

/-- The reflected prefix count of a finite set is the suffix count. -/
theorem tts_reflect_count (S : Finset ℤ) (w K : ℤ) :
    ((S.image (fun z => w - z)).filter (· ≤ K)).card = (S.filter (w - K ≤ ·)).card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ (fun x y h => by
    omega)]
  congr 1
  ext z
  simp only [Finset.mem_filter]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

/-- A bit is the indicator of a proposition equivalent to it being one. -/
theorem tts_ite_of_bit {g : ℤ} {P : Prop} [Decidable P] (hg : g = 0 ∨ g = 1) (h : g = 1 ↔ P) :
    g = if P then 1 else 0 := by
  by_cases hP : P
  · rw [ite_eq_left hP]; exact h.mpr hP
  · rw [ite_eq_right hP]
    rcases hg with h0 | h1
    · exact h0
    · exact absurd (h.mp h1) hP

/-- **The source has the cut before the last end component at the first interior pin, in both
readings, when the two end spans agree.** -/
theorem tts_split_trail_cuts {χ : Chart} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s t) (ht : 0 < t)
    (hs0 : s < χ.ω.widthZ) (hnon : ¬ OrdinaryZeroSpans χ.ω.W s t)
    (hz0 : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hM : 2 ≤ span χ.D)
    (hspF : span (χ.ω.compose χ.D) = span χ.D * χ.ω.period.toNat + χ.ω.width) :
    ∃ b a : ℤ,
      PlacedWeakComponent ((ordinaryFullRows χ.ω.W).erase s) ((ordinaryFullCols χ.ω.W).erase t)
        0 b ∧
      PlacedWeakComponent ((ordinaryFullRows χ.ω.W).erase s) ((ordinaryFullCols χ.ω.W).erase t)
        a (span χ.ω.W : ℤ) ∧ t ≤ b ∧ b < a ∧ a < (span χ.ω.W : ℤ) ∧
      (a = (χ.ω.width : ℤ) - b →
        HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.period.toNat + a.toNat) ∧
          HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D))
            (χ.ω.period.toNat + a.toNat)) := by
  classical
  obtain ⟨b, a, hf, hl, htb, hbs, hba, haw, -, -⟩ :=
    tts_split_counts hχ hW hHH hI hph ht hs0 hnon hz0 hM hspF
  refine ⟨b, a, hf, hl, htb, hba, haw, fun hab => ?_⟩
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hωL : χ.ω.IsLegal := hχ.1.2.2.2
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hb0 : 0 ≤ b := hf.ordered
  have hwspan : (span χ.ω.W : ℤ) = (χ.ω.width : ℤ) := rfl
  have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := hω.1.period_toNat_cast
  have hp0 : 0 < χ.ω.period.toNat := by omega
  obtain ⟨hsI, htC⟩ := tts_contacts_mem_flags hχ hW hHH hph ht hs0
  have hsW : Xw χ.ω.W s = 1 := ((mem_fullRows_iff hWc s).mp (Finset.mem_insert_of_mem hsI)).2.2
  have htW : Yw χ.ω.W t = 1 := ((mem_fullCols_iff hWc t).mp (Finset.mem_insert_of_mem htC)).2.2
  have hXmem : ∀ z : ℤ, z ∈ (ordinaryFullRows χ.ω.W).erase s ↔
      z ≠ s ∧ 1 ≤ z ∧ z ≤ (χ.ω.width : ℤ) ∧ Xw χ.ω.W z = 1 := fun z => by
    rw [Finset.mem_erase, mem_fullRows_iff hWc, hwspan]
  have hYmem : ∀ z : ℤ, z ∈ (ordinaryFullCols χ.ω.W).erase t ↔
      z ≠ t ∧ 0 ≤ z ∧ z < (χ.ω.width : ℤ) ∧ Yw χ.ω.W z = 1 := fun z => by
    rw [Finset.mem_erase, mem_fullCols_iff hWc, hwspan]
  have hsrc := fun (j : ℕ) (hj : 0 < j) (hjM : j < span χ.D) (k : ℕ) (hk : k ≤ χ.ω.width) =>
    tts_source_zero_pin_words_gen hχ hW hHH hI hph hj hjM (hz0 j hj hjM) k hk
  have hpinX : ∀ j : ℕ, 0 < j → j < span χ.D → ∀ k : ℕ, k ≤ χ.ω.width →
      (Xw (χ.ω.compose χ.D) ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = 1 ↔
        (k : ℤ) ∈ (ordinaryFullRows χ.ω.W).erase s) := by
    intro j hj hjM k hk
    rw [(hsrc j hj hjM k hk).1, hXmem]
    by_cases hks : (k : ℤ) = s
    · rw [ite_eq_left hks, hks, hsW]
      simp
    · rw [ite_eq_right hks, sub_zero]
      constructor
      · intro h
        refine ⟨hks, ?_, by exact_mod_cast hk, h⟩
        by_contra hlt
        have hk0 : k = 0 := by omega
        rw [hk0, Nat.cast_zero, Xw_zero] at h
        exact absurd h (by norm_num)
      · rintro ⟨-, -, -, h⟩; exact h
  have hpinY : ∀ j : ℕ, 0 < j → j < span χ.D → ∀ k : ℕ, k ≤ χ.ω.width →
      (Yw (χ.ω.compose χ.D) ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = 1 ↔
        (k : ℤ) ∈ (ordinaryFullCols χ.ω.W).erase t) := by
    intro j hj hjM k hk
    rw [(hsrc j hj hjM k hk).2, hYmem]
    by_cases hkt : (k : ℤ) = t
    · rw [ite_eq_left hkt, hkt, htW]
      simp
    · rw [ite_eq_right hkt, sub_zero]
      constructor
      · intro h
        refine ⟨hkt, by positivity, ?_, h⟩
        by_contra hge
        have hkw : (k : ℤ) = (span χ.ω.W : ℤ) := by
          have hk' : (k : ℤ) ≤ (χ.ω.width : ℤ) := by exact_mod_cast hk
          omega
        have hz := Yw_span (P := χ.ω.W) (span_pos hWc)
        rw [hkw, hz] at h
        exact absurd h (by norm_num)
      · rintro ⟨-, -, -, h⟩; exact h
  have hspZ : (span (χ.ω.compose χ.D) : ℤ) =
      ((span χ.D * χ.ω.period.toNat + χ.ω.width : ℕ) : ℤ) := by rw [hspF]
  have hMp : 2 * χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat :=
    Nat.mul_le_mul_right _ hM
  have hbF : ∀ n : ℕ, n ≤ χ.ω.width →
      (Xw (χ.ω.compose χ.D) ((χ.ω.period.toNat + n : ℕ) : ℤ) = 0 ∨
        Xw (χ.ω.compose χ.D) ((χ.ω.period.toNat + n : ℕ) : ℤ) = 1) ∧
      (Yw (χ.ω.compose χ.D) ((χ.ω.period.toNat + n : ℕ) : ℤ) = 0 ∨
        Yw (χ.ω.compose χ.D) ((χ.ω.period.toNat + n : ℕ) : ℤ) = 1) := fun n hn =>
    ⟨Xw_bit hF (by positivity) (by rw [hspZ]; push_cast; omega),
      Yw_bit hF (by positivity) (by rw [hspZ]; push_cast; omega)⟩
  have hbT : ∀ n : ℕ, n ≤ χ.ω.width →
      (Xw (rotate (χ.ω.compose χ.D)) ((χ.ω.period.toNat + n : ℕ) : ℤ) = 0 ∨
        Xw (rotate (χ.ω.compose χ.D)) ((χ.ω.period.toNat + n : ℕ) : ℤ) = 1) ∧
      (Yw (rotate (χ.ω.compose χ.D)) ((χ.ω.period.toNat + n : ℕ) : ℤ) = 0 ∨
        Yw (rotate (χ.ω.compose χ.D)) ((χ.ω.period.toNat + n : ℕ) : ℤ) = 1) := fun n hn =>
    ⟨Xw_bit (isConnectedSkew_rotate hF) (by positivity)
        (by rw [span_rotate, hspZ]; push_cast; omega),
      Yw_bit (isConnectedSkew_rotate hF) (by positivity)
        (by rw [span_rotate, hspZ]; push_cast; omega)⟩
  have ha0 : 0 ≤ a := by omega
  have haN : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha0
  have hbN : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb0
  have hKN : ((a.toNat - 1 : ℕ) : ℤ) = a - 1 := by omega
  have hLle : χ.ω.period.toNat + a.toNat ≤ span (χ.ω.compose χ.D) := by
    rw [hspF]; omega
  have hXnn : ∀ x ∈ (ordinaryFullRows χ.ω.W).erase s, 0 ≤ x := fun x hx => by
    have := (hXmem x).mp hx; omega
  have hYnn : ∀ y ∈ (ordinaryFullCols χ.ω.W).erase t, 0 ≤ y := fun y hy => by
    have := (hYmem y).mp hy; omega
  have hωL' : χ.ω.IsLegal := hωL
  have hpre : hwd (χ.ω.compose χ.D) ((χ.ω.period.toNat : ℤ) - 1) = 1 := by
    have := (tts_private_heights hωL hp2 hD hI (j := 0) (by omega)).2
    simpa using this
  have hcutEq : χ.ω.period.toNat + (a.toNat - 1) + 1 = χ.ω.period.toNat + a.toNat := by omega
  constructor
  · -- the forward source
    have h := tts_cut_of_window hF (q := χ.ω.period.toNat) (K := a.toNat - 1)
      hXnn hYnn
      (fun k hk => by
        have hkw : k ≤ χ.ω.width := by omega
        have h1 := hpinX 1 one_pos (by omega) k hkw
        rw [one_mul] at h1
        exact tts_ite_of_bit (hbF k hkw).1 h1)
      (fun k hk => by
        have hkw : k ≤ χ.ω.width := by omega
        have h1 := hpinY 1 one_pos (by omega) k hkw
        rw [one_mul] at h1
        exact tts_ite_of_bit (hbF k hkw).2 h1)
      hp0 hpre (by rw [hKN]; exact hl.before_zero) (by rw [hcutEq]; exact hLle)
    rwa [hcutEq] at h
  · -- the turned source
    have hfr : hwd (rotate (χ.ω.compose χ.D)) ((χ.ω.period.toNat : ℤ) - 1) = 1 := by
      have h1 := tts_hwd_rotate hF ((χ.ω.period.toNat : ℤ) - 1) (by omega)
        (by rw [hspZ]; push_cast; nlinarith)
      have h2 := (tts_private_heights hωL hp2 hD hI (j := span χ.D - 1) (by omega)).1
      have e : (span (χ.ω.compose χ.D) : ℤ) - 1 - ((χ.ω.period.toNat : ℤ) - 1) =
          ((span χ.D - 1 : ℕ) : ℤ) * (χ.ω.period.toNat : ℤ) + (χ.ω.width : ℤ) := by
        rw [hspZ, Nat.cast_sub (by omega : 1 ≤ span χ.D)]
        push_cast
        ring
      rw [h1, e]
      exact h2
    have hrefl := fun (x : ℕ) (hx : x ≤ χ.ω.width) =>
      reflect_pin_words hF hspF (j := span χ.D - 1) (j' := 1) (x := x) (by omega) hx
    have hMpin : span χ.D - 1 < span χ.D := by omega
    have hMpos : 0 < span χ.D - 1 := by omega
    have hwT : ∀ x : ℕ, x ≤ χ.ω.width →
        (Xw (rotate (χ.ω.compose χ.D)) ((1 * χ.ω.period.toNat + x : ℕ) : ℤ) = 1 ↔
          ((χ.ω.width : ℤ) - x) ∈ (ordinaryFullCols χ.ω.W).erase t) ∧
        (Yw (rotate (χ.ω.compose χ.D)) ((1 * χ.ω.period.toNat + x : ℕ) : ℤ) = 1 ↔
          ((χ.ω.width : ℤ) - x) ∈ (ordinaryFullRows χ.ω.W).erase s) := by
      intro x hx
      have e : (((χ.ω.width - x : ℕ)) : ℤ) = (χ.ω.width : ℤ) - x := by omega
      rw [(hrefl x hx).1, (hrefl x hx).2]
      have h1 := hpinY (span χ.D - 1) hMpos hMpin (χ.ω.width - x) (by omega)
      have h2 := hpinX (span χ.D - 1) hMpos hMpin (χ.ω.width - x) (by omega)
      rw [e] at h1 h2
      exact ⟨h1, h2⟩
    let Xt : Finset ℤ := ((ordinaryFullCols χ.ω.W).erase t).image
      (fun z => (χ.ω.width : ℤ) - z)
    let Yt : Finset ℤ := ((ordinaryFullRows χ.ω.W).erase s).image
      (fun z => (χ.ω.width : ℤ) - z)
    have hmemRef : ∀ (S : Finset ℤ) (k : ℕ),
        (k : ℤ) ∈ S.image (fun z => (χ.ω.width : ℤ) - z) ↔ ((χ.ω.width : ℤ) - k) ∈ S := by
      intro S k
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨z, hz, hzk⟩
        have : (χ.ω.width : ℤ) - k = z := by omega
        rw [this]; exact hz
      · intro h
        exact ⟨_, h, by omega⟩
    have hXtnn : ∀ x ∈ Xt, 0 ≤ x := fun x hx => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      have := (hYmem z).mp hz; omega
    have hYtnn : ∀ x ∈ Yt, 0 ≤ x := fun x hx => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      have := (hXmem z).mp hz; omega
    have hK : SkewRibbonPeriod.height Xt Yt (((a.toNat - 1 : ℕ)) : ℤ) = 0 := by
      unfold SkewRibbonPeriod.height
      rw [tts_reflect_count, tts_reflect_count]
      have e : (χ.ω.width : ℤ) - ((a.toNat - 1 : ℕ) : ℤ) = b + 1 := by omega
      rw [e]
      have c1 := card_suffix_eq_sub_prefix ((ordinaryFullRows χ.ω.W).erase s) (b + 1)
      have c2 := card_suffix_eq_sub_prefix ((ordinaryFullCols χ.ω.W).erase t) (b + 1)
      have h1 := hf.after_zero
      have h2 := hl.after_zero
      unfold SkewRibbonPeriod.height at h1 h2
      have e1 : ((ordinaryFullCols χ.ω.W).erase t).filter (· ≤ (span χ.ω.W : ℤ)) =
          (ordinaryFullCols χ.ω.W).erase t :=
        Finset.filter_true_of_mem fun y hy => by have := (hYmem y).mp hy; omega
      have e2 : ((ordinaryFullRows χ.ω.W).erase s).filter (· ≤ (span χ.ω.W : ℤ)) =
          (ordinaryFullRows χ.ω.W).erase s :=
        Finset.filter_true_of_mem fun y hy => by have := (hXmem y).mp hy; omega
      rw [e1, e2] at h2
      have e3 : b + 1 - 1 = b := by ring
      rw [e3] at c1 c2
      omega
    have hLle' : χ.ω.period.toNat + a.toNat ≤ span (rotate (χ.ω.compose χ.D)) := by
      rw [span_rotate]; exact hLle
    have h := tts_cut_of_window (isConnectedSkew_rotate hF) (q := χ.ω.period.toNat)
      (K := a.toNat - 1) hXtnn hYtnn
      (fun k hk => by
        have hkw : k ≤ χ.ω.width := by omega
        have h1 := (hwT k hkw).1
        rw [one_mul] at h1
        rw [← hmemRef] at h1
        exact tts_ite_of_bit (hbT k hkw).1 h1)
      (fun k hk => by
        have hkw : k ≤ χ.ω.width := by omega
        have h1 := (hwT k hkw).2
        rw [one_mul] at h1
        rw [← hmemRef] at h1
        exact tts_ite_of_bit (hbT k hkw).2 h1)
      hp0 hfr hK (by rw [hcutEq]; exact hLle')
    rwa [hcutEq] at h

end SkewRestorationBash
