/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedReturnWords

/-!
# The marked return of the case-(d) read with live internal heads

`mixed_d_return_of_flags_live` is `mixed_d_return_of_flags` with a prescribed set of live internal
heads.  A non-live head carries the flags `(reflect Yc, reflect Xc)` of the keeping head; a live
head carries the column flags of the mark itself, `reflect (insert s' (Xc.erase t'))`, in place of
`reflect Xc`.  The initial and terminal windows are unchanged.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod

/-- **The marked words of the case-(d) read, from the flag lists of the two caps.**  `R` is the
case-(d) read; its heads carry the flags of the keeping head `(reflect Yc, reflect Xc)`, its initial
cap is the keeping cap `Cd`, and the initial cap of its half-turn is the deleting cap
`(Xc.erase t', Yc.erase 0)`.  The marked frame is `(reflect Yc, reflect (insert s' (Xc.erase t')))`
with the contacts `w - t'`, `w - s'` and the prescribed live internal heads. -/
theorem mixed_d_return_of_flags_live {R : Diagram} (hR : IsConnectedSkew R) {p w M : ℕ}
    (live : ℤ → Bool)
    (hN : span R = M * p + w)
    {Xc Yc Cd : Finset ℤ} {t' s' : ℤ}
    (ht' : t' ∈ Xc) (hs' : s' ∉ Xc) (hts : t' < s')
    (hcap : (s' = w ∧ Cd = mixedReflectFlags w Xc) ∨
      (s' < w ∧ (w : ℤ) ∈ Xc ∧ Cd = insert ((w : ℤ) - s') ((mixedReflectFlags w Xc).erase 0)))
    (hpin : ∀ j : ℕ, 0 < j → j < M → ∀ x : ℕ, x ≤ w →
      (Xw R ((j * p + x : ℕ) : ℤ) = 1 ↔ (x : ℤ) ∈ mixedReflectFlags w Yc) ∧
      (Yw R ((j * p + x : ℕ) : ℤ) = 1 ↔ (x : ℤ) ∈
        (if live (j : ℤ) then mixedReflectFlags w (insert s' (Xc.erase t'))
          else mixedReflectFlags w Xc)))
    (hinit : ∀ x : ℕ, 1 ≤ x → x ≤ w →
      (Xw R (x : ℤ) = 1 ↔ (x : ℤ) ∈ mixedReflectFlags w Yc) ∧ (Yw R (x : ℤ) = 1 ↔ (x : ℤ) ∈ Cd))
    (hcapc : ∀ x : ℕ, 1 ≤ x → x ≤ w →
      (Xw (rotate R) (x : ℤ) = 1 ↔ (x : ℤ) ∈ Xc.erase t') ∧
      (Yw (rotate R) (x : ℤ) = 1 ↔ (x : ℤ) ∈ Yc.erase 0))
    :
    MixedDMarkedReturn R p w M ((w : ℤ) - t') ((w : ℤ) - s') (mixedReflectFlags w Yc)
      (mixedReflectFlags w (insert s' (Xc.erase t'))) live := by
  have hbX : ∀ k : ℤ, 0 ≤ k → k ≤ (span R : ℤ) → Xw R k = 0 ∨ Xw R k = 1 :=
    fun k h1 h2 => Xw_bit hR h1 h2
  have hbY : ∀ k : ℤ, 0 ≤ k → k ≤ (span R : ℤ) → Yw R k = 0 ∨ Yw R k = 1 :=
    fun k h1 h2 => Yw_bit hR h1 h2
  have hsp : (span R : ℤ) = (M : ℤ) * p + w := by exact_mod_cast hN
  have hMp : (0 : ℤ) ≤ (M : ℤ) * p := by positivity
  -- the replaced first column of the cap
  have hY0 : ∀ r : ℤ, r ∈ insert ((w : ℤ) - t')
      ((mixedReflectFlags w (insert s' (Xc.erase t'))).erase 0) ↔ r ∈ Cd := by
    intro r
    rcases hcap with ⟨hsw, hCd⟩ | ⟨hlt, hwX, hCd⟩
    · rw [hCd]
      simp only [Finset.mem_insert, Finset.mem_erase, mem_mixedReflectFlags]
      constructor
      · rintro (h | ⟨h0, h1 | ⟨h1, h2⟩⟩)
        · rw [show (w : ℤ) - r = t' by omega]; exact ht'
        · exfalso; apply h0; omega
        · exact h2
      · intro h
        by_cases e : (w : ℤ) - r = t'
        · left; omega
        · right
          refine ⟨?_, Or.inr ⟨e, h⟩⟩
          intro h0
          apply hs'
          rw [hsw]
          rw [h0, sub_zero] at h
          exact h
    · rw [hCd]
      simp only [Finset.mem_insert, Finset.mem_erase, mem_mixedReflectFlags]
      constructor
      · rintro (h | ⟨h0, h1 | ⟨h1, h2⟩⟩)
        · right
          refine ⟨by omega, ?_⟩
          rw [show (w : ℤ) - r = t' by omega]; exact ht'
        · left; omega
        · right; exact ⟨h0, h2⟩
      · rintro (h | ⟨h0, h1⟩)
        · right; exact ⟨by omega, Or.inl (by omega)⟩
        · by_cases e : (w : ℤ) - r = t'
          · left; omega
          · right; exact ⟨h0, Or.inr ⟨e, h1⟩⟩
  -- the interior head columns: the mark column `w - s'` is replaced by `w - t'`
  have hYh : ∀ r : ℤ, r ∈ insert ((w : ℤ) - t')
      ((mixedReflectFlags w (insert s' (Xc.erase t'))).erase ((w : ℤ) - s')) ↔
      r ∈ mixedReflectFlags w Xc := by
    intro r
    simp only [Finset.mem_insert, Finset.mem_erase, mem_mixedReflectFlags]
    constructor
    · rintro (h | ⟨h0, h1 | ⟨h1, h2⟩⟩)
      · rw [show (w : ℤ) - r = t' by omega]; exact ht'
      · exfalso; apply h0; omega
      · exact h2
    · intro h
      by_cases e : (w : ℤ) - r = t'
      · left; omega
      · right
        refine ⟨?_, Or.inr ⟨e, h⟩⟩
        intro h0
        apply hs'
        rw [show s' = (w : ℤ) - r by omega]
        exact h
  -- the terminal head columns
  have hYt : ∀ r : ℤ, r ∈ (mixedReflectFlags w (insert s' (Xc.erase t'))).erase ((w : ℤ) - s') ↔
      (w : ℤ) - r ∈ Xc.erase t' := by
    intro r
    simp only [Finset.mem_erase, mem_mixedReflectFlags, Finset.mem_insert]
    constructor
    · rintro ⟨h0, h1 | ⟨h1, h2⟩⟩
      · exfalso; apply h0; omega
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, Or.inr ⟨h1, h2⟩⟩
      intro h0
      apply hs'
      rw [show s' = (w : ℤ) - r by omega]
      exact h2
  refine ⟨?_, ?_, ?_⟩
  · intro r hr hrw
    lift r to ℕ using hr.le
    have hr1 : 1 ≤ r := by exact_mod_cast hr
    have hrw' : r ≤ w := by exact_mod_cast hrw
    have h := hinit r hr1 hrw'
    refine ⟨mixed_word_eq_indicator (hbX _ (by positivity) (by omega)) _ _ h.1,
      mixed_word_eq_indicator (hbY _ (by positivity) (by omega)) _ _ (h.2.trans (hY0 _).symm)⟩
  · intro r hr hrw
    have hpos : (span R : ℤ) - ((M : ℤ) * p + r) = (w : ℤ) - r := by rw [hsp]; ring
    have hrot := terminal_closed_words_rotate hR (x := (M : ℤ) * p + r) (by positivity)
      (by rw [hsp]; omega)
    rw [hpos] at hrot
    obtain ⟨u, hu⟩ : ∃ u : ℕ, (u : ℤ) = (w : ℤ) - r := ⟨((w : ℤ) - r).toNat, by omega⟩
    have h := hcapc u (by omega) (by omega)
    rw [hu] at h
    refine ⟨mixed_word_eq_indicator (hbX _ (by positivity) (by rw [hsp]; omega)) _ _ ?_,
      mixed_word_eq_indicator (hbY _ (by positivity) (by rw [hsp]; omega)) _ _ ?_⟩
    · rw [← hrot.2]
      refine h.2.trans ?_
      simp only [Finset.mem_erase, mem_mixedReflectFlags]
      constructor
      · rintro ⟨-, h2⟩; exact h2
      · intro h2; exact ⟨by omega, h2⟩
    · rw [← hrot.1]
      exact h.1.trans (hYt r).symm
  · intro j hj hjM r hr hrw
    lift j to ℕ using hj.le
    lift r to ℕ using hr
    have hj0 : 0 < j := by exact_mod_cast hj
    have hjM' : j < M := by exact_mod_cast hjM
    have hrw' : r ≤ w := by exact_mod_cast hrw
    have h := hpin j hj0 hjM' r hrw'
    have e : (j : ℤ) * p + r = ((j * p + r : ℕ) : ℤ) := by push_cast; ring
    rw [e]
    have hle : (j * p + r : ℕ) ≤ span R := by
      have : j * p ≤ M * p := Nat.mul_le_mul_right p hjM'.le
      omega
    refine ⟨mixed_word_eq_indicator (hbX _ (by positivity) (by exact_mod_cast hle)) _ _ h.1,
      ?_⟩
    by_cases hl : live (j : ℤ)
    · simp only [hl, ↓reduceIte]
      refine mixed_word_eq_indicator (hbY _ (by positivity) (by exact_mod_cast hle)) _ _ ?_
      have h2 := h.2
      simp only [hl, ↓reduceIte] at h2
      exact h2
    · simp only [hl, Bool.false_eq_true, ite_false]
      refine mixed_word_eq_indicator (hbY _ (by positivity) (by exact_mod_cast hle)) _ _ ?_
      have h2 := h.2
      simp only [hl, Bool.false_eq_true, ite_false] at h2
      exact h2.trans (hYh _).symm

/-- **The marked return of the case-(d) read, with the marked profile.**  From the flags of the
deleting head `(Xc, Yc)`, the contacts `t' < s'` of the legal mark `(insert s' (Xc.erase t'), Yc)`,
and the words of the keeping read `R`. -/
theorem mixed_gate_of_flags_live {R : Diagram} (hR : IsConnectedSkew R) {p w M : ℕ}
    (live : ℤ → Bool)
    (hN : span R = M * p + w)
    {Xc Yc Cd : Finset ℤ} {t' s' : ℤ}
    (ht' : t' ∈ Xc) (hs' : s' ∉ Xc) (hts : t' < s') (hs'w : s' ≤ (w : ℤ)) (ht'0 : 0 ≤ t')
    (hMark : MixedMarkedFlagProfile (insert s' (Xc.erase t')) Yc w)
    (hcap : (s' = w ∧ Cd = mixedReflectFlags w Xc) ∨
      (s' < w ∧ (w : ℤ) ∈ Xc ∧ Cd = insert ((w : ℤ) - s') ((mixedReflectFlags w Xc).erase 0)))
    (hpin : ∀ j : ℕ, 0 < j → j < M → ∀ x : ℕ, x ≤ w →
      (Xw R ((j * p + x : ℕ) : ℤ) = 1 ↔ (x : ℤ) ∈ mixedReflectFlags w Yc) ∧
      (Yw R ((j * p + x : ℕ) : ℤ) = 1 ↔ (x : ℤ) ∈
        (if live (j : ℤ) then mixedReflectFlags w (insert s' (Xc.erase t'))
          else mixedReflectFlags w Xc)))
    (hinit : ∀ x : ℕ, 1 ≤ x → x ≤ w →
      (Xw R (x : ℤ) = 1 ↔ (x : ℤ) ∈ mixedReflectFlags w Yc) ∧ (Yw R (x : ℤ) = 1 ↔ (x : ℤ) ∈ Cd))
    (hcapc : ∀ x : ℕ, 1 ≤ x → x ≤ w →
      (Xw (rotate R) (x : ℤ) = 1 ↔ (x : ℤ) ∈ Xc.erase t') ∧
      (Yw (rotate R) (x : ℤ) = 1 ↔ (x : ℤ) ∈ Yc.erase 0)) :
    ∃ (s t : ℤ) (X Y : Finset ℤ),
      0 ≤ t ∧ t < s ∧ s ≤ (w : ℤ) ∧ MixedMarkedFlagProfile X Y w ∧ s ∉ Y ∧ t ∈ Y ∧
      MixedDMarkedReturn R p w M s t X Y live := by
  refine ⟨(w : ℤ) - t', (w : ℤ) - s', mixedReflectFlags w Yc,
    mixedReflectFlags w (insert s' (Xc.erase t')), by omega, by omega, by omega,
    reflect_mixed_profile_pub hMark, ?_, ?_,
    mixed_d_return_of_flags_live hR live hN ht' hs' hts hcap hpin hinit hcapc⟩
  · rw [mem_mixedReflectFlags, show (w : ℤ) - ((w : ℤ) - t') = t' by ring]
    simp only [Finset.mem_insert, Finset.mem_erase]
    rintro (h | ⟨h, -⟩)
    · omega
    · exact h rfl
  · rw [mem_mixedReflectFlags, show (w : ℤ) - ((w : ℤ) - s') = s' by ring]
    exact Finset.mem_insert_self _ _

end SkewRestorationBash
