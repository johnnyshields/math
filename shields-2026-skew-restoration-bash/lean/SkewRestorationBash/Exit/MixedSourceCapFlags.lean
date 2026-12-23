/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedPairRank
import SkewRestorationBash.Exit.MixedMarkContacts
import SkewRestorationBash.MixedFlagReturn

/-!
# The first caps of the mixed (c) source as flag lists

`subsec:two-mixed-tails-e51`: the first forward cap of the source is the zero board with column
zero and row \(t\) deleted, that is the closed flags of the mark with row \(s\) and column zero
deleted.  The first turned cap is the reflection of the mark's column flags in its rows, and the
reflection of its row flags with \(t\) adjoined and the top row deleted in its columns.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod (betaX betaY)

/-- **The first caps of the mixed (c) source in integer flags.** -/
theorem mixed_c_source_cap_flags {χ : Chart}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) {N : ℕ}
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hwN : χ.ω.width < N + 1)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1)) :
    let cast := fun (S : Finset (Fin (χ.ω.width + 1))) => S.image fun i => (i.val : ℤ)
    cast (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut).rows =
        (betaX χ.ω.W).erase s ∧
      cast (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut).cols =
        (betaY χ.ω.W).erase 0 ∧
      cast (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr).rows =
        mixedReflectFlags (χ.ω.width : ℤ) (betaY χ.ω.W) ∧
      cast (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr).cols =
        mixedReflectFlags (χ.ω.width : ℤ) ((insert t (betaX χ.ω.W)).erase (χ.ω.width : ℤ)) := by
  classical
  revert hwN hcut hcutr
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  set F₀ := χ.ω.compose χ.D with hF₀
  intro hwN hcut hcutr cast
  have hGr : (cellProfile (rotate F₀)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead F₀ hF hNF true).top
  have hωL : χ.ω.IsLegal := hχ.1.2.2.2
  have hω : χ.ω.IsLegalNonempty := ⟨hωL, hW⟩
  have hD := hχ.1.1
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hpZ : (p : ℤ) = χ.ω.period := hω.1.period_toNat_cast
  have hspan : (span F₀ : ℤ) = (span χ.D : ℤ) * χ.ω.period + χ.ω.widthZ :=
    MarkedInner.span_compose_Z hω.1 hD
  have hspanN : (span F₀ : ℤ) = ((M * p + w : ℕ) : ℤ) := by
    rw [hspan]; push_cast; rw [hpZ]; rfl
  have hWspan : span χ.ω.W = w := rfl
  have hfwd := cap_flags_of_words hF hFTop hwN hcut
  have hrev := cap_flags_of_words (isConnectedSkew_rotate hF) hGr hwN hcutr
  have hs1 := hph.1
  have hsw : s ≤ (w : ℤ) := hph.2.1
  have ht0 := hph.2.2.1
  have htw : t < (w : ℤ) := hph.2.2.2.1
  obtain ⟨hXs, hXt⟩ := mixed_c_mark_contacts hω hc hph
  have hspD : 1 ≤ (span χ.D : ℤ) := span_pos hD
  have hXm : ∀ x : ℤ, x ∈ betaX χ.ω.W ↔ 1 ≤ x ∧ x ≤ w ∧ Xw χ.ω.W x = 1 := by
    intro x
    constructor
    · intro hx
      obtain ⟨h1, h2⟩ := SkewRibbonPeriod.betaX_bounds hWc hx
      exact ⟨by omega, by omega,
        ((native_beta_words hWc (by omega) h2).1.mp hx)⟩
    · rintro ⟨h1, h2, h3⟩
      exact (native_beta_words hWc (by omega) (by omega)).1.mpr h3
  have hYm : ∀ y : ℤ, y ∈ betaY χ.ω.W ↔ 0 ≤ y ∧ y ≤ w ∧ Yw χ.ω.W y = 1 := by
    intro y
    constructor
    · intro hy
      obtain ⟨h1, h2⟩ := SkewRibbonPeriod.betaY_bounds hWc hy
      exact ⟨h1, by omega, ((native_beta_words hWc h1 (by omega)).2.mp hy)⟩
    · rintro ⟨h1, h2, h3⟩
      exact (native_beta_words hWc h1 (by omega)).2.mpr h3
  have hYw : Yw χ.ω.W (w : ℤ) = 0 := by
    have := Yw_span (P := χ.ω.W) (span_pos hWc)
    rwa [hWspan] at this
  have hX0 : ∀ k : ℕ, k ≤ w → Xw F₀ (k : ℤ) =
      if (k : ℤ) = s then 0 else if (k : ℤ) = t then 0 else Xw χ.ω.W k := by
    intro k hk
    have h := mixed_c_source_pin_words hχ hW hc hph (j := 0) (Nat.zero_le _) (k := k) hk
    rw [Nat.zero_mul, Nat.zero_add] at h
    rw [h.1]
    simp [Xw_zero, Yw_zero]
  have hY0 : ∀ k : ℕ, k ≤ w → Yw F₀ (k : ℤ) = Yw χ.ω.W k := by
    intro k hk
    have h := mixed_c_source_pin_words hχ hW hc hph (j := 0) (Nat.zero_le _) (k := k) hk
    rw [Nat.zero_mul, Nat.zero_add] at h
    exact h.2
  have hXM : ∀ k : ℕ, k ≤ w → Xw F₀ ((M * p + k : ℕ) : ℤ) =
      if (k : ℤ) = s then 1 else if (k : ℤ) = t then 1 else Xw χ.ω.W k := by
    intro k hk
    have h := mixed_c_source_pin_words hχ hW hc hph (j := M) le_rfl (k := k) hk
    rw [h.1, Xw_span hspD, Yw_span hspD]
    simp
  have hYM : ∀ k : ℕ, k ≤ w → Yw F₀ ((M * p + k : ℕ) : ℤ) = Yw χ.ω.W k := by
    intro k hk
    exact (mixed_c_source_pin_words hχ hW hc hph (j := M) le_rfl (k := k) hk).2
  have finOf : ∀ x : ℤ, 0 ≤ x → x ≤ w → ∃ i : Fin (w + 1), (i.val : ℤ) = x := fun x h1 h2 =>
    ⟨⟨x.toNat, by omega⟩, by simp; omega⟩
  have hsF : (span F₀ : ℤ) = ((M * p + w : ℕ) : ℤ) := hspanN
  have hcast : ∀ (S : Finset (Fin (w + 1))) (x : ℤ), x ∈ cast S ↔ ∃ i ∈ S, (i.val : ℤ) = x := by
    intro S x; simp only [cast, Finset.mem_image]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x
    rw [hcast, Finset.mem_erase, hXm]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨h1, h2⟩ := (hfwd i).1.mp hi
      have hi' := i.isLt
      rw [hX0 i.val (by omega)] at h2
      split_ifs at h2 with e1 e2
      · omega
      · omega
      · exact ⟨e1, by exact_mod_cast h1, by omega, h2⟩
    · rintro ⟨hne, h1, h2, h3⟩
      obtain ⟨i, hix⟩ := finOf x (by omega) h2
      refine ⟨i, (hfwd i).1.mpr ⟨by omega, ?_⟩, hix⟩
      rw [hX0 i.val (by have := i.isLt; omega)]
      have hit : (i.val : ℤ) ≠ t := fun e => by rw [hix] at e; rw [e] at h3; omega
      rw [if_neg (by rw [hix]; exact hne), if_neg hit]
      simpa [hix] using h3
  · ext x
    rw [hcast, Finset.mem_erase, hYm]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨h1, h2⟩ := (hfwd i).2.mp hi
      have hi' := i.isLt
      rw [hY0 i.val (by omega)] at h2
      exact ⟨by omega, by omega, by omega, h2⟩
    · rintro ⟨hne, h1, h2, h3⟩
      obtain ⟨i, hix⟩ := finOf x h1 h2
      refine ⟨i, (hfwd i).2.mpr ⟨by omega, ?_⟩, hix⟩
      rw [hY0 i.val (by have := i.isLt; omega), hix]
      exact h3
  · ext x
    rw [hcast, mem_mixedReflectFlags, hYm]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨h1, h2⟩ := (hrev i).1.mp hi
      have hi' := i.isLt
      have hxs : (i.val : ℤ) ≤ (span F₀ : ℤ) := by rw [hsF]; push_cast; omega
      have h3 := (Xw_rotate_eq_one_iff hF (by positivity) hxs).mp h2
      have e : (span F₀ : ℤ) - (i.val : ℤ) = ((M * p + (w - i.val) : ℕ) : ℤ) := by
        rw [hsF]; push_cast [Nat.cast_sub (by omega : i.val ≤ w)]; ring
      rw [e, hYM (w - i.val) (by omega)] at h3
      refine ⟨by omega, by omega, ?_⟩
      have : (((w - i.val : ℕ) : ℤ)) = (w : ℤ) - i.val := by push_cast [Nat.cast_sub (by omega : i.val ≤ w)]; ring
      rw [this] at h3; exact h3
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨i, hix⟩ := finOf x (by omega) (by omega)
      have hx0 : x ≠ 0 := by
        intro e; rw [e, sub_zero] at h3; omega
      have hi' := i.isLt
      refine ⟨i, (hrev i).1.mpr ⟨by omega, ?_⟩, hix⟩
      have hxs : (i.val : ℤ) ≤ (span F₀ : ℤ) := by rw [hsF]; push_cast; omega
      rw [Xw_rotate_eq_one_iff hF (by positivity) hxs]
      have e : (span F₀ : ℤ) - (i.val : ℤ) = ((M * p + (w - i.val) : ℕ) : ℤ) := by
        rw [hsF]; push_cast [Nat.cast_sub (by omega : i.val ≤ w)]; ring
      rw [e, hYM (w - i.val) (by omega)]
      have : (((w - i.val : ℕ) : ℤ)) = (w : ℤ) - i.val := by push_cast [Nat.cast_sub (by omega : i.val ≤ w)]; ring
      rw [this, hix]; exact h3
  · ext x
    rw [hcast, mem_mixedReflectFlags, Finset.mem_erase, Finset.mem_insert, hXm]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨h1, h2⟩ := (hrev i).2.mp hi
      have hi' := i.isLt
      have hxs : (i.val : ℤ) ≤ (span F₀ : ℤ) := by rw [hsF]; push_cast; omega
      have h3 := (Yw_rotate_eq_one_iff hF (by positivity) hxs).mp h2
      have e : (span F₀ : ℤ) - (i.val : ℤ) = ((M * p + (w - i.val) : ℕ) : ℤ) := by
        rw [hsF]; push_cast [Nat.cast_sub (by omega : i.val ≤ w)]; ring
      rw [e, hXM (w - i.val) (by omega)] at h3
      have hk : (((w - i.val : ℕ) : ℤ)) = (w : ℤ) - i.val := by push_cast [Nat.cast_sub (by omega : i.val ≤ w)]; ring
      rw [hk] at h3
      refine ⟨by omega, ?_⟩
      split_ifs at h3 with e1 e2
      · exact Or.inr ⟨by omega, by omega, (by rw [e1]; exact hXs)⟩
      · exact Or.inl e2
      · exact Or.inr ⟨by
          by_contra hlt
          have : (w : ℤ) - i.val = 0 := by omega
          rw [this, Xw_zero] at h3; omega, by omega, h3⟩
    · rintro ⟨hne, hmem⟩
      have hx1 : 1 ≤ x := by omega
      have hxw : x ≤ w := by
        rcases hmem with e | ⟨h1, h2, h3⟩ <;> omega
      obtain ⟨i, hix⟩ := finOf x (by omega) hxw
      have hi' := i.isLt
      refine ⟨i, (hrev i).2.mpr ⟨by omega, ?_⟩, hix⟩
      have hxs : (i.val : ℤ) ≤ (span F₀ : ℤ) := by rw [hsF]; push_cast; omega
      rw [Yw_rotate_eq_one_iff hF (by positivity) hxs]
      have e : (span F₀ : ℤ) - (i.val : ℤ) = ((M * p + (w - i.val) : ℕ) : ℤ) := by
        rw [hsF]; push_cast [Nat.cast_sub (by omega : i.val ≤ w)]; ring
      rw [e, hXM (w - i.val) (by omega)]
      have hk : (((w - i.val : ℕ) : ℤ)) = (w : ℤ) - i.val := by push_cast [Nat.cast_sub (by omega : i.val ≤ w)]; ring
      rw [hk, hix]
      by_cases e1 : (w : ℤ) - x = s
      · rw [if_pos e1]
      · by_cases e2 : (w : ℤ) - x = t
        · rw [if_neg e1, if_pos e2]
        · rw [if_neg e1, if_neg e2]
          rcases hmem with e | ⟨h1, h2, h3⟩
          · exact absurd e e2
          · exact h3

end SkewRestorationBash
