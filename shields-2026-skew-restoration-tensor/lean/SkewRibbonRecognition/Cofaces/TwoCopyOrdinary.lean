-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/TwoCopyOrdinary.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/TwoCopyOrdinary.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/TwoCopyOrdinary.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.TwoCopyFlagsOrdinary
import SkewRibbonRecognition.Cofaces.TwoCopyMatrix
import SkewRibbonRecognition.Comparison.MixedFlags

/-!
# The flag lists of the ordinary two-copy diagram

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:ordinary-two-copy`), the complete actual flags of
`Z = Row₂ ∘_μ J` for an ordinary case-(a) finer of period `r`, width `v` and phases `(s, t)`:
`X_Z = B₀ ⊔ (r + B₀) ⊔ (2r + B₊) ⊔ {2r + s}`, `Y_Z = C₀ ⊔ (r + C₀) ⊔ (2r + C₊) ⊔ {t}` with
`B₀ = B₊ ⊔ B₋`, `C₀ = C₊ ⊔ C₋`, where

* `B₊ = X_J ∩ (0, v]` and `C₊ = (Y_J ∩ [0, v]) \ {t}` are the mark lists (`ordBp`, `ordCp`),
* `B₋ = X_J ∩ (v, r)` and `C₋ = Y_J ∩ (v, r)` are the private lists (`ordBm`, `ordCm`).

`ordWords` restates the boundary-word facts of the finer in closed words on integer positions;
`mem_betaX_twoCopy`, `mem_betaY_twoCopy` are the flags.  The mark lists and the private lists are
equinumerous and interlaced (`card_ordCp`, `card_ordCm`, `count_ordCp_le`, `count_ordCm_le`), from
the heights `1` at `v` and at `r - 1` and the positivity of the height word.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

variable {μ : MarkedInner} {s t : ℤ}

/-- **The boundary words of an ordinary finer, in closed words.** -/
theorem ordWords (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a)
    (hph : μ.IsPhases s t) :
    1 ≤ s ∧ s ≤ μ.width ∧ 0 ≤ t ∧ t < μ.width ∧ 1 ≤ (μ.width : ℤ) ∧
      (μ.width : ℤ) < μ.period ∧ (span μ.E : ℤ) = μ.period + μ.width ∧
      Xw μ.E μ.period = 0 ∧
      (∀ b : ℤ, 1 ≤ b → b < μ.width → Xw μ.E (μ.period + b) = Xw μ.E b + if b = s then 1 else 0) ∧
      Xw μ.E s = 0 ∧ Xw μ.E (μ.period + μ.width) = 1 ∧
      Yw μ.E μ.period = (if 0 < t then 1 else 0) ∧
      (∀ b : ℤ, 1 ≤ b → b < μ.width → Yw μ.E (μ.period + b) = Yw μ.E b - if b = t then 1 else 0) ∧
      Yw μ.E t = 1 ∧ Yw μ.E μ.width = 0 ∧
      hwd μ.E μ.width = 1 ∧ hwd μ.E (μ.period - 1) = 1 ∧
      (∀ k, 0 ≤ k → k < μ.period + μ.width → 1 ≤ hwd μ.E k) := by
  have h : μ.IsLegalNonempty := ⟨hμ, hW⟩
  have OW := SkewGluing.FoldSupplied.IsLegalNonempty.ordWords h hca hph
  obtain ⟨hr, hsp⟩ := period_span hμ
  have hrz : (μ.period.toNat : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  obtain ⟨hs1, hsv, ht0, htv, -, -⟩ := hph
  have hv1 := OW.v_pos
  have hvr := OW.v_lt
  have hwz : μ.widthZ = (μ.width : ℤ) := rfl
  have hJ := h.isConnectedSkew_E
  have wB : ∀ x : ℤ, 1 ≤ x → x < μ.period + μ.width → Xw μ.E x = wordB μ.E x := fun x h1 h2 => by
    unfold Xw; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have wA : ∀ x : ℤ, 1 ≤ x → x < μ.period + μ.width → Yw μ.E x = wordA μ.E x := fun x h1 h2 => by
    unfold Yw; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hsN : ((s.toNat : ℕ) : ℤ) = s := by omega
  have htN : ((t.toNat : ℕ) : ℤ) = t := by omega
  have hheights := mixed_heights hμ
  refine ⟨hs1, by omega, ht0, by omega, by omega, by omega, hsp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hheights.1, hheights.2.1, fun k hk0 hk1 => hwd_pos hJ hk0 (by omega)⟩
  · rw [wB _ (by omega) (by omega)]
    have := OW.B_r; rwa [hrz] at this
  · intro b hb1 hbv
    rw [wB _ (by omega) (by omega), wB _ (by omega) (by omega)]
    have hc := OW.copyB b.toNat (by omega) (by omega)
    have e : (((μ.period.toNat + b.toNat : ℕ)) : ℤ) = μ.period + b := by push_cast; omega
    rw [e, show ((b.toNat : ℕ) : ℤ) = b by omega] at hc
    rw [hc]
    congr 1
    by_cases hb : b = s
    · rw [ite_eq_left hb, ite_eq_left (by omega)]
    · rw [ite_eq_right hb, ite_eq_right (by omega)]
  · rcases eq_or_lt_of_le hsv with hs | hs
    · rw [hs, hwz, wB _ (by omega) (by omega)]
      have := OW.B_v; rw [ite_eq_right (by omega)] at this; exact this
    · rw [wB _ (by omega) (by omega)]
      have := OW.capB; rwa [hsN] at this
  · rw [← hsp]; exact Xw_span (by omega)
  · rw [wA _ (by omega) (by omega)]
    have := OW.A_r; rw [hrz] at this; rw [this]
    by_cases ht : 0 < t
    · rw [ite_eq_left (by omega), ite_eq_left ht]
    · rw [ite_eq_right (by omega), ite_eq_right ht]
  · intro b hb1 hbv
    rw [wA _ (by omega) (by omega), wA _ (by omega) (by omega)]
    have hc := OW.copyA b.toNat (by omega) (by omega)
    have e : (((μ.period.toNat + b.toNat : ℕ)) : ℤ) = μ.period + b := by push_cast; omega
    rw [e, show ((b.toNat : ℕ) : ℤ) = b by omega] at hc
    rw [hc]
    congr 1
    by_cases hb : b = t
    · rw [ite_eq_left hb, ite_eq_left (by omega)]
    · rw [ite_eq_right hb, ite_eq_right (by omega)]
  · rcases eq_or_lt_of_le ht0 with ht | ht
    · rw [← ht, Yw_zero]
    · rw [wA _ (by omega) (by omega)]
      have := OW.capA (by omega); rwa [htN] at this
  · rw [wA _ (by omega) (by omega)]
    exact OW.A_v

/-! ### The four lists -/

/-- The mark rows `B₊ = X_J ∩ (0, v]`. -/
noncomputable def ordBp (μ : MarkedInner) : Finset ℤ :=
  (Finset.Icc 1 (μ.width : ℤ)).filter fun k => Xw μ.E k = 1

/-- The private rows `B₋ = X_J ∩ (v, r)`. -/
noncomputable def ordBm (μ : MarkedInner) : Finset ℤ :=
  (Finset.Ioo (μ.width : ℤ) μ.period).filter fun k => Xw μ.E k = 1

/-- The mark columns `C₊ = (Y_J ∩ [0, v]) \ {t}`. -/
noncomputable def ordCp (μ : MarkedInner) (t : ℤ) : Finset ℤ :=
  (Finset.Icc 0 (μ.width : ℤ)).filter fun k => Yw μ.E k = 1 ∧ k ≠ t

/-- The private columns `C₋ = Y_J ∩ (v, r)`. -/
noncomputable def ordCm (μ : MarkedInner) : Finset ℤ :=
  (Finset.Ioo (μ.width : ℤ) μ.period).filter fun k => Yw μ.E k = 1

/-- Counting a `{0,1}` word on an interval. -/
theorem card_filter_word (f : ℤ → ℤ) (a b : ℤ) (hf : ∀ k ∈ Finset.Icc a b, f k = 0 ∨ f k = 1) :
    (((Finset.Icc a b).filter fun k => f k = 1).card : ℤ) = ∑ k ∈ Finset.Icc a b, f k := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rcases hf k hk with h | h <;> simp [h]

section Counts

variable (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) (hph : μ.IsPhases s t)
include hμ hW hca hph

/-- The threshold count of the mark lists, as a height difference. -/
theorem count_ordBp (θ : ℤ) (hθ : 1 ≤ θ) :
    (((ordBp μ).filter (θ ≤ ·)).card : ℤ) =
      ∑ k ∈ Finset.Icc θ (μ.width : ℤ), Xw μ.E k := by
  obtain ⟨-, -, -, -, hv1, hvr, hsp, -⟩ := ordWords hμ hW hca hph
  have hJ := (show μ.IsLegalNonempty from ⟨hμ, hW⟩).isConnectedSkew_E
  rw [← card_filter_word _ _ _ fun k hk => by
    rw [Finset.mem_Icc] at hk; exact Xw_bit hJ (by omega) (by omega)]
  congr 2
  ext k; simp only [ordBp, Finset.mem_filter, Finset.mem_Icc]; omega

theorem count_ordCp (θ : ℤ) (hθ : 0 ≤ θ) :
    (((ordCp μ t).filter (θ ≤ ·)).card : ℤ) =
      ∑ k ∈ Finset.Icc θ (μ.width : ℤ), Yw μ.E k - if θ ≤ t then 1 else 0 := by
  obtain ⟨-, -, ht0, htv, hv1, hvr, hsp, -, -, -, -, -, -, hYt, -⟩ := ordWords hμ hW hca hph
  have hJ := (show μ.IsLegalNonempty from ⟨hμ, hW⟩).isConnectedSkew_E
  rw [← card_filter_word _ _ _ fun k hk => by
    rw [Finset.mem_Icc] at hk; exact Yw_bit hJ (by omega) (by omega)]
  by_cases hθt : θ ≤ t
  · rw [ite_eq_left hθt]
    have e : (Finset.Icc θ (μ.width : ℤ)).filter (fun k => Yw μ.E k = 1) =
        insert t ((ordCp μ t).filter (θ ≤ ·)) := by
      ext k; simp only [ordCp, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        by_cases hk : k = t
        · exact Or.inl hk
        · exact Or.inr ⟨⟨⟨by omega, h2⟩, h3, hk⟩, h1⟩
      · rintro (rfl | ⟨⟨⟨h1, h2⟩, h3, -⟩, h4⟩)
        · exact ⟨⟨hθt, by omega⟩, hYt⟩
        · exact ⟨⟨h4, h2⟩, h3⟩
    rw [e, Finset.card_insert_of_notMem (by simp [ordCp])]
    push_cast; ring
  · rw [ite_eq_right hθt, sub_zero]
    congr 2
    ext k; simp only [ordCp, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, -⟩, h4⟩; exact ⟨⟨h4, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨by omega, h2⟩, h3, by omega⟩, h1⟩

theorem count_ordBm (θ : ℤ) (hθ : (μ.width : ℤ) < θ) :
    (((ordBm μ).filter (θ ≤ ·)).card : ℤ) = ∑ k ∈ Finset.Icc θ (μ.period - 1), Xw μ.E k := by
  obtain ⟨-, -, -, -, hv1, hvr, hsp, -⟩ := ordWords hμ hW hca hph
  have hJ := (show μ.IsLegalNonempty from ⟨hμ, hW⟩).isConnectedSkew_E
  rw [← card_filter_word _ _ _ fun k hk => by
    rw [Finset.mem_Icc] at hk; exact Xw_bit hJ (by omega) (by omega)]
  congr 2
  ext k; simp only [ordBm, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo]; omega

theorem count_ordCm (θ : ℤ) (hθ : (μ.width : ℤ) < θ) :
    (((ordCm μ).filter (θ ≤ ·)).card : ℤ) = ∑ k ∈ Finset.Icc θ (μ.period - 1), Yw μ.E k := by
  obtain ⟨-, -, -, -, hv1, hvr, hsp, -⟩ := ordWords hμ hW hca hph
  have hJ := (show μ.IsLegalNonempty from ⟨hμ, hW⟩).isConnectedSkew_E
  rw [← card_filter_word _ _ _ fun k hk => by
    rw [Finset.mem_Icc] at hk; exact Yw_bit hJ (by omega) (by omega)]
  congr 2
  ext k; simp only [ordCm, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo]; omega

/-- The word difference on `[θ, v]` is `1 - H(θ - 1) ≤ 0` for `θ > 0`, and `1` at `θ = 0`. -/
theorem sum_mark_window (θ : ℤ) (hθ0 : 0 ≤ θ) (hθv : θ ≤ μ.width) :
    (0 < θ → ∑ k ∈ Finset.Icc θ (μ.width : ℤ), Yw μ.E k -
      ∑ k ∈ Finset.Icc θ (μ.width : ℤ), Xw μ.E k ≤ 0) ∧
    (θ = 0 → ∑ k ∈ Finset.Icc θ (μ.width : ℤ), Yw μ.E k -
      ∑ k ∈ Finset.Icc θ (μ.width : ℤ), Xw μ.E k = 1) := by
  obtain ⟨-, -, -, -, hv1, hvr, hsp, -, -, -, -, -, -, -, -, hHv, -, hpos⟩ :=
    ordWords hμ hW hca hph
  rw [← Finset.sum_sub_distrib]
  constructor
  · intro h0
    have := hwd_sub μ.E (k₁ := θ - 1) (k₂ := μ.width) (by omega) (by omega)
    rw [hHv, show θ - 1 + 1 = θ by ring] at this
    have := hpos (θ - 1) (by omega) (by omega)
    linarith
  · rintro rfl
    have := hwd_sub μ.E (k₁ := 0) (k₂ := μ.width) le_rfl (by omega)
    rw [hHv, hwd_zero, zero_add] at this
    have e : Finset.Icc (0 : ℤ) μ.width = insert (0 : ℤ) (Finset.Icc (1 : ℤ) μ.width) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [e, Finset.sum_insert (by simp), ← this, Yw_zero, Xw_zero]
    ring

/-- The word difference on `[θ, r - 1]`, `v < θ`, is `1 - H(θ - 1) ≤ 0`, and `0` at `θ = v + 1`. -/
theorem sum_private_window (θ : ℤ) (hθ0 : (μ.width : ℤ) < θ) (hθv : θ ≤ μ.period) :
    ∑ k ∈ Finset.Icc θ (μ.period - 1), Yw μ.E k - ∑ k ∈ Finset.Icc θ (μ.period - 1), Xw μ.E k ≤
      0 ∧ (θ = μ.width + 1 → ∑ k ∈ Finset.Icc θ (μ.period - 1), Yw μ.E k -
        ∑ k ∈ Finset.Icc θ (μ.period - 1), Xw μ.E k = 0) := by
  obtain ⟨-, -, -, -, hv1, hvr, hsp, -, -, -, -, -, -, -, -, hHv, hHr, hpos⟩ :=
    ordWords hμ hW hca hph
  rw [← Finset.sum_sub_distrib]
  have := hwd_sub μ.E (k₁ := θ - 1) (k₂ := μ.period - 1) (by omega) (by omega)
  rw [hHr, show θ - 1 + 1 = θ by ring] at this
  refine ⟨?_, fun hθ => ?_⟩
  · have := hpos (θ - 1) (by omega) (by omega)
    linarith
  · subst hθ
    rw [show (μ.width : ℤ) + 1 - 1 = μ.width by ring, hHv] at this
    linarith

theorem card_ordCp : (ordCp μ t).card = (ordBp μ).card := by
  obtain ⟨-, -, ht0, htv, hv1, -⟩ := ordWords hμ hW hca hph
  have h1 := count_ordCp hμ hW hca hph 0 le_rfl
  have h2 := count_ordBp hμ hW hca hph 1 le_rfl
  have h3 := (sum_mark_window hμ hW hca hph 0 le_rfl (by omega)).2 rfl
  rw [Finset.filter_true_of_mem fun x hx => by
    simp only [ordCp, Finset.mem_filter, Finset.mem_Icc] at hx ⊢; omega] at h1
  rw [Finset.filter_true_of_mem fun x hx => by
    simp only [ordBp, Finset.mem_filter, Finset.mem_Icc] at hx ⊢; omega] at h2
  have e : Finset.Icc (0 : ℤ) μ.width = insert (0 : ℤ) (Finset.Icc (1 : ℤ) μ.width) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [e, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Xw_zero, Yw_zero] at h3
  rw [e, Finset.sum_insert (by simp), Yw_zero, ite_eq_left ht0] at h1
  omega

theorem card_ordCm : (ordCm μ).card = (ordBm μ).card := by
  obtain ⟨-, -, -, -, hv1, hvr, -⟩ := ordWords hμ hW hca hph
  have h1 := count_ordCm hμ hW hca hph (μ.width + 1) (by omega)
  have h2 := count_ordBm hμ hW hca hph (μ.width + 1) (by omega)
  have h3 := (sum_private_window hμ hW hca hph (μ.width + 1) (by omega) (by omega)).2 rfl
  rw [Finset.filter_true_of_mem fun x hx => by
    simp only [ordCm, Finset.mem_filter, Finset.mem_Ioo] at hx ⊢; omega] at h1
  rw [Finset.filter_true_of_mem fun x hx => by
    simp only [ordBm, Finset.mem_filter, Finset.mem_Ioo] at hx ⊢; omega] at h2
  omega

/-- **The mark lists interlace.** -/
theorem count_ordCp_le (θ : ℤ) :
    ((ordCp μ t).filter (θ ≤ ·)).card ≤ ((ordBp μ).filter (θ ≤ ·)).card := by
  obtain ⟨-, -, ht0, htv, hv1, -⟩ := ordWords hμ hW hca hph
  by_cases h0 : θ ≤ 0
  · rw [Finset.filter_true_of_mem fun x hx => by
      simp only [ordCp, Finset.mem_filter, Finset.mem_Icc] at hx ⊢; omega,
      Finset.filter_true_of_mem fun x hx => by
      simp only [ordBp, Finset.mem_filter, Finset.mem_Icc] at hx ⊢; omega]
    exact (card_ordCp hμ hW hca hph).le
  by_cases hv : (μ.width : ℤ) < θ
  · rw [Finset.filter_false_of_mem fun x hx => by
      simp only [ordCp, Finset.mem_filter, Finset.mem_Icc] at hx ⊢; omega]
    exact Nat.zero_le _
  have h1 := count_ordCp hμ hW hca hph θ (by omega)
  have h2 := count_ordBp hμ hW hca hph θ (by omega)
  have h3 := (sum_mark_window hμ hW hca hph θ (by omega) (by omega)).1 (by omega)
  have : (if θ ≤ t then (1 : ℤ) else 0) ≥ 0 := by split_ifs <;> omega
  omega

/-- **The private lists interlace.** -/
theorem count_ordCm_le (θ : ℤ) :
    ((ordCm μ).filter (θ ≤ ·)).card ≤ ((ordBm μ).filter (θ ≤ ·)).card := by
  obtain ⟨-, -, -, -, hv1, hvr, -⟩ := ordWords hμ hW hca hph
  by_cases h0 : θ ≤ μ.width
  · rw [Finset.filter_true_of_mem fun x hx => by
      simp only [ordCm, Finset.mem_filter, Finset.mem_Ioo] at hx ⊢; omega,
      Finset.filter_true_of_mem fun x hx => by
      simp only [ordBm, Finset.mem_filter, Finset.mem_Ioo] at hx ⊢; omega]
    exact (card_ordCm hμ hW hca hph).le
  by_cases hv : μ.period - 1 < θ
  · rw [Finset.filter_false_of_mem fun x hx => by
      simp only [ordCm, Finset.mem_filter, Finset.mem_Ioo] at hx ⊢; omega]
    exact Nat.zero_le _
  have h1 := count_ordCm hμ hW hca hph θ (by omega)
  have h2 := count_ordBm hμ hW hca hph θ (by omega)
  have h3 := (sum_private_window hμ hW hca hph θ (by omega) (by omega)).1
  omega

end Counts

end SkewRibbonRecognition
