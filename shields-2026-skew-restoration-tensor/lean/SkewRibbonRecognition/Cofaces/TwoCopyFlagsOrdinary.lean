-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/TwoCopyFlagsOrdinary.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/TwoCopyFlagsOrdinary.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/TwoCopyFlagsOrdinary.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.TwoCopyWords
import SkewGluing.FoldSupplied.JWords

/-!
# The flags of the ordinary two-copy diagram

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:ordinary-two-copy`), the complete actual flags of
`Z = Row₂ ∘_μ J` for an ordinary case-(a) finer `μ` of period `r`, width `v` and phases `(s, t)`:
`X_Z = B₀ ⊔ (r + B₀) ⊔ (2r + B₊) ⊔ {2r + s}` and `Y_Z = C₀ ⊔ (r + C₀) ⊔ (2r + C₊) ⊔ {t}`.

In closed words, on `[0, 2r + v]` (`ordinary_twoCopy_words`): the row word of `Z` is the row word
of `J` at the native position `natPos r 2 k` (`k` for `k ≤ r`, `k - r` beyond), with no
exception; the column word of `Z` is the column word of `J` at the native position except at the
single position `r + t` with `t > 0`, where `Z` has no column although `J` has `t`.  The ports
`j r + s` and `j r + t` read the words of `Row₂`; every other position is native.

The phases are general: the two-copy flags of `Comparison.twoCopyFlags_of_endRows` concern a row
mark, whose phases are `(w, 0)`, and do not apply to an arbitrary ordinary finer.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

variable {μ : MarkedInner} {s t : ℤ}

/-- **The closed words of the ordinary two-copy diagram.** -/
theorem ordinary_twoCopy_words (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a)
    (hph : μ.IsPhases s t) {k : ℤ} (h0 : 0 ≤ k) (h1 : k ≤ 2 * μ.period + μ.width) :
    Xw (twoCopy μ) k = Xw μ.E (natPos μ.period 2 k) ∧
      Yw (twoCopy μ) k =
        if k = μ.period + t ∧ 0 < t then 0 else Yw μ.E (natPos μ.period 2 k) := by
  have h : μ.IsLegalNonempty := ⟨hμ, hW⟩
  have OW := SkewGluing.FoldSupplied.IsLegalNonempty.ordWords h hca hph
  have hph' : μ.HasPhases s t := Or.inr ⟨hW, hph⟩
  obtain ⟨hr, hsp⟩ := period_span hμ
  have hrz : (μ.period.toNat : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  obtain ⟨hs1, hsv, ht0, htv, -, -⟩ := hph
  have hv1 := OW.v_pos
  have hvr := OW.v_lt
  have hwz : μ.widthZ = (μ.width : ℤ) := rfl
  have hr2 : 2 ≤ μ.period := by omega
  have hspZ : (span (twoCopy μ) : ℤ) = 2 * μ.period + μ.width := by
    unfold twoCopy; rw [MarkedInner.span_compose row2_connected hμ, span_row2]
  have hnat := hμ.compose_native hph' hr2 row2_connected k h0
    (by unfold twoCopy at hspZ; rw [hspZ]; exact h1)
  rw [hca] at hnat
  simp only [holesA, holesB, Finset.mem_singleton] at hnat
  have hJ := h.isConnectedSkew_E
  -- words of `J` at natural positions
  have wB : ∀ x : ℤ, 1 ≤ x → x < μ.period + μ.width → Xw μ.E x = wordB μ.E x := fun x h1 h2 => by
    unfold Xw; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have wA : ∀ x : ℤ, 1 ≤ x → x < μ.period + μ.width → Yw μ.E x = wordA μ.E x := fun x h1 h2 => by
    unfold Yw; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hnp := fun k (hk : 0 ≤ k) => natPos_two (f := μ.period) (k := k) (by omega) hk
  constructor
  · by_cases hk : k % μ.period = s
    · obtain ⟨j, hj0, hj2, rfl⟩ := port_index (by omega) (by omega) h0 (by omega) hk
      have hp := hμ.compose_ports hph' row2_connected j hj0 (by rw [span_row2]; exact hj2)
      rw [hca] at hp
      simp only [portDecode, Prod.mk.injEq] at hp
      rw [twoCopy, hp.1, hnp _ (by nlinarith)]
      have hs' : wordB μ.E s = 0 := by
        have := OW.capB; rwa [show ((s.toNat : ℕ) : ℤ) = s by omega] at this
      interval_cases j
      · rw [ite_eq_left (by omega), Xw_zero, zero_mul, zero_add, wB s (by omega) (by omega), hs']
      · rw [ite_eq_right (by omega), show 1 * μ.period + s - μ.period = s by ring, Xw_row2_one,
          wB s (by omega) (by omega), hs']
      · rw [ite_eq_right (by nlinarith), show 2 * μ.period + s - μ.period = μ.period + s by ring]
        have e2 : ((2 : ℤ) : ℤ) = (span row2 : ℤ) := by rw [span_row2]
        rw [e2, Xw_span (by rw [span_row2]; omega)]
        rcases eq_or_lt_of_le hsv with hsv' | hsv'
        · rw [hsv', hwz, ← hsp, Xw_span (by omega)]
        · rw [wB _ (by omega) (by omega)]
          have hc := OW.copyB s.toNat (by omega) (by omega)
          rw [ite_eq_left rfl] at hc
          have e : (((μ.period.toNat + s.toNat : ℕ)) : ℤ) = μ.period + s := by push_cast; omega
          rw [e, show ((s.toNat : ℕ) : ℤ) = s by omega, hs'] at hc
          rw [hc]; rfl
    · exact hnat.1 hk
  · by_cases hk : k % μ.period = t
    · obtain ⟨j, hj0, hj2, rfl⟩ := port_index (by omega) (by omega) h0 (by omega) hk
      have hp := hμ.compose_ports hph' row2_connected j hj0 (by rw [span_row2]; exact hj2)
      rw [hca] at hp
      simp only [portDecode, Prod.mk.injEq] at hp
      rw [twoCopy, hp.2, hnp _ (by nlinarith)]
      have hAt : 0 < t → wordA μ.E t = 1 := fun ht => by
        have := OW.capA (by omega); rwa [show ((t.toNat : ℕ) : ℤ) = t by omega] at this
      have hAr : wordA μ.E μ.period = if 0 < t then 1 else 0 := by
        have := OW.A_r
        rw [show ((μ.period.toNat : ℕ) : ℤ) = μ.period by omega] at this
        rw [this]; congr 1; apply propext; omega
      interval_cases j
      · rw [ite_eq_right (by omega), Yw_zero, zero_mul, zero_add, ite_eq_left (by omega)]
        rcases eq_or_lt_of_le ht0 with ht | ht
        · rw [← ht, Yw_zero]
        · rw [wA t (by omega) (by omega), hAt ht]
      · rw [Yw_row2_one, one_mul]
        by_cases ht : 0 < t
        · rw [ite_eq_left ⟨rfl, ht⟩]
        · have ht0' : t = 0 := by omega
          rw [ite_eq_right (by omega), ite_eq_left (by omega), ht0', add_zero,
            wA _ (by omega) (by omega), hAr, ite_eq_right ht]
      · rw [ite_eq_right (by omega), ite_eq_right (by nlinarith),
          show 2 * μ.period + t - μ.period = μ.period + t by ring]
        have e2 : ((2 : ℤ) : ℤ) = (span row2 : ℤ) := by rw [span_row2]
        rw [e2, Yw_span (by rw [span_row2]; omega), wA _ (by omega) (by omega)]
        rcases eq_or_lt_of_le ht0 with ht | ht
        · rw [← ht, add_zero, hAr, ite_eq_right (by omega)]
        · have hc := OW.copyA t.toNat (by omega) (by omega)
          rw [ite_eq_left rfl] at hc
          have e : (((μ.period.toNat + t.toNat : ℕ)) : ℤ) = μ.period + t := by push_cast; omega
          rw [e, show ((t.toNat : ℕ) : ℤ) = t by omega, hAt ht] at hc
          rw [hc]; rfl
    · rw [ite_eq_right (fun ⟨he, _⟩ => hk (by
        rw [he, add_comm, Int.add_emod_right]; exact Int.emod_eq_of_lt (by omega) (by omega)))]
      exact hnat.2 hk

end SkewRibbonRecognition
