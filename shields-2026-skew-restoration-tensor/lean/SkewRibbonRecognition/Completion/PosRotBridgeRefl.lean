-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosRotBridgeRefl.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosRotBridgeRefl.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosRotBridgeRefl.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosRotBridgeZ
import SkewRibbonRecognition.Completion.PosPhaseSum
import SkewRibbonRecognition.Completion.PosExtract

/-!
# The reflection of the chart cuts

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width": for a self-reflecting finer the cuts satisfy `B₀ = v - C₀ (mod r)`: every row
`b ∈ B₀` has a partner `c ∈ C₀` with `r ∣ b + c - v` (`pos_hBC`), and conversely (`pos_hCB`).  The
first is `pos_row_to_col` with the phase `s` excluded; the second follows because `b ↦ c` is an
injection of `B₀` into `C₀` between sets of equal size.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison Finset

section Refl

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty)

include hl hc hph hW

theorem pos_hBC {u : ℤ × ℤ} (ht : μ.E = translate u (rotate μ.E)) :
    ∀ b ∈ posB0 μ, ∃ c ∈ posC0 μ t, (μ.period.toNat : ℤ) ∣ (b : ℤ) + c - μ.width := by
  intro b hb
  obtain ⟨hr, hsp⟩ := period_span hl
  have hrn : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  have hst := pos_s_add_t hl hc hph hW ht
  obtain ⟨c, hcN, hdv⟩ := pos_row_to_col hl hc hph hW ht (posB0_sub_native hl hc hph hW hb)
  rcases native_col_cases hl hc hph hW hcN with hct | hcC
  · exfalso
    obtain ⟨hbp, -, -⟩ := posB0_facts hl hc hph hW
    have hb' := hbp b hb
    obtain ⟨m, hm⟩ := hdv
    have hct' : (c : ℤ) = t := by omega
    have hd' := hbp b hb
    have hv := (ordinaryNativeData hl hc hph hW).hv
    have : (b : ℤ) = s := by
      refine int_eq_of_dvd_sub (r := μ.period.toNat) (by omega) (by positivity)
        (by exact_mod_cast hd'.2) (by omega) (by omega) ⟨m, ?_⟩
      rw [hrn]; omega
    have h' : b = s.toNat := by omega
    exact pos_s_not_B0 hl hc hph hW (h' ▸ hb)
  · exact ⟨c, hcC, by rw [hrn]; exact hdv⟩

theorem pos_hCB {u : ℤ × ℤ} (ht : μ.E = translate u (rotate μ.E)) :
    ∀ c ∈ posC0 μ t, ∃ b ∈ posB0 μ, (μ.period.toNat : ℤ) ∣ (b : ℤ) + c - μ.width := by
  classical
  obtain ⟨hbp, hcp, hcard⟩ := posB0_facts hl hc hph hW
  have hr : 0 < μ.period.toNat := by
    have := (period_span hl).1; omega
  choose! f hfC hfd using pos_hBC hl hc hph hW ht
  have hinj : Set.InjOn f (posB0 μ : Set ℕ) := by
    intro b1 h1 b2 h2 heq
    have d1 := hfd b1 h1
    have d2 := hfd b2 h2
    rw [heq] at d1
    have hb1 := hbp b1 h1
    have hb2 := hbp b2 h2
    obtain ⟨m1, e1⟩ := d1
    obtain ⟨m2, e2⟩ := d2
    have hr' : (0 : ℤ) < μ.period.toNat := by exact_mod_cast hr
    have : (b1 : ℤ) - b2 = μ.period.toNat * (m1 - m2) := by linarith
    have hb1' : (b1 : ℤ) < μ.period.toNat := by exact_mod_cast hb1.2
    have hb2' : (b2 : ℤ) < μ.period.toNat := by exact_mod_cast hb2.2
    have hb1'' : (0 : ℤ) < b1 := by exact_mod_cast hb1.1
    have hb2'' : (0 : ℤ) < b2 := by exact_mod_cast hb2.1
    have : m1 = m2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
    have : (b1 : ℤ) = b2 := by subst this; linarith
    exact_mod_cast this
  have hsurj := Finset.surj_on_of_inj_on_of_card_le (fun b _ => f b) (fun b hb => hfC b hb)
    (fun b1 b2 h1 h2 h => hinj h1 h2 h) (by rw [hcard])
  intro c hc'
  obtain ⟨b, hb, hfb⟩ := hsurj c hc'
  exact ⟨b, hb, by rw [hfb]; exact hfd b hb⟩

end Refl

end SkewRibbonRecognition
