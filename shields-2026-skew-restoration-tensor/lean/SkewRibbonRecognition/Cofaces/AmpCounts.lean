-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/AmpCounts.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/AmpCounts.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/AmpCounts.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.AmpFixedAbs
import SkewRibbonRecognition.Cofaces.NativeResponse

/-!
# The second block of the extended system of the amplified chart is interlaced

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy` (the `D₂` solve):
the system for the dense chart of `Z` through degree `2r + v` has rows
`fixedRowsA μ s ⊔ (2r + B)` and unknown columns `fixedColsA μ t ⊔ (2r + C)` with
`B = X_J ∩ [1, v]` and `C = (Y_J ∩ [0, v]) \ {t}`.  The window `(B, C)` has `|C| = |B|` and
`#{C ≥ θ} ≤ #{B ≥ θ}` for every `θ`, from the heights `h_J(v) = 1` and `h_J ≥ 1`.

* `ampBp`, `ampCp`: the two window sets.
* `amp_window_counts`: the count and the interlacing.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- The row window `B = X_J ∩ [1, v]`. -/
noncomputable def ampBp (μ : MarkedInner) : Finset ℤ :=
  (betaX μ.E).filter fun x => x ≤ (μ.width : ℤ)

/-- The column window `C = (Y_J ∩ [0, v]) \ {t}`. -/
noncomputable def ampCp (μ : MarkedInner) (t : ℤ) : Finset ℤ :=
  ((betaY μ.E).filter fun x => x ≤ (μ.width : ℤ)).erase t

section Counts

variable {μ : MarkedInner} (hl : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) {s t : ℤ}
  (hph : μ.IsPhases s t)
include hl hW hca hph

theorem amp_window_counts :
    (ampCp μ t).card = (ampBp μ).card ∧ ∀ θ, cnt (ampCp μ t) θ ≤ cnt (ampBp μ) θ := by
  classical
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, hts, hv1, hvr, hsp, -, -, -, -, -, -, hYt, hYv, hh1, -, hhpos⟩ :=
    ordWords hl hW hca hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  set v : ℤ := (μ.width : ℤ)
  have hX : ∀ x, x ∈ betaX μ.E ↔ 1 ≤ x ∧ x ≤ (span μ.E : ℤ) ∧ Xw μ.E x = 1 :=
    mem_betaX_iff_Xw hJ
  have hY : ∀ y, y ∈ betaY μ.E ↔ 0 ≤ y ∧ y < (span μ.E : ℤ) ∧ Yw μ.E y = 1 :=
    mem_betaY_iff_Yw hJ
  have hN : (span μ.E : ℤ) = μ.period + v := hsp
  set Yv := (betaY μ.E).filter fun x => x ≤ v with hYvdef
  have htY : t ∈ Yv := by
    rw [hYvdef, Finset.mem_filter]
    exact ⟨(hY t).mpr ⟨ht0, by omega, hYt⟩, by omega⟩
  have hvY : ∀ x ∈ Yv, x < v := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    have := (hY x).mp h1
    rcases lt_or_eq_of_le h2 with h | h
    · exact h
    · rw [h] at this; omega
  have key : ∀ θ : ℤ, 0 ≤ θ → θ ≤ v + 1 →
      (cnt (ampBp μ) θ : ℤ) - cnt Yv θ = hwd μ.E (θ - 1) - 1 := fun θ h0 h1 => by
    have tc := tail_count hJ (r := v + 1) (θ := θ) h0 h1 (by omega)
    rw [show v + 1 - 1 = v by ring, hh1] at tc
    have e1 : ((betaX μ.E).filter (· < v + 1)).filter (fun x => θ ≤ x) =
        (ampBp μ).filter (fun x => θ ≤ x) := by
      ext x; simp only [ampBp, Finset.mem_filter]
      constructor <;> rintro ⟨⟨a, b⟩, c⟩ <;> exact ⟨⟨a, by omega⟩, c⟩
    have e2 : ((betaY μ.E).filter (· < v + 1)).filter (fun x => θ ≤ x) =
        Yv.filter (fun x => θ ≤ x) := by
      ext x; simp only [hYvdef, Finset.mem_filter]
      constructor <;> rintro ⟨⟨a, b⟩, c⟩ <;> exact ⟨⟨a, by omega⟩, c⟩
    rw [e1, e2] at tc
    unfold cnt
    exact tc
  have hcntC : ∀ θ, cnt (ampCp μ t) θ + (if θ ≤ t then 1 else 0) = cnt Yv θ := fun θ => by
    unfold cnt ampCp
    rw [Finset.filter_erase]
    by_cases h : θ ≤ t
    · rw [if_pos h]
      exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨htY, h⟩)
    · rw [if_neg h, Finset.erase_eq_of_notMem (fun hh => h (Finset.mem_filter.mp hh).2)]
      rfl
  have hk0 := key 0 le_rfl (by omega)
  have hw0 : hwd μ.E (0 - 1) = 0 := by
    unfold hwd; simp
  rw [hw0] at hk0
  have hall : ∀ (S : Finset ℤ), (∀ x ∈ S, 0 ≤ x) → cnt S 0 = S.card := fun S hS => by
    unfold cnt; congr 1; exact Finset.filter_true_of_mem hS
  have hB0 : ∀ x ∈ ampBp μ, 0 ≤ x := fun x hx => by
    have := (hX x).mp (Finset.mem_filter.mp hx).1; omega
  have hY0 : ∀ x ∈ Yv, 0 ≤ x := fun x hx => by
    have := (hY x).mp (Finset.mem_filter.mp hx).1; omega
  have hcard : (ampCp μ t).card = (ampBp μ).card := by
    have h1 := hcntC 0
    have hC0 : ∀ x ∈ ampCp μ t, 0 ≤ x := fun x hx => hY0 x (Finset.mem_of_mem_erase hx)
    rw [if_pos ht0, hall _ hY0, hall _ hC0] at h1
    rw [hall _ hB0, hall _ hY0] at hk0
    omega
  refine ⟨hcard, fun θ => ?_⟩
  by_cases hθ0 : θ ≤ 0
  · have eC : cnt (ampCp μ t) θ = (ampCp μ t).card := by
      unfold cnt; congr 1; exact Finset.filter_true_of_mem fun x hx => by
        have := hY0 x (Finset.mem_of_mem_erase hx); omega
    have eB : cnt (ampBp μ) θ = (ampBp μ).card := by
      unfold cnt; congr 1; exact Finset.filter_true_of_mem fun x hx => by
        have := hB0 x hx; omega
    rw [eC, eB, hcard]
  · by_cases hθv : θ ≤ v + 1
    · have hk := key θ (by omega) hθv
      have hpos := hhpos (θ - 1) (by omega) (by omega)
      have := hcntC θ
      split_ifs at this <;> omega
    · have : cnt (ampCp μ t) θ = 0 := by
        unfold cnt; rw [Finset.card_eq_zero]
        exact Finset.filter_false_of_mem fun x hx => by
          have := hvY x (Finset.mem_of_mem_erase hx); omega
      rw [this]; exact Nat.zero_le _

end Counts

end SkewRibbonRecognition
