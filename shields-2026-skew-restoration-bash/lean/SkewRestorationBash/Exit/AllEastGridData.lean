/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.BalancedBirthTarget
import SkewRestorationBash.ComposeWindowWords
import SkewRestorationBash.OrdinaryBalancedPrivateSource
import SkewRestorationBash.OrdinaryOneTailEntrance

/-!
# The grid data of a source-minimal chart

`BalancedGridData` for a source-minimal chart of case `a` with a connected mate: the span
`N + 1 = M p + w` with `2 ≤ M` and `w < p`, the grid cuts of the source, the mate and their
half-turns, the repetition of the closed words of the source and of its half-turn at the private
residues `w + 1, …, p - 1` of every block (the variable residues of the head are the two phases,
both at most `w`), and the repetition of the private windows of both readings of the source.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction

/-- **The grid data of a source-minimal chart.** -/
theorem balanced_grid_data_of_chart {χ : Chart} {H : Diagram} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hph : χ.ω.IsPhases s t)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1) :
    BalancedGridData χ.ω χ.D H hH hNH := by
  classical
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hpZ : ((χ.ω.period.toNat : ℕ) : ℤ) = χ.ω.period := hω.1.period_toNat_cast
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hpZ]
    exact_mod_cast hχ.1.two_le_period
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hwZ : χ.ω.widthZ = (χ.ω.width : ℤ) := rfl
  have hphR := hω.isPhases_rotate hph
  refine ⟨⟨hN, hwp, hM, hNF, cF, cFr, ?_, ?_, ?_⟩, cH, cHr⟩
  · intro j hj i hi
    have e : χ.ω.width + 1 + j * χ.ω.period.toNat + i =
        j * χ.ω.period.toNat + (χ.ω.width + 1 + i) := by ring
    have hr0 : 1 ≤ χ.ω.width + 1 + i := by omega
    have hrp : χ.ω.width + 1 + i < χ.ω.period.toNat := by omega
    have h := compose_head_words_eq_cap hω hp2 hph hD (k := j) (r := χ.ω.width + 1 + i) hj hr0 hrp
    have hB : ((χ.ω.width + 1 + i : ℕ) : ℤ) ∉ holesB χ.ω.case s t := by
      rw [hHH]
      simp only [holesB, Finset.mem_singleton]
      have := hph.2.1
      push_cast
      omega
    have hA : ((χ.ω.width + 1 + i : ℕ) : ℤ) ∉ holesA χ.ω.case s t := by
      rw [hHH]
      simp only [holesA, Finset.mem_singleton]
      have := hph.2.2.2.1
      push_cast
      omega
    rw [e]
    exact ⟨h.1 hB, h.2 hA⟩
  · intro j hj i hi
    have e : χ.ω.width + 1 + j * χ.ω.period.toNat + i =
        j * χ.ω.period.toNat + (χ.ω.width + 1 + i) := by ring
    have hr0 : 1 ≤ χ.ω.width + 1 + i := by omega
    have hrp : χ.ω.width + 1 + i < χ.ω.period.toNat := by omega
    have hjR : j < span (rotate χ.D) := by rwa [span_rotate]
    have hcase : χ.ω.rotate.case = .a := by
      simp [MarkedInner.rotate_case, AttachCase.rotate, hHH]
    have hpR : ((χ.ω.rotate.period.toNat : ℕ) : ℤ) = χ.ω.rotate.period :=
      hω.rotate.1.period_toNat_cast
    have h := compose_head_words_eq_cap hω.rotate (by rwa [MarkedInner.period_rotate]) hphR
      (isConnectedSkew_rotate hD) (k := j) (r := χ.ω.width + 1 + i) hjR hr0
      (by rw [MarkedInner.period_rotate]; exact hrp)
    have hB : ((χ.ω.width + 1 + i : ℕ) : ℤ) ∉ holesB χ.ω.rotate.case (χ.ω.widthZ - t)
        (χ.ω.widthZ - s) := by
      rw [hcase]
      simp only [holesB, Finset.mem_singleton]
      have := hph.2.2.2.1
      have := hph.2.2.1
      push_cast
      omega
    have hA : ((χ.ω.width + 1 + i : ℕ) : ℤ) ∉ holesA χ.ω.rotate.case (χ.ω.widthZ - t)
        (χ.ω.widthZ - s) := by
      rw [hcase]
      simp only [holesA, Finset.mem_singleton]
      have := hph.2.1
      have := hph.1
      push_cast
      omega
    rw [MarkedInner.rotate_compose hD.2.1 χ.ω, MarkedInner.period_rotate] at h
    rw [e]
    exact ⟨h.1 hB, h.2 hA⟩
  · intro hF σ j hj
    exact ordinary_balanced_source_private_windows hω hp2 hph hD hNF hN cF cFr σ j hj

end SkewRestorationBash
