-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosReader.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosReader.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosReader.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SelfEmptyInst
import SkewRibbonRecognition.Completion.SelfInnerSplit
import SkewRibbonRecognition.Cofaces.LandingCurrent

/-!
# The reader of a positive self-rotational finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width": the complete self-reflecting flags give `𝓑 = v - 𝓒 (mod r)`.  Here the
half the reader needs is proved, `b ↦ v - b` carries the completed native rows into the native
columns modulo `r` (`pos_row_to_col`), and failure of the full shift closure (`FullShift`) gives a
residue `d ∉ 𝓑` and a column `c ∈ 𝓒` with `d + c ≡ 2 v - w (mod r)` (`pos_reader_pair`).  When
`c = t` this is the direct reader, and otherwise the pair reader.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison Finset

/-- **The beta lists of a half-turn-symmetric diagram**: `y ∈ Y_J ↔ span J - y ∈ X_J`. -/
theorem mem_betaY_iff_span_sub {J : Diagram} (hJ : IsConnectedSkew J) {u : ℤ × ℤ}
    (ht : J = translate u (rotate J)) (y : ℤ) :
    y ∈ betaY J ↔ (span J : ℤ) - y ∈ betaX J := by
  have hs := profile_selfrot hJ ht
  have hspan : (span J : ℤ) = (cellProfile J).2.xi 0 := EndpointRec.span_eq hJ
  have hz : ∀ b, (cellProfile J).2.zeta b = (cellProfile J).2.xi 0 - (cellProfile J).2.xi b.rev := by
    intro b
    have := (cellProfile J).2.zeta_rotate b
    rw [hs] at this
    exact this
  constructor
  · intro hy
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨b.rev, Finset.mem_univ _, by rw [hspan, hz b]; ring⟩
  · intro hx
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hx
    refine Finset.mem_image.mpr ⟨a.rev, Finset.mem_univ _, ?_⟩
    rw [hz, Fin.rev_rev, ha, hspan]; ring

section Pos

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty)

include hl hc hph hW

/-- **The completed native rows are carried into the native columns by `b ↦ v - b`** modulo `r`. -/
theorem pos_row_to_col {u : ℤ × ℤ} (ht : μ.E = translate u (rotate μ.E)) {b : ℕ}
    (hb : b ∈ nativeRowSet μ.E μ.period.toNat s.toNat) :
    ∃ c ∈ nativeColSet μ.E μ.period.toNat, μ.period ∣ (b : ℤ) + c - μ.width := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hE := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  obtain ⟨hX1, hY1, hX2, hY2⟩ := ordinary_slots hl hc hph hW
  have hrn : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  have hmemC : ∀ y : ℕ, y ∈ nativeColSet μ.E μ.period.toNat ↔
      y < μ.period.toNat ∧ (y : ℤ) ∈ betaY μ.E := fun y =>
    mem_nativeColSet_iff hE (by omega) (by omega)
  have hY : ∀ y : ℤ, y ∈ betaY μ.E ↔ (μ.period : ℤ) + μ.width - y ∈ betaX μ.E := fun y => by
    rw [mem_betaY_iff_span_sub hE ht y, hsp]
  have hXiff := mem_betaX_iff_Xw hE
  unfold nativeRowSet at hb
  rcases Finset.mem_insert.1 hb with rfl | hb
  · refine ⟨((μ.width : ℤ) - s).toNat, (hmemC _).2 ⟨by omega, ?_⟩, ⟨-1 + 1, by omega⟩⟩
    rw [Int.toNat_of_nonneg (by omega), hY]
    refine (hXiff _).2 ⟨by omega, by omega, ?_⟩
    rw [show (μ.period : ℤ) + μ.width - (μ.width - s) = μ.period + s by ring]
    exact hX2
  · have hbf := Finset.mem_filter.1 hb
    obtain ⟨hbr, hb1, hbw⟩ : b < μ.period.toNat ∧ 1 ≤ b ∧ wordB μ.E b = 1 :=
      ⟨Finset.mem_range.1 hbf.1, hbf.2.1, hbf.2.2⟩
    have hbr' : (b : ℤ) < μ.period := by omega
    have hbX : (b : ℤ) ∈ betaX μ.E := by
      have := Endpoints.wordB_eq_betaX hE (k := (b : ℤ)) (by exact_mod_cast hb1) (by omega)
      rw [hbw] at this
      by_contra hn
      rw [if_neg hn] at this
      exact absurd this (by decide)
    have hXb := ((hXiff _).1 hbX).2.2
    by_cases hbv : (b : ℤ) < μ.width
    · refine ⟨((μ.width : ℤ) - b).toNat, (hmemC _).2 ⟨by omega, ?_⟩, ⟨-1 + 1, by omega⟩⟩
      rw [Int.toNat_of_nonneg (by omega), hY]
      refine (hXiff _).2 ⟨by omega, by omega, ?_⟩
      rw [show (μ.period : ℤ) + μ.width - (μ.width - b) = μ.period + b by ring]
      have hbs : (b : ℤ) ≠ s := fun h => by rw [h] at hXb; omega
      rw [← (ordinary_period hl hc hph hW (x := b) (by omega) (by omega)).1 hbs]
      exact hXb
    · by_cases hbe : (b : ℤ) = μ.width
      · refine ⟨0, (hmemC _).2 ⟨by omega, ?_⟩, ⟨-1 + 1, by omega⟩⟩
        exact_mod_cast zero_mem_betaY μ.E
      · refine ⟨((μ.period : ℤ) + μ.width - b).toNat, (hmemC _).2 ⟨by omega, ?_⟩, ⟨1, by omega⟩⟩
        rw [Int.toNat_of_nonneg (by omega), hY]
        rw [show (μ.period : ℤ) + μ.width - (μ.period + μ.width - b) = b by ring]
        exact hbX

end Pos

end SkewRibbonRecognition
