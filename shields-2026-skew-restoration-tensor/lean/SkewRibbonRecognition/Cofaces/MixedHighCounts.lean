-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedHighCounts.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedHighCounts.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedHighCounts.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedLowCounts

/-!
# The high sub-system of the wave-free mixed chart is square and interlaced

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:zero-matrix`): the rows `X_J ∩ [r, N_J]` and the
columns `((Y_J ∖ t) ∩ [r, N_J)) ∪ {r + s}` have equal cardinalities and interlace; so do the rows
`X_J ∩ [r, N_J)` and the columns `(Y_J ∖ t) ∩ [r, N_J)` obtained by deleting the top row and the
returned column.

* `mixHighRows`, `mixHighCols`, `mixHighCols'`.
* `high_counts`, `high_minor_counts`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

/-- The high rows `X_J ∩ [r, N_J]`. -/
noncomputable def mixHighRows (μ : MarkedInner) : Finset ℤ :=
  (betaX μ.E).filter fun x => μ.period ≤ x

/-- The high columns `(Y_J ∖ t) ∩ [r, N_J)` without the returned column. -/
noncomputable def mixHighCols' (μ : MarkedInner) (t : ℤ) : Finset ℤ :=
  ((betaY μ.E).erase t).filter fun y => μ.period ≤ y

/-- The high columns together with the returned column `r + s`. -/
noncomputable def mixHighCols (μ : MarkedInner) (s t : ℤ) : Finset ℤ :=
  insert (μ.period + s) (mixHighCols' μ t)

section Counts

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℤ} (hph : μ.HasPhases s t)
include hl hc hph

/-- The threshold counts of `X_J` and `Y_J` differ by the height. -/
theorem mix_threshold {θ : ℤ} (h0 : 0 ≤ θ) (hN : θ ≤ (span μ.E : ℤ)) :
    (((betaX μ.E).filter (θ ≤ ·)).card : ℤ) = ((betaY μ.E).filter (θ ≤ ·)).card +
      hwd μ.E (θ - 1) := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hX : ∀ x, x ∈ betaX μ.E ↔ 1 ≤ x ∧ x ≤ (span μ.E : ℤ) ∧ Xw μ.E x = 1 :=
    mem_betaX_iff_Xw hJ
  have hY : ∀ y, y ∈ betaY μ.E ↔ 0 ≤ y ∧ y < (span μ.E : ℤ) ∧ Yw μ.E y = 1 :=
    mem_betaY_iff_Yw hJ
  set N : ℤ := (span μ.E : ℤ)
  have hk := tail_count hJ (r := N) (θ := θ) h0 hN le_rfl
  have hN1 : hwd μ.E (N - 1) = 1 := by
    have := (mixed_heights hl).2.2
    rwa [show μ.period + μ.width - 1 = N - 1 by omega] at this
  rw [hN1] at hk
  have e1 : (betaX μ.E).filter (θ ≤ ·) =
      insert N (((betaX μ.E).filter (· < N)).filter (θ ≤ ·)) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      have := (hX x).mp h1
      rcases (show x = N ∨ x < N by omega) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨⟨h1, h⟩, h2⟩
    · rintro (rfl | ⟨⟨h1, -⟩, h2⟩)
      · exact ⟨(hX N).mpr ⟨by omega, le_rfl, Xw_span (by omega)⟩, hN⟩
      · exact ⟨h1, h2⟩
  have e2 : ((betaY μ.E).filter (· < N)).filter (θ ≤ ·) = (betaY μ.E).filter (θ ≤ ·) := by
    ext y; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, ((hY y).1 h1).2.1⟩, h2⟩
  have hNn : N ∉ ((betaX μ.E).filter (· < N)).filter (θ ≤ ·) := by
    simp only [Finset.mem_filter]; omega
  rw [e1, Finset.card_insert_of_notMem hNn]
  rw [e2] at hk
  push_cast
  omega

/-- The three high counts at a threshold `θ ≥ r`, against `Y_J`. -/
theorem high_filter_counts {θ : ℤ} (hθ : μ.period ≤ θ) :
    ((mixHighRows μ).filter (θ ≤ ·)).card = ((betaX μ.E).filter (θ ≤ ·)).card ∧
    ((mixHighCols' μ t).filter (θ ≤ ·)).card = ((betaY μ.E).filter (θ ≤ ·)).card ∧
    (((mixHighCols μ s t).filter (θ ≤ ·)).card : ℤ) =
      ((betaY μ.E).filter (θ ≤ ·)).card + if θ ≤ μ.period + s then 1 else 0 := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨-, hYt, hYrs, -⟩ := mixed_slots hl hc hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hY : ∀ y, y ∈ betaY μ.E ↔ 0 ≤ y ∧ y < (span μ.E : ℤ) ∧ Yw μ.E y = 1 :=
    mem_betaY_iff_Yw hJ
  have hnY : μ.period + s ∉ betaY μ.E := fun h => by
    have := ((hY _).1 h).2.2; omega
  have e1 : (mixHighRows μ).filter (θ ≤ ·) = (betaX μ.E).filter (θ ≤ ·) := by
    ext x; simp only [mixHighRows, Finset.mem_filter]; constructor
    · rintro ⟨⟨h, -⟩, h2⟩; exact ⟨h, h2⟩
    · rintro ⟨h, h2⟩; exact ⟨⟨h, by omega⟩, h2⟩
  have e2 : (mixHighCols' μ t).filter (θ ≤ ·) = (betaY μ.E).filter (θ ≤ ·) := by
    ext y; simp only [mixHighCols', Finset.mem_filter, Finset.mem_erase]; constructor
    · rintro ⟨⟨⟨-, h⟩, -⟩, h2⟩; exact ⟨h, h2⟩
    · rintro ⟨h, h2⟩; exact ⟨⟨⟨by omega, h⟩, by omega⟩, h2⟩
  refine ⟨by rw [e1], by rw [e2], ?_⟩
  unfold mixHighCols
  rw [Finset.filter_insert]
  split_ifs with h
  · have hnot : μ.period + s ∉ (mixHighCols' μ t).filter (θ ≤ ·) := fun hm => by
      have h1 := (Finset.mem_filter.1 hm).1
      simp only [mixHighCols', Finset.mem_filter, Finset.mem_erase] at h1
      exact hnY h1.1.2
    rw [Finset.card_insert_of_notMem hnot, e2]
    push_cast; ring
  · rw [e2]; simp

/-- **The high sub-system is square and interlaced.** -/
theorem high_counts :
    (mixHighCols μ s t).card = (mixHighRows μ).card ∧
      ∀ θ, ((mixHighCols μ s t).filter (θ ≤ ·)).card ≤
        ((mixHighRows μ).filter (θ ≤ ·)).card := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨hpos, hr, -⟩ := native_heights hl hc hph
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hY : ∀ y, y ∈ betaY μ.E ↔ 0 ≤ y ∧ y < (span μ.E : ℤ) ∧ Yw μ.E y = 1 :=
    mem_betaY_iff_Yw hJ
  have hX : ∀ x, x ∈ betaX μ.E ↔ 1 ≤ x ∧ x ≤ (span μ.E : ℤ) ∧ Xw μ.E x = 1 :=
    mem_betaX_iff_Xw hJ
  have hallR : ∀ θ, θ ≤ μ.period → ((mixHighRows μ).filter (θ ≤ ·)) = mixHighRows μ := fun θ h =>
    Finset.filter_true_of_mem fun x hx => by
      have := (Finset.mem_filter.1 hx).2; omega
  have hallC : ∀ θ, θ ≤ μ.period → ((mixHighCols μ s t).filter (θ ≤ ·)) = mixHighCols μ s t :=
    fun θ h => Finset.filter_true_of_mem fun y hy => by
      unfold mixHighCols at hy
      rcases Finset.mem_insert.1 hy with rfl | hy'
      · omega
      · have := (Finset.mem_filter.1 hy').2; omega
  have hcardr := high_filter_counts hl hc hph (θ := μ.period) le_rfl
  have hthr := mix_threshold hl hc hph (θ := μ.period) (by omega) (by omega)
  have hrr : hwd μ.E (μ.period - 1) = 1 := hr
  have heq : (mixHighCols μ s t).card = (mixHighRows μ).card := by
    have a := hallR μ.period le_rfl
    have b := hallC μ.period le_rfl
    have c1 := hcardr.1
    have c3 := hcardr.2.2
    rw [b] at c3; rw [a] at c1
    rw [if_pos (by omega)] at c3
    omega
  refine ⟨heq, fun θ => ?_⟩
  by_cases hθ : θ ≤ μ.period
  · rw [hallR θ hθ, hallC θ hθ, heq]
  · push Not at hθ
    have f := high_filter_counts hl hc hph (θ := θ) hθ.le
    by_cases hN : θ ≤ (span μ.E : ℤ)
    · have t1 := mix_threshold hl hc hph (θ := θ) (by omega) hN
      have t2 := hpos (θ - 1) (by omega) (by omega)
      have : (((mixHighCols μ s t).filter (θ ≤ ·)).card : ℤ) ≤
          (((mixHighRows μ).filter (θ ≤ ·)).card : ℤ) := by
        rw [f.2.2, f.1]
        split_ifs <;> omega
      exact_mod_cast this
    · push Not at hN
      have : ((betaY μ.E).filter (θ ≤ ·)) = ∅ :=
        Finset.filter_false_of_mem fun y hy => by
          have h1 := ((hY y).1 hy).2.1
          omega
      have h3 := f.2.2
      rw [this] at h3
      simp only [Finset.card_empty, Nat.cast_zero, zero_add] at h3
      rw [if_neg (by omega)] at h3
      have : ((mixHighCols μ s t).filter (θ ≤ ·)).card = 0 := by exact_mod_cast h3
      omega

/-- **The high minor is square and interlaced**: the top row `N_J` and the returned column
`r + s` deleted. -/
theorem high_minor_counts :
    (mixHighCols' μ t).card = ((mixHighRows μ).erase (span μ.E : ℤ)).card ∧
      ∀ θ, ((mixHighCols' μ t).filter (θ ≤ ·)).card ≤
        (((mixHighRows μ).erase (span μ.E : ℤ)).filter (θ ≤ ·)).card := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨hpos, hr, -⟩ := native_heights hl hc hph
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hY : ∀ y, y ∈ betaY μ.E ↔ 0 ≤ y ∧ y < (span μ.E : ℤ) ∧ Yw μ.E y = 1 :=
    mem_betaY_iff_Yw hJ
  have hX : ∀ x, x ∈ betaX μ.E ↔ 1 ≤ x ∧ x ≤ (span μ.E : ℤ) ∧ Xw μ.E x = 1 :=
    mem_betaX_iff_Xw hJ
  have hNmem : (span μ.E : ℤ) ∈ mixHighRows μ :=
    Finset.mem_filter.2 ⟨(hX _).2 ⟨by omega, le_rfl, Xw_span (by omega)⟩, by omega⟩
  have hER : ∀ θ, (((mixHighRows μ).erase (span μ.E : ℤ)).filter (θ ≤ ·)).card =
      ((mixHighRows μ).filter (θ ≤ ·)).card - if θ ≤ (span μ.E : ℤ) then 1 else 0 := by
    intro θ
    rw [Finset.filter_erase]
    by_cases h : θ ≤ (span μ.E : ℤ)
    · rw [if_pos h, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hNmem, h⟩)]
    · rw [if_neg h, Finset.erase_eq_of_notMem (fun hm => h (Finset.mem_filter.1 hm).2)]
      simp
  have hallR : ∀ θ, θ ≤ μ.period → (((mixHighRows μ).erase (span μ.E : ℤ)).filter (θ ≤ ·)) =
      (mixHighRows μ).erase (span μ.E : ℤ) := fun θ h =>
    Finset.filter_true_of_mem fun x hx => by
      have := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hx)).2; omega
  have hallC : ∀ θ, θ ≤ μ.period → ((mixHighCols' μ t).filter (θ ≤ ·)) = mixHighCols' μ t :=
    fun θ h => Finset.filter_true_of_mem fun y hy => by
      have := (Finset.mem_filter.1 hy).2; omega
  have hfr := high_filter_counts hl hc hph (θ := μ.period) le_rfl
  have hthr := mix_threshold hl hc hph (θ := μ.period) (by omega) (by omega)
  have hrr : hwd μ.E (μ.period - 1) = 1 := hr
  have heq : (mixHighCols' μ t).card = ((mixHighRows μ).erase (span μ.E : ℤ)).card := by
    have e := hER μ.period
    rw [if_pos (by omega), hallR μ.period le_rfl] at e
    have h1 := hfr.1
    have h2 := hfr.2.1
    rw [hallC μ.period le_rfl] at h2
    have hc1 : 1 ≤ ((mixHighRows μ).filter (μ.period ≤ ·)).card :=
      Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨hNmem, by omega⟩⟩
    omega
  refine ⟨heq, fun θ => ?_⟩
  by_cases hθ : θ ≤ μ.period
  · rw [hallR θ hθ, hallC θ hθ, heq]
  · push Not at hθ
    have f := high_filter_counts hl hc hph (θ := θ) hθ.le
    by_cases hN : θ ≤ (span μ.E : ℤ)
    · have t1 := mix_threshold hl hc hph (θ := θ) (by omega) hN
      have t2 := hpos (θ - 1) (by omega) (by omega)
      have e := hER θ
      rw [if_pos hN] at e
      have hc1 : 1 ≤ ((mixHighRows μ).filter (θ ≤ ·)).card :=
        Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨hNmem, hN⟩⟩
      have : (((mixHighCols' μ t).filter (θ ≤ ·)).card : ℤ) ≤
          ((((mixHighRows μ).erase (span μ.E : ℤ)).filter (θ ≤ ·)).card : ℤ) := by
        rw [f.2.1, e]
        have := f.1
        push_cast [Nat.cast_sub hc1]
        omega
      exact_mod_cast this
    · push Not at hN
      have : ((mixHighCols' μ t).filter (θ ≤ ·)) = ∅ :=
        Finset.filter_false_of_mem fun y hy => by
          have h1 := ((hY y).1 (Finset.mem_of_mem_erase (Finset.mem_filter.1 hy).1)).2.1
          omega
      rw [this]; simp

end Counts

end SkewRibbonRecognition
