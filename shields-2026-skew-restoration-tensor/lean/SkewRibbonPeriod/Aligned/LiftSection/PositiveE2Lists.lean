-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveE2Lists.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveE2Lists.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveE2Lists.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveLists

/-!
# The beta lists of a column probe at a positive ordinary-(a) mark

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:phi`): the beta lists of `A ∘_ω E` for an arbitrary
connected outer `A` of span `m` at a legal ordinary-(a) mark of positive width, with the variable
slots `i q + s`, `i q + t` reading the closed words of `A`, and the two-cell column
`Col_2 = AT(Row_2)`, whose slots `q + s`, `2 q + s` (upper) and `t`, `q + t` (lower) are the only
ones that differ from the row probe `Row_2 ∘_ω E`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- The vertical two-cell outer, the antitranspose of the horizontal one. -/
def colTwo : Diagram := antitranspose (rowCells 0 ((2 : ℕ) : ℤ))

theorem isConnectedSkew_colTwo : IsConnectedSkew colTwo :=
  isConnectedSkew_antitranspose (isConnectedSkew_rowCells (by norm_num : (0 : ℤ) < ((2 : ℕ) : ℤ)))

theorem span_colTwo : span colTwo = 2 := by
  unfold colTwo
  rw [span_antitranspose]
  have := span_row (j := 2)
  exact_mod_cast this

theorem Xw_colTwo {i : ℤ} (h0 : 0 ≤ i) (h1 : i ≤ 2) : Xw colTwo i = if i = 0 then 0 else 1 := by
  unfold colTwo
  have hc := isConnectedSkew_rowCells (by norm_num : (0 : ℤ) < ((2 : ℕ) : ℤ))
  rw [Xw_antitranspose hc h0 (by have := span_row (j := 2); omega),
    Yw_row (by norm_num) h0 (by exact_mod_cast h1)]
  by_cases hi : i = 0
  · simp [hi]
  · simp [hi]

theorem Yw_colTwo {i : ℤ} (h0 : 0 ≤ i) (h1 : i ≤ 2) : Yw colTwo i = if i = 2 then 0 else 1 := by
  unfold colTwo
  have hc := isConnectedSkew_rowCells (by norm_num : (0 : ℤ) < ((2 : ℕ) : ℤ))
  rw [Yw_antitranspose hc h0 (by have := span_row (j := 2); omega),
    Xw_row (by norm_num) h0 (by exact_mod_cast h1)]
  by_cases hi : i = 2
  · simp [hi]
  · simp [hi]

section Words

variable {ω : MarkedInner} {A : Diagram}

/-- **The words of a positive ordinary-(a) probe with a general outer.** -/
theorem positive_words_outer (h : ω.IsLegalNonempty) (hca : ω.case = .a) {s t : ℤ}
    (hph : ω.IsPhases s t) (hA : IsConnectedSkew A) {m : ℕ} (hsA : (span A : ℤ) = m) :
    (span (ω.compose A) : ℤ) = m * ω.period + ω.widthZ ∧
    (∀ i : ℤ, 0 ≤ i → i ≤ m →
      Xw (ω.compose A) (i * ω.period + s) = Xw A i ∧
      Yw (ω.compose A) (i * ω.period + t) = Yw A i) ∧
    (∀ k : ℤ, 0 ≤ k → k ≤ span (ω.compose A) → k % ω.period ≠ s →
      Xw (ω.compose A) k = Xw ω.E (natPos ω.period m k)) ∧
    (∀ k : ℤ, 0 ≤ k → k ≤ span (ω.compose A) → k % ω.period ≠ t →
      Yw (ω.compose A) k = Yw ω.E (natPos ω.period m k)) := by
  have hq := h.width_lt_period
  have hw := h.width_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [span_compose_Z h.1 hA, hsA]
  · intro i hi0 hij
    have hp := h.1.compose_ports (s := s) (t := t) (Or.inr ⟨h.2, hph⟩) hA i hi0 (by omega)
    simp only [hca, portDecode, Prod.mk.injEq] at hp
    exact hp
  · intro k hk0 hkN hks
    have := (h.1.compose_native (s := s) (t := t) (Or.inr ⟨h.2, hph⟩) (by omega) hA k hk0
      hkN).1
    have hm : span A = m := by exact_mod_cast hsA
    rw [hm] at this
    exact this (by simpa [hca, holesB] using hks)
  · intro k hk0 hkN hkt
    have := (h.1.compose_native (s := s) (t := t) (Or.inr ⟨h.2, hph⟩) (by omega) hA k hk0
      hkN).2
    have hm : span A = m := by exact_mod_cast hsA
    rw [hm] at this
    exact this (by simpa [hca, holesA] using hkt)


/-- **The list `ξ` of a positive ordinary-(a) row probe.** -/
theorem positive_betaX_outer (h : ω.IsLegalNonempty) (hca : ω.case = .a) {s t : ℤ}
    (hph : ω.IsPhases s t) (hA : IsConnectedSkew A) {j : ℕ}
    (hsA : (span A : ℤ) = j) (hj : 1 ≤ j) (x : ℤ) :
    x ∈ betaX (ω.compose A) ↔
      (∃ i : ℤ, 0 ≤ i ∧ i ≤ j ∧ Xw A i = 1 ∧ x = i * ω.period + s) ∨
      ∃ (k : ℕ) (y : ℤ), k < j ∧ y ∈ betaX ω.E ∧ y % ω.period ≠ s ∧
        (y ≤ ω.period ∨ k = j - 1) ∧ x = y + k * ω.period := by
  have hC := h.1.isConnectedSkew_compose hA
  have hE := h.1.1.1
  have hq := h.width_lt_period
  have hw := h.width_pos
  have hwz : ω.widthZ = (ω.width : ℤ) := rfl
  have hspE := h.1.1.span_eq
  obtain ⟨hs1, hs2, -, -, -, -⟩ := id hph
  obtain ⟨hN, hslot, hnX, -⟩ := positive_words_outer h hca hph hA hsA
  have hq0 : 0 < ω.period := by omega
  rw [mem_betaX_iff_Xw hC, hN]
  constructor
  · rintro ⟨hx1, hx2, hx3⟩
    by_cases hxs : x % ω.period = s
    · left
      have hdm := Int.mul_ediv_add_emod x ω.period
      set i := x / ω.period with hi
      have hx : x = i * ω.period + s := by rw [hxs] at hdm; linarith
      have hi0 : 0 ≤ i := by
        by_contra hneg
        have : i * ω.period ≤ -ω.period := by nlinarith
        linarith
      have hij : i ≤ j := by
        by_contra hneg
        have : (j + 1 : ℤ) * ω.period ≤ i * ω.period := by nlinarith
        nlinarith
      have := (hslot i hi0 hij).1
      rw [← hx, hx3] at this
      exact ⟨i, hi0, hij, this.symm, hx⟩
    · right
      have hxN : 0 ≤ x := by omega
      have hxp := hnX x hxN (by rw [hN]; exact hx2) hxs
      obtain ⟨k, hk, hz1, hz2, -, hc, hxe⟩ := natPos_decomp (q := ω.period) (w := ω.widthZ)
        (x := x) (j := j) hq0 (by omega) hj hx1 hx2
      refine ⟨k, natPos ω.period j x, hk, ?_, ?_, hc, hxe⟩
      · rw [mem_betaX_iff_Xw hE]
        exact ⟨hz1, by omega, by rw [← hxp]; exact hx3⟩
      · intro hm
        apply hxs
        rw [hxe, ← hm]
        simp [Int.add_mul_emod_self_right]
  · rintro (⟨i, hi0, hij, hXi, rfl⟩ | ⟨k, y, hk, hy, hys, hc, rfl⟩)
    · have hsl := (hslot i hi0 hij).1
      have hmq := mul_le_mul_of_nonneg_right hij hq0.le
      have hiq := mul_nonneg hi0 hq0.le
      refine ⟨by omega, by omega, ?_⟩
      rw [hsl]; exact hXi
    · obtain ⟨hy1, hy2, hy3⟩ := (mem_betaX_iff_Xw hE y).1 hy
      have hkz : (k : ℤ) + 1 ≤ j := by exact_mod_cast hk
      have hk0 : (0 : ℤ) ≤ k := by positivity
      have hxm : (y + k * ω.period) % ω.period ≠ s := by
        simpa [Int.add_mul_emod_self_right] using hys
      have hkq : 0 ≤ (k : ℤ) * ω.period := by positivity
      have hxr : y + k * ω.period ≤ j * ω.period + ω.widthZ := by
        rcases hc with hc | hc
        · nlinarith
        · have : (k : ℤ) = j - 1 := by
            rw [hc]; push_cast [Nat.cast_sub hj]; ring
          rw [this]; nlinarith
      refine ⟨by omega, hxr, ?_⟩
      rw [hnX _ (by omega) (by rw [hN]; exact hxr) hxm,
        natPos_of (w := ω.widthZ) hq0 hq hy1 (by omega) hk hc]
      exact hy3

/-- **The list `ζ` of a positive ordinary-(a) row probe.** -/
theorem positive_betaY_outer (h : ω.IsLegalNonempty) (hca : ω.case = .a) {s t : ℤ}
    (hph : ω.IsPhases s t) (hA : IsConnectedSkew A) {j : ℕ}
    (hsA : (span A : ℤ) = j) (hj : 1 ≤ j) (y : ℤ) :
    y ∈ betaY (ω.compose A) ↔
      (∃ i : ℤ, 0 ≤ i ∧ i ≤ j ∧ Yw A i = 1 ∧ y = i * ω.period + t) ∨
      ∃ (k : ℕ) (z : ℤ), k < j ∧ z ∈ betaY ω.E ∧ z % ω.period ≠ t ∧
        ((z = 0 ∧ k = 0) ∨ (1 ≤ z ∧ z ≤ ω.period) ∨ (ω.period < z ∧ k = j - 1)) ∧
        y = z + k * ω.period := by
  have hC := h.1.isConnectedSkew_compose hA
  have hE := h.1.1.1
  have hq := h.width_lt_period
  have hw := h.width_pos
  have hwz : ω.widthZ = (ω.width : ℤ) := rfl
  have hspE := h.1.1.span_eq
  obtain ⟨-, -, ht1, ht2, -, -⟩ := id hph
  obtain ⟨hN, hslot, -, hnY⟩ := positive_words_outer h hca hph hA hsA
  have hq0 : 0 < ω.period := by omega
  rw [mem_betaY_iff_Yw hC, hN]
  constructor
  · rintro ⟨hy1, hy2, hy3⟩
    by_cases hyt : y % ω.period = t
    · left
      have hdm := Int.mul_ediv_add_emod y ω.period
      set i := y / ω.period with hi
      have hy : y = i * ω.period + t := by rw [hyt] at hdm; linarith
      have hi0 : 0 ≤ i := by
        by_contra hneg
        have : i * ω.period ≤ -ω.period := by nlinarith
        linarith
      have hij : i ≤ j := by
        by_contra hneg
        have : (j + 1 : ℤ) * ω.period ≤ i * ω.period := by nlinarith
        nlinarith
      have := (hslot i hi0 hij).2
      rw [← hy, hy3] at this
      exact ⟨i, hi0, hij, this.symm, hy⟩
    · right
      have hyp := hnY y hy1 (by rw [hN]; omega) hyt
      by_cases hy0 : y = 0
      · subst hy0
        have h0 : natPos ω.period j 0 = 0 := by unfold natPos; simp
        rw [h0] at hyp
        refine ⟨0, 0, hj, ?_, ?_, Or.inl ⟨rfl, rfl⟩, by simp⟩
        · rw [mem_betaY_iff_Yw hE]
          exact ⟨le_rfl, by omega, by rw [← hyp]; exact hy3⟩
        · simpa using hyt
      · obtain ⟨k, hk, hz1, hz2, hz3, hc, hxe⟩ := natPos_decomp (q := ω.period) (w := ω.widthZ)
          (x := y) (j := j) hq0 (by omega) hj (by omega) (by omega)
        have hz3' := hz3 hy2 (by omega)
        refine ⟨k, natPos ω.period j y, hk, ?_, ?_, ?_, hxe⟩
        · rw [mem_betaY_iff_Yw hE]
          exact ⟨by omega, by omega, by rw [← hyp]; exact hy3⟩
        · intro hm
          apply hyt
          rw [hxe, ← hm]
          simp [Int.add_mul_emod_self_right]
        · rcases hc with hc | hc
          · exact Or.inr (Or.inl ⟨hz1, hc⟩)
          · by_cases hzq : natPos ω.period j y ≤ ω.period
            · exact Or.inr (Or.inl ⟨hz1, hzq⟩)
            · exact Or.inr (Or.inr ⟨by omega, hc⟩)
  · rintro (⟨i, hi0, hij, hYi, rfl⟩ | ⟨k, z, hk, hz, hzt, hc, rfl⟩)
    · have hsl := (hslot i hi0 hij).2
      have hmq := mul_le_mul_of_nonneg_right hij hq0.le
      have hiq := mul_nonneg hi0 hq0.le
      refine ⟨by omega, by omega, ?_⟩
      rw [hsl]; exact hYi
    · obtain ⟨hz1, hz2, hz3⟩ := (mem_betaY_iff_Yw hE z).1 hz
      have hkz : (k : ℤ) + 1 ≤ j := by exact_mod_cast hk
      have hk0 : (0 : ℤ) ≤ k := by positivity
      have hym : (z + k * ω.period) % ω.period ≠ t := by
        simpa [Int.add_mul_emod_self_right] using hzt
      have hkq : 0 ≤ (k : ℤ) * ω.period := by positivity
      have hyr : z + k * ω.period < j * ω.period + ω.widthZ := by
        rcases hc with ⟨rfl, rfl⟩ | ⟨-, hc⟩ | ⟨-, hc⟩
        · simp; nlinarith
        · nlinarith
        · have : (k : ℤ) = j - 1 := by
            rw [hc]; push_cast [Nat.cast_sub hj]; ring
          rw [this]; nlinarith
      refine ⟨by omega, hyr, ?_⟩
      rw [hnY _ (by omega) (by rw [hN]; exact hyr.le) hym]
      rcases hc with ⟨rfl, rfl⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h0 : natPos ω.period j (0 + ((0 : ℕ) : ℤ) * ω.period) = 0 := by
          unfold natPos; simp
        rw [h0]; exact hz3
      · rw [natPos_of (w := ω.widthZ) hq0 hq h1 (by omega) hk (Or.inl h2)]; exact hz3
      · rw [natPos_of (w := ω.widthZ) hq0 hq (by omega) (by omega) hk (Or.inr h2)]; exact hz3


end Words

end SkewRibbonPeriod
