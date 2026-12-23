/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Words/InnerWord.lean (coherent two-slot recognition dependency)
import SkewRestorationClock.Words.Slots

/-!
# The words of the inner diagram

Formalizes `shields-2026-skew-restoration-clock.tex`, «Composition from the closed boundary
words» (`sec:words`, `prop:two-slots`, third paragraph of the proof: the inner `K` has inner words
taken from `[0, p - 1]` and `[M p, N]` of `B`, with positive heights).

For a closed word `(X, Y)` of span `N = M p + w` with at most two varying labeled residues, the
inner words `innerX`, `innerY` read `(X, Y)` at the positions `k < p` and at the position
`(M - 1) p + k` for `p ≤ k ≤ p + w`.  They form a closed word of span `p + w`
(`closedWord_inner`), and their heights are `H_K(k) = H_B(k)` for `k < p` and
`H_K(p + i) = H_B(M p + i)` for `0 ≤ i ≤ w` (`heightInner_eq`).

Sorry-free.
-/

namespace SkewRestorationClock.Words

variable {N p M w : ℕ} {X Y : ℕ → ℤ}

/-- The inner word `X_K`: `X` on `[0, p - 1]` and `X` shifted by `(M - 1) p` on `[p, p + w]`. -/
def innerSel (p M : ℕ) (X : ℕ → ℤ) (k : ℕ) : ℤ := if k < p then X k else X ((M - 1) * p + k)

theorem innerSel_lt {k : ℕ} (hk : k < p) : innerSel p M X k = X k := by simp [innerSel, hk]

theorem innerSel_ge {k : ℕ} (hk : p ≤ k) : innerSel p M X k = X ((M - 1) * p + k) := by
  simp [innerSel, not_lt.mpr hk]

/-- The heights of the inner words agree with those of `(X, Y)` on `[0, p - 1]`. -/
theorem wordHeight_inner_lt {k : ℕ} (hk : k < p) :
    wordHeight (innerSel p M X) (innerSel p M Y) k = wordHeight X Y k := by
  unfold wordHeight
  refine Finset.sum_congr rfl fun i hi => ?_
  have : i < p := by have := Finset.mem_range.mp hi; omega
  rw [innerSel_lt this, innerSel_lt this]

/-- **The heights of the inner words.**  `H_K(p + i) = H_B(M p + i)` for `0 ≤ i ≤ w`, when
`H_B(p - 1) = H_B(M p - 1) = 1`. -/
theorem wordHeight_inner_ge (hp : 1 ≤ p) (hM : 1 ≤ M) (h1 : wordHeight X Y (p - 1) = 1)
    (h2 : wordHeight X Y (M * p - 1) = 1) {i : ℕ} :
    wordHeight (innerSel p M X) (innerSel p M Y) (p + i) = wordHeight X Y (M * p + i) := by
  have hMp : p ≤ M * p := Nat.le_mul_of_pos_left p hM
  have e1 := sum_window (innerSel p M X) (innerSel p M Y) (p - 1) (i + 1)
  have e2 := sum_window X Y (M * p - 1) (i + 1)
  rw [show p - 1 + (i + 1) = p + i by omega, wordHeight_inner_lt (by omega : p - 1 < p), h1] at e1
  rw [show M * p - 1 + (i + 1) = M * p + i by omega, h2] at e2
  have hS : ∑ u ∈ Finset.range (i + 1), (innerSel p M Y (p - 1 + 1 + u) -
      innerSel p M X (p - 1 + 1 + u)) =
      ∑ u ∈ Finset.range (i + 1), (Y (M * p - 1 + 1 + u) - X (M * p - 1 + 1 + u)) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    have a1 : p - 1 + 1 + u = p + u := by omega
    have a2 : M * p - 1 + 1 + u = M * p + u := by omega
    have a3 : (M - 1) * p + (p + u) = M * p + u := by
      obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    rw [a1, a2, innerSel_ge (by omega), innerSel_ge (by omega), a3]
  rw [hS, e2] at e1
  linarith

/-- **The inner words form a closed word** of span `p + w` (third paragraph of the proof of
`prop:two-slots`). -/
theorem closedWord_inner (h : ClosedWord N X Y) (hp : 2 ≤ p) (hM : 2 ≤ M) (hw : w < p)
    (hN : N = M * p + w) (hV : (variesSet N p X Y).card ≤ 2) :
    ClosedWord (p + w) (innerSel p M X) (innerSel p M Y) := by
  obtain ⟨-, -, hHw, hHa0, hHp, -, -⟩ := two_slots_count h hp hM hw hN hV
  have hMp : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
  have hsh : ∀ k, p ≤ k → k ≤ p + w → (M - 1) * p + k ≤ N ∧ M * p ≤ (M - 1) * p + k := by
    intro k hk1 hk2
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at *
    constructor <;> nlinarith
  have hH : ∀ i, i ≤ w →
      wordHeight (innerSel p M X) (innerSel p M Y) (p + i) = wordHeight X Y (M * p + i) :=
    fun i _ => wordHeight_inner_ge (by omega) (by omega) hHp hHa0
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [innerSel_lt (by omega), innerSel_lt (by omega)]; exact h.cap_zero
  · obtain ⟨hs1, -⟩ := hsh (p + w) (by omega) le_rfl
    have e : (M - 1) * p + (p + w) = N := by
      obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; rw [hN]; ring
    rw [innerSel_ge (by omega), innerSel_ge (by omega), e]
    exact ⟨h.cap_span.1, h.cap_span.2⟩
  · intro k hk1 hk2
    by_cases hkp : k < p
    · rw [innerSel_lt hkp, innerSel_lt hkp]; exact h.binary k hk1 (by omega)
    · obtain ⟨-, hs2⟩ := hsh k (by omega) (by omega)
      rw [innerSel_ge (by omega), innerSel_ge (by omega)]
      have hlt : (M - 1) * p + k < N := by
        obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at *
        nlinarith
      exact h.binary _ (by nlinarith) hlt
  · intro k hk
    by_cases hkp : k < p
    · rw [wordHeight_inner_lt hkp]; exact h.height_pos k (by omega)
    · obtain ⟨i, rfl⟩ : ∃ i, k = p + i := ⟨k - p, by omega⟩
      rw [hH i (by omega)]
      exact h.height_pos _ (by omega)
  · rw [hH w le_rfl, ← hN]; exact h.height_span

/-- The word `X_K` of the inner diagram is `X` at the shifted position for `p ≤ k ≤ p + w`
and `X` itself below `p`: its values at the nonvariable phases repeat those of `X`. -/
theorem innerSel_eq_of_not_varies {ℓ : Label} (hN : N = M * p + w) (hM : 2 ≤ M)
    {k : ℕ} (hk : k ≤ p + w) (hnv : ¬ Varies N p X Y ℓ (k % p)) :
    word (innerSel p M X) (innerSel p M Y) ℓ k = word X Y ℓ k := by
  by_cases hkp : k < p
  · cases ℓ <;> simp [word, innerSel_lt hkp]
  · have hsh : (M - 1) * p + k ≤ N ∧ k ≤ N := by
      obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at *
      constructor <;> nlinarith
    have hmod : ((M - 1) * p + k) % p = k % p := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right]
    have := not_varies_iff.mp hnv ((M - 1) * p + k) k hsh.1 hsh.2 hmod rfl
    cases ℓ <;> simp only [word] at this ⊢ <;> simp [innerSel_ge (by omega : p ≤ k), this]

end SkewRestorationClock.Words
