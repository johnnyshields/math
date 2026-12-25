/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Chi

/-!
# The lag is below half the span

Formalizes `shields-2026-skew-existence-ayb.tex`, `eq:half`, from the common cut window: the
agreement of the two words on `[0, D - 1]` and `[N - D + 1, N]` is the hypothesis (it is the
cited coequal cut-window corollary), and the two populations give `2 D < N`.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words

/-- Two supports of equal size agreeing away from one point agree. -/
private theorem eq_of_card_eq_of_agree {s t : Finset ℕ} (h : s.card = t.card) (d : ℕ)
    (ha : ∀ k, k ≠ d → (k ∈ s ↔ k ∈ t)) : s = t := by
  have he : s.erase d = t.erase d := by
    ext k
    simp only [Finset.mem_erase]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (ha k h1).mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (ha k h1).mpr h2⟩⟩
  have key : d ∈ s ↔ d ∈ t := by
    by_cases hs : d ∈ s <;> by_cases ht : d ∈ t <;> simp only [hs, ht]
    · rw [Finset.erase_eq_of_notMem ht] at he
      have h1 := Finset.card_erase_of_mem hs
      have h2 := Finset.card_pos.mpr ⟨d, hs⟩
      rw [he] at h1
      exact absurd h1 (by omega)
    · rw [Finset.erase_eq_of_notMem hs] at he
      have h1 := Finset.card_erase_of_mem ht
      have h2 := Finset.card_pos.mpr ⟨d, ht⟩
      rw [← he] at h1
      exact absurd h1 (by omega)
  ext k
  by_cases hk : k = d
  · rw [hk]; exact key
  · exact ha k hk

/-- **`eq:half`** from the cut window. -/
theorem two_mul_lt_of_window {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (h : cellSchur A = cellSchur B) (hne : ¬ ∃ v, B = SkewGluing.translate v A) {D : ℕ}
    (hw : ∀ k ≤ span A, (k < D ∨ span A < k + D) →
      wordX B k = wordX A k ∧ wordY B k = wordY A k) :
    2 * D < span A := by
  obtain ⟨hspan, -, hX, hY⟩ := coequal_invariants hA hB h
  by_contra hD
  have hcA := closedWord_wordX_wordY hA
  have hcB : ClosedWord (span A) (wordX B) (wordY B) := hspan ▸ closedWord_wordX_wordY hB
  have agree : ∀ (w w' : ℕ → ℤ),
      (∀ k ≤ span A, (k < D ∨ span A < k + D) → w' k = w k) → ∀ k, k ≠ D →
        (k ∈ (Finset.range (span A + 1)).filter (fun k => w k = 1)
          ↔ k ∈ (Finset.range (span B + 1)).filter fun k => w' k = 1) := by
    intro w w' hww k hk
    simp only [Finset.mem_filter, Finset.mem_range, ← hspan]
    refine and_congr_right fun hkN => ?_
    rw [hww k (by omega) (by omega)]
  have eX : boundaryX A = boundaryX B :=
    eq_of_card_eq_of_agree hX D (agree _ _ fun k hk hc => (hw k hk hc).1)
  have eY : boundaryY A = boundaryY B :=
    eq_of_card_eq_of_agree hY D (agree _ _ fun k hk hc => (hw k hk hc).2)
  have bits : ∀ {a b : ℤ}, a = 0 ∨ a = 1 → b = 0 ∨ b = 1 → (a = 1 ↔ b = 1) → a = b := by
    intro a b ha hb hab
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp at hab ⊢
  have mem : ∀ (w w' : ℕ → ℤ), (Finset.range (span A + 1)).filter (fun k => w k = 1)
      = (Finset.range (span B + 1)).filter (fun k => w' k = 1) →
      ∀ k ≤ span A, (w' k = 1 ↔ w k = 1) := by
    intro w w' e k hk
    have := Finset.ext_iff.mp e k
    simp only [Finset.mem_filter, Finset.mem_range, ← hspan, Nat.lt_succ_of_le hk,
      true_and] at this
    exact this.symm
  have hw' : ∀ k, k ≤ span A → wordX B k = wordX A k ∧ wordY B k = wordY A k := fun k hk =>
    ⟨bits (hcB.binary_le hk).1 (hcA.binary_le hk).1 (mem _ _ eX k hk),
      bits (hcB.binary_le hk).2 (hcA.binary_le hk).2 (mem _ _ eY k hk)⟩
  obtain ⟨C, -, -, -, huniq⟩ := exists_connectedSkew_of_closedWord hcA
  obtain ⟨v1, h1⟩ := huniq A hA rfl fun k _ => ⟨rfl, rfl⟩
  obtain ⟨v2, h2⟩ := huniq B hB hspan.symm hw'
  refine hne ⟨v2 - v1, ?_⟩
  rw [h2, h1]
  simp only [SkewGluing.translate, Finset.image_image]
  exact Finset.image_congr fun x _ => by simp only [Function.comp]; abel

end SkewExistenceAyb
