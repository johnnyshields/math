-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/EmptyCycleSum.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/EmptyCycleSum.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/EmptyCycleSum.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.EmptyCycleWords

/-!
# Equal word sums on the first residue strip

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section `sec:completion`
(`rt:empty-cycles`), the count of full nonzero cycles.

The words of a connected diagram have equal sums over its positions.  Under
`EmptyCyclesData`, the nonzero residue classes modulo `g = gcd r w` contribute `r / g` copies of the
sum over the first strip, while the zero class contributes less than `r / g` in absolute value, so
the sums over the first strip `1, …, g - 1` agree (`EmptyCyclesData.sum_first_strip`).

Sorry-free.
-/

namespace SkewRibbonRecognition

namespace EmptyCycles

open SkewGluing

/-- A function of the residue modulo `g`, summed over `g * R` consecutive integers. -/
theorem sum_range_mul_mod (G : ℕ → ℤ) (g R : ℕ) :
    ∑ k ∈ Finset.range (g * R), G (k % g) = R * ∑ c ∈ Finset.range g, G c := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have : ∀ x ∈ Finset.range g, G ((g * R + x) % g) = G x := by
      intro x hx
      rw [Finset.mem_range] at hx
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hx]
    rw [Finset.sum_congr rfl this]
    push_cast; ring

namespace EmptyCyclesData

variable {J : Diagram} {r w : ℕ}

/-- The two boundary words of a connected diagram have equal sums over `1, …, N - 1`. -/
theorem sum_words_eq (h : EmptyCyclesData J r w) :
    ∑ k ∈ Finset.Ico 1 r, (wordA J k - wordB J k) = 0 := by
  have hb := (isBitData_of_isConnectedSkew h.conn).2.2.2
  unfold heightWord at hb
  rw [h.span_eq] at hb
  have h1 : ∑ m ∈ Finset.range (r - 1),
      (wordA J ((m + 1 : ℕ) : ℤ) - wordB J ((m + 1 : ℕ) : ℤ)) = 0 := by
    simpa [wordA, wordB] using hb
  rw [Finset.sum_Ico_eq_sum_range]
  simpa [add_comm] using h1

/-- The difference of the two words is a bit difference on `1, …, r - 1`. -/
theorem abs_diff_le (h : EmptyCyclesData J r w) {k : ℕ} (hk0 : 0 < k) (hk : k < r) :
    |wordA J k - wordB J k| ≤ 1 := by
  rcases h.wordA_bit' hk0 hk with h0 | h0 <;> rcases h.wordB_bit' hk0 hk with h1 | h1 <;>
    rw [h0, h1] <;> norm_num

/-- The sums of the two words over the first strip of `gcd r w` positions agree. -/
theorem sum_first_strip (h : EmptyCyclesData J r w) :
    ∑ c ∈ Finset.Ico 1 (Nat.gcd r w), (wordA J c - wordB J c) = 0 := by
  set g := Nat.gcd r w with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ h.w_pos
  obtain ⟨R, hR⟩ : g ∣ r := Nat.gcd_dvd_left r w
  have hrpos : 0 < r := by have := h.w_pos; have := h.w_lt; omega
  have hRpos : 0 < R := by
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · rw [h0] at hR; omega
    · exact h0
  have hgr : g ≤ r := Nat.le_of_dvd hrpos (Nat.gcd_dvd_left r w)
  set f : ℕ → ℤ := fun k => wordA J k - wordB J k with hf
  have hT : ∑ k ∈ Finset.Ico 1 r, f k = 0 := h.sum_words_eq
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 r) (fun k => k % g = 0)] at hT
  -- the nonzero classes
  have hNZ : ∑ k ∈ (Finset.Ico 1 r).filter (fun k => ¬ k % g = 0), f k =
      R * ∑ c ∈ Finset.Ico 1 g, f c := by
    have h1 : ∑ k ∈ (Finset.Ico 1 r).filter (fun k => ¬ k % g = 0), f k =
        ∑ k ∈ (Finset.Ico 1 r).filter (fun k => ¬ k % g = 0), f (k % g) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
      obtain ⟨hk3, hk4⟩ := Finset.mem_Ico.1 hk1
      have hlt : k % g < g := Nat.mod_lt _ hgpos
      have hpos : 0 < k % g := Nat.pos_of_ne_zero hk2
      simp only [hf]
      rw [h.wordA_class (k := k) (k' := k % g) hk3 hk4 hpos (by omega)
          (by rw [Nat.mod_mod]) hk2,
        h.wordB_class (k := k) (k' := k % g) hk3 hk4 hpos (by omega)
          (by rw [Nat.mod_mod]) hk2]
    rw [h1]
    set G : ℕ → ℤ := fun c => if c = 0 then 0 else f c with hG
    have h2 : ∑ k ∈ (Finset.Ico 1 r).filter (fun k => ¬ k % g = 0), f (k % g) =
        ∑ k ∈ Finset.range (g * R), G (k % g) := by
      rw [← hR, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hrpos]
      simp only [hG, Nat.zero_mod, ite_true, zero_add]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k % g = 0 <;> simp [hk]
    rw [h2, sum_range_mul_mod]
    congr 1
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hgpos]
    simp only [hG, Nat.zero_mod, ite_true, zero_add]
    refine Finset.sum_congr rfl fun c hc => ?_
    have := (Finset.mem_Ico.1 hc).1
    simp [show c ≠ 0 by omega]
  -- the zero class
  have hZ : |∑ k ∈ (Finset.Ico 1 r).filter (fun k => k % g = 0), f k| < R := by
    set F := (Finset.Ico 1 r).filter (fun k => k % g = 0) with hF
    have hcard : F.card ≤ R - 1 := by
      have hsub : F ⊆ (Finset.Ico 1 R).image (fun j => g * j) := by
        intro k hk
        obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
        obtain ⟨hk3, hk4⟩ := Finset.mem_Ico.1 hk1
        obtain ⟨j, hj⟩ : g ∣ k := Nat.dvd_of_mod_eq_zero hk2
        refine Finset.mem_image.2 ⟨j, Finset.mem_Ico.2 ⟨?_, ?_⟩, hj.symm⟩
        · rcases Nat.eq_zero_or_pos j with h0 | h0
          · rw [h0] at hj; omega
          · exact h0
        · by_contra hcon
          have : g * R ≤ g * j := Nat.mul_le_mul_left _ (by omega)
          omega
      calc F.card ≤ ((Finset.Ico 1 R).image (fun j => g * j)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Ico 1 R).card := Finset.card_image_le
        _ = R - 1 := by simp
    calc |∑ k ∈ F, f k| ≤ ∑ k ∈ F, |f k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ F, (1 : ℤ) := by
        refine Finset.sum_le_sum fun k hk => ?_
        obtain ⟨hk1, -⟩ := Finset.mem_filter.1 hk
        obtain ⟨hk3, hk4⟩ := Finset.mem_Ico.1 hk1
        exact h.abs_diff_le hk3 hk4
      _ = F.card := by simp
      _ < R := by omega
  set Z := ∑ k ∈ (Finset.Ico 1 r).filter (fun k => k % g = 0), f k with hZdef
  rw [hNZ] at hT
  have hdvd : (R : ℤ) ∣ Z := ⟨-(∑ c ∈ Finset.Ico 1 g, f c), by linarith⟩
  have hZ0 : Z = 0 := Int.eq_zero_of_abs_lt_dvd hdvd (by simpa using hZ)
  have hT' : (R : ℤ) * ∑ c ∈ Finset.Ico 1 g, f c = 0 := by linarith
  have hRne : (R : ℤ) ≠ 0 := by exact_mod_cast hRpos.ne'
  exact (mul_eq_zero.1 hT').resolve_left hRne

end EmptyCyclesData

end EmptyCycles

end SkewRibbonRecognition
