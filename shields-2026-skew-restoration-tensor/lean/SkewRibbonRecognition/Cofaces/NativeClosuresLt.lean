-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/NativeClosuresLt.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/NativeClosuresLt.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/NativeClosuresLt.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.NativeClosures

/-!
# The ordinary native closures from readers below `r`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-zero`: `ordinary_rows_shiftClosed`
and `ordinary_cols_shiftClosed` with the readers restricted to targets below `r`.  The two uses of
the reader at a high target of the originals (the row `r + b` reached by the input `r + b + δ`, and
the high column `r + c` at `δ > 0`) are replaced by the open upper mates `ph:UM`, as in the paper.

* `ordinary_rows_shiftClosed_lt`, `ordinary_cols_shiftClosed_lt`.

Sorry-free.
-/

namespace SkewRibbonRecognition

variable {XJ YJ XE YE : Finset ℤ} {𝓑 𝓒 : Finset ℕ} {r v w M t s : ℕ} {δ : ℤ}

/-- **`ph:ordinary-zero`, the row closure** `(𝓑 \ s) + δ ⊆ 𝓑 (mod r)`. -/
theorem ordinary_rows_shiftClosed_lt (hr : v < r) (hv : 0 < v) (hw : w < r) (hwv : w ≠ v)
    (hδ : δ = (v : ℤ) - w) (hM : 2 ≤ M)
    (h𝓑 : ∀ x : ℕ, x ∈ 𝓑 ↔ 0 < x ∧ x < r ∧ ((x : ℤ) ∈ XJ ∨ x = s)) (hr0 : (r : ℤ) ∉ XJ)
    (hXtop : ((r + v : ℕ) : ℤ) ∈ XJ)
    (hXhigh : ∀ x : ℤ, 0 < x → x ≤ v → ((r : ℤ) + x ∈ XJ ↔ x ∈ XJ ∨ x = s))
    (hXEfinal : ∀ x : ℤ, (v : ℤ) < x → x < (r + v : ℕ) → (((M - 1) * r : ℕ) + x ∈ XE ↔ x ∈ XJ))
    (hmate : ∀ x ∈ XE, 0 < x → x < w → ((M * r : ℕ) : ℤ) + δ + x ∈ XE)
    (hXElow : ∀ x : ℤ, 0 < x → x < r → (x ∈ XE ↔ x ∈ XJ))
    (hsX : (s : ℤ) ∉ XJ)
    (hread : ∀ i : ℤ, (v : ℤ) < i → i < (r + v : ℕ) → 0 < i - δ → i - δ < r →
      i ∉ XJ → i - δ ∉ XJ) :
    ShiftClosedOn 𝓑 r δ (fun x => x ≠ s) := by
  intro b hb hbs y hyr hy
  obtain ⟨hb0, hbr, hbX⟩ := (h𝓑 b).mp hb
  have hbX' : (b : ℤ) ∈ XJ := hbX.resolve_right hbs
  rw [h𝓑]
  have present : ∀ i : ℤ, (v : ℤ) < i → i < (r + v : ℕ) → 0 < i - δ → i - δ < r →
      i - δ ∈ XJ → i ∈ XJ := by
    intro i h1 h2 h4 h5 h3
    by_contra hi
    exact hread i h1 h2 h4 h5 hi h3
  have hvB : (v : ℤ) ∈ XJ ∨ v = s := by
    have := (hXhigh v (by omega) le_rfl).mp (by push_cast at hXtop; exact hXtop)
    rcases this with h | h
    · exact Or.inl h
    · exact Or.inr (by exact_mod_cast h)
  -- a target `x` in `(0, v]` reached from a present high row `r + x`
  have viaHigh : ∀ x : ℤ, 0 < x → x ≤ v → (r : ℤ) + x ∈ XJ → (y : ℤ) = x →
      0 < y ∧ y < r ∧ ((y : ℤ) ∈ XJ ∨ y = s) := by
    intro x h1 h2 h3 hyx
    refine ⟨by omega, hyr, ?_⟩
    rcases (hXhigh x h1 h2).mp h3 with h | h
    · exact Or.inl (hyx ▸ h)
    · exact Or.inr (by omega)
  rcases lt_or_gt_of_ne (show δ ≠ 0 by omega) with hneg | hpos
  · rcases lt_trichotomy (b : ℤ) w with hbw | hbw | hbw
    · have hbXE : (b : ℤ) ∈ XE := (hXElow b (by omega) (by omega)).mpr hbX'
      have hm := hmate b hbXE (by omega) hbw
      have e : ((M * r : ℕ) : ℤ) + δ + b = ((M - 1) * r : ℕ) + ((r : ℤ) + b + δ) := by
        have : (M - 1) * r + r = M * r := by rw [← Nat.succ_mul]; congr 1; omega
        push_cast [← this]; ring
      rw [e] at hm
      have hin : (r : ℤ) + b + δ ∈ XJ := (hXEfinal _ (by omega) (by push_cast; omega)).mp hm
      by_cases hlow : (b : ℤ) + δ ≤ 0
      · have hrb : (r : ℤ) + b + δ ≠ r := fun h => hr0 (h ▸ hin)
        have hy' : (y : ℤ) = r + b + δ := by
          have := eq_of_modEq_shift hy (by omega) (by exact_mod_cast hyr) (-1) (by omega)
            (by omega)
          linarith
        exact ⟨by omega, hyr, Or.inl (by rw [hy']; exact hin)⟩
      · have hy' : (y : ℤ) = b + δ :=
          eq_of_modEq_range hy (by omega) (by exact_mod_cast hyr) (by omega) (by omega)
        exact viaHigh (b + δ) (by omega) (by omega)
          (by rw [show (r : ℤ) + (b + δ) = r + b + δ by ring]; exact hin) hy'
    · have hy' : (y : ℤ) = v := by
        have := eq_of_modEq_range hy (by omega) (by exact_mod_cast hyr) (by omega) (by omega)
        omega
      refine ⟨by omega, hyr, ?_⟩
      rcases hvB with h | h
      · exact Or.inl (by rw [hy']; exact h)
      · exact Or.inr (by omega)
    · have hy' : (y : ℤ) = b + δ := eq_of_modEq_range hy (by omega) (by exact_mod_cast hyr)
        (by omega) (by omega)
      have := present (b + δ) (by omega) (by push_cast; omega) (by omega) (by omega)
        (by simpa using hbX')
      exact ⟨by omega, hyr, Or.inl (by rw [hy']; exact this)⟩
  · by_cases hbig : (v : ℤ) < b + δ
    · have hlt : (b : ℤ) + δ < (r + v : ℕ) := by push_cast; omega
      have hi := present (b + δ) hbig hlt (by omega) (by omega)
        (by simpa using hbX')
      rcases lt_trichotomy ((b : ℤ) + δ) r with h1 | h1 | h1
      · have hy' : (y : ℤ) = b + δ := eq_of_modEq_range hy (by omega) (by exact_mod_cast hyr)
          (by omega) h1
        exact ⟨by omega, hyr, Or.inl (by rw [hy']; exact hi)⟩
      · exact absurd (h1 ▸ hi) hr0
      · have hy' : (y : ℤ) = b + δ - r := by
          have := eq_of_modEq_shift hy (by omega) (by exact_mod_cast hyr) 1 (by omega)
            (by push_cast at hlt; omega)
          linarith
        exact viaHigh _ (by omega) (by push_cast at hlt; omega)
          (by rw [show (r : ℤ) + (b + δ - r) = b + δ by ring]; exact hi) hy'
    · have hy' : (y : ℤ) = b + δ := eq_of_modEq_range hy (by omega) (by exact_mod_cast hyr)
        (by omega) (by omega)
      have hbv : (b : ℤ) < v := by omega
      have hrb : (r : ℤ) + b ∈ XJ := (hXhigh b (by omega) hbv.le).mpr (Or.inl hbX')
      have hi : (r : ℤ) + b + δ ∈ XJ := by
        rcases eq_or_lt_of_le (not_lt.mp hbig) with heq | hlt
        · rw [show (r : ℤ) + b + δ = ((r + v : ℕ) : ℤ) by push_cast; omega]; exact hXtop
        · have hbw : (b : ℤ) < w := by omega
          have hbXE : (b : ℤ) ∈ XE := (hXElow b (by omega) (by omega)).mpr hbX'
          have hm := hmate b hbXE (by omega) hbw
          have e : ((M * r : ℕ) : ℤ) + δ + b = ((M - 1) * r : ℕ) + ((r : ℤ) + b + δ) := by
            have : (M - 1) * r + r = M * r := by rw [← Nat.succ_mul]; congr 1; omega
            push_cast [← this]; ring
          rw [e] at hm
          exact (hXEfinal _ (by omega) (by push_cast; omega)).mp hm
      exact viaHigh (b + δ) (by omega) (by omega)
        (by rw [show (r : ℤ) + (b + δ) = r + b + δ by ring]; exact hi) hy'

/-- **`ph:ordinary-zero`, the column closure** `(𝓒 \ t) - δ ⊆ 𝓒 (mod r)`. -/
theorem ordinary_cols_shiftClosed_lt (hr : v < r) (hv : 0 < v) (hw : w < r) (hwv : w ≠ v)
    (hδ : δ = (v : ℤ) - w) (hM : 2 ≤ M) (htv : t < v)
    (h𝓒 : ∀ x : ℕ, x ∈ 𝓒 ↔ x < r ∧ (x : ℤ) ∈ YJ)
    (h0 : (0 : ℤ) ∈ YJ) (htY : (t : ℤ) ∈ YJ) (hvY : (v : ℤ) ∉ YJ)
    (hYhigh : ∀ c : ℤ, 0 ≤ c → c < v → ((r : ℤ) + c ∈ YJ ↔ c ∈ YJ ∧ c ≠ t))
    (hYElow : ∀ y : ℤ, 0 < y → y < r → (y ∈ YE ↔ y ∈ YJ))
    (hYEfinal : ∀ y : ℤ, (v : ℤ) < y → y < (r + v : ℕ) → (((M - 1) * r : ℕ) + y ∈ YE ↔ y ∈ YJ))
    (hmate : ∀ y ∈ YE, ((M * r : ℕ) : ℤ) + δ < y → y < ((M * r : ℕ) : ℤ) + v →
      y - (((M * r : ℕ) : ℤ) + δ) ∈ YE)
    (hread : ∀ j ∈ YJ, (v : ℤ) < j → j < (r + v : ℕ) → j ≠ r + t + δ → 0 ≤ j - δ →
      j - δ < r → j - δ ∈ YJ) :
    ShiftClosedOn 𝓒 r (-δ) (fun x => x ≠ t) := by
  intro c hc hct y hyr hy
  obtain ⟨hcr, hcY⟩ := (h𝓒 c).mp hc
  rw [h𝓒]
  refine ⟨hyr, ?_⟩
  have hfinal_eq : ∀ x : ℤ, ((M - 1) * r : ℕ) + ((r : ℤ) + x) = ((M * r : ℕ) : ℤ) + x := by
    intro x
    have : (M - 1) * r + r = M * r := by rw [← Nat.succ_mul]; congr 1; omega
    push_cast [← this]; ring
  have viaE : ∀ y' : ℤ, 0 < y' → y' < r → y' ∈ YE → y' ∈ YJ := fun y' h1 h2 h3 =>
    (hYElow y' h1 h2).mp h3
  have hcv : (c : ℤ) ≠ v := fun h => hvY (h ▸ hcY)
  rcases lt_or_gt_of_ne (show δ ≠ 0 by omega) with hneg | hpos
  · by_cases hcv' : (v : ℤ) < c
    · rcases lt_trichotomy ((c : ℤ) - δ) r with h1 | h1 | h1
      · have hy' : (y : ℤ) = c - δ := eq_of_modEq_range hy (by omega) (by exact_mod_cast hyr)
          (by omega) h1
        rw [hy']
        exact hread c hcY hcv' (by push_cast; omega) (by omega) (by omega) (by omega)
      · have hy' : (y : ℤ) = 0 := by
          have := eq_of_modEq_shift hy (by omega) (by exact_mod_cast hyr) 1 (by omega) (by omega)
          linarith
        rw [hy']; exact h0
      · have hy' : (y : ℤ) = c - δ - r := by
          have := eq_of_modEq_shift hy (by omega) (by exact_mod_cast hyr) 1 (by omega) (by omega)
          linarith
        have hE : ((M - 1) * r : ℕ) + (c : ℤ) ∈ YE := (hYEfinal c hcv' (by omega)).mpr hcY
        have hfin : ((M - 1) * r : ℕ) + (c : ℤ) = ((M * r : ℕ) : ℤ) + (c - r) := by
          rw [← hfinal_eq]; ring
        rw [hfin] at hE
        have hm := hmate _ hE (by omega) (by omega)
        rw [show ((M * r : ℕ) : ℤ) + (c - r) - (((M * r : ℕ) : ℤ) + δ) = c - δ - r by ring] at hm
        rw [hy']
        exact viaE _ (by omega) (by omega) hm
    · have hcv'' : (c : ℤ) < v := by omega
      have hrc : (r : ℤ) + c ∈ YJ := (hYhigh c (by omega) hcv'').mpr ⟨hcY, by exact_mod_cast hct⟩
      have hE : ((M - 1) * r : ℕ) + ((r : ℤ) + c) ∈ YE :=
        (hYEfinal _ (by omega) (by push_cast; omega)).mpr hrc
      rw [hfinal_eq] at hE
      have hm := hmate _ hE (by omega) (by omega)
      rw [show ((M * r : ℕ) : ℤ) + c - (((M * r : ℕ) : ℤ) + δ) = c - δ by ring] at hm
      have hy' : (y : ℤ) = c - δ := eq_of_modEq_range hy (by omega) (by exact_mod_cast hyr)
        (by omega) (by omega)
      rw [hy']
      exact viaE _ (by omega) (by omega) hm
  · by_cases hcv' : (v : ℤ) < c
    · have hy' : (y : ℤ) = c - δ := eq_of_modEq_range hy (by omega) (by exact_mod_cast hyr)
        (by omega) (by omega)
      rw [hy']
      exact hread c hcY hcv' (by push_cast; omega) (by omega) (by omega) (by omega)
    · have hcv'' : (c : ℤ) < v := by omega
      have hrc : (r : ℤ) + c ∈ YJ := (hYhigh c (by omega) hcv'').mpr ⟨hcY, by exact_mod_cast hct⟩
      by_cases hint : (r : ℤ) + c = r + t + δ
      · -- the protected intercept: the required residue is `t`
        have hy' : (y : ℤ) = t := by
          have := eq_of_modEq_range hy (by omega) (by exact_mod_cast hyr) (by omega) (by omega)
          omega
        rw [hy']; exact htY
      · by_cases hlow : (0 : ℤ) ≤ c - δ
        · have hy' : (y : ℤ) = c - δ := eq_of_modEq_range hy (by omega) (by exact_mod_cast hyr)
            hlow (by omega)
          rw [hy']
          rcases eq_or_lt_of_le hlow with h0' | hpos'
          · rw [← h0']; exact h0
          · have hE : ((M - 1) * r : ℕ) + ((r : ℤ) + c) ∈ YE :=
              (hYEfinal _ (by omega) (by push_cast; omega)).mpr hrc
            rw [hfinal_eq] at hE
            have hm := hmate _ hE (by omega) (by omega)
            rw [show ((M * r : ℕ) : ℤ) + c - (((M * r : ℕ) : ℤ) + δ) = c - δ by ring] at hm
            exact viaE _ (by omega) (by omega) hm
        · have hj := hread _ hrc (by omega) (by push_cast; omega) hint (by omega) (by omega)
          have hy' : (y : ℤ) = r + c - δ := by
            have := eq_of_modEq_shift hy (by omega) (by exact_mod_cast hyr) (-1) (by omega)
              (by omega)
            linarith
          rw [hy']; exact hj

end SkewRibbonRecognition
