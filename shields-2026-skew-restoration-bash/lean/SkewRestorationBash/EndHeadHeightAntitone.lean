/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.EndHeadWordDiff

/-!
# The end window is never higher than the head window

With grid cuts before `p` and before `M p` (heights one just before each), the height difference
`δ(y) = h(M p + y) - h(p + y)` is nonpositive and nonincreasing on `0 ≤ y < w`, because each step
adds `(Y_F - X_F)(M p + y) - (Y_F - X_F)(p + y) ≤ 0` (`end_head_word_diff`).

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner

/-- **The height difference of the end and head windows is nonincreasing.** -/
theorem end_head_height_antitone {ω : MarkedInner} {D : Diagram} {s t : ℤ}
    (hω : ω.IsLegalNonempty) (hp2 : 2 ≤ ω.period) (hph : ω.IsPhases s t)
    (hD : IsConnectedSkew D) (hMD : 2 ≤ span D)
    (hcp : hwd (ω.compose D) ((ω.period.toNat : ℤ) - 1) = 1)
    (hcM : hwd (ω.compose D) (((span D * ω.period.toNat : ℕ) : ℤ) - 1) = 1) :
    ∀ y : ℕ, (y : ℤ) < ω.widthZ →
      hwd (ω.compose D) ((span D * ω.period.toNat + y : ℕ) : ℤ) -
          hwd (ω.compose D) ((ω.period.toNat + y : ℕ) : ℤ) ≤ 0 ∧
      ∀ y' : ℕ, y' ≤ y →
        hwd (ω.compose D) ((span D * ω.period.toNat + y : ℕ) : ℤ) -
            hwd (ω.compose D) ((ω.period.toNat + y : ℕ) : ℤ) ≤
          hwd (ω.compose D) ((span D * ω.period.toNat + y' : ℕ) : ℤ) -
            hwd (ω.compose D) ((ω.period.toNat + y' : ℕ) : ℤ) := by
  have hpZ : ((ω.period.toNat : ℕ) : ℤ) = ω.period := hω.1.period_toNat_cast
  have hp0 : 0 < ω.period.toNat := by omega
  have hMp : 0 < span D * ω.period.toNat := Nat.mul_pos (by omega) hp0
  have step : ∀ y : ℕ, (y : ℤ) < ω.widthZ →
      (hwd (ω.compose D) ((span D * ω.period.toNat + y : ℕ) : ℤ) -
          hwd (ω.compose D) ((ω.period.toNat + y : ℕ) : ℤ)) ≤
        (if y = 0 then 0 else
          hwd (ω.compose D) ((span D * ω.period.toNat + (y - 1) : ℕ) : ℤ) -
            hwd (ω.compose D) ((ω.period.toNat + (y - 1) : ℕ) : ℤ)) := by
    intro y hy
    have hd := end_head_word_diff hω hp2 hph hD hMD hy
    rcases Nat.eq_zero_or_pos y with rfl | hy1
    · simp only [if_true, Nat.add_zero]
      have h1 := hwd_succ (ω.compose D) (k := ((span D * ω.period.toNat : ℕ) : ℤ) - 1) (by omega)
      have h2 := hwd_succ (ω.compose D) (k := ((ω.period.toNat : ℕ) : ℤ) - 1) (by omega)
      rw [show ((span D * ω.period.toNat : ℕ) : ℤ) - 1 + 1 = ((span D * ω.period.toNat : ℕ) : ℤ)
        by ring] at h1
      rw [show ((ω.period.toNat : ℕ) : ℤ) - 1 + 1 = ((ω.period.toNat : ℕ) : ℤ) by ring] at h2
      simp only [Nat.add_zero, Nat.cast_zero] at hd
      rw [h1, h2, hcM, hcp]
      have e : ((1 * ω.period.toNat : ℕ) : ℤ) = ((ω.period.toNat : ℕ) : ℤ) := by simp
      rw [e] at hd
      omega
    · simp only [if_neg (by omega : y ≠ 0)]
      obtain ⟨u, rfl⟩ : ∃ u, y = u + 1 := ⟨y - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have h1 := hwd_succ (ω.compose D) (k := ((span D * ω.period.toNat + u : ℕ) : ℤ)) (by positivity)
      have h2 := hwd_succ (ω.compose D) (k := ((ω.period.toNat + u : ℕ) : ℤ)) (by positivity)
      have e1 : ((span D * ω.period.toNat + (u + 1) : ℕ) : ℤ) =
          ((span D * ω.period.toNat + u : ℕ) : ℤ) + 1 := by push_cast; ring
      have e2 : ((ω.period.toNat + (u + 1) : ℕ) : ℤ) = ((ω.period.toNat + u : ℕ) : ℤ) + 1 := by
        push_cast; ring
      have e3 : ((1 * ω.period.toNat + (u + 1) : ℕ) : ℤ) = ((ω.period.toNat + u : ℕ) : ℤ) + 1 := by
        push_cast; ring
      rw [e1, e2, h1, h2]
      rw [e1, e3] at hd
      omega
  intro y
  induction y with
  | zero =>
    intro hy
    have := step 0 hy
    simp only [if_true] at this
    refine ⟨this, fun y' hy' => ?_⟩
    have : y' = 0 := by omega
    subst this; exact le_rfl
  | succ y ih =>
    intro hy
    obtain ⟨-, ih2⟩ := ih (by omega)
    have := step (y + 1) hy
    simp only [if_neg (Nat.succ_ne_zero y), Nat.add_sub_cancel] at this
    obtain ⟨ih1, -⟩ := ih (by omega)
    refine ⟨by omega, fun y' hy' => ?_⟩
    rcases Nat.lt_or_ge y' (y + 1) with h | h
    · have := ih2 y' (by omega); omega
    · have : y' = y + 1 := by omega
      subst this; exact le_rfl

end SkewRestorationBash
