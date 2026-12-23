/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/PrincipalBlockConj.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Probes.StripTransport

/-!
# The principal block of a gauge conjugate on a private window

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`,
proof): "A cross-band upper entry of reach below `p` cannot run from a grid opening to a phase-`w`
close.  Thus the paired source `𝒦` vanishes there", together with the formula `P_H = M_{1/R} P_{T_K}
M_R` on a whole large interval.

Let `P` be a matrix, `S` and `R` gridded series (`coeff d = 0` unless `p ∣ d`) with constant term
`1` through degree `D`, and `[a + i p, a + i p + ℓ)`, `a + ℓ ≤ p`, the windows of a pitch grid.  The principal block of
`M_S P M_R` on a window is the principal block of `P` when the entries of `P` from a window to a
later window vanish (`principalBlock_conj`): in the double sum over the shifts `x - α p`, `y + β p`
of a row `x` and a column `y` of the window, every term with `(α, β) ≠ (0, 0)` is an entry from the
window `i - α` to the window `i + β`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewRestorationClock.Operators PowerSeries Matrix Finset

variable {K : Type*} [Field K] {m : ℕ}

/-- The position `x` lies in the window `i` of the grid `a + i p`, of length `ℓ`. -/
def InWindow (a ℓ p i x : ℕ) : Prop := a + i * p ≤ x ∧ x < a + i * p + ℓ

/-- **The principal block of a gauge conjugate is the principal block of the matrix**, when the
entries from a window to a later window vanish. -/
theorem principalBlock_conj (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (S R : K⟦X⟧)
    {p a ℓ i D : ℕ} (hp : 0 < p) (hal : a + ℓ ≤ p) (hwin : a + i * p + ℓ ≤ m + 1)
    (hS0 : coeff 0 S = 1) (hR0 : coeff 0 R = 1)
    (hD1 : (i + 1) * p ≤ D) (hD2 : m + 1 ≤ D + a + i * p)
    (hSg : ∀ d, d < D → ¬ p ∣ d → coeff d S = 0) (hRg : ∀ d, d < D → ¬ p ∣ d → coeff d R = 0)
    (hcross : ∀ i' i'' x y, i' < i'' → InWindow a ℓ p i' x → InWindow a ℓ p i'' y →
      ext P x y = 0) :
    blk (mulMat m S * P * mulMat m R) (a + i * p) (a + i * p) ℓ =
      blk P (a + i * p) (a + i * p) ℓ := by
  ext u v
  have hu := u.2
  have hv := v.2
  simp only [blk, Matrix.of_apply]
  set x := a + i * p + (u : ℕ) with hx
  set y := a + i * p + (v : ℕ) with hy
  have hxm : x ≤ m := by omega
  have hxlt : x < (i + 1) * p := by
    have : (i + 1) * p = i * p + p := by ring
    omega
  have key : ∀ k h, k ≤ x → h ≤ m → (k < x ∨ 0 < h) →
      coeff (x - k) S * ext P k (y + h) * coeff h R = 0 := by
    intro k h hk hh hne
    by_cases hdk : p ∣ x - k
    · by_cases hdh : p ∣ h
      · obtain ⟨α, hα⟩ := hdk
        obtain ⟨β, hβ⟩ := hdh
        have hαi : α ≤ i := by
          by_contra hcon
          have : p * (i + 1) ≤ p * α := Nat.mul_le_mul_left p (by omega)
          have e1 : p * (i + 1) = (i + 1) * p := mul_comm _ _
          omega
        have e2 : (i - α) * p + α * p = i * p := by rw [← Nat.add_mul]; congr 1; omega
        have e3 : p * α = α * p := mul_comm _ _
        have e4 : p * β = β * p := mul_comm _ _
        have e5 : (i + β) * p = i * p + β * p := by ring
        have hαβ : 0 < α ∨ 0 < β := by
          rcases hne with h1 | h1
          · left
            rcases Nat.eq_zero_or_pos α with h0 | h0
            · subst h0; simp at hα; omega
            · exact h0
          · right
            rcases Nat.eq_zero_or_pos β with h0 | h0
            · subst h0; simp at hβ; omega
            · exact h0
        have hz : ext P k (y + h) = 0 := by
          refine hcross (i - α) (i + β) k (y + h) (by omega) ⟨?_, ?_⟩ ⟨?_, ?_⟩
          all_goals omega
        rw [hz]; simp
      · by_cases hym : y + h ≤ m
        · rw [hRg h (by omega) hdh]; simp
        · rw [Operators.ext_of_ge_right P (by omega)]; simp
    · rw [hSg (x - k) (by omega) hdk]; simp
  rw [ext_mul_mulMat_eq, Finset.sum_eq_single 0]
  · rw [add_zero, ext_mulMat_mul_eq S P hxm, Finset.sum_eq_single x, Nat.sub_self, hS0, hR0]
    · simp
    · intro k hk hkx
      have hk' : k ≤ x := by simpa [Nat.lt_succ_iff] using hk
      have := key k 0 hk' (by omega) (Or.inl (by omega))
      rw [add_zero, hR0, mul_one] at this
      exact this
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · intro h hh h0
    rw [ext_mulMat_mul_eq S P hxm, Finset.sum_mul]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' : k ≤ x := by simpa [Nat.lt_succ_iff] using hk
    exact key k h hk' (by simpa using hh) (Or.inr (by omega))
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

end SkewRestorationClock.Probes
