/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrivateSlot1.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.PrivateLeast

/-!
# `eq:slot-response`: translation of a response along a joint period

Formalizes `shields-2026-skew-restoration-clock.tex`, `sec:private-period`, «Solutions starting at a
specified position» (`eq:slot-response`): "To see this choose a supplying occurrence `k₀ ≡ k (mod d)`
of that label.  Translate both indices by `k₀ - k`.  The quotient inputs use only columns at least
`k`, so all tested reaches are at least `-b_*` and the entries agree by `eq:private-fixed`."

* `respSum_translate`: if `d` is a joint period of the private levels `v ≤ d - 2` of `M` (`g ∣ d`),
  then for every series `w`, every `k`, `t` and every private row `i ≤ k + d - 2`,
  `[z^i] M (z^k w) = [z^{i + dt}] M (z^{k + dt} w)`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset

variable {p : ℕ}

theorem respSum_translate (hp : 0 < p) {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g d : ℕ}
    (hd : 0 < d) (hgd : g ∣ d) (hJ : PrivJoint g d M ((d : ℤ) - 2)) (w : LambdaField⟦X⟧) (k t i : ℕ)
    (hi : ¬ (g : ℤ) ∣ (i : ℤ)) (hik : (i : ℤ) - k ≤ (d : ℤ) - 2) :
    coeff i (cycApply M (X ^ k * w)) = coeff (i + d * t) (cycApply M (X ^ (k + d * t) * w)) := by
  have hJt : PrivJoint g (d * t) M ((d : ℤ) - 2) := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · intro v i' _ _; simp
    · exact (isJoint_mul (M := M) ⟨hd, hgd, hJ⟩ t ht).2.2
  generalize d * t = s at *
  · rw [show cycApply M (X ^ k * w) = cycApply M (X ^ 0 * (X ^ k * w)) by simp,
      show cycApply M (X ^ (k + s) * w) = cycApply M (X ^ 0 * (X ^ (k + s) * w)) by simp,
      coeff_cycApply_series hp, coeff_cycApply_series hp,
      show i + s + p = s + (i + p) by ring]
    conv_rhs => rw [Finset.sum_range_add]
    rw [Finset.sum_eq_zero (s := Finset.range (s)), zero_add]
    · refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hmk : k ≤ m
      · have e1 : coeff (s + m) (X ^ (k + s) * w) = coeff m (X ^ k * w) := by
          rw [coeff_X_pow_mul', coeff_X_pow_mul', if_pos (by omega), if_pos hmk]
          rw [show s + m - (k + s) = m - k by omega]
        rw [e1]
        congr 1
        have hkm : (k : ℤ) ≤ m := by exact_mod_cast hmk
        have := hJt ((i : ℤ) - m) m (by linarith) (by simpa using hi)
        rw [show ((i + s : ℕ) : ℤ) - ((0 + (s + m) : ℕ) : ℤ) = (i : ℤ) - ((0 + m : ℕ) : ℤ)
          by push_cast; ring]
        simp only [zero_add]
        rw [show s + m = m + s by ring, this]
      · rw [coeff_X_pow_mul', coeff_X_pow_mul', if_neg hmk, if_neg (by omega), zero_mul, zero_mul]
    · intro m hm
      rw [Finset.mem_range] at hm
      rw [coeff_X_pow_mul', if_neg (by omega), zero_mul]

end SkewRestorationClock.Domino
