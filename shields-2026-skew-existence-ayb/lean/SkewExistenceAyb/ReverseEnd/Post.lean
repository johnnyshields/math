/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FullDiagonal.PostInputs
import SkewExistenceAyb.Boundary.Euler
import SkewExistenceAyb.Boundary.PrefixRows

/-!
# Post agreement and the cleared rows

Formalizes, from `shields-2026-skew-existence-ayb.tex`, the last paragraph of
`subsec:reverse-clock`: when the whole normalized layers of positive cost at most `c` vanish,
with `c` below the grid step `d` of the first diagonal, the substitution is trivial through cost
`c`, the two post inputs agree through `c`, and the whole rows `v + s`, `0 < s ≤ c`, vanish.

**Differs from the paper's route.**  The argument goes through the post inputs of
`subsec:physical-growth` (`post_agree_ratio`) and the logarithmic description of the rows of the
kernel difference, not through the absence of long openings after the switch.
-/

namespace SkewExistenceAyb.ReverseEnd

open SkewGluing SkewRestorationClock.Words Finset SkewExistenceAyb.FullDiagonal
open PowerSeries (coeff X)

variable {F G : Diagram} {N : ℕ} {h : Coequal F G N} {v : ℕ}

/-- A row of the kernel difference vanishes, at every column, when the logarithmic coefficients
of the two inputs agree there. -/
theorem row_zero (h : Coequal F G N) {i : ℕ} (hi0 : 0 < i)
    (hlog : i ≤ N → coeff i (zlog h.right) = coeff i (zlog h.left)) (b : ℕ) :
    ent h.xM i b = 0 := by
  by_cases hb : i ≤ N ∧ b ≤ N
  · exact (h.row_eq_zero_iff hb.1 hi0).2 (hlog hb.1) b hb.2
  · unfold ent
    rw [dite_eq_right (by omega)]

/-- The rows below the lag vanish. -/
theorem low_row (H : ActiveFirst h v) {i : ℕ} (hi : i < v) (b : ℕ) : ent h.xM i b = 0 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · by_cases hb : b < N + 1
    · rw [ent_of_lt _ (Nat.succ_pos N) hb]
      exact h.xM_zero_row _
    · unfold ent
      rw [dite_eq_right (by omega)]
  refine row_zero h hi0 (fun _ => ?_) b
  have := H.coeff_zlog_sub (i := i) (by omega)
  rw [H.coeff_ratio_low hi0 hi, mul_zero, sub_eq_zero] at this
  exact this

/-- The substituted rows below the lag vanish. -/
theorem low_row_subst (H : ActiveFirst h v) (φ : PowerSeries HField) {i : ℕ} (hi : i < v)
    (b : ℕ) : substXY φ (ent h.xM) i b = 0 := by
  unfold substXY
  refine sum_eq_zero fun p hp => sum_eq_zero fun q _ => ?_
  rw [mem_range] at hp
  rw [low_row H (by omega), mul_zero]

/-- The conclusions of the last paragraph of `subsec:reverse-clock` through the cost `c`: the
substitution is trivial, both post inputs agree, the whole rows `v + s` vanish before and after
the substitution, and the normalized and physical entries agree. -/
structure PostAgreement (h : Coequal F G N) (v c : ℕ) (φ : PowerSeries HField) : Prop where
  trivial : ∀ k ≤ c + 1, coeff k φ = coeff k X
  post : ∀ s, 0 < s → s ≤ c → coeff (v + s) h.ratio = 0
  post_rot : ∀ s, 0 < s → s ≤ c → coeff (v + s) h.rot.ratio = 0
  row : ∀ s, 0 < s → s ≤ c → ∀ b, ent h.xM (v + s) b = 0
  row_subst : ∀ s, 0 < s → s ≤ c → ∀ b, substXY φ (ent h.xM) (v + s) b = 0
  entries : ∀ a b, a + b < N + c + 1 → substXY φ (ent h.xM) a b = ent h.xM a b

/-- **Post agreement and the whole rows** (`subsec:reverse-clock`, last paragraph). -/
theorem post_agreement (H : ActiveFirst h v) {d : ℕ} (hdv : d ∣ v)
    (grid : ∀ i ≤ N, h.diagK i ≠ 0 → d ∣ i) {c : ℕ} (hc : c < d)
    {φ : PowerSeries HField} (hφ0 : PowerSeries.constantCoeff φ = 0) (hφ1 : coeff 1 φ = 1)
    (hvan : ∀ a ≤ N, ∀ b ≤ N, N < a + b → a + b ≤ N + c → substXY φ (ent h.xM) a b = 0) :
    PostAgreement h v c φ := by
  have hv := H.pos
  have hdle : d ≤ v := Nat.le_of_dvd hv hdv
  have hroom : 2 * v < N := H.lag.1
  have rotS : ∀ a b, substXY φ (ent h.rot.xM) a b = -substXY φ (ent h.xM) a b := fun a b => by
    have e : ent h.rot.xM = fun i j => -ent h.xM i j := by
      funext i j
      exact h.ent_rot i j
    rw [e]
    simp only [substXY, mul_neg, sum_neg_distrib]
  have P1 := post_agree_ratio H hdv grid hroom hc hφ0 hφ1 hvan
  have P2 := post_agree_ratio H.rot hdv
    (fun i hi hk => grid i hi (by rwa [h.diagK_rot, neg_ne_zero] at hk))
    hroom hc hφ0 hφ1
    (fun a ha b hb hN hab => by rw [rotS, hvan a ha b hb hN hab, neg_zero])
  have row : ∀ s, 0 < s → s ≤ c → ∀ b, ent h.xM (v + s) b = 0 := by
    intro s hs0 hsc b
    refine row_zero h (by omega) (fun _ => ?_) b
    have := H.coeff_zlog_sub (i := v + s) (by omega)
    rw [P1.2 s hs0 hsc, mul_zero, sub_eq_zero] at this
    exact this
  refine ⟨P1.1, P1.2, P2.2, row, fun s hs0 hsc b => ?_, fun a b hab => ?_⟩
  · unfold substXY
    refine sum_eq_zero fun p hp => sum_eq_zero fun q _ => ?_
    rw [mem_range] at hp
    rcases lt_trichotomy p v with hpv | rfl | hpv
    · rw [low_row H hpv, mul_zero]
    · have hV : (PowerSeries.X : PowerSeries HField) ^ (c + 2) ∣ φ - X := by
        refine PowerSeries.X_pow_dvd_iff.2 fun k hk => ?_
        rw [map_sub, P1.1 k (by omega), sub_self]
      obtain ⟨V, hVφ⟩ := PowerSeries.X_dvd_iff.mpr hφ0
      have hV2 : (PowerSeries.X : PowerSeries HField) ^ (c + 1) ∣ V - 1 := by
        have e : φ - X = X * (V - 1) := by rw [hVφ]; ring
        rw [e, pow_succ'] at hV
        exact (mul_dvd_mul_iff_left PowerSeries.X_ne_zero).1 hV
      have z : powC φ (p + s) p = 0 := by
        rw [hVφ, powC_X_mul_of_dvd hV2 (by omega), ite_eq_right (by omega)]
      rw [z, zero_mul, zero_mul]
    · have := row (p - v) (by omega) (by omega) q
      rw [show v + (p - v) = p by omega] at this
      rw [this, mul_zero]
  · refine substXY_eq_self (g := c + 1) (by omega) P1.1 (m := N) (fun i j _ _ hij => ?_) (by omega)
    exact (Coequal.Lower.vanishesBelow H.lower) i j (by omega) (by omega) hij

end SkewExistenceAyb.ReverseEnd
