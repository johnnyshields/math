/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.PrincipalPrefix

/-!
# The rows below the principal square

Formalizes `lem:principal-prefix` of `shields-2026-skew-existence-ayb.tex` up to one statement.
Write `R = 1 + ∑ R[n] z^n`, `p` for the lag and `ψ` for the inverse of the substitution, so that
`X = X'(ψ, ψ)`.

* `signal_derivative` (unconditional): for `s ≤ c` the derivative of `R[p+s]` in `h_p` is
  `k_p T[s]`, where `T = (ψ/z)^p`, and `R[p+s]` involves no later letter
  (`eq:principal-powers`, `eq:first-derivative`).
* `prefix_of_signal`: if `R[p+s] = 0` for `0 < s ≤ c`, then `ψ = z + O(z^{c+2})` and the rows
  `p+r`, `1 ≤ r ≤ c`, of `X` and of `X'` vanish.

The vanishing of `R[p+s]` unless `lem:losses` applies is a hypothesis of `prefix_of_signal`.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words Matrix
open PowerSeries (coeff X)

/-- A series `V = 1 + O(z)` whose `p`-th power is `1 + O(z^{c+1})` is `1 + O(z^{c+1})`. -/
theorem X_pow_dvd_sub_one_of_pow {K : Type*} [Field K] [CharZero K] {V : PowerSeries K}
    (hV : PowerSeries.constantCoeff V = 1) {p n : ℕ} (hp : 0 < p) (h : X ^ n ∣ V ^ p - 1) :
    X ^ n ∣ V - 1 := by
  rw [← geom_sum_mul] at h
  have hu : IsUnit (∑ i ∈ Finset.range p, V ^ i) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, map_sum]
    simp only [map_pow, hV, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact_mod_cast hp.ne'
  exact (hu.dvd_mul_left).mp h

/-- A unitriangular system `∑_{a ≤ i} [z^i]ψ^a w_a = 0`, `i ≤ m`, has only the zero solution. -/
theorem eq_zero_of_powC_sum {K : Type*} [Field K] {ψ : PowerSeries K}
    (h1 : ∀ a, powC ψ a a = 1) {m : ℕ} {w : ℕ → K}
    (h : ∀ i ≤ m, ∑ a ∈ Finset.range (i + 1), powC ψ i a * w a = 0) : ∀ i ≤ m, w i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have := h i hi
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun a ha => by
      have ha' := Finset.mem_range.mp ha
      rw [ih a ha' (by omega), mul_zero], zero_add, h1, one_mul] at this
    exact this

theorem powC_X_mul_self {K : Type*} [Field K] {V : PowerSeries K}
    (hV : PowerSeries.constantCoeff V = 1) (a : ℕ) : powC (X * V) a a = 1 := by
  rw [powC, mul_pow, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hV, one_pow]

/-- Below the depth of `V - 1` the powers of `z V` are monomials. -/
theorem powC_X_mul_of_dvd {K : Type*} [Field K] {V : PowerSeries K} {n : ℕ}
    (hV : X ^ n ∣ V - 1) {i a : ℕ} (hia : i < a + n) :
    powC (X * V) i a = if i = a then 1 else 0 := by
  have h : X ^ n ∣ V ^ a - 1 := hV.trans (by simpa using sub_dvd_pow_sub_pow V 1 a)
  rw [powC, mul_pow, PowerSeries.coeff_X_pow_mul']
  by_cases ha : a ≤ i
  · rw [ite_eq_left ha]
    have := PowerSeries.X_pow_dvd_iff.mp h (i - a) (by omega)
    rw [map_sub, sub_eq_zero, PowerSeries.coeff_one] at this
    rw [this]
    exact if_congr (by omega) rfl rfl
  · rw [ite_eq_right ha, ite_eq_right (by omega)]

variable {N p c : ℕ}

namespace ActiveFirst

variable {F G : Diagram} {h : Coequal F G N}

/-- **`eq:first-derivative`.** -/
theorem signal_derivative (H : ActiveFirst h p) (hpN : p ∣ N) (hc : c < p)
    (h2 : 2 * p + c ≤ N) {V : PowerSeries HField} (hV : PowerSeries.constantCoeff V = 1)
    (X' : ℕ → ℕ → HField)
    (hX : ∀ i ≤ N, ∀ j ≤ N, ent h.xM i j = substXY (X * V) X' i j)
    (below : ∀ a b, a + b < N → X' a b = 0)
    (above : ∀ a b, a ≤ N - p → b ≤ N - p → N < a + b → a + b ≤ N + c → X' a b = 0)
    (grid : ∀ i ≤ N, h.diagK i ≠ 0 → p ∣ i) {s : ℕ} (hs : s ≤ c) (ℓ : ℕ+) (hℓ : p ≤ (ℓ : ℕ))
    (hℓN : (ℓ : ℕ) ≤ N) :
    dh ℓ (coeff (p + s) h.ratio)
      = if (ℓ : ℕ) = p then h.diagK p * coeff s (V ^ p) else 0 := by
  have hp := H.pos
  obtain ⟨M, hM⟩ := hpN
  have hM' : N = M * p := by rw [hM, Nat.mul_comm]
  have h1 : PowerSeries.coeff 1 (X * V) = 1 := by
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, hV]
  have h0 : PowerSeries.constantCoeff (X * V) = 0 := by simp
  have diag : ∀ a ≤ N, X' a (N - a) = h.diagK a := by
    intro a ha
    unfold Coequal.diagK
    rw [hX a ha (N - a) (Nat.sub_le _ _),
      substXY_diag h0 h1 below (Nat.add_sub_cancel' ha)]
  have grid' : ∀ a ≤ N, X' a (N - a) ≠ 0 → p ∣ a := fun a ha hne =>
    grid a ha (diag a ha ▸ hne)
  have pp : ∀ j, p ≤ j → j ≤ p + s → ent h.xM (p + s) (N - j)
      = ∑ u ∈ (Finset.range (M + 1)).filter (fun u => j ≤ u * p ∧ u * p ≤ p + s),
          X' (u * p) (N - u * p) * coeff (p + s - u * p) ((V ^ p) ^ u)
            * coeff (u * p - j) ((V ^ p) ^ (M - u)) := by
    intro j hj hjs
    rw [hX _ (by omega) _ (Nat.sub_le _ _)]
    exact principal_powers rfl hM' hp X' below above grid' hj hjs (by omega) (by omega)
  have hcol : ∀ j, p < j → j ≤ p + s → ent h.xM (p + s) (N - j) = 0 := by
    intro j hj hjs
    rw [pp j hj.le hjs]
    refine Finset.sum_eq_zero fun u hu => ?_
    obtain ⟨-, hu1, hu2⟩ := Finset.mem_filter.mp hu
    have a1 : 1 < u := by
      by_contra c1
      have := Nat.mul_le_mul_right p (Nat.not_lt.mp c1)
      omega
    have := Nat.mul_le_mul_right p (show 2 ≤ u by omega)
    omega
  have corner : ent h.xM (p + s) (N - p) = h.diagK p * coeff s (V ^ p) := by
    have hM2 : 2 ≤ M := by
      by_contra c1
      have := Nat.mul_le_mul_right p (show M ≤ 1 by omega)
      omega
    rw [pp p le_rfl (Nat.le_add_right _ _)]
    have : (Finset.range (M + 1)).filter (fun u => p ≤ u * p ∧ u * p ≤ p + s) = {1} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨-, hu1, hu2⟩
        have a1 : 1 ≤ u := by
          by_contra c1
          have : u = 0 := by omega
          rw [this, Nat.zero_mul] at hu1
          omega
        by_contra c1
        have := Nat.mul_le_mul_right p (show 2 ≤ u by omega)
        omega
      · rintro rfl; omega
    rw [this, Finset.sum_singleton, Nat.one_mul, diag p (by omega), pow_one,
      show p + s - p = s by omega, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [hV]
  rw [H.first_derivative (Nat.le_add_right _ _) (by omega) (by omega) hcol ℓ hℓ hℓN, corner]

/-- **`lem:principal-prefix`**, given that `R[p+s]` vanishes for `0 < s ≤ c`. -/
theorem prefix_of_signal (H : ActiveFirst h p) (hpN : p ∣ N) (hc : c < p)
    (h2 : 2 * p + c ≤ N) {V : PowerSeries HField} (hV : PowerSeries.constantCoeff V = 1)
    (X' : ℕ → ℕ → HField)
    (hX : ∀ i ≤ N, ∀ j ≤ N, ent h.xM i j = substXY (X * V) X' i j)
    (below : ∀ a b, a + b < N → X' a b = 0)
    (above : ∀ a b, a ≤ N - p → b ≤ N - p → N < a + b → a + b ≤ N + c → X' a b = 0)
    (grid : ∀ i ≤ N, h.diagK i ≠ 0 → p ∣ i)
    (signal : ∀ s, 0 < s → s ≤ c → coeff (p + s) h.ratio = 0) :
    X ^ (c + 1) ∣ V - 1 ∧
      ∀ r, 0 < r → r ≤ c → ∀ j ≤ N, ent h.xM (p + r) j = 0 ∧ X' (p + r) j = 0 := by
  have hp := H.pos
  have T : X ^ (c + 1) ∣ V ^ p - 1 := by
    refine PowerSeries.X_pow_dvd_iff.mpr fun s hs => ?_
    rw [map_sub, PowerSeries.coeff_one]
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hV, one_pow]
      simp
    rw [ite_eq_right hs0.ne', sub_zero]
    have := H.signal_derivative hpN hc h2 hV X' hX below above grid (s := s) (by omega)
      ⟨p, hp⟩ le_rfl (show p ≤ N by omega)
    have z : dh ⟨p, hp⟩ (0 : HField) = 0 := by simpa using dh_sub ⟨p, hp⟩ (0 : HField) 0
    rw [signal s hs0 (by omega), z] at this
    have e : ((⟨p, hp⟩ : ℕ+) : ℕ) = p := rfl
    split_ifs at this with hh
    · exact (mul_eq_zero.mp this.symm).resolve_left H.active
    · exact absurd e hh
  have dV := X_pow_dvd_sub_one_of_pow hV hp T
  refine ⟨dV, ?_⟩
  have rows : ∀ r, 0 < r → r ≤ c → ∀ j ≤ N, ent h.xM (p + r) j = 0 := by
    intro r hr hrc
    refine (h.row_eq_zero_iff (by omega) (by omega)).mpr ?_
    rw [← sub_eq_zero, H.coeff_zlog_sub (by omega), signal r hr hrc, mul_zero]
  -- rows of `X` below the lag vanish
  have low : ∀ a < p, ∀ j ≤ N, ent h.xM a j = 0 := by
    intro a ha j hj
    by_cases hlt : a + j < N
    · have := H.lower a (N - j) (by omega) (Nat.sub_le _ _)
      rwa [Nat.sub_sub_self hj] at this
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · have : j = N := by omega
      subst this
      exact H.first 0 hp
    refine (h.row_eq_zero_iff (by omega) ha0).mpr ?_ j hj
    rw [← sub_eq_zero, H.coeff_zlog_sub (by omega), H.coeff_ratio_low ha0 ha, mul_zero]
  set W : ℕ → ℕ → HField := fun a j =>
    ∑ b ∈ Finset.range (j + 1), powC (X * V) j b * X' a b with hW
  have XW : ∀ i ≤ N, ∀ j ≤ N,
      ent h.xM i j = ∑ a ∈ Finset.range (i + 1), powC (X * V) i a * W a j := by
    intro i hi j hj
    rw [hX i hi j hj, substXY]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hW, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => mul_assoc _ _ _
  have Wlow : ∀ a < p, ∀ j ≤ N, W a j = 0 := by
    intro a ha j hj
    refine eq_zero_of_powC_sum (powC_X_mul_self hV) (m := p - 1) (w := fun a => W a j)
      (fun i hi => ?_) a (by omega)
    rw [← XW i (by omega) j hj, low i (by omega) j hj]
  intro r hr hrc j hj
  refine ⟨rows r hr hrc j hj, ?_⟩
  have Wrow : ∀ j ≤ N, W (p + r) j = 0 := by
    intro j hj
    have := rows r hr hrc j hj
    rw [XW _ (by omega) j hj, Finset.sum_eq_single (p + r)] at this
    · rwa [powC_X_mul_self hV, one_mul] at this
    · intro a ha hne
      have := Finset.mem_range.mp ha
      by_cases hap : a < p
      · rw [Wlow a hap j hj, mul_zero]
      · rw [powC_X_mul_of_dvd dV (by omega), ite_eq_right (Ne.symm hne), zero_mul]
    · exact fun c1 => absurd (Finset.self_mem_range_succ _) c1
  exact eq_zero_of_powC_sum (powC_X_mul_self hV) (m := N) (w := fun b => X' (p + r) b)
    (fun j hj => Wrow j hj) j hj

end ActiveFirst

end SkewExistenceAyb
