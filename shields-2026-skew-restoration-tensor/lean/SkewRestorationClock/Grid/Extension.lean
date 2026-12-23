/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/Extension.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Grid.CoarseSquare
import SkewRestorationClock.Grid.ExpandCoeff
import SkewRestorationClock.Grid.SignalUnique

/-!
# `lem:extension`: a gridded ratio extends through a large interval

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:extension`): "If the ratio in one read is gridded strictly before a large interval
`[ap, (a+l)p+w]`, it is gridded through that interval.  The same holds across a free cut head
already known to be one of the neutral choices through `K`."

One read of the mate `H` is the signal `U = 1 - L H` of the padded inverse `L` of a selected square
`M_H[I, C]` of the heat series `H`; the trial is a series `uT` with constant term one.  The ratio
is `R = U / uT`.  The proof of the paper builds `ρ(z^p) uT` with unknown coarse coefficients
`ρ_a, …, ρ_{a+l}`, solves the coarse Jacobi--Trudi square for them (`exists_coarse_extension`),
shows that `ρ(z^p) uT` has the hole system of the mate through the end of the interval, and
concludes by uniqueness through the cut at the end of the interval
(`coeff_eq_unitU_of_cut`).

`StripShape` records what the proof uses of the trial strip (`lem:strip`): the values of the trial
signals at the two ports of every block of the interval, and that every other hole of the interval
persists under shifts by multiples of `p`.  The positions of the mate's holes are `holeAt`; the
port holes are fixed by the flags `Y_c`, `X_c` of the coarse child (`eq:signals`).

* `lem_extension_core`: the first sentence, from `StripShape`, a nonsingular coarse square of equal
  flag cardinalities, and a cut at the end of the interval;
* `lem_extension_free_head`: the second sentence, the case `l = 0` with a neutral head, where the
  coarse square is empty or the `1 × 1` matrix `(c_0)` and its nonsingularity is proved.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewRestorationClock.Operators SkewRestorationClock.Domino PowerSeries Matrix Finset

variable {K : Type*} [Field K] {m : ℕ}

/-- The positions at which a signal is forced to vanish by the selected square `(C, I)`:
`holeAt C I false k` is a position `k ≠ 0` that is not a selected column, where `U` vanishes;
`holeAt C I true k` is a selected row, where `V = H U` vanishes. -/
def holeAt (C I : Finset (Fin (m + 1))) : Bool → ℕ → Prop
  | false, k => ∃ h : k < m + 1, k ≠ 0 ∧ (⟨k, h⟩ : Fin (m + 1)) ∉ C
  | true, k => ∃ h : k < m + 1, (⟨k, h⟩ : Fin (m + 1)) ∈ I

/-- The signal `U` (`false`) or `V = H U` (`true`) as a multiple of `U`. -/
noncomputable def gain (H : K⟦X⟧) : Bool → K⟦X⟧
  | false => 1
  | true => H

theorem gain_mul (H u : K⟦X⟧) (τ : Bool) (ρ : K⟦X⟧) :
    gain H τ * (ρ * u) = ρ * (gain H τ * u) := by
  cases τ
  · simp [gain]
  · simp only [gain]; ring

/-- **What `lem:extension` uses of the trial strip** (`lem:strip`, `eq:signals`).  The two ports of
the block `b` are the position `b p + t` of the signal `τ₁` and the position `b p + s` of the signal
`τ₂`; the trial values there are `a₀ l_b` and `b₀ [c l]_b`.  The port holes of the mate in the
blocks `a, …, a + l` are the flags: the first port is a hole off `Y_c`, the second on `X_c`.  Every
other hole of the mate in `[a p, (a + l) p + w]` is a zero of the trial signal at the position
and at all its shifts down by multiples of `p`. -/
structure StripShape (H uT : K⟦X⟧) (hole : Bool → ℕ → Prop) (p s t a l w : ℕ) (τ₁ τ₂ : Bool)
    (Yc Xc : Finset ℕ) (c lc : K⟦X⟧) (a₀ b₀ : K) : Prop where
  port₁ : ∀ b ≤ a + l, coeff (b * p + t) (gain H τ₁ * uT) = a₀ * coeff b lc
  port₂ : ∀ b ≤ a + l, coeff (b * p + s) (gain H τ₂ * uT) = b₀ * coeff b (c * lc)
  hole₁ : ∀ j ≤ l, hole τ₁ ((a + j) * p + t) ↔ j ∉ Yc
  hole₂ : ∀ j ≤ l, hole τ₂ ((a + j) * p + s) ↔ j ∈ Xc
  fixed : ∀ τ k, a * p ≤ k → k ≤ (a + l) * p + w → hole τ k →
    (∀ j ≤ l, ¬ (τ = τ₁ ∧ k = (a + j) * p + t)) →
    (∀ j ≤ l, ¬ (τ = τ₂ ∧ k = (a + j) * p + s)) →
    ∀ i ≤ k / p, coeff (k - i * p) (gain H τ * uT) = 0

variable {H : K⟦X⟧} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))}

/-- The signal of the padded inverse vanishes at the holes of the selected square. -/
theorem coeff_gain_unitU_of_hole (hL : IsPaddedInverse (mulMat m H) L C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) {τ : Bool} {k : ℕ} (hk : holeAt C I τ k) :
    coeff k (gain H τ * unitU m L H) = 0 := by
  have hU := isStripSignal_smul_unitU hL h0 (a := (1 : K)) one_ne_zero
  rw [map_one, one_mul] at hU
  cases τ
  · obtain ⟨h, hk0, hkC⟩ := hk
    have := hU.supp ⟨k, h⟩ (fun e => hk0 (by simpa using congrArg Fin.val e)) hkC
    simpa [gain] using this
  · obtain ⟨h, hkI⟩ := hk
    exact hU.vanish ⟨k, h⟩ hkI

/-- **`lem:extension`, first sentence.**  Let `u = 1 - L H` be the signal of a selected square with
a cut at the end `e = (a + l) p + w` of a large interval, `uT` the trial signal with constant term
one, and suppose the ratio `u / uT` is gridded strictly before the interval (`0 < a`).  If the
trial has the port values and the persistent holes of `StripShape`, and the coarse square of the
flags is nonsingular with equal flag cardinalities, then the ratio is gridded through `e`. -/
theorem lem_extension_core {p : ℕ} (hp : p ≠ 0) {a l w s t : ℕ} (ha : 0 < a) (ht : t < p)
    (hs : s < p) (hL : IsPaddedInverse (mulMat m H) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (he : (a + l) * p + w ≤ m) (hcut : IsCut L ((a + l) * p + w + 1)) {uT : K⟦X⟧}
    (hT0 : constantCoeff uT = 1) {τ₁ τ₂ : Bool} {Yc Xc : Finset ℕ} {c lc : K⟦X⟧} {a₀ b₀ : K}
    (hcard : Yc.card = Xc.card) (hns : CoarseNonsingular c Yc Xc) (hlc : constantCoeff lc = 1)
    (hsh : StripShape H uT (holeAt C I) p s t a l w τ₁ τ₂ Yc Xc c lc a₀ b₀)
    (hbelow : GriddedBelow p (a * p) (unitU m L H * uT⁻¹)) :
    GriddedBelow p ((a + l) * p + w + 1) (unitU m L H * uT⁻¹) := by
  classical
  set u := unitU m L H with hu
  have hu0 : constantCoeff u = 1 := constantCoeff_unitU L H (hL.row_eq_zero 0 h0)
  have huT : constantCoeff uT ≠ 0 := by rw [hT0]; exact one_ne_zero
  have hlc0 : constantCoeff lc ≠ 0 := by rw [hlc]; exact one_ne_zero
  have huuT : u * uT⁻¹ * uT = u := by
    rw [mul_assoc, PowerSeries.inv_mul_cancel uT huT, mul_one]
  obtain ⟨ρ₀, hρ₀⟩ := (griddedBelow_iff hp).1 hbelow
  obtain ⟨d, hd_agree, hd_hole, hd_eq⟩ := exists_coarse_extension hcard hns a (ρ₀ * lc)
  set ρ : K⟦X⟧ := d * lc⁻¹ with hρ
  have hρlc : ρ * lc = d := by
    rw [hρ, mul_assoc, PowerSeries.inv_mul_cancel lc hlc0, mul_one]
  have hρag : AgreeBelow a ρ ρ₀ := by
    have h1 : AgreeBelow a (d * lc⁻¹) (ρ₀ * lc * lc⁻¹) := hd_agree.mul (AgreeBelow.refl _ _)
    rwa [mul_assoc, PowerSeries.mul_inv_cancel lc hlc0, mul_one] at h1
  set Ut : K⟦X⟧ := expand p hp ρ * uT with hUt
  -- agreement with the actual signal before the interval
  have hag : AgreeBelow (a * p) Ut u := by
    have h1 : AgreeBelow (a * p) (expand p hp ρ * uT) (expand p hp ρ₀ * uT) :=
      (hρag.expand hp).mul (AgreeBelow.refl _ _)
    have h2 : AgreeBelow (a * p) (expand p hp ρ₀ * uT) (u * uT⁻¹ * uT) :=
      (hρ₀.symm).mul (AgreeBelow.refl _ _)
    rw [huuT] at h2
    exact h1.trans h2
  have hap : 0 < a * p := Nat.mul_pos ha (Nat.pos_of_ne_zero hp)
  have hUt0 : constantCoeff Ut = 1 := by
    have := hag 0 hap
    rwa [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hu0] at this
  -- the port values of `Ut`
  have hport₁ : ∀ j, j ≤ l →
      coeff ((a + j) * p + t) (gain H τ₁ * Ut) = a₀ * coeff (a + j) d := by
    intro j hj
    rw [hUt, gain_mul, coeff_expand_mul_port hp _ _ _ ht, ← hρlc, ← sum_range_coeff_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ a + j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [hsh.port₁ (a + j - i) (by omega)]
    ring
  have hport₂ : ∀ j, j ≤ l →
      coeff ((a + j) * p + s) (gain H τ₂ * Ut) = b₀ * coeff (a + j) (c * d) := by
    intro j hj
    rw [hUt, gain_mul, coeff_expand_mul_port hp _ _ _ hs,
      show c * d = ρ * (c * lc) by rw [← hρlc]; ring, ← sum_range_coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ a + j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [hsh.port₂ (a + j - i) (by omega)]
    ring
  -- `Ut` has the hole system of the mate through `e`
  have hholes : ∀ τ k, k ≤ (a + l) * p + w → holeAt C I τ k → coeff k (gain H τ * Ut) = 0 := by
    intro τ k hk hh
    by_cases hlt : k < a * p
    · have h1 : AgreeBelow (a * p) (gain H τ * Ut) (gain H τ * u) :=
        (AgreeBelow.refl _ _).mul hag
      rw [h1 k hlt, hu]
      exact coeff_gain_unitU_of_hole hL h0 hh
    · by_cases hc1 : ∃ j ≤ l, τ = τ₁ ∧ k = (a + j) * p + t
      · obtain ⟨j, hj, rfl, rfl⟩ := hc1
        have hY : j ∉ Yc := (hsh.hole₁ j hj).1 hh
        rw [hport₁ j hj, hd_hole j hY, mul_zero]
      · by_cases hc2 : ∃ j ≤ l, τ = τ₂ ∧ k = (a + j) * p + s
        · obtain ⟨j, hj, rfl, rfl⟩ := hc2
          have hX : j ∈ Xc := (hsh.hole₂ j hj).1 hh
          rw [hport₂ j hj, hd_eq j hX, mul_zero]
        · push Not at hc1 hc2
          rw [hUt, gain_mul, coeff_expand_mul_sum]
          refine Finset.sum_eq_zero fun i hi => ?_
          have hi' : i ≤ k / p := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          rw [hsh.fixed τ k (not_lt.1 hlt) hk hh
            (fun j hj hh' => hc1 j hj hh'.1 hh'.2) (fun j hj hh' => hc2 j hj hh'.1 hh'.2) i hi',
            mul_zero]
  -- uniqueness through the cut
  have hS := coeff_eq_unitU_of_cut hL h0 hcut hUt0
    (fun k hk hk0 hkC => by
      have := hholes false k hk ⟨k.2, fun e => hk0 (Fin.ext e), hkC⟩
      simpa [gain] using this)
    (fun i hi hie => by
      have := hholes true i hie ⟨i.2, hi⟩
      simpa [gain] using this)
  have hag' : AgreeBelow ((a + l) * p + w + 1) Ut u := fun k hk =>
    hS k (Nat.lt_succ_iff.1 hk) (by have := Nat.lt_succ_iff.1 hk; omega)
  rw [griddedBelow_iff hp]
  refine ⟨ρ, ?_⟩
  have h1 : AgreeBelow ((a + l) * p + w + 1) (Ut * uT⁻¹) (u * uT⁻¹) :=
    hag'.mul (AgreeBelow.refl _ _)
  have h2 : Ut * uT⁻¹ = expand p hp ρ := by
    rw [hUt, mul_assoc, PowerSeries.mul_inv_cancel uT huT, mul_one]
  rw [h2] at h1
  exact h1.symm

/-- **A neutral head has a nonsingular coarse square.**  For a single block (`l = 0`) the flags of
a neutral head are equal, `Y_c = X_c ⊆ {0}`: the square is empty or the `1 × 1` matrix `(c_0)`. -/
theorem coarseNonsingular_of_neutral {c : K⟦X⟧} (hc : constantCoeff c = 1) {Yc Xc : Finset ℕ}
    (hsub : Yc ⊆ {0}) (heq : Yc = Xc) : CoarseNonsingular c Yc Xc := by
  subst heq
  intro z z' h
  funext y
  have hy : (y : ℕ) = 0 := by simpa using hsub y.2
  have h1 := congrFun h y
  simp only [Matrix.mulVec, dotProduct, coarseSquare, Matrix.of_apply] at h1
  rw [Finset.sum_eq_single y, Finset.sum_eq_single y] at h1
  · simpa [hy, coeff_zero_eq_constantCoeff_apply, hc] using h1
  · intro b _ hb
    exact absurd (Subtype.ext (by rw [hy] at *; simpa using hsub b.2)) hb
  · simp
  · intro b _ hb
    exact absurd (Subtype.ext (by rw [hy] at *; simpa using hsub b.2)) hb
  · simp

/-- **`lem:extension`, second sentence.**  Across a free cut head `J_a = [a p, a p + w]` whose two
flags are those of a neutral choice (`Y_c = X_c ⊆ {0}`), a ratio gridded strictly before the head is
gridded through it.  This is `lem_extension_core` at `l = 0`; the coarse square is nonsingular
because it is empty or `(c_0) = (1)`. -/
theorem lem_extension_free_head {p : ℕ} (hp : p ≠ 0) {a w s t : ℕ} (ha : 0 < a) (ht : t < p)
    (hs : s < p) (hL : IsPaddedInverse (mulMat m H) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (he : a * p + w ≤ m) (hcut : IsCut L (a * p + w + 1)) {uT : K⟦X⟧}
    (hT0 : constantCoeff uT = 1) {τ₁ τ₂ : Bool} {Yc : Finset ℕ} {c lc : K⟦X⟧} {a₀ b₀ : K}
    (hsub : Yc ⊆ {0}) (hc : constantCoeff c = 1) (hlc : constantCoeff lc = 1)
    (hsh : StripShape H uT (holeAt C I) p s t a 0 w τ₁ τ₂ Yc Yc c lc a₀ b₀)
    (hbelow : GriddedBelow p (a * p) (unitU m L H * uT⁻¹)) :
    GriddedBelow p (a * p + w + 1) (unitU m L H * uT⁻¹) := by
  have := lem_extension_core hp ha ht hs hL h0 (l := 0) (by simpa using he)
    (by simpa using hcut) hT0 rfl (coarseNonsingular_of_neutral hc hsub rfl)
    hlc hsh hbelow
  simpa using this

end SkewRestorationClock.Grid
