/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.Periods.FirstRejecting

/-!
# The exact gcd refinement by first rejections

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The periods measured by strict row
replacements» (`rem:period-gcd-refinement`).

From a positive multiple `d` of `g = gcd Σ`, test whether the ordinary remainders of every strict
row `D_t`, `0 ≤ t < M`, modulo `T^d - 1` vanish.  If so the step returns `d`; otherwise it returns
`gcd(d, t_*)` for the first rejecting index `t_*`.  The step fixes `d` exactly when `d = g`, is
strictly smaller than `d` otherwise, keeps `g ∣ ·` and positivity, and iterating it from `d_0`
reaches `g` in at most `d_0 - g` steps.  `q = min Σ` is a positive multiple of `g`, hence an initial
value.  No nonemptiness hypothesis on `Σ` is needed: `0 < d` and `g ∣ d` force `g > 0`.

Sorry-free.
-/

namespace SkewCoframeRigidity.Periods

open SkewCofactorIndependence SkewCoframeRigidity.Coframe SkewCoframeRigidity.Exchange Polynomial

variable {n : ℕ} {S : Setting n} {E : Type*} [Field E] [CharZero E] (p : Point S E)

/-- All ordinary remainders of the strict rows `D_t`, `0 ≤ t < M`, modulo `T^d - 1` vanish. -/
def RemaindersVanish (S : Setting n) (d : ℕ) : Prop :=
  ∀ t < S.M, rowPoly S.M S.A S.B t %ₘ (X ^ d - 1 : (OrdRing S.M)[X]) = 0

/-- One step of the refinement: keep `d` when all remainders modulo `T^d - 1` vanish, otherwise
pass to `gcd(d, t_*)`, `t_*` the first rejecting index. -/
noncomputable def refineStep (d : ℕ) : ℕ :=
  open Classical in
  if RemaindersVanish S d then d else Nat.gcd d (tStar p d)

/-- The test of the remark agrees with divisibility of `g`. -/
theorem remaindersVanish_iff {d : ℕ} (hd : 0 < d) : RemaindersVanish S d ↔ d ∣ p.sigma.gcd id :=
  remainders_zero_iff p hd

theorem refineStep_of_vanish {d : ℕ} (h : RemaindersVanish S d) : refineStep p d = d := by
  classical
  unfold refineStep; rw [if_pos h]

theorem refineStep_of_not_vanish {d : ℕ} (h : ¬ RemaindersVanish S d) :
    refineStep p d = Nat.gcd d (tStar p d) := by
  classical
  unfold refineStep; rw [if_neg h]

/-- `0 < d` and `g ∣ d` force `g > 0`, hence `Σ` nonempty. -/
theorem gcd_pos_of_dvd {d : ℕ} (hd : 0 < d) (hg : p.sigma.gcd id ∣ d) : 0 < p.sigma.gcd id :=
  Nat.pos_of_ne_zero fun h0 => by rw [h0] at hg; exact hd.ne' (zero_dvd_iff.1 hg)

/-- The step fixes `d` exactly when `d = g`. -/
theorem refineStep_eq_self_iff {d : ℕ} (hd : 0 < d) (hg : p.sigma.gcd id ∣ d) :
    refineStep p d = d ↔ d = p.sigma.gcd id := by
  by_cases hv : RemaindersVanish S d
  · rw [refineStep_of_vanish p hv]
    exact ⟨fun _ => Nat.dvd_antisymm ((remaindersVanish_iff p hd).1 hv) hg, fun _ => rfl⟩
  · have hdg : ¬ d ∣ p.sigma.gcd id := fun h => hv ((remaindersVanish_iff p hd).2 h)
    rw [refineStep_of_not_vanish p hv]
    have hlt : Nat.gcd d (tStar p d) < d := by
      refine lt_of_le_of_ne (Nat.gcd_le_left _ hd) fun h => tStar_not_dvd p hdg ?_
      have := Nat.gcd_dvd_right d (tStar p d)
      rwa [h] at this
    exact ⟨fun h => absurd h hlt.ne, fun h => absurd (h ▸ dvd_refl d) hdg⟩

/-- A step from a multiple `d ≠ g` of `g` is strictly smaller. -/
theorem refineStep_lt {d : ℕ} (hd : 0 < d) (hg : p.sigma.gcd id ∣ d) (hne : d ≠ p.sigma.gcd id) :
    refineStep p d < d := by
  by_cases hv : RemaindersVanish S d
  · exact absurd (Nat.dvd_antisymm ((remaindersVanish_iff p hd).1 hv) hg) hne
  · have hdg : ¬ d ∣ p.sigma.gcd id := fun h => hv ((remaindersVanish_iff p hd).2 h)
    rw [refineStep_of_not_vanish p hv]
    refine lt_of_le_of_ne (Nat.gcd_le_left _ hd) fun h => tStar_not_dvd p hdg ?_
    have := Nat.gcd_dvd_right d (tStar p d)
    rwa [h] at this

/-- The step keeps divisibility by `g`: `g ∣ t_*` since `t_* ∈ Σ`. -/
theorem g_dvd_refineStep {d : ℕ} (hd : 0 < d) (hg : p.sigma.gcd id ∣ d) :
    p.sigma.gcd id ∣ refineStep p d := by
  by_cases hv : RemaindersVanish S d
  · rw [refineStep_of_vanish p hv]; exact hg
  · have hdg : ¬ d ∣ p.sigma.gcd id := fun h => hv ((remaindersVanish_iff p hd).2 h)
    rw [refineStep_of_not_vanish p hv]
    exact Nat.dvd_gcd hg (Finset.gcd_dvd (f := id) (tStar_mem p hdg))

theorem refineStep_pos {d : ℕ} (hd : 0 < d) : 0 < refineStep p d := by
  by_cases hv : RemaindersVanish S d
  · rw [refineStep_of_vanish p hv]; exact hd
  · rw [refineStep_of_not_vanish p hv]; exact Nat.gcd_pos_of_pos_left _ hd

/-- Iterating the step from a positive multiple `d₀` of `g` reaches `g` after at most `d₀ - g`
steps; every earlier iterate is a positive multiple of `g`, different from `g`, and strictly smaller
than its predecessor. -/
theorem refine_terminates {d₀ : ℕ} (hd : 0 < d₀) (hg : p.sigma.gcd id ∣ d₀) :
    ∃ n, n ≤ d₀ - p.sigma.gcd id ∧ (refineStep p)^[n] d₀ = p.sigma.gcd id ∧
      ∀ k < n, p.sigma.gcd id ∣ (refineStep p)^[k] d₀ ∧ 0 < (refineStep p)^[k] d₀ ∧
        (refineStep p)^[k] d₀ ≠ p.sigma.gcd id ∧
        (refineStep p)^[k + 1] d₀ < (refineStep p)^[k] d₀ := by
  induction d₀ using Nat.strong_induction_on with
  | _ d ih =>
    by_cases he : d = p.sigma.gcd id
    · exact ⟨0, by simp, by simpa using he, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    · have hlt := refineStep_lt p hd hg he
      have hpos := refineStep_pos p (S := S) hd
      have hgd := g_dvd_refineStep p hd hg
      obtain ⟨n, hn, hiter, hall⟩ := ih _ hlt hpos hgd
      have hgle : p.sigma.gcd id ≤ refineStep p d := Nat.le_of_dvd hpos hgd
      refine ⟨n + 1, by omega, by rw [Function.iterate_succ_apply]; exact hiter, fun k hk => ?_⟩
      cases k with
      | zero => exact ⟨hg, hd, he, by simpa using hlt⟩
      | succ k =>
        have := hall k (by omega)
        simpa only [Function.iterate_succ_apply] using this

/-- `q = min Σ` is a positive multiple of `g`, hence an available initial value. -/
theorem q_initial_multiple (hne : p.sigma.Nonempty) : 0 < p.q ∧ p.sigma.gcd id ∣ p.q :=
  ⟨q_pos p hne, gcd_dvd_q p hne⟩

/-- Starting from `q`, the refinement reaches `g` in at most `q - g` steps. -/
theorem refine_terminates_from_q (hne : p.sigma.Nonempty) :
    ∃ n, n ≤ p.q - p.sigma.gcd id ∧ (refineStep p)^[n] p.q = p.sigma.gcd id := by
  obtain ⟨h1, h2⟩ := q_initial_multiple p hne
  obtain ⟨n, hn, hi, -⟩ := refine_terminates p h1 h2
  exact ⟨n, hn, hi⟩

end SkewCoframeRigidity.Periods
