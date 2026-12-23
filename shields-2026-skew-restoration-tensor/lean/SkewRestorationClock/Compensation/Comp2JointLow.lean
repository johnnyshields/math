/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2JointLow.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2JointGridded

/-!
# `lem:joint-transfer`: the class relation at two low gridded pulses

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`, `eq:midpoint`, `eq:joint-pair`): "Compare \((i,j,k)\) and
\((i+g,j-g,k)\) with both pulses low.  Both tests fit for every lift of \(k\)."

For two pulses `y`, `y + g` of the class of `w` and a class `ρ` such that `ρ` and the third class
`σ = w + h + T - y - ρ` are private (not `≡ w`), summing the rows of `Aeq` over the `p / g` lifts of
`ρ` and subtracting the two pulses gives
`∑_a (F_a(ρ) + F_a(σ)) (A_a(y+g) - A_a(y)) = 0` (`JointBlue.classRel`), the term in
`F_a(y+g) - F_a(y)` vanishing by `Freg` (`g ∤ a`) and by `Askew` (`g ∣ a`).

Sorry-free.
-/

namespace SkewRestorationClock.Joint

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Proper

variable {p q g D w h x : ℕ} {T : ℤ} {L U : ℕ} {F A : ℕ → ℤ → LambdaField}

/-- The class sum of `f` over the `p / g` lifts of `x` modulo `p`. -/
noncomputable def csum (p g : ℕ) (f : ℤ → LambdaField) (x : ℤ) : LambdaField :=
  ∑ t ∈ Finset.range (p / g), f (x + (t : ℤ) * g)

theorem csum_add_mul (hg : 0 < g) (hgp : g ∣ p) {f : ℤ → LambdaField} (hf : ∀ x, f (x + p) = f x)
    (x : ℤ) (m : ℤ) : csum p g f (x + m * g) = csum p g f x := by
  have step : ∀ z : ℤ, csum p g f (z + g) = csum p g f z := fun z => by
    unfold csum
    exact sum_cycle_shift hg hgp hf z
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show x + ((k : ℤ) + 1) * g = (x + (k : ℤ) * g) + g by ring, step, ih]
  | pred k ih =>
    have h2 := step (x + (-(k : ℤ) - 1) * g)
    rw [show x + (-(k : ℤ) - 1) * g + g = x + (-(k : ℤ)) * g by ring] at h2
    rw [← h2]
    exact ih

/-- `F_a` is constant along a private class. -/
theorem _root_.SkewRestorationClock.Domino.JointBase.F_const
    (b : JointBase p q g D w h x T L U F) {a : ℕ} (ha : a ≤ L) {y : ℤ}
    (hy : ¬ y ≡ (w : ℤ) [ZMOD g]) (t : ℕ) : F a (y + (t : ℤ) * g) = F a y := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hy' : ¬ y + (t : ℤ) * g ≡ (w : ℤ) [ZMOD g] := by
      intro h1
      apply hy
      have : y + (t : ℤ) * g ≡ y [ZMOD g] := Int.modEq_iff_dvd.2 ⟨-(t : ℤ), by ring⟩
      exact this.symm.trans h1
    have := b.Freg a ha (y + (t : ℤ) * g) (fun hs => hy' hs.1)
    rw [show y + ((t + 1 : ℕ) : ℤ) * g = y + (t : ℤ) * g + g by push_cast; ring, this, ih]

theorem _root_.SkewRestorationClock.Domino.JointBase.F_const_neg
    (b : JointBase p q g D w h x T L U F) {a : ℕ} (ha : a ≤ L) {y : ℤ}
    (hy : ¬ y ≡ (w : ℤ) [ZMOD g]) (t : ℕ) : F a (y - (t : ℤ) * g) = F a y := by
  have hy' : ¬ y - (t : ℤ) * g ≡ (w : ℤ) [ZMOD g] := by
    intro h1
    apply hy
    have : y - (t : ℤ) * g ≡ y [ZMOD g] := Int.modEq_iff_dvd.2 ⟨(t : ℤ), by ring⟩
    exact this.symm.trans h1
  have := b.F_const ha hy' t
  rw [show y - (t : ℤ) * g + (t : ℤ) * g = y by ring] at this
  exact this.symm

/-- **The class relation at two low gridded pulses** (`eq:midpoint`, summed over the lifts of the
class `ρ`; the third class `σ = w + h + T - y - ρ`).  For `ρ`, `σ` private,
`∑_a (F_a(ρ) + F_a(σ)) (A_a(y + g) - A_a(y)) = 0`. -/
theorem JointBlue.classRel [CharZero LambdaField] (d : JointBlue p q g D w h x T L U F A)
    (hg : 0 < g) (hhwg : (h : ℤ) ≡ w [ZMOD g]) {y : ℤ} (hy : y ≡ (w : ℤ) [ZMOD g]) (hy0 : 0 ≤ y)
    (hyL : y + g ≤ L + T) (hyp : y + g < p) {ρ : ℤ} (hρ : ¬ ρ ≡ (w : ℤ) [ZMOD g])
    (hσ : ¬ ((w : ℤ) + h + T - y - ρ) ≡ (w : ℤ) [ZMOD g]) :
    ∑ a ∈ Finset.range (L + 1),
      (F a ρ + F a ((w : ℤ) + h + T - y - ρ)) * (A a (y + g) - A a y) = 0 := by
  classical
  have b := d.base
  have hgp : g ∣ p := b.hgD.trans b.hDp
  have hnpos : 0 < p / g := Nat.div_pos (Nat.le_of_dvd b.hp hgp) hg
  have hn0 : ((p / g : ℕ) : LambdaField) ≠ 0 := Nat.cast_ne_zero.2 hnpos.ne'
  set n := p / g with hn
  set σ0 : ℤ → ℤ := fun i => (w : ℤ) + h + T - i - ρ with hσ0
  have hσg : σ0 (y + g) = σ0 y + (-1 : ℤ) * g := by simp only [hσ0]; ring
  have hσ' : ¬ σ0 (y + g) ≡ (w : ℤ) [ZMOD g] := by
    rw [hσg]
    intro h1
    apply hσ
    have : σ0 y + (-1 : ℤ) * g ≡ σ0 y [ZMOD g] := Int.modEq_iff_dvd.2 ⟨1, by ring⟩
    exact this.symm.trans h1
  have hAper : ∀ a z, A a (z + p) = A a z := d.Aper
  -- the row sum of `Aeq` over the lifts of `ρ`
  have row : ∀ i : ℤ, 0 ≤ i → i ≤ L + T → i < p → ¬ σ0 i ≡ (w : ℤ) [ZMOD g] →
      ∑ a ∈ Finset.range (L + 1),
        (F a i * (∑ t ∈ Finset.range n, A a (ρ + (t : ℤ) * g) +
            ∑ t ∈ Finset.range n, A a (σ0 i - (t : ℤ) * g)) +
          (n : LambdaField) * (F a ρ + F a (σ0 i)) * A a i +
          F a ρ * ∑ t ∈ Finset.range n, A a (σ0 i - (t : ℤ) * g) +
          F a (σ0 i) * ∑ t ∈ Finset.range n, A a (ρ + (t : ℤ) * g)) = 0 := by
    intro i hi0 hiL hip hσi
    have h0 : ∑ t ∈ Finset.range n, ∑ a ∈ Finset.range (L + 1),
        ysymZ (F a) (A a) i (ρ + (t : ℤ) * g) (σ0 i - (t : ℤ) * g) = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      refine d.Aeq i (ρ + (t : ℤ) * g) (σ0 i - (t : ℤ) * g) hi0 hiL hip ?_
      have : i + (ρ + (t : ℤ) * g) + (σ0 i - (t : ℤ) * g) = (w : ℤ) + h + T := by
        simp only [hσ0]; ring
      rw [this]
    rw [Finset.sum_comm] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun a ha => ?_
    have haL : a ≤ L := by have := Finset.mem_range.1 ha; omega
    have e1 : ∀ t ∈ Finset.range n, F a (ρ + (t : ℤ) * g) = F a ρ := fun t _ => b.F_const haL hρ t
    have e2 : ∀ t ∈ Finset.range n, F a (σ0 i - (t : ℤ) * g) = F a (σ0 i) :=
      fun t _ => b.F_const_neg haL hσi t
    have e3 : ∀ t ∈ Finset.range n, ysymZ (F a) (A a) i (ρ + (t : ℤ) * g) (σ0 i - (t : ℤ) * g) =
        F a i * (A a (ρ + (t : ℤ) * g) + A a (σ0 i - (t : ℤ) * g)) +
        F a ρ * (A a i + A a (σ0 i - (t : ℤ) * g)) +
        F a (σ0 i) * (A a i + A a (ρ + (t : ℤ) * g)) := by
      intro t ht
      unfold ysymZ
      rw [e1 t ht, e2 t ht]
    rw [Finset.sum_congr rfl e3]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    ring
  have hy0' := row y hy0 (by omega) (by omega) hσ
  have hy1' := row (y + g) (by omega) hyL hyp hσ'
  -- the two class sums of the third class agree
  have hS : ∀ a, ∑ t ∈ Finset.range n, A a (σ0 (y + g) - (t : ℤ) * g) =
      ∑ t ∈ Finset.range n, A a (σ0 y - (t : ℤ) * g) := by
    intro a
    have h1 := sum_neg_cycle hg hgp (hAper a) (σ0 (y + g))
    have h2 := sum_neg_cycle hg hgp (hAper a) (σ0 y)
    have h3 := csum_add_mul hg hgp (hAper a) (σ0 y) (-1)
    unfold csum at h3
    rw [← hσg] at h3
    rw [h1, h2]
    exact h3
  have hFσ : ∀ a, a ≤ L → F a (σ0 (y + g)) = F a (σ0 y) := by
    intro a ha
    have h1 := b.F_const_neg ha hσ 1
    have e : σ0 y + (-1 : ℤ) * g = σ0 y - ((1 : ℕ) : ℤ) * g := by push_cast; ring
    rw [hσg, e]
    exact h1
  have hdiff : ∑ a ∈ Finset.range (L + 1),
      ((F a (y + g) - F a y) * (∑ t ∈ Finset.range n, A a (ρ + (t : ℤ) * g) +
          ∑ t ∈ Finset.range n, A a (σ0 y - (t : ℤ) * g)) +
        (n : LambdaField) * (F a ρ + F a (σ0 y)) * (A a (y + g) - A a y)) = 0 := by
    rw [← sub_eq_zero.2 (hy1'.trans hy0'.symm)]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have haL : a ≤ L := by have := Finset.mem_range.1 ha; omega
    rw [hS a, hFσ a haL]
    ring
  -- the term in `F_a(y+g) - F_a(y)` vanishes
  have hz : ∀ a ∈ Finset.range (L + 1),
      (F a (y + g) - F a y) * (∑ t ∈ Finset.range n, A a (ρ + (t : ℤ) * g) +
          ∑ t ∈ Finset.range n, A a (σ0 y - (t : ℤ) * g)) = 0 := by
    intro a ha
    have haL : a ≤ L := by have := Finset.mem_range.1 ha; omega
    by_cases hga : (g : ℤ) ∣ (a : ℤ)
    · -- `Askew` reflects the class `ρ` onto the class `σ`
      set κ : ℤ := (w : ℤ) + T + a - ρ with hκ
      have hsk : ∀ t : ℕ, A a (ρ + (t : ℤ) * g) = - A a (κ - (t : ℤ) * g) := by
        intro t
        refine d.Askew a _ _ ?_
        have : ρ + (t : ℤ) * g + (κ - (t : ℤ) * g) = (w : ℤ) + (T + a) := by simp only [hκ]; ring
        rw [this]
      have hκσ : (g : ℤ) ∣ κ - σ0 y := by
        have e1 := Int.modEq_iff_dvd.1 hy
        have e2 := Int.modEq_iff_dvd.1 hhwg
        have e : κ - σ0 y = (a : ℤ) + (y - h) := by simp only [hκ, hσ0]; ring
        rw [e]
        refine dvd_add hga ?_
        have : (y : ℤ) - h = -((w - y) ) + (w - h) := by ring
        rw [this]
        exact dvd_add (dvd_neg.2 e1) e2
      obtain ⟨m, hm⟩ := hκσ
      have h1 := sum_neg_cycle hg hgp (hAper a) κ
      have h2 := sum_neg_cycle hg hgp (hAper a) (σ0 y)
      have h3 := csum_add_mul hg hgp (hAper a) (σ0 y) m
      unfold csum at h3
      rw [show σ0 y + m * (g : ℤ) = κ by linarith] at h3
      have hρs : ∑ t ∈ Finset.range n, A a (ρ + (t : ℤ) * g) =
          - ∑ t ∈ Finset.range n, A a (κ - (t : ℤ) * g) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun t _ => hsk t
      rw [hρs, h1, h2, h3]
      ring
    · have : F a (y + g) = F a y := by
        refine b.Freg a haL y fun hs => hga ?_
        have e1 := Int.modEq_iff_dvd.1 hy
        have e2 := Int.modEq_iff_dvd.1 hhwg
        have e3 := Int.modEq_iff_dvd.1 hs.2
        have e : (a : ℤ) = (((w : ℤ) - y) - ((w : ℤ) - h)) - (((h : ℤ) - a) - y) := by ring
        rw [e]
        exact dvd_sub (dvd_sub e1 e2) e3
      rw [this]; ring
  have hsum := hdiff
  rw [Finset.sum_add_distrib, Finset.sum_eq_zero hz, zero_add] at hsum
  have h5 : (n : LambdaField) * ∑ a ∈ Finset.range (L + 1),
      (F a ρ + F a (σ0 y)) * (A a (y + g) - A a y) = 0 := by
    rw [Finset.mul_sum]
    rw [← hsum]
    exact Finset.sum_congr rfl fun a _ => by ring
  exact (mul_eq_zero.1 h5).resolve_left hn0

theorem natMod_eq_iff (hg : 0 < g) {r : ℕ} (hr : r < g) {z : ℤ} :
    (r : ℤ) ≡ z [ZMOD g] ↔ r = (z % (g : ℤ)).toNat := by
  have hgZ : (0 : ℤ) < g := by exact_mod_cast hg
  have h1 : (r : ℤ) % g = r := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr)
  have h2 : ((z % (g : ℤ)).toNat : ℤ) = z % g := Int.toNat_of_nonneg (Int.emod_nonneg _ hgZ.ne')
  unfold Int.ModEq
  rw [h1]
  constructor
  · intro h
    have : (r : ℤ) = ((z % (g : ℤ)).toNat : ℤ) := by rw [h2]; exact h
    exact_mod_cast this
  · intro h
    rw [h]; exact h2.symm ▸ rfl

/-- **Lift independence at a gridded first argument, for two low pulses**: for `y ≡ w` with `y` and
`y + g` pulses of `Aeq`, `∑_a (F̄_a(u) + F̄_a(v)) (A_a(y+g) - A_a(y)) = 0`
(`u ≡ w`, `v ≡ T`; the means over the classes).  Summing `JointBlue.classRel` over the classes
`ρ ∉ {w, T}` and using that the class means of the skew list `F_a` sum to zero. -/
theorem JointBlue.griddedLift_step [CharZero LambdaField] (d : JointBlue p q g D w h x T L U F A)
    (hg : 0 < g) (hhwg : (h : ℤ) ≡ w [ZMOD g]) (hT : ¬ T ≡ (w : ℤ) [ZMOD g]) {y : ℤ}
    (hy : y ≡ (w : ℤ) [ZMOD g]) (hy0 : 0 ≤ y) (hyL : y + g ≤ L + T) (hyp : y + g < p) {u v : ℤ}
    (hu : u ≡ (w : ℤ) [ZMOD g]) (hv : v ≡ T [ZMOD g]) :
    ∑ a ∈ Finset.range (L + 1),
      (mbar p g (F a) u + mbar p g (F a) v) * (A a (y + g) - A a y) = 0 := by
  classical
  have b := d.base
  have hgp : g ∣ p := b.hgD.trans b.hDp
  have hgZ : (0 : ℤ) < g := by exact_mod_cast hg
  set Δ : ℕ → LambdaField := fun a => A a (y + g) - A a y with hΔ
  set m : ℕ → ℤ → LambdaField := fun a => mbar p g (F a) with hm
  have hmper : ∀ a, a ≤ L → ∀ z, m a (z + g) = m a z := fun a _ z =>
    mbar_periodic hg hgp (b.Fper a) z
  have hmeq : ∀ a, a ≤ L → ∀ {z z' : ℤ}, z ≡ z' [ZMOD g] → m a z = m a z' := fun a ha z z' hz =>
    per_eq_of_modEq (hmper a ha) hz
  have hmF : ∀ a, a ≤ L → ∀ {ρ : ℤ}, ¬ ρ ≡ (w : ℤ) [ZMOD g] → m a ρ = F a ρ := fun a ha ρ hρ =>
    mbar_eq_of_periodic hg hgp b.hp (fun t => b.F_const ha hρ t)
  have hsum0 : ∀ a, a ≤ L → ∑ r ∈ Finset.range g, m a (r : ℤ) = 0 := fun a ha =>
    sum_mbar_eq_zero hg hgp (b.Fper a) (c := (w : ℤ) + ((h : ℤ) - a)) (fun z =>
      b.Fskew a ha _ _ (by rw [show (w : ℤ) + ((h : ℤ) - a) - z + z = (w : ℤ) + ((h : ℤ) - a)
        by ring]))
  have hrefl : ∀ a, a ≤ L → ∑ r ∈ Finset.range g, m a ((w : ℤ) + T - r) = 0 := by
    intro a ha
    rw [sum_reflect hg (hmper a ha) ((w : ℤ) + T)]
    exact hsum0 a ha
  set E : ℕ → LambdaField := fun r =>
    ∑ a ∈ Finset.range (L + 1), (m a (r : ℤ) + m a ((w : ℤ) + T - r)) * Δ a with hE
  set rw_ : ℕ := ((w : ℤ) % (g : ℤ)).toNat with hrw
  set rT : ℕ := (T % (g : ℤ)).toNat with hrT
  have hrw_lt : rw_ < g := by
    have := Int.emod_lt_of_pos (w : ℤ) hgZ
    have h0 := Int.emod_nonneg (w : ℤ) hgZ.ne'
    omega
  have hrT_lt : rT < g := by
    have := Int.emod_lt_of_pos T hgZ
    have h0 := Int.emod_nonneg T hgZ.ne'
    omega
  have hrw_cong : (rw_ : ℤ) ≡ (w : ℤ) [ZMOD g] := (natMod_eq_iff hg hrw_lt).2 rfl
  have hrT_cong : (rT : ℤ) ≡ T [ZMOD g] := (natMod_eq_iff hg hrT_lt).2 rfl
  have hne : rw_ ≠ rT := by
    intro h1
    apply hT
    have := hrT_cong
    rw [← h1] at this
    exact this.symm.trans hrw_cong
  -- vanishing of `E r` away from the two special classes
  have hEzero : ∀ r ∈ Finset.range g, r ≠ rw_ → r ≠ rT → E r = 0 := by
    intro r hr h1 h2
    have hr' := Finset.mem_range.1 hr
    have hrw' : ¬ (r : ℤ) ≡ (w : ℤ) [ZMOD g] := fun hc => h1 ((natMod_eq_iff hg hr').1 hc)
    have hrT' : ¬ (r : ℤ) ≡ T [ZMOD g] := fun hc => h2 ((natMod_eq_iff hg hr').1 hc)
    have hσ : ¬ ((w : ℤ) + h + T - y - r) ≡ (w : ℤ) [ZMOD g] := by
      intro hc
      apply hrT'
      have e1 := Int.modEq_iff_dvd.1 hc
      have e2 := Int.modEq_iff_dvd.1 hy
      have e3 := Int.modEq_iff_dvd.1 hhwg
      refine Int.modEq_iff_dvd.2 ?_
      have : T - (r : ℤ) = -((w : ℤ) - ((w : ℤ) + h + T - y - r)) + ((w : ℤ) - h) -
          ((w : ℤ) - y) := by ring
      rw [this]
      exact dvd_sub (dvd_add (dvd_neg.2 e1) e3) e2
    have key := JointBlue.classRel d hg hhwg hy hy0 hyL hyp hrw' hσ
    rw [← key]
    refine Finset.sum_congr rfl fun a ha => ?_
    have haL : a ≤ L := by have := Finset.mem_range.1 ha; omega
    have c1 : m a (r : ℤ) = F a r := hmF a haL hrw'
    have c2 : m a ((w : ℤ) + T - r) = F a ((w : ℤ) + h + T - y - r) := by
      rw [← hmF a haL hσ]
      refine hmeq a haL ?_
      refine Int.modEq_iff_dvd.2 ?_
      have e2 := Int.modEq_iff_dvd.1 hy
      have e3 := Int.modEq_iff_dvd.1 hhwg
      have : ((w : ℤ) + h + T - y - r) - ((w : ℤ) + T - r) = (h - w) + (w - y) := by ring
      rw [this]
      exact dvd_add (by simpa using dvd_neg.2 e3) e2
    simp only [hΔ]
    rw [c1, c2]
  have hEw : E rw_ = ∑ a ∈ Finset.range (L + 1),
      (mbar p g (F a) u + mbar p g (F a) v) * (A a (y + g) - A a y) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have haL : a ≤ L := by have := Finset.mem_range.1 ha; omega
    simp only [hΔ, hm]
    rw [show mbar p g (F a) (rw_ : ℤ) = mbar p g (F a) u from hmeq a haL (hrw_cong.trans hu.symm),
      show mbar p g (F a) ((w : ℤ) + T - rw_) = mbar p g (F a) v from hmeq a haL (by
        refine Int.modEq_iff_dvd.2 ?_
        have e1 := Int.modEq_iff_dvd.1 hrw_cong
        have e2 := Int.modEq_iff_dvd.1 hv
        have : v - ((w : ℤ) + T - rw_) = (v - T) + ((rw_ : ℤ) - w) := by ring
        rw [this]
        exact dvd_add (by simpa using (Int.modEq_iff_dvd.1 hv.symm))
          (by simpa using (Int.modEq_iff_dvd.1 hrw_cong.symm)))]
  have hET : E rT = ∑ a ∈ Finset.range (L + 1),
      (mbar p g (F a) u + mbar p g (F a) v) * (A a (y + g) - A a y) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have haL : a ≤ L := by have := Finset.mem_range.1 ha; omega
    simp only [hΔ, hm]
    have c1 : mbar p g (F a) (rT : ℤ) = mbar p g (F a) v := hmeq a haL (hrT_cong.trans hv.symm)
    have c2 : mbar p g (F a) ((w : ℤ) + T - rT) = mbar p g (F a) u := by
      refine hmeq a haL ?_
      refine Int.modEq_iff_dvd.2 ?_
      have e1 := Int.modEq_iff_dvd.1 hrT_cong
      have e2 := Int.modEq_iff_dvd.1 hu
      have : u - ((w : ℤ) + T - rT) = (u - w) + ((rT : ℤ) - T) := by ring
      rw [this]
      exact dvd_add (by simpa using dvd_neg.2 e2) (by simpa using dvd_neg.2 e1)
    rw [c1, c2]
    ring
  have htot : ∑ r ∈ Finset.range g, E r = 0 := by
    simp only [hE]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a ha => ?_
    have haL : a ≤ L := by have := Finset.mem_range.1 ha; omega
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hsum0 a haL, hrefl a haL]
    ring
  have hsplit := Finset.sum_eq_add rw_ rT hne (fun c hc hc2 => hEzero c hc hc2.1 hc2.2)
    (fun h => absurd (Finset.mem_range.2 hrw_lt) h) (fun h => absurd (Finset.mem_range.2 hrT_lt) h)
  rw [hsplit, hEw, hET] at htot
  exact add_self_eq_zero.1 htot

end SkewRestorationClock.Joint
