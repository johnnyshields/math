/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Joint/BluePriv.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Joint.FirstArg

/-!
# `lem:joint-transfer`: the private first argument for the `B₀` test

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`): "For private `j` the difference of `K(j;i,k)` between two lifts of `j` sums to
zero over `i mod g` with `k` determined, by skewness of the red means. ... The difference therefore
vanishes also with a gridded partner."

`JointBase.mbar_eq_good`: the residue mean of a red level is the level itself at a private argument.
`JointBlue.priv_first_arg`: for a private `i` and partners `j, k` with
`i + j + k ≡ w + h + T (mod g)` (residues arbitrary), `∑_a (F̄_a(j) + F̄_a(k)) (A_a(i+g) - A_a(i)) = 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Joint

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries
  SkewRestorationClock.Proper SkewRestorationClock.Domino

variable {p q g D w h x : ℕ} {T : ℤ} {L U : ℕ} {F A : ℕ → ℤ → LambdaField}

/-- The red level agrees with its residue mean at a private argument. -/
theorem mbar_eq_good (b : JointBase p q g D w h x T L U F) (hg : 0 < g) {a : ℕ} (ha : a ≤ L)
    {y : ℤ} (hy : ¬ y ≡ (w : ℤ) [ZMOD g]) : mbar p g (F a) y = F a y := by
  have hgp : g ∣ p := b.hgD.trans b.hDp
  refine mbar_eq_of_periodic hg hgp b.hp fun t => ?_
  have hS : ∀ z : ℤ, ¬ z ≡ (w : ℤ) [ZMOD g] ↔ ¬ (z + g) ≡ (w : ℤ) [ZMOD g] := by
    intro z
    have : z + g ≡ z [ZMOD g] := by simpa using Int.modEq_add_self z g
    exact ⟨fun h1 h2 => h1 (this.symm.trans h2), fun h1 h2 => h1 (this.trans h2)⟩
  exact per_int_mul (S := fun z => ¬ z ≡ (w : ℤ) [ZMOD g]) hS
    (fun z hz => b.Freg a ha z (fun hs => hz hs.1)) hy t

/-- **The private first argument** (lift independence of the combination at a private slot, with
the residue means of the partners, gridded partners allowed). -/
theorem JointBlue.priv_first_arg [CharZero LambdaField] (d : JointBlue p q g D w h x T L U F A)
    (hg : 0 < g) {i j k : ℤ} (hi : ¬ i ≡ (w : ℤ) [ZMOD g])
    (hs : i + j + k ≡ (w : ℤ) + h + T [ZMOD g]) :
    ∑ a ∈ Finset.range (L + 1),
      (mbar p g (F a) j + mbar p g (F a) k) * (A a (i + g) - A a i) = 0 := by
  have b := d.base
  have hgp : g ∣ p := b.hgD.trans b.hDp
  have hp := b.hp
  set σ : ℤ := (w : ℤ) + h + T - i with hσ
  set c : ℤ → LambdaField := fun r => ∑ a ∈ Finset.range (L + 1),
    (mbar p g (F a) r + mbar p g (F a) (σ - r)) * (A a (i + g) - A a i) with hc
  have hmb : ∀ a, ∀ x : ℤ, mbar p g (F a) (x + g) = mbar p g (F a) x := fun a x =>
    mbar_periodic hg hgp (b.Fper a) x
  have hmbm : ∀ a, ∀ x y : ℤ, x ≡ y [ZMOD g] → mbar p g (F a) x = mbar p g (F a) y := fun a x y h =>
    per_eq_of_modEq (hmb a) h
  have hper : ∀ r, c (r + g) = c r := by
    intro r
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hmb a r, hmbm a (σ - (r + g)) (σ - r) (by
      refine Int.modEq_iff_dvd.2 ⟨1, ?_⟩; ring)]
  have hsym : ∀ r, c (σ - r) = c r := by
    intro r
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show σ - (σ - r) = r by ring, add_comm]
  have hsum : ∑ r ∈ Finset.range g, c (r : ℤ) = 0 := by
    simp only [hc]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a ha => ?_
    have haL : a ≤ L := by have := Finset.mem_range.1 ha; omega
    have hsk : ∀ y : ℤ, F a (((w : ℤ) + h - a) - y) = - F a y := fun y =>
      b.Fskew a haL _ _ (by rw [show (w : ℤ) + h - a - y + y = (w : ℤ) + ((h : ℤ) - a) by ring])
    have z1 := sum_mbar_eq_zero hg hgp (b.Fper a) hsk
    have z2 : ∑ r ∈ Finset.range g, mbar p g (F a) (σ - (r : ℤ)) =
        ∑ r ∈ Finset.range g, mbar p g (F a) (r : ℤ) :=
      sum_reflect hg (hmb a) σ
    simp only [← Finset.sum_mul, Finset.sum_add_distrib, z1, z2, add_zero, zero_mul]
  have hpriv : ∀ r : ℤ, ¬ r ≡ (w : ℤ) [ZMOD g] → ¬ σ - r ≡ (w : ℤ) [ZMOD g] → c r = 0 := by
    intro r hr1 hr2
    have hGood : ∀ y : ℤ, ¬ (y + g) ≡ (w : ℤ) [ZMOD g] ↔ ¬ y ≡ (w : ℤ) [ZMOD g] := by
      intro y
      have : y + g ≡ y [ZMOD g] := by simpa using Int.modEq_add_self y g
      exact ⟨fun h1 h2 => h1 (this.trans h2), fun h1 h2 => h1 (this.symm.trans h2)⟩
    have hL1 := lift_indep_private (K := LambdaField) (p := p) (g := g) (Λ := (L : ℤ) + T)
      (s := (w : ℤ) + h + T) (L := L + 1) (F := F) (A := A)
      (Good := fun y => ¬ y ≡ (w : ℤ) [ZMOD g]) hp hg hgp b.hLg hGood
      (fun a ha y hy => b.Freg a (by omega) y (fun hs => hy hs.1)) d.Aper
      (by
        intro i' j' k' hsum hi' hj' hk' ⟨k'', hk'', h0, hΛ⟩
        have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
        set kk : ℤ := k'' % (p : ℤ) with hkk
        have hkk0 : 0 ≤ kk := Int.emod_nonneg _ hpZ.ne'
        have hkkp : kk < p := Int.emod_lt_of_pos _ hpZ
        have hkkle : kk ≤ k'' := by
          have := Int.emod_add_mul_ediv k'' p
          have h2 : 0 ≤ k'' / (p : ℤ) := Int.ediv_nonneg h0 hpZ.le
          nlinarith
        have hkm : kk ≡ k' [ZMOD p] := (Int.mod_modEq k'' p).trans hk''.symm
        have h1 := d.Aeq kk i' j' hkk0 (by linarith) hkkp (by
          have := (hkm.add_right i').add_right j'
          refine this.trans ?_
          rw [show k' + i' + j' = i' + j' + k' by ring]; exact hsum)
        rw [← h1]
        refine Finset.sum_congr rfl fun a _ => ?_
        have f1 : F a kk = F a k' := per_eq_of_modEq (b.Fper a) hkm
        have f2 : A a kk = A a k' := per_eq_of_modEq (d.Aper a) hkm
        unfold ysymZ
        rw [f1, f2]; ring)
      (i := i) (j := r) (k := σ - r) (by rw [show i + r + (σ - r) = (w : ℤ) + h + T by rw [hσ]; ring])
      hi hr1 hr2
    refine (Finset.sum_congr rfl fun a ha => ?_).trans hL1
    have haL : a ≤ L := by have := Finset.mem_range.1 ha; omega
    rw [mbar_eq_good b hg haL hr1, mbar_eq_good b hg haL hr2]
  have hall := zero_of_sum_sym (w := (w : ℤ)) hg σ c hper hsym hsum hpriv
  have := hall j
  simp only [hc] at this
  have hk : k ≡ σ - j [ZMOD g] := by
    refine Int.modEq_iff_dvd.2 ?_
    have h6 := Int.modEq_iff_dvd.1 hs
    have h7 : (σ - j) - k = (w : ℤ) + h + T - (i + j + k) := by rw [hσ]; ring
    rw [h7]; exact h6
  rw [← this]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hmbm a k (σ - j) hk]

end SkewRestorationClock.Joint
