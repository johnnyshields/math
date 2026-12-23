/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Proper/RedBridgeLists.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Proper.RedInduction
import SkewRestorationClock.Domino.LiftHorizonS
import SkewRestorationClock.Domino.SignedBridge3

/-!
# `lem:red-supply`: list-level facts for the bridge from a context

* `sZ_skewTo`: skewness of a level matrix through signed degree `N` as a list on `ℤ`;
* `cv_zero_of_disjoint`: disjoint translate-reflection spans of two `q`-periodic lists give
  `α ⋆ β = 0` in the convolution of `ℤ/q`;
* `mbar_eq_of_split`: if `Z_{-h}` is `q`-periodic off the class `w` and equals an odd list `α` there,
  its residue mean is `α`.

Sorry-free.
-/

namespace SkewRestorationClock.Proper

open SkewRestorationClock.Domino SkewRestorationClock.Operators PowerSeries

variable {K : Type*} [Field K]

theorem sZ_skewTo {p w : ℕ} (hp : 0 < p) {N : ℤ} {P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    (hskew : LevelSkewTo N p w P) {v : ℤ} (hv : v ≤ N) {c c' : ℤ}
    (hcc : c + c' ≡ (w : ℤ) - v [ZMOD p]) : sZ p P v c = - sZ p P v c' := by
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  have hnnc : (((c % (p : ℤ)).toNat : ℕ) : ℤ) = c % p :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
  have hnnc' : (((c' % (p : ℤ)).toNat : ℕ) : ℤ) = c' % p :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
  have := hskew v (c % (p : ℤ)).toNat (c' % (p : ℤ)).toNat hv (by
    rw [hnnc, hnnc']
    exact ((Int.mod_modEq c p).add (Int.mod_modEq c' p)).trans hcc)
  exact this

theorem cv_zero_of_disjoint [CharZero K] {q : ℕ} [NeZero q] {α β : ℤ → K}
    (hα : ∀ x, α (x + q) = α x) (hβ : ∀ x, β (x + q) = β x)
    (hd : Disjoint (reflSpan α) (reflSpan β)) : cv (zl q α) (zl q β) = 0 := by
  classical
  have hq : 0 < q := NeZero.pos q
  set c : ℤ → K := fun u => ∑ j ∈ Finset.range q, α j * β (u - j) with hc
  have hc1 : c ∈ reflSpan β := by
    have : c = ∑ j ∈ Finset.range q, (α j) • (fun u => β (-(j : ℤ) + u)) := by
      funext u
      simp only [hc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [show -(j : ℤ) + u = u - j by ring]
    rw [this]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨-(j : ℤ), Or.inl rfl⟩)
  have hc2 : c ∈ reflSpan α := by
    have hper : ∀ u, ∀ x, (fun d => α d * β (u - d)) (x + q) = (fun d => α d * β (u - d)) x := by
      intro u x
      simp only [hα]
      rw [show u - (x + q) = (u - x) - q by ring]
      have := hβ ((u - x) - q)
      rw [sub_add_cancel] at this
      rw [← this]
    have : c = ∑ j ∈ Finset.range q, (β j) • (fun u => α (-(j : ℤ) + u)) := by
      funext u
      simp only [hc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have h1 := sum_reflect (F := fun d => α d * β (u - d)) hq (hper u) u
      simp only [sub_sub_cancel] at h1
      rw [← h1]
      exact Finset.sum_congr rfl fun j _ => by
        rw [show -(j : ℤ) + u = u - j by ring]; ring
    rw [this]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨-(j : ℤ), Or.inl rfl⟩)
  have hc0 : c = 0 := Submodule.disjoint_def.1 hd c hc2 hc1
  funext r
  have h1 : cv (zl q α) (zl q β) r = ∑ i : ZMod q, zl q (fun u => α u * β ((r.val : ℤ) - u)) i := by
    unfold cv
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold zl
    have : zl q β (r - i) = β ((r.val : ℤ) - i.val) := by
      have := zl_cast hβ ((r.val : ℤ) - i.val)
      rw [← this]
      congr 1
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    simpa [zl] using congrArg (fun y => α (i.val : ℤ) * y) this
  rw [h1, sum_zl_eq]
  have := congrFun hc0 (r.val : ℤ)
  simpa [hc] using this

theorem mbar_eq_of_split [CharZero K] {p q : ℕ} (hq : 0 < q) (hqp : q ∣ p) (hp : 0 < p)
    {F α : ℤ → K} {w c : ℤ} (hF : ∀ x, F (x + p) = F x) (hFs : ∀ y, F (c - y) = -F y)
    (hα : ∀ x, α (x + q) = α x) (hαsum : ∑ d ∈ Finset.range q, α d = 0)
    (hoff : ∀ y, ¬ y ≡ w [ZMOD q] → F y = α y) (i : ℤ) : mbar p q F i = α i := by
  set u : ℤ → K := fun i => mbar p q F i - α i with hu
  have huper : ∀ x, u (x + q) = u x := fun x => by
    simp only [hu, mbar_periodic hq hqp hF, hα]
  have hshift : ∀ (y : ℤ) (t : ℕ), y + t * q ≡ y [ZMOD q] := fun y t =>
    Int.modEq_iff_dvd.2 ⟨-(t : ℤ), by ring⟩
  have hoffu : ∀ y, ¬ y ≡ w [ZMOD q] → u y = 0 := by
    intro y hy
    have : mbar p q F y = F y := by
      refine mbar_eq_of_periodic hq hqp hp fun t => ?_
      have h1 : ¬ y + t * q ≡ w [ZMOD q] := fun h => hy ((hshift y t).symm.trans h)
      rw [hoff _ h1, hoff _ hy]
      exact per_add_mul (F := α) (c := q) hα y t
    simp only [hu, this, hoff y hy, sub_self]
  have hsumu : ∑ d ∈ Finset.range q, u d = 0 := by
    simp only [hu, Finset.sum_sub_distrib, hαsum, sub_zero]
    exact sum_mbar_eq_zero hq hqp hF hFs
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  set d0 : ℕ := (w % q).toNat with hd0
  have hd0q : d0 < q := by
    have h1 := Int.emod_lt_of_pos w hqZ
    have h2 : 0 ≤ w % q := Int.emod_nonneg _ hqZ.ne'
    omega
  have hd0w : (d0 : ℤ) ≡ w [ZMOD q] := by
    rw [hd0, Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ.ne')]; exact Int.mod_modEq _ _
  have hsingle : ∑ d ∈ Finset.range q, u d = u d0 := by
    refine Finset.sum_eq_single d0 (fun d hd hne => ?_) (fun h => absurd (Finset.mem_range.2 hd0q) h)
    apply hoffu
    intro hdw
    apply hne
    have h1 : (d : ℤ) ≡ d0 [ZMOD q] := hdw.trans hd0w.symm
    have hdq := Finset.mem_range.1 hd
    have e1 : (d : ℤ) % q = d := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hdq)
    have e2 : (d0 : ℤ) % q = d0 := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hd0q)
    have := h1
    unfold Int.ModEq at this
    rw [e1, e2] at this
    exact_mod_cast this
  have hu0 : u d0 = 0 := by rw [← hsingle]; exact hsumu
  by_cases hi : i ≡ w [ZMOD q]
  · have : u i = u d0 := per_eq_of_modEq huper (hi.trans hd0w.symm)
    have h2 : u i = 0 := by rw [this, hu0]
    simpa [hu, sub_eq_zero] using h2
  · have := hoffu i hi
    simpa [hu, sub_eq_zero] using this

end SkewRestorationClock.Proper
