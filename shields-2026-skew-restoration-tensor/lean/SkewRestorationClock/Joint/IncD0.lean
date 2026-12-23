/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Joint/IncD0.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Joint.IncGen

/-!
# `lem:joint-transfer`: period `gcd(x, p)` of the tested list at the private ends

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`): "At `i = ℓ` the leading coefficient is `θ_x`, and the higher reaches have
period `d_*` by descent.  Summation on `x`-orbits gives period `d_0` for the current list there."

`period_d0_of_inc`: from `E(h + x, j) = 0` at the private ends (`j ≢ w`, `j ≢ T` modulo `g`),
`A_0` has period `gcd(x, p)` at the private ends (`Proper.G_period_of_active` with the single
shift `x`).  `Ahigh_mul`: the higher levels have every integer multiple of `D` as period.

Sorry-free.
-/

namespace SkewRestorationClock.Joint

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries
  SkewRestorationClock.Proper SkewRestorationClock.Domino

variable {p q g D w h x : ℕ} {T : ℤ} {L U : ℕ} {F A : ℕ → ℤ → LambdaField}

theorem Ahigh_mul (hgD : g ∣ D)
    (Ahigh : ∀ a : ℕ, 1 ≤ a → a ≤ L → ∀ y : ℤ, ¬ SimEnd g w (T + a) y → A a (y + D) = A a y)
    {a : ℕ} (h1 : 1 ≤ a) (h2 : a ≤ L) {y : ℤ} (hy : ¬ SimEnd g w (T + a) y) (k : ℤ) :
    A a (y + k * D) = A a y := by
  refine per_int_mul (S := fun z => ¬ SimEnd g w (T + a) z) (fun z => ?_)
    (fun z hz => Ahigh a h1 h2 z hz) hy k
  have e : z + D ≡ z [ZMOD g] := by
    refine Int.modEq_iff_dvd.2 ?_
    have : (g : ℤ) ∣ D := by exact_mod_cast hgD
    simpa using dvd_neg.2 this
  constructor
  · rintro h1 ⟨h2, h3⟩; exact h1 ⟨e.symm.trans h2, e.symm.trans h3⟩
  · rintro h1 ⟨h2, h3⟩; exact h1 ⟨e.trans h2, e.trans h3⟩

theorem period_d0_of_inc [CharZero LambdaField] (b : JointBase p q g D w h x T L U F)
    (hhwg : (h : ℤ) ≡ w [ZMOD g])
    (Aper : ∀ (a : ℕ) (y : ℤ), A a (y + p) = A a y)
    (Ahigh : ∀ a : ℕ, 1 ≤ a → a ≤ L → ∀ y : ℤ, ¬ SimEnd g w (T + a) y → A a (y + D) = A a y)
    (hinc : ∀ j : ℤ, ¬ j ≡ (w : ℤ) [ZMOD g] → ¬ j ≡ T [ZMOD g] →
      incE p g h L F A ((h : ℤ) + x) j = 0) :
    ∀ j : ℤ, ¬ j ≡ (w : ℤ) [ZMOD g] → ¬ j ≡ T [ZMOD g] →
      A 0 (j + (Nat.gcd x p : ℕ)) = A 0 j := by
  classical
  have hgD := b.hgD
  have hDp := b.hDp
  have hp := b.hp
  have hDpos : 0 < D := Nat.pos_of_dvd_of_pos hDp hp
  have hg : 0 < g := Nat.pos_of_dvd_of_pos hgD hDpos
  have hgp : g ∣ p := hgD.trans hDp
  have hDx := dvd_x_base b
  set d0 : ℕ := Nat.gcd x p with hd0
  have hDd0 : D ∣ d0 := Nat.dvd_gcd hDx hDp
  obtain ⟨e0, he0⟩ : (D : ℤ) ∣ (d0 : ℤ) := by exact_mod_cast hDd0
  have hgd0 : (g : ℤ) ∣ (d0 : ℤ) := ⟨e0 * (D / g : ℕ), by
    obtain ⟨c, hc⟩ := hgD
    rw [he0]; rw [hc, Nat.mul_div_cancel_left _ hg]; push_cast; ring⟩
  set R : ℕ → ℤ → LambdaField := fun a y => F a y - mbar p g (F a) y with hR
  set Priv : ℤ → Prop := fun j => ¬ j ≡ (w : ℤ) [ZMOD g] ∧ ¬ j ≡ T [ZMOD g] with hPrivdef
  have hPriv : ∀ j m : ℤ, (g : ℤ) ∣ m → (Priv (j + m) ↔ Priv j) := by
    intro j m hm
    have e : j + m ≡ j [ZMOD g] := (Int.modEq_iff_dvd.2 (by simpa using hm)).symm
    simp only [hPrivdef]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 (e.trans h), fun h => h2 (e.trans h)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 (e.symm.trans h), fun h => h2 (e.symm.trans h)⟩
  have hθx : R 0 ((h : ℤ) + x) ≠ 0 := by
    have hm := mbar_zero_base b hg hhwg (x : ℤ) (by exact_mod_cast hg.le.trans_eq rfl |> fun _ =>
      (Int.natCast_dvd_natCast.2 (hgD.trans hDx)))
    simp only [hR, hm, sub_zero]
    exact b.hθx.2
  set Rem : ℤ → ℤ → LambdaField := fun n j =>
    ∑ a ∈ (Finset.range (L + 1)).erase 0, if g ∣ a then
      R a ((h : ℤ) + n) * (A a j - A a (j + n + a)) else 0 with hRem
  have hgen1 : (d0 : ℤ) ∈ AddSubgroup.closure (insert (p : ℤ)
      {n : ℤ | 0 < n ∧ n < p ∧ (if n = (x : ℤ) then R 0 ((h : ℤ) + x) else 0) ≠ 0 ∧
        (d0 : ℤ) ∣ n}) := by
    have hxmem : (x : ℤ) ∈ {n : ℤ | 0 < n ∧ n < p ∧
        (if n = (x : ℤ) then R 0 ((h : ℤ) + x) else 0) ≠ 0 ∧ (d0 : ℤ) ∣ n} := by
      refine ⟨by exact_mod_cast b.hx, by have := b.hxh; exact_mod_cast (by omega : x < p),
        by simpa using hθx, ?_⟩
      exact_mod_cast Nat.gcd_dvd_left x p
    have hB := Int.gcd_eq_gcd_ab (x : ℤ) (p : ℤ)
    have e : (d0 : ℤ) = (x : ℤ) * Int.gcdA x p + (p : ℤ) * Int.gcdB x p := by
      rw [hd0]; simpa [Int.gcd_natCast_natCast] using hB
    have hxS : (x : ℤ) ∈ AddSubgroup.closure (insert (p : ℤ)
        {n : ℤ | 0 < n ∧ n < p ∧ (if n = (x : ℤ) then R 0 ((h : ℤ) + x) else 0) ≠ 0 ∧
          (d0 : ℤ) ∣ n}) := AddSubgroup.subset_closure (Or.inr hxmem)
    have hpS : (p : ℤ) ∈ AddSubgroup.closure (insert (p : ℤ)
        {n : ℤ | 0 < n ∧ n < p ∧ (if n = (x : ℤ) then R 0 ((h : ℤ) + x) else 0) ≠ 0 ∧
          (d0 : ℤ) ∣ n}) := AddSubgroup.subset_closure (Or.inl rfl)
    have k1 := AddSubgroup.zsmul_mem _ hxS (Int.gcdA x p)
    have k2 := AddSubgroup.zsmul_mem _ hpS (Int.gcdB x p)
    rw [smul_eq_mul] at k1 k2
    have k3 := AddSubgroup.add_mem _ k1 k2
    rw [show Int.gcdA x p * (x : ℤ) + Int.gcdB x p * (p : ℤ) =
      (x : ℤ) * Int.gcdA x p + (p : ℤ) * Int.gcdB x p by ring, ← e] at k3
    exact k3
  intro j hj1 hj2
  refine G_period_of_active (K := LambdaField) (p := p) (q := g) (d := d0) hp (A 0)
    (fun y => Aper 0 y) Priv hPriv (fun n => if n = (x : ℤ) then R 0 ((h : ℤ) + x) else 0) Rem
    ?_ hgd0 (by exact_mod_cast hgp) ?_ hgen1 (j := j) ⟨hj1, hj2⟩
  · intro n hn j' hj'
    simp only [hRem]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨ha0, haL'⟩ := Finset.mem_erase.1 ha
    have haL : a ≤ L := by have := Finset.mem_range.1 haL'; omega
    split_ifs with hga
    · have hn' : (g : ℤ) ∣ n := hn
      have hna : Priv (j' + n + a) → True := fun _ => trivial
      have s1 : ¬ SimEnd g w (T + a) j' := fun hs => hj'.1 hs.1
      have s2 : ¬ SimEnd g w (T + a) (j' + n + a) := by
        rintro ⟨h1, h2⟩
        apply hj'.2
        have e1 : j' + n + a ≡ j' [ZMOD g] := by
          refine Int.modEq_iff_dvd.2 ?_
          have h6 := dvd_neg.2 (dvd_add hn' (by exact_mod_cast hga : (g : ℤ) ∣ (a : ℤ)))
          convert h6 using 1; ring
        have h3 : (a : ℤ) ≡ 0 [ZMOD g] := Int.modEq_zero_iff_dvd.2 (by exact_mod_cast hga)
        have h4 : T + a ≡ T [ZMOD g] := by
          have := (Int.ModEq.refl T).add h3; simpa using this
        exact (e1.symm.trans h2).trans h4
      have u1 := Ahigh_mul hgD Ahigh (by omega : 1 ≤ a) haL s1 e0
      have u2 := Ahigh_mul hgD Ahigh (by omega : 1 ≤ a) haL s2 e0
      rw [show j' + (d0 : ℤ) + n + a = j' + n + a + e0 * D by rw [he0]; ring,
        show j' + (d0 : ℤ) = j' + e0 * D by rw [he0]; ring, u1, u2]
    · rfl
  · intro n hn0 hnp hθn hdn j' hj'
    have hnx : n = (x : ℤ) := by
      by_contra hnn; exact hθn (by simp [hnn])
    subst hnx
    have h0 := hinc j' hj'.1 hj'.2
    unfold incE at h0
    have hmem : 0 ∈ Finset.range (L + 1) := Finset.mem_range.2 (by omega)
    rw [← Finset.add_sum_erase _ _ hmem] at h0
    have t0 : (if g ∣ 0 then (F 0 ((h : ℤ) + x) - mbar p g (F 0) ((h : ℤ) + x)) *
        (A 0 j' - A 0 (j' + ((h : ℤ) + x) - h + ((0 : ℕ) : ℤ))) else 0) =
        R 0 ((h : ℤ) + x) * (A 0 j' - A 0 (j' + x)) := by
      simp only [dvd_zero, ite_true, Nat.cast_zero, add_zero, hR]
      rw [show j' + ((h : ℤ) + x) - h = j' + x by ring]
    have t1 : ∑ a ∈ (Finset.range (L + 1)).erase 0, (if g ∣ a then
        (F a ((h : ℤ) + x) - mbar p g (F a) ((h : ℤ) + x)) *
          (A a j' - A a (j' + ((h : ℤ) + x) - h + a)) else 0) = Rem (x : ℤ) j' := by
      simp only [hRem]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [show j' + ((h : ℤ) + x) - h + a = j' + x + a by ring]
    rw [t0, t1] at h0
    simp only [if_true]
    exact h0

end SkewRestorationClock.Joint
