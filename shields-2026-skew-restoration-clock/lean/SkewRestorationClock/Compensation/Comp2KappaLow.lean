/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Joint.XKappa

/-!
# `κ_0 = 0` on the classes with a low representative

`κ_0 = F̄_0(v)`, the mean of the leading red level at a private class `v` modulo `g`
(`JointBlueKappa`, `JointMid0Kappa`).  `Joint.kappa_zero` gives `κ_0 = 0` for `g ≤ h`: every
representative below `g` is below `h`, where `F_0` vanishes (`Flow`).  The same argument applies to the
single class `v` whenever its representative `v mod g` is below `h`, and by the skew symmetry
`F̄_0(v) = -F̄_0(w + h - v)` whenever the reflected class has a representative below `h`.

* `kappa_zero_lt`: `v mod g < h` gives `F̄_0(v) = 0`;
* `kappa_zero_refl`: `(w + h - v) mod g < h` gives `F̄_0(v) = 0`.

Hence `κ_0(v) ≠ 0` requires both `v mod g` and `(w + h - v) mod g` in `[h, g)`.

Sorry-free.
-/

namespace SkewRestorationClock.Joint

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries
  SkewRestorationClock.Proper SkewRestorationClock.Domino

variable {p q g D w h x : ℕ} {T : ℤ} {L U : ℕ} {F : ℕ → ℤ → LambdaField}

theorem kappa_zero_lt (b : JointBase p q g D w h x T L U F) (hg : 0 < g) {v : ℤ}
    (hv : ¬ v ≡ (w : ℤ) [ZMOD g]) (hlow : v % (g : ℤ) < (h : ℤ)) : mbar p g (F 0) v = 0 := by
  have hgp : g ∣ p := b.hgD.trans b.hDp
  have hgZ : (0 : ℤ) < g := by exact_mod_cast hg
  rw [mbar_eq_good b hg (Nat.zero_le L) hv]
  set y : ℤ := v % (g : ℤ) with hy
  have hdec : y + (g : ℤ) * (v / (g : ℤ)) = v := Int.emod_add_mul_ediv v g
  have hyv : y ≡ v [ZMOD g] := Int.mod_modEq v g
  have hyp : ¬ y ≡ (w : ℤ) [ZMOD g] := fun h1 => hv (hyv.symm.trans h1)
  have hS : ∀ z : ℤ, ¬ z ≡ (w : ℤ) [ZMOD g] ↔ ¬ (z + g) ≡ (w : ℤ) [ZMOD g] := by
    intro z
    have e : z + g ≡ z [ZMOD g] := by simpa using Int.modEq_add_self z g
    constructor
    · intro h1 h2; exact h1 (e.symm.trans h2)
    · intro h1 h2; exact h1 (e.trans h2)
  have hper := per_int_mul (S := fun z => ¬ z ≡ (w : ℤ) [ZMOD g]) hS
    (fun z hz => b.Freg 0 (Nat.zero_le L) z (fun hs => hz hs.1)) hyp (v / (g : ℤ))
  rw [show y + (v / (g : ℤ)) * g = v by linarith] at hper
  rw [hper]
  apply b.Flow
  have h0 : 0 ≤ y := Int.emod_nonneg _ hgZ.ne'
  have hlt : y < g := Int.emod_lt_of_pos _ hgZ
  have hgp' : (g : ℤ) ≤ p := by exact_mod_cast Nat.le_of_dvd b.hp hgp
  rw [Int.emod_eq_of_lt h0 (by linarith)]
  simpa using hlow

theorem kappa_zero_refl [CharZero LambdaField] (b : JointBase p q g D w h x T L U F) (hg : 0 < g)
    (hhwg : (h : ℤ) ≡ w [ZMOD g]) {v : ℤ} (hv : ¬ v ≡ (w : ℤ) [ZMOD g])
    (hlow : ((w : ℤ) + h - v) % (g : ℤ) < (h : ℤ)) : mbar p g (F 0) v = 0 := by
  have hgp : g ∣ p := b.hgD.trans b.hDp
  have hs : ∀ y : ℤ, F 0 (((w : ℤ) + h - (0 : ℕ)) - y) = - F 0 y := fun y =>
    b.Fskew 0 (Nat.zero_le _) _ _ (by
      rw [show (w : ℤ) + h - (0 : ℕ) - y + y = (w : ℤ) + ((h : ℤ) - (0 : ℕ)) by ring])
  have h1 := mbar_skew hg hgp (b.Fper 0) hs v
  have hv' : ¬ ((w : ℤ) + h - (0 : ℕ) - v) ≡ (w : ℤ) [ZMOD g] := by
    intro h2
    apply hv
    simp only [Nat.cast_zero, sub_zero] at h2
    have e1 := Int.modEq_iff_dvd.1 hhwg
    have e2 := Int.modEq_iff_dvd.1 h2
    refine Int.modEq_iff_dvd.2 ?_
    have := dvd_sub e1 e2
    convert this using 1; ring
  have h0 := kappa_zero_lt b hg hv' (by simpa using hlow)
  rw [h0] at h1
  simpa using h1

/-- **`κ_0 = 0` on the classes congruent to `w` modulo `q`** (but not modulo `g`): there `F_0` vanishes
by the generation of `d_*` (`hgen`): for `0 < n < p`, `q ∣ n`, `D ∤ n` one has `F_0(h + n) = 0`, and
`g ∣ D`.  (The remaining classes `v ≢ w mod q` carry the periodic part `α(v - w mod q)` of
`eq:split-leading`.) -/
theorem kappa_zero_modq (b : JointBase p q g D w h x T L U F) (hg : 0 < g)
    (hhwg : (h : ℤ) ≡ w [ZMOD g]) {v : ℤ} (hv : ¬ v ≡ (w : ℤ) [ZMOD g])
    (hvq : v ≡ (w : ℤ) [ZMOD q]) : mbar p g (F 0) v = 0 := by
  have hgp : g ∣ p := b.hgD.trans b.hDp
  rw [mbar_eq_good b hg (Nat.zero_le L) hv]
  have hpZ : (0 : ℤ) < p := by exact_mod_cast b.hp
  set n : ℤ := (v - h) % (p : ℤ) with hn
  set k : ℤ := (v - h) / (p : ℤ) with hk
  have hdec : n + (p : ℤ) * k = v - h := Int.emod_add_mul_ediv (v - h) p
  have hn0 : 0 ≤ n := Int.emod_nonneg _ hpZ.ne'
  have hnp : n < p := Int.emod_lt_of_pos _ hpZ
  have hper : Function.Periodic (F 0) (p : ℤ) := b.Fper 0
  have hFv : F 0 v = F 0 ((h : ℤ) + n) := by
    have := (hper.int_mul k) ((h : ℤ) + n)
    simp only [Int.cast_id] at this
    rw [show (h : ℤ) + n + k * (p : ℤ) = v by linarith] at this
    exact this
  rw [hFv]
  -- `n` is a positive multiple of `q`, not a multiple of `D`
  have hhq : (h : ℤ) ≡ w [ZMOD q] := b.hhw
  have hqn : (q : ℤ) ∣ n := by
    have e1 : (q : ℤ) ∣ (v - h) := by
      have := Int.modEq_iff_dvd.1 (hvq.trans hhq.symm)
      simpa using dvd_neg.2 this
    have e2 : (q : ℤ) ∣ (p : ℤ) * k :=
      dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 (b.hqg.trans (b.hgD.trans b.hDp))) _
    have := dvd_sub e1 e2
    convert this using 1; linarith
  have hDn : ¬ (D : ℤ) ∣ n := by
    intro hD
    apply hv
    have hgD : (g : ℤ) ∣ n := (Int.natCast_dvd_natCast.2 b.hgD).trans hD
    have e2 : (g : ℤ) ∣ (p : ℤ) * k := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 hgp) _
    have e3 : (g : ℤ) ∣ v - h := by
      have := dvd_add hgD e2
      convert this using 1; linarith
    have e4 := Int.modEq_iff_dvd.1 hhwg
    refine Int.modEq_iff_dvd.2 ?_
    have := dvd_sub e4 e3
    convert this using 1; ring
  have hnpos : 0 < n := by
    rcases hn0.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      apply hDn
      rw [← h1]; exact dvd_zero _
  by_contra hne
  have hmem : n.toNat ∈ ((Finset.Ioo 0 p).filter fun m => q ∣ m ∧ F 0 (h + m) ≠ 0) := by
    have hnt : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn0
    refine Finset.mem_filter.2 ⟨Finset.mem_Ioo.2 ⟨by omega, by omega⟩, ?_, ?_⟩
    · exact_mod_cast (show (q : ℤ) ∣ ((n.toNat : ℕ) : ℤ) by rw [hnt]; exact hqn)
    · simpa [hnt] using hne
  have hdvd : D ∣ n.toNat := by
    have := Finset.gcd_dvd (f := id) (s := insert p ((Finset.Ioo 0 p).filter fun m => q ∣ m ∧ F 0 (h + m) ≠ 0)) (Finset.mem_insert_of_mem hmem)
    rw [b.hgen] at this
    simpa using this
  apply hDn
  have hnt : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn0
  rw [← hnt]
  exact_mod_cast hdvd

/-- **`κ_0 = 0` from the vanishing of the periodic part of the leading level.**  If `F_0` vanishes at
every input `y ≢ w (mod q)` (the part `α` of `eq:split-leading` is zero, so that `F_0 = [y ≡ w] θ`),
then `κ_0 = 0` for every class `v ≢ w (mod g)`.  Conversely, for `v ≢ w (mod g)` one has
`κ_0(v) = F_0(v)` (`mbar_eq_good`), so `JointBlueKappa` is equivalent to the vanishing of `F_0` on
the private classes. -/
theorem kappa_zero_of_alpha [CharZero LambdaField] (b : JointBase p q g D w h x T L U F)
    (hg : 0 < g) (hhwg : (h : ℤ) ≡ w [ZMOD g])
    (hα : ∀ y : ℤ, ¬ y ≡ (w : ℤ) [ZMOD q] → F 0 y = 0) {v : ℤ}
    (hv : ¬ v ≡ (w : ℤ) [ZMOD g]) : mbar p g (F 0) v = 0 := by
  by_cases hvq : v ≡ (w : ℤ) [ZMOD q]
  · exact kappa_zero_modq b hg hhwg hv hvq
  · rw [mbar_eq_good b hg (Nat.zero_le L) hv]
    exact hα v hvq

end SkewRestorationClock.Joint
