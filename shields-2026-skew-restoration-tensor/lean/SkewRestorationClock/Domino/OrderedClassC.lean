/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/OrderedClassC.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.OrderedClassB2
import SkewRestorationClock.Domino.OrderedDiag2

/-!
# The diagonal class of `lem:ordered-step`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:ordered-step`, `eq:two-private`): the gridded row with private column, i.e. the inputs
`y ≡ T`, `y ≢ w (mod q)` (the output class `0` of the leading equations).

For `T ≢ w` the lists `c`, `z`, `bl` are constant on the class `w` (the one-ended class and the
regularity of the levels), `Θ` and `z` are constant on the class `T`, and the leading equations at
the inputs `j = T + x`, `x` a multiple of `q`, and the grid shifts `n` read, with `t x = Θ (h + x)`,
`A = Θ T`, `g x = c (T + x) - (c h - z h - bl h)`,
`(t n - t (x + n)) g x - (t n + A) g (x + n) = E_n`
with `E_n` independent of `x`.  `LeadData.diagEnv` assembles `DiagEnv` from this, and
`LeadData.classC` concludes `c (j + q) = c j` from `DiagEnv.g_eq_zero`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {K : Type*} [Field K] {p q w h T nmax : ℕ} {Θ z bl c : ℤ → K}

theorem per_cong {β : Type*} {f : ℤ → β} (hf : ∀ x, f (x + p) = f x) {x y : ℤ}
    (hxy : x ≡ y [ZMOD p]) : f x = f y := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hxy.symm
  have : x = y + p * k := by linarith
  rw [this]
  exact periodicZ hf y k

namespace LeadData

variable (D : LeadData K p q w h T nmax Θ z bl c)
include D

/-- The leading equations on the lifts of the diagonal class: for a grid shift `n ≤ nmax`,
the left side is independent of the lift. -/
theorem diag_grid [CharZero K] (hTw : ¬ ((T : ZMod q) = w))
    (hA : ∀ y : ℤ, y ≡ (w : ℤ) [ZMOD q] → c (y + q) = c y)
    {n : ℕ} (hn : n ≤ nmax) (hnp : h + n < p) (hnq : q ∣ n) :
    ∃ E : K, ∀ x : ℤ, (q : ℤ) ∣ x →
      (Θ ((h : ℤ) + n) - Θ ((h : ℤ) + (x + n))) * (c (T + x) - (c h - z h - bl h)) -
        (Θ ((h : ℤ) + n) + Θ T) * (c (T + (x + n)) - (c h - z h - bl h)) = E := by
  obtain ⟨G, hGp, hE, hG⟩ := D.eq_int hn hnp
  have hq0 := D.q_pos
  have hTw' : ¬ (T : ℤ) ≡ (w : ℤ) [ZMOD q] := fun h' => hTw (by simpa using zmod_of_modeq h')
  have hnq' : (q : ℤ) ∣ (n : ℤ) := by exact_mod_cast hnq
  have hh_z := D.hhwz
  -- constancy on the class `w`
  have hcw : ∀ u : ℤ, u ≡ (w : ℤ) [ZMOD q] → c u = c h := by
    intro u hu
    apply cls_eq (y0 := (h : ℤ))
    · intro y1 h1
      apply hA
      apply modeq_of_zmod
      have : (y1 : ZMod q) = (h : ZMod q) := by simpa using h1
      push_cast
      rw [this, hh_z]
    · have := zmod_of_modeq hu
      simpa [hh_z] using this
  -- constancy of `z`, `bl` on the classes `w` and `T`
  have hconst : ∀ f : ℤ → K, (∀ y : ℤ, ¬ (y ≡ (w : ℤ) [ZMOD q] ∧ y ≡ (T : ℤ) [ZMOD q]) →
      f (y + q) = f y) → ∀ y0 : ℤ, (y0 ≡ (w : ℤ) [ZMOD q] ∨ y0 ≡ (T : ℤ) [ZMOD q]) →
      ∀ u : ℤ, u ≡ y0 [ZMOD q] → f u = f y0 := by
    intro f hf y0 hy0 u hu
    apply cls_eq (y0 := y0)
    · intro y1 h1
      apply hf
      rintro ⟨h2, h3⟩
      exact hTw' (h3.symm.trans h2)
    · exact (zmod_cast_eq u y0).mpr hu
  have hzw := hconst z D.hzreg (h : ℤ) (Or.inl D.hhw)
  have hblw := hconst bl D.hblreg (h : ℤ) (Or.inl D.hhw)
  have hzT := hconst z D.hzreg (T : ℤ) (Or.inr (Int.ModEq.refl _))
  have hGc : ∀ x : ℤ, (q : ℤ) ∣ x → G ((T : ℤ) + x) = G T := by
    intro x hx
    apply cls_eq (y0 := (T : ℤ))
    · intro y1 h1
      apply hG
      · exact fun h' => hTw h'.2
      · exact fun h' => hTw (by simpa using h1.symm.trans h'.1)
    · rw [Int.cast_add, (ZMod.intCast_zmod_eq_zero_iff_dvd x q).mpr hx, add_zero]
  refine ⟨G T - bl h * Θ T - z T * (Θ ((h : ℤ) + n) + Θ T), fun x hx => ?_⟩
  have hxn : (q : ℤ) ∣ x + n := dvd_add hx hnq'
  have hcls : ∀ m : ℤ, (q : ℤ) ∣ m → (T : ℤ) + m ≡ T [ZMOD q] := fun m hm => by
    simpa using (Int.ModEq.refl (T : ℤ)).add (Int.modEq_zero_iff_dvd.mpr hm)
  have hn0 : (n : ZMod q) = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (n : ℤ) q).mpr hnq'
    simpa using this
  have hhn : (h : ℤ) + n ≡ (w : ℤ) [ZMOD q] := by
    apply modeq_of_zmod
    push_cast
    linear_combination hh_z + hn0
  have hx1 := hE ((T : ℤ) + x)
  unfold leadExpr at hx1
  have r1 : Θ ((T : ℤ) + x + ((h : ℤ) + n) - T) = Θ ((h : ℤ) + (x + n)) := by
    congr 1; ring
  have r2 : c ((T : ℤ) + x + ((h : ℤ) + n) - h) = c ((T : ℤ) + (x + n)) := by
    congr 1; ring
  have r3 : z ((T : ℤ) + x + ((h : ℤ) + n) - h) = z T := by
    rw [show (T : ℤ) + x + ((h : ℤ) + n) - h = (T : ℤ) + (x + n) by ring]
    exact hzT _ (hcls _ hxn)
  have r4 : Θ ((T : ℤ) + x) = Θ T := D.Θ_cls hTw' (hcls _ hx)
  have r5 : c ((h : ℤ) + n) = c h := hcw _ hhn
  have r6 : z ((h : ℤ) + n) = z h := hzw _ (hhn.trans D.hhw.symm)
  have r7 : bl ((h : ℤ) + n) = bl h := hblw _ (hhn.trans D.hhw.symm)
  rw [r1, r2, r3, r4, r5, r6, r7, hGc x hx] at hx1
  linear_combination hx1

theorem Θh_per : ∀ y : ℤ, Θ ((h : ℤ) + (y + p)) = Θ ((h : ℤ) + y) := fun y => by
  rw [← add_assoc]; exact D.hΘp _

theorem Θh_cong {a b : ℤ} (hab : a ≡ b [ZMOD p]) :
    Θ ((h : ℤ) + a) = Θ ((h : ℤ) + b) :=
  per_cong (f := fun y : ℤ => Θ ((h : ℤ) + y)) D.Θh_per hab

/-- **The system of the diagonal class on the lifts**, from the leading equations. -/
noncomputable def diagEnv [CharZero K] (hTw : ¬ ((T : ZMod q) = w))
    (hA : ∀ y : ℤ, y ≡ (w : ℤ) [ZMOD q] → c (y + q) = c y) : DiagEnv K p q where
  t := fun x => Θ ((h : ℤ) + x)
  g := fun x => c ((T : ℤ) + x) - (c h - z h - bl h)
  A := Θ T
  ρ := (w : ℤ) - h
  e := (p : ℤ) - q
  Av := fun n => ∃ x : ℕ, 0 < x ∧ x < p ∧ x ≤ nmax ∧ q ∣ x ∧ Θ ((h : ℤ) + x) ≠ 0 ∧
    n ≡ (x : ℤ) [ZMOD p]
  hp := D.hp
  hq := D.q_pos
  hqp := D.hqp
  hqlt := D.hqlt
  htp := fun x => D.Θh_per x
  hgp := fun x => by
    show c ((T : ℤ) + (x + p)) - (c h - z h - bl h) = c ((T : ℤ) + x) - (c h - z h - bl h)
    rw [← add_assoc, D.hcp]
  hρ := Int.modEq_iff_dvd.mp D.hhw
  he := dvd_sub (Int.natCast_dvd_natCast.mpr D.hqp) (dvd_refl _)
  odd := fun x _ => by
    show Θ ((h : ℤ) + ((w : ℤ) - h - x)) = - Θ ((h : ℤ) + x)
    have := D.hΘrefl ((h : ℤ) + x) ((h : ℤ) + ((w : ℤ) - h - x)) (by
      rw [show (h : ℤ) + x + ((h : ℤ) + ((w : ℤ) - h - x)) = (w : ℤ) + h by ring])
    linear_combination this
  hAv := by
    rintro n ⟨x, hx0, hxp, hxn, hxq, hθ, hnx⟩
    have hq' : (q : ℤ) ∣ (x : ℤ) := by exact_mod_cast hxq
    have hqp' : (q : ℤ) ∣ (p : ℤ) := Int.natCast_dvd_natCast.mpr D.hqp
    have hd := Int.modEq_iff_dvd.mp hnx
    refine ⟨?_, ?_, ?_⟩
    · have : (q : ℤ) ∣ (x : ℤ) - n := dvd_trans hqp' hd
      have h2 := dvd_sub hq' this
      simpa using h2
    · intro hpn
      have h2 : (p : ℤ) ∣ (x : ℤ) := by
        have := dvd_add hd hpn
        simpa using this
      have := Int.le_of_dvd (by exact_mod_cast hx0) h2
      omega
    · show Θ ((h : ℤ) + n) ≠ 0
      rw [D.Θh_cong hnx]
      exact hθ
  hact := by
    intro n hnq hnp hθ
    have hθ' : Θ ((h : ℤ) + n) ≠ 0 := hθ
    have hpZ : (0 : ℤ) < p := by exact_mod_cast D.hp
    obtain ⟨x, hx⟩ : ∃ x : ℕ, (x : ℤ) = n % (p : ℤ) :=
      ⟨(n % (p : ℤ)).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')⟩
    have hxlt : x < p := by have := Int.emod_lt_of_pos n hpZ; omega
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h0 | h0
      · exfalso
        apply hnp
        have : n % (p : ℤ) = 0 := by rw [← hx, h0]; simp
        exact Int.dvd_of_emod_eq_zero this
      · exact h0
    have hnx : n ≡ (x : ℤ) [ZMOD p] := by rw [hx]; exact (Int.mod_modEq n p).symm
    have hqp' : (q : ℤ) ∣ (p : ℤ) := Int.natCast_dvd_natCast.mpr D.hqp
    have hxq : q ∣ x := by
      have : (q : ℤ) ∣ (x : ℤ) := by
        rw [hx, Int.emod_def]
        exact dvd_sub hnq (dvd_mul_of_dvd_left hqp' _)
      exact_mod_cast this
    have hθx : Θ ((h : ℤ) + x) ≠ 0 := by
      rw [← D.Θh_cong hnx]; exact hθ'
    rcases D.unav x hx0 hxlt hxq hθx with h1 | h1
    · left; exact ⟨x, hx0, hxlt, h1, hxq, hθx, hnx⟩
    · right
      have : (x : ℤ) = (p : ℤ) - q := by omega
      show n ≡ (p : ℤ) - q [ZMOD p]
      rw [← this]; exact hnx
  hgen := by
    classical
    intro y hy
    have hS := closure_of_gcd _ D.gen (m := q) (by
      intro s hs
      rw [Finset.mem_insert] at hs
      rcases hs with rfl | hs
      · exact D.hqp
      · rw [Finset.mem_filter] at hs; exact hs.2.2.1)
    refine AddSubgroup.closure_mono ?_ (hS y hy)
    rintro z ⟨m, hm, rfl⟩
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_Ioo] at hm
    rcases hm with rfl | ⟨⟨hm0, hmp⟩, hmn, hmq, hmθ⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨m, hm0, hmp, hmn, hmq, hmθ, Int.ModEq.refl _⟩
  H0 := by
    obtain ⟨E, hE⟩ := D.diag_grid hTw hA (n := 0) (Nat.zero_le _)
      (by have := D.hh; omega) (dvd_zero q)
    refine ⟨E, fun x hx => ?_⟩
    have := hE x hx
    simp only [Nat.cast_zero, add_zero] at this ⊢
    exact this
  H := by
    rintro n ⟨x0, hx0, hx1, hxn, hxq, hθ, hnx⟩
    have hnp : h + x0 < p := by have := D.shift x0 hx0 hx1 hxq hθ; omega
    obtain ⟨E, hE⟩ := D.diag_grid hTw hA hxn hnp hxq
    refine ⟨E, fun x hx => ?_⟩
    have h1 := hE x hx
    have e1 : Θ ((h : ℤ) + n) = Θ ((h : ℤ) + x0) := D.Θh_cong hnx
    have e2 : Θ ((h : ℤ) + (x + n)) = Θ ((h : ℤ) + (x + x0)) :=
      D.Θh_cong ((Int.ModEq.refl x).add hnx)
    have e3 : c ((T : ℤ) + (x + n)) = c ((T : ℤ) + (x + x0)) :=
      per_cong (f := c) D.hcp ((Int.ModEq.refl (T : ℤ)).add ((Int.ModEq.refl x).add hnx))
    show (Θ ((h : ℤ) + n) - Θ ((h : ℤ) + (x + n))) * (c ((T : ℤ) + x) - (c h - z h - bl h)) -
        (Θ ((h : ℤ) + n) + Θ T) * (c ((T : ℤ) + (x + n)) - (c h - z h - bl h)) = E
    rw [e1, e2, e3]
    exact h1

/-- **The diagonal class.**  Given the one-ended class, `c` repeats under `j ↦ j + q` at every
`y ≢ w`, `y ≡ T (mod q)`. -/
theorem classC [CharZero K]
    (hA : ¬ ((T : ZMod q) = w) → ∀ y : ℤ, y ≡ (w : ℤ) [ZMOD q] → c (y + q) = c y) :
    ∀ y : ℤ, ¬ y ≡ (w : ℤ) [ZMOD q] → y ≡ (T : ℤ) [ZMOD q] → c (y + q) = c y := by
  intro y hyw hyT
  have hTw : ¬ ((T : ZMod q) = w) := by
    intro h'
    apply hyw
    refine hyT.trans (modeq_of_zmod ?_)
    simpa using h'
  have hAw := hA hTw
  have hg := (D.diagEnv hTw hAw).g_eq_zero
  have hy0 : (q : ℤ) ∣ y - T := (Int.modEq_iff_dvd.mp hyT.symm)
  have h1 := hg (y - T) hy0
  have h2 := hg (y - T + q) (dvd_add hy0 (dvd_refl _))
  simp only [diagEnv] at h1 h2
  rw [show (T : ℤ) + (y - T) = y by ring] at h1
  rw [show (T : ℤ) + (y - T + q) = y + q by ring] at h2
  linear_combination h2 - h1

end LeadData

end SkewRestorationClock.Domino
