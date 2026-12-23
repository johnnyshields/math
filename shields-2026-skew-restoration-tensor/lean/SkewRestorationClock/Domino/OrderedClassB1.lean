/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/OrderedClassB1.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.OrderedClassA2
import SkewRestorationClock.Domino.SignedAbs2

/-!
# The two-private classes of `lem:ordered-step`: the difference relation and invariance

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:ordered-step`, `eq:two-private`).  For the data `LeadData` of the leading system and the
`q`-difference `Δ j = c (j + q) - c j`:

* `LeadData.relR`: at an input `j ≢ w` with `j + n ≢ T (mod q)` the leading equations at `j` and
  `j + q` subtract to `(Θ(h + n) - Θ(j + h + n - T)) Δ j = (Θ(h + n) + Θ j) Δ (j + n)`.
* `LeadData.Θ_cls`: `Θ` is constant on a residue class `≢ w`.
* `LeadData.qdiff_zero_of_inv`: if `Δ` is invariant under `j ↦ j + x` on a residue class for
  every active shift `x ≤ nmax`, then `Δ` vanishes on that class (the active shifts generate
  `q ℤ/pℤ`, and the sum of `Δ` over the lifts is `c (j + p) - c j = 0`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {K : Type*} [Field K] {p q w h T nmax : ℕ} {Θ z bl c : ℤ → K}

/-- The `q`-difference of a list. -/
def qdiff (m : ℕ) (f : ℤ → K) (j : ℤ) : K := f (j + m) - f j

/-- `Δ` is invariant under `j ↦ j + g` on the residue class of `y`. -/
def QInv (m : ℕ) (f : ℤ → K) (y g : ℤ) : Prop :=
  ∀ j : ℤ, j ≡ y [ZMOD m] → qdiff m f (j + g) = qdiff m f j

theorem modeq_of_zmod {a b : ℤ} (h : (a : ZMod q) = (b : ZMod q)) : a ≡ b [ZMOD q] :=
  (zmod_cast_eq a b).mp h

theorem zmod_of_modeq {a b : ℤ} (h : a ≡ b [ZMOD q]) : (a : ZMod q) = (b : ZMod q) :=
  (zmod_cast_eq a b).mpr h

theorem qdiff_per (hcp : ∀ y, c (y + p) = c y) (j : ℤ) : qdiff q c (j + p) = qdiff q c j := by
  unfold qdiff
  rw [show j + p + q = (j + q) + p by ring, hcp, hcp]

namespace LeadData

variable (D : LeadData K p q w h T nmax Θ z bl c)
include D

theorem q_pos : 0 < q := by have := D.hq2; omega

/-- `Θ` is constant on a residue class different from `w`. -/
theorem Θ_cls {y y' : ℤ} (hy : ¬ y ≡ (w : ℤ) [ZMOD q]) (hyy : y' ≡ y [ZMOD q]) :
    Θ y' = Θ y := by
  apply cls_eq (y0 := y)
  · intro y1 h1
    apply D.hΘreg
    intro h2
    exact hy ((zmod_cast_eq y y1 |>.mp h1.symm).trans h2)
  · exact (zmod_cast_eq y' y).mpr hyy

/-- **The difference relation.**  At `j ≢ w` with `j + n ≢ T (mod q)`, for a shift `n ≤ nmax`
with `h + n < p`. -/
theorem relR {n : ℕ} (hn : n ≤ nmax) (hnp : h + n < p) {j : ℤ}
    (hj : ¬ j ≡ (w : ℤ) [ZMOD q]) (hjn : ¬ (j + n ≡ (T : ℤ) [ZMOD q])) :
    (Θ ((h : ℤ) + n) - Θ (j + ((h : ℤ) + n) - T)) * (c (j + q) - c j) =
      (Θ ((h : ℤ) + n) + Θ j) * (c (j + n + q) - c (j + n)) := by
  obtain ⟨G, hGp, hE, hG⟩ := D.eq_int hn hnp
  have e1 := hE j
  have e2 := hE (j + q)
  have hjw : ¬ ((j : ZMod q) = (w : ZMod q)) := fun h' => hj ((zmod_cast_eq j w).mp (by simpa using h'))
  have hg := hG j (fun h' => hjw h'.1) (fun h' => hjw h'.1)
  have h1 : Θ (j + q) = Θ j := D.hΘreg j hj
  have h2 : Θ (j + q + ((h : ℤ) + n) - T) = Θ (j + ((h : ℤ) + n) - T) := by
    rw [show j + q + ((h : ℤ) + n) - T = (j + ((h : ℤ) + n) - T) + q by ring]
    apply D.hΘreg
    intro hcon
    apply hjn
    have a1 := (zmod_cast_eq (j + ((h : ℤ) + n) - T) (w : ℤ)).mpr hcon
    have a2 := D.hhwz
    refine (zmod_cast_eq (j + n) (T : ℤ)).mp ?_
    push_cast at a1 ⊢
    linear_combination a1 - a2
  have h3 : z (j + n + q) = z (j + n) := by
    apply D.hzreg
    exact fun h' => hjn h'.2
  have e3 : j + q + ((h : ℤ) + n) - h = (j + n) + q := by ring
  have e4 : j + ((h : ℤ) + n) - h = j + n := by ring
  unfold leadExpr at e1 e2
  rw [e3, h1, h2, h3] at e2
  rw [e4] at e1
  linear_combination e2 - e1 + hg

/-- If `y + h - T ≡ w` then `y ≡ T`. -/
theorem not_w_shift {y : ℤ} (hyT : ¬ y ≡ (T : ℤ) [ZMOD q]) (m : ℤ) (hm : (q : ℤ) ∣ m) :
    ¬ (y + h + m - T ≡ (w : ℤ) [ZMOD q]) := by
  intro hcon
  apply hyT
  have a1 := zmod_of_modeq hcon
  have a2 := D.hhwz
  have a3 : (m : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m q).mpr hm
  apply modeq_of_zmod
  push_cast at a1 ⊢
  linear_combination a1 - a2 - a3

theorem not_w_base {y : ℤ} (hyT : ¬ y ≡ (T : ℤ) [ZMOD q]) :
    ¬ (y + h - T ≡ (w : ℤ) [ZMOD q]) := by
  simpa using D.not_w_shift hyT 0 (dvd_zero _)

/-- At a class with a nonzero difference, `n = 0` gives `Θ(y + h - T) = -Θ y`. -/
theorem bad_n0 {y : ℤ} (hyw : ¬ y ≡ (w : ℤ) [ZMOD q]) (hyT : ¬ y ≡ (T : ℤ) [ZMOD q])
    {j : ℤ} (hjy : j ≡ y [ZMOD q]) (hne : qdiff q c j ≠ 0) :
    Θ (y + h - T) = - Θ y := by
  have hjw : ¬ j ≡ (w : ℤ) [ZMOD q] := fun h' => hyw (hjy.symm.trans h')
  have hjT : ¬ (j + ((0 : ℕ) : ℤ) ≡ (T : ℤ) [ZMOD q]) := by
    simp only [Nat.cast_zero, add_zero]
    exact fun h' => hyT (hjy.symm.trans h')
  have hr := D.relR (n := 0) (Nat.zero_le _) (by have := D.hh; omega) hjw hjT
  simp only [Nat.cast_zero, add_zero] at hr
  have e1 : Θ (j + h - T) = Θ (y + h - T) := by
    apply D.Θ_cls (D.not_w_base hyT)
    exact (hjy.add_right (h : ℤ)).sub_right (T : ℤ)
  have e2 : Θ j = Θ y := D.Θ_cls hyw hjy
  rw [e1, e2] at hr
  unfold qdiff at hne
  have h0 : (-Θ (y + h - T) - Θ y) * (c (j + q) - c j) = 0 := by linear_combination hr
  have := (mul_eq_zero.mp h0).resolve_right hne
  linear_combination -this

/-- The grid relation at a class with a nonzero difference. -/
theorem bad_grid {y : ℤ} (hyw : ¬ y ≡ (w : ℤ) [ZMOD q]) (hyT : ¬ y ≡ (T : ℤ) [ZMOD q])
    (hκ : Θ (y + h - T) = - Θ y) {n : ℕ} (hn : n ≤ nmax) (hnp : h + n < p)
    (hnq : (q : ℤ) ∣ (n : ℤ)) {j : ℤ} (hjy : j ≡ y [ZMOD q]) :
    (Θ ((h : ℤ) + n) + Θ y) * (qdiff q c (j + n) - qdiff q c j) = 0 := by
  have hjw : ¬ j ≡ (w : ℤ) [ZMOD q] := fun h' => hyw (hjy.symm.trans h')
  have hjn : j + n ≡ y [ZMOD q] := by
    have : (n : ℤ) ≡ 0 [ZMOD q] := (Int.modEq_zero_iff_dvd).mpr hnq
    simpa using (hjy.add this)
  have hjT : ¬ (j + n ≡ (T : ℤ) [ZMOD q]) := fun h' => hyT (hjn.symm.trans h')
  have hr := D.relR hn hnp hjw hjT
  have e1 : Θ (j + ((h : ℤ) + n) - T) = Θ (y + h - T) := by
    apply D.Θ_cls (D.not_w_base hyT)
    have a := zmod_of_modeq hjy
    have b : (n : ZMod q) = 0 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (n : ℤ) q).mpr hnq
      simpa using this
    apply modeq_of_zmod
    push_cast
    linear_combination a + b
  have e2 : Θ j = Θ y := D.Θ_cls hyw hjy
  rw [e1, e2, hκ] at hr
  unfold qdiff
  linear_combination -hr

/-- **Invariance under every active shift forces the difference to vanish.**  The active shifts
`x ≤ nmax` together with `p` generate `q ℤ/pℤ`, so `Δ (j + q) = Δ j` on the class, and the sum of
`Δ` over the `p / q` lifts is `c (j + p) - c j = 0`. -/
theorem qdiff_zero_of_inv [CharZero K] {y : ℤ}
    (H : ∀ x : ℕ, 0 < x → x < p → x ≤ nmax → q ∣ x → Θ ((h : ℤ) + x) ≠ 0 →
      QInv q c y (x : ℤ)) :
    ∀ j : ℤ, j ≡ y [ZMOD q] → qdiff q c j = 0 := by
  classical
  have hq0 := D.q_pos
  have hpZ : (0 : ℤ) < p := by exact_mod_cast D.hp
  let gens : Set ℤ := {n : ℤ | ∃ x : ℕ, 0 < x ∧ x < p ∧ x ≤ nmax ∧ q ∣ x ∧
    Θ ((h : ℤ) + x) ≠ 0 ∧ n = (x : ℤ)}
  have hS := closure_of_gcd _ D.gen (m := q) (by
    intro s hs
    rw [Finset.mem_insert] at hs
    rcases hs with rfl | hs
    · exact D.hqp
    · rw [Finset.mem_filter] at hs; exact hs.2.2.1)
  have hqmem : (q : ℤ) ∈ AddSubgroup.closure (insert (p : ℤ) gens) := by
    refine AddSubgroup.closure_mono ?_ (hS q (dvd_refl _))
    rintro z ⟨m, hm, rfl⟩
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_Ioo] at hm
    rcases hm with rfl | ⟨⟨hm0, hmp⟩, hmn, hmq, hmθ⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨m, hm0, hmp, hmn, hmq, hmθ, rfl⟩
  have hper := closure_period (K := K) (F := qdiff q c) D.hp (qdiff_per D.hcp)
    (fun m => m ≡ y [ZMOD q]) (q := q)
    (fun m z hm hz => by simpa using hm.add (Int.modEq_zero_iff_dvd.mpr hz))
    gens (by
      rintro n ⟨x, hx0, hxp, hxn, hxq, hxθ, rfl⟩
      exact ⟨by exact_mod_cast hxq, H x hx0 hxp hxn hxq hxθ⟩)
    D.hqp (q : ℤ) hqmem
  intro j hj
  have hcl : ∀ k : ℤ, j + q * k ≡ y [ZMOD q] := fun k => by
    have := (Int.ModEq.refl j).add (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right (q : ℤ) k))
    rw [add_zero] at this
    exact this.trans hj
  have hstep : ∀ k : ℕ, qdiff q c (j + q * k) = qdiff q c j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hper.2 (j + q * k) (by exact_mod_cast hcl k)
      rw [show j + q * ((k + 1 : ℕ) : ℤ) = (j + q * k) + q by push_cast; ring, h1, ih]
  have hc : ∀ k : ℕ, c (j + q * k) = c j + k * qdiff q c j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : j + q * ((k + 1 : ℕ) : ℤ) = (j + q * k) + q := by push_cast; ring
      have h2 : qdiff q c (j + q * k) = c (j + q * k + q) - c (j + q * k) := rfl
      rw [e]
      have h3 := hstep k
      rw [h2] at h3
      push_cast
      linear_combination h3 + ih
  obtain ⟨m, hm⟩ := D.hqp
  have hm0 : m ≠ 0 := by
    rintro rfl
    have := D.hp
    omega
  have h4 := hc m
  rw [show j + (q : ℤ) * (m : ℤ) = j + (p : ℤ) by rw [hm]; push_cast; ring, D.hcp] at h4
  have h5 : (m : K) * qdiff q c j = 0 := by linear_combination -h4
  exact (mul_eq_zero.mp h5).resolve_left (Nat.cast_ne_zero.mpr hm0)

end LeadData

end SkewRestorationClock.Domino
