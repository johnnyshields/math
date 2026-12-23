/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/OrderedClassB2.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.OrderedClassB1

/-!
# The two-private classes of `lem:ordered-step`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:ordered-step`, `eq:two-private`): the list `c = C_{-T}` repeats under `j ↦ j + q` at every
`y ≢ w`, `y ≢ T (mod q)`.  The argument is carried out on the lifts of one residue class, without
a character of the lift cycle.

Write `Δ j = c (j + q) - c j` and `α s = Θ (w + s)` for `s ≢ 0 (mod q)`, a `q`-periodic odd list.
At a class `y` carrying a nonzero difference:

* `n = 0` gives `α (y - T) = -Θ y` (`bad_n0`);
* a grid shift `x` with `Θ (h + x) ≠ -Θ y` leaves `Δ` invariant on the class (`bad_grid`), and
  invariance under all active shifts forces `Δ = 0` (`qdiff_zero_of_inv`); so `Θ y ≠ 0`;
* `chain_step`: if a nongrid shift `n` has `α (n + v) = Θ y`, `v = y - T`, then `α n = Θ y`.  The
  class `y + n` carries no difference, or its own difference is a nonzero multiple of the one at
  `y` with the complementary invariance, which again forces `Δ = 0` on `y`;
* `classB`: the chain `α (-k v) = Θ y`, `1 ≤ k < ord v`, ends at `α v = Θ y = -α v`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {K : Type*} [Field K] {p q w h T nmax : ℕ} {Θ z bl c : ℤ → K}

namespace LeadData

variable (D : LeadData K p q w h T nmax Θ z bl c)
include D

theorem modeq_zero_neg {a : ℤ} (h : -a ≡ 0 [ZMOD q]) : a ≡ 0 [ZMOD q] := by
  have := h.neg
  simpa using this

theorem not_w_add {s : ℤ} (hs : ¬ s ≡ 0 [ZMOD q]) : ¬ ((w : ℤ) + s ≡ (w : ℤ) [ZMOD q]) := by
  intro hcon
  apply hs
  apply modeq_of_zmod
  have a := zmod_of_modeq hcon
  push_cast at a ⊢
  linear_combination a

/-- `α` is constant on residue classes. -/
theorem α_cls {s s' : ℤ} (hs : ¬ s ≡ 0 [ZMOD q]) (hss : s' ≡ s [ZMOD q]) :
    Θ ((w : ℤ) + s') = Θ ((w : ℤ) + s) := by
  apply D.Θ_cls (D.not_w_add hs)
  exact (Int.ModEq.refl (w : ℤ)).add hss

/-- `α` is odd. -/
theorem α_odd {s : ℤ} (hs : ¬ s ≡ 0 [ZMOD q]) :
    Θ ((w : ℤ) + -s) = - Θ ((w : ℤ) + s) := by
  have hr := D.hΘrefl ((w : ℤ) + s) ((h : ℤ) - s) (by
    rw [show (w : ℤ) + s + ((h : ℤ) - s) = (w : ℤ) + h by ring])
  have hs' : ¬ -s ≡ 0 [ZMOD q] := fun h' => hs (by simpa using h'.neg)
  have e : Θ ((h : ℤ) - s) = Θ ((w : ℤ) + -s) := by
    apply D.Θ_cls (D.not_w_add hs')
    apply modeq_of_zmod
    have a2 := D.hhwz
    push_cast
    linear_combination a2
  rw [e] at hr
  linear_combination hr

/-- **The chain step.**  At a class `y` with a nonzero difference, `Θ y ≠ 0` and
`Θ (y + h - T) = -Θ y`: a nongrid shift `n ≡ s` with `α (s + v) = Θ y` has `α s = Θ y`. -/
theorem chain_step [CharZero K]
    (hA : ¬ ((T : ZMod q) = w) → ∀ y : ℤ, y ≡ (w : ℤ) [ZMOD q] → c (y + q) = c y)
    {y : ℤ} (hyw : ¬ y ≡ (w : ℤ) [ZMOD q]) (hyT : ¬ y ≡ (T : ℤ) [ZMOD q])
    (hbad : ∃ j : ℤ, j ≡ y [ZMOD q] ∧ qdiff q c j ≠ 0)
    (hκ : Θ (y + h - T) = - Θ y) (hβ : Θ y ≠ 0)
    {s : ℤ} (hs0 : ¬ s ≡ 0 [ZMOD q]) (hsv : ¬ s + (y - T) ≡ 0 [ZMOD q])
    (hαs : Θ ((w : ℤ) + (s + (y - T))) = Θ y) :
    Θ ((w : ℤ) + s) = Θ y := by
  classical
  by_contra hne
  have hq0 := D.q_pos
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq0
  obtain ⟨j0, hj0, hd0⟩ := hbad
  -- the nongrid shift `n ≡ s`
  obtain ⟨n, hn_eq⟩ : ∃ n : ℕ, (n : ℤ) = s % (q : ℤ) :=
    ⟨(s % (q : ℤ)).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ.ne')⟩
  have hns : (n : ℤ) ≡ s [ZMOD q] := by rw [hn_eq]; exact Int.mod_modEq s q
  have hn0 : n ≠ 0 := by
    rintro rfl
    apply hs0
    have : (q : ℤ) ∣ s := Int.dvd_of_emod_eq_zero (by simpa using hn_eq.symm)
    exact (Int.modEq_zero_iff_dvd).mpr this
  have hnq : n < q := by
    have := Int.emod_lt_of_pos s hqZ
    omega
  have hnmax : n ≤ nmax := by have := D.hqn; omega
  have hnp : h + n < p := by have := D.hhq; omega
  have hn_z : (n : ZMod q) = (s : ZMod q) := by
    have := zmod_of_modeq hns
    simpa using this
  have hh_z := D.hhwz
  have hy'T : ¬ y + n ≡ (T : ℤ) [ZMOD q] := by
    intro hcon
    apply hsv
    apply modeq_of_zmod
    have a := zmod_of_modeq hcon
    push_cast at a ⊢
    linear_combination a - hn_z
  have hR : ∀ j : ℤ, j ≡ y [ZMOD q] →
      (Θ ((w : ℤ) + s) - Θ y) * qdiff q c j = (Θ ((w : ℤ) + s) + Θ y) * qdiff q c (j + n) := by
    intro j hj
    have hjw : ¬ j ≡ (w : ℤ) [ZMOD q] := fun h' => hyw (hj.symm.trans h')
    have hjn : ¬ (j + n ≡ (T : ℤ) [ZMOD q]) := fun h' => hy'T ((hj.add_right (n : ℤ)).symm.trans h')
    have hr := D.relR hnmax hnp hjw hjn
    have e1 : Θ ((h : ℤ) + n) = Θ ((w : ℤ) + s) := by
      apply D.Θ_cls (D.not_w_add hs0)
      apply modeq_of_zmod
      push_cast
      linear_combination hh_z + hn_z
    have e2 : Θ (j + ((h : ℤ) + n) - T) = Θ y := by
      rw [← hαs]
      apply D.Θ_cls (D.not_w_add hsv)
      apply modeq_of_zmod
      have a := zmod_of_modeq hj
      push_cast
      linear_combination a + hh_z + hn_z
    have e3 : Θ j = Θ y := D.Θ_cls hyw hj
    rw [e1, e2, e3] at hr
    unfold qdiff
    exact hr
  by_cases hb' : ∀ j' : ℤ, j' ≡ y + n [ZMOD q] → qdiff q c j' = 0
  · have h1 : (Θ ((w : ℤ) + s) - Θ y) * qdiff q c j0 = 0 := by
      rw [hR j0 hj0, hb' _ (hj0.add_right (n : ℤ)), mul_zero]
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact hne (sub_eq_zero.mp h2)
    · exact hd0 h2
  · push_neg at hb'
    obtain ⟨j1, hj1, hd1⟩ := hb'
    have hy'w : ¬ y + n ≡ (w : ℤ) [ZMOD q] := by
      intro hyw'
      have hTw : ¬ ((T : ZMod q) = w) := by
        intro hTw
        apply hy'T
        refine hyw'.trans (modeq_of_zmod ?_)
        simpa using hTw.symm
      exact hd1 (sub_eq_zero.mpr (hA hTw j1 (hj1.trans hyw')))
    have hκ' := D.bad_n0 hy'w hy'T hj1 hd1
    have e4 : Θ (y + n + h - T) = Θ y := by
      rw [← hαs]
      apply D.Θ_cls (D.not_w_add hsv)
      apply modeq_of_zmod
      push_cast
      linear_combination hn_z + hh_z
    have hΘy' : Θ (y + n) = - Θ y := by linear_combination hκ' - e4
    have ha : Θ ((w : ℤ) + s) - Θ y ≠ 0 := sub_ne_zero.mpr hne
    have hinv : ∀ x : ℕ, 0 < x → x < p → x ≤ nmax → q ∣ x → Θ ((h : ℤ) + x) ≠ 0 →
        QInv q c y (x : ℤ) := by
      intro x hx0 hxp hxn hxq hxθ
      have hxp' : h + x < p := by have := D.shift x hx0 hxp hxq hxθ; omega
      have hxqZ : (q : ℤ) ∣ (x : ℤ) := by exact_mod_cast hxq
      by_cases hxe : Θ ((h : ℤ) + x) + Θ y = 0
      · have hne2 : Θ ((h : ℤ) + x) + Θ (y + n) ≠ 0 := by
          rw [hΘy']
          intro h0
          apply hβ
          have h2 : (2 : K) * Θ y = 0 := by linear_combination -h0 + 2 * hxe - hxe
          exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
        intro j hj
        have hjx : j + x ≡ y [ZMOD q] := by
          simpa using hj.add (Int.modEq_zero_iff_dvd.mpr hxqZ)
        have h1 := hR j hj
        have h2 := hR (j + x) hjx
        have h3 := D.bad_grid hy'w hy'T hκ' hxn hxp' hxqZ (j := j + n) (hj.add_right (n : ℤ))
        have h4 : qdiff q c (j + n + x) = qdiff q c (j + n) := by
          have := (mul_eq_zero.mp h3).resolve_left hne2
          linear_combination this
        have h5 : j + x + n = j + n + x := by ring
        rw [h5, h4] at h2
        have h6 : (Θ ((w : ℤ) + s) - Θ y) * (qdiff q c (j + x) - qdiff q c j) = 0 := by
          linear_combination h2 - h1
        have := (mul_eq_zero.mp h6).resolve_left ha
        linear_combination this
      · intro j hj
        have := D.bad_grid hyw hyT hκ hxn hxp' hxqZ hj
        have h7 := (mul_eq_zero.mp this).resolve_left hxe
        linear_combination h7
    exact hd0 (D.qdiff_zero_of_inv hinv j0 hj0)

/-- **The two-private classes.**  Given the one-ended class (when `T ≢ w`), the list `c` repeats
under `j ↦ j + q` at every `y ≢ w`, `y ≢ T (mod q)`. -/
theorem classB [CharZero K]
    (hA : ¬ ((T : ZMod q) = w) → ∀ y : ℤ, y ≡ (w : ℤ) [ZMOD q] → c (y + q) = c y) :
    ∀ y : ℤ, ¬ y ≡ (w : ℤ) [ZMOD q] → ¬ y ≡ (T : ℤ) [ZMOD q] → c (y + q) = c y := by
  classical
  intro y hyw hyT
  by_contra hne
  have hq0 := D.q_pos
  have hdy : qdiff q c y ≠ 0 := sub_ne_zero.mpr hne
  have hbad : ∃ j : ℤ, j ≡ y [ZMOD q] ∧ qdiff q c j ≠ 0 := ⟨y, Int.ModEq.refl y, hdy⟩
  have hκ := D.bad_n0 hyw hyT (Int.ModEq.refl y) hdy
  have hh_z := D.hhwz
  -- `Θ y ≠ 0`
  have hβ : Θ y ≠ 0 := by
    intro h0
    apply hdy
    refine D.qdiff_zero_of_inv (y := y) (fun x hx0 hxp hxn hxq hxθ => ?_) y (Int.ModEq.refl y)
    intro j hj
    have hxp' : h + x < p := by have := D.shift x hx0 hxp hxq hxθ; omega
    have hxqZ : (q : ℤ) ∣ (x : ℤ) := by exact_mod_cast hxq
    have := D.bad_grid hyw hyT hκ hxn hxp' hxqZ hj
    have h7 := (mul_eq_zero.mp this).resolve_left (by rw [h0, add_zero]; exact hxθ)
    linear_combination h7
  -- the level `v = y - T`
  have hv0 : ¬ y - (T : ℤ) ≡ 0 [ZMOD q] := fun h' => hyT (by
    have := h'.add_right (T : ℤ)
    simpa using this)
  have hαv : Θ ((w : ℤ) + (y - T)) = - Θ y := by
    rw [← hκ]
    symm
    apply D.Θ_cls (D.not_w_add hv0)
    apply modeq_of_zmod
    push_cast
    linear_combination hh_z
  have hαnv : Θ ((w : ℤ) + -(y - T)) = Θ y := by
    rw [D.α_odd hv0, hαv]; ring
  -- the chain `α (-k v) = Θ y`
  have chain : ∀ k : ℕ, 1 ≤ k →
      (∀ i : ℕ, 1 ≤ i → i ≤ k → ¬ ((i : ℤ) * (y - T) ≡ 0 [ZMOD q])) →
      Θ ((w : ℤ) + (-(k : ℤ) * (y - T))) = Θ y := by
    intro k hk1
    induction k, hk1 using Nat.le_induction with
    | base => intro _; simpa using hαnv
    | succ k hk ih =>
      intro hall
      have hk' := hall k hk (by omega)
      have hk1' := hall (k + 1) (by omega) le_rfl
      have e : -((k + 1 : ℕ) : ℤ) * (y - T) + (y - T) = -(k : ℤ) * (y - T) := by push_cast; ring
      refine D.chain_step hA hyw hyT hbad hκ hβ (s := -((k + 1 : ℕ) : ℤ) * (y - T)) ?_ ?_ ?_
      · intro h'
        apply hk1'
        rw [neg_mul] at h'
        exact D.modeq_zero_neg h'
      · rw [e]
        intro h'
        apply hk'
        rw [neg_mul] at h'
        exact D.modeq_zero_neg h'
      · rw [e]
        exact ih (fun i hi1 hik => hall i hi1 (by omega))
  have hex : ∃ m : ℕ, 0 < m ∧ (m : ℤ) * (y - T) ≡ 0 [ZMOD q] :=
    ⟨q, hq0, Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)⟩
  have hm_spec := Nat.find_spec hex
  have hm_min : ∀ i : ℕ, i < Nat.find hex → ¬ (0 < i ∧ (i : ℤ) * (y - T) ≡ 0 [ZMOD q]) :=
    fun i hi => Nat.find_min hex hi
  have hm2 : 2 ≤ Nat.find hex := by
    by_contra hlt
    have h1 : Nat.find hex = 1 := by have := hm_spec.1; omega
    apply hv0
    have := hm_spec.2
    rw [h1] at this
    simpa using this
  have key := chain (Nat.find hex - 1) (by omega)
    (fun i hi1 hik h' => hm_min i (by omega) ⟨by omega, h'⟩)
  have hcls : (-(((Nat.find hex - 1 : ℕ) : ℤ)) * (y - T)) ≡ (y - T) [ZMOD q] := by
    have e : -(((Nat.find hex - 1 : ℕ) : ℤ)) * (y - T) =
        (y - T) - ((Nat.find hex : ℕ) : ℤ) * (y - T) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ Nat.find hex)]; ring
    rw [e]
    simpa using (Int.ModEq.refl (y - T)).sub hm_spec.2
  have h8 := D.α_cls hv0 hcls
  rw [key, hαv] at h8
  apply hβ
  have h2 : (2 : K) * Θ y = 0 := by linear_combination h8
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

end LeadData

end SkewRestorationClock.Domino
