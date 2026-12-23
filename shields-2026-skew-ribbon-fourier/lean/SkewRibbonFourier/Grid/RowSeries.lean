/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonFourier.Grid.Defs

/-!
# Allowed entries of a row series

Formalizes `shields-2026-skew-ribbon-fourier.tex`, section `sec:joins` (`lem:grid`, `eq:coarse`).

For a bit word `b` and generators `h`, the pair of series `V = ser h b` and `(1 - H) V` has, in
each row `s ≥ 1`, exactly one entry that is not forced to vanish: `V s` if `b s`, and
`((1 - H) V) s = -(H V) s` otherwise.  `entryG h b s` is this allowed entry (and `h 0` at `s = 0`,
a placeholder that keeps the family indexed by `ℕ`).  Prescribing the allowed entries arbitrarily
determines the generators uniquely (`presH`, `entryG_presH`); with `h = X` this makes
`entry b = entryG X b` an algebraically independent family in `K = ℤ[X_l]`
(`algebraicIndependent_entry`).  `linear_coeff` is the linear-coefficient argument of the proof of
`lem:grid`.  Sorry-free.
-/

namespace SkewRibbonFourier

namespace Grid

open Finset

section Generic

variable {B : Type*} [CommRing B]

/-- The prefix series of a bit word over generic generators `h`: `ser h b 0 = 1`, a row `j ≥ 1`
with `b j` carries `∑_{0<l≤j} h_l · ser h b (j - l)`, any other row carries `0`
(`eq:slots`). -/
noncomputable def ser (h : ℕ → B) (b : ℕ → Prop) [DecidablePred b] (j : ℕ) : B :=
  if j = 0 then 1 else
    if b j then ∑ l ∈ (Ioc 0 j).attach, h l.1 * ser h b (j - l.1) else 0
termination_by j
decreasing_by
  have := Finset.mem_Ioc.mp l.2
  omega

variable (h : ℕ → B) (b : ℕ → Prop) [DecidablePred b]

theorem ser_zero : ser h b 0 = 1 := by
  rw [ser]; simp

theorem ser_pos {j : ℕ} (hj : 0 < j) :
    ser h b j = if b j then ∑ l ∈ Ioc 0 j, h l * ser h b (j - l) else 0 := by
  rw [ser]
  simp only [hj.ne', ↓reduceIte]
  by_cases hb : b j
  · simp only [hb, ↓reduceIte]
    exact Finset.sum_attach (Ioc 0 j) (fun l => h l * ser h b (j - l))
  · simp [hb]

/-- The allowed entry in row `s`: `ser h b s` if `b s`, and `((1 - H) V) s = -(H V) s` otherwise;
`h 0` in row `0`. -/
noncomputable def entryG (s : ℕ) : B :=
  if s = 0 then h 0 else
    if b s then ser h b s else -(∑ l ∈ Ioc 0 s, h l * ser h b (s - l))

theorem ser_map {C : Type*} [CommRing C] (ψ : B →+* C) (j : ℕ) :
    ψ (ser h b j) = ser (fun l => ψ (h l)) b j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [ser_zero]
    · rw [ser_pos h b hj, ser_pos _ b hj]
      split_ifs
      · rw [map_sum]
        refine sum_congr rfl fun l hl => ?_
        have := mem_Ioc.mp hl
        rw [map_mul, ih (j - l) (by omega)]
      · simp

theorem entryG_map {C : Type*} [CommRing C] (ψ : B →+* C) (s : ℕ) :
    ψ (entryG h b s) = entryG (fun l => ψ (h l)) b s := by
  unfold entryG
  split_ifs
  · rfl
  · exact ser_map h b ψ s
  · rw [map_neg, map_sum]
    congr 1
    refine sum_congr rfl fun l hl => ?_
    have := mem_Ioc.mp hl
    rw [map_mul, ser_map h b ψ (s - l)]

/-- The series with prescribed allowed entries `y`: `1` in row `0`, `y j` in a row with `b j`,
and `0` elsewhere. -/
def preV (y : ℕ → B) (j : ℕ) : B :=
  if j = 0 then 1 else if b j then y j else 0

/-- The generators determined by prescribed allowed entries `y`: row `s` of `H V` is solved for
`h s`. -/
noncomputable def presH (y : ℕ → B) (s : ℕ) : B :=
  if s = 0 then y 0 else
    (if b s then y s else -y s) - ∑ l ∈ (Ioo 0 s).attach, presH y l.1 * preV b y (s - l.1)
termination_by s
decreasing_by
  have := Finset.mem_Ioo.mp l.2
  omega

variable (y : ℕ → B)

theorem presH_pos {s : ℕ} (hs : 0 < s) :
    presH b y s = (if b s then y s else -y s) - ∑ l ∈ Ioo 0 s, presH b y l * preV b y (s - l) := by
  rw [presH]
  simp only [hs.ne', ↓reduceIte]
  congr 1
  exact Finset.sum_attach (Ioo 0 s) (fun l => presH b y l * preV b y (s - l))

theorem sum_Ioc_split {j : ℕ} (hj : 0 < j) (g : ℕ → B) :
    ∑ l ∈ Ioc 0 j, g l = g j + ∑ l ∈ Ioo 0 j, g l := by
  rw [← Ioo_insert_right hj, sum_insert (by simp)]

/-- The prescribed generators reproduce the prescribed series. -/
theorem ser_presH (j : ℕ) : ser (presH b y) b j = preV b y j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [ser_zero, preV]
    · rw [ser_pos _ b hj]
      have hpre : preV b y j = if b j then y j else 0 := by simp [preV, hj.ne']
      rw [hpre]
      by_cases hb : b j
      · simp only [hb, ↓reduceIte]
        rw [sum_Ioc_split hj, Nat.sub_self, ser_zero, mul_one, presH_pos b y hj]
        simp only [hb, ↓reduceIte]
        have : ∑ l ∈ Ioo 0 j, presH b y l * ser (presH b y) b (j - l)
            = ∑ l ∈ Ioo 0 j, presH b y l * preV b y (j - l) := by
          refine sum_congr rfl fun l hl => ?_
          have := mem_Ioo.mp hl
          rw [ih (j - l) (by omega)]
        rw [this]; ring
      · simp [hb]

/-- The prescribed generators have the prescribed allowed entries. -/
theorem entryG_presH (s : ℕ) : entryG (presH b y) b s = y s := by
  unfold entryG
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [presH]
  · simp only [hs.ne', ↓reduceIte]
    by_cases hb : b s
    · simp only [hb, ↓reduceIte]
      rw [ser_presH]; simp [preV, hs.ne', hb]
    · simp only [hb, ↓reduceIte]
      rw [sum_Ioc_split hs, Nat.sub_self, ser_zero, mul_one, presH_pos b y hs]
      simp only [hb, ↓reduceIte]
      have : ∑ l ∈ Ioo 0 s, presH b y l * ser (presH b y) b (s - l)
          = ∑ l ∈ Ioo 0 s, presH b y l * preV b y (s - l) := by
        refine sum_congr rfl fun l hl => ?_
        have := mem_Ioo.mp hl
        rw [ser_presH]
      rw [this]; ring

end Generic

/-! ### The ring `K` -/

section Ring

open MvPolynomial

variable (b : ℕ → Prop) [DecidablePred b]

theorem rowSeries_pos {j : ℕ} (hj : 0 < j) :
    rowSeries b j = if b j then ∑ l ∈ Ioc 0 j, (X l : K) * rowSeries b (j - l) else 0 := by
  rw [rowSeries]
  simp only [hj.ne', ↓reduceIte]
  by_cases hb : b j
  · simp only [hb, ↓reduceIte]
    exact Finset.sum_attach (Ioc 0 j) (fun l => (X l : K) * rowSeries b (j - l))
  · simp [hb]

/-- `rowSeries` is `ser` for the generators `X l`. -/
theorem rowSeries_eq_ser (j : ℕ) : rowSeries b j = ser (fun l => (X l : K)) b j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [rowSeries_zero, ser_zero]
    · rw [rowSeries_pos b hj, ser_pos _ b hj]
      split_ifs
      · refine sum_congr rfl fun l hl => ?_
        have := mem_Ioc.mp hl
        rw [ih (j - l) (by omega)]
      · rfl

/-- The allowed entries of the row series of `b` (with `X 0` in row `0`): row `s` of `V` if `b s`,
row `s` of `(1 - H) V` otherwise. -/
noncomputable def entry (s : ℕ) : K := entryG (fun l => (X l : K)) b s

/-- The allowed entries of a row series are algebraically independent over `ℤ`: prescribing them
arbitrarily determines the generators (`eq:coarse`). -/
theorem algebraicIndependent_entry : AlgebraicIndependent ℤ (entry b) := by
  rw [algebraicIndependent_iff_injective_aeval]
  set h : ℕ → K := presH b (fun s => (X s : K)) with hh
  let ψ : K →ₐ[ℤ] K := aeval h
  have key : ∀ p : K, ψ (aeval (entry b) p) = p := by
    intro p
    have : ψ.comp (aeval (entry b)) = AlgHom.id ℤ K := by
      refine MvPolynomial.algHom_ext fun s => ?_
      simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
      unfold entry
      have := entryG_map (fun l => (X l : K)) b ψ.toRingHom s
      have hψ : ∀ l, ψ (X l : K) = h l := fun l => aeval_X _ _
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hψ] at this
      rw [this]
      exact entryG_presH b (fun s => (X s : K)) s
    exact congrArg (fun φ => φ p) this
  intro p q hpq
  have := congrArg ψ hpq
  rwa [key, key] at this

/-- Linear-coefficient argument: if `x_j` is independent of the algebra generated by the other
members of an algebraically independent family, and `r x_j + s = 0` with `r, s` in that algebra,
then `r = 0`. -/
theorem linear_coeff {x : ℕ → K} (hx : AlgebraicIndependent ℤ x) (j : ℕ) {r s : K}
    (hr : r ∈ Algebra.adjoin ℤ (x '' {j}ᶜ)) (hs : s ∈ Algebra.adjoin ℤ (x '' {j}ᶜ))
    (h : r * x j + s = 0) : r = 0 := by
  have ht := hx.transcendental_adjoin (s := {j}ᶜ) (i := j) (by simp)
  by_contra hr0
  apply ht
  refine ⟨Polynomial.C ⟨r, hr⟩ * Polynomial.X + Polynomial.C ⟨s, hs⟩, ?_, ?_⟩
  · intro hp
    have := congrArg (fun p => p.coeff 1) hp
    simp only [Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_C_zero,
      Polynomial.coeff_C_succ, add_zero, Polynomial.coeff_zero] at this
    exact hr0 (congrArg Subtype.val this)
  · simpa using h

end Ring

end Grid

end SkewRibbonFourier
