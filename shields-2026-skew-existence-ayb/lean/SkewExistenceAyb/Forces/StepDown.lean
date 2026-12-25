/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.Masks

/-!
# The step down of `subsec:force-lines`

From the ending of level `i + 1` and the initial unit, the difference of the two inputs begins at
`s = a_{i+1} - a_i`.  Shifted down by `s` it is homogeneous on the translated union of the two
masks over their common tests, with head one; so when that union has excess at most one it has
excess exactly one, and it is the ending of level `i`.

* `vec_mem_homog_iff`: `V(E)` as conditions on series.
* `shift_mem_homog`: a homogeneous series beginning at `s`, shifted down.
* `excess_one_of_le`: a nonzero head forces the excess up to one.
* `step_down`: one level.
* `sub_mem_homog_union`: the difference of two homogeneous inputs.
* `ending_masks`: all levels below the top.

That each translated union has excess at most one (both endings contain the seats of `Z_i`, with
one changed seat each) is a hypothesis: it uses first-item separation on the capped masks and the
turns.  So are the top input and the unit's masks on the windows.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
open PowerSeries (coeff)

/-- **`V(E)` for a series**: inputs on `S` and no heat output on `P`. -/
theorem vec_mem_homog_iff {n : ℕ} (S P : Finset (Fin (n + 1))) (D : PowerSeries HField) :
    vec n D ∈ homog S P ↔
      (∀ x : Fin (n + 1), x ∉ S → coeff x.val D = 0) ∧ ∀ p ∈ P, coeff p.val (hS * D) = 0 := by
  have e : heatSquare n *ᵥ vec n D = vec n (hS * D) := by
    rw [heatSquare_eq_toep, toep_mulVec_vec]
  rw [mem_homog, e]
  exact Iff.rfl

/-- **The shifted difference.**  `D = κ z^s W` homogeneous on `[0, n]` gives `W` homogeneous on
`[0, m]`, `s + m ≤ n`, for any translated masks: inputs containing those of the difference and
tests among them. -/
theorem shift_mem_homog {n m s : ℕ} (fits : s + m ≤ n) {S P : Finset (Fin (n + 1))}
    {S' P' : Finset (Fin (m + 1))} {κ : HField} (κ0 : κ ≠ 0) (D W : PowerSeries HField)
    (hD : D = PowerSeries.C κ * PowerSeries.X ^ s * W) (mem : vec n D ∈ homog S P)
    (inputs : ∀ x : Fin (m + 1), ∀ y ∈ S, y.val = s + x.val → x ∈ S')
    (tests : ∀ p ∈ P', ∃ q ∈ P, q.val = s + p.val) : vec m W ∈ homog S' P' := by
  obtain ⟨supp, test⟩ := (vec_mem_homog_iff S P D).1 mem
  have shift : ∀ (F : PowerSeries HField) (t : ℕ),
      coeff (s + t) (PowerSeries.C κ * PowerSeries.X ^ s * F) = κ * coeff t F := by
    intro F t
    rw [mul_assoc, PowerSeries.coeff_C_mul, add_comm, PowerSeries.coeff_X_pow_mul]
  refine (vec_mem_homog_iff S' P' W).2 ⟨fun x hx => ?_, fun p hp => ?_⟩
  · have xm := x.isLt
    set y : Fin (n + 1) := ⟨s + x.val, by omega⟩ with hy
    have v := supp y fun c => hx (inputs x y c rfl)
    change coeff (s + x.val) D = 0 at v
    rw [hD, shift] at v
    exact (mul_eq_zero.1 v).resolve_left κ0
  · obtain ⟨q, qP, qv⟩ := tests p hp
    have t := test q qP
    have e : hS * D = PowerSeries.C κ * PowerSeries.X ^ s * (hS * W) := by
      rw [hD]
      ring
    rw [e, qv, shift] at t
    exact (mul_eq_zero.1 t).resolve_left κ0

/-- **Positivity forces the excess.**  A head-one homogeneous input on a mask of excess at most
one has excess exactly one. -/
theorem excess_one_of_le {n : ℕ} {S P : Finset (Fin (n + 1))} {v : Fin (n + 1) → HField}
    (hv : v ∈ homog S P) (head : v 0 ≠ 0) (le : S.card ≤ P.card + 1) : S.card = P.card + 1 := by
  have pos := head_forces_excess hv head (Fin.last n)
  rw [filter_true_of_mem fun x _ => Fin.le_last x,
    filter_true_of_mem fun x _ => Fin.le_last x] at pos
  omega

/-- **The step down.**  `V` is the input of level `i + 1` on the line with coefficients
`c_h / c_{i+1}`, `u` the initial unit, `D = V - u` homogeneous on `[0, n]` over `(S, P)`, the
union of their inputs over their common tests.  Then there is an input of level `i` on its line,
with head one, homogeneous on any translate `(S', P')` of that union. -/
theorem step_down {j i n m : ℕ} (ji : j ≤ i) (c : ℕ → HField) (ci : c i ≠ 0)
    (ci1 : c (i + 1) ≠ 0) (date : ℕ → ℕ) (pos : 0 < date i)
    (mono : ∀ h ∈ Icc j i, 0 < date h ∧ date h ≤ date i)
    (strict : ∀ h ∈ Icc j i, h < i → date h < date i) (lt : date i < date (i + 1))
    (u V : PowerSeries HField) (u0 : coeff 0 u = 1)
    (line : PowerSeries.X ^ date (i + 1) ∣ V - u * ∑ h ∈ Icc j (i + 1),
      PowerSeries.C (c h / c (i + 1)) * PowerSeries.X ^ (date (i + 1) - date h))
    (fits : date (i + 1) - date i + m ≤ n) {S P : Finset (Fin (n + 1))}
    (difference : vec n (V - u) ∈ homog S P) {S' P' : Finset (Fin (m + 1))}
    (inputs : ∀ x : Fin (m + 1), ∀ y ∈ S, y.val = date (i + 1) - date i + x.val → x ∈ S')
    (tests : ∀ p ∈ P', ∃ q ∈ P, q.val = date (i + 1) - date i + p.val) :
    ∃ W : PowerSeries HField, coeff 0 W = 1 ∧ vec m W ∈ homog S' P' ∧
      PowerSeries.X ^ date i ∣ W - u * ∑ h ∈ Icc j i,
        PowerSeries.C (c h / c i) * PowerSeries.X ^ (date i - date h) := by
  have dpos : ∀ h ∈ Icc j (i + 1), 0 < date h := by
    intro h hh
    rw [mem_Icc] at hh
    rcases eq_or_lt_of_le hh.2 with e | e
    · rw [e]
      omega
    · exact (mono h (mem_Icc.2 ⟨hh.1, Nat.lt_succ_iff.1 e⟩)).1
  have p1 : 0 < date (i + 1) := by omega
  have l' : PowerSeries.X ^ (date (i + 1) - 1 + 1) ∣ V - u * ∑ h ∈ Icc j (i + 1),
      PowerSeries.C (c h / c (i + 1))
        * PowerSeries.X ^ ((date (i + 1) - 1) - (date h - 1)) := by
    rw [Nat.sub_add_cancel p1,
      sum_congr rfl fun h hh => by
        rw [show date (i + 1) - 1 - (date h - 1) = date (i + 1) - date h by
          have := dpos h hh
          omega]]
    exact line
  obtain ⟨W, hD, hW⟩ := ending_line_descend u V c (fun h => date h - 1) j i ji ci ci1
    (fun h hh => by
      have := (mono h hh).2
      omega) (by omega) l'
  have back : ∑ h ∈ Icc j i, PowerSeries.C (c h / c i)
        * PowerSeries.X ^ ((date i - 1) - (date h - 1))
      = ∑ h ∈ Icc j i, PowerSeries.C (c h / c i) * PowerSeries.X ^ (date i - date h) :=
    sum_congr rfl fun h hh => by
      rw [show date i - 1 - (date h - 1) = date i - date h by
        have := (mono h hh).1
        omega]
  rw [show date (i + 1) - 1 - (date i - 1) = date (i + 1) - date i by omega] at hD
  rw [Nat.sub_add_cancel pos, back] at hW
  have W0 : coeff 0 W = 1 := by
    have z := (PowerSeries.X_pow_dvd_iff.1 hW) 0 pos
    rw [map_sub, sub_eq_zero] at z
    have s0 : coeff 0 (∑ h ∈ Icc j i,
        PowerSeries.C (c h / c i) * PowerSeries.X ^ (date i - date h)) = 1 := by
      rw [map_sum, sum_eq_single i]
      · rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_left (Nat.sub_self _).symm, div_self ci]
      · intro h hh ne
        rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right]
        have := strict h hh (lt_of_le_of_ne (mem_Icc.1 hh).2 ne)
        omega
      · exact fun c' => absurd (mem_Icc.2 ⟨ji, le_rfl⟩) c'
    rw [z, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, u0, s0, one_mul]
  exact ⟨W, W0, shift_mem_homog fits (div_ne_zero ci ci1) (V - u) W hD difference inputs tests,
    hW⟩

/-- A series homogeneous on two masks has homogeneous difference on the union of their inputs
over their common tests. -/
theorem sub_mem_homog_union {n : ℕ} {S₁ P₁ S₂ P₂ : Finset (Fin (n + 1))}
    {v w : Fin (n + 1) → HField} (hv : v ∈ homog S₁ P₁) (hw : w ∈ homog S₂ P₂) :
    v - w ∈ homog (S₁ ∪ S₂) (P₁ ∩ P₂) := by
  refine mem_homog.2 ⟨fun x hx => ?_, fun p hp => ?_⟩
  · rw [mem_union, not_or] at hx
    rw [Pi.sub_apply, (mem_homog.1 hv).1 x hx.1, (mem_homog.1 hw).1 x hx.2, sub_zero]
  · rw [mem_inter] at hp
    rw [mulVec_sub, Pi.sub_apply, (mem_homog.1 hv).2 p hp.1, (mem_homog.1 hw).2 p hp.2,
      sub_self]

/-- **The ending masks below the top.**  `T` is the top level, `V_T` its input, `(S_i, P_i)` the
mask of level `i` before its date.  On the window of level `i + 1` the unit is homogeneous on
`(Su_i, Pu_i)`, and `(S_i, P_i)` translates the union of the inputs of `(S_{i+1}, P_{i+1})` and
`(Su_i, Pu_i)` over their common tests, with excess at most one.  Then every level below the top
has an input on its line, with head one, homogeneous on its mask, and the mask has excess
one. -/
theorem ending_masks {j T : ℕ} (c : ℕ → HField) (c0 : ∀ h, j ≤ h → h ≤ T → c h ≠ 0)
    (date : ℕ → ℕ) (pos : ∀ h, j ≤ h → h ≤ T → 0 < date h)
    (apart : ∀ h i, j ≤ h → h < i → i ≤ T → date h < date i)
    (u : PowerSeries HField) (u0 : coeff 0 u = 1)
    (S P : ∀ i, Finset (Fin (date i - 1 + 1)))
    (Su Pu : ∀ i, Finset (Fin (date (i + 1) - 1 + 1)))
    (unit : ∀ i, j ≤ i → i < T → vec (date (i + 1) - 1) u ∈ homog (Su i) (Pu i))
    (inputs : ∀ i, j ≤ i → i < T → ∀ x : Fin (date i - 1 + 1), ∀ y ∈ S (i + 1) ∪ Su i,
      y.val = date (i + 1) - date i + x.val → x ∈ S i)
    (tests : ∀ i, j ≤ i → i < T → ∀ p ∈ P i, ∃ q ∈ P (i + 1) ∩ Pu i,
      q.val = date (i + 1) - date i + p.val)
    (excess : ∀ i, j ≤ i → i < T → (S i).card ≤ (P i).card + 1)
    (V₀ : PowerSeries HField) (head₀ : coeff 0 V₀ = 1)
    (mem₀ : vec (date T - 1) V₀ ∈ homog (S T) (P T))
    (line₀ : PowerSeries.X ^ date T ∣ V₀ - u * ∑ h ∈ Icc j T,
      PowerSeries.C (c h / c T) * PowerSeries.X ^ (date T - date h)) :
    ∀ i, j ≤ i → i ≤ T → ∃ V : PowerSeries HField, coeff 0 V = 1 ∧
      vec (date i - 1) V ∈ homog (S i) (P i) ∧
      PowerSeries.X ^ date i ∣ V - u * ∑ h ∈ Icc j i,
        PowerSeries.C (c h / c i) * PowerSeries.X ^ (date i - date h) ∧
      (i < T → (S i).card = (P i).card + 1) := by
  intro i ji iT
  induction iT using Nat.decreasingInduction with
  | self => exact ⟨V₀, head₀, mem₀, line₀, fun c' => absurd c' (lt_irrefl _)⟩
  | of_succ i iT ih =>
    obtain ⟨V, _, mem, line, _⟩ := ih (by omega)
    have le : date (i + 1) ≤ date T := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt iT) with e | e
      · rw [← e]
      · exact (apart (i + 1) T (by omega) e le_rfl).le
    have di := pos i ji (by omega)
    have lt := apart i (i + 1) ji (Nat.lt_succ_self i) (by omega)
    obtain ⟨W, W0, Wmem, Wline⟩ := step_down (j := j) (i := i) (n := date (i + 1) - 1) (m := date
      i - 1) ji c
      (c0 i ji (by omega)) (c0 (i + 1) (by omega) (by omega)) date di
      (fun h hh => by
        rw [mem_Icc] at hh
        refine ⟨pos h hh.1 (by omega), ?_⟩
        rcases eq_or_lt_of_le hh.2 with e | e
        · rw [e]
        · exact (apart h i hh.1 e (by omega)).le)
      (fun h hh hlt => apart h i (mem_Icc.1 hh).1 hlt (by omega)) lt u V u0 line
      (by omega) (difference := by
        have d := sub_mem_homog_union mem (unit i ji iT)
        have e : vec (date (i + 1) - 1) (V - u)
            = vec (date (i + 1) - 1) V - vec (date (i + 1) - 1) u := by
          funext x
          simp only [vec, map_sub, Pi.sub_apply]
        rw [e]
        exact d) (inputs i ji iT) (tests i ji iT)
    refine ⟨W, W0, Wmem, Wline, fun _ => excess_one_of_le Wmem ?_ (excess i ji iT)⟩
    change coeff 0 W ≠ 0
    rw [W0]
    exact one_ne_zero

end SkewExistenceAyb.Forces
