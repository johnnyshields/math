/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.PriorForceColumnLowSide

/-! # The actual first post of two positioned columns

The post is selected from the difference of the actual two measured columns.
Its true offset from the input column is retained; no two individual weights are
assumed zero. -/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.ForceInputs SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Forces SkewExistenceAyb.ClosingColumn SkewExistenceAyb.ClosingInternal

variable {X : Diagram} {N : ℕ} {hX : IsConnectedSkew X} {hN : span X = N}

/-- A nonzero genuine post residual has a first actual differing physical row.
The common initial reference cancels, so it is exactly a difference of the two
moved-head kernel entries, with both addresses in the span. -/
theorem first_positioned_post_column {G G' C B c D K : ℕ} (col : Fin (C + 1))
    (placed : PlacedSlabs (isConnectedSkew_rotate hX) (span_turn hN) G G' B c D)
    (colB : col.val < B) (KB : K < B) (fit : K ≤ C)
    (existsPost : ∃ y, col.val < y ∧ y ≤ K ∧
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col y ≠
        columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col y) :
    ∃ d, 0 < d ∧ col.val + d ≤ K ∧ G + (col.val + d) < N ∧ G' + (col.val + d) < N ∧
      kernelEntry (isConnectedSkew_rotate hX) (span_turn hN) (G + (col.val + d)) (G + col.val) ≠
        kernelEntry (isConnectedSkew_rotate hX) (span_turn hN) (G' + (col.val + d)) (G' + col.val) ∧
      (∀ r, 0 < r → r < d →
        columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (col.val + r) =
          columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col (col.val + r)) := by
  classical
  have some : ∃ d, 0 < d ∧ col.val + d ≤ K ∧
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (col.val + d) ≠
        columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col (col.val + d) := by
    obtain ⟨y, yc, yK, diff⟩ := existsPost
    refine ⟨y - col.val, by omega, by omega, ?_⟩
    simpa only [Nat.add_sub_of_le (by omega : col.val ≤ y)] using diff
  let d := Nat.find some
  have spec := Nat.find_spec some
  have Gspan : G + B - 1 < N := by
    have e := placed.stop.1
    rw [span_turn hN] at e
    exact e
  have G'span : G' + B - 1 < N := by
    have e := placed.stop'.1
    rw [span_turn hN] at e
    exact e
  have diff : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (col.val + d) ≠
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col (col.val + d) := spec.2.2
  have physical : kernelEntry (isConnectedSkew_rotate hX) (span_turn hN) (G + (col.val + d)) (G + col.val) ≠
      kernelEntry (isConnectedSkew_rotate hX) (span_turn hN) (G' + (col.val + d)) (G' + col.val) := by
    intro eq
    apply diff
    rw [columnDifference, columnDifference, ite_eq_left (by omega), ite_eq_left (by omega), eq]
  refine ⟨d, spec.1, spec.2.1, by omega, by omega, physical, ?_⟩
  intro r r0 rd
  by_contra neq
  have minimal := Nat.find_min' some ⟨r0, by omega, neq⟩
  omega

/-- The actual first-difference post appears as one term, not two independently
zeroed weights. Every earlier post row cancels in the ordered comparison. -/
theorem positioned_first_post_two_term {G G' C B c D e z x t d : ℕ}
    (col : Fin (C + 1)) (Q : ℕ → ZMod B → HField)
    (placed : PlacedSlabs (isConnectedSkew_rotate hX) (span_turn hN) G G' B c D)
    (colB : col.val < B) (ccol : c < col.val) (d0 : 0 < d)
    (sumDate : x + t = col.val + d)
    (first : ColumnDirections B c e z x Q
      (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col))
    (second : ColumnDirections B c e z x Q
      (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col))
    (tz : t < z) (h : ℤ)
    (h₁ : 1 ≤ (e : ℤ) + h) (h₂ : (e : ℤ) + h ≤ B)
    (h₃ : 0 < (x + t : ℤ) + h) (h₄ : (x + t : ℤ) + h < B + ((c : ℤ) - e))
    (h₅ : ¬(B : ℤ) ∣ (x + t : ℤ) + h) (h₆ : (e : ℤ) + h ≠ c)
    (quiet : ∀ r, 0 < r → r < d →
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (col.val + r) =
        columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col (col.val + r)) :
    let p := col.val - c
    let T := col.val + d
    (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col p -
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col p) *
        (Q (T - p) ((h : ZMod B) + p) - Q (T - p) (h : ZMod B)) +
    (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col T -
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col T) *
        (Q 0 ((h : ZMod B) + T) - Q 0 (h : ZMod B)) = 0 := by
  have eq := positioned_ordered_corner_plus_post (hX := hX) (hN := hN) col Q placed colB ccol
    (by omega : col.val ≤ x + t) first second tz h h₁ h₂ h₃ h₄ h₅ h₆
  let F : ℕ → HField := fun y =>
    (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col y -
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col y) *
        (Q (x + t - y) ((h : ZMod B) + y) - Q (x + t - y) (h : ZMod B))
  have last : col.val + d ∈ Ioc col.val (x + t) := mem_Ioc.2 ⟨by omega, by omega⟩
  have post : (∑ y ∈ Ioc col.val (x + t), F y) = F (col.val + d) := by
    refine sum_eq_single (col.val + d) (fun y hy neq => ?_) (fun h => (h last).elim)
    have hy' := mem_Ioc.1 hy
    have r0 : 0 < y - col.val := by omega
    have rd : y - col.val < d := by omega
    have e := quiet (y - col.val) r0 rd
    have add : col.val + (y - col.val) = y := Nat.add_sub_of_le (by omega)
    rw [add] at e
    dsimp [F]
    rw [e, sub_self, zero_mul]
  change _ + ∑ y ∈ Ioc col.val (x + t), F y = 0 at eq
  rw [post] at eq
  simpa only [F, sumDate, Nat.sub_self] using eq

/-- At the first post, a real `PostSite` on both columns pays every earlier
post term up to the earlier of the two measured dates. At a tie the residual
is their difference; at a strict first date it is the active column itself. -/
theorem two_physical_post_sites_before_first {G G' C d d' : ℕ}
    (col : Fin (C + 1)) {J J' : Finset ℕ} {A R A' R' : ℕ → ℕ}
    (site : PostSite (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col)
      col.val d J A R)
    (site' : PostSite (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col)
      col.val d' J' A' R')
    (dmin : d ≤ d') :
    (∀ r, 0 < r → r < d →
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (col.val + r) =
        columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col (col.val + r)) ∧
    (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (col.val + d) -
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col (col.val + d) =
        if d = d' then
          columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (col.val + d) -
            columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col (col.val + d)
        else columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (col.val + d)) := by
  constructor
  · intro r r0 rd
    rw [site.quiet _ (by omega) (by omega), site'.quiet _ (by omega) (by omega)]
  · by_cases eq : d = d'
    · simp [eq]
    · rw [ite_eq_right eq, site'.quiet _ (by have := site.n_pos; omega) (by omega), sub_zero]

/-- The two retained actual weights give the measured slope on any fitted two-term
ordered test. Neither individual weight is assumed zero; the post difference must
be nonzero, including at a tied first date. -/
theorem positioned_post_measured_slope {G G' C B K p T a b : ℕ}
    (col : Fin (C + 1)) (Q : ℕ → ZMod B → HField) (h : ℤ)
    (lam : HField) (lam0 : lam ≠ 0) (a0 : 0 < a) (b0 : 0 < b) (neq : a ≠ b)
    (crossWeight : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col p -
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col p = lam * (a : HField))
    (postWeight : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col T -
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col T = lam * (b : HField))
    (u v : HField)
    (crossRead : Q (K - p) ((h : ZMod B) + p) - Q (K - p) (h : ZMod B) = u)
    (postRead : Q (K - T) ((h : ZMod B) + T) - Q (K - T) (h : ZMod B) = -v)
    (equation :
      (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col p -
        columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col p) *
        (Q (K - p) ((h : ZMod B) + p) - Q (K - p) (h : ZMod B)) +
      (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col T -
        columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col T) *
        (Q (K - T) ((h : ZMod B) + T) - Q (K - T) (h : ZMod B)) = 0) :
    v = algebraMap ℚ HField ((a : ℚ) / b) * u ∧
      (a : ℚ) / b ≠ 1 ∧ (a : ℚ) / b ≠ -1 := by
  rw [crossWeight, postWeight, crossRead, postRead] at equation
  have balanced : (a : HField) * u - (b : HField) * v = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left lam0
    linear_combination equation
  have bc : (b : HField) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt b0)
  have value : v = algebraMap ℚ HField ((a : ℚ) / b) * u := by
    have e := sub_eq_zero.mp balanced
    calc
      v = ((a : HField) * u) / (b : HField) :=
        (eq_div_iff bc).2 (by simpa only [mul_comm] using e.symm)
      _ = algebraMap ℚ HField ((a : ℚ) / b) * u := by push_cast; ring
  have qb : (b : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt b0)
  have qpos : 0 < (a : ℚ) / b := by positivity
  have q1 : (a : ℚ) / b ≠ 1 := by
    intro eq
    have e : (a : ℚ) = b := (div_eq_one_iff_eq qb).1 eq
    exact neq (by exact_mod_cast e)
  exact ⟨value, q1, by linarith⟩

/-- On the strict first-post branch the actual `PostSite` comparison supplies
all quiet rows, and the ordered equation becomes a crossing term plus the
nonzero first post coefficient. -/
theorem positioned_strict_first_post_equation {G G' C B c D e z x t d d' : ℕ}
    (col : Fin (C + 1)) (Q : ℕ → ZMod B → HField)
    (placed : PlacedSlabs (isConnectedSkew_rotate hX) (span_turn hN) G G' B c D)
    (colB : col.val < B) (ccol : c < col.val)
    {J J' : Finset ℕ} {A R A' R' : ℕ → ℕ}
    (site : PostSite (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col)
      col.val d J A R)
    (site' : PostSite (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col)
      col.val d' J' A' R')
    (strict : d < d') (sumDate : x + t = col.val + d)
    (first : ColumnDirections B c e z x Q
      (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col))
    (second : ColumnDirections B c e z x Q
      (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col))
    (tz : t < z) (h : ℤ)
    (h₁ : 1 ≤ (e : ℤ) + h) (h₂ : (e : ℤ) + h ≤ B)
    (h₃ : 0 < (x + t : ℤ) + h) (h₄ : (x + t : ℤ) + h < B + ((c : ℤ) - e))
    (h₅ : ¬(B : ℤ) ∣ (x + t : ℤ) + h) (h₆ : (e : ℤ) + h ≠ c) :
    let p := col.val - c
    let T := col.val + d
    columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col T ≠ 0 ∧
    (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col p -
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col p) *
        (Q (T - p) ((h : ZMod B) + p) - Q (T - p) (h : ZMod B)) +
    columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col T *
        (Q 0 ((h : ZMod B) + T) - Q 0 (h : ZMod B)) = 0 := by
  have pair := two_physical_post_sites_before_first (hX := hX) (hN := hN) col site site' (by omega)
  have eq := positioned_first_post_two_term (hX := hX) (hN := hN) col Q placed colB ccol
    site.n_pos sumDate first second tz h h₁ h₂ h₃ h₄ h₅ h₆ pair.1
  have secondZero := site'.quiet (col.val + d) (by have := site.n_pos; omega) (by omega)
  refine ⟨site.nonzero, ?_⟩
  simpa only [secondZero, sub_zero] using eq

end SkewExistenceAyb.DescLoad
