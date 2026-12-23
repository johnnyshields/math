/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewAreaInduction.PathContinuant
import Mathlib.Data.Multiset.MapFold

/-!
# Reflected-shell inverse at constant resonance

The endpoint edge is read from the inherited weighted minor sum. Faithfulness
with a fixed predecessor returns the next reflected pair, and the exact shell
recurrence returns the observations of the remaining interval. Only one
central run can require the directed incidence multiset.
-/

namespace SkewAreaInduction.ContinuantPath

open Polynomial

variable {K V : Type*} [Field K]

private def walk (diag : V → K) (edge : V → V → K) (x : V) (xs : List V) :
    ContinuantPath K := ofRuns edge x (diag x) (xs.map fun v => (v, diag v))

private def lastRun (x : V) (xs : List V) : V := (x :: xs).getLast (by simp)


omit [Field K] in
private theorem walk_snoc (diag : V → K) (edge : V → V → K) (x y : V) (xs : List V) :
    walk diag edge x (xs ++ [y]) =
      (walk diag edge x xs).snoc (edge (lastRun x xs) y) (diag y) := by
  induction xs generalizing x with
  | nil => rfl
  | cons v vs ih =>
    change cons (diag x) (edge x v) (walk diag edge v (vs ++ [y])) =
      cons (diag x) (edge x v) ((walk diag edge v vs).snoc (edge (lastRun v vs) y) (diag y))
    rw [ih]

omit [Field K] in
private theorem walk_length (diag : V → K) (edge : V → V → K) (x : V) (xs : List V) :
    (walk diag edge x xs).length = xs.length + 1 := by
  induction xs generalizing x with
  | nil => rfl
  | cons v vs ih =>
    change (walk diag edge v vs).length + 1 = (v :: vs).length + 1
    rw [ih, List.length_cons]

/-- The directed incidence multiset of interior runs before choosing a global
half-turn. Repeated runs and selfrotating runs keep their multiplicities. -/
def directedIncidence (rot : V → V) (xs : List V) : Multiset V :=
  (xs : Multiset V) + ((xs.map rot : List V) : Multiset V)

private theorem incidence_append (rot : V → V) (xs ys : List V) :
    directedIncidence rot (xs ++ ys) = directedIncidence rot xs + directedIncidence rot ys := by
  simp only [directedIncidence, List.map_append, ← Multiset.coe_add]
  ac_rfl

/-- Equality of the three boundary observations and constancy of the
one-end difference return the entire interior run list up to one reflection.
The outside endpoints have already been fixed in the same orientation. -/
theorem resonant_interior_word [CharZero K]
    (diag : V → K) (edge : V → V → K) (rot : V → V)
    (hrot : Function.Involutive rot) (hdiag : ∀ x, diag (rot x) = diag x)
    (hreflect : ∀ x y, edge (rot y) (rot x) = edge x y)
    (hinj : ∀ x, Function.Injective (edge x)) (hnz : ∀ x y, edge x y ≠ 0)
    (a x y : V) (xs ys : List V)
    (hinc : directedIncidence rot (x :: xs) = directedIncidence rot (y :: ys))
    (h : let p := walk diag edge x xs
         let q := walk diag edge y ys
         let l := edge a x
         let r := edge (lastRun x xs) (rot a)
         let l' := edge a y
         let r' := edge (lastRun y ys) (rot a)
         p.minors.1 = q.minors.1 ∧
         C l * p.minors.2 + C r * p.rightMinors.1 =
           C l' * q.minors.2 + C r' * q.rightMinors.1 ∧
         C l * C r * p.rightMinors.2 = C l' * C r' * q.rightMinors.2 ∧
         (C r * p.rightMinors.1 - C l * p.minors.2).natDegree = 0 ∧
         (C r' * q.rightMinors.1 - C l' * q.minors.2).natDegree = 0) :
    x :: xs = y :: ys ∨ x :: xs = (y :: ys).reverse.map rot := by
  obtain ⟨hQ, hS, hE, hc, hc'⟩ := h
  have hlen := length_eq_of_full_eq hQ
  rw [walk_length, walk_length] at hlen
  by_cases hx : xs = []
  · have hy : ys = [] := List.length_eq_zero_iff.mp (by rw [hx] at hlen; simp_all)
    subst xs
    subst ys
    have hm : x ∈ directedIncidence rot [y] := hinc ▸ (by simp [directedIncidence])
    simpa [directedIncidence, Multiset.mem_add] using hm
  · have hy : ys ≠ [] := fun e => hx (List.length_eq_zero_iff.mp (by rw [e] at hlen; simp_all))
    have hp : 2 ≤ (walk diag edge x xs).length := by
      rw [walk_length]
      have := List.length_pos_iff.mpr hx
      omega
    obtain ⟨hr, hr', hl⟩ := common_resonant_boundary_edges hp hQ hS hc hc'
    have hxy : x = y := hinj a hl
    subst y
    let u := lastRun x xs
    let v := lastRun x ys
    have hxu : x = rot u := hinj a (hr.trans (by rw [← hreflect u (rot a), hrot a]))
    have hxv : x = rot v := hinj a (hr'.trans (by rw [← hreflect v (rot a), hrot a]))
    have hu : u = rot x := by rw [hxu, hrot u]
    have hv : v = rot x := by rw [hxv, hrot v]
    have hsx : xs.dropLast ++ [rot x] = xs := by
      have hl : u = xs.getLast hx := List.getLast_append_of_right_ne_nil [x] xs hx
      rw [← hu, hl]
      exact List.dropLast_append_getLast hx
    have hsy : ys.dropLast ++ [rot x] = ys := by
      have hl : v = ys.getLast hy := List.getLast_append_of_right_ne_nil [x] ys hy
      rw [← hv, hl]
      exact List.dropLast_append_getLast hy
    have hlen' : xs.dropLast.length = ys.dropLast.length := by
      have e₁ := congrArg List.length hsx
      have e₂ := congrArg List.length hsy
      simp only [List.length_append, List.length_cons, List.length_nil] at e₁ e₂
      omega
    by_cases hnil : xs.dropLast = []
    · have hnil' : ys.dropLast = [] := List.length_eq_zero_iff.mp (by rw [hnil] at hlen'; exact hlen'.symm)
      exact Or.inl (congrArg (List.cons x) (hsx.symm.trans (by rw [hnil, ← hsy, hnil'])))
    · have hn' : ys.dropLast ≠ [] := fun e => hnil (List.length_eq_zero_iff.mp (by rw [e] at hlen'; exact hlen'))
      obtain ⟨z, zs, hz⟩ := List.exists_cons_of_ne_nil hnil
      obtain ⟨w, ws, hw⟩ := List.exists_cons_of_ne_nil hn'
      have hxs : xs = (z :: zs) ++ [rot x] := hsx.symm.trans (by rw [hz])
      have hys : ys = (w :: ws) ++ [rot x] := hsy.symm.trans (by rw [hw])
      have hix : directedIncidence rot (z :: zs) = directedIncidence rot (w :: ws) := by
        rw [hxs, hys] at hinc
        change directedIncidence rot (([x] ++ (z :: zs)) ++ [rot x]) =
          directedIncidence rot (([x] ++ (w :: ws)) ++ [rot x]) at hinc
        simp only [incidence_append] at hinc
        exact add_left_cancel (add_right_cancel hinc)
      have hpx : walk diag edge x xs =
          cons (diag x) (edge x z) ((walk diag edge z zs).snoc (edge (lastRun z zs) (rot x)) (diag x)) := by
        rw [hxs]
        change cons (diag x) (edge x z) (walk diag edge z (zs ++ [rot x])) = _
        rw [walk_snoc, hdiag]
      have hpy : walk diag edge x ys =
          cons (diag x) (edge x w) ((walk diag edge w ws).snoc (edge (lastRun w ws) (rot x)) (diag x)) := by
        rw [hys]
        change cons (diag x) (edge x w) (walk diag edge w (ws ++ [rot x])) = _
        rw [walk_snoc, hdiag]
      have hrec := resonant_shell_step (hnz a x) (p := walk diag edge z zs) (q := walk diag edge w ws)
        (l := edge x z) (r := edge (lastRun z zs) (rot x)) (l' := edge x w)
        (r' := edge (lastRun w ws) (rot x)) (b := diag x) (by
          rw [← hpx, ← hpy]
          simpa only [← hr, ← hr'] using And.intro hQ (And.intro hS (And.intro hE (And.intro hc hc'))))
      rcases resonant_interior_word diag edge rot hrot hdiag hreflect hinj hnz x z w zs ws hix hrec with h | h
      · exact Or.inl (congrArg (List.cons x) (hxs.trans ((congrArg (· ++ [rot x]) h).trans hys.symm)))
      · apply Or.inr
        rw [hxs, hys, h]
        simp [List.reverse_cons, List.reverse_append, hrot x, List.append_assoc]
termination_by xs.length
decreasing_by
  have he := congrArg List.length hxs
  simp only [List.length_append, List.length_cons, List.length_nil] at he
  omega

end SkewAreaInduction.ContinuantPath
