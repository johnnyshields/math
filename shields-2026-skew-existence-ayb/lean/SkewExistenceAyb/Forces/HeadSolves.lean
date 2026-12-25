/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.GapSolve
import SkewExistenceAyb.Forces.Column

/-!
# The column differences of a free head are two weak solves

For a connected word `A`, a head window `[G, G + n]` between cuts and the initial window
`[0, n]` ending at a cut, the columns `c` before the right units on both are the weak solves of one
forcing, column `c` of `M_{1/U_{A*}}`.  So `c_y = [C]_{G+y,G+c} - [C]_{y,c}` is
`-M_{1/U_A}` applied to the difference of the two solves, which is homogeneous on the union of the
inputs over the common tests.

* `head_entry`, `initial_entry`: the two columns.
* `column_differences`: `u c = -d` with `d` in that space.
* `slab_of_window`: the hypotheses of `top_of_columns` on the slab past the date.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.History SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
open PowerSeries (coeff)

variable {A : Diagram} {N G n : ℕ} (hA : IsConnectedSkew A) (hN : span A = N)

/-- The forcing of column `c`: column `c` of `M_{1/U_{A*}}` on `[0, n]`. -/
noncomputable def columnForcing (n : ℕ) (c : Fin (n + 1)) : Fin (n + 1) → HField :=
  fun k => toep n (uS (isConnectedSkew_rotate hA))⁻¹ k c

/-- **The head column.**  Between cuts at `G - 1` and `G + n`, column `G + c` of `[C_A]` on the
rows of the window is `-M_{1/U_A}` of the weak solve of column `c`. -/
theorem head_entry (G0 : 0 < G) (cut₀ : IsCut A (G - 1)) (cut₁ : IsCut A (G + n))
    (h : G + n < N) (c x : Fin (n + 1)) :
    kernelEntry hA hN (G + x.val) (G + c.val)
      = (toep n (uS hA)⁻¹ *ᵥ -((gapMask hA G0 cut₀ cut₁).inverse
          *ᵥ columnForcing hA n c)) x := by
  have cn := c.isLt
  set y : Fin (N + 1) := ⟨G + c.val, by omega⟩ with hy
  have load : ∀ i : Fin (N + 1), i.val < G → kernelLoad hA y i = 0 := by
    intro i hi
    change toep N (uS (isConnectedSkew_rotate hA))⁻¹ i y = 0
    rw [toep, of_apply, ite_eq_right]
    rw [Fin.le_def, hy]
    change ¬G + c.val ≤ i.val
    omega
  have early : ∀ z : Fin (N + 1), z.val < G → (lM hA hN *ᵥ kernelLoad hA y) z = 0 := by
    intro z hz
    change ∑ q, lM hA hN z q * kernelLoad hA y q = 0
    refine sum_eq_zero fun q _ => ?_
    by_cases hq : q.val < G
    · rw [load q hq, mul_zero]
    · rw [lM_eq_zero_of_cut hA hN cut₀ (by omega) (by omega), zero_mul]
  have gl : gapLoad hA hN G n h (kernelLoad hA y) = columnForcing hA n c := by
    funext k
    unfold gapLoad
    rw [sum_eq_zero fun z hz => by rw [early z (mem_filter.1 hz).2, mul_zero], sub_zero]
    change toep N (uS (isConnectedSkew_rotate hA))⁻¹ _ y = toep n _ k c
    simp only [toep, of_apply, Fin.le_def, hy]
    exact if_congr (by omega) (by rw [Nat.add_sub_add_left]) rfl
  have e := entry_on_gap hA hN G0 cut₀ cut₁ h y x
  rw [gl] at e
  have z : earlierTerm hA hN G y x.val = 0 := by
    unfold earlierTerm
    rw [sum_eq_zero fun z hz => by rw [early z (mem_filter.1 hz).2, mul_zero], neg_zero]
  rw [z, add_zero] at e
  exact e

/-- The inputs of the initial window, the head input omitted from its square. -/
noncomputable def initialS (A : Diagram) (n : ℕ) : Finset (Fin (n + 1)) :=
  univ.filter fun k => k.val ∈ boundaryY A ∧ k.val ≠ 0

/-- **The initial column.**  With a cut at `n`, column `c` of `[C_A]` on `[0, n]` is
`-M_{1/U_A}` of the solve of column `c` on the initial square. -/
theorem initial_entry (cut : IsCut A n) (h : n < N) (c : Fin (n + 1)) :
    ∃ L : Matrix (Fin (n + 1)) (Fin (n + 1)) HField,
      IsPaddedInverse (heatSquare n) (initialS A n) (gapP A 0 n) L ∧
      ∀ x : Fin (n + 1), kernelEntry hA hN x.val c.val
        = (toep n (uS hA)⁻¹ *ᵥ -(L *ᵥ columnForcing hA n c)) x := by
  have cn := c.isLt
  set e : Fin (n + 1) → Fin (N + 1) := fun k => ⟨k.val, by have := k.isLt; omega⟩ with he
  have ev : ∀ k, (e k).val = k.val := fun _ => rfl
  have einj : Function.Injective e := fun a b q => Fin.ext (by
    have := congrArg Fin.val q
    rwa [ev, ev] at this)
  have hL := isProperInv_lM hA hN
  have restrict : ∀ g : Fin (N + 1) → HField, (∀ q : Fin (N + 1), n < q.val → g q = 0) →
      ∑ p : Fin (n + 1), g (e p) = ∑ q, g q := by
    intro g hg
    refine sum_of_injOn e einj.injOn (fun _ _ => mem_coe.2 (mem_univ _)) (fun q _ hq => ?_)
      (fun _ _ => rfl)
    refine hg q ?_
    by_contra c'
    exact hq ⟨⟨q.val, by omega⟩, mem_coe.2 (mem_univ _), Fin.ext rfl⟩
  have heat : ∀ p q, heatSquare n p q = toep N hS (e p) (e q) := by
    intro p q
    rw [heatSquare_eq_toep]
    simp only [toep, of_apply, Fin.le_def, ev]
  have cutz : ∀ z q : Fin (N + 1), z.val ≤ n → n < q.val → lM hA hN z q = 0 := fun z q a b =>
    lM_eq_zero_of_cut hA hN cut a b
  set L : Matrix (Fin (n + 1)) (Fin (n + 1)) HField :=
    Matrix.of fun x y => lM hA hN (e x) (e y) with hLd
  have inS : ∀ k, k ∈ initialS A n → (e k).val ∈ boundaryY A ∧ (e k).val ≠ 0 := fun k hk =>
    (mem_filter.1 hk).2
  have inP : ∀ k : Fin (n + 1), k ∈ gapP A 0 n → (e k).val ∈ boundaryX A ∧ (e k).val ≠ N := by
    intro k hk
    have m := (mem_filter.1 hk).2
    rw [zero_add] at m
    exact ⟨m, by rw [ev]; have := k.isLt; omega⟩
  have block : IsPaddedInverse (heatSquare n) (initialS A n) (gapP A 0 n) L := by
    refine ⟨fun x y hxy => ?_, fun x hx x' hx' => ?_, fun y hy y' hy' => ?_⟩
    · obtain ⟨a, b⟩ := hL.support _ _ hxy
      refine ⟨mem_filter.2 ⟨mem_univ _, a⟩, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
      rw [zero_add]
      exact b.1
    · have full := hL.left (e x) (e x') (inS x hx).1 (inS x hx).2 (inS x' hx').1
        (inS x' hx').2
      rw [mul_apply] at full ⊢
      simp only [hLd, of_apply, heat]
      rw [restrict (fun q => lM hA hN (e x) q * toep N hS q (e x')) fun q hq => ?_, full]
      · simp only [one_apply, einj.eq_iff]
      have : lM hA hN (e x) q = 0 := cutz _ _ (by rw [ev]; have := x.isLt; omega) hq
      rw [this, zero_mul]
    · have full := hL.right (e y) (e y') (inP y hy).1 (inP y hy).2 (inP y' hy').1
        (inP y' hy').2
      rw [mul_apply] at full ⊢
      simp only [hLd, of_apply, heat]
      rw [restrict (fun q => toep N hS (e y) q * lM hA hN q (e y')) fun q hq => ?_, full]
      · simp only [one_apply, einj.eq_iff]
      have : toep N hS (e y) q = 0 := by
        rw [toep, of_apply, ite_eq_right]
        rw [Fin.le_def, ev]
        have := y.isLt
        omega
      rw [this, zero_mul]
  refine ⟨L, block, fun x => ?_⟩
  have xn := x.isLt
  set y : Fin (N + 1) := ⟨c.val, by omega⟩ with hy
  have sol : ∀ z : Fin (n + 1), (lM hA hN *ᵥ kernelLoad hA y) (e z)
      = (L *ᵥ columnForcing hA n c) z := by
    intro z
    change ∑ q, lM hA hN (e z) q * kernelLoad hA y q
      = ∑ p, lM hA hN (e z) (e p) * columnForcing hA n c p
    rw [← restrict (fun q => lM hA hN (e z) q * kernelLoad hA y q) fun q hq => by
      have : lM hA hN (e z) q = 0 := cutz _ _ (by rw [ev]; have := z.isLt; omega) hq
      rw [this, zero_mul]]
    refine sum_congr rfl fun p _ => ?_
    congr 1
  have xN : x.val < N + 1 := by omega
  have entry : kernelEntry hA hN x.val c.val
      = -∑ z, toep N (uS hA)⁻¹ (e x) z * (lM hA hN *ᵥ kernelLoad hA y) z := by
    have rv : Fin.rev (⟨N - c.val, by omega⟩ : Fin (N + 1)) = y :=
      Fin.ext (by simp only [Fin.val_rev, hy]; omega)
    rw [kernelEntry, ent_of_lt _ xN (by omega), cM_eq, Matrix.neg_apply, submatrix_apply, id_eq, rv,
      Matrix.mul_assoc, mul_apply]
    rfl
  rw [entry, mulVec_neg, Pi.neg_apply]
  congr 1
  rw [← restrict (fun z => toep N (uS hA)⁻¹ (e x) z * (lM hA hN *ᵥ kernelLoad hA y) z)
    fun q hq => by
      have : toep N (uS hA)⁻¹ (e x) q = 0 := by
        rw [toep, of_apply, ite_eq_right]
        rw [Fin.le_def, ev]
        omega
      rw [this, zero_mul]]
  change _ = ∑ z, toep n (uS hA)⁻¹ x z * (L *ᵥ columnForcing hA n c) z
  refine sum_congr rfl fun z _ => ?_
  rw [sol]
  congr 1

/-- **The column differences of a free head.**  `c_y = [C]_{G+y,G+c} - [C]_{y,c}` on the whole
window satisfies `u c = -d` with `d` homogeneous on the union of the head and initial inputs over
their common tests (`eq:column-unit`). -/
theorem column_differences (G0 : 0 < G) (cut₀ : IsCut A (G - 1)) (cut₁ : IsCut A (G + n))
    (h : G + n < N) (cut : IsCut A n) (c : Fin (n + 1)) (C : PowerSeries HField)
    (hC : ∀ y : Fin (n + 1), coeff y.val C
      = kernelEntry hA hN (G + y.val) (G + c.val) - kernelEntry hA hN y.val c.val) :
    ∃ d ∈ homog (gapS A G n ∪ initialS A n) (gapP A G n ∩ gapP A 0 n),
      vec n (uS hA * C) = -d := by
  obtain ⟨L, block, entry⟩ := initial_entry hA hN cut (by omega) c
  set W := gapMask hA G0 cut₀ cut₁ with hW
  refine ⟨W.inverse *ᵥ columnForcing hA n c - L *ᵥ columnForcing hA n c,
    solution_sub_mem_homog W.isPaddedInverse block _, ?_⟩
  have u0 : coeff 0 (uS hA) = 1 := by
    rw [uS, PowerSeries.coeff_mk, uA_zero]
  refine column_unit (uS hA) u0 _ (fun y => coeff y.val C) ?_ C fun _ => rfl
  funext y
  rw [hC, head_entry hA hN G0 cut₀ cut₁ h, entry, mulVec_neg, mulVec_neg, mulVec_sub,
    Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, Pi.sub_apply]
  ring

/-- **The slab past the date.**  If `u C = -d` with `d ∈ V(S, P)` on the window, `C = c_A z^A Θ`,
and the slab mask placed at `T` has its tests among `P` and contains the inputs of `S`, then
`u Θ` is supported on the slab inputs and solves the slab tests past the date `T - A`. -/
theorem slab_of_window {m T a₀ : ℕ} {S P : Finset (Fin (n + 1))} {d : Fin (n + 1) → HField}
    (hd : d ∈ homog S P) (u Θ C : PowerSeries HField) (κ : HField) (κ0 : κ ≠ 0)
    (hC : C = PowerSeries.C κ * PowerSeries.X ^ a₀ * Θ) (huC : vec n (u * C) = -d)
    (aT : a₀ ≤ T) (fits : T + m ≤ n) (slab : WeakMask m)
    (inputs : ∀ x : Fin (m + 1), ∀ s ∈ S, s.val = T + x.val → x ∈ slab.S)
    (tests : ∀ p ∈ slab.P, ∃ q ∈ P, q.val = T + p.val) :
    (∀ x : Fin (m + 1), x ∉ slab.S → coeff (T - a₀ + x.val) (u * Θ) = 0) ∧
      ∀ p ∈ slab.P, coeff (T - a₀ + p.val) (hS * (u * Θ)) = 0 := by
  obtain ⟨supp, test⟩ := mem_homog.1 hd
  have shift : ∀ (F : PowerSeries HField) (t : ℕ),
      coeff (a₀ + t) (PowerSeries.C κ * PowerSeries.X ^ a₀ * F) = κ * coeff t F := by
    intro F t
    rw [mul_assoc, PowerSeries.coeff_C_mul, add_comm, PowerSeries.coeff_X_pow_mul]
  have e1 : u * C = PowerSeries.C κ * PowerSeries.X ^ a₀ * (u * Θ) := by
    rw [hC]
    ring
  have e2 : hS * (u * C) = PowerSeries.C κ * PowerSeries.X ^ a₀ * (hS * (u * Θ)) := by
    rw [hC]
    ring
  refine ⟨fun x hx => ?_, fun p hp => ?_⟩
  · have xm := x.isLt
    set s : Fin (n + 1) := ⟨T + x.val, by omega⟩ with hs
    have ds : d s = 0 := supp s fun c => hx (inputs x s c rfl)
    have v := congrFun huC s
    rw [Pi.neg_apply, ds, neg_zero] at v
    change coeff (T + x.val) (u * C) = 0 at v
    rw [e1, show T + x.val = a₀ + (T - a₀ + x.val) by omega, shift] at v
    exact (mul_eq_zero.1 v).resolve_left κ0
  · obtain ⟨q, qP, qv⟩ := tests p hp
    have t := test q qP
    have v : heatSquare n *ᵥ vec n (u * C) = vec n (hS * (u * C)) := by
      rw [heatSquare_eq_toep, toep_mulVec_vec]
    rw [show d = -vec n (u * C) by rw [huC, neg_neg], mulVec_neg, v, Pi.neg_apply,
      neg_eq_zero] at t
    change coeff q.val (hS * (u * C)) = 0 at t
    rw [e2, qv, show T + p.val = a₀ + (T - a₀ + p.val) by omega, shift] at t
    exact (mul_eq_zero.1 t).resolve_left κ0

end SkewExistenceAyb.Forces
