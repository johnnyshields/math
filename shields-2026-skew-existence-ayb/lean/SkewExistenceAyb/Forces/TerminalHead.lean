/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.NativeSupport
import SkewExistenceAyb.Forces.HeadData

/-!
# The terminal head: `eq:force-turn` and `L ⊂ U`

* `boundary_eq_of_inputs`: two words whose turned inputs agree through `w` have the same labels on
  the last `w + 1` positions.
* `force_turn`: the masks of a window of `G^*`, turned, are the masks of the mirrored window of
  `F`; on `[0, c]` this is `L = (U')^*`, on the slab `S = (S')^*`.
* `terminal_contained`: `L ⊂ U` from agreement of the individual entries of the terminal head with
  those of the initial head off the closing column.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
open PowerSeries (coeff)

variable {F G : Diagram} {N n w : ℕ}

/-- **The direct input agreement gives the labels.**  If the inputs of `F^*` and `G^*` agree
through `w < N`, then `F` and `G` have the same labels of both kinds on `[N - w, N]`. -/
theorem boundary_eq_of_inputs (hF : IsConnectedSkew F) (hG : IsConnectedSkew G)
    (sF : span F = N) (sG : span G = N) (hw : w < N)
    (agree : ∀ k ≤ w, uA (isConnectedSkew_rotate hF) k = uA (isConnectedSkew_rotate hG) k)
    {k : ℕ} (hk : k ≤ w) :
    (N - k ∈ boundaryX F ↔ N - k ∈ boundaryX G) ∧
      (N - k ∈ boundaryY F ↔ N - k ∈ boundaryY G) := by
  have kN : k < N := by omega
  have rF : span (rotate F) = N := by rw [span_rotate, sF]
  have rG : span (rotate G) = N := by rw [span_rotate, sG]
  have heat : vA (isConnectedSkew_rotate hF) k = vA (isConnectedSkew_rotate hG) k := by
    rw [← coeff_hS_mul_uS, ← coeff_hS_mul_uS, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine sum_congr rfl fun p hp => ?_
    have := mem_antidiagonal.1 hp
    rw [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, agree p.2 (by omega)]
  constructor
  · have y : k ∈ boundaryY (rotate F) ↔ k ∈ boundaryY (rotate G) := by
      rw [← uA_ne_zero_iff (isConnectedSkew_rotate hF),
        ← uA_ne_zero_iff (isConnectedSkew_rotate hG), agree k hk]
    rw [mem_boundaryY_rotate hF, mem_boundaryY_rotate hG, sF, sG] at y
    simpa only [kN.le, true_and] using y
  · have x : k ∈ boundaryX (rotate F) ↔ k ∈ boundaryX (rotate G) := by
      rw [← vA_eq_zero_iff (isConnectedSkew_rotate hF) (rF.symm ▸ kN),
        ← vA_eq_zero_iff (isConnectedSkew_rotate hG) (rG.symm ▸ kN), heat]
    rw [mem_boundaryX_rotate hF, mem_boundaryX_rotate hG, sF, sG] at x
    simpa only [kN.le, true_and] using x

/-- **`eq:force-turn`**: `(U')^* = L` and `(S')^* = S`.  The window `[s, s + n]` of `G^*`, turned,
carries the labels of the window `[N - s - n, N - s]` of `F`. -/
theorem force_turn (hF : IsConnectedSkew F) (hG : IsConnectedSkew G)
    (sF : span F = N) (sG : span G = N) (hw : w < N)
    (agree : ∀ k ≤ w, uA (isConnectedSkew_rotate hF) k = uA (isConnectedSkew_rotate hG) k)
    {s : ℕ} (sn : s + n ≤ w) :
    turnSet (gapP (rotate G) s n) = gapS F (N - s - n) n ∧
      turnSet (gapS (rotate G) s n) = gapP F (N - s - n) n := by
  have pos : ∀ x : Fin (n + 1), s + x.rev.val ≤ N ∧ N - (s + x.rev.val) = N - s - n + x.val ∧
      N - s - n + x.val = N - (s + x.rev.val) := by
    intro x
    have := x.isLt
    rw [Fin.val_rev]
    omega
  have le : ∀ x : Fin (n + 1), s + x.rev.val ≤ w := by
    intro x
    have := x.isLt
    rw [Fin.val_rev]
    omega
  have eq := fun x : Fin (n + 1) => boundary_eq_of_inputs hF hG sF sG hw agree (le x)
  constructor
  · ext x
    rw [mem_turnSet]
    unfold gapP gapS
    rw [mem_filter, mem_filter, mem_boundaryX_rotate hG, sG, (pos x).2.2]
    simp only [mem_univ, true_and, (pos x).1]
    exact (eq x).2.symm
  · ext x
    rw [mem_turnSet]
    unfold gapS gapP
    rw [mem_filter, mem_filter, mem_boundaryY_rotate hG, sG, (pos x).2.2]
    simp only [mem_univ, true_and, (pos x).1]
    exact (eq x).1.symm

/-- An initial window ending at a cut: its unit solves it, with excess one. -/
theorem initial_window {A : Diagram} (hA : IsConnectedSkew A) (cut : IsCut A n) :
    coeff 0 (uS hA) = 1 ∧ vec n (uS hA) ∈ homog (gapS A 0 n) (gapP A 0 n) ∧
      (gapS A 0 n).card = (gapP A 0 n).card + 1 := by
  have nN : n < span A := cut.1
  refine ⟨by rw [uS, PowerSeries.coeff_mk, uA_zero], ?_, ?_⟩
  · refine (vec_mem_homog_iff _ _ _).2 ⟨fun x hx => ?_, fun p hp => ?_⟩
    · rw [uS, PowerSeries.coeff_mk]
      refine (isInput_uA hA).support _ fun c => hx (mem_filter.2 ⟨mem_univ _, ?_⟩)
      rwa [zero_add]
    · rw [coeff_hS_mul_uS]
      have q := (mem_filter.1 hp).2
      rw [zero_add] at q
      refine vA_test hA q ?_
      have := p.isLt
      omega
  · have e := heightB_eq_card hA nN.le
    rw [cut.2] at e
    have count : ∀ T : Finset ℕ, (univ.filter fun x : Fin (n + 1) => 0 + x.val ∈ T).card
        = (T.filter (· ≤ n)).card := by
      intro T
      refine card_bij (fun x _ => x.val) (fun x hx => ?_) (fun a _ b _ q => Fin.ext q)
        fun y hy => ?_
      · have := x.isLt
        have q := (mem_filter.1 hx).2
        rw [zero_add] at q
        exact mem_filter.2 ⟨q, by omega⟩
      · obtain ⟨yT, yn⟩ := mem_filter.1 hy
        exact ⟨⟨y, by omega⟩, mem_filter.2 ⟨mem_univ _, by rwa [zero_add]⟩, rfl⟩
    unfold gapS gapP
    rw [count, count]
    omega

private theorem toep_anti (f : PowerSeries HField) (a b : Fin (n + 1)) :
    toep n f a.rev b.rev = toep n f b a := by
  simp only [toep, of_apply, Fin.rev_le_rev]
  refine if_congr Iff.rfl (congrArg (fun k => coeff k f) ?_) rfl
  have := a.isLt
  have := b.isLt
  rw [Fin.val_rev, Fin.val_rev]
  omega

/-- The anti-transpose of a product with Toeplitz outer factors. -/
private theorem anti_product (f g : PowerSeries HField)
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) HField) (i j : Fin (n + 1)) :
    (toep n f * (of fun x y : Fin (n + 1) => L y.rev x.rev) * toep n g) i j
      = (toep n g * L * toep n f) j.rev i.rev := by
  simp only [mul_apply, sum_mul]
  conv_rhs => rw [← Equiv.sum_comp Fin.revPerm]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp Fin.revPerm]
  refine sum_congr rfl fun b _ => ?_
  simp only [Fin.revPerm_apply, of_apply, Fin.rev_rev]
  have p := toep_anti g j b.rev
  have q := toep_anti f a i
  rw [Fin.rev_rev] at p
  rw [p, q]
  ring

/-- **The entries of a terminal head.**  With a cut at `N - n - 1`, the block of individual
entries on `[N - n, N]` is `-M_{1/U_A} L M_{1/U_{A^*}}` for the turned initial square of `A^*`. -/
theorem terminal_entry {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N)
    (cut : IsCut (rotate A) n) (h : n < N)
    (W : WeakMask n) (WS : W.S = (gapS (rotate A) 0 n).erase 0)
    (WP : W.P = gapP (rotate A) 0 n) (i j : Fin (n + 1)) :
    kernelEntry hA hN (N - n + i.val) (N - n + j.val)
      = -(toep n (uS hA)⁻¹ * W.turn.inverse
          * toep n (uS (isConnectedSkew_rotate hA))⁻¹) i j := by
  have rN : span (rotate A) = N := by rw [span_rotate, hN]
  obtain ⟨L, block, entry⟩ := initial_entry (isConnectedSkew_rotate hA) rN cut h i.rev
  have same : L = W.inverse := by
    refine paddedInverse_unique block ?_
    have q := W.isPaddedInverse
    rw [WS, WP] at q
    have e : initialS (rotate A) n = (gapS (rotate A) 0 n).erase 0 := by
      ext x
      rw [mem_erase]
      change x ∈ univ.filter _ ↔ x ≠ 0 ∧ x ∈ univ.filter _
      rw [mem_filter, mem_filter, zero_add]
      have : x.val ≠ 0 ↔ x ≠ 0 := by
        rw [Ne, Ne, Fin.ext_iff, Fin.val_zero]
      tauto
    rwa [e]
  have flip : kernelEntry (isConnectedSkew_rotate hA) rN j.rev.val i.rev.val
      = kernelEntry hA hN (N - n + i.val) (N - n + j.val) := by
    have a := i.isLt
    have b := j.isLt
    unfold kernelEntry
    have e : ∀ x y : ℕ, SkewExistenceAyb.ent (cM (isConnectedSkew_rotate hA) rN) x y
        = SkewExistenceAyb.ent (cM hA hN) y x := by
      intro x y
      rw [cM_rotate hA hN rN]
      unfold SkewExistenceAyb.ent
      by_cases c : x < N + 1 ∧ y < N + 1
      · rw [dite_eq_left c, dite_eq_left c.symm, transpose_apply]
      · rw [dite_eq_right c, dite_eq_right fun d => c d.symm]
    rw [e]
    congr 1 <;> rw [Fin.val_rev] <;> omega
  have turned : W.turn.inverse = of fun x y : Fin (n + 1) => W.inverse y.rev x.rev := by
    ext x y
    rw [turn_inverse, of_apply]
  rw [← flip, entry j.rev, same, turned, anti_product, mulVec_neg, Pi.neg_apply, mulVec_mulVec]
  have col : columnForcing (isConnectedSkew_rotate hA) n i.rev
      = fun k => toep n (uS hA) ⁻¹ k i.rev := by
    funext k
    unfold columnForcing
    rw [rotate_rotate_uS]
  rw [col]
  rfl

/-- **`L ⊂ U`.**  If the individual entries of the terminal head agree with those of the initial
head at `0 < i ≤ j < n`, then the terminal mask is contained in the initial mask. -/
theorem terminal_contained {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N)
    (cut : IsCut A n) (cut' : IsCut (rotate A) n) (h : n < N)
    (column : ∀ i j : Fin (n + 1), i ≤ j → i ≠ 0 → j ≠ Fin.last n →
      kernelEntry hA hN (N - n + i.val) (N - n + j.val) = kernelEntry hA hN i.val j.val) :
    Contains (gapS A (N - n) n) (gapP A (N - n) n) (gapS A 0 n) (gapP A 0 n) := by
  obtain ⟨u0, mem, total⟩ := initial_window hA cut
  obtain ⟨v0, mem', total'⟩ := initial_window (isConnectedSkew_rotate hA) cut'
  obtain ⟨W, W', WS, WP, WS', WP', concl⟩ := contains_of_visible total total' u0 mem v0 mem'
  have t := force_turn (w := n) (s := 0) (n := n) hA hA hN hN h (fun _ _ => rfl) (by omega)
  rw [Nat.sub_zero] at t
  rw [← t.1, ← t.2]
  refine concl fun i j ij i0 jn => ?_
  have term := terminal_entry hA hN cut' h W' WS' WP' i j
  obtain ⟨L, block, entry⟩ := initial_entry hA hN cut h j
  have same : L = W.inverse := by
    refine paddedInverse_unique block ?_
    have q := W.isPaddedInverse
    rw [WS, WP] at q
    have e : initialS A n = (gapS A 0 n).erase 0 := by
      ext x
      rw [mem_erase]
      change x ∈ univ.filter _ ↔ x ≠ 0 ∧ x ∈ univ.filter _
      rw [mem_filter, mem_filter, zero_add]
      have : x.val ≠ 0 ↔ x ≠ 0 := by
        rw [Ne, Ne, Fin.ext_iff, Fin.val_zero]
      tauto
    rwa [e]
  have init : kernelEntry hA hN i.val j.val
      = -(toep n (uS hA)⁻¹ * W.inverse * toep n (uS (isConnectedSkew_rotate hA))⁻¹) i j := by
    rw [entry i, same, mulVec_neg, Pi.neg_apply, mulVec_mulVec]
    rfl
  rw [column i j ij i0 jn, init, neg_inj] at term
  exact term.symm

end SkewExistenceAyb.Forces
