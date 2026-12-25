/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.LeafCalibration
import SkewExistenceAyb.CutDomains.LeafSlabs

/-!
# Intrinsic leaf slab flags

In `lem:two-offsets` at `d=b`, the natural-head comparison gives the ambient slab triangle
of a calibrated leaf. True-cut independence removes the reciprocal border in `eq:local-block`;
the shared triangular flag calculation then identifies the intrinsic slab letters.
-/

namespace SkewExistenceAyb.Offsets

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.CutDomains SkewExistenceAyb.Boxes SkewExistenceAyb.Placements
open PowerSeries (coeff)

variable {F G E : Diagram} {N b c H Q a : ℕ} [NeZero b] {Fu : ℕ → ZMod b → HField}

/-- Differentiate the ambient leaf comparison in its top letter: only the reciprocal border
can use that letter. The remaining formula is just the triangular change of units on the slab. -/
private theorem leaf_slab_block (h : Coequal F G N) (S : ShorterLists h H b c b Fu)
    (head : NaturalHead F N Q c b) (head' : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c))
    (I : ItemOf F a (b + c) E) (pos : IsPositiveItem (wordX F) (wordY F) a (a + (b + c)))
    {x j : ℕ} (cx : c < x) (xj : x ≤ j) (jb : j < b) :
    kap h.left h.span_left x j =
      ∑ p ∈ Icc (c + 1) x, ∑ q ∈ Icc j (b - 1),
        coeff (x - p) (I.nu h.left) * coeff (q - j) (I.mu h.left) *
          kap I.connected I.span_eq p q := by
  have step := S.step
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have roomI := h.span_left ▸ I.lt_span
  let l := b + c
  let n : ℕ+ := ⟨l, by dsimp [l]; omega⟩
  let f := I.nu h.left
  let g := I.mu h.left
  let K := kap I.connected I.span_eq
  let C := kap h.left h.span_left
  let χ := chi I.connected
  have nc : (n : ℕ) = l := rfl
  have lsum : l = b + c := rfl
  have nz : χ ≠ 0 := chi_ne_zero _
  obtain ⟨c₀, cut⟩ := least_step_initial_slab_cuts h S head head' bQ dvd room short
  have head'' : NaturalHead (rotate (rotate F)) N Q c b := by rwa [rotate_rotate]
  obtain ⟨c₀', cut'⟩ := least_step_initial_slab_cuts h.rot (shorter_lists_rot h S) head' head''
    bQ dvd room (shortItems_turn h short)
  obtain ⟨-, -, cutE, cutE'⟩ := leaf_calibrated_heads h S I pos c₀ c₀'
  have cut_low : b - 1 < (n : ℕ) := by omega
  have original : dh n (C x j) = 0 :=
    kap_dh_zero h.left h.span_left cut n cut_low (by omega) (by omega)
      (fun t ht => prefix_dh_zero h.rot.left cut' n cut_low (by omega))
  have df : ∀ t < b, dh n (coeff t f) = 0 := by
    intro t tb
    unfold f ItemOf.nu
    refine dh_coeff_mul_zero n ?_ (fun i hi => dh_coeff_inv_zero n (constantCoeff_uS _) ?_)
    · intro i _
      simpa only [uS, PowerSeries.coeff_mk] using
        dh_uA I.connected (by rw [I.span_eq, nc, lsum]) i
    · intro k hk
      simpa only [uS, PowerSeries.coeff_mk] using
        prefix_dh_zero h.left cut n cut_low (i := k) (by omega)
  have dg : ∀ t < b, dh n (coeff t g) = 0 := by
    intro t tb
    unfold g ItemOf.mu
    refine dh_coeff_mul_zero n ?_ (fun i hi => dh_coeff_inv_zero n (constantCoeff_uS _) ?_)
    · intro i _
      simpa only [uS, PowerSeries.coeff_mk] using
        dh_uA (isConnectedSkew_rotate I.connected) (by rw [span_rotate, I.span_eq, nc, lsum]) i
    · intro k hk
      simpa only [uS, PowerSeries.coeff_mk] using
        prefix_dh_zero h.rot.left cut' n cut_low (i := k) (by omega)
  have dK : ∀ p ≤ x, ∀ q ≤ l - j, dh n (K p (l - q)) = 0 := by
    intro p px q qj
    exact kap_dh_zero I.connected I.span_eq cutE' n cut_low (by omega) (by omega)
      (fun t _ => dh_uA _ (by rw [span_rotate, I.span_eq, nc, lsum]) t)
  have eq := I.local_block h.left h.span_left (x := x) (y := l - j) (by omega) (by omega)
  rw [show a + (b + c) - (l - j) = a + j by omega,
    leaf_ambient_triangle h S head head' bQ dvd room short I pos cx xj jb] at eq
  let body := ∑ p ∈ range (x + 1), ∑ q ∈ range (l - j + 1),
    coeff (x - p) f * coeff (l - j - q) g * K p (l - q)
  have split : C x j = body - coeff x f * coeff (l - j) g * χ⁻¹ := by
    rw [show C x j = _ from eq]
    simp only [mul_sub, sum_sub_distrib]
    congr 1
    · exact sum_congr rfl fun p _ => sum_congr rfl fun q hq => by
        have hq' := mem_range.mp hq
        simp only [f, g, K, kap, ← lsum, show l - (l - q) = q by omega]
    · rw [sum_eq_single_of_mem 0 (mem_range.2 (Nat.succ_pos _))]
      · rw [sum_eq_single_of_mem 0 (mem_range.2 (Nat.succ_pos _))]
        · simp [f, g, χ]
        · intro q _ q0
          simp [q0]
      · intro p _ p0
        exact sum_eq_zero fun q _ => by simp [p0]
  have dbody : dh n body = 0 := by
    unfold body
    rw [dh_sum]
    refine sum_eq_zero fun p hp => ?_
    rw [dh_sum]
    refine sum_eq_zero fun q hq => ?_
    have hp' := mem_range.mp hp
    have hq' := mem_range.mp hq
    rw [dh_mul, dh_mul, df _ (by omega), dg _ (by omega), dK _ (by omega) _ (by omega),
      zero_mul, mul_zero, add_zero, zero_mul, mul_zero, add_zero]
  have inv : dh n χ⁻¹ = -(1 / χ ^ 2) := by
    have top : dh n χ = 1 := by
      change dh n (chi I.connected) = 1
      have topdeg : span E = (n : ℕ) := I.span_eq.trans (nc.trans lsum).symm
      rw [dh_chi I.connected topdeg.le, ite_eq_left topdeg.symm]
    rw [← one_div, dh_quot n nz, dh_one, top, zero_mul, mul_one, zero_sub, neg_div]
  have deriv := congrArg (dh n) split
  rw [original, dh_sub, dbody, zero_sub, dh_mul, dh_mul, df x (by omega), dg _ (by omega),
    zero_mul, mul_zero, add_zero, zero_mul, zero_add, inv, mul_neg, neg_neg] at deriv
  have kill := ((mul_eq_zero.mp deriv.symm).resolve_right
    (div_ne_zero one_ne_zero (pow_ne_zero 2 nz)))
  change C x j = ∑ p ∈ Icc (c + 1) x, ∑ q ∈ Icc j (b - 1),
    coeff (x - p) f * coeff (q - j) g * K p q
  rw [split, kill, zero_mul, sub_zero]
  unfold body
  rw [← sum_subset (show Icc (c + 1) x ⊆ range (x + 1) from fun p hp =>
    mem_range.2 (by have := mem_Icc.1 hp; omega))]
  · refine sum_congr rfl fun p hp => ?_
    have px := mem_Icc.1 hp
    rw [← sum_subset (show Icc (l - (b - 1)) (l - j) ⊆ range (l - j + 1) from fun q hq =>
      mem_range.2 (by have := mem_Icc.1 hq; omega))]
    · refine sum_bij (fun q _ => l - q) (fun q hq => mem_Icc.2 (by have := mem_Icc.1 hq; omega))
        (fun q hq s hs e => by have := mem_Icc.1 hq; have := mem_Icc.1 hs; omega)
        (fun q hq => ⟨l - q, mem_Icc.2 (by have := mem_Icc.1 hq; omega),
          by have := mem_Icc.1 hq; omega⟩) fun q hq => ?_
      have := mem_Icc.1 hq
      rw [show l - j - q = l - q - j by omega]
    · intro q hq out
      have := mem_range.mp hq
      have past : b - 1 < l - q := by
        by_contra hz
        exact out (mem_Icc.2 (by omega))
      rw [show K p (l - q) = 0 from
        kap_cut I.connected I.span_eq cutE'.2 (by omega) (by omega) past (by omega), mul_zero]
  · intro p hp out
    have := mem_range.mp hp
    have pc : p ≤ c := by
      by_contra hz
      exact out (mem_Icc.2 (by omega))
    refine sum_eq_zero fun q hq => ?_
    have := mem_range.mp hq
    rw [show K p (l - q) = 0 from
      kap_cut I.connected I.span_eq cutE.2 (by omega) pc (by omega) (by omega), mul_zero]

/-- The intrinsic and ambient reference slabs have equal ordered mask letters after removal
of the reciprocal border. The rest of the kernel difference is a triangular gauge change. -/
theorem natural_leaf_slab_letters (h : Coequal F G N) (S : ShorterLists h H b c b Fu)
    (head : NaturalHead F N Q c b) (head' : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c))
    (I : ItemOf F a (b + c) E) (pos : IsPositiveItem (wordX F) (wordY F) a (a + (b + c)))
    {v : ℕ} (cv : c < v) (vb : v < b) :
    wordY F (a + v) = wordY F v ∧ wordX F (a + v) = wordX F v := by
  have step := S.step
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  obtain ⟨cutF, cutF'⟩ := least_step_initial_slab_cuts h S head head' bQ dvd room short
  have head'' : NaturalHead (rotate (rotate F)) N Q c b := by rwa [rotate_rotate]
  have cutRot := (least_step_initial_slab_cuts h.rot (shorter_lists_rot h S) head' head''
    bQ dvd room (shortItems_turn h short)).1
  obtain ⟨-, -, cutE, cutE'⟩ := leaf_calibrated_heads h S I pos cutF cutRot
  have f0 : coeff 0 (I.nu h.left) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, (constantCoeff_nu I h.left).1]
  have g0 : coeff 0 (I.mu h.left) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, (constantCoeff_nu I h.left).2]
  have truncate {W : Diagram} (hW : IsConnectedSkew W) {L : ℕ} (sp : span W = L)
      (c₁ : IsCut W c) (c₂ : IsCut W (b - 1)) {p t : ℕ} (pv : p ≤ v) (vt : v ≤ t) :
      rk (kap hW sp) 0 p t L = rk (kap hW sp) (c + 1) p t (b - 1) := by
    have le := sp ▸ c₂.1
    exact rk_block (by omega) (by omega) (by omega)
      (fun x j x1 j1 jL => kap_cut hW sp c₁.2 (by omega) (by omega) (by omega) jL)
      (fun x j x1 j1 jL => kap_cut hW sp c₂.2 (by omega) x1 j1 jL)
  have same (p t : ℕ) (pv : p ≤ v) (vt : v ≤ t) :
      rk (kap h.left h.span_left) 0 p t N = rk (kap I.connected I.span_eq) 0 p t (b + c) := by
    rw [truncate h.left h.span_left cutF cutF' pv vt,
      truncate I.connected I.span_eq cutE cutE' pv vt]
    refine rk_triangular_pair _ _ f0 g0 fun x hx j hj => ?_
    have hxx := mem_Icc.mp hx
    have hjj := mem_Icc.mp hj
    exact leaf_slab_block h S head head' bQ dvd room short I pos (by omega) (by omega) (by omega)
  have diag := same v v le_rfl le_rfl
  have y := same (v - 1) v (by omega) le_rfl
  have x := same v (v + 1) le_rfl (by omega)
  have wy := wordY_eq_rank h.left h.span_left (p := v) (by omega) (by omega)
  have wx := wordX_eq_rank h.left h.span_left (p := v) (by omega)
  rw [diag, y] at wy
  rw [diag, x] at wx
  rw [← I.wordY_eq v (by omega), ← I.wordX_eq v (by omega)]
  exact ⟨(wordY_eq_rank I.connected I.span_eq (by omega) (by omega)).trans wy.symm,
    (wordX_eq_rank I.connected I.span_eq (by omega)).trans wx.symm⟩

end SkewExistenceAyb.Offsets
