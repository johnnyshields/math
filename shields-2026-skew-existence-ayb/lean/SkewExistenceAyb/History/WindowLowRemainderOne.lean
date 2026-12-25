/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.WindowLowLeadingAge

/-!
# The early remainder-one mixed test

At `n+κ=(R-1)s+1`, use the physical triple `((R-1)s,ys,(R-y)s+1)`.
There are two grid arguments and one private argument.  Direct products,
all three first-post legs, and actual simultaneous array entries are kept;
no positive-positive regular split is introduced.
-/

namespace SkewExistenceAyb.History

open Finset
open SkewGluing SkewExistenceAyb.Boxes SkewExistenceAyb.Induction

variable {F B : Diagram} {N m n : ℕ} {h : Coequal F B N}
  {X Y : ℕ → ℕ → HField}

/-- Both direct convolutions on one grid leg, with their real cutoffs and
physical array entries.  A shared zero is not replaced by a cyclic value. -/
noncomputable def mixedDirect (X Y : ℕ → ℕ → HField)
    (R s γ I b c : ℕ) : HField :=
  (∑ q ∈ range (b + 1), if I + q ≤ R * s + γ then X I q * Y (b - q) c else 0) +
  (∑ q ∈ range (c + 1), if I + q ≤ R * s + γ then X I q * Y (c - q) b else 0)

/-- The actual two-grid/one-private polarized test, with no assumption
that earlier scores, simultaneous values, or any of the three post legs vanish. -/
theorem mixed_terminal_all_scores (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s γ v I J c : ℕ} (total : I + J + c = R * s + (n + v))
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (privateC : ¬s ∣ c) (IN : I ≤ N) (JN : J ≤ N) (cN : c ≤ N) :
    mixedDirect X Y R s γ I J c + mixedDirect X Y R s γ J c I =
      charge X Y n R s γ v I J + charge X Y n R s γ v J c +
        charge X Y n R s γ v c I := by
  have row := legTerm_sum H IN JN cN
  rw [legTerm_eq H total,
    legTerm_eq H (show J + c + I = R * s + (n + v) by omega),
    legTerm_private H (show c + I + J = R * s + (n + v) by omega) grid privateC] at row
  change (mixedDirect X Y R s γ I J c - charge X Y n R s γ v I J) +
    (mixedDirect X Y R s γ J c I - charge X Y n R s γ v J c) +
      -charge X Y n R s γ v c I = 0 at row
  linear_combination row

/-- The first-cost form of the mixed test: the three physically fitted post
legs remain visible, each read at the actual degree `n`. -/
theorem mixed_first_cost_all_scores (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s γ κ I J c : ℕ} (γκ : γ < κ) (κs : κ < s) (NR : N = R * s + γ)
    (total : I + J + c = R * s + (n + κ))
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (privateC : ¬s ∣ c) (IN : I ≤ N) (JN : J ≤ N) (cN : c ≤ N)
    (Ilower : s ≤ I) (Jlower : s ≤ J) (clower : s ≤ c)
    (first : FirstAllPost X N R s γ κ) :
    mixedDirect X Y R s γ I J c + mixedDirect X Y R s γ J c I =
      firstPostLeg X Y n R s κ I J + firstPostLeg X Y n R s κ J c +
        firstPostLeg X Y n R s κ c I := by
  have row := mixed_terminal_all_scores H total grid privateC IN JN cN
  rw [first_post_charge γκ first IN (first_leg_fits κs.le NR Ilower),
    first_post_charge γκ first JN (first_leg_fits κs.le NR Jlower),
    first_post_charge γκ first cN (first_leg_fits κs.le NR clower)] at row
  exact row

/-- The first-post early remainder is exactly `γ+κ+(s-e)`, hence at least
`2γ+2`; this arithmetic statement does not assume a choice of residues. -/
theorem first_post_remainder_bound {s γ e κ : ℕ} (es : e < s) (γκ : γ < κ) :
    s + γ + κ - e = γ + κ + (s - e) ∧
      2 * γ + 2 ≤ s + γ + κ - e := by
  omega

/-- Remainder one is impossible in the actual short-history first-post
parameters: `γ < κ` and `e < s` force the early remainder to be at least
two.  This uses the true total identities, not a regular split. -/
theorem remainder_one_excluded
    {R s γ e κ : ℕ} (R0 : 0 < R) (es : e < s) (γκ : γ < κ)
    (NR : N = R * s + γ) (nN : n + e = N)
    (split : n + κ = (R - 1) * s + 1) : False := by
  have step : (R - 1) * s + s = R * s := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  omega

/-- Consequently this concrete residual satisfies the requested terminal
inequality, without asking for a non-existent positive regular split. -/
theorem remainder_one_reaches_grid
    {R s γ e κ : ℕ} (R0 : 0 < R) (es : e < s) (γκ : γ < κ)
    (NR : N = R * s + γ) (nN : n + e = N)
    (split : n + κ = (R - 1) * s + 1) : R * s ≤ n + κ :=
  (remainder_one_excluded R0 es γκ NR nN split).elim

/-- The true remainder-one triple, including exact positive physical bounds. -/
theorem remainder_one_mixed_fit {R s γ κ y : ℕ} (κ0 : 0 < κ) (κs : κ < s)
    (NR : N = R * s + γ) (y0 : 0 < y) (yR : y < R)
    (split : n + κ = (R - 1) * s + 1) :
    let I := (R - 1) * s
    let J := y * s
    let c := (R - y) * s + 1
    I + J + c = R * s + (n + κ) ∧
      I ≤ N ∧ J ≤ N ∧ c ≤ N ∧ ¬s ∣ c ∧ s ≤ I ∧ s ≤ J ∧ s ≤ c := by
  dsimp only
  have s1 : 1 < s := by omega
  have ysum : y * s + (R - y) * s = R * s := by
    rw [← add_mul, Nat.add_sub_of_le yR.le]
  have rs : (R - 1) * s + s = R * s := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  have rb := Nat.mul_le_mul_right s (show 1 ≤ R - 1 by omega)
  have yb := Nat.mul_le_mul_right s (show 1 ≤ y by omega)
  have cb := Nat.mul_le_mul_right s (show 1 ≤ R - y by omega)
  have cp : ¬s ∣ (R - y) * s + 1 := by
    intro d
    have : s ∣ 1 := (Nat.dvd_add_right (dvd_mul_left s (R - y))).1 d
    exact (Nat.not_dvd_of_pos_of_lt (by omega) s1) this
  refine ⟨by omega, by omega, by omega, by omega, cp, ?_, ?_, ?_⟩ <;> omega

/-- The fitted remainder-one mixed equation.  No direct score or first-post
leg has been suppressed. -/
theorem remainder_one_mixed_equation (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s γ κ y : ℕ} (γκ : γ < κ) (κs : κ < s) (NR : N = R * s + γ)
    (y0 : 0 < y) (yR : y < R) (split : n + κ = (R - 1) * s + 1)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstAllPost X N R s γ κ) :
    let I := (R - 1) * s
    let J := y * s
    let c := (R - y) * s + 1
    mixedDirect X Y R s γ I J c + mixedDirect X Y R s γ J c I =
      firstPostLeg X Y n R s κ I J + firstPostLeg X Y n R s κ J c +
        firstPostLeg X Y n R s κ c I := by
  obtain ⟨total, IN, JN, cN, pc, Il, Jl, cl⟩ :=
    remainder_one_mixed_fit (by omega) κs NR y0 yR split
  exact mixed_first_cost_all_scores H γκ κs NR total grid pc IN JN cN Il Jl cl first

/-- Under low-only support a genuinely high-protected grid argument has no
first post.  The mate is shown physical and private before using support. -/
theorem low_only_high_grid_post_zero {R s γ κ L x : ℕ}
    (s0 : 0 < s) (κ0 : 0 < κ) (κs : κ < s) (NR : N = R * s + γ)
    (x0 : 0 < x) (xR : x ≤ R) (high : HighArg L R x)
    (low : LowOnlyAt X N R s L κ) :
    postCoeff X R s κ (x * s) = 0 := by
  have xbound : x * s ≤ R * s + κ := by
    have := Nat.mul_le_mul_right s xR
    omega
  unfold postCoeff
  rw [ite_eq_left xbound]
  by_contra active
  have loc := low_only_active_grid_witness s0 κ0 κs NR x0 xR low active
  exact (not_high_iff_low.mpr loc.1) high

/-- For a remainder-one mixed triple at a large protected grid argument,
the high-grid first post vanishes; the other two legs and both direct
convolutions stay in the equation. -/
theorem remainder_one_low_only_mixed
    (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s γ κ L y : ℕ} (γκ : γ < κ) (κs : κ < s) (NR : N = R * s + γ)
    (L2 : 2 ≤ L) (RL : L + 2 ≤ R) (y0 : 0 < y) (yR : y < R)
    (split : n + κ = (R - 1) * s + 1)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstAllPost X N R s γ κ) (low : LowOnlyAt X N R s L κ) :
    let I := (R - 1) * s
    let J := y * s
    let c := (R - y) * s + 1
    mixedDirect X Y R s γ I J c + mixedDirect X Y R s γ J c I =
      firstPostLeg X Y n R s κ J c + firstPostLeg X Y n R s κ c I := by
  have high : HighArg L R (R - 1) := ⟨by omega, Or.inr (by omega)⟩
  have zero := low_only_high_grid_post_zero (X := X) (by omega) (by omega) κs NR
    (x := R - 1) (by omega) (by omega) high low
  have row := remainder_one_mixed_equation H γκ κs NR y0 yR split grid first
  dsimp only at row ⊢
  unfold firstPostLeg at row ⊢
  rw [zero, zero_mul, zero_add] at row
  exact row

/-- If the first cost is not one, the private leg of the remainder-one
triple is off-cost and vanishes.  No simultaneous entry is replaced. -/
theorem remainder_one_low_only_off_cost
    (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s γ κ L y : ℕ} (γκ : γ < κ) (κs : κ < s) (NR : N = R * s + γ)
    (L2 : 2 ≤ L) (RL : L + 2 ≤ R) (y0 : 0 < y) (yR : y < R)
    (κ1 : κ ≠ 1) (split : n + κ = (R - 1) * s + 1)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstAllPost X N R s γ κ) (low : LowOnlyAt X N R s L κ) :
    let I := (R - 1) * s
    let J := y * s
    let c := (R - y) * s + 1
    mixedDirect X Y R s γ I J c + mixedDirect X Y R s γ J c I =
      firstPostLeg X Y n R s κ J c := by
  obtain ⟨_, _, _, cN, pc, _, _, cl⟩ :=
    remainder_one_mixed_fit (by omega) κs NR y0 yR split
  have residue : ((R - y) * s + 1) % s ≠ κ := by
    simpa [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < s by omega)] using κ1.symm
  have zero := private_post_zero_off_cost (X := X) κs NR (low_only_grid_private low) cN cl pc residue
  have row := remainder_one_low_only_mixed H γκ κs NR L2 RL y0 yR split grid first low
  dsimp only at row ⊢
  unfold firstPostLeg at row ⊢
  rw [zero, zero_mul, add_zero] at row
  exact row

/-- In the singular cost-one case the private post leg really reads the
simultaneous list at total `(R-1)s`.  Both endpoint values are the original
array entries, not completed residues. -/
theorem remainder_one_private_singular
    {R s y : ℕ} (yR : y < R) (nvalue : n = (R - 1) * s) :
    firstPostLeg X Y n R s 1 ((R - y) * s + 1) ((R - 1) * s : ℕ) =
      postCoeff X R s 1 ((R - y) * s + 1) *
        (Y ((R - 1) * s) 0 - Y ((R - 1 - y) * s) (y * s)) := by
  have ysmall : y ≤ R - 1 := by omega
  have zR : R - 1 - y ≤ R - 1 := by omega
  have joint : n + 0 = (R - 1) * s := by omega
  have first := cycleY_joint_read (Y := Y) (R := R - 1) (s := s) (j := 0)
    (z := R - 1) joint le_rfl
  have second := cycleY_joint_read (Y := Y) (R := R - 1) (s := s) (j := 0)
    (z := R - 1 - y) joint zR
  have ysum : y * s + (R - y) * s = R * s := by
    rw [← add_mul, Nat.add_sub_of_le yR.le]
  have zsum : (R - 1 - y) * s + y * s = (R - 1) * s := by
    rw [← add_mul, Nat.sub_add_cancel ysmall]
  have shiftNat : (R - 1) * s + ((R - y) * s + 1) =
      R * s + 1 + (R - 1 - y) * s := by omega
  have shifted : (((R - 1) * s : ℕ) : ℤ) + (((R - y) * s + 1 : ℕ) : ℤ) -
      ((R * s : ℕ) : ℤ) - (1 : ℕ) = (((R - 1 - y) * s : ℕ) : ℤ) := by
    have e := congrArg (fun z : ℕ => (z : ℤ)) shiftNat
    push_cast at e ⊢
    omega
  have iz : R - 1 - (R - 1 - y) = y := by omega
  simp only [Nat.sub_self, zero_mul] at first
  rw [iz] at second
  unfold firstPostLeg
  push_cast at shifted first second ⊢
  rw [shifted, first, second]

/-- At cost one, the true remainder-one mixed equation retains the singular
simultaneous-list term explicitly as a weighted array entry. -/
theorem remainder_one_cost_one_weighted
    (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s γ y : ℕ} (γ1 : γ < 1) (s1 : 1 < s) (NR : N = R * s + γ)
    (y0 : 0 < y) (yR : y < R) (split : n + 1 = (R - 1) * s + 1)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstAllPost X N R s γ 1) :
    let I := (R - 1) * s
    let J := y * s
    let c := (R - y) * s + 1
    mixedDirect X Y R s γ I J c + mixedDirect X Y R s γ J c I =
      firstPostLeg X Y n R s 1 I J + firstPostLeg X Y n R s 1 J c +
        postCoeff X R s 1 c * (Y I 0 - Y ((R - 1 - y) * s) (y * s)) := by
  have nvalue : n = (R - 1) * s := by omega
  have row := remainder_one_mixed_equation H γ1 s1 NR y0 yR split grid first
  dsimp only at row ⊢
  rw [remainder_one_private_singular yR nvalue] at row
  exact row

/-- In the low-only cost-one branch the high post is absent, but the private
post multiplies the actual noncompleted simultaneous list. -/
theorem remainder_one_low_only_cost_one
    {Q p : ℕ} (pre : Prepared h m Q p X Y)
    (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s γ L y : ℕ} (γ1 : γ < 1) (s1 : 1 < s) (NR : N = R * s + γ)
    (L2 : 2 ≤ L) (RL : L + 2 ≤ R) (y0 : 0 < y) (yR : y < R)
    (split : n + 1 = (R - 1) * s + 1)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstAllPost X N R s γ 1) (low : LowOnlyAt X N R s L 1) :
    let I := (R - 1) * s
    let J := y * s
    let c := (R - y) * s + 1
    mixedDirect X Y R s γ I J c + mixedDirect X Y R s γ J c I =
      firstPostLeg X Y n R s 1 J c -
        postCoeff X R s 1 c * Y ((R - 1 - y) * s) (y * s) := by
  have row := remainder_one_low_only_mixed H γ1 s1 NR L2 RL y0 yR split grid first low
  have nvalue : n = (R - 1) * s := by omega
  have endpoint : Y ((R - 1) * s) 0 = 0 := by
    rw [H.Y_skew, prepared_Y_row pre, neg_zero]
  dsimp only at row ⊢
  rw [remainder_one_private_singular yR nvalue, endpoint, zero_sub, mul_neg] at row
  exact row

/-- Remainder one admits no positive regular split at this total; in
particular the regular leading-age anchor extension cannot be invoked from
such a split on this phase. -/
theorem remainder_one_no_regular_phase
    {R s κ : ℕ} (split : n + κ = (R - 1) * s + 1) :
    ¬∃ τ σ : ℕ, 0 < τ ∧ 0 < σ ∧ n + κ = (R - 1) * s + τ + σ := by
  rintro ⟨τ, σ, τ0, σ0, total⟩
  omega

/-- Two actual fitted products of a mixed grid leg are a true padded table
difference; no simultaneous zero is completed separately. -/
theorem mixed_pair_sum_as_cycle (H : ArrayFacts N m n (ent h.xM) X Y)
    {I c d w : ℕ} (total : I + c = d + (n + w)) (dI : d ≤ I) (dc : d ≤ c) :
    Y (c - d) I + Y (I - d) c =
      cycleY Y n w ((I - d : ℕ) : ℤ) - cycleY Y n w (I : ℤ) := by
  have tot : (I : ℤ) + c = d + (n + w : ℕ) := by exact_mod_cast total
  have left : cycleY Y n w ((I - d : ℕ) : ℤ) = Y (I - d) c := by
    unfold cycleY atZ
    have eq : (n : ℤ) + w - ((I - d : ℕ) : ℤ) = c := by
      rw [Nat.cast_sub dI]
      push_cast at tot ⊢
      omega
    rw [eq, ite_eq_left (show 0 ≤ ((I - d : ℕ) : ℤ) ∧ 0 ≤ (c : ℤ) by omega),
      Int.toNat_natCast, Int.toNat_natCast]
  have right : cycleY Y n w (I : ℤ) = Y I (c - d) := by
    unfold cycleY atZ
    have eq : (n : ℤ) + w - (I : ℤ) = ((c - d : ℕ) : ℤ) := by
      rw [Nat.cast_sub dc]
      push_cast at tot ⊢
      omega
    rw [eq, ite_eq_left (show 0 ≤ (I : ℤ) ∧ 0 ≤ ((c - d : ℕ) : ℤ) by omega),
      Int.toNat_natCast, Int.toNat_natCast]
  rw [left, right, H.Y_skew]
  ring

/-- The high grid leg of the remainder-one triple has exactly one direct
score, the terminal score `R`; its two products are actual mixed readings. -/
theorem remainder_one_high_direct (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s γ κ y : ℕ} (γκ : γ < κ) (κs : κ < s)
    (y0 : 0 < y) (yR : y < R) (split : n + κ = (R - 1) * s + 1)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u') :
    let I := (R - 1) * s
    let J := y * s
    let c := (R - y) * s + 1
    mixedDirect X Y R s γ I J c =
      X I s * (cycleY Y n κ (((y - 1) * s : ℕ) : ℤ) -
        cycleY Y n κ ((y * s : ℕ) : ℤ)) := by
  dsimp only
  have γs : γ < s := by omega
  have xR : R - 1 ≤ R := by omega
  have Rsub : R - (R - 1) = 1 := by omega
  have sJ : s ≤ y * s := by
    have := Nat.mul_le_mul_right s y0
    simpa using this
  have sc : s ≤ (R - y) * s + 1 := by
    have := Nat.mul_le_mul_right s (show 1 ≤ R - y by omega)
    omega
  have lower : ∀ j < R, R - 1 ≤ j → X ((R - 1) * s) ((j - (R - 1)) * s) = 0 := by
    intro j jR rj
    have e : j = R - 1 := by omega
    rw [e, Nat.sub_self, zero_mul, H.X_skew, H.X_row, neg_zero]
  have ysum : y * s + (R - y) * s = R * s := by
    rw [← add_mul, Nat.add_sub_of_le yR.le]
  have rs : (R - 1) * s + s = R * s := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  have total : y * s + ((R - y) * s + 1) = s + (n + κ) := by omega
  have pair := mixed_pair_sum_as_cycle (Y := Y) H total sJ sc
  have subtract : y * s - s = (y - 1) * s := by
    simpa using (Nat.sub_mul y 1 s).symm
  rw [subtract] at pair
  unfold mixedDirect
  rw [direct_single γs xR grid lower (fun d => Y (y * s - d) ((R - y) * s + 1)),
    direct_single γs xR grid lower (fun d => Y ((R - y) * s + 1 - d) (y * s)),
    Rsub, one_mul, ite_eq_left sJ, ite_eq_left sc, ← mul_add, add_comm, subtract, pair]

/-- At the real anchor `(a-q)s`, every direct score except `a` vanishes.
The two displayed `Y` entries are the true mixed leading-age readings; both
their subtractions are explicitly fitted. -/
theorem remainder_one_anchor_direct
    {Q p : ℕ} (H : ArrayFacts N m n (ent h.xM) X Y) (pre : Prepared h m Q p X Y)
    {a q R s γ : ℕ} (s0 : 0 < s) (γs : γ < s) (am : a * s = m) (qs : q * s = Q)
    (q0 : 0 < q) (qa : q < a) (aR : a < R) (NR : N = R * s + γ)
    (width : (R - a + 1) * s ≤ p)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u') :
    let y := a - q
    let I := (R - 1) * s
    let c := (R - y) * s + 1
    mixedDirect X Y R s γ (y * s) c I =
      X (y * s) (q * s) *
        (Y (c - q * s) I + Y (I - q * s) c) := by
  dsimp only
  set y := a - q with hy
  set I := (R - 1) * s with hI
  set c := (R - y) * s + 1 with hc
  have ya : y < a := by omega
  have ay : a - y = q := by omega
  have qI : q * s ≤ I := by
    have := Nat.mul_le_mul_right s (show q ≤ R - 1 by omega)
    omega
  have qc : q * s ≤ c := by
    have := Nat.mul_le_mul_right s (show q ≤ R - y by omega)
    omega
  have later := anchor_later pre s0 am qs qa.le (show R * s ≤ N by omega) width
  have one : ∀ b : ℕ, q * s ≤ b → ∀ g : ℕ → HField,
      ∑ k ∈ range (b + 1),
        (if y * s + k ≤ R * s + γ then X (y * s) k * g k else 0) =
      X (y * s) (q * s) * g (q * s) := by
    intro b qb g
    rw [grid_direct_scores H s0 γs am grid g, sum_eq_single a]
    · rw [ite_eq_left (show y < a ∧ (a - y) * s ≤ b by simpa [ay] using And.intro ya qb), ay]
    · intro j hj ne
      have jr := mem_Icc.mp hj
      by_cases cond : y < j ∧ (j - y) * s ≤ b
      · rw [ite_eq_left cond, later j (by omega) jr.2, zero_mul]
      · rw [ite_eq_right cond]
    · intro absent
      exact (absent (mem_Icc.mpr ⟨le_rfl, aR.le⟩)).elim
  unfold mixedDirect
  rw [one c qc, one I qI]
  ring

/-- At the remainder-one anchor the leading-age difference is forced by the
other grid leg and all first-post terms.  In particular this is the exact
obstruction to asserting a homogeneous `q`-period in the mixed phase. -/
theorem remainder_one_anchor_weighted
    {Q p : ℕ} (H : ArrayFacts N m n (ent h.xM) X Y) (pre : Prepared h m Q p X Y)
    {a q R s γ κ : ℕ} (s0 : 0 < s) (γs : γ < s) (γκ : γ < κ) (κs : κ < s)
    (am : a * s = m) (qs : q * s = Q) (q0 : 0 < q) (qa : q < a) (aR : a < R)
    (NR : N = R * s + γ) (width : (R - a + 1) * s ≤ p)
    (split : n + κ = (R - 1) * s + 1)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstAllPost X N R s γ κ) :
    let y := a - q
    let I := (R - 1) * s
    let c := (R - y) * s + 1
    mixedDirect X Y R s γ I (y * s) c +
      X (y * s) (q * s) * (Y (c - q * s) I + Y (I - q * s) c) =
      firstPostLeg X Y n R s κ I (y * s) + firstPostLeg X Y n R s κ (y * s) c +
        firstPostLeg X Y n R s κ c I := by
  have y0 : 0 < a - q := by omega
  have yR : a - q < R := by omega
  have row := remainder_one_mixed_equation H γκ κs NR y0 yR split grid first
  have direct := remainder_one_anchor_direct H pre s0 γs am qs q0 qa aR NR width grid
  dsimp only at row direct ⊢
  rw [direct] at row
  exact row

/-- The actual mixed anchor test expressed on the physical age-`R-a` table.
The right-hand side retains all three first-post legs and the other grid
leg remains an exact physical direct convolution. -/
theorem remainder_one_anchor_age_equation
    {Q p : ℕ} (H : ArrayFacts N m n (ent h.xM) X Y) (pre : Prepared h m Q p X Y)
    {a q R s γ κ : ℕ} (s0 : 0 < s) (γs : γ < s) (γκ : γ < κ) (κs : κ < s)
    (am : a * s = m) (qs : q * s = Q) (q0 : 0 < q) (qa : q < a) (aR : a < R)
    (NR : N = R * s + γ) (width : (R - a + 1) * s ≤ p)
    (split : n + κ = (R - 1) * s + 1)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstAllPost X N R s γ κ) :
    let y := a - q
    let I := (R - 1) * s
    let c := (R - y) * s + 1
    mixedDirect X Y R s γ I (y * s) c +
      X (y * s) (q * s) *
        (table Y n κ s 0 (R - a) ((R - 1 - q : ℕ) : ℤ) -
         table Y n κ s 0 (R - a) ((R - 1 : ℕ) : ℤ)) =
      firstPostLeg X Y n R s κ I (y * s) + firstPostLeg X Y n R s κ (y * s) c +
        firstPostLeg X Y n R s κ c I := by
  have ri : q ≤ R - 1 := by omega
  have rc : q ≤ R - (a - q) := by omega
  have dI := Nat.mul_le_mul_right s ri
  have dc : q * s ≤ (R - (a - q)) * s + 1 := by
    have := Nat.mul_le_mul_right s rc
    omega
  have arith : R - (a - q) = R - a + q := by omega
  have total : (R - 1) * s + ((R - (a - q)) * s + 1) =
      q * s + (n + (κ + (R - a) * s)) := by
    rw [arith, add_mul]
    omega
  have pair := mixed_pair_sum_as_cycle (Y := Y) H total dI dc
  have isub : (R - 1) * s - q * s = (R - 1 - q) * s := (Nat.sub_mul (R - 1) q s).symm
  rw [isub] at pair
  have read0 : cycleY Y n (κ + (R - a) * s) (((R - 1 - q) * s : ℕ) : ℤ) =
      table Y n κ s 0 (R - a) ((R - 1 - q : ℕ) : ℤ) := by
    simpa only [Nat.cast_mul, Nat.cast_zero, add_zero] using
      grid_table_read Y n κ s 0 (R - a) ((R - 1 - q : ℕ) : ℤ)
  have read1 : cycleY Y n (κ + (R - a) * s) (((R - 1) * s : ℕ) : ℤ) =
      table Y n κ s 0 (R - a) ((R - 1 : ℕ) : ℤ) := by
    simpa only [Nat.cast_mul, Nat.cast_zero, add_zero] using
      grid_table_read Y n κ s 0 (R - a) ((R - 1 : ℕ) : ℤ)
  rw [read0, read1] at pair
  have row := remainder_one_anchor_weighted H pre s0 γs γκ κs am qs q0 qa aR NR width split grid first
  dsimp only at row ⊢
  rw [isub, pair] at row
  exact row

/-- The exact remainder-one anchor equation after cancelling all direct
scores except the true leading anchor and the high terminal multiplier. -/
theorem remainder_one_anchor_two_differences
    {Q p : ℕ} (H : ArrayFacts N m n (ent h.xM) X Y) (pre : Prepared h m Q p X Y)
    {a q R s γ κ : ℕ} (s0 : 0 < s) (γs : γ < s) (γκ : γ < κ) (κs : κ < s)
    (am : a * s = m) (qs : q * s = Q) (q0 : 0 < q) (qa : q < a) (aR : a < R)
    (NR : N = R * s + γ) (width : (R - a + 1) * s ≤ p)
    (split : n + κ = (R - 1) * s + 1)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstAllPost X N R s γ κ) :
    let y := a - q
    let I := (R - 1) * s
    let c := (R - y) * s + 1
    X I s * (cycleY Y n κ (((y - 1) * s : ℕ) : ℤ) - cycleY Y n κ ((y * s : ℕ) : ℤ)) +
      X (y * s) (q * s) *
        (table Y n κ s 0 (R - a) ((R - 1 - q : ℕ) : ℤ) -
         table Y n κ s 0 (R - a) ((R - 1 : ℕ) : ℤ)) =
      firstPostLeg X Y n R s κ I (y * s) + firstPostLeg X Y n R s κ (y * s) c +
        firstPostLeg X Y n R s κ c I := by
  have y0 : 0 < a - q := by omega
  have yR : a - q < R := by omega
  have row := remainder_one_anchor_age_equation H pre s0 γs γκ κs am qs q0 qa aR NR width split grid first
  have direct := remainder_one_high_direct H γκ κs y0 yR split grid
  dsimp only at row direct ⊢
  rw [direct] at row
  exact row

/-- At an off-cost first post, the true mixed anchor has the same physical
leading-age difference, now with both the high and private post legs paid.
The remaining grid post and the other grid leg's direct force are retained. -/
theorem remainder_one_off_cost_anchor_age
    {Q p : ℕ} (H : ArrayFacts N m n (ent h.xM) X Y) (pre : Prepared h m Q p X Y)
    {a q R s γ κ L : ℕ} (s0 : 0 < s) (γs : γ < s) (γκ : γ < κ) (κs : κ < s)
    (am : a * s = m) (qs : q * s = Q) (q0 : 0 < q) (qa : q < a) (aR : a < R)
    (NR : N = R * s + γ) (width : (R - a + 1) * s ≤ p)
    (L2 : 2 ≤ L) (RL : L + 2 ≤ R) (κ1 : κ ≠ 1)
    (split : n + κ = (R - 1) * s + 1)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstAllPost X N R s γ κ) (low : LowOnlyAt X N R s L κ) :
    let y := a - q
    let I := (R - 1) * s
    let c := (R - y) * s + 1
    mixedDirect X Y R s γ I (y * s) c +
      X (y * s) (q * s) *
        (table Y n κ s 0 (R - a) ((R - 1 - q : ℕ) : ℤ) -
         table Y n κ s 0 (R - a) ((R - 1 : ℕ) : ℤ)) =
      firstPostLeg X Y n R s κ (y * s) c := by
  have y0 : 0 < a - q := by omega
  have yR : a - q < R := by omega
  have high : HighArg L R (R - 1) := ⟨by omega, Or.inr (by omega)⟩
  have highzero := low_only_high_grid_post_zero (X := X) s0 (by omega) κs NR
    (x := R - 1) (by omega) (by omega) high low
  obtain ⟨_, _, _, cN, pc, _, _, cl⟩ :=
    remainder_one_mixed_fit (by omega) κs NR y0 yR split
  have residue : ((R - (a - q)) * s + 1) % s ≠ κ := by
    simpa [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < s by omega)] using κ1.symm
  have privatezero := private_post_zero_off_cost (X := X) κs NR (low_only_grid_private low)
    cN cl pc residue
  have row := remainder_one_anchor_age_equation H pre s0 γs γκ κs am qs q0 qa aR NR width split grid first
  dsimp only at row ⊢
  unfold firstPostLeg at row ⊢
  rw [highzero, privatezero, zero_mul, zero_mul, zero_add, add_zero] at row
  exact row

/-- The real anchor multiplier is nonzero, from the original leading entry
and the prepared diagonal; this is not an assumed post coefficient. -/
theorem remainder_one_anchor_coefficient_ne
    {Q t D q₀ p : ℕ} (data : Entry h m n Q t D q₀) (pre : Prepared h m Q p X Y)
    {a q s : ℕ} (am : a * s = m) (qs : q * s = Q) (qa : q ≤ a) :
    X ((a - q) * s) (q * s) ≠ 0 := by
  have H := arrayFacts data pre
  have first : (a - q) * s = m - Q := by rw [Nat.sub_mul, am, qs]
  have Qm : Q ≤ m := by rw [← qs, ← am]; exact Nat.mul_le_mul_right s qa
  rw [first, qs, H.diag _ _ (by omega), h.ent_skew]
  exact neg_ne_zero.2 data.activeX

/-- The cost-one low-only anchor equation on the true mixed leading-age
table.  Its nonhomogeneous term is the actual simultaneous list, so it is
not an unqualified `q`-step. -/
theorem remainder_one_cost_one_anchor_age
    {Q p : ℕ} (H : ArrayFacts N m n (ent h.xM) X Y) (pre : Prepared h m Q p X Y)
    {a q R s γ L : ℕ} (s0 : 0 < s) (γs : γ < s) (γ1 : γ < 1) (s1 : 1 < s)
    (am : a * s = m) (qs : q * s = Q) (q0 : 0 < q) (qa : q < a) (aR : a < R)
    (NR : N = R * s + γ) (width : (R - a + 1) * s ≤ p)
    (L2 : 2 ≤ L) (RL : L + 2 ≤ R) (split : n + 1 = (R - 1) * s + 1)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstAllPost X N R s γ 1) (low : LowOnlyAt X N R s L 1) :
    let y := a - q
    let I := (R - 1) * s
    let c := (R - y) * s + 1
    mixedDirect X Y R s γ I (y * s) c +
      X (y * s) (q * s) *
        (table Y n 1 s 0 (R - a) ((R - 1 - q : ℕ) : ℤ) -
         table Y n 1 s 0 (R - a) ((R - 1 : ℕ) : ℤ)) =
      firstPostLeg X Y n R s 1 (y * s) c -
        postCoeff X R s 1 c * Y ((R - 1 - y) * s) (y * s) := by
  have yR : a - q < R := by omega
  have nvalue : n = (R - 1) * s := by omega
  have high : HighArg L R (R - 1) := ⟨by omega, Or.inr (by omega)⟩
  have highzero := low_only_high_grid_post_zero (X := X) s0 (by omega) s1 NR
    (x := R - 1) (by omega) (by omega) high low
  have endpoint : Y ((R - 1) * s) 0 = 0 := by
    rw [H.Y_skew, prepared_Y_row pre, neg_zero]
  have row := remainder_one_anchor_age_equation H pre s0 γs γ1 s1 am qs q0 qa aR NR width split grid first
  dsimp only at row ⊢
  rw [remainder_one_private_singular yR nvalue, endpoint, zero_sub, mul_neg] at row
  have highleg : firstPostLeg X Y n R s 1 ((R - 1) * s) ((a - q) * s : ℕ) = 0 := by
    unfold firstPostLeg
    rw [highzero, zero_mul]
  push_cast at highleg
  rw [highleg, zero_add] at row
  exact row

end SkewExistenceAyb.History
