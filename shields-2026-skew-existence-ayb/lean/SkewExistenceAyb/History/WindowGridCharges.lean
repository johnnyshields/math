/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.GridCharges

/-!
# `prop:short-history`: the grid legs of the window `eq:charged-window`

The grid-leg test of `window_zero_of_arrays` at arguments with no earlier direct incidence, and
in particular for a single visible layer.  The two true end positions of a regular split are read
on the fitted cycles with their pads; the two private legs are settled by the arrays.

The cycle hypothesis of `window_zero_of_arrays` covers every position, so it forces a
simultaneous list inside the window to vanish (`window_joint_zero`).  Nothing here applies to a
nonzero simultaneous list.
-/

namespace SkewExistenceAyb.History

open Finset SkewGluing SkewExistenceAyb.Induction SkewExistenceAyb.Boxes

variable {F B : Diagram} {N m n : ℕ} {h : Coequal F B N} {X Y : ℕ → ℕ → HField}

/-- **The grid leg against its true end positions.**  On a regular split with both private
charges paid, a leg with no earlier direct incidence reads the profile of grade `v` at `b` and at
`b - (R - y) s`.  A leading product which does not fit is the actual zero of a negative pad. -/
theorem grid_charge_pads (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s γ v y b c : ℕ} (γs : γ < s) (yR : y ≤ R)
    (total : y * s + b + c = R * s + (n + v))
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (pb : ¬s ∣ b) (pc : ¬s ∣ c) (yN : y * s ≤ N) (bN : b ≤ N) (cN : c ≤ N)
    (lower : ∀ l < R, y ≤ l → X (y * s) ((l - y) * s) = 0)
    (zero_b : charge X Y n R s γ v b c = 0)
    (zero_c : charge X Y n R s γ v c (y * s : ℕ) = 0) :
    charge X Y n R s γ v (y * s) b =
      X (y * s) ((R - y) * s) *
        (cycleY Y n v ((b : ℤ) - ((R - y) * s : ℕ)) - cycleY Y n v (b : ℤ)) := by
  have dsum : y * s + (R - y) * s = R * s := by
    rw [← add_mul, Nat.add_sub_cancel' yR]
  have first : (if (R - y) * s ≤ b then
        X (y * s) ((R - y) * s) * Y (b - (R - y) * s) c else 0)
      = X (y * s) ((R - y) * s) * cycleY Y n v ((b : ℤ) - ((R - y) * s : ℕ)) := by
    have other : (n : ℤ) + v - ((b : ℤ) - ((R - y) * s : ℕ)) = c := by omega
    unfold cycleY atZ
    rw [other]
    split_ifs with fit pad pad
    · rw [show ((b : ℤ) - ((R - y) * s : ℕ)).toNat = b - (R - y) * s by omega, Int.toNat_natCast]
    · omega
    · omega
    · rw [mul_zero]
  have second : (if (R - y) * s ≤ c then
        X (y * s) ((R - y) * s) * Y (c - (R - y) * s) b else 0)
      = -(X (y * s) ((R - y) * s) * cycleY Y n v (b : ℤ)) := by
    unfold cycleY atZ
    split_ifs with fit pad pad
    · rw [Int.toNat_natCast, show ((n : ℤ) + v - b).toNat = c - (R - y) * s by omega,
        H.Y_skew (c - (R - y) * s) b, mul_neg]
    · omega
    · omega
    · rw [mul_zero, neg_zero]
  rw [grid_charge_single_physical H γs yR total grid pb pc yN bN cN lower zero_b zero_c,
    first, second]
  ring

/-- The completed charge of any leg has mean zero. -/
theorem cycleCharge_sum_zero {K : Type*} [Field K] [CharZero K] {s : ℕ} [NeZero s]
    (C : ℕ → ℕ → K) (f : ℕ → ZMod s → K) (γ v I : ℕ) :
    ∑ x, cycleCharge C f γ v I x = 0 := by
  unfold cycleCharge
  rw [sum_comm]
  refine sum_eq_zero fun u _ => ?_
  rw [← mul_sum, sum_sub_distrib, sub_eq_zero.2, mul_zero]
  exact (Fintype.sum_equiv (Equiv.addRight ((I : ZMod s) - u)) _ (f (v - u))
    (fun x => by simp [add_sub_assoc])).symm

/-- **The grid-leg charge on the whole `s`-cycle.**  `cycle` is the fitted `s`-cycle of each
grade through `v` on the true positions, and `priv` the paid private legs.  Every regular residue
has a physical split with both ends in place; the residues `0` and `n + v` are interchanged by
reflection and restored by the zero mean.  The width condition holds whenever `y ≥ 2`. -/
theorem grid_cycleCharge_zero (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s γ e v y : ℕ} [NeZero s] (large : 2 ≤ R) (γs : γ < s) (es : e < s) (yR : y ≤ R)
    (width : s + v ≤ y * s + γ + e + 1) (NR : N = R * s + γ) (nN : n + e = N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (lower : ∀ l < R, y ≤ l → X (y * s) ((l - y) * s) = 0)
    (f : ℕ → ZMod s → HField)
    (cycle : ∀ j ≤ v, ∀ z : ℤ, min 0 ((j : ℤ) - e) ≤ z →
      z ≤ max (N : ℤ) (n + j) → cycleY Y n j z = f j z)
    (priv : ∀ I x : ℕ, ¬s ∣ I → I ≤ N → x ≤ N → R * s + n + v ≤ I + x + N →
      I + x ≤ R * s + n + v → charge X Y n R s γ v I x = 0)
    (x : ZMod s) : cycleCharge (postCoeff X R s) f γ v (y * s) x = 0 := by
  have s0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have dsum : y * s + (R - y) * s = R * s := by
    rw [← add_mul, Nat.add_sub_cancel' yR]
  have twoR : 2 * s ≤ R * s := Nat.mul_le_mul_right s large
  have yN : y * s ≤ N := by omega
  have gridcast : ((y * s : ℕ) : ZMod s) = 0 := by simp
  -- the residues other than `0` and `n + v`
  have regular : ∀ z : ZMod s, z ≠ 0 → z ≠ (n : ZMod s) + v →
      cycleCharge (postCoeff X R s) f γ v (y * s) z = 0 := by
    intro z z0 zt
    set lo := (R - y) * s + v - e with hlo
    set b := lo + (z - (lo : ZMod s)).val with hb
    have lt : (z - (lo : ZMod s)).val < s := ZMod.val_lt _
    have bz : (b : ZMod s) = z := by
      rw [hb, Nat.cast_add, ZMod.natCast_zmod_val]
      ring
    have bN : b ≤ N := by omega
    have blo : (R - y) * s + v ≤ b + e := by omega
    have bT : b ≤ (R - y) * s + (n + v) := by omega
    set c := (R - y) * s + (n + v) - b with hc
    have total : y * s + b + c = R * s + (n + v) := by omega
    have cN : c ≤ N := by omega
    have cz : (c : ZMod s) = (n : ZMod s) + v - z := by
      have t := congrArg (Nat.cast : ℕ → ZMod s) total
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add, bz] at t
      linear_combination t
    have pb : ¬s ∣ b := fun d => z0 (by rw [← bz, (ZMod.natCast_eq_zero_iff _ _).2 d])
    have pc : ¬s ∣ c := fun d => zt (by
      rw [(ZMod.natCast_eq_zero_iff _ _).2 d] at cz
      linear_combination cz)
    have zb : charge X Y n R s γ v b c = 0 :=
      priv b c pb bN cN (by omega) (by omega)
    have zc : charge X Y n R s γ v c (y * s : ℕ) = 0 :=
      priv c (y * s) pc cN yN (by omega) (by omega)
    have row := grid_charge_pads H γs yR total grid pb pc yN bN cN lower zb zc
    have shifted := cycle v le_rfl ((b : ℤ) - ((R - y) * s : ℕ)) (by omega) (by omega)
    have here := cycle v le_rfl (b : ℤ) (by omega) (by omega)
    have shiftcast : ((((b : ℤ) - ((R - y) * s : ℕ)) : ℤ) : ZMod s) = z := by
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_self,
        mul_zero, sub_zero, bz]
    rw [shifted, here, shiftcast, Int.cast_natCast, bz, sub_self, mul_zero] at row
    have eqc := charge_eq_cycleCharge (X := X) NR nN f cycle yN bN (by omega) (by omega)
    rw [bz] at eqc
    rw [← eqc, row]
  -- reflection of the profiles, read below `s`
  have reflect : ∀ j ≤ v, ∀ z : ZMod s, f j ((n : ZMod s) + j - z) = -f j z := by
    intro j jv z
    have lt : z.val < s := ZMod.val_lt _
    have a := cycle j jv (z.val : ℤ) (by omega) (by omega)
    have b := cycle j jv ((n : ℤ) + j - z.val) (by omega) (by omega)
    rw [cycleY_skew H, a] at b
    simpa using b.symm
  have swap : cycleCharge (postCoeff X R s) f γ v (y * s) ((n : ZMod s) + v)
      = cycleCharge (postCoeff X R s) f γ v (y * s) 0 := by
    refine sum_congr rfl fun u hu => ?_
    have um := mem_Ioc.1 hu
    have cu : ((v - u : ℕ) : ZMod s) = (v : ZMod s) - u := Nat.cast_sub um.2
    have a := reflect (v - u) (Nat.sub_le _ _) (-(u : ZMod s))
    have b := reflect (v - u) (Nat.sub_le _ _) 0
    rw [cu, show (n : ZMod s) + (v - u) - -(u : ZMod s) = n + v by ring] at a
    rw [cu, show (n : ZMod s) + (v - u) - 0 = n + v - u by ring] at b
    rw [gridcast, add_zero, add_zero, zero_sub, a, b]
    ring
  have mean := cycleCharge_sum_zero (postCoeff X R s) f γ v (y * s)
  have zero : cycleCharge (postCoeff X R s) f γ v (y * s) 0 = 0 := by
    by_cases t0 : (n : ZMod s) + v = 0
    · rwa [Fintype.sum_eq_single (0 : ZMod s) (fun z z0 => regular z z0 (by rwa [t0]))] at mean
    · rw [Fintype.sum_eq_add (0 : ZMod s) ((n : ZMod s) + v) (Ne.symm t0)
        (fun z off => regular z off.1 off.2), swap, ← two_mul] at mean
      exact (mul_eq_zero.mp mean).resolve_left two_ne_zero
  by_cases x0 : x = 0
  · rw [x0, zero]
  by_cases xt : x = (n : ZMod s) + v
  · rw [xt, swap, zero]
  exact regular x x0 xt

/-- **`eq:charged-window` with both kinds of legs settled.**  As `window_zero_of_arrays`, with
its `grid_legs` test proved: the counted grid arguments are `y s` with `y ≥ 2` (`high`) and have
no earlier direct incidence (`clean`). -/
theorem window_zero_of_clean_grid (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s γ e κ g : ℕ} [NeZero s] (large : 5 ≤ R) (γs : γ < s) (es : e < s) (gs : g ∣ s)
    (gκ : g ∣ κ) (sum_le : κ + g ≤ s) (γκ : γ < κ)
    (NR : N = R * s + γ) (nN : n + e = N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (rows : ∀ I J, ¬s ∣ I → I < s + κ → R * s + γ < I + J → I + J < R * s + (κ + g) → X I J = 0)
    (low : ∀ I J, ¬s ∣ I → I ≤ N → R * s + γ < I + J → I + J ≤ R * s + κ → X I J ≠ 0 →
      s ∣ J ∨ (I + J = R * s + κ ∧ g ∣ I))
    (f : ℕ → ZMod s → HField)
    (cycle : ∀ j < κ + g, ∀ x : ℤ, min 0 ((j : ℤ) - e) ≤ x → x ≤ max (N : ℤ) (n + j) →
      cycleY Y n j x = f j x)
    (S : Finset ℕ) (S_le : ∀ I ∈ S, I ≤ N) (hg : g = (S.gcd id).gcd s)
    (counted : ∀ I ∈ S, ∃ J ∈ S, I + J = R * s + κ ∧ postOnly X R s γ κ I ≠ 0 ∧
      postOnly X R s γ κ J ≠ 0)
    (before : ∀ I ∈ S, ∀ u < κ, postOnly X R s γ u I ≠ 0 → (I : ZMod s) = u)
    (high : ∀ I ∈ S, s ∣ I → 2 * s ≤ I)
    (clean : ∀ y, y * s ∈ S → ∀ l < R, y ≤ l → X (y * s) ((l - y) * s) = 0) :
    ∀ I ∈ S, ∀ v < κ + g, ∀ x,
      ∑ u ∈ Ioc γ v, postCoeff X R s u I * (f (v - u) x - f (v - u) (x + I - u)) = 0 := by
  refine window_zero_of_arrays H large γs es gs gκ sum_le γκ NR nN grid rows low f cycle S S_le
    hg counted before fun β βg prev I hI gridI x => ?_
  have s0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have only : ∀ v J, ∀ φ : ℕ → HField,
      ∑ u ∈ Ioc γ v, postOnly X R s γ u J * φ u = ∑ u ∈ Ioc γ v, postCoeff X R s u J * φ u :=
    fun v J φ => sum_congr rfl fun u hu => by rw [postOnly, ite_eq_left (mem_Ioc.1 hu).1]
  have period : ∀ j < β, ∀ x, f j (x + g) = f j x :=
    window_period_below (postOnly X R s γ) f S (R := R) (γ := γ) (κ := κ) hg
      (fun u uγ J => ite_eq_right (by omega)) counted
      (fun J hJ v vκ z => by rw [only]; exact prev J hJ v vκ z)
  have twice := high I hI gridI
  have IN := S_le I hI
  obtain ⟨y, rfl⟩ := gridI
  rw [mul_comm s y] at hI IN twice ⊢
  have yR : y ≤ R := by
    by_contra c
    have t := Nat.mul_le_mul_right s (show R + 1 ≤ y by omega)
    rw [add_mul, one_mul] at t
    omega
  refine grid_cycleCharge_zero H (e := e) (by omega) γs es yR (by omega) NR nN grid
    (clean y hI) f (fun j jv => cycle j (by omega)) (fun J z pJ JN zN third total => ?_) x
  exact private_charges_vanish H large γs es gs gκ sum_le γκ βg NR nN grid
    (fun A C pA Al above upto => rows A C pA Al above (by omega)) low f period
    (fun j jv => cycle j (by omega)) pJ JN zN third total

/-- **A single visible layer** (`s = p`, so `m = R s`): no grid argument has an earlier direct
incidence, and all counted charges vanish through the window. -/
theorem window_zero_single_layer (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s γ e κ g : ℕ} [NeZero s] (large : 5 ≤ R) (single : m = R * s)
    (γs : γ < s) (es : e < s) (gs : g ∣ s)
    (gκ : g ∣ κ) (sum_le : κ + g ≤ s) (γκ : γ < κ)
    (NR : N = R * s + γ) (nN : n + e = N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (rows : ∀ I J, ¬s ∣ I → I < s + κ → R * s + γ < I + J → I + J < R * s + (κ + g) → X I J = 0)
    (low : ∀ I J, ¬s ∣ I → I ≤ N → R * s + γ < I + J → I + J ≤ R * s + κ → X I J ≠ 0 →
      s ∣ J ∨ (I + J = R * s + κ ∧ g ∣ I))
    (f : ℕ → ZMod s → HField)
    (cycle : ∀ j < κ + g, ∀ x : ℤ, min 0 ((j : ℤ) - e) ≤ x → x ≤ max (N : ℤ) (n + j) →
      cycleY Y n j x = f j x)
    (S : Finset ℕ) (S_le : ∀ I ∈ S, I ≤ N) (hg : g = (S.gcd id).gcd s)
    (counted : ∀ I ∈ S, ∃ J ∈ S, I + J = R * s + κ ∧ postOnly X R s γ κ I ≠ 0 ∧
      postOnly X R s γ κ J ≠ 0)
    (before : ∀ I ∈ S, ∀ u < κ, postOnly X R s γ u I ≠ 0 → (I : ZMod s) = u)
    (high : ∀ I ∈ S, s ∣ I → 2 * s ≤ I) :
    ∀ I ∈ S, ∀ v < κ + g, ∀ x,
      ∑ u ∈ Ioc γ v, postCoeff X R s u I * (f (v - u) x - f (v - u) (x + I - u)) = 0 := by
  refine window_zero_of_clean_grid H large γs es gs gκ sum_le γκ NR nN grid rows low f cycle S
    S_le hg counted before high fun y _ l lR yl => H.X_below _ _ ?_
  rw [← add_mul, Nat.add_sub_cancel' yl, single]
  exact Nat.mul_lt_mul_of_pos_right lR (Nat.pos_of_ne_zero (NeZero.ne s))

/-- **No earlier direct term at a protected site** (`subsec:lag-row`).  `gen` is the property of
`L = gcd(P, y : A_{l,y} ≠ 0, l < R)` that is used: `L` divides the argument of every earlier
direct incidence.  A site `y` is protected if `L ∤ y` or `y > R - L`. -/
theorem protected_clean (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s L y : ℕ}
    (gen : ∀ l < R, ∀ z ≤ l, X (z * s) ((l - z) * s) ≠ 0 → L ∣ z)
    (protect : ¬L ∣ y ∨ R - L < y) :
    ∀ l < R, y ≤ l → X (y * s) ((l - y) * s) = 0 := by
  intro l lR yl
  by_contra ne
  have here := gen l lR y yl ne
  rcases protect with off | top
  · exact off here
  -- the mate `l - y` is an argument at the same score, and it is below `L`
  have mate : X ((l - y) * s) ((l - (l - y)) * s) ≠ 0 := by
    rw [Nat.sub_sub_self yl, H.X_skew]
    exact neg_ne_zero.2 ne
  have there := gen l lR (l - y) (Nat.sub_le _ _) mate
  have zero : l - y = 0 := Nat.eq_zero_of_dvd_of_lt there (by omega)
  rw [zero, zero_mul, H.X_skew, H.X_row, neg_zero] at ne
  exact ne rfl

/-- **`eq:charged-window` for the high protected choice.**  Every counted grid argument is `y s`
with `y` protected and high (`y > L`); both the private legs and these grid legs are then
settled through the window. -/
theorem window_zero_high_protected (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s γ e κ g L : ℕ} [NeZero s] (large : 5 ≤ R) (γs : γ < s) (es : e < s) (gs : g ∣ s)
    (gκ : g ∣ κ) (sum_le : κ + g ≤ s) (γκ : γ < κ)
    (NR : N = R * s + γ) (nN : n + e = N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (rows : ∀ I J, ¬s ∣ I → I < s + κ → R * s + γ < I + J → I + J < R * s + (κ + g) → X I J = 0)
    (low : ∀ I J, ¬s ∣ I → I ≤ N → R * s + γ < I + J → I + J ≤ R * s + κ → X I J ≠ 0 →
      s ∣ J ∨ (I + J = R * s + κ ∧ g ∣ I))
    (f : ℕ → ZMod s → HField)
    (cycle : ∀ j < κ + g, ∀ x : ℤ, min 0 ((j : ℤ) - e) ≤ x → x ≤ max (N : ℤ) (n + j) →
      cycleY Y n j x = f j x)
    (S : Finset ℕ) (S_le : ∀ I ∈ S, I ≤ N) (hg : g = (S.gcd id).gcd s)
    (counted : ∀ I ∈ S, ∃ J ∈ S, I + J = R * s + κ ∧ postOnly X R s γ κ I ≠ 0 ∧
      postOnly X R s γ κ J ≠ 0)
    (before : ∀ I ∈ S, ∀ u < κ, postOnly X R s γ u I ≠ 0 → (I : ZMod s) = u)
    (L0 : 0 < L) (gen : ∀ l < R, ∀ z ≤ l, X (z * s) ((l - z) * s) ≠ 0 → L ∣ z)
    (choice : ∀ y, y * s ∈ S → L < y ∧ (¬L ∣ y ∨ R - L < y)) :
    ∀ I ∈ S, ∀ v < κ + g, ∀ x,
      ∑ u ∈ Ioc γ v, postCoeff X R s u I * (f (v - u) x - f (v - u) (x + I - u)) = 0 := by
  refine window_zero_of_clean_grid H large γs es gs gκ sum_le γκ NR nN grid rows low f cycle S
    S_le hg counted before (fun I hI gridI => ?_)
    (fun y hy => protected_clean H gen (choice y hy).2)
  obtain ⟨y, rfl⟩ := gridI
  rw [mul_comm s y] at hI ⊢
  have high := (choice y hI).1
  exact Nat.mul_le_mul_right s (by omega)

/-- **The simultaneous list under a full cycle.**  A fitted `s`-cycle on every true position of a
grade `j` with `n + j = R s` forces the whole simultaneous list of that grade to vanish. -/
theorem window_joint_zero (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s e j y : ℕ} (nN : n + e = N) (total : n + j = R * s) (yR : y ≤ R)
    (f : ZMod s → HField)
    (cycle : ∀ x : ℤ, min 0 ((j : ℤ) - e) ≤ x → x ≤ max (N : ℤ) (n + j) →
      cycleY Y n j x = f x) :
    Y (y * s) ((R - y) * s) = 0 := by
  have read : ∀ z ≤ R, Y (z * s) ((R - z) * s) = f 0 := by
    intro z zR
    have dsum : z * s + (R - z) * s = R * s := by
      rw [← add_mul, Nat.add_sub_cancel' zR]
    have r := cycle ((z * s : ℕ) : ℤ) (by omega) (by omega)
    rw [cycleY_joint_read total zR] at r
    simpa using r
  have first := read 0 (Nat.zero_le _)
  have last := read R le_rfl
  simp only [zero_mul, Nat.sub_zero, Nat.sub_self] at first last
  rw [H.Y_skew, first] at last
  have z : f 0 = 0 := by
    have two : (2 : HField) * f 0 = 0 := by linear_combination -last
    exact (mul_eq_zero.mp two).resolve_left two_ne_zero
  rw [read y yR, z]

end SkewExistenceAyb.History
