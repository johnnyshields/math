/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.WindowLeadingMean

/-!
# `subsec:lag-row`: no grid post under the joint cost

At a grid argument `y s` with `J_y ≠ 0` read at cost `t`, the paper uses `eq:short-mixed` against
`x = R` at the grade `u + δ`, `γ < u < t`.  There the triple is `(y s, R s, (R - y) s + u)`, the
total of the joint list is read at cost `u`, and the test reduces to `J_y C^u(y s) = 0`.  The two
values `U_y`, `U_R` are on one earlier fitted grade, at the same residue.
-/

namespace SkewExistenceAyb.History

open Finset

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Boxes SkewExistenceAyb.Induction

variable {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N}
  {X Y : ℕ → ℕ → HField} {W' : ℤ → HField}

/-- A charge in which only the cost `u` reads away from the completed profiles. -/
theorem charge_single_cost {R s γ v I u : ℕ} (f : ℕ → ZMod s → HField) (b : ℤ)
    (cost : u ∈ Ioc γ v)
    (other : ∀ w ∈ Ioc γ v, w ≠ u →
      cycleY Y n (v - w) b = f (v - w) b ∧
        cycleY Y n (v - w) (b + I - R * s - w) = f (v - w) ((b : ZMod s) + I - w)) :
    charge X Y n R s γ v I b = cycleCharge (postCoeff X R s) f γ v I b +
      postCoeff X R s u I *
        ((cycleY Y n (v - u) b - f (v - u) b) -
          (cycleY Y n (v - u) (b + I - R * s - u) - f (v - u) ((b : ZMod s) + I - u))) := by
  rw [grid_charge_with_residual (X := X) (Y := Y) f b]
  congr 1
  refine sum_eq_single u (fun w hw ne => ?_) (fun out => absurd cost out)
  obtain ⟨first, second⟩ := other w hw ne
  rw [first, second, sub_self, sub_self, sub_self, mul_zero]

/-- **`eq:short-mixed` against `x = R` at the cost `u`** (`n + v = R s + u`, so `v = u + δ`).
`lower`: no earlier direct incidence at `y`.  `corner`: the posts `W_R` at the argument `R s`
vanish through the grade.  `private_paid`, `grid_paid`: the completed charges of the private third
argument and of `y s` at this earlier grade.  The simultaneous list is read on the arrays. -/
theorem mixed_joint_post (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s γ e v y u : ℕ} [NeZero s] (γs : γ < s) (es : e < s) (γu : γ < u) (us : u < s)
    (δ : γ ≤ e)
    (y0 : 0 < y) (yR : y ≤ R) (NR : N = R * s + γ) (nN : n + e = N) (total : n + v = R * s + u)
    (grid : ∀ a a', a + a' ≤ R * s + γ → X a a' ≠ 0 → s ∣ a ∧ s ∣ a')
    (lower : ∀ l < R, y ≤ l → X (y * s) ((l - y) * s) = 0)
    (corner : ∀ w ∈ Ioc γ v, postCoeff X R s w (R * s) = 0)
    (f : ℕ → ZMod s → HField) (read : OffJoint Y N n R e (v + 1) f) (zero : ZeroCompleted n R f)
    (private_paid : cycleCharge (postCoeff X R s) f γ v ((R - y) * s + u) 0 = 0)
    (grid_paid : cycleCharge (postCoeff X R s) f γ v (y * s) 0 = 0) :
    Y (y * s) ((R - y) * s) * postCoeff X R s u (y * s) = 0 := by
  have s0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have dsum : y * s + (R - y) * s = R * s := by
    rw [← add_mul, Nat.add_sub_cancel' yR]
  have ys : s ≤ y * s := Nat.le_mul_of_pos_left s y0
  set c := (R - y) * s + u with hc
  have pc : ¬s ∣ c := fun d => by
    have d' : s ∣ u := (Nat.dvd_add_right (dvd_mul_left s (R - y))).1 d
    have := Nat.le_of_dvd (by omega) d'
    omega
  have cN : c ≤ N := by omega
  have yN : y * s ≤ N := by omega
  have RN : R * s ≤ N := by omega
  have uv : u ≤ v := by
    have RsN : R * s + γ = n + e := by omega
    omega
  have cost : u ∈ Ioc γ v := mem_Ioc.2 ⟨γu, uv⟩
  have joint : n + (v - u) = R * s := by omega
  have zres : ∀ z : ℕ, (((z * s : ℕ) : ℤ) : ZMod s) = 0 := fun z => by simp
  -- a nonzero residue is never simultaneous
  have off : ∀ j < v + 1, ∀ x : ℤ, min 0 ((j : ℤ) - e) ≤ x → x ≤ max (N : ℤ) (n + j) →
      (x : ZMod s) ≠ 0 → cycleY Y n j x = f j x := fun j jv x lo hi ne =>
    read j jv x lo hi (Or.inl ne)
  have private_residue : ∀ (a w : ℕ), γ < w → w < s →
      ((((a * s : ℕ) : ℤ) - (w : ℤ) : ℤ) : ZMod s) ≠ 0 := by
    intro a w γw ws z
    rw [Int.cast_sub, zres, Int.cast_natCast, zero_sub, neg_eq_zero,
      ZMod.natCast_eq_zero_iff] at z
    have := Nat.le_of_dvd (by omega) z
    omega
  have vs : v < 2 * s := by omega
  -- the leg `y s` against `R s`
  have gridLeg : charge X Y n R s γ v (y * s) ((R * s : ℕ) : ℤ)
      = postCoeff X R s u (y * s) * Y (R * s) 0 := by
    have Rcast : (((R * s : ℕ) : ℤ) : ZMod s) = 0 := zres R
    have shift : ((R * s : ℕ) : ℤ) + ((y * s : ℕ) : ℤ) - R * s - u
        = ((y * s : ℕ) : ℤ) - u := by
      push_cast [ZMod.natCast_self]
      ring
    have other : ∀ w ∈ Ioc γ v, w ≠ u →
        cycleY Y n (v - w) ((R * s : ℕ) : ℤ) = f (v - w) (((R * s : ℕ) : ℤ) : ZMod s) ∧
          cycleY Y n (v - w) (((R * s : ℕ) : ℤ) + ((y * s : ℕ) : ℤ) - R * s - w)
            = f (v - w) ((((R * s : ℕ) : ℤ) : ZMod s) + ((y * s : ℕ) : ZMod s) - w) := by
      intro w hw ne
      have wm := mem_Ioc.1 hw
      have nj : n + (v - w) ≠ R * s := by omega
      refine ⟨read (v - w) (by omega) _ (by omega) (by omega) (Or.inr nj), ?_⟩
      have r := read (v - w) (by omega) (((R * s : ℕ) : ℤ) + ((y * s : ℕ) : ℤ) - R * s - w)
        (by omega) (by omega) (Or.inr nj)
      rw [r]
      congr 1
      push_cast [ZMod.natCast_self]
      ring
    have wu : ∀ w ∈ Ioc γ v, w < s ∨ u < w := fun w _ => by omega
    have e := charge_single_cost (X := X) (Y := Y) (n := n) (R := R) (s := s) (I := y * s)
      f ((R * s : ℕ) : ℤ) cost other
    have completed : cycleCharge (postCoeff X R s) f γ v (y * s)
        ((((R * s : ℕ) : ℤ)) : ZMod s) = 0 := by
      rw [Rcast]
      exact grid_paid
    have first : cycleY Y n (v - u) ((R * s : ℕ) : ℤ) = Y (R * s) 0 := by
      rw [cycleY_joint_read joint le_rfl, Nat.sub_self, zero_mul]
    have f0 : f (v - u) (((R * s : ℕ) : ℤ) : ZMod s) = 0 := by
      rw [Rcast]
      exact zero _ joint
    have second : cycleY Y n (v - u) (((R * s : ℕ) : ℤ) + ((y * s : ℕ) : ℤ) - R * s - u)
        = f (v - u) ((((R * s : ℕ) : ℤ) : ZMod s) + ((y * s : ℕ) : ZMod s) - u) := by
      have r := off (v - u) (by omega) (((R * s : ℕ) : ℤ) + ((y * s : ℕ) : ℤ) - R * s - u)
        (by omega) (by omega) (by
          rw [shift]
          exact private_residue y u γu us)
      rw [r]
      congr 1
      push_cast [ZMod.natCast_self]
      ring
    rw [completed, first, f0, second, sub_zero, sub_self, sub_zero, zero_add] at e
    exact e
  -- the private leg against `y s`
  have privateLeg : charge X Y n R s γ v c ((y * s : ℕ) : ℤ)
      = postCoeff X R s u c * (Y (y * s) ((R - y) * s) - Y 0 (R * s)) := by
    have ycast : (((y * s : ℕ) : ℤ) : ZMod s) = 0 := zres y
    have shift : ∀ w : ℕ, ((y * s : ℕ) : ℤ) + (c : ℤ) - R * s - w = (u : ℤ) - w := by
      intro w
      have d := congrArg (Nat.cast : ℕ → ℤ) dsum
      simp only [hc, Nat.cast_add, Nat.cast_mul] at d ⊢
      linear_combination d
    have cres : (c : ZMod s) = u := by simp [hc]
    have other : ∀ w ∈ Ioc γ v, w ≠ u →
        cycleY Y n (v - w) ((y * s : ℕ) : ℤ) = f (v - w) (((y * s : ℕ) : ℤ) : ZMod s) ∧
          cycleY Y n (v - w) (((y * s : ℕ) : ℤ) + (c : ℤ) - R * s - w)
            = f (v - w) ((((y * s : ℕ) : ℤ) : ZMod s) + (c : ZMod s) - w) := by
      intro w hw ne
      have wm := mem_Ioc.1 hw
      have nj : n + (v - w) ≠ R * s := by omega
      refine ⟨read (v - w) (by omega) _ (by omega) (by omega) (Or.inr nj), ?_⟩
      have r := read (v - w) (by omega) (((y * s : ℕ) : ℤ) + (c : ℤ) - R * s - w)
        (by rw [shift]; omega) (by rw [shift]; omega) (Or.inr nj)
      rw [r, shift, ycast, cres, zero_add, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    have e := charge_single_cost (X := X) (Y := Y) (n := n) (R := R) (s := s) (I := c)
      f ((y * s : ℕ) : ℤ) cost other
    have completed : cycleCharge (postCoeff X R s) f γ v c
        ((((y * s : ℕ) : ℤ)) : ZMod s) = 0 := by
      rw [ycast]
      exact private_paid
    have first : cycleY Y n (v - u) ((y * s : ℕ) : ℤ) = Y (y * s) ((R - y) * s) :=
      cycleY_joint_read joint yR
    have second : cycleY Y n (v - u) (((y * s : ℕ) : ℤ) + (c : ℤ) - R * s - u) = Y 0 (R * s) := by
      have r := cycleY_joint_read (Y := Y) (s := s) joint (Nat.zero_le R)
      rw [Nat.zero_mul, Nat.sub_zero] at r
      rw [shift, sub_self]
      exact r
    have f0 : f (v - u) (((y * s : ℕ) : ℤ) : ZMod s) = 0 := by
      rw [ycast]
      exact zero _ joint
    have f1 : f (v - u) ((((y * s : ℕ) : ℤ) : ZMod s) + (c : ZMod s) - u) = 0 := by
      rw [ycast, cres, zero_add, sub_self]
      exact zero _ joint
    rw [completed, first, second, f0, f1, sub_zero, sub_zero, zero_add] at e
    exact e
  -- the leg `R s` has no post, and no direct part
  have cornerLeg : charge X Y n R s γ v (R * s) (c : ℤ) = 0 :=
    sum_eq_zero fun w hw => by rw [corner w hw, zero_mul]
  have cornerDirect : ∀ (g : ℕ → HField) (b : ℕ),
      ∑ q ∈ range (b + 1), (if R * s + q ≤ R * s + γ then X (R * s) q * g q else 0) = 0 := by
    intro g b
    rw [direct_single (x := R) γs le_rfl grid
      (fun l lR Rl => absurd (lR.trans_le Rl) (lt_irrefl l)), Nat.sub_self, zero_mul,
      H.X_skew, H.X_row, neg_zero, zero_mul, ite_self]
  -- the two fitted values `U_y = U_R`
  have U : ∀ z : ℕ, z * s ≤ N → cycleY Y n v ((z * s : ℕ) : ℤ) = f v 0 := by
    intro z zN
    rw [read v (by omega) _ (by omega) (by omega) (Or.inr (by omega)), zres z]
  have Uy : Y (y * s) c = f v 0 := by
    have r := U y yN
    unfold cycleY atZ at r
    have mate : (n : ℤ) + v - ((y * s : ℕ) : ℤ) = c := by omega
    rwa [mate, ite_eq_left (show 0 ≤ ((y * s : ℕ) : ℤ) ∧ 0 ≤ (c : ℤ) by omega),
      Int.toNat_natCast, Int.toNat_natCast] at r
  have UR : Y (R * s) u = f v 0 := by
    have r := U R RN
    unfold cycleY atZ at r
    have mate : (n : ℤ) + v - ((R * s : ℕ) : ℤ) = u := by omega
    rwa [mate, ite_eq_left (show 0 ≤ ((R * s : ℕ) : ℤ) ∧ 0 ≤ (u : ℤ) by omega),
      Int.toNat_natCast, Int.toNat_natCast] at r
  have directLeg : (∑ q ∈ range (R * s + 1),
        (if y * s + q ≤ R * s + γ then X (y * s) q * Y (R * s - q) c else 0))
      + (∑ q ∈ range (c + 1),
        (if y * s + q ≤ R * s + γ then X (y * s) q * Y (c - q) (R * s) else 0)) = 0 := by
    rw [direct_single γs yR grid lower (fun q => Y (R * s - q) c),
      direct_single γs yR grid lower (fun q => Y (c - q) (R * s)),
      ite_eq_left (show (R - y) * s ≤ R * s by omega),
      ite_eq_left (show (R - y) * s ≤ c by omega),
      show R * s - (R - y) * s = y * s by omega, show c - (R - y) * s = u by omega,
      H.Y_skew u (R * s), Uy, UR]
    ring
  have sum := legTerm_sum H yN RN cN
  rw [legTerm_eq H (γ := γ) (v := v) (I := y * s) (b := R * s) (c := c)
      (show y * s + R * s + c = R * s + (n + v) by omega),
    legTerm_eq H (γ := γ) (v := v) (I := R * s) (b := c) (c := y * s)
      (show R * s + c + y * s = R * s + (n + v) by omega),
    legTerm_private H (γ := γ) (v := v) (I := c) (b := y * s) (c := R * s)
      (show c + y * s + R * s = R * s + (n + v) by omega) grid pc,
    cornerDirect, cornerDirect, directLeg, gridLeg, cornerLeg, privateLeg] at sum
  have mate : postCoeff X R s u c = -postCoeff X R s u (y * s) := by
    unfold postCoeff
    rw [ite_eq_left (show c ≤ R * s + u by omega), ite_eq_left (show y * s ≤ R * s + u by omega),
      show R * s + u - c = y * s by omega, show R * s + u - y * s = c by omega, H.X_skew]
  rw [mate, H.Y_skew 0 (R * s)] at sum
  linear_combination sum

/-- **`below`** from the arrays, in the form consumed by `window_zero_offJoint`: with all charges
below the grade `κ + β` zero, a counted grid argument with `J_y` read at cost `t` has no post
between `γ` and `t`. -/
theorem below_of_arrays (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s γ e κ g : ℕ} [NeZero s] (large : 5 ≤ R) (γs : γ < s) (es : e < s) (gs : g ∣ s)
    (gκ : g ∣ κ) (sum_le : κ + g ≤ s) (γκ : γ < κ)
    (NR : N = R * s + γ) (nN : n + e = N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (rows : ∀ I J, ¬s ∣ I → I < s + κ → R * s + γ < I + J → I + J < R * s + (κ + g) → X I J = 0)
    (low : ∀ I J, ¬s ∣ I → I ≤ N → R * s + γ < I + J → I + J ≤ R * s + κ → X I J ≠ 0 →
      s ∣ J ∨ (I + J = R * s + κ ∧ g ∣ I))
    (f : ℕ → ZMod s → HField) (read : OffJoint Y N n R e (κ + g - 1) f)
    (zero : ZeroCompleted n R f)
    (S : Finset ℕ) (S_le : ∀ I ∈ S, I ≤ N) (hg : g = (S.gcd id).gcd s)
    (counted : ∀ I ∈ S, ∃ J ∈ S, I + J = R * s + κ ∧ postOnly X R s γ κ I ≠ 0 ∧
      postOnly X R s γ κ J ≠ 0)
    (high : ∀ I ∈ S, s ∣ I → 2 * s ≤ I)
    (clean : ∀ y, y * s ∈ S → ∀ l < R, y ≤ l → X (y * s) ((l - y) * s) = 0) :
    ∀ β < g,
      (∀ I ∈ S, ∀ v < κ + β, ∀ x,
        ∑ u ∈ Ioc γ v, postCoeff X R s u I * (f (v - u) x - f (v - u) (x + I - u)) = 0) →
      ∀ y, y * s ∈ S → Y (y * s) ((R - y) * s) ≠ 0 → ∀ u ∈ Ioc γ (κ + β),
        n + (κ + β - u) = R * s → ∀ w, γ < w → w < u → postCoeff X R s w (y * s) = 0 := by
  intro β βg prev y hy J0 u cost joint w γw wu
  have um := mem_Ioc.1 cost
  have s0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  -- the earlier grade `w + δ`
  set v := κ + β - u + w with hv
  have vlt : v < κ + β := by omega
  have total : n + v = R * s + w := by omega
  have IN := S_le _ hy
  have yR : y ≤ R := by
    by_contra c
    have t := Nat.mul_le_mul_right s (show R + 1 ≤ y by omega)
    rw [add_mul, one_mul] at t
    omega
  have y0 : 0 < y := by
    have twice := high _ hy (dvd_mul_left s y)
    refine Nat.pos_of_ne_zero fun c => ?_
    rw [c, zero_mul] at twice
    omega
  have only : ∀ v J, ∀ φ : ℕ → HField,
      ∑ u ∈ Ioc γ v, postOnly X R s γ u J * φ u = ∑ u ∈ Ioc γ v, postCoeff X R s u J * φ u :=
    fun v J φ => sum_congr rfl fun u hu => by rw [postOnly, ite_eq_left (mem_Ioc.1 hu).1]
  have period : ∀ j < β, ∀ x, f j (x + g) = f j x :=
    window_period_below (postOnly X R s γ) f S (R := R) (γ := γ) (κ := κ) hg
      (fun u uγ J => ite_eq_right (by omega)) counted
      (fun J hJ v vκ z => by rw [only]; exact prev J hJ v vκ z)
  -- the private third argument
  have private_paid : cycleCharge (postCoeff X R s) f γ v ((R - y) * s + w) 0 = 0 := by
    have ws : w < s := by omega
    have pJ : ¬s ∣ (R - y) * s + w := fun d => by
      have d' : s ∣ w := (Nat.dvd_add_right (dvd_mul_left s (R - y))).1 d
      have := Nat.le_of_dvd (by omega) d'
      omega
    have JN : (R - y) * s + w ≤ N := by
      have := Nat.mul_le_mul_right s (show R - y + 1 ≤ R by omega)
      rw [Nat.succ_mul] at this
      omega
    by_cases vκ : v < κ
    · refine sum_eq_zero fun a ha => ?_
      have am := mem_Ioc.1 ha
      rcases eq_or_ne (postCoeff X R s a ((R - y) * s + w)) 0 with c | c
      · rw [c, zero_mul]
      unfold postCoeff at c
      split_ifs at c with le
      swap
      · exact absurd rfl c
      rcases low _ (R * s + a - ((R - y) * s + w)) pJ JN (by omega) (by omega) c with d | ⟨d, _⟩
      · have shift := (ZMod.natCast_eq_zero_iff _ _).2 d
        rw [Nat.cast_sub le, Nat.cast_add (R * s), Nat.cast_mul R s, ZMod.natCast_self, mul_zero,
          zero_add, sub_eq_zero] at shift
        rw [← shift, add_sub_cancel_right, sub_self, mul_zero]
      · omega
    obtain ⟨β', hβ'⟩ : ∃ β', v = κ + β' := ⟨v - κ, by omega⟩
    rw [hβ']
    exact private_charge_offJoint H large γs es gs gκ sum_le γκ (show β' < g by omega) NR nN grid
      (fun I J pI Il above upto => rows I J pI Il above (by omega)) low f
      (fun j jβ => period j (by omega)) (fun j jv => read j (by omega)) zero pJ JN 0
  have corner : ∀ a ∈ Ioc γ v, postCoeff X R s a (R * s) = 0 := by
    intro a ha
    have am := mem_Ioc.1 ha
    have as : a < s := by omega
    have pa : ¬s ∣ a := fun d => by
      have := Nat.le_of_dvd (by omega) d
      omega
    unfold postCoeff
    rw [ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left, H.X_skew,
      rows a (R * s) pa (by omega) (by omega) (by omega), neg_zero]
  have δ : γ ≤ e := by omega
  have result := mixed_joint_post H (e := e) (v := v) (u := w) (y := y) (R := R) γs es γw (by omega)
    δ y0 yR NR nN total grid (clean y hy) corner f (fun j jv => read j (by omega)) zero
    private_paid (prev _ hy v vlt 0)
  exact (mul_eq_zero.mp result).resolve_left J0

/-- **`eq:charged-window` for the high protected choice with a genuine simultaneous list**, with
both the `L`-mean and the mixed lower-cost test proved. -/
theorem window_zero_high_joint (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {R s γ e κ g : ℕ} [NeZero s] (sp : s ∣ p) (aR : m / s < R)
    (large : 5 ≤ R) (γs : γ < s) (es : e < s) (gs : g ∣ s)
    (gκ : g ∣ κ) (sum_le : κ + g ≤ s) (γκ : γ < κ)
    (NR : N = R * s + γ) (nN : n + e = N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (rows : ∀ I J, ¬s ∣ I → I < s + κ → R * s + γ < I + J → I + J < R * s + (κ + g) → X I J = 0)
    (low : ∀ I J, ¬s ∣ I → I ≤ N → R * s + γ < I + J → I + J ≤ R * s + κ → X I J ≠ 0 →
      s ∣ J ∨ (I + J = R * s + κ ∧ g ∣ I))
    (f : ℕ → ZMod s → HField) (read : OffJoint Y N n R e (κ + g - 1) f)
    (zero : ZeroCompleted n R f)
    (S : Finset ℕ) (S_le : ∀ I ∈ S, I ≤ N) (hg : g = (S.gcd id).gcd s)
    (counted : ∀ I ∈ S, ∃ J ∈ S, I + J = R * s + κ ∧ postOnly X R s γ κ I ≠ 0 ∧
      postOnly X R s γ κ J ≠ 0)
    (before : ∀ I ∈ S, ∀ u < κ, postOnly X R s γ u I ≠ 0 → (I : ZMod s) = u)
    (choice : ∀ y, y * s ∈ S → earlierGcd X R s (p / s) < y ∧
      (¬earlierGcd X R s (p / s) ∣ y ∨ R - earlierGcd X R s (p / s) < y)) :
    ∀ I ∈ S, ∀ v < κ + g, ∀ x,
      ∑ u ∈ Ioc γ v, postCoeff X R s u I * (f (v - u) x - f (v - u) (x + I - u)) = 0 := by
  have H := arrayFacts data pre
  have P0 := (leadScore_facts data LD pQ lowm mN (Nat.pos_of_ne_zero (NeZero.ne s)) sp).1
  have L0 : 0 < earlierGcd X R s (p / s) := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right _ _) P0
  refine window_zero_high_offJoint data LD pQ lowm mN pre sp aR large γs es gs gκ sum_le γκ NR nN
    grid rows low f read zero S S_le hg counted before choice
    (below_of_arrays H large γs es gs gκ sum_le γκ NR nN grid rows low f read zero S S_le hg
      counted (fun I hI gridI => ?_)
      (fun y hy => protected_clean H (earlierGcd_dvd X) (choice y hy).2))
  obtain ⟨y, rfl⟩ := gridI
  rw [mul_comm s y] at hI ⊢
  have := (choice y hI).1
  exact Nat.mul_le_mul_right s (by omega)

end SkewExistenceAyb.History
