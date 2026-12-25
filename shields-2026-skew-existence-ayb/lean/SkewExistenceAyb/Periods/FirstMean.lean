/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Periods.FirstSteps
import SkewExistenceAyb.Periods.AveragedInduction
import SkewExistenceAyb.Periods.SafeAscent

/-!
# The safe-class mean identity of `lem:original-stop`

The lists of `eq:first-lower-data` on the cycle `qℤ/pℤ`, and the vanishing mean of
`D_r(i, j) + D_r(j, i)` over a safe class of `j`, from `eq:first-full` at the sites
`i, j, n - a - r - i - j`.  With `AveragedData.periodic_and_shifts` this gives **The two
averages**.

The cycle has `M` points and `p = q M`, `L = q ℓ`, `H = q h`; the point `g` stands for its
positive representative `rep q g` in `(0, p]`.
-/

namespace SkewExistenceAyb

open Finset

variable {K : Type*} [Field K] {M q : ℕ}

/-- The positive representative in `(0, qM]` of a point of the cycle. -/
def siteRep (q : ℕ) (g : ZMod M) : ℤ := (q : ℤ) * if g.val = 0 then (M : ℤ) else g.val

theorem siteRep_bounds [NeZero M] (hq : 0 < q) (g : ZMod M) :
    0 < siteRep q g ∧ siteRep q g ≤ (q * M : ℕ) ∧ (q : ℤ) ∣ siteRep q g := by
  have hM := NeZero.pos M
  have hg := ZMod.val_lt g
  unfold siteRep
  refine ⟨?_, ?_, dvd_mul_right _ _⟩
  · split_ifs
    · positivity
    · have : (0 : ℤ) < g.val := by omega
      positivity
  · rw [Nat.cast_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    split_ifs <;> omega

/-- The representative of the class of `t` differs from `q t` by a multiple of `qM`. -/
theorem siteRep_intCast [NeZero M] (t : ℤ) :
    ((q * M : ℕ) : ℤ) ∣ q * t - siteRep q (t : ZMod M) := by
  have h : (M : ℤ) ∣ t - (if (t : ZMod M).val = 0 then (M : ℤ) else (t : ZMod M).val) := by
    have h1 : (M : ℤ) ∣ t - (t : ZMod M).val := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, sub_self]
    split_ifs with h0
    · rw [h0, Nat.cast_zero, sub_zero] at h1
      exact dvd_sub h1 dvd_rfl
    · exact h1
  rw [siteRep, ← mul_sub, Nat.cast_mul]
  exact mul_dvd_mul_left _ h

omit [Field K] in
/-- A position with the step `qM` below it takes the value at its representative. -/
theorem apply_eq_apply_siteRep [NeZero M] (hq : 0 < q) (F : ℤ → K) {s : ℤ} (hs : 0 < s)
    (g : ZMod M) (cls : ((q * M : ℕ) : ℤ) ∣ s - siteRep q g) (P : ℤ → Prop)
    (hP : ∀ t, ((q * M : ℕ) : ℤ) ∣ s - t → P t)
    (step : ∀ t, 0 < t → t + (q * M : ℕ) ≤ s → P t → ((q * M : ℕ) : ℤ) ∣ s - t →
      F (t + (q * M : ℕ)) = F t) : F s = F (siteRep q g) := by
  obtain ⟨b1, b2, -⟩ := siteRep_bounds (M := M) hq g
  set p : ℤ := ((q * M : ℕ) : ℤ) with hp
  have p0 : 0 < p := by
    have := NeZero.pos M
    rw [hp]
    exact_mod_cast Nat.mul_pos hq this
  obtain ⟨k, hk⟩ := cls
  have k0 : 0 ≤ k := by
    by_contra h
    have : p * k ≤ p * (-1) := mul_le_mul_of_nonneg_left (by omega) p0.le
    omega
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le k0
  have key : ∀ j : ℕ, j ≤ k → F (siteRep q g + p * j) = F (siteRep q g) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have e : siteRep q g + p * ((j + 1 : ℕ) : ℤ) = (siteRep q g + p * j) + p := by
        push_cast
        ring
      have dv : p ∣ s - (siteRep q g + p * j) := by
        rw [show s - (siteRep q g + p * j) = (s - siteRep q g) - p * j by ring, hk]
        exact dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
      have le : siteRep q g + p * j + p ≤ s := by
        have : p * ((j : ℤ) + 1) ≤ p * k := mul_le_mul_of_nonneg_left (by omega) p0.le
        rw [mul_add, mul_one] at this
        omega
      have pos : 0 < siteRep q g + p * j := by
        have := mul_nonneg p0.le (Int.natCast_nonneg j)
        omega
      rw [e, step _ pos le (hP _ dv) dv, ih (by omega)]
  have := key k le_rfl
  rwa [show siteRep q g + p * (k : ℤ) = s by omega] at this

/-- The facts used for the safe-class mean. -/
structure FirstMeanData (X Y : ℕ → ℕ → K) (n e a H L R M q ℓ h : ℕ) : Prop where
  X_skew : ∀ u v, X u v = -X v u
  Y_skew : ∀ u v, Y u v = -Y v u
  X_low : ∀ u v, u + v < n - H → X u v = 0
  Y_low : ∀ u v, u + v < n → Y u v = 0
  /-- `eq:polarized` on the box of span `n + e`. -/
  pol : ∀ α ≤ n + e, ∀ β ≤ n + e, ∀ γ ≤ n + e,
    (∑ s ∈ range (β + 1), X α s * Y (β - s) γ + ∑ s ∈ range (α + 1), X s β * Y γ (α - s))
      + (∑ s ∈ range (γ + 1), X β s * Y (γ - s) α + ∑ s ∈ range (β + 1), X s γ * Y α (β - s))
      + (∑ s ∈ range (α + 1), X γ s * Y (α - s) β
        + ∑ s ∈ range (γ + 1), X s α * Y β (γ - s)) = 0
  H_le : H ≤ n
  q_pos : 0 < q
  L_eq : L = q * ℓ
  H_eq : H = q * h
  ℓ_dvd : ℓ ∣ M
  q_n : q ∣ n
  L_m : L ∣ n - H
  size : 3 * (q * M) + a + R ≤ n
  old_on_L : ∀ u v, X u v ≠ 0 → u + v < n + a → L ∣ u ∧ L ∣ v
  grid : ∀ u v, Y u v ≠ 0 → u + v ≤ n + R → q ∣ u ∧ q ∣ v
  /-- The period `p` of the lists `C^w` on the grid. -/
  periodC : ∀ w ≤ H + a + R, ∀ s : ℤ, 0 < s → s + (q * M : ℕ) ≤ n → (q : ℤ) ∣ s →
    tabC Y n w (s + (q * M : ℕ)) = tabC Y n w s

namespace FirstMeanData

variable {X Y : ℕ → ℕ → K} {n e a H L R ℓ h : ℕ}

/-- A nonzero `C^z` on the grid has `q ∣ z`. -/
private theorem cost (D : FirstMeanData X Y n e a H L R M q ℓ h) {z : ℕ} (hz : z ≤ R) {s : ℤ}
    (c : tabC Y n z s ≠ 0) : (q : ℤ) ∣ s ∧ q ∣ z := by
  unfold tabC zent at c
  split_ifs at c with c0
  swap
  · exact absurd rfl c
  obtain ⟨c1, c2⟩ := c0
  obtain ⟨h1, h2⟩ := D.grid _ _ c (by omega)
  have hn : (q : ℤ) ∣ n := Int.natCast_dvd_natCast.2 D.q_n
  have a1 := Int.natCast_dvd_natCast.2 h1
  have a2 := Int.natCast_dvd_natCast.2 h2
  rw [Int.toNat_of_nonneg c1] at a1
  rw [Int.toNat_of_nonneg c2] at a2
  have hs : (q : ℤ) ∣ s := by simpa using dvd_sub hn a1
  exact ⟨hs, Int.natCast_dvd_natCast.1 (by simpa using dvd_sub a2 hs)⟩

/-- A nonzero older leg at `s` has `s - H + y` a nonnegative multiple of `L`. -/
private theorem leg (D : FirstMeanData X Y n e a H L R M q ℓ h) {y : ℕ} (hy : y < H + a) {s : ℤ}
    (c : tabX X n H y s ≠ 0) : 0 ≤ s + y - H ∧ (L : ℤ) ∣ s + y - H ∧ (L : ℤ) ∣ s - H := by
  unfold tabX zent at c
  split_ifs at c with c0
  swap
  · exact absurd rfl c
  obtain ⟨c1, c2⟩ := c0
  have hH := D.H_le
  obtain ⟨h1, h2⟩ := D.old_on_L _ _ c (by omega)
  have a1 := Int.natCast_dvd_natCast.2 h1
  have a2 := Int.natCast_dvd_natCast.2 h2
  rw [Int.toNat_of_nonneg c1] at a1
  rw [Int.toNat_of_nonneg c2] at a2
  refine ⟨c2, a2, ?_⟩
  have hm : (L : ℤ) ∣ (n : ℤ) - H := by
    have := Int.natCast_dvd_natCast.2 D.L_m
    rwa [Nat.cast_sub hH] at this
  have := dvd_sub hm a1
  rwa [show (n : ℤ) - H - (n - s) = s - H by ring] at this

/-- The list `C^z` on the cycle. -/
def cycC (_ : FirstMeanData X Y n e a H L R M q ℓ h) (z : ℕ) (g : ZMod M) : K :=
  tabC Y n z (siteRep q g)

/-- The list `Z^m` on the cycle, at the positive representatives. -/
def cycZ (_ : FirstMeanData X Y n e a H L R M q ℓ h) (m : ℕ) (g : ZMod M) : K :=
  tabZ X n a m (siteRep q g)

/-- **The safe-class mean identity.**  At a grade `r` with `q ∤ a + r`, given the step `p` of
`Z^r` on the safe grid positions, the step of all smaller grades on the grid, and the vanishing of
`C^0_i + C^0_j` at an unsafe leading landing. -/
theorem mean [NeZero M] (D : FirstMeanData X Y n e a H L R M q ℓ h)
    [Fintype (AddSubgroup.zmultiples (ℓ : ZMod M))] {r : ℕ} (hr : r ≤ R) (off : ¬q ∣ a + r)
    (safeStep : ∀ s : ℤ, 0 < s → s + a + r + (q * M : ℕ) ≤ n + e → (q : ℤ) ∣ s →
      ¬(L : ℤ) ∣ s - H → tabZ X n a r (s + (q * M : ℕ)) = tabZ X n a r s)
    (lowStep : ∀ m < r, q ∣ r - m → ∀ s : ℤ, 0 < s → s + a + m + (q * M : ℕ) ≤ n + e →
      (q : ℤ) ∣ s → tabZ X n a m (s + (q * M : ℕ)) = tabZ X n a m s)
    (odd : ∀ g g' : ZMod M, g + g' - (h : ZMod M) ∈ AddSubgroup.zmultiples (ℓ : ZMod M) →
      D.cycC 0 g + D.cycC 0 g' = 0)
    (i j : ZMod M) (safe : j - (h : ZMod M) ∉ AddSubgroup.zmultiples (ℓ : ZMod M)) :
    ∑ k : AddSubgroup.zmultiples (ℓ : ZMod M),
      (foldSum D.cycC D.cycZ (fun z => ((z / q : ℕ) : ZMod M)) r i (j + k)
        + foldSum D.cycC D.cycZ (fun z => ((z / q : ℕ) : ZMod M)) r (j + k) i) = 0 := by
  classical
  have hq := D.q_pos
  have hH := D.H_le
  have size := D.size
  have pM : (q * M : ℕ) = q * M := rfl
  -- membership in `(AddSubgroup.zmultiples (ℓ : ZMod M))` is divisibility by `ℓ`
  have memΛ : ∀ t : ℤ, (t : ZMod M) ∈ (AddSubgroup.zmultiples (ℓ : ZMod M)) ↔ (ℓ : ℤ) ∣ t := by
    intro t
    have hℓM : (ℓ : ℤ) ∣ M := Int.natCast_dvd_natCast.2 D.ℓ_dvd
    constructor
    · rintro ⟨k, hk⟩
      have e : ((k * ℓ : ℤ) : ZMod M) = (t : ZMod M) := by
        rw [← hk]
        simp
      have := hℓM.trans ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e)
      simpa using dvd_add this (dvd_mul_left (ℓ : ℤ) k)
    · rintro ⟨d, rfl⟩
      exact ⟨d, by simp [mul_comm]⟩
  have Lp : (L : ℤ) ∣ ((q * M : ℕ) : ℤ) := by
    rw [D.L_eq]
    exact Int.natCast_dvd_natCast.2 (mul_dvd_mul_left q D.ℓ_dvd)
  -- safety of a position in terms of its class
  have safeOf : ∀ (s : ℤ) (g : ZMod M), ((q * M : ℕ) : ℤ) ∣ s - siteRep q g →
      ((L : ℤ) ∣ s - H ↔ g - (h : ZMod M) ∈ (AddSubgroup.zmultiples (ℓ : ZMod M))) := by
    intro s g cls
    obtain ⟨t, rfl⟩ := ZMod.intCast_surjective g
    have c2 := siteRep_intCast (q := q) (M := M) t
    have c : (L : ℤ) ∣ s - q * t := by
      have := Lp.trans (dvd_sub cls c2)
      rwa [show s - siteRep q (t : ZMod M) - (q * t - siteRep q (t : ZMod M)) = s - q * t by
        ring] at this
    rw [show (t : ZMod M) - (h : ZMod M) = ((t - h : ℤ) : ZMod M) by push_cast; ring, memΛ]
    have e : (L : ℤ) ∣ s - H ↔ (L : ℤ) ∣ q * (t - h) := by
      rw [show s - (H : ℤ) = (s - q * t) + q * (t - h) by rw [D.H_eq]; push_cast; ring]
      exact dvd_add_right c
    rw [e, D.L_eq, Nat.cast_mul, mul_dvd_mul_iff_left (by exact_mod_cast hq.ne')]
  set I := siteRep q i with hI
  obtain ⟨I0, Ip, qI⟩ := siteRep_bounds (M := M) hq i
  have Icls : ((q * M : ℕ) : ℤ) ∣ q * (I / q) - I := by
    rw [Int.mul_ediv_cancel' qI, sub_self]
    exact dvd_zero _
  -- one value of `k`
  have one : ∀ k : (AddSubgroup.zmultiples (ℓ : ZMod M)),
      foldSum D.cycC D.cycZ (fun z => ((z / q : ℕ) : ZMod M)) r i (j + k)
        + foldSum D.cycC D.cycZ (fun z => ((z / q : ℕ) : ZMod M)) r (j + k) i
      = -∑ y ∈ range (H + a), tabX X n H y I
        * (tabC Y n (H + a + r - y) (siteRep q (j + (k : ZMod M)))
          - tabC Y n (H + a + r - y) (siteRep q (j + (k : ZMod M)) + I - H + y)) := by
    intro k
    set J := siteRep q (j + (k : ZMod M)) with hJ
    obtain ⟨J0, Jp, qJ⟩ := siteRep_bounds (M := M) hq (j + (k : ZMod M))
    have Jsafe : ¬(L : ℤ) ∣ J - H := fun c => safe <| by
      have := (safeOf J (j + (k : ZMod M)) (by rw [hJ, sub_self]; exact dvd_zero _)).1 c
      have := (AddSubgroup.zmultiples (ℓ : ZMod M)).sub_mem this k.2
      rwa [show j + (k : ZMod M) - h - k = j - h by ring] at this
    set l : ℤ := n - (a + r) - I - J with hl
    have offl : ¬(q : ℤ) ∣ l := fun c => off <| Int.natCast_dvd_natCast.1 <| by
      have := dvd_sub (dvd_sub (dvd_sub (Int.natCast_dvd_natCast.2 D.q_n) qI) qJ) c
      rwa [show (n : ℤ) - I - J - l = ((a + r : ℕ) : ℤ) by rw [hl]; push_cast; ring] at this
    have lsafe : ¬(L : ℤ) ∣ l - H := fun c => offl <| by
      have h1 : (q : ℤ) ∣ L := Int.natCast_dvd_natCast.2 (D.L_eq ▸ dvd_mul_right q ℓ)
      have h2 : (q : ℤ) ∣ H := Int.natCast_dvd_natCast.2 (D.H_eq ▸ dvd_mul_right q h)
      simpa using dvd_add (h1.trans c) h2
    have full := first_full_of_polarized D.X_skew D.Y_skew D.X_low D.Y_low D.pol (a := a) (r := r)
      (i := I) (j := J) (l := l) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    have noleg : ∀ s : ℤ, ¬(L : ℤ) ∣ s - H → ∀ t : ℤ, (∑ y ∈ range (H + a), tabX X n H y s
        * (tabC Y n (H + a + r - y) t - tabC Y n (H + a + r - y) (t + s - H + y))) = 0 :=
      fun s hs t => sum_eq_zero fun y hy => by
        have : tabX X n H y s = 0 :=
          by_contra fun c => hs (D.leg (mem_range.1 hy) c).2.2
        rw [this, zero_mul]
    have Cl : ∀ z ∈ range (r + 1), tabC Y n z l = 0 := fun z hz =>
      by_contra fun c => offl (D.cost (by have := mem_range.1 hz; omega) c).1
    have third : ∑ z ∈ range (r + 1),
        tabC Y n z l * (tabZ X n a (r - z) I - tabZ X n a (r - z) (I + l + z)) = 0 :=
      sum_eq_zero fun z hz => by rw [Cl z hz, zero_mul]
    simp only [noleg J Jsafe, noleg l lsafe, add_zero, third] at full
    refine eq_neg_of_add_eq_zero_left ?_
    rw [← full]
    have key : foldSum D.cycC D.cycZ (fun z => ((z / q : ℕ) : ZMod M)) r i (j + k)
          + foldSum D.cycC D.cycZ (fun z => ((z / q : ℕ) : ZMod M)) r (j + k) i
        = ∑ z ∈ range (r + 1),
            tabC Y n z I * (tabZ X n a (r - z) J - tabZ X n a (r - z) (J + I + z))
          + ∑ z ∈ range (r + 1),
            tabC Y n z J * (tabZ X n a (r - z) l - tabZ X n a (r - z) (l + J + z)) := by
      unfold foldSum cycC cycZ
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun z hz => ?_
      have hzr := mem_range.1 hz
      rw [← hI, ← hJ]
      -- reflection of the third leg
      have refl : ∀ k' : ℤ, tabZ X n a (r - z) (n - a - ((r - z : ℕ) : ℤ) - k')
          = -tabZ X n a (r - z) k' := by
        intro k'
        unfold tabZ
        rw [zent_skew D.X_skew]
        congr 2 <;> ring
      have r1 := refl (I + J + z)
      have r2 := refl I
      rw [show (n : ℤ) - a - ((r - z : ℕ) : ℤ) - (I + J + z) = l by omega] at r1
      rw [show (n : ℤ) - a - ((r - z : ℕ) : ℤ) - I = l + J + z by omega] at r2
      rw [r1, r2, show J + I + (z : ℤ) = I + J + z by ring]
      -- folding the landing
      have fold : (tabC Y n z I + tabC Y n z J) * (tabZ X n a (r - z) (I + J + z)
          - tabZ X n a (r - z) (siteRep q (i + (j + (k : ZMod M)) + ((z / q : ℕ) : ZMod M)))) =
              0 := by
        by_cases hC : tabC Y n z I = 0 ∧ tabC Y n z J = 0
        · rw [hC.1, hC.2, add_zero, zero_mul]
        have qz : q ∣ z := by
          rcases not_and_or.1 hC with c | c
          · exact (D.cost (by omega) c).2
          · exact (D.cost (by omega) c).2
        obtain ⟨z', rfl⟩ := qz
        rw [Nat.mul_div_cancel_left _ hq]
        set g : ZMod M := i + (j + (k : ZMod M)) + (z' : ZMod M) with hg
        have cls : ((q * M : ℕ) : ℤ) ∣ I + J + ((q * z' : ℕ) : ℤ) - siteRep q g := by
          obtain ⟨ti, hti⟩ := ZMod.intCast_surjective i
          obtain ⟨tj, htj⟩ := ZMod.intCast_surjective (j + (k : ZMod M))
          have e : g = ((ti + tj + z' : ℤ) : ZMod M) := by
            rw [hg, ← hti, ← htj]
            push_cast
            ring
          have c1 := siteRep_intCast (q := q) (M := M) ti
          have c2 := siteRep_intCast (q := q) (M := M) tj
          have c3 := siteRep_intCast (q := q) (M := M) (ti + tj + z')
          rw [hti] at c1
          rw [htj] at c2
          rw [← e] at c3
          have := dvd_sub c3 (dvd_add c1 c2)
          rwa [show q * (ti + tj + (z' : ℤ)) - siteRep q g
              - (q * ti - siteRep q i + (q * tj - siteRep q (j + (k : ZMod M))))
              = I + J + ((q * z' : ℕ) : ℤ) - siteRep q g by
            rw [hI, hJ]; push_cast; ring] at this
        have qs : (q : ℤ) ∣ I + J + ((q * z' : ℕ) : ℤ) :=
          dvd_add (dvd_add qI qJ) (Int.natCast_dvd_natCast.2 (dvd_mul_right q z'))
        have pos : (0 : ℤ) < I + J + ((q * z' : ℕ) : ℤ) := by positivity
        have qp : (q : ℤ) ∣ ((q * M : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 (dvd_mul_right q M)
        have qt : ∀ t : ℤ, ((q * M : ℕ) : ℤ) ∣ I + J + ((q * z' : ℕ) : ℤ) - t → (q : ℤ) ∣ t :=
          fun t ht => by simpa using dvd_sub qs (qp.trans ht)
        rcases Nat.eq_zero_or_pos z' with rfl | z0
        swap
        · have hz0 : 0 < q * z' := Nat.mul_pos hq z0
          rw [apply_eq_apply_siteRep hq (tabZ X n a (r - q * z')) pos g cls (fun t => (q : ℤ) ∣ t)
            qt (fun t t0 tle qt' _ => lowStep _ (by omega)
              (by rw [show r - (r - q * z') = q * z' by omega]; exact dvd_mul_right _ _) t t0
              (by omega) qt'), sub_self, mul_zero]
        simp only [mul_zero, Nat.cast_zero, add_zero, Nat.sub_zero] at cls pos qs ⊢
        by_cases hs : (L : ℤ) ∣ I + J - H
        · have hgh : g - (h : ZMod M) ∈ (AddSubgroup.zmultiples (ℓ : ZMod M)) :=
            (safeOf _ g cls).1 hs
          have h0 := odd i (j + (k : ZMod M)) (by
            rwa [show i + (j + (k : ZMod M)) - h = g - h by rw [hg]; simp])
          unfold cycC at h0
          rw [← hI, ← hJ] at h0
          rw [h0, zero_mul]
        · have safet : ∀ t : ℤ, ((q * M : ℕ) : ℤ) ∣ I + J - t →
              (q : ℤ) ∣ t ∧ ¬(L : ℤ) ∣ t - H := fun t ht => by
            refine ⟨by simpa using dvd_sub qs (qp.trans ht), fun c => hs ?_⟩
            have := dvd_add (Lp.trans ht) c
            rwa [show I + J - t + (t - H) = I + J - H by ring] at this
          rw [apply_eq_apply_siteRep hq (tabZ X n a r) pos g cls
            (fun t => (q : ℤ) ∣ t ∧ ¬(L : ℤ) ∣ t - H) safet
            (fun t t0 tle ht _ => safeStep t t0 (by omega) ht.1 ht.2), sub_self, mul_zero]
      rw [show j + (k : ZMod M) + i + ((z / q : ℕ) : ZMod M)
          = i + (j + (k : ZMod M)) + ((z / q : ℕ) : ZMod M) by ring]
      linear_combination fold
    linear_combination key
  -- the older terms have zero mean over the class
  rw [sum_congr rfl fun k _ => one k, sum_neg_distrib, neg_eq_zero, sum_comm]
  refine sum_eq_zero fun y hy => ?_
  rw [← mul_sum]
  by_cases hc : tabX X n H y I = 0
  · rw [hc, zero_mul]
  obtain ⟨s0, sL, -⟩ := D.leg (mem_range.1 hy) hc
  set s : ℤ := I + y - H with hs
  have qs : (q : ℤ) ∣ s :=
    (Int.natCast_dvd_natCast.2 (D.L_eq ▸ dvd_mul_right q ℓ)).trans sL
  obtain ⟨d, hd⟩ := qs
  have dΛ : ((d : ℤ) : ZMod M) ∈ (AddSubgroup.zmultiples (ℓ : ZMod M)) := by
    rw [memΛ]
    rw [hd, D.L_eq, Nat.cast_mul, mul_dvd_mul_iff_left (by exact_mod_cast hq.ne')] at sL
    exact sL
  have shifted : ∀ k : (AddSubgroup.zmultiples (ℓ : ZMod M)),
      tabC Y n (H + a + r - y) (siteRep q (j + (k : ZMod M)) + I - H + y)
      = tabC Y n (H + a + r - y) (siteRep q (j + (k : ZMod M) + (d : ZMod M))) := by
    intro k
    obtain ⟨J0, Jp, qJ⟩ := siteRep_bounds (M := M) hq (j + (k : ZMod M))
    rw [show siteRep q (j + (k : ZMod M)) + I - H + y =
        siteRep q (j + (k : ZMod M)) + s by rw [hs]; ring]
    have hy' := mem_range.1 hy
    have sle : s < I + a := by omega
    have cls : ((q * M : ℕ) : ℤ) ∣ siteRep q (j + (k : ZMod M)) + s - siteRep q (j + (k : ZMod
        M) + (d : ZMod M)) := by
      obtain ⟨tj, htj⟩ := ZMod.intCast_surjective (j + (k : ZMod M))
      have c1 := siteRep_intCast (q := q) (M := M) tj
      have c2 := siteRep_intCast (q := q) (M := M) (tj + d)
      rw [Int.cast_add, htj] at c2
      rw [htj] at c1
      have := dvd_sub c2 c1
      have e : q * (tj + d) - siteRep q (j + (k : ZMod M) + (d : ZMod M))
            - (q * tj - siteRep q (j + (k : ZMod M)))
          = siteRep q (j + (k : ZMod M)) + s
            - siteRep q (j + (k : ZMod M) + (d : ZMod M)) := by
        rw [hd]
        ring
      rwa [e] at this
    have qsum : (q : ℤ) ∣ siteRep q (j + (k : ZMod M)) + s := dvd_add qJ ⟨d, hd⟩
    exact apply_eq_apply_siteRep hq (tabC Y n (H + a + r - y)) (by omega) _ cls
      (fun t => (q : ℤ) ∣ t)
      (fun t ht => by
        have qp : (q : ℤ) ∣ ((q * M : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 (dvd_mul_right q M)
        simpa using dvd_sub qsum (qp.trans ht))
      (fun t t0 tle qt _ => D.periodC _ (by omega) t t0 (by omega) qt)
  refine mul_eq_zero_of_right _ ?_
  rw [sum_sub_distrib, sum_congr rfl fun k _ => shifted k, sub_eq_zero]
  refine (Fintype.sum_equiv (Equiv.addRight ⟨_, dΛ⟩) _ _ fun k => ?_).symm
  simp [add_assoc]

/-- **The two averages of `lem:original-stop`, from `eq:first-full`.**  On the progression
`r₀ + m q` of grades, `Z^{r₀ + m q}` at the positive representatives has period `B`, the group
generated by `Λ` and the support of the leading list. -/
theorem two_averages_period [NeZero M] [CharZero K] (D : FirstMeanData X Y n e a H L R M q ℓ h)
    [Fintype (AddSubgroup.zmultiples (ℓ : ZMod M))] {r0 : ℕ} (r0q : r0 < q) (off : ¬q ∣ a + r0)
    (safeStep : ∀ r ≤ R, ¬q ∣ a + r → ∀ s : ℤ, 0 < s → s + a + r + (q * M : ℕ) ≤ n + e →
      (q : ℤ) ∣ s → ¬(L : ℤ) ∣ s - H → tabZ X n a r (s + (q * M : ℕ)) = tabZ X n a r s)
    (lowStep : ∀ r < R, ¬q ∣ a + r → ∀ s : ℤ, 0 < s → s + a + r + (q * M : ℕ) ≤ n + e →
      (q : ℤ) ∣ s → tabZ X n a r (s + (q * M : ℕ)) = tabZ X n a r s)
    (odd : ∀ g g' : ZMod M, g + g' - (h : ZMod M) ∈ AddSubgroup.zmultiples (ℓ : ZMod M) →
      D.cycC 0 g + D.cycC 0 g' = 0)
    (leading_period : ∀ k ∈ AddSubgroup.zmultiples (ℓ : ZMod M), ∀ g : ZMod M,
      D.cycC 0 (g + k) = D.cycC 0 g)
    (unsafe_mem : (h : ZMod M) ∈ averageGroup (AddSubgroup.zmultiples (ℓ : ZMod M)) D.cycC)
    (active : ∃ g : ZMod M, g - (h : ZMod M) ∉ AddSubgroup.zmultiples (ℓ : ZMod M)
      ∧ D.cycC 0 g ≠ 0) :
    ∀ m, r0 + m * q ≤ R →
      ∀ b ∈ averageGroup (AddSubgroup.zmultiples (ℓ : ZMod M)) D.cycC, ∀ g : ZMod M,
        D.cycZ (r0 + m * q) (g + b) = D.cycZ (r0 + m * q) g := by
  intro m hm
  have hq := D.q_pos
  -- the grades on the progression
  have grade : ∀ t, ¬q ∣ a + (r0 + t * q) := fun t c => off <| by
    have := Nat.dvd_sub c (dvd_mul_left q t)
    rwa [show a + (r0 + t * q) - t * q = a + r0 by omega] at this
  have reindex : ∀ t, t ≤ m → ∀ i j : ZMod M,
      foldSum D.cycC D.cycZ (fun z => ((z / q : ℕ) : ZMod M)) (r0 + t * q) i j
        = foldSum (fun k => D.cycC (k * q)) (fun k => D.cycZ (r0 + k * q))
          (fun k => (k : ZMod M)) t i j := by
    intro t ht i j
    have htm : t * q ≤ m * q := Nat.mul_le_mul_right q ht
    unfold foldSum
    symm
    refine sum_of_injOn (fun k => k * q) (fun u _ v _ e => Nat.eq_of_mul_eq_mul_right hq e)
      (fun k hk => ?_) (fun z hz hz' => ?_) (fun k hk => ?_)
    · have hk' := Nat.lt_succ_iff.1 (mem_range.1 hk)
      have := Nat.mul_le_mul_right q hk'
      exact mem_range.2 (show k * q < r0 + t * q + 1 by omega)
    · have hzr := mem_range.1 hz
      have : D.cycC z i = 0 := by
        by_contra c
        obtain ⟨k, rfl⟩ := (D.cost (by omega) c).2
        refine hz' ⟨k, mem_range.2 ?_, mul_comm k q⟩
        by_contra hk
        have h1 : (t + 1) * q ≤ q * k := by
          rw [mul_comm q k]
          exact Nat.mul_le_mul_right q (by omega)
        rw [Nat.add_mul, one_mul] at h1
        omega
      rw [this, zero_mul]
    · have hk' := Nat.lt_succ_iff.1 (mem_range.1 hk)
      have e : r0 + (t - k) * q = r0 + t * q - k * q := by
        have := Nat.mul_le_mul_right q hk'
        rw [Nat.sub_mul]
        omega
      simp only [Nat.mul_div_cancel _ hq, e]
  have data : AveragedData (AddSubgroup.zmultiples (ℓ : ZMod M)) (fun k => D.cycC (k * q))
      (fun k => D.cycZ (r0 + k * q)) (fun k => (k : ZMod M)) (h : ZMod M) m :=
    { leading_period := by simpa using leading_period
      shift_zero := by simp
      unsafe_mem := by simpa [averageGroup] using unsafe_mem
      active := by simpa using active
      mean := fun t ht i j safe => by
        have htm : t * q ≤ m * q := Nat.mul_le_mul_right q ht
        have hr : r0 + t * q ≤ R := by omega
        have := D.mean hr (grade t) (safeStep _ hr (grade t))
          (fun m' hm' dv => lowStep m' (by omega) (fun c => grade t (by
            have := Nat.dvd_add c dv
            rwa [show a + m' + (r0 + t * q - m') = a + (r0 + t * q) by omega] at this)))
          odd i j safe
        rw [← this]
        exact sum_congr rfl fun k _ => by rw [reindex t ht, reindex t ht] }
  have := data.periodic_and_shifts.1 m le_rfl
  simpa [averageGroup] using this

end FirstMeanData

/-- The hypotheses of `FirstMeanData` are satisfiable with a nonzero leading list; here `X = 0`,
so the lists `Z` vanish. -/
example : FirstMeanData (fun _ _ => (0 : ℚ)) leadY 36 0 1 6 6 0 3 2 3 3 ∧
    tabC leadY 36 0 (siteRep 2 (1 : ZMod 3)) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · refine
      { X_skew := fun _ _ => by simp
        Y_skew := fun u v => ?_
        X_low := fun _ _ _ => rfl
        Y_low := fun u v h => ite_eq_right (by omega)
        pol := fun _ _ _ _ _ _ => by simp
        H_le := by decide
        q_pos := by decide
        L_eq := rfl
        H_eq := rfl
        ℓ_dvd := dvd_rfl
        q_n := by decide
        L_m := by decide
        size := by decide
        old_on_L := fun _ _ h => absurd rfl h
        grid := fun u v h _ => ?_
        periodC := fun w _ s s0 sn ev => ?_ }
    · unfold leadY
      by_cases h : u + v = 36 ∧ v % 2 = 0
      · rw [ite_eq_left h, ite_eq_left (by omega)]
        exact cycChar_neg (by omega)
      · rw [ite_eq_right h, ite_eq_right (by omega), neg_zero]
    · unfold leadY at h
      split_ifs at h with c
      · omega
      · exact absurd rfl h
    · obtain ⟨t, rfl⟩ : ∃ t : ℕ, s = t := ⟨s.toNat, by omega⟩
      rcases Nat.eq_zero_or_pos w with rfl | w0
      · rw [show (t : ℤ) + ((2 * 3 : ℕ) : ℤ) = ((t + 6 : ℕ) : ℤ) by push_cast; ring,
          leadY_at (by omega) (by omega), leadY_at (by omega) (by omega),
          show (t + 6) / 2 = t / 2 + 3 by omega]
        simp [cycChar, Nat.add_mod_right]
      · have zero : ∀ u : ℤ, 0 ≤ u → u ≤ 36 → tabC leadY 36 w u = 0 := by
          intro u u0 u36
          unfold tabC zent
          rw [ite_eq_left (by omega)]
          exact ite_eq_right (by omega)
        rw [zero _ (by omega) (by omega), zero _ (by omega) (by omega)]
  · rw [show siteRep 2 (1 : ZMod 3) = ((2 : ℕ) : ℤ) from rfl, leadY_at (by omega) (by omega)]
    simp [cycChar]

end SkewExistenceAyb
