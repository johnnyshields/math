/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OriginalStop.PrimaryProfiles
import SkewExistenceAyb.Boxes.GridStep
import SkewExistenceAyb.Layers.PositiveExcess

/-!
# The pulse profile of the positive primary

`subsec:pulse-padding` for the positive pulse at total `n + a`: with the `L`-grid before it, the
test `eq:polarized` at `2n + a` is the hypothesis of `lem:positive-excess`, whose completion is
the proper profile `P` of least period `k` off the two classes `n` and `-a` modulo `L`.  These
are one class when `L ∣ H + a`, and are swapped by the skew reflection otherwise; then
`pulse_anchor` sets the one entry of the paper's further normalization, and the values on the
class `-a` remain to be proved.
-/

namespace SkewExistenceAyb.OriginalStop

open Finset Function SkewGluing SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  PowerSeries

/-- **The profile of the positive pulse.**  `k` is the least period of the actual completion.  The
last two conjuncts give `profile` off the simultaneous `L`-pairs: unconditionally when
`L ∣ H + a`, and otherwise from the values on the one class `-a`. -/
theorem primary_pulse_profile {F G : Diagram} {n e a H m Q t D q₀ p l L : ℕ} {W : ℤ → HField}
    [NeZero L] {co : Coequal F G (n + e)} (S : Boxes.Setting co m n Q t D q₀ p l W)
    (Hm : m + H = n) {X Y : ℕ → ℕ → HField} (pre : Boxes.Prepared co m Q p X Y)
    {C : ZMod L → HField} (St : Boxes.Stage (n + e) m n t q₀ l L X Y C)
    (a0 : 0 < a) (a_le : a ≤ e) (grid : Boxes.Grid (n + e) L (n + a) X)
    {u v : ℕ} (uv : u + v = n + a) (Lu : ¬L ∣ u) (Lv : ¬L ∣ v) (fail : X u v ≠ 0) :
    ∃ k : ℕ, ∃ P : ZMod k → HField, 1 < k ∧ k < L ∧ k ∣ L ∧ k ∣ n ∧
      (∀ x, P (-(a : ZMod k) - x) = -P x) ∧
      (∀ s : ZMod k, (∀ x, P (x + s) = P x) → s = 0) ∧
      (∀ s : ℤ, 0 < s + a → s < n → ¬(L : ℤ) ∣ (n : ℤ) - s → ¬(L : ℤ) ∣ s + a →
        tabZ X n a 0 s = P s) ∧
      (L ∣ H + a → ∀ s : ℤ, 0 < s + a → s < n →
        ¬((L : ℤ) ∣ (n : ℤ) - s ∧ (L : ℤ) ∣ s + a) → tabZ X n a 0 s = P s) ∧
      ((∀ s : ℤ, 0 < s + a → s < n → (L : ℤ) ∣ s + a → ¬(L : ℤ) ∣ (n : ℤ) - s →
          tabZ X n a 0 s = P s) →
        ∀ s : ℤ, 0 < s + a → s < n → ¬((L : ℤ) ∣ (n : ℤ) - s ∧ (L : ℤ) ∣ s + a) →
          tabZ X n a 0 s = P s) := by
  have data := S.entry
  have basis := Boxes.basis_of S pre St
  have prof := St.profile
  have eL := basis.strip
  have R := basis.red
  have L0 := NeZero.pos L
  obtain ⟨φ, φ0, φ1, eX, eY⟩ := changed_subst_both pre.1
  have eX' : X = substXY φ (ent co.xM) := funext fun i => funext fun j => eX i j
  have eY' : Y = substXY φ (ent co.turn.xM) := funext fun i => funext fun j => eY i j
  have Xs : ∀ i j, X i j = -X j i := R.skewX
  have Ys : ∀ i j, Y i j = -Y j i := R.skewY
  have X0 : ∀ i, X i 0 = 0 := fun i => by rw [Xs, R.rowX, neg_zero]
  have Y0 : ∀ i, Y i 0 = 0 := fun i => by rw [Ys, R.rowY, neg_zero]
  have nm : n - H = m := by omega
  have Xlow : ∀ i j, i + j < n - H → X i j = 0 := fun i j ij => by
    rw [eX']
    exact substXY_low φ (fun i j h => data.vX i j (by have := data.mN; omega)
      (by have := data.mN; omega) h) i j (by omega)
  have Ylow : ∀ i j, i + j < n → Y i j = 0 := fun i j ij => by
    rw [eY']
    exact substXY_low φ (fun i j h => data.vY i j (by have := data.nN; omega)
      (by have := data.nN; omega) h) i j ij
  have pol : ∀ α ≤ n + e, ∀ β ≤ n + e, ∀ γ ≤ n + e, _ := R.pol
  have Lm : (L : ℤ) ∣ (n : ℤ) - H := by
    rw [show (n : ℤ) - H = m by omega]
    exact Int.natCast_dvd_natCast.2 prof.dvd_m
  -- the older entries vanish at the three sites and at the landings
  have old : ∀ y < H + a, ∀ s : ℤ, tabX X n H y s ≠ 0 → (L : ℤ) ∣ s - H ∧ L ∣ y :=
    fun y hy s ne => old_entry_on_L Lm
      (fun i j x lt => grid i j (by omega) (by omega) lt x) hy ne
  set x : ℤ → HField := tabZ X n a 0 with hx
  set Cl : ℤ → HField := fun i => if 0 < i ∧ i < n then diagList Y n i.toNat else 0 with hCl
  have xtab : ∀ s, tabX X n H (H + a) s = x s := fun s => by
    simp only [hx, tabX, tabZ]
    congr 1
    push_cast
    ring
  have xskew : ∀ s : ℤ, x (n - a - s) = -x s := fun s => by
    simp only [hx, tabZ]
    rw [zent_skew Xs]
    congr 2 <;> push_cast <;> ring
  have Cdiag : ∀ j : ℕ, j ≤ n → Cl j = diagList Y n j := by
    intro j jn
    by_cases c : 0 < j ∧ j < n
    · simp only [hCl]
      rw [ite_eq_left (by omega : (0 : ℤ) < j ∧ (j : ℤ) < n), Int.toNat_natCast]
    · simp only [hCl]
      rw [ite_eq_right (by omega : ¬((0 : ℤ) < j ∧ (j : ℤ) < n)), diagList, ite_eq_left jn]
      rcases (show j = 0 ∨ j = n by omega) with z | z
      · rw [z, R.rowY]
      · rw [z, Nat.sub_self, Y0]
  have Ctab : ∀ s : ℤ, -(e : ℤ) ≤ s → s ≤ n → tabC Y n 0 s = -Cl s := by
    intro s s0 s1
    by_cases c : 0 < s ∧ s < n
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, s = j := ⟨s.toNat, by omega⟩
      rw [Cdiag j (by omega), diagList, ite_eq_left (by omega : j ≤ n)]
      unfold tabC zent
      rw [ite_eq_left (by omega), show ((n : ℤ) - j).toNat = n - j by omega,
        show ((j : ℤ) + ((0 : ℕ) : ℤ)).toNat = j by omega, Ys]
    have z : Cl s = 0 := ite_eq_right c
    rw [z, neg_zero]
    unfold tabC zent
    split_ifs with d
    swap
    · rfl
    rcases (show s = 0 ∨ s = n by omega) with rfl | rfl
    · rw [show (((0 : ℤ) + ((0 : ℕ) : ℤ))).toNat = 0 by simp, Y0]
    · rw [show ((n : ℤ) - n).toNat = 0 by simp, R.rowY]
  have strip : ∃ T : Strip HField L, T.A = n ∧ T.w = e ∧ T.σ = a ∧ T.C = Cl ∧ T.x = x := by
    refine ⟨
      { A := n
        w := e
        σ := a
        C := Cl
        x := x
        B := C
        hA := ?_
        hσ := by omega
        hσw := by omega
        hw := by omega
        C_skew := fun i => ?_
        C_zero := fun i hi => ite_eq_right (by omega)
        x_skew := xskew
        x_zero := fun i hi => ?_
        B_per := prof.least
        B_odd := fun r => by rw [Int.cast_natCast]; exact prof.odd r
        B_blank := fun i i1 i2 => ?_
        C_eq := fun i i0 il off => ?_
        tested := fun i j k i1 i2 j1 j2 k1 k2 s nj nk ni => ?_ },
      rfl, rfl, rfl, rfl, rfl⟩
    · have := prof.three
      omega
    · simp only [hCl]
      by_cases c : 0 < i ∧ i < n
      · rw [ite_eq_left (by omega : (0 : ℤ) < n - i ∧ (n : ℤ) - i < n), ite_eq_left c,
          diagList, diagList, ite_eq_left (by omega : ((n : ℤ) - i).toNat ≤ n),
          ite_eq_left (by omega : i.toNat ≤ n), Ys,
          show n - ((n : ℤ) - i).toNat = i.toNat by omega,
          show ((n : ℤ) - i).toNat = n - i.toNat by omega]
      · rw [ite_eq_right (by omega : ¬((0 : ℤ) < n - i ∧ (n : ℤ) - i < n)), ite_eq_right c,
          neg_zero]
    · simp only [hx, tabZ, zent]
      split_ifs with c
      swap
      · rfl
      rw [show (i + (a : ℤ) + ((0 : ℕ) : ℤ)).toNat = 0 by omega, X0]
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, i = -(j : ℤ) := ⟨(-i).toNat, by omega⟩
      rw [hj, Int.cast_neg, Int.cast_natCast]
      exact prof.blank j (by omega) (by omega)
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat, by omega⟩
      have j0 : 0 < j := by omega
      have jn : j < n := by omega
      rw [Cdiag j jn.le, Int.cast_natCast]
      by_cases c : L ∣ n - j
      swap
      · exact prof.value j j0 jn (Or.inl c)
      have Lj : ¬L ∣ j := fun d => off ⟨Int.natCast_dvd_natCast.2 d, by
        rw [← Nat.cast_sub jn.le]
        exact Int.natCast_dvd_natCast.2 c⟩
      have rho : ¬L ∣ n := fun d => Lj (by
        have := Nat.dvd_sub d c
        rwa [Nat.sub_sub_self jn.le] at this)
      have := Boxes.diag_site basis (I := n - j) (by omega) (by omega) c rho
      rwa [Nat.sub_sub_self jn.le] at this
    · -- the test at `2n + a`: only the grade `H + a` survives
      have site : ∀ z : ℤ, -(e : ℤ) ≤ z → z ≤ n →
          ((z : ZMod L) = ((n : ℤ) : ZMod L) → z + (a : ℤ) < L) →
          (∀ y < H + a, tabX X n H y z = 0) := by
        intro z z0 z1 small y hy
        by_contra ne
        obtain ⟨site, Ly⟩ := old y hy z ne
        have cls : (L : ℤ) ∣ (n : ℤ) - z := by
          have := dvd_sub Lm site
          rwa [show (n : ℤ) - H - (z - H) = n - z by ring] at this
        have lt := small ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 cls)
        have exp : (L : ℤ) ∣ z + y - H := by
          have := dvd_add site (Int.natCast_dvd_natCast.2 Ly)
          rwa [show z - H + (y : ℤ) = z + y - H by ring] at this
        unfold tabX zent at ne
        split_ifs at ne with c
        swap
        · exact ne rfl
        have : z + y - H = 0 := by
          by_contra c1
          have := Int.le_of_dvd (by omega) exp
          omega
        rw [this, Int.toNat_zero, X0] at ne
        exact ne rfl
      have land : ∀ i j k : ℤ, -(e : ℤ) ≤ k → k ≤ n → i + j + k = n - a →
          ((k : ZMod L) = ((n : ℤ) : ZMod L) → k + (a : ℤ) < L) →
          ∀ z : ℕ, 0 < z → z ≤ H + a → tabX X n H (H + a - z) (j + i + z) = 0 := by
        intro i j k k0 k1 s small z z0 zw
        by_contra ne
        obtain ⟨site, Ly⟩ := old _ (by omega) _ ne
        have cls : (L : ℤ) ∣ (n : ℤ) - k := by
          have := dvd_add site (Int.natCast_dvd_natCast.2 Ly)
          rwa [show j + i + (z : ℤ) - H + ((H + a - z : ℕ) : ℤ) = n - k by
            push_cast [zw]; omega] at this
        have lt := small ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 cls)
        have first : (L : ℤ) ∣ (n : ℤ) - (j + i + z) := by
          have := dvd_sub Lm site
          rwa [show (n : ℤ) - H - (j + i + z - H) = n - (j + i + z) by ring] at this
        unfold tabX zent at ne
        split_ifs at ne with c
        swap
        · exact ne rfl
        have : (n : ℤ) - (j + i + z) = 0 := by
          by_contra c1
          have := Int.le_of_dvd (by omega) first
          omega
        rw [this, Int.toNat_zero, R.rowX] at ne
        exact ne rfl
      -- the three cyclic pairs of the graded identity
      have pair : ∀ i j k : ℤ, -(e : ℤ) ≤ j → j ≤ n → -(e : ℤ) ≤ k → k ≤ n → i + j + k = n - a →
          ((j : ZMod L) = ((n : ℤ) : ZMod L) → j + (a : ℤ) < L) →
          ((k : ZMod L) = ((n : ℤ) : ZMod L) → k + (a : ℤ) < L) → -(e : ℤ) ≤ i → i ≤ n →
          ∑ z ∈ range (H + a + 1), tabC Y n z i
              * (tabX X n H (H + a - z) j - tabX X n H (H + a - z) (j + i + z))
            = -(Cl i * (x j + x k)) := by
        intro i j k j0 j1 k0 k1 s sj sk i0 i1
        rw [sum_range_succ', sum_eq_zero, zero_add, Nat.sub_zero, Nat.cast_zero, add_zero, xtab,
          xtab, show j + i = n - a - k by omega, xskew, Ctab i i0 i1]
        · ring
        intro z hz
        have := mem_range.1 hz
        rw [site j j0 j1 sj _ (by omega), land i j k k0 k1 s sk (z + 1) (by omega) (by omega),
          sub_zero, mul_zero]
      have i0 : -(e : ℤ) ≤ i := by omega
      have j0 : -(e : ℤ) ≤ j := by omega
      have k0 : -(e : ℤ) ≤ k := by omega
      have si : (i : ZMod L) = ((n : ℤ) : ZMod L) → i + (a : ℤ) < L :=
        fun h => ni (by simpa using h)
      have sj : (j : ZMod L) = ((n : ℤ) : ZMod L) → j + (a : ℤ) < L :=
        fun h => absurd (by simpa using h) nj
      have sk : (k : ZMod L) = ((n : ℤ) : ZMod L) → k + (a : ℤ) < L :=
        fun h => absurd (by simpa using h) nk
      have id := graded_identity (w := H + a) (e := e) (H := H) (n := n) Xs Ys Xlow Ylow pol
        (i := i) (j := j) (l := k) i0 i2 j0 j2 k0 k2 (by push_cast; omega)
      dsimp only at id
      rw [pair i j k j0 j2 k0 k2 s sj sk i0 i2, pair j k i k0 k2 i0 i2 (by omega) sk si j0 j2,
        pair k i j i0 i2 j0 j2 (by omega) si sj k0 k2] at id
      unfold Layers.Triple
      linear_combination -id
  obtain ⟨T, TA, Tw, Tσ, TC, Tx⟩ := strip
  obtain ⟨xF, Fodd, -, -, period, -, -⟩ := positive_excess cyclicSeparation T
  have nT : ((T.A : ℤ) : ZMod L) = (n : ZMod L) := by rw [TA, Int.cast_natCast]
  have σT : (T.σ : ZMod L) = (a : ZMod L) := by rw [Tσ, Int.cast_natCast]
  have value : ∀ s : ℤ, -(e : ℤ) ≤ s → s < n → ¬(L : ℤ) ∣ (n : ℤ) - s → ¬(L : ℤ) ∣ s + a →
      x s = T.F (s : ZMod L) := by
    intro s s0 s1 h1 h2
    have e1 : (s : ZMod L) ≠ (T.A : ZMod L) := by
      rw [nT, ← Int.cast_natCast (R := ZMod L) n]
      exact fun c => h1 ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 c)
    have e2 : (s : ZMod L) ≠ -(T.σ : ZMod L) := by
      rw [σT]
      intro c
      refine h2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_)
      rw [Int.cast_add, Int.cast_natCast, c, neg_add_cancel]
    have := xF s (by rw [Tw]; exact s0) (by rw [TA]; omega) e1 e2
    rwa [Tx] at this
  have F0 : T.F ≠ 0 := by
    intro c
    have un : ¬(L : ℤ) ∣ (n : ℤ) - ((n : ℤ) - u) := by
      rw [sub_sub_cancel]
      exact fun c => Lu (Int.natCast_dvd_natCast.1 c)
    have ua : ¬(L : ℤ) ∣ (n : ℤ) - u + a := by
      rw [show (n : ℤ) - u + a = v by omega]
      exact fun c => Lv (Int.natCast_dvd_natCast.1 c)
    have u0 : u ≠ 0 := fun z => Lu (z ▸ dvd_zero L)
    have v0 : v ≠ 0 := fun z => Lv (z ▸ dvd_zero L)
    have := value ((n : ℤ) - u) (by omega) (by omega) un ua
    rw [c, Pi.zero_apply] at this
    simp only [hx, tabZ, zent] at this
    rw [ite_eq_left (by omega), show ((n : ℤ) - ((n : ℤ) - u)).toNat = u by omega,
      show ((n : ℤ) - u + a + ((0 : ℕ) : ℤ)).toNat = v by omega] at this
    exact fail this
  obtain ⟨k, k1, kL, kdL, kA, Fper, least, -, -, -, -⟩ := period F0
  have kn : k ∣ n := by
    rw [TA] at kA
    exact_mod_cast kA
  have : NeZero k := ⟨by omega⟩
  -- the completion is read on `ℤ/k`
  set red := ZMod.castHom kdL (ZMod k) with hred
  set P : ZMod k → HField := fun y => T.F (y.val : ZMod L) with hP
  have per : Function.Periodic T.F (k : ZMod L) := Fper
  have FP : ∀ r : ZMod L, T.F r = P (red r) := by
    intro r
    have e1 : (red r).val = r.val % k := by
      conv_lhs => rw [← ZMod.natCast_zmod_val r]
      rw [map_natCast, ZMod.val_natCast]
    have e2 : r = ((r.val % k : ℕ) : ZMod L) + ((r.val / k : ℕ) : ZMod L) * (k : ZMod L) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val r, ← Nat.mod_add_div r.val k]
      push_cast
      ring
    simp only [hP, e1]
    conv_lhs => rw [e2]
    exact per.nat_mul _ _
  have surj : ∀ y : ZMod k, red (y.val : ZMod L) = y := fun y => by
    rw [map_natCast, ZMod.natCast_zmod_val]
  have nk0 : (n : ZMod k) = 0 := (ZMod.natCast_eq_zero_iff n k).2 kn
  have odd : ∀ y, P (-(a : ZMod k) - y) = -P y := by
    intro y
    have h1 := Fodd (y.val : ZMod L)
    rw [FP, FP (y.val : ZMod L), surj] at h1
    have e1 : red ((T.A : ZMod L) - T.σ - (y.val : ZMod L)) = -(a : ZMod k) - y := by
      rw [nT, σT, map_sub, map_sub, map_natCast, map_natCast, surj, nk0, zero_sub]
    rwa [e1] at h1
  have Pleast : ∀ s : ZMod k, (∀ y, P (y + s) = P y) → s = 0 := by
    intro s hs
    have := least s.val fun r => by
      rw [FP, FP r, map_add, map_natCast, ZMod.natCast_zmod_val, hs]
    have z := (ZMod.natCast_eq_zero_iff s.val k).2 this
    rwa [ZMod.natCast_zmod_val] at z
  have prof0 : ∀ s : ℤ, 0 < s + a → s < n → ¬(L : ℤ) ∣ (n : ℤ) - s → ¬(L : ℤ) ∣ s + a →
      tabZ X n a 0 s = P s := by
    intro s s0 s1 h1 h2
    have := value s (by omega) s1 h1 h2
    rw [hx] at this
    rw [this, FP, map_intCast]
  refine ⟨k, P, k1, kL, kdL, kn, odd, Pleast, prof0, fun LH s s0 s1 off => ?_,
    fun cls s s0 s1 off => ?_⟩
  · -- one class: `n ≡ -a`
    have Lna : (L : ℤ) ∣ (n : ℤ) + a := by
      have := dvd_add Lm (Int.natCast_dvd_natCast.2 LH)
      rwa [show (n : ℤ) - H + ((H + a : ℕ) : ℤ) = n + a by push_cast; ring] at this
    have same : (L : ℤ) ∣ (n : ℤ) - s ↔ (L : ℤ) ∣ s + a := by
      constructor
      · intro c
        have := dvd_sub Lna c
        rwa [show (n : ℤ) + a - (n - s) = s + a by ring] at this
      · intro c
        have := dvd_sub Lna c
        rwa [show (n : ℤ) + a - (s + a) = n - s by ring] at this
    exact prof0 s s0 s1 (fun c => off ⟨c, same.1 c⟩) fun c => off ⟨same.2 c, c⟩
  · by_cases h2 : (L : ℤ) ∣ s + a
    · exact cls s s0 s1 h2 fun c => off ⟨c, h2⟩
    by_cases h1 : (L : ℤ) ∣ (n : ℤ) - s
    swap
    · exact prof0 s s0 s1 h1 h2
    -- the other class, by the skew reflection
    have r1 : (L : ℤ) ∣ (n : ℤ) - a - s + a := by
      rwa [show (n : ℤ) - a - s + a = n - s by ring]
    have r2 : ¬(L : ℤ) ∣ (n : ℤ) - ((n : ℤ) - a - s) := by
      rwa [show (n : ℤ) - ((n : ℤ) - a - s) = s + a by ring]
    have val : x ((n : ℤ) - a - s) = P ((((n : ℤ) - a - s : ℤ)) : ZMod k) :=
      cls ((n : ℤ) - a - s) (by omega) (by omega) r1 r2
    rw [xskew s] at val
    have e1 : (((n : ℤ) - a - s : ℤ) : ZMod k) = -(a : ZMod k) - (s : ZMod k) := by
      rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, nk0, zero_sub]
    rw [e1, odd] at val
    exact neg_inj.1 val

/-- A change of variable at the order `r` leaves the entry `(i, j)` of total `m + r` when its two
sources on the first diagonal vanish. -/
theorem substXY_shift_fixed {K : Type*} [Field K] (θ : K) {r m i j : ℕ} {M : ℕ → ℕ → K}
    (low : ∀ a b, a + b < m → M a b = 0) (total : i + j = m + r) (r1 : 1 ≤ r)
    (left : r ≤ i → M (i - r) j = 0) (right : r ≤ j → M i (j - r) = 0) :
    substXY (shift θ r) M i j = M i j := by
  have self := powC_self (constantCoeff_shift θ r) (coeff_one_shift θ r1)
  have zero : ∀ a ≤ i, ∀ b ≤ j, (a ≠ i ∨ b ≠ j) →
      powC (shift θ r) i a * powC (shift θ r) j b * M a b = 0 := by
    intro a ai b bj ne
    by_cases ab : a + b < m
    · rw [low a b ab, mul_zero]
    by_cases ha : i < a + r
    · rw [powC_shift θ r ha]
      split_ifs with e1
      swap
      · rw [zero_mul, zero_mul]
      by_cases hb : j < b + r
      · rw [powC_shift θ r hb, ite_eq_right (by omega), mul_zero, zero_mul]
      · have b0 : b = j - r := by omega
        rw [← e1, b0, right (by omega), mul_zero]
    · have a0 : a = i - r := by omega
      have b0 : b = j := by omega
      rw [a0, b0, left (by omega), mul_zero]
  unfold substXY
  rw [sum_eq_single i, sum_eq_single j, self, self, one_mul, one_mul]
  · intro b hb ne
    have := mem_range.1 hb
    exact zero i le_rfl b (by omega) (Or.inr ne)
  · exact fun c => absurd (mem_range.2 (by omega)) c
  · intro a ha ne
    have := mem_range.1 ha
    refine sum_eq_zero fun b hb => ?_
    have := mem_range.1 hb
    exact zero a (by omega) b (by omega) (Or.inl ne)
  · exact fun c => absurd (mem_range.2 (by omega)) c

/-- **The anchor of the pulse.**  A further common change of variable at the order `H + a` sets
`X'_{m-Q,Q+H+a}` to any value `f`.  It keeps `X` below the pulse total, `Y` below `n + H + a`, and
the pulse slice off the classes `n` and `-a` modulo `p`.  For `f ≠ 0` the new tables are not
`Prepared`, which puts `0` at this entry. -/
theorem pulse_anchor {F G : Diagram} {n e a H m Q p : ℕ} {co : Coequal F G (n + e)}
    (Hm : m + H = n) (H_pos : 0 < H) {X Y : ℕ → ℕ → HField}
    (pre : Layers.Changed (ent co.xM) (ent co.turn.xM) X Y)
    (rawX : ∀ i j, i + j < m → X i j = 0) (rawY : ∀ i j, i + j < n → Y i j = 0)
    (p_m : p ∣ m) (p_Q : p ∣ Q) (Q_pos : 0 < Q) (Qm : Q ≤ m)
    (col_supp : ∀ u, X (m - u) u ≠ 0 → p ∣ u) (col_lead : X (m - Q) Q ≠ 0)
    (off : ¬p ∣ H + a) (f : HField) :
    ∃ X' Y' : ℕ → ℕ → HField, Layers.Changed (ent co.xM) (ent co.turn.xM) X' Y' ∧
      X' (m - Q) (Q + (H + a)) = f ∧
      (∀ i j, i + j < n + a → X' i j = X i j) ∧
      (∀ i j, i + j < n + (H + a) → Y' i j = Y i j) ∧
      (∀ s : ℤ, 0 < s + a → s < n → ¬(p : ℤ) ∣ (n : ℤ) - s → ¬(p : ℤ) ∣ s + a →
        tabZ X' n a 0 s = tabZ X n a 0 s) := by
  set r := H + a with hr
  have r1 : 1 ≤ r := by omega
  set θ : HField := (f - X (m - Q) (Q + r)) / ((Q : HField) * X (m - Q) Q) with hθ
  have s0 := constantCoeff_shift θ r
  have s1 := coeff_one_shift θ r1
  have agree : ∀ k ≤ r, coeff k (shift θ r) = coeff k (PowerSeries.X : PowerSeries HField) := by
    intro k hk
    rw [coeff_shift, coeff_X, ite_eq_right (show k ≠ r + 1 by omega), add_zero]
  have below : ∀ (M : ℕ → ℕ → HField) (c : ℕ), (∀ i j, i + j < c → M i j = 0) →
      ∀ i j, i + j < c + r → substXY (shift θ r) M i j = M i j := by
    intro M c low i j lt
    rw [substXY_congr s0 constantCoeff_X (k := r - 1) (fun k hk => agree k (by omega)) low
      (by omega), Layers.substXY_X]
  refine ⟨_, _, Layers.Changed.step θ r r1 pre, ?_, fun i j lt => below X m rawX i j (by omega),
    fun i j lt => below Y n rawY i j lt, fun s s0' s1' h1 h2 => ?_⟩
  · have fresh := substXY_fresh (ψ := PowerSeries.X) s0 constantCoeff_X s1
      (coeff_one_X (R := HField)) r1 (δ := θ) agree (by
        rw [coeff_shift, coeff_X, ite_eq_right (show r + 1 ≠ 1 by omega), zero_add,
          ite_eq_left rfl, zero_add]) (M := X) (m := m) (Q := Q) Qm rawX (fun le => by
        by_contra ne
        have := col_supp (Q + r) (by rwa [show m - (Q + r) = m - Q - r by omega])
        exact off ((Nat.dvd_add_right p_Q).1 this))
    rw [Layers.substXY_X] at fresh
    have Q0 : (Q : HField) ≠ 0 := Nat.cast_ne_zero.2 Q_pos.ne'
    rw [mul_assoc, hθ, div_mul_cancel₀ _ (mul_ne_zero Q0 col_lead)] at fresh
    linear_combination fresh
  · unfold tabZ zent
    split_ifs with c
    swap
    · rfl
    obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = n - s := ⟨((n : ℤ) - s).toNat, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = s + a := ⟨(s + a).toNat, by omega⟩
    rw [show ((n : ℤ) - s).toNat = i by omega,
      show (s + (a : ℤ) + ((0 : ℕ) : ℤ)).toNat = j by omega]
    have total : i + j = m + r := by omega
    refine substXY_shift_fixed θ rawX total r1 (fun ri => ?_) (fun rj => ?_)
    · by_contra ne
      have := col_supp j (by rwa [show m - j = i - r by omega])
      exact h2 (hj ▸ Int.natCast_dvd_natCast.2 this)
    · by_contra ne
      have h3 := Int.natCast_dvd_natCast.2 (col_supp (j - r) (by rwa [show m - (j - r) = i by omega]))
      have h4 := dvd_sub (Int.natCast_dvd_natCast.2 p_m) h3
      rw [show (m : ℤ) - ((j - r : ℕ) : ℤ) = n - s by omega] at h4
      exact h1 h4

/-- **`eq:original-stop` from the pulse at `L ∣ H + a`.**  The trial divisor is the least period
`k` of the actual pulse profile. -/
theorem original_stop_of_pulse {F G : Diagram} {n e a H m Q t D q₀ p l L : ℕ} {W : ℤ → HField}
    [NeZero L] {co : Coequal F G (n + e)} (S : Boxes.Setting co m n Q t D q₀ p l W)
    (Hm : m + H = n) {X Y : ℕ → ℕ → HField} (pre : Boxes.Prepared co m Q p X Y)
    {C : ZMod L → HField} (St : Boxes.Stage (n + e) m n t q₀ l L X Y C)
    (a0 : 0 < a) (a_le : a ≤ e) (grid : Boxes.Grid (n + e) L (n + a) X)
    {u v : ℕ} (uv : u + v = n + a) (Lu : ¬L ∣ u) (Lv : ¬L ∣ v) (fail : X u v ≠ 0)
    (LH : L ∣ H + a) :
    ∃ k : ℕ, 1 < k ∧ k ∣ L ∧ k ∣ n ∧ ∀ [NeZero k], e < a + k → k ≤ e →
      (∀ u v, Y u v ≠ 0 → u + v ≤ n + e → k ∣ u ∧ k ∣ v) →
    ∃ ℓ kk : ℕ, L = k * ℓ ∧ p = k * (ℓ * kk) ∧
      ∃ φ : PowerSeries HField, ∃ B K U₀ j₀ J E ℓ' h' : ℕ, ∃ c' : ZMod ℓ' → HField, ∃ ψ : PowerSeries HField,
      constantCoeff φ = 0 ∧ coeff 1 φ = 1 ∧ (∀ i j, X i j = substXY φ (ent co.xM) i j) ∧
      (∀ i j, Y i j = substXY φ (ent co.turn.xM) i j) ∧
      countedDivisor (substXY φ (ent co.turn.xM)) n e B (e + 1) = K ∧ U₀ ≤ e ∧ K ∣ U₀ ∧
      U₀ < J ∧ J ≤ U₀ + K ∧ E = countedDivisor (substXY φ (ent co.turn.xM)) n e B J ∧
      k ∣ E ∧ E ∣ K ∧ E ∣ J ∧ E * ℓ' = k * ℓ ∧ H = E * h' ∧
      constantCoeff ψ = 0 ∧ coeff 1 ψ = 1 ∧
      (∀ u v, u + v ≤ n + a → substXY ψ (ent co.xM) u v = substXY φ (ent co.xM) u v) ∧
      (∀ u v, u + v ≤ n + (H + a) →
        substXY ψ (ent co.turn.xM) u v = substXY φ (ent co.turn.xM) u v) ∧
      StopData (substXY ψ (ent co.xM)) (substXY ψ (ent co.turn.xM)) n e a H Q (J - 1) E ℓ' kk h'
        j₀ c' ∧
      (∀ r < J, ∀ u v, substXY φ (ent co.turn.xM) u v ≠ 0 → u + v ≤ n + r → E ∣ u ∧ E ∣ v) ∧
      (∀ v < E, ∀ y : ℤ, ¬((E : ℤ) ∣ y ∧ (E : ℤ) ∣ y + a + v) → -(e : ℤ) ≤ y →
        y + E + a + v ≤ n + e → y ≠ n → y + E ≠ n → y + a + v ≠ 0 → y + E + a + v ≠ 0 →
        tabZ (substXY ψ (ent co.xM)) n a v (y + E) = tabZ (substXY ψ (ent co.xM)) n a v y) := by
  obtain ⟨k, P, k1, -, kL, kn, odd, least, -, full, -⟩ :=
    primary_pulse_profile S Hm pre St a0 a_le grid uv Lu Lv fail
  refine ⟨k, k1, kL, kn, fun e_lt d_le visible => ?_⟩
  have H_pos : 0 < H := by have := S.lt; omega
  exact original_stop_of_stage S.pair S.entry S.leading Hm pre St H_pos a_le e_lt grid P odd
    least (full LH) visible d_le

end SkewExistenceAyb.OriginalStop
