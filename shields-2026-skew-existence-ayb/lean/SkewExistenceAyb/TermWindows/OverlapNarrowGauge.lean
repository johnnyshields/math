/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TermWindows.OverlapSupport

/-! # A short gauge in a later regular test -/

namespace SkewExistenceAyb.TermWindows

open Finset SkewExistenceAyb SkewExistenceAyb.Terminal SkewExistenceAyb.Layers

variable {K : Type*} [Field K]
variable {X Y : ℕ → ℕ → K} {n e H δ d t w s : ℕ} {f : ZMod d → K}

-- TODO-COPIED: lean/SkewExistenceAyb/Cases/SameLifts.lean (the first coefficient of a shift
-- power is private there, and is needed for the full physical row).
private theorem shift_first (θ : K) (w0 : 0 < w) (a : ℕ) :
    powC (shift θ w) (a + w) a = (a : K) * θ := by
  have c0 : ∀ a : ℕ, PowerSeries.coeff 0
      ((1 + PowerSeries.C θ * PowerSeries.X ^ w) ^ a : PowerSeries K) = 1 := fun a => by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, map_add, map_one, map_mul,
      map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), mul_zero, add_zero, one_pow]
  have cw : ∀ a : ℕ, PowerSeries.coeff w
      ((1 + PowerSeries.C θ * PowerSeries.X ^ w) ^ a : PowerSeries K) = a * θ := by
    intro a
    induction a with
    | zero => rw [pow_zero, PowerSeries.coeff_one, ite_eq_right (by omega), Nat.cast_zero, zero_mul]
    | succ a ih =>
      rw [pow_succ, mul_add, mul_one, map_add, ih, mul_left_comm, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self, c0, mul_one, Nat.cast_succ]
      ring
  rw [powC, shift_eq, mul_pow, add_comm a w, PowerSeries.coeff_X_pow_mul',
    ite_eq_left (by omega), Nat.add_sub_cancel]
  exact cw a

/-- Exact row `t+w` after a common short shift. The entire second-coordinate substitution is
retained; its older terms need not vanish. Only the actual lag rows below `t` are assumed zero. -/
theorem narrow_shift_row (θ : K) (w0 : 0 < w) (below : ∀ a < t, ∀ b, Y a b = 0) (q : ℕ) :
    substXY (shift θ w) Y (t + w) q =
      ∑ b ∈ range (q + 1), powC (shift θ w) q b *
        (Y (t + w) b + ((t : K) * θ) * Y t b) := by
  unfold substXY
  have term : ∀ a ∈ range (t + w + 1),
      (∑ b ∈ range (q + 1), powC (shift θ w) (t + w) a * powC (shift θ w) q b * Y a b) =
      (if a = t + w then (∑ b ∈ range (q + 1), powC (shift θ w) q b * Y (t + w) b) else 0) +
      (if a = t then (∑ b ∈ range (q + 1), (t : K) * θ * powC (shift θ w) q b * Y t b) else 0) := by
    intro a ha
    rw [mem_range] at ha
    by_cases ax : a = t + w
    · subst a
      simp [powC_shift θ w (show t + w < t + w + w by omega), w0.ne']
    by_cases ae : a = t
    · subst a
      rw [ite_eq_right ax, ite_eq_left rfl, zero_add, shift_first θ w0]
    rw [ite_eq_right ax, ite_eq_right ae, add_zero]
    apply sum_eq_zero
    intro b _
    by_cases lt : a < t
    · rw [below a lt b, mul_zero]
    · rw [powC_shift θ w (by omega), ite_eq_right (by omega), zero_mul, zero_mul]
  rw [sum_congr rfl term, sum_add_distrib]
  have one : (∑ a ∈ range (t + w + 1),
      if a = t + w then (∑ b ∈ range (q + 1), powC (shift θ w) q b * Y (t + w) b) else 0)
      = ∑ b ∈ range (q + 1), powC (shift θ w) q b * Y (t + w) b := by
    rw [sum_eq_single (t + w)]
    · simp
    · intro a _ ne
      rw [ite_eq_right ne]
    · intro h
      exact False.elim (h (mem_range.2 (by omega)))
  have two : (∑ a ∈ range (t + w + 1),
      if a = t then (∑ b ∈ range (q + 1), (t : K) * θ * powC (shift θ w) q b * Y t b) else 0)
      = ∑ b ∈ range (q + 1), (t : K) * θ * powC (shift θ w) q b * Y t b := by
    rw [sum_eq_single t]
    · simp
    · intro a _ ne
      rw [ite_eq_right ne]
    · intro h
      exact False.elim (h (mem_range.2 (by omega)))
  rw [one, two, ← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  ring

/-- One leg of the genuine fitted polarized comparison, retaining every older layer. -/
def narrowLeg (X Y : ℕ → ℕ → K) (n H δ s : ℕ) (i j k : ℤ) : K :=
  (∑ u ∈ range (s + 1), tabC Y n u i *
    (tabX X n δ (s - u) j + tabX X n δ (s - u) k)) +
  ∑ y ∈ range (H - δ), tabX X n H y i *
    (tabC Y n (H - δ + s - y) j + tabC Y n (H - δ + s - y) k)

/-- All terms of the physical regular equation except the current `i`-leg coefficient. -/
def narrowResidual (X Y : ℕ → ℕ → K) (n H δ s : ℕ) (i j k : ℤ) : K :=
  ((∑ u ∈ range s, tabC Y n u i *
    (tabX X n δ (s - u) j + tabX X n δ (s - u) k)) +
  ∑ y ∈ range (H - δ), tabX X n H y i *
    (tabC Y n (H - δ + s - y) j + tabC Y n (H - δ + s - y) k)) +
    narrowLeg X Y n H δ s j k i + narrowLeg X Y n H δ s k i j

private theorem tabC_difference (Y₁ Y₂ : ℕ → ℕ → K) (n s : ℕ) (i : ℤ) :
    tabC (fun a b => Y₁ a b - Y₂ a b) n s i = tabC Y₁ n s i - tabC Y₂ n s i := by
  unfold tabC zent
  split_ifs <;> simp

private theorem tabX_difference (X₁ X₂ : ℕ → ℕ → K) (n H y : ℕ) (i : ℤ) :
    tabX (fun a b => X₁ a b - X₂ a b) n H y i = tabX X₁ n H y i - tabX X₂ n H y i := by
  unfold tabX zent
  split_ifs <;> simp

/-- Exact decomposition of the changed earlier terms: changes in the older table, in the
current table, and their mixed product are all retained. -/
theorem narrowResidual_difference (X₀ X₁ Y₀ Y₁ : ℕ → ℕ → K)
    (n H δ s : ℕ) (i j k : ℤ) :
    narrowResidual X₁ Y₁ n H δ s i j k - narrowResidual X₀ Y₀ n H δ s i j k =
      narrowResidual (fun a b => X₁ a b - X₀ a b) Y₀ n H δ s i j k +
      narrowResidual X₀ (fun a b => Y₁ a b - Y₀ a b) n H δ s i j k +
      narrowResidual (fun a b => X₁ a b - X₀ a b)
        (fun a b => Y₁ a b - Y₀ a b) n H δ s i j k := by
  simp only [narrowResidual, narrowLeg, tabC_difference, tabX_difference,
    sub_add_sub_comm, sub_mul, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  ring

/-- The exact fitted equation at the later regular test, with its physical row coefficient
isolated. `narrowResidual` includes all earlier-layer terms and both remaining legs. -/
theorem Band.narrow_physical_balance (B : Band X Y n e H δ d t f)
    {i : ℕ} {j k : ℤ} (iN : i ≤ n) (row : i + s = t + w)
    (j0 : -(e : ℤ) ≤ j) (jN : j ≤ n) (k0 : -(e : ℤ) ≤ k) (kN : k ≤ n)
    (sum : (i : ℤ) + j + k = n + δ - s) :
    Y (t + w) (n - i) * (tabX X n δ 0 j + tabX X n δ 0 k) =
      narrowResidual X Y n H δ s i j k := by
  have P := projected_full (s := s) (δ := δ) (H := H) (e := e) (n := n)
    B.X_skew B.Y_skew B.δ_le B.X_low B.Y_low B.pol
    (i := (i : ℤ)) (j := j) (l := k) (by omega) (by omega) j0 jN k0 kN sum
  have value : tabC Y n s i = -Y (t + w) (n - i) := by
    unfold tabC zent
    rw [ite_eq_left (by omega)]
    have h1 : ((n : ℤ) - i).toNat = n - i := by omega
    have h2 : ((i : ℤ) + s).toNat = t + w := by omega
    rw [h1, h2, B.Y_skew]
  simp only [cyc] at P
  rw [sum_range_succ, Nat.sub_self, value] at P
  unfold narrowResidual narrowLeg
  linear_combination -P

/-- After a common shift, the full equation pairs the exact new physical row with the
change in the pulse multiplier and the change of the complete residual. In particular all
shifted earlier-layer coefficients remain in `narrowResidual` on the right. -/
theorem Cycle.narrow_shift_balance
    {p L : ℕ} {F : ZMod L → K}
    (S : Cycle X Y n e H δ d t p L f F)
    (θ : K) (w0 : 0 < w) (above : H < w + δ)
    {i : ℕ} {j k : ℤ} (iN : i ≤ n) (row : i + s = t + w)
    (j0 : -(e : ℤ) ≤ j) (jN : j ≤ n) (k0 : -(e : ℤ) ≤ k) (kN : k ≤ n)
    (sum : (i : ℤ) + j + k = n + δ - s) :
    ((∑ b ∈ range (n - i + 1), powC (shift θ w) (n - i) b *
        (Y (t + w) b + ((t : K) * θ) * Y t b)) - Y (t + w) (n - i)) *
      (tabX (substXY (shift θ w) X) n δ 0 j + tabX (substXY (shift θ w) X) n δ 0 k)
    + Y (t + w) (n - i) *
      ((tabX (substXY (shift θ w) X) n δ 0 j + tabX (substXY (shift θ w) X) n δ 0 k) -
        (tabX X n δ 0 j + tabX X n δ 0 k)) =
    narrowResidual (substXY (shift θ w) X) (substXY (shift θ w) Y) n H δ s i j k -
      narrowResidual X Y n H δ s i j k := by
  have old := S.band.narrow_physical_balance iN row j0 jN k0 kN sum
  have new := (S.band.subst_above θ above w0).narrow_physical_balance iN row j0 jN k0 kN sum
  rw [narrow_shift_row θ w0 S.below] at new
  linear_combination new - old

/-- Before the current grade, every entry of the short row is zero by the actual earlier
band support; no persistence of the current entry is assumed. -/
theorem Band.narrow_earlier_row_zero (B : Band X Y n e H δ d t f)
    {i b : ℕ} (w0 : 0 < w) (wd : w < d) (it : i + s = t + w)
    (sn : s < t) (rowFit : t + w ≤ n) (iN : i ≤ n) (bq : b < n - i)
    (ih : ∀ u < s, BandAt Y n d t u) :
    Y (t + w) b = 0 := by
  by_contra nz
  have high : n ≤ t + w + b := by
    by_contra h
    exact nz (B.Y_low _ _ (by omega))
  let u := t + w + b - n
  have us : u < s := by omega
  have ut : u ≤ t := by omega
  have value : tabC Y n u (n - (t + w) : ℕ) = Y (t + w) b := by
    unfold tabC zent
    rw [ite_eq_left (by omega)]
    congr 1 <;> omega
  have nz' : tabC Y n u (n - (t + w) : ℕ) ≠ 0 := by rw [value]; exact nz
  have grid := ((ih u us).1 ut _ nz').1
  have dn : (d : ℤ) ∣ n := Int.natCast_dvd_natCast.2 B.d_n
  have dt : (d : ℤ) ∣ t := Int.natCast_dvd_natCast.2 B.d_t
  have castEq : (((n - (t + w) : ℕ) : ℤ)) = (n : ℤ) - (t + w) := by omega
  rw [castEq] at grid
  have dw : (d : ℤ) ∣ w := by
    have h := (dn.sub grid).sub dt
    convert h using 1
    omega
  have le := Int.le_of_dvd (by omega : (0 : ℤ) < w) dw
  omega

/-- In the same earlier-band range, the lag row can be nonzero only at physical columns on
`d`; this applies to every coefficient in the convolution read at `n-i`. -/
theorem Band.narrow_lag_offgrid_zero (B : Band X Y n e H δ d t f)
    {i b : ℕ} (w0 : 0 < w) (i0 : 0 < i) (iN : i ≤ n) (tN : t ≤ n)
    (it : i + s = t + w) (bq : b ≤ n - i)
    (ih : ∀ u < s, BandAt Y n d t u) (off : ¬d ∣ b) :
    Y t b = 0 := by
  by_contra nz
  have high : n ≤ t + b := by
    by_contra h
    exact nz (B.Y_low _ _ (by omega))
  let u := t + b - n
  have us : u < s := by omega
  have ut : u ≤ t := by omega
  have value : tabC Y n u (n - t : ℕ) = Y t b := by
    unfold tabC zent
    rw [ite_eq_left (by omega)]
    congr 1 <;> omega
  have nz' : tabC Y n u (n - t : ℕ) ≠ 0 := by rw [value]; exact nz
  have grid := ((ih u us).1 ut _ nz').2
  have eq : (((n - t : ℕ) : ℤ) + u) = b := by omega
  rw [eq] at grid
  exact off (Int.natCast_dvd_natCast.1 grid)

/-- The exact lag convolution has support only on actual grid columns. -/
theorem Band.narrow_lag_grid_sum (B : Band X Y n e H δ d t f)
    {i : ℕ} (θ : K) (w0 : 0 < w) (i0 : 0 < i) (iN : i ≤ n) (tN : t ≤ n)
    (it : i + s = t + w) (ih : ∀ u < s, BandAt Y n d t u) :
    (∑ b ∈ range (n - i + 1), powC (shift θ w) (n - i) b * Y t b) =
      ∑ b ∈ (range (n - i + 1)).filter (fun b => d ∣ b),
        powC (shift θ w) (n - i) b * Y t b := by
  rw [sum_filter]
  refine sum_congr rfl fun b hb => ?_
  by_cases db : d ∣ b
  · simp [db]
  · rw [ite_eq_right db, B.narrow_lag_offgrid_zero w0 i0 iN tN it (by
      have := mem_range.1 hb
      omega) ih db, mul_zero]

/-- In the regular window the unshifted partner `n-i` is off-grid. Consequently the lag-row
convolution actually starts at least `w` columns earlier. -/
theorem Band.narrow_lag_grid_cutoff (B : Band X Y n e H δ d t f)
    {i : ℕ} (θ : K) (i0 : 0 < i) (id : i < d) (iN : i ≤ n) :
    (∑ b ∈ (range (n - i + 1)).filter (fun b => d ∣ b),
        powC (shift θ w) (n - i) b * Y t b) =
      ∑ b ∈ (range (n - i + 1)).filter (fun b => d ∣ b ∧ b + w ≤ n - i),
        powC (shift θ w) (n - i) b * Y t b := by
  have qoff : ¬d ∣ n - i := by
    intro h
    have hi := Nat.dvd_sub B.d_n h
    rw [show n - (n - i) = i by omega] at hi
    have le := Nat.le_of_dvd i0 hi
    omega
  rw [sum_filter, sum_filter]
  refine sum_congr rfl fun b hb => ?_
  have bq : b ≤ n - i := by have := mem_range.1 hb; omega
  by_cases db : d ∣ b
  swap
  · simp [db]
  by_cases bw : b + w ≤ n - i
  · simp [db, bw]
  · have ne : n - i ≠ b := fun h => qoff (h ▸ db)
    have zero : powC (shift θ w) (n - i) b = 0 := by
      rw [powC_shift θ w (by omega), ite_eq_right ne]
    simp [db, bw, zero]

/-- The old short row contributes only its actual current coefficient to the transformed row;
all its earlier coefficients are killed by the earlier band support. -/
theorem Band.narrow_old_row_fixed (B : Band X Y n e H δ d t f)
    {i : ℕ} (θ : K) (w0 : 0 < w) (wd : w < d) (it : i + s = t + w)
    (sn : s < t) (rowFit : t + w ≤ n) (iN : i ≤ n)
    (ih : ∀ u < s, BandAt Y n d t u) :
    (∑ b ∈ range (n - i + 1), powC (shift θ w) (n - i) b * Y (t + w) b) =
      Y (t + w) (n - i) := by
  rw [sum_eq_single (n - i)]
  · rw [powC_shift θ w (by omega), ite_eq_left rfl, one_mul]
  · intro b hb ne
    rw [mem_range] at hb
    rw [B.narrow_earlier_row_zero w0 wd it sn rowFit iN (by omega) ih, mul_zero]
  · intro h
    exact False.elim (h (mem_range.2 (by omega)))

/-- The older `H`-indexed layers at costs below the shift are unchanged. -/
theorem Band.narrow_old_layer_unchanged (B : Band X Y n e H δ d t f)
    (θ : K) (w0 : 0 < w) {y : ℕ} (yw : y < w) (x : ℤ) :
    tabX (substXY (shift θ w) X) n H y x = tabX X n H y x :=
  tabX_subst B θ w0 yw x

/-- In the `δ`-indexed convention the same cutoff is `R+r<w`. -/
theorem Band.narrow_private_layer_unchanged (B : Band X Y n e H δ d t f)
    (θ : K) (w0 : 0 < w) {r : ℕ} (cut : (H - δ) + r < w) (x : ℤ) :
    tabX (substXY (shift θ w) X) n δ r x = tabX X n δ r x := by
  have conv : ∀ M : ℕ → ℕ → K,
      tabX M n δ r x = tabX M n H ((H - δ) + r) x := fun M => by
    unfold tabX
    congr 1
    have := B.δ_le
    omega
  rw [conv, B.narrow_old_layer_unchanged θ w0 cut, ← conv]

/-- The first `δ`-indexed layer that can move is `r=w-R`; its two leading-carrier sources are
the genuine coefficients, not a prescribed compensator. -/
theorem Band.narrow_first_private_update (B : Band X Y n e H δ d t f)
    (θ : K) (w0 : 0 < w) (above : H < w + δ)
    {x : ℕ} (xH : H ≤ x) (fit : x + w ≤ n) :
    tabX (substXY (shift θ w) X) n δ (w - (H - δ)) x =
      tabX X n δ (w - (H - δ)) x +
        θ * (((n - x - w : ℕ) : K) * X (n - x - w) (x + w - H) +
          ((x - H : ℕ) : K) * X (n - x) (x - H)) := by
  have conv : ∀ M : ℕ → ℕ → K,
      tabX M n δ (w - (H - δ)) x = tabX M n H w x := fun M => by
    unfold tabX
    congr 1
    have := B.δ_le
    omega
  rw [conv, conv, current_B B θ w0 xH fit]

/-- The same-cost pulse is unchanged by a shift above `R`. -/
theorem Band.narrow_pulse_unchanged (B : Band X Y n e H δ d t f)
    (θ : K) (w0 : 0 < w) (above : H < w + δ) (x : ℤ) :
    tabX (substXY (shift θ w) X) n δ 0 x = tabX X n δ 0 x := by
  have conv : ∀ M : ℕ → ℕ → K, tabX M n δ 0 x = tabX M n H (H - δ) x := fun M => by
    unfold tabX
    congr 1
    have := B.δ_le
    omega
  rw [conv, tabX_subst B θ w0 (by have := B.δ_le; omega), ← conv]

/-- The uncancelled row correction consists of the transformed old row and the transformed
lag row. Its coefficient in the fitted equation is the actual pulse at both private legs. -/
theorem Cycle.narrow_actual_pulse_balance
    {p L : ℕ} {F : ZMod L → K}
    (S : Cycle X Y n e H δ d t p L f F)
    (θ : K) (w0 : 0 < w) (above : H < w + δ)
    {i : ℕ} {j k : ℤ} (iN : i ≤ n) (row : i + s = t + w)
    (j0 : 0 ≤ j) (jN : j ≤ n) (k0 : 0 ≤ k) (kN : k ≤ n)
    (dj : ¬(d : ℤ) ∣ j) (dk : ¬(d : ℤ) ∣ k)
    (sum : (i : ℤ) + j + k = n + δ - s) :
    ((∑ b ∈ range (n - i + 1), powC (shift θ w) (n - i) b * Y (t + w) b)
      - Y (t + w) (n - i) +
      ((t : K) * θ) * (∑ b ∈ range (n - i + 1), powC (shift θ w) (n - i) b * Y t b)) *
        (f j + f k) =
    narrowResidual (substXY (shift θ w) X) (substXY (shift θ w) Y) n H δ s i j k -
      narrowResidual X Y n H δ s i j k := by
  have h := S.narrow_shift_balance θ w0 above iN row (by omega) jN (by omega) kN sum
  rw [S.band.narrow_pulse_unchanged θ w0 above, S.band.narrow_pulse_unchanged θ w0 above,
    sub_self, mul_zero, add_zero, S.band.actual j j0 jN dj, S.band.actual k k0 kN dk] at h
  have conv : (∑ b ∈ range (n - i + 1), powC (shift θ w) (n - i) b *
      (Y (t + w) b + ((t : K) * θ) * Y t b)) =
      (∑ b ∈ range (n - i + 1), powC (shift θ w) (n - i) b * Y (t + w) b) +
      ((t : K) * θ) * (∑ b ∈ range (n - i + 1), powC (shift θ w) (n - i) b * Y t b) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro b _
    ring
  rw [conv] at h
  linear_combination h

/-- The exact physical row read by the later test, reduced using earlier bands: the only
fresh contribution is the grid-supported transform of the actual lag row. -/
theorem Cycle.narrow_row_grid_correction
    {p L : ℕ} {F : ZMod L → K}
    (S : Cycle X Y n e H δ d t p L f F)
    (θ : K) (w0 : 0 < w) (wd : w < d)
    {i : ℕ} (i0 : 0 < i) (iN : i ≤ n) (tN : t ≤ n)
    (row : i + s = t + w) (sn : s < t) (rowFit : t + w ≤ n)
    (ih : ∀ u < s, BandAt Y n d t u) :
    substXY (shift θ w) Y (t + w) (n - i) =
      Y (t + w) (n - i) + ((t : K) * θ) *
        (∑ b ∈ (range (n - i + 1)).filter (fun b => d ∣ b),
          powC (shift θ w) (n - i) b * Y t b) := by
  rw [narrow_shift_row θ w0 S.below]
  have conv : (∑ b ∈ range (n - i + 1), powC (shift θ w) (n - i) b *
      (Y (t + w) b + ((t : K) * θ) * Y t b)) =
      (∑ b ∈ range (n - i + 1), powC (shift θ w) (n - i) b * Y (t + w) b) +
      ((t : K) * θ) * (∑ b ∈ range (n - i + 1), powC (shift θ w) (n - i) b * Y t b) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro b _
    ring
  rw [conv, S.band.narrow_old_row_fixed θ w0 wd row sn rowFit iN ih,
    S.band.narrow_lag_grid_sum θ w0 i0 iN tN row ih]

/-- The exact physical post-test condition after the shift; it does not require either side
of the cancellation to vanish separately. -/
theorem Cycle.narrow_post_iff_compensation
    {p L : ℕ} {F : ZMod L → K}
    (S : Cycle X Y n e H δ d t p L f F)
    (θ : K) (w0 : 0 < w) (wd : w < d)
    {i : ℕ} (i0 : 0 < i) (iN : i ≤ n) (tN : t ≤ n)
    (row : i + s = t + w) (sn : s < t) (rowFit : t + w ≤ n)
    (ih : ∀ u < s, BandAt Y n d t u) :
    substXY (shift θ w) Y (t + w) (n - i) = 0 ↔
      Y (t + w) (n - i) = -(((t : K) * θ) *
        (∑ b ∈ (range (n - i + 1)).filter (fun b => d ∣ b),
          powC (shift θ w) (n - i) b * Y t b)) := by
  rw [S.narrow_row_grid_correction θ w0 wd i0 iN tN row sn rowFit ih,
    add_eq_zero_iff_eq_neg]

/-- With the genuine earlier bands, the short-row self-correction vanishes. The remaining
uncancelled term is the transformed lag row times the actual pulse. -/
theorem Cycle.narrow_reduced_pulse_balance
    {p L : ℕ} {F : ZMod L → K}
    (S : Cycle X Y n e H δ d t p L f F)
    (θ : K) (w0 : 0 < w) (wd : w < d) (above : H < w + δ)
    {i : ℕ} {j k : ℤ} (iN : i ≤ n) (row : i + s = t + w) (sn : s < t)
    (rowFit : t + w ≤ n) (ih : ∀ u < s, BandAt Y n d t u)
    (j0 : 0 ≤ j) (jN : j ≤ n) (k0 : 0 ≤ k) (kN : k ≤ n)
    (dj : ¬(d : ℤ) ∣ j) (dk : ¬(d : ℤ) ∣ k)
    (sum : (i : ℤ) + j + k = n + δ - s) :
    (((t : K) * θ) * (∑ b ∈ range (n - i + 1),
        powC (shift θ w) (n - i) b * Y t b)) * (f j + f k) =
    narrowResidual (substXY (shift θ w) X) (substXY (shift θ w) Y) n H δ s i j k -
      narrowResidual X Y n H δ s i j k := by
  have h := S.narrow_actual_pulse_balance θ w0 above iN row j0 jN k0 kN dj dk sum
  rw [S.band.narrow_old_row_fixed θ w0 wd row sn rowFit iN ih, sub_self, zero_add] at h
  exact h

/-- The exact residual, split by which earlier table changed. No cancellation of these three
terms is assumed. -/
theorem Cycle.narrow_three_term_residual
    {p L : ℕ} {F : ZMod L → K}
    (S : Cycle X Y n e H δ d t p L f F)
    (θ : K) (w0 : 0 < w) (wd : w < d) (above : H < w + δ)
    {i : ℕ} {j k : ℤ} (i0 : 0 < i) (id : i < d) (iN : i ≤ n) (tN : t ≤ n)
    (row : i + s = t + w) (sn : s < t) (rowFit : t + w ≤ n)
    (ih : ∀ u < s, BandAt Y n d t u)
    (j0 : 0 ≤ j) (jN : j ≤ n) (k0 : 0 ≤ k) (kN : k ≤ n)
    (dj : ¬(d : ℤ) ∣ j) (dk : ¬(d : ℤ) ∣ k)
    (sum : (i : ℤ) + j + k = n + δ - s) :
    (((t : K) * θ) * (∑ b ∈ (range (n - i + 1)).filter (fun b => d ∣ b ∧ b + w ≤ n - i),
        powC (shift θ w) (n - i) b * Y t b)) * (f j + f k) =
      narrowResidual (fun a b => substXY (shift θ w) X a b - X a b) Y n H δ s i j k +
      narrowResidual X (fun a b => substXY (shift θ w) Y a b - Y a b) n H δ s i j k +
      narrowResidual (fun a b => substXY (shift θ w) X a b - X a b)
        (fun a b => substXY (shift θ w) Y a b - Y a b) n H δ s i j k := by
  have h := S.narrow_reduced_pulse_balance θ w0 wd above iN row sn rowFit ih j0 jN k0 kN dj dk sum
  rw [S.band.narrow_lag_grid_sum θ w0 i0 iN tN row ih,
    S.band.narrow_lag_grid_cutoff θ i0 id iN, narrowResidual_difference] at h
  exact h

/-- In the narrow regular window, the first shifted second-coordinate source on the lag row
has a positive strictly earlier grade; it is not the leading pivot. -/
theorem narrow_lag_first_age {i : ℕ} (two : 2 * d ≤ t) (iSmall : i < d) (w0 : 0 < w) (wd : w < d)
    (row : i + s = t + w) (nroom : i + w ≤ n) :
    0 < t - i - w ∧ t + (n - i - w) = n + (t - i - w) ∧ t - i - w < s := by
  omega

/-- At the read window the leading pivot of the lag row is a genuine term of the second-index
convolution. All other lag-row terms remain in the erased sum. -/
theorem narrow_lag_pivot_split {i : ℕ} (θ : K) (iN : i ≤ n) (it : i ≤ t) (tn : t ≤ n) :
    (∑ b ∈ range (n - i + 1), powC (shift θ w) (n - i) b * Y t b) =
      powC (shift θ w) (n - i) (n - t) * Y t (n - t) +
      ∑ b ∈ (range (n - i + 1)).erase (n - t), powC (shift θ w) (n - i) b * Y t b := by
  have mem : n - t ∈ range (n - i + 1) := mem_range.2 (by omega)
  rw [← sum_erase_add _ _ mem, add_comm]

end SkewExistenceAyb.TermWindows
