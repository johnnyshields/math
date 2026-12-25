/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.AfterChange.ReverseOverrun
import SkewExistenceAyb.Boxes.RegularLifts
import SkewExistenceAyb.Boxes.Lists
import SkewExistenceAyb.AfterChange.CountedBands

/-! # Actual regular-lift input at positive reverse overrun

The small representative tests use only the preserved strictly earlier carrier prefix.
The current homogeneous product is derived there, not assumed.
-/
namespace SkewExistenceAyb.AfterChange

open Finset SkewExistenceAyb

/-- Every strictly old carrier entry vanishes at a private site or at the first
representative of the `N mod L` class. -/
theorem reverse_old_representative_zero {X : ℕ → ℕ → HField} {N H δ L w i : ℕ}
    (hH : H ≤ N) (hδ : δ ≤ H) (L0 : 0 < L) (wold : w < H - δ) (iN : i ≤ N)
    (skew : ∀ a b, X a b = -X b a) (row : ∀ b, X 0 b = 0)
    (grid : ∀ a b, a ≤ N → b ≤ N → a + b < N - δ → X a b ≠ 0 → L ∣ a ∧ L ∣ b)
    (good : i = N % L ∨ (i : ZMod L) ≠ N) :
    tabX X N H w i = 0 := by
  unfold tabX zent
  split_ifs with fit
  swap
  · rfl
  by_contra ne
  have bN : ((i : ℤ) + w - H).toNat ≤ N := by omega
  obtain ⟨da, db⟩ := grid ((N : ℤ) - i).toNat ((i : ℤ) + w - H).toNat
    (by omega) bN (by omega) ne
  rcases good with same | off
  · have il : i < L := by rw [same]; exact Nat.mod_lt _ L0
    have small : ((i : ℤ) + w - H).toNat < L := by omega
    have z := Nat.eq_zero_of_dvd_of_lt db small
    apply ne
    rw [z, skew, row, neg_zero]
  · have dn : L ∣ N - i := by simpa using da
    apply off
    have cast := (ZMod.natCast_eq_zero_iff (N - i) L).2 dn
    rw [Nat.cast_sub iN, sub_eq_zero] at cast
    exact cast.symm

/-- The preserved counted prefix supplies the old `L`-grid, with no assertion
about its pulse or later carrier layers. -/
theorem reverse_overrun_old_grid_of_counted {X : ℕ → ℕ → HField} {N H δ p P L : ℕ}
    (hH : H ≤ N) (hδ : δ ≤ H)
    (skew : ∀ a b, X a b = -X b a)
    (divisor : directPrefixDivisor X (N - H) p (H - δ) = P) (LP : L ∣ P) :
    ∀ a b, a ≤ N → b ≤ N → a + b < N - δ → X a b ≠ 0 → L ∣ a ∧ L ∣ b := by
  intro a b _ _ fit ne
  have bound : a + b < (N - H) + (H - δ) := by omega
  obtain ⟨da, db⟩ := directPrefixDivisor_grid skew divisor bound ne
  exact ⟨LP.trans da, LP.trans db⟩

/-- The exact small representative triple. Positive front grades are paid;
each old term vanishes separately at these three actual sites. -/
theorem reverse_overrun_small_triple {X₀ X Y : ℕ → ℕ → HField}
    {N H δ L s i j k : ℕ} (facts : History.ArrayFacts N (N - H) N X₀ X Y)
    (hH : H ≤ N) (hδ : δ ≤ H) (L0 : 0 < L) (sδ : s < δ)
    (paid : ∀ u, 0 < u → u ≤ s → ∀ a : ℤ, tabC Y N u a = 0)
    (grid : ∀ a b, a ≤ N → b ≤ N → a + b < N - δ → X a b ≠ 0 → L ∣ a ∧ L ∣ b)
    (sum : i + j + k = N + (δ - s))
    (iN : i ≤ N) (jN : j ≤ N) (kN : k ≤ N)
    (gi : i = N % L ∨ (i : ZMod L) ≠ N)
    (gj : j = N % L ∨ (j : ZMod L) ≠ N)
    (gk : k = N % L ∨ (k : ZMod L) ≠ N) :
    Terminal.cyc (fun a b c => tabC Y N 0 a *
      (tabX X N δ s b + tabX X N δ s c)) i j k = 0 := by
  have sumZ : (i : ℤ) + j + k = (N : ℤ) + δ - s := by
    have e := congrArg (Nat.cast : ℕ → ℤ) sum
    push_cast [Nat.cast_sub (by omega : s ≤ δ)] at e
    omega
  have eq := Terminal.projected_full (e := 0) facts.X_skew facts.Y_skew hδ
    facts.X_below facts.Y_below
    (fun a ha b hb c hc => by simpa only [Nat.add_zero, polTerm] using facts.polarized a ha b hb c hc)
    (i := i) (j := j) (l := k) (by omega) (by exact_mod_cast iN)
    (by omega) (by exact_mod_cast jN) (by omega) (by exact_mod_cast kN) sumZ
  have oldzero (a : ℕ) (aN : a ≤ N) (good : a = N % L ∨ (a : ZMod L) ≠ N)
      (b c : ℤ) :
      ∑ w ∈ range (H - δ), tabX X N H w a *
        (tabC Y N (H - δ + s - w) b + tabC Y N (H - δ + s - w) c) = 0 := by
    apply sum_eq_zero
    intro w hw
    rw [reverse_old_representative_zero hH hδ L0 (mem_range.mp hw) aN
      facts.X_skew facts.X_row grid good, zero_mul]
  have front (a b c : ℤ) :
      (∑ u ∈ range (s + 1), tabC Y N u a *
        (tabX X N δ (s - u) b + tabX X N δ (s - u) c)) =
      tabC Y N 0 a * (tabX X N δ s b + tabX X N δ s c) := by
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega)), Nat.sub_zero]
    intro u hu ne
    rw [paid u (Nat.pos_of_ne_zero ne) (by have := mem_range.mp hu; omega), zero_mul]
  dsimp only [Terminal.cyc] at eq ⊢
  rw [front i j k, front j k i, front k i j,
    oldzero i iN gi j k, oldzero j jN gj k i, oldzero k kN gk i j] at eq
  simpa only [add_zero] using eq

/-- The cycle in the actual two-box profile reads the leading opposite table
with a minus sign. Its regular and first mixed values are genuine entries. -/
theorem reverse_overrun_cycle_of_profile {X₀ X Y : ℕ → ℕ → HField}
    {N H L : ℕ} [NeZero L] {C : ZMod L → HField}
    (facts : History.ArrayFacts N (N - H) N X₀ X Y)
    (P : Boxes.Profile N (N - H) N X Y L C) :
    ∃ B : ZMod L → HField,
      (∀ p, Function.Periodic B p → p = 0) ∧
      (∀ a, B ((N : ZMod L) - a) = -B a) ∧
      ∀ a : ℕ, 0 < a → a < N →
        (a = N % L ∨ (a : ZMod L) ≠ N) → tabC Y N 0 a = B a := by
  refine ⟨fun a => -C a, ?_, ?_, ?_⟩
  · intro p per
    apply P.least p
    intro a
    have e := per a
    exact neg_injective e
  · intro a
    simp only [P.odd, neg_neg]
  · intro a a0 aN good
    have cond : ¬L ∣ N - a ∨ a < L := by
      rcases good with eq | off
      · right
        rw [eq]
        exact Nat.mod_lt N (NeZero.pos L)
      · left
        intro div
        apply off
        have d := (ZMod.natCast_eq_zero_iff (N - a) L).2 div
        rw [Nat.cast_sub aN.le, sub_eq_zero] at d
        exact d.symm
    have val := P.value a a0 aN cond
    unfold tabC zent
    rw [ite_eq_left (by omega)]
    have t1 : ((N : ℤ) - a).toNat = N - a := by omega
    rw [t1]
    simp only [Nat.cast_zero, add_zero, Int.toNat_natCast]
    rw [facts.Y_skew]
    unfold diagList at val
    rw [ite_eq_left aN.le] at val
    rw [val]

/-- The actual current carrier and the leading opposite cycle satisfy the
`RegularLifts` contract. The profile agreement is required only at proper
private sites and the first representative; endpoints are handled by skewness. -/
theorem reverse_overrun_regularLifts {X₀ X Y : ℕ → ℕ → HField}
    {N H δ L s : ℕ} [NeZero L]
    (facts : History.ArrayFacts N (N - H) N X₀ X Y)
    (hH : H ≤ N) (hδ : δ ≤ H) (sδ : s < δ)
    (long : 3 * L + (δ - s) < N)
    (paid : ∀ u, 0 < u → u ≤ s → ∀ a : ℤ, tabC Y N u a = 0)
    (grid : ∀ a b, a ≤ N → b ≤ N → a + b < N - δ → X a b ≠ 0 → L ∣ a ∧ L ∣ b)
    (B : ZMod L → HField)
    (least : ∀ p, Function.Periodic B p → p = 0)
    (odd : ∀ a, B ((N : ZMod L) - a) = -B a)
    (lead : ∀ a : ℕ, 0 < a → a < N →
      (a = N % L ∨ (a : ZMod L) ≠ N) → tabC Y N 0 a = B a) :
    RegularLifts L (N % L) (δ - s) N B (fun i => tabX X N δ s i) := by
  let η := δ - s
  let x : ℕ → HField := fun i => tabX X N δ s i
  have L0 : 0 < L := NeZero.pos L
  have eta : η + s = δ := by dsimp [η]; omega
  have center : ((N % L : ℕ) : ZMod L) = N := ZMod.natCast_mod N L
  have col (a : ℕ) : X a 0 = 0 := by rw [facts.X_skew, facts.X_row, neg_zero]
  have zero : ∀ i, i ≤ η ∨ N ≤ i → x i = 0 := by
    intro i hi
    rcases hi with lo | hi
    · by_cases neg : (i : ℤ) + s - δ < 0
      · exact zent_neg_right X neg
      · have eq : (i : ℤ) + s - δ = 0 := by omega
        dsimp only [x, tabX, zent]
        rw [eq]
        split_ifs
        · simpa only [Int.toNat_zero] using col _
        · rfl
    · by_cases neg : (N : ℤ) - i < 0
      · exact zent_neg_left X neg
      · have eq : (N : ℤ) - i = 0 := by omega
        dsimp only [x, tabX, zent]
        rw [eq]
        split_ifs
        · simpa only [Int.toNat_zero] using facts.X_row _
        · rfl
  have skew_all : ∀ i ≤ N + η, x (N + η - i) = -x i := by
    intro i hi
    dsimp only [x, tabX]
    rw [zent_skew facts.X_skew]
    congr 2 <;> omega
  have proper : ∀ a : ℕ, 0 < a → a ≤ N →
      (a = N % L ∨ (a : ZMod L) ≠ N) → a < N := by
    intro a _ aN good
    refine lt_of_le_of_ne aN ?_
    intro ae
    rcases good with same | off
    · rw [ae] at same
      have := Nat.mod_lt N L0
      omega
    · exact off (by rw [ae])
  refine
    { rho_lt := Nat.mod_lt N L0
      least := least
      odd := fun a => by rw [center]; exact odd a
      center := center.symm
      long := long
      zero := zero
      skew := fun i _ hi => ?_
      triple := fun i j k sum iN jN kN gi gj gk => ?_ }
  · have z := skew_all i (by omega)
    dsimp only [η, x] at z
    linear_combination z
  · have gi' : i = N % L ∨ (i : ZMod L) ≠ N := by
      rcases gi with e | e
      · exact Or.inl e
      · exact Or.inr (by simpa only [center] using e)
    have gj' : j = N % L ∨ (j : ZMod L) ≠ N :=
      Or.inr (by simpa only [center] using gj)
    have gk' : k = N % L ∨ (k : ZMod L) ≠ N :=
      Or.inr (by simpa only [center] using gk)
    have current := reverse_overrun_small_triple facts hH hδ L0 sδ paid grid sum iN jN kN gi' gj' gk'
    have transfer {a b c : ℕ} (aN : a ≤ N)
        (good : a = N % L ∨ (a : ZMod L) ≠ N)
        (tripleSum : a + b + c = N + η) (bN : b ≤ N) :
        tabC Y N 0 a * (x b + x c) = B a * (x b + x c) := by
      by_cases az : a = 0
      · subst a
        have z := skew_all b (by omega)
        have ceq : c = N + η - b := by omega
        rw [ceq, z, add_neg_cancel, mul_zero, mul_zero]
      · rw [lead a (Nat.pos_of_ne_zero az) (proper a (Nat.pos_of_ne_zero az) aN good) good]
    have ei := transfer (a := i) (b := j) (c := k) iN gi' sum jN
    have ej := transfer (a := j) (b := k) (c := i) jN gj' (by omega) kN
    have ek := transfer (a := k) (b := i) (c := j) kN gk' (by omega) iN
    change Terminal.cyc (fun a b c => tabC Y N 0 a *
      (tabX X N δ s b + tabX X N δ s c)) i j k = 0 at current
    dsimp only [Terminal.cyc] at current
    change tabC Y N 0 i * (x j + x k) + tabC Y N 0 j * (x k + x i) +
      tabC Y N 0 k * (x i + x j) = 0 at current
    rw [ei, ej, ek] at current
    linear_combination current

/-- A regular actual carrier value at positive overrun repeats at the fitted
`L`-shift. No homogeneous cancellation is assumed. -/
theorem reverse_overrun_fitted_regular_step
    {X₀ X Y : ℕ → ℕ → HField} {N H δ U r d L i : ℕ} [NeZero L]
    (facts : History.ArrayFacts N (N - H) N X₀ X Y)
    (hH : H ≤ N) (hδ : δ ≤ H) (δd : δ < d) (dL : d ≤ L)
    (old : U < H - δ) (last : U + r < H) (pulse : H - δ < U + r)
    (LU : L ∣ U) (r0 : 0 < r) (rL : r < L) (dN : d ∣ N)
    (room : 3 * L ≤ N - H)
    (paid : ∀ u, 0 < u → u < r → ∀ a b,
      a + b = N + u → Y a b ≠ 0 → d ∣ a ∧ d ∣ b)
    (grid : ∀ a b, a ≤ N → b ≤ N → a + b < N - δ → X a b ≠ 0 → L ∣ a ∧ L ∣ b)
    (B : ZMod L → HField)
    (least : ∀ p, Function.Periodic B p → p = 0)
    (odd : ∀ a, B ((N : ZMod L) - a) = -B a)
    (lead : ∀ a : ℕ, 0 < a → a < N →
      (a = N % L ∨ (a : ZMod L) ≠ N) → tabC Y N 0 a = B a)
    (fit : i + L < N)
    (priv : (i : ZMod L) ≠ N)
    (other : (i : ZMod L) ≠ ((δ - (U + r - (H - δ)) : ℕ) : ZMod L)) :
    tabX X N δ (U + r - (H - δ)) (i + L : ℕ) =
      tabX X N δ (U + r - (H - δ)) i := by
  let s := U + r - (H - δ)
  have bounds := overrun_bounds_and_not_multiple hδ δd dL old last pulse LU r0 rL
  have slt : s < δ := bounds.2.1
  have sd : s < d := bounds.2.2.1
  have sr : s < r := bounds.2.2.2.2.1
  have paid' : ∀ u, 0 < u → u ≤ s → ∀ a : ℤ, tabC Y N u a = 0 :=
    reverse_prefix_paid_of_grid dN sd (fun u u0 us => paid u u0 (us.trans_lt sr))
  have long : 3 * L + (δ - s) < N := by dsimp [s]; omega
  let lift := reverse_overrun_regularLifts facts hH hδ slt long paid' grid B least odd lead
  have step := lift.lifts_constant (i := i) fit (by simpa only [ZMod.natCast_mod] using priv) other
  exact step

/-- At the same overrun the two exceptional classes are distinct, by the
non-simultaneous carrier total, rather than by an assumed new grid. -/
theorem reverse_overrun_exception_classes
    {X₀ X Y : ℕ → ℕ → HField} {N H δ U r d L : ℕ} [NeZero L]
    (facts : History.ArrayFacts N (N - H) N X₀ X Y)
    (hH : H ≤ N) (hδ : δ ≤ H) (δd : δ < d) (dL : d ≤ L)
    (old : U < H - δ) (last : U + r < H) (pulse : H - δ < U + r)
    (LU : L ∣ U) (Lm : L ∣ N - H) (r0 : 0 < r) (rL : r < L) (dN : d ∣ N)
    (room : 3 * L ≤ N - H)
    (paid : ∀ u, 0 < u → u < r → ∀ a b,
      a + b = N + u → Y a b ≠ 0 → d ∣ a ∧ d ∣ b)
    (grid : ∀ a b, a ≤ N → b ≤ N → a + b < N - δ → X a b ≠ 0 → L ∣ a ∧ L ∣ b)
    (B : ZMod L → HField)
    (least : ∀ p, Function.Periodic B p → p = 0)
    (odd : ∀ a, B ((N : ZMod L) - a) = -B a)
    (lead : ∀ a : ℕ, 0 < a → a < N →
      (a = N % L ∨ (a : ZMod L) ≠ N) → tabC Y N 0 a = B a) :
    ((N % L : ℕ) : ZMod L) ≠ ((δ - (U + r - (H - δ)) : ℕ) : ZMod L) := by
  let s := U + r - (H - δ)
  have bounds := overrun_bounds_and_not_multiple hδ δd dL old last pulse LU r0 rL
  have paid' : ∀ u, 0 < u → u ≤ s → ∀ a : ℤ, tabC Y N u a = 0 :=
    reverse_prefix_paid_of_grid dN bounds.2.2.1
      (fun u u0 us => paid u u0 (us.trans_lt bounds.2.2.2.2.1))
  have long : 3 * L + (δ - s) < N := by dsimp [s]; omega
  let lift := reverse_overrun_regularLifts facts hH hδ bounds.2.1 long paid' grid B least odd lead
  have notTotal := overrun_layer_not_multiple hH hδ last (by omega) Lm bounds.2.2.2.2.2.2
  exact overrun_distinct_exceptions lift notTotal

/-- From the actual leading profile, the counted old prefix and already-paid
positive grades, construct the overrun layer and its fitted regular period.
The two exceptional classes are distinct at the tested total. -/
theorem reverse_overrun_actual_lifts
    {X₀ X Y : ℕ → ℕ → HField} {N H δ U r d L p P : ℕ} [NeZero L]
    (facts : History.ArrayFacts N (N - H) N X₀ X Y)
    (hH : H ≤ N) (hδ : δ ≤ H) (δd : δ < d) (dL : d ≤ L)
    (old : U < H - δ) (last : U + r < H) (pulse : H - δ < U + r)
    (LU : L ∣ U) (r0 : 0 < r) (rL : r < L) (dN : d ∣ N)
    (paid : ∀ u, 0 < u → u < r → ∀ a b,
      a + b = N + u → Y a b ≠ 0 → d ∣ a ∧ d ∣ b)
    (divisor : directPrefixDivisor X (N - H) p (H - δ) = P) (LP : L ∣ P)
    {C : ZMod L → HField} (profile : Boxes.Profile N (N - H) N X Y L C) :
    ∃ B : ZMod L → HField,
      RegularLifts L (N % L) (δ - (U + r - (H - δ))) N B
        (fun i => tabX X N δ (U + r - (H - δ)) i) ∧
      ((N % L : ℕ) : ZMod L) ≠ ((δ - (U + r - (H - δ)) : ℕ) : ZMod L) ∧
      ∀ i, i + L < N → (i : ZMod L) ≠ N →
        (i : ZMod L) ≠ ((δ - (U + r - (H - δ)) : ℕ) : ZMod L) →
        tabX X N δ (U + r - (H - δ)) (i + L : ℕ) =
          tabX X N δ (U + r - (H - δ)) i := by
  let s := U + r - (H - δ)
  have bounds := overrun_bounds_and_not_multiple hδ δd dL old last pulse LU r0 rL
  have paid' : ∀ u, 0 < u → u ≤ s → ∀ a : ℤ, tabC Y N u a = 0 :=
    reverse_prefix_paid_of_grid dN bounds.2.2.1
      (fun u u0 us => paid u u0 (us.trans_lt bounds.2.2.2.2.1))
  have long : 3 * L + (δ - s) < N := by
    have := profile.three
    dsimp [s]
    omega
  have grid := reverse_overrun_old_grid_of_counted hH hδ facts.X_skew divisor LP
  obtain ⟨B, least, odd, lead⟩ := reverse_overrun_cycle_of_profile facts profile
  have lift := reverse_overrun_regularLifts facts hH hδ bounds.2.1 long paid' grid B least odd lead
  have notTotal := overrun_layer_not_multiple hH hδ last (by omega) profile.dvd_m bounds.2.2.2.2.2.2
  have distinct := overrun_distinct_exceptions lift notTotal
  refine ⟨B, lift, distinct, ?_⟩
  intro i fit priv other
  exact lift.lifts_constant fit (by simpa only [ZMod.natCast_mod] using priv) other

end SkewExistenceAyb.AfterChange
