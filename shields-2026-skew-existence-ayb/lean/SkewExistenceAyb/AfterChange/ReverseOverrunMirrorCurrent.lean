/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.AfterChange.ReverseOverrunShortClear

/-! # The short mirror beyond the original long range

When `w > I`, the actual mirror `I+H-w` lies below `H`. Its cost-zero
carrier entry is absent. All remaining old partners are strictly earlier.
-/
namespace SkewExistenceAyb.AfterChange

open Finset SkewExistenceAyb
open SkewGluing (Diagram)
open SkewExistenceAyb.History SkewExistenceAyb.Boxes SkewExistenceAyb.Induction

/-- At a mirror below `H`, every old carrier cost through the gap `w-I`
vanishes, including its true axis. -/
theorem mirror_below_H_old_strip_zero {X : ℕ → ℕ → HField}
    {N H I w u : ℕ} (wH : w ≤ H) (Iw : I < w) (gap : u ≤ w - I)
    (skew : ∀ a b, X a b = -X b a) (row : ∀ b, X 0 b = 0) :
    tabX X N H u (I + H - w : ℕ) = 0 := by
  have col : ∀ a, X a 0 = 0 := fun a => by rw [skew, row, neg_zero]
  by_cases neg : (((I + H - w : ℕ) : ℤ) + u - H) < 0
  · exact zent_neg_right X neg
  · have eq : (((I + H - w : ℕ) : ℤ) + u - H) = 0 := by omega
    unfold tabX zent
    rw [eq]
    split_ifs
    · simpa only [Int.toNat_zero] using col _
    · rfl

/-- Thus a nonzero strict-old mirror coefficient has positive cost, after its
actual axis, and its shifted exponent is positive. -/
theorem mirror_below_H_active_cost {X : ℕ → ℕ → HField}
    {N H I w u : ℕ} (wH : w ≤ H) (Iw : I < w)
    (skew : ∀ a b, X a b = -X b a) (row : ∀ b, X 0 b = 0)
    (ne : tabX X N H u (I + H - w : ℕ) ≠ 0) :
    0 < u ∧ w - I < u ∧ 0 < ((I + H - w : ℕ) : ℤ) - H + u := by
  have h : ¬u ≤ w - I := fun gap => ne (mirror_below_H_old_strip_zero wH Iw gap skew row)
  constructor
  · omega
  constructor
  · omega
  · omega

/-- The raw projected equation on the actual mirror at the tested total.
The leading old response is absent at its true axis; every retained term
has its own older partner grade. -/
theorem mirror_beyond_long_raw_equation
    {X₀ X Y : ℕ → ℕ → HField} {N H δ U r L I w j k : ℕ}
    (facts : ArrayFacts N (N - H) N X₀ X Y)
    (hH : H ≤ N) (hδ : δ ≤ H) (L0 : 0 < L)
    (old : U < H - δ) (pulse : H - δ < U + r) (last : U + r < H)
    (Iw : I < w) (wold : w < H - δ)
    (paid : ∀ u, 0 < u → u ≤ U + r - (H - δ) → ∀ a : ℤ, tabC Y N u a = 0)
    (grid : ∀ a b, a ≤ N → b ≤ N → a + b < N - δ → X a b ≠ 0 → L ∣ a ∧ L ∣ b)
    (sum : (I + H - w) + j + k = N + (δ - (U + r - (H - δ))))
    (iN : I + H - w ≤ N) (jN : j ≤ N) (kN : k ≤ N)
    (jp : (j : ZMod L) ≠ N) (kp : (k : ZMod L) ≠ N) :
    Terminal.cyc (fun a b c => tabC Y N 0 a *
      (tabX X N δ (U + r - (H - δ)) b + tabX X N δ (U + r - (H - δ)) c))
        (I + H - w : ℕ) j k +
      ∑ u ∈ Ico 1 (H - δ), tabX X N H u (I + H - w : ℕ) *
        (tabC Y N (U + r - u) j -
          tabC Y N (U + r - u) ((j : ℤ) + (I + H - w : ℕ) - H + u)) = 0 := by
  have sδ : U + r - (H - δ) ≤ δ := by omega
  have eq := overrun_paid_projected_balance facts hδ sδ paid sum iN jN kN
  rw [overrun_old_mixed_difference facts hH hδ sδ L0 grid sum jN kN jp kp] at eq
  have grade : H - δ + (U + r - (H - δ)) = U + r := by omega
  rw [grade, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)] at eq
  have z := mirror_below_H_old_strip_zero (N := N) (H := H) (I := I) (w := w) (u := 0)
    (by omega) Iw (by omega)
    facts.X_skew facts.X_row
  simp only [z, zero_mul, zero_add] at eq
  exact eq

/-- The mirror's true first exponent is beyond the old `m` boundary but is
still an actual long exponent of the tested layer. -/
theorem mirror_beyond_old_first_exponent
    {N H δ U r L p Q I w : ℕ}
    (hH : H ≤ N) (_pQ : p ≤ Q) (room : 2 * Q + p ≤ N - H)
    (I0 : 0 < I) (Ip : I < p) (Iw : I < w)
    (wold : w < H - δ) (wU : w ≤ U) (last : U + r < H)
    (Lm : L ∣ N - H) (LI : L ∣ I) (Lw : L ∣ w) :
    let J := N - H + w - I
    N - H < J ∧ Q ≤ J ∧ J ≤ N ∧ L ∣ J ∧
      N - J = I + H - w := by
  have LJ : L ∣ N - H + w - I := Nat.dvd_sub (dvd_add Lm Lw) LI
  exact ⟨by omega, by omega, by omega, LJ, by omega⟩

/-- The full positive `p/L` class and every active older shifted partner fit
on the true side of a mirror below `H`. -/
theorem mirror_beyond_long_class_fit
    {N H U r L p Q I w b u : ℕ} [NeZero (p / L)]
    (hH : H ≤ N) (_pQ : p ≤ Q) (room : 2 * Q + p ≤ N - H)
    (L0 : 0 < L) (Lp : L ∣ p) (b0 : 0 < b) (bL : b ≤ L)
    (_I0 : 0 < I) (_Ip : I < p) (Iw : I < w) (_wH : w ≤ H)
    (last : U + r < H) (uU : u ≤ U)
    (shift0 : 0 < ((I + H - w : ℕ) : ℤ) - H + u) :
    ∀ z : ZMod (p / L),
      0 ≤ ((b + z.val * L : ℕ) : ℤ) ∧
      ((b + z.val * L : ℕ) : ℤ) + (U + r - u : ℕ) ≤ N ∧
      0 ≤ ((b + z.val * L : ℕ) : ℤ) + (I + H - w : ℕ) - H + u ∧
      ((b + z.val * L : ℕ) : ℤ) + (I + H - w : ℕ) - H + u +
        (U + r - u : ℕ) ≤ N := by
  intro z
  have per : p / L * L = p := Nat.div_mul_cancel Lp
  obtain ⟨pos, upper, -⟩ := overrun_complete_class_bounds L0 b0 bL z
  rw [per] at upper
  have upper' : ((b + z.val * L : ℕ) : ℤ) ≤ p := by exact_mod_cast upper
  have nonneg : (0 : ℤ) ≤ ((b + z.val * L : ℕ) : ℤ) := by exact_mod_cast pos.le
  have shift : (((I + H - w : ℕ) : ℤ)) - H + u = (I : ℤ) - w + u := by omega
  omega

/-- At a mirror below `H`, every active old response is positive-cost and has
a true `p/L`-class transport supplied by the strictly earlier higher
regular/mixed linked periods. No tested-grade period is used. -/
theorem mirror_beyond_long_actual_transport
    {F G : Diagram} {N H δ U r L p P Q I w b t D q₀ l : ℕ}
    {h : Coequal F G N} {X Y : ℕ → ℕ → HField} {A : ℤ → HField}
    [NeZero L] [NeZero p] [NeZero (p / L)]
    (data : Entry h (N - H) N Q t D q₀)
    (LD : LeadingData h (N - H) N p l A)
    (pQ : p ∣ Q) (low : 2 * Q + p ≤ N - H)
    (pre : Prepared h (N - H) Q p X Y)
    (hH : H ≤ N) (hδ : δ ≤ H) (Lm : L ∣ N - H) (LU : L ∣ U) (_LI : L ∣ I)
    (old : U < H - δ) (pulse : H - δ < U + r) (last : U + r < H)
    (r0 : 0 < r) (rL : r < L) (sL : U + r - (H - δ) < L)
    (I0 : 0 < I) (Ip : I < p) (Iw : I < w) (wold : w < H - δ)
    (b0 : 0 < b) (bL : b ≤ L)
    (divisor : directPrefixDivisor X (N - H) p (H - δ) = P) (LP : L ∣ P)
    (activeMax : ∀ u < H - δ, tabX X N H u (I + H - w : ℕ) ≠ 0 → u ≤ U)
    (privateClass : ¬(L : ℤ) ∣ (N : ℤ) - b - p) :
    ∀ u ∈ range (H - δ), tabX X N H u (I + H - w : ℕ) ≠ 0 →
      ∃ f : ZMod (p / L) → HField, ∃ shift : ZMod (p / L), ∀ z,
        tabC Y N (H - δ + (U + r - (H - δ)) - u) (b + z.val * L : ℕ) = f z ∧
        tabC Y N (H - δ + (U + r - (H - δ)) - u)
          (((b + z.val * L : ℕ) : ℤ) + (I + H - w : ℕ) - H + u) = f (z + shift) := by
  intro u hu ne
  have uold := mem_range.mp hu
  have uU := activeMax u uold ne
  have facts := arrayFacts data pre
  have grid := reverse_overrun_old_grid_of_counted hH hδ facts.X_skew divisor LP
  have Lu := overrun_old_cost_grid hH hδ Lm grid uold ne
  have uPos := mirror_below_H_active_cost (by omega) Iw facts.X_skew facts.X_row ne
  have Pp : P ∣ p := by rw [← divisor]; exact Nat.gcd_dvd_left _ _
  have Lp : L ∣ p := LP.trans Pp
  have peq : L * (p / L) = p := by rw [Nat.mul_comm, Nat.div_mul_cancel Lp]
  have pshift := overrun_old_shift_dvd hH hδ facts.X_skew divisor uold ne
  have lshift : (L : ℤ) ∣ ((I + H - w : ℕ) : ℤ) - H + u := by
    have cast : (L : ℤ) ∣ (P : ℤ) := by exact_mod_cast LP
    exact cast.trans pshift
  obtain ⟨shift, shiftEq⟩ := lshift
  have grade : H - δ + (U + r - (H - δ)) - u = U + r - u := by omega
  have step : ∀ x : ℤ, 0 ≤ x → x + (L * (p / L) : ℕ) ≤
        (N : ℤ) - (U + r - u : ℕ) →
      (L : ℤ) ∣ x - b →
      tabC Y N (U + r - u) (x + (L * (p / L) : ℕ)) = tabC Y N (U + r - u) x := by
    simpa only [peq] using class_higher_old_p_step data LD pQ low pre hH hδ (NeZero.pos L)
      Lm LU Lu old pulse last r0 rL sL uold uPos.1 uU divisor LP privateClass
  have Q0 : 0 < Q := by have := data.order; omega
  have pQle : p ≤ Q := Nat.le_of_dvd Q0 pQ
  have fit : ∀ z : ZMod (p / L),
      0 ≤ (b : ℤ) + (L : ℤ) * z.val ∧
      (b : ℤ) + (L : ℤ) * z.val ≤ (N : ℤ) - (U + r - u : ℕ) ∧
      0 ≤ (b : ℤ) + (L : ℤ) * z.val + L * shift ∧
      (b : ℤ) + (L : ℤ) * z.val + L * shift ≤ (N : ℤ) - (U + r - u : ℕ) := by
    intro z
    have bounds := mirror_beyond_long_class_fit hH pQle low (NeZero.pos L) Lp b0 bL
      I0 Ip Iw (by omega) last uU uPos.2.2 z
    push_cast at bounds
    rw [← shiftEq]
    simp only [mul_comm (z.val : ℤ) (L : ℤ)] at bounds
    omega
  obtain ⟨f, a, reads⟩ := overrun_leading_orbit_transport (Y := Y)
    (N := N) (T := U + r - u) (L := L) (M := p / L)
    (NeZero.pos L) b shift step fit
  refine ⟨f, a, fun z => ⟨?_, ?_⟩⟩
  · simpa only [grade, Nat.cast_add, Nat.cast_mul, mul_comm] using (reads z).1
  · have arg : (((b + z.val * L : ℕ) : ℤ) + (I + H - w : ℕ) - H + u) =
        (b : ℤ) + (L : ℤ) * z.val + L * shift := by
      rw [← shiftEq]
      push_cast
      ring
    rw [grade, arg]
    exact (reads z).2

/-- The actual current mirror beyond the old `m` boundary is zero on one
safe class with a nonzero actual-cycle increment. Its cost-zero old response
vanishes at the true axis; all remaining responses use strictly earlier
linked `p`-steps on the same physical `p/L` class. -/
theorem mirror_beyond_long_actual_zero
    {F G : Diagram} {N H δ U r d L p P Q I w b t D q₀ l : ℕ}
    {h : Coequal F G N} {X Y : ℕ → ℕ → HField} {A : ℤ → HField}
    [NeZero L] [NeZero p] [NeZero (p / L)] {C : ZMod L → HField}
    (data : Entry h (N - H) N Q t D q₀)
    (LD : LeadingData h (N - H) N p l A)
    (pQ : p ∣ Q) (low : 2 * Q + p ≤ N - H)
    (pre : Prepared h (N - H) Q p X Y)
    (hH : H ≤ N) (hδ : δ ≤ H) (δd : δ < d) (dL : d ≤ L)
    (Lm : L ∣ N - H) (LU : L ∣ U) (LI : L ∣ I) (Lw : L ∣ w)
    (old : U < H - δ) (pulse : H - δ < U + r) (last : U + r < H)
    (r0 : 0 < r) (rL : r < L)
    (I0 : 0 < I) (Ip : I < p) (Iw : I < w) (wold : w < H - δ) (wU : w ≤ U)
    (b0 : 0 < b) (bL : b ≤ L)
    (divisor : directPrefixDivisor X (N - H) p (H - δ) = P) (LP : L ∣ P)
    (activeMax : ∀ u < H - δ, tabX X N H u (I + H - w : ℕ) ≠ 0 → u ≤ U)
    (dN : d ∣ N)
    (paid : ∀ u, 0 < u → u < r → ∀ a b, a + b = N + u →
      Y a b ≠ 0 → d ∣ a ∧ d ∣ b)
    (profile : Boxes.Profile N (N - H) N X Y L C)
    (jb : (b : ZMod L) ≠ N)
    (kb : (((δ - (U + r - (H - δ)) : ℕ) : ZMod L) - b) ≠ N)
    (je : (b : ZMod L) ≠ ((δ - (U + r - (H - δ)) : ℕ) : ZMod L))
    (bnonzero : (b : ZMod L) ≠ 0)
    (increment : C b ≠ C ((b : ZMod L) + (U + r : ℕ))) :
    tabX X N δ (U + r - (H - δ)) (I + H - w : ℕ) = 0 := by
  let s := U + r - (H - δ)
  let η := δ - s
  let ρ := N % L
  let J := N - H + w - I
  let B : ZMod L → HField := fun z => -C z
  let site : ZMod (p / L) → ℕ := fun z => b + z.val * L
  let mate : ZMod (p / L) → ℕ := fun z => J + η - site z
  have facts := arrayFacts data pre
  have bounds := overrun_bounds_and_not_multiple hδ δd dL old last pulse LU r0 rL
  have paid' : ∀ u, 0 < u → u ≤ s → ∀ z : ℤ, tabC Y N u z = 0 :=
    reverse_prefix_paid_of_grid dN bounds.2.2.1
      (fun u u0 us => paid u u0 (us.trans_lt bounds.2.2.2.2.1))
  have long : 3 * L + η < N := by
    have := profile.three
    dsimp [s, η]
    omega
  have grid := reverse_overrun_old_grid_of_counted hH hδ facts.X_skew divisor LP
  obtain ⟨least, odd, lead⟩ := class_profile_cycle_inputs facts profile
  have lift : RegularLifts L ρ η N B (fun z => tabX X N δ s z) :=
    reverse_overrun_regularLifts facts hH hδ bounds.2.1 long paid' grid B least odd lead
  have notTotal := overrun_layer_not_multiple hH hδ last (by omega) Lm bounds.2.2.2.2.2.2
  have distinct : (ρ : ZMod L) ≠ (η : ZMod L) := overrun_distinct_exceptions lift notTotal
  have η0 : 0 < η := by dsimp [s, η]; omega
  have ηL : η < L := by dsimp [η]; omega
  have Pp : P ∣ p := by rw [← divisor]; exact Nat.gcd_dvd_left _ _
  have Lp : L ∣ p := LP.trans Pp
  have Q0 : 0 < Q := by have := data.order; omega
  have pQle : p ≤ Q := Nat.le_of_dvd Q0 pQ
  have geom := mirror_beyond_old_first_exponent hH pQle low I0 Ip Iw wold wU last Lm LI Lw
  have i0 : 0 < I + H - w := by omega
  have iN : I + H - w < N := by omega
  have im : ((I + H - w : ℕ) : ZMod L) = ρ := by
    rw [Nat.cast_sub (by omega : w ≤ I + H), Nat.cast_add,
      (ZMod.natCast_eq_zero_iff I L).2 LI, (ZMod.natCast_eq_zero_iff w L).2 Lw,
      zero_add, sub_zero]
    have hn : (N : ZMod L) = H := by
      have e : ((N - H : ℕ) : ZMod L) + H = N := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hH]
      rw [(ZMod.natCast_eq_zero_iff _ _).2 Lm, zero_add] at e
      exact e.symm
    rw [← hn]
    exact (ZMod.natCast_mod N L).symm
  have center : (N : ZMod L) = ρ := (ZMod.natCast_mod N L).symm
  have jρ : (b : ZMod L) ≠ ρ := by simpa only [center] using jb
  have kρ : ((η : ZMod L) - b) ≠ ρ := by simpa only [center] using kb
  have fit : ∀ z, (I + H - w) + site z + mate z = N + (δ - s) ∧
      0 < site z ∧ site z < N ∧ 0 < mate z ∧ mate z < N ∧
      (site z : ZMod L) ≠ ρ ∧ (mate z : ZMod L) ≠ ρ ∧
      (site z : ZMod L) ≠ ((δ - s : ℕ) : ZMod L) ∧
      (mate z : ZMod L) ≠ ((δ - s : ℕ) : ZMod L) := by
    have core := class_long_fitted_triples (Q := p) (I := J) Lp geom.2.2.2.1 geom.2.2.1
      b0 bL (by omega) (by omega) (by dsimp [J, η, s]; omega)
      center jρ kρ je bnonzero
    have jeq : N - J = I + H - w := by dsimp [J]; exact geom.2.2.2.2
    simp only [jeq] at core
    exact core
  have same : ∀ z, (site z : ZMod L) = site 0 := by
    intro z
    dsimp [site]
    simp
  have reads : ∀ z, tabC Y N 0 (site z) = B (site z) ∧
      tabC Y N 0 (mate z) = B (mate z) := by
    intro z
    obtain ⟨_, j0, jN, k0, kN, jp, kp, _, _⟩ := fit z
    constructor
    · exact class_profile_private_read facts profile j0 jN (by rw [center]; exact jp)
    · exact class_profile_private_read facts profile k0 kN (by rw [center]; exact kp)
  have privateClass : ¬(L : ℤ) ∣ (N : ℤ) - b - p := by
    intro d'
    apply jb
    have cast : (((N : ℤ) - b - p : ℤ) : ZMod L) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 d'
    have pzero : (p : ZMod L) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 Lp
    push_cast at cast
    rw [pzero, sub_zero, sub_eq_zero] at cast
    exact cast.symm
  have transport := mirror_beyond_long_actual_transport data LD pQ low pre hH hδ Lm LU LI
    old pulse last r0 rL bounds.2.2.2.1 I0 Ip Iw wold b0 bL divisor LP activeMax privateClass
  have centerT := class_overrun_center hH hδ last (by omega) Lm
  have centerT' : (N : ZMod L) - (η : ZMod L) = ((U + r : ℕ) : ZMod L) := by
    simpa only [Nat.cast_add] using centerT
  have mult := class_multiplier_of_increment profile.odd centerT' (b : ZMod L) increment
  have siteZero : site 0 = b := by simp [site]
  have pb : b ≤ p := bL.trans (Nat.le_of_dvd (NeZero.pos p) Lp)
  have mateCast : (mate 0 : ZMod L) = (η : ZMod L) - b := by
    dsimp [mate]
    rw [siteZero, Nat.cast_sub (by dsimp [J]; omega), Nat.cast_add,
      (ZMod.natCast_eq_zero_iff _ _).2 geom.2.2.2.1, zero_add]
  have nz : B (site 0) + B (mate 0) ≠ 0 := by
    dsimp [B]
    rw [siteZero, mateCast]
    exact mult
  exact class_one_mixed_site_zero facts hH hδ (by omega) η0 ηL paid' grid lift distinct
    i0 iN im site mate 0 fit same reads transport nz

/-- On one safe nonzero-increment class, every active short-cost mirror is
cleared at the tested total. Costs `w ≤ I` use the proved long range; costs
`w > I` use the genuinely below-`H` mirror calculation. -/
theorem mirror_all_active_costs_zero_on_safe_class
    {F G : Diagram} {N H δ U r d L p P Q I b t D q₀ l : ℕ}
    {h : Coequal F G N} {X Y : ℕ → ℕ → HField} {A : ℤ → HField}
    [NeZero L] [NeZero p] [NeZero (Q / L)] {C : ZMod L → HField}
    (data : Entry h (N - H) N Q t D q₀)
    (LD : LeadingData h (N - H) N p l A)
    (pQ : p ∣ Q) (low : 2 * Q + p ≤ N - H)
    (pre : Prepared h (N - H) Q p X Y)
    (hH : H ≤ N) (hδ : δ ≤ H) (δd : δ < d) (dL : d ≤ L)
    (Lm : L ∣ N - H) (LU : L ∣ U) (LI : L ∣ I)
    (old : U < H - δ) (pulse : H - δ < U + r) (last : U + r < H)
    (r0 : 0 < r) (rL : r < L)
    (I0 : 0 < I) (Ip : I < p) (b0 : 0 < b) (bL : b ≤ L)
    (divisor : directPrefixDivisor X (N - H) p (H - δ) = P) (LP : L ∣ P)
    (greatest : ∀ a b, a ≤ N → b ≤ N → a + b < N - δ → X a b ≠ 0 →
      a + b ≤ N - H + U)
    (dN : d ∣ N)
    (paid : ∀ u, 0 < u → u < r → ∀ a b, a + b = N + u →
      Y a b ≠ 0 → d ∣ a ∧ d ∣ b)
    (profile : Boxes.Profile N (N - H) N X Y L C)
    (jb : (b : ZMod L) ≠ N)
    (kb : (((δ - (U + r - (H - δ)) : ℕ) : ZMod L) - b) ≠ N)
    (je : (b : ZMod L) ≠ ((δ - (U + r - (H - δ)) : ℕ) : ZMod L))
    (bnonzero : (b : ZMod L) ≠ 0)
    (increment : C b ≠ C ((b : ZMod L) + (U + r : ℕ))) :
    ∀ w < H - δ, tabX X N H w (N - I : ℕ) ≠ 0 →
      tabX X N δ (U + r - (H - δ)) (I + H - w : ℕ) = 0 := by
  intro w wold active
  have facts := arrayFacts data pre
  have activeMax := overrun_active_cost_bounded hH hδ greatest
  have wU := activeMax w wold _ active
  have grid := reverse_overrun_old_grid_of_counted hH hδ facts.X_skew divisor LP
  have Lw := overrun_old_cost_grid hH hδ Lm grid wold active
  have Pp : P ∣ p := by rw [← divisor]; exact Nat.gcd_dvd_left _ _
  have Lp : L ∣ p := LP.trans Pp
  have quotientPos : 0 < p / L := Nat.div_pos (Nat.le_of_dvd (NeZero.pos p) Lp) (NeZero.pos L)
  let : NeZero (p / L) := ⟨quotientPos.ne'⟩
  by_cases wI : w ≤ I
  · apply short_mirror_current_zero_of_long hH low I0 Ip wI Lm LI Lw
    intro J QJ Jm LJ
    exact class_long_actual_mixed_zero data LD (NeZero.pos p) pQ low pre hH hδ δd dL
      Lm LU LJ old pulse last r0 rL QJ Jm b0 bL divisor LP
      (fun u hu ne => activeMax u hu _ ne)
      (fun u hu ne => activeMax u hu _ ne)
      dN paid profile jb kb je bnonzero increment
  · exact mirror_beyond_long_actual_zero data LD pQ low pre hH hδ δd dL
      Lm LU LI Lw old pulse last r0 rL I0 Ip (by omega) wold wU b0 bL divisor LP
      (fun u hu ne => activeMax u hu _ ne)
      dN paid profile jb kb je bnonzero increment

/-- The actual least cycle supplies the common nonzero class. On the good
branch it clears all active short mirrors; the two completion-exception
classes remain explicit alternatives. -/
theorem mirror_short_least_witness_or_exception
    {F G : Diagram} {N H δ U r d L p P Q t D q₀ l : ℕ}
    {h : Coequal F G N} {X Y : ℕ → ℕ → HField} {A : ℤ → HField}
    [NeZero L] [NeZero p] [NeZero (Q / L)] {C : ZMod L → HField}
    (data : Entry h (N - H) N Q t D q₀)
    (LD : LeadingData h (N - H) N p l A)
    (pQ : p ∣ Q) (low : 2 * Q + p ≤ N - H)
    (pre : Prepared h (N - H) Q p X Y)
    (hH : H ≤ N) (hδ : δ ≤ H) (δd : δ < d) (dL : d ≤ L)
    (Lm : L ∣ N - H) (LU : L ∣ U)
    (old : U < H - δ) (pulse : H - δ < U + r) (last : U + r < H)
    (r0 : 0 < r) (rL : r < L)
    (divisor : directPrefixDivisor X (N - H) p (H - δ) = P) (LP : L ∣ P)
    (greatest : ∀ a b, a ≤ N → b ≤ N → a + b < N - δ → X a b ≠ 0 →
      a + b ≤ N - H + U)
    (dN : d ∣ N)
    (paid : ∀ u, 0 < u → u < r → ∀ a b, a + b = N + u →
      Y a b ≠ 0 → d ∣ a ∧ d ∣ b)
    (profile : Boxes.Profile N (N - H) N X Y L C) :
    ∃ b : ℕ, 0 < b ∧ b ≤ L ∧ (b : ZMod L) ≠ N ∧
      (((δ - (U + r - (H - δ)) : ℕ) : ZMod L) - b) ≠ N ∧
      C b ≠ C ((b : ZMod L) + (U + r : ℕ)) ∧
      ((b : ZMod L) = 0 ∨
       (b : ZMod L) = ((δ - (U + r - (H - δ)) : ℕ) : ZMod L) ∨
       ∀ I, 0 < I → I < p → L ∣ I →
         ∀ w < H - δ, tabX X N H w (N - I : ℕ) ≠ 0 →
           tabX X N δ (U + r - (H - δ)) (I + H - w : ℕ) = 0) := by
  have bounds := overrun_bounds_and_not_multiple hδ δd dL old last pulse LU r0 rL
  have center := class_overrun_center hH hδ last (by omega) Lm
  have center' : (N : ZMod L) - ((δ - (U + r - (H - δ)) : ℕ) : ZMod L) =
      ((U + r : ℕ) : ZMod L) := by simpa only [Nat.cast_add] using center
  obtain ⟨b, b0, bL, jb, kb, increment⟩ :=
    class_actual_increment_witness profile bounds.2.2.2.2.2.2 center'
  refine ⟨b, b0, bL, jb, kb, increment, ?_⟩
  by_cases bz : (b : ZMod L) = 0
  · exact Or.inl bz
  by_cases be : (b : ZMod L) = ((δ - (U + r - (H - δ)) : ℕ) : ZMod L)
  · exact Or.inr (Or.inl be)
  refine Or.inr (Or.inr ?_)
  intro I I0 Ip LI
  exact mirror_all_active_costs_zero_on_safe_class data LD pQ low pre hH hδ δd dL Lm LU LI
    old pulse last r0 rL I0 Ip b0 bL divisor LP greatest dN paid profile jb kb be bz increment

end SkewExistenceAyb.AfterChange
