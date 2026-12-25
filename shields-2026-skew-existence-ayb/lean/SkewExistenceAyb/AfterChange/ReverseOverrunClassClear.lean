/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.AfterChange.ReverseOverrunMixedMean
import SkewExistenceAyb.Boxes.GridStep

/-! # One fitted mixed-carrier class at the reverse overrun

Positive-old and leading means are evaluated on the same physical class. The
short-period mean is lifted to the anchor period before the sums are combined.
-/
namespace SkewExistenceAyb.AfterChange

open Finset SkewExistenceAyb
open SkewGluing (Diagram)
open SkewExistenceAyb.History SkewExistenceAyb.Boxes SkewExistenceAyb.Induction
open private eq_of_fitted_steps from SkewExistenceAyb.AfterChange.MeasuredPreChange
open private exists_class from SkewExistenceAyb.Boxes.GridStep

/-- A `p`-step on an actual fitted residue class implies a `Q`-step there when
`p ∣ Q`; the class mask is only a device for step iteration. -/
theorem class_step_of_divisible {V : ℤ → HField}
    {d p Q : ℕ} {b limit : ℤ} (p0 : 0 < p) (dp : d ∣ p) (pQ : p ∣ Q)
    (step : ∀ x : ℤ, 0 ≤ x → x + p ≤ limit → (d : ℤ) ∣ x - b → V (x + p) = V x)
    {x : ℤ} (x0 : 0 ≤ x) (xQ : x + Q ≤ limit) (on : (d : ℤ) ∣ x - b) :
    V (x + Q) = V x := by
  let f : ℤ → HField := fun z => if (d : ℤ) ∣ z - b then V z else 0
  have ds : (d : ℤ) ∣ (p : ℤ) := by exact_mod_cast dp
  have iter : ∀ z : ℤ, 0 ≤ z → z + p ≤ limit → f (z + p) = f z := by
    intro z z0 zN
    have eq : ((d : ℤ) ∣ z + p - b) ↔ (d : ℤ) ∣ z - b := by
      have e : z + p - b = (z - b) + p := by ring
      rw [e]
      constructor
      · intro h
        have t := h.sub ds
        simpa only [add_sub_cancel_right] using t
      · intro h
        exact h.add ds
    dsimp only [f]
    by_cases on' : (d : ℤ) ∣ z - b
    · rw [ite_eq_left on', ite_eq_left (eq.mpr on')]
      exact step z z0 zN on'
    · rw [ite_eq_right on', ite_eq_right (fun h => on' (eq.mp h))]
  have x1 : 0 ≤ x + Q := by omega
  have xL : x ≤ limit := by omega
  have dq : (p : ℤ) ∣ (x + Q) - x := by
    have e : (p : ℤ) ∣ (Q : ℤ) := by exact_mod_cast pQ
    simpa only [add_sub_cancel_left] using e
  have e := eq_of_fitted_steps (f := f) (P := (p : ℤ)) (M := limit)
    (by exact_mod_cast p0) iter x0 xL x1 xQ dq
  have onQ : (d : ℤ) ∣ x + Q - b := by
    have qd : (d : ℤ) ∣ (Q : ℤ) := by exact_mod_cast (dp.trans pQ)
    convert on.add qd using 1
    ring
  dsimp only [f] at e
  rw [ite_eq_left on, ite_eq_left onQ] at e
  exact e.symm

/-- The higher physical `p`-step on a private exterior class, with the other
exponent handled by the regular or reflected-mixed linked list as appropriate. -/
theorem class_higher_private_p_step
    {F G : Diagram} {N H δ p P Q t D q₀ l s v W z : ℕ}
    {h : Coequal F G N} {X Y : ℕ → ℕ → HField} {A : ℤ → HField}
    (data : Entry h (N - H) N Q t D q₀)
    (LD : LeadingData h (N - H) N p l A)
    (pQ : p ∣ Q) (low : 2 * Q + p ≤ N - H)
    (pre : Prepared h (N - H) Q p X Y)
    (hH : H ≤ N) (hδ : δ ≤ H)
    (s0 : 0 < s) (vs : v < s) (grade0 : 0 < v + W * s)
    (divisor : directPrefixDivisor X (N - H) p (H - δ) = P) (sP : s ∣ P)
    (room : (N - H) / s + W ≤ N / s) (last : W * s + v < H - δ)
    (fit : z + p + (v + W * s) ≤ N)
    (priv : ¬s ∣ N - z - p) :
    tabC Y N (v + W * s) ((z : ℤ) + p) = tabC Y N (v + W * s) z := by
  by_cases on : s ∣ z + (v + W * s)
  · exact higher_partner_mixed_reflected_physical_step data LD pQ low pre s0 vs grade0
      divisor sP room last fit priv on
  · exact higher_partner_regular_physical_step data LD pQ low pre hH hδ s0 vs
      divisor sP room last fit priv on

/-- An active positive old grade has its actual `p`-step throughout a fixed
private `L`-class, including higher linked grades. -/
theorem class_higher_old_p_step
    {F G : Diagram} {N H δ U r L p P w b Q t D q₀ l : ℕ}
    {h : Coequal F G N} {X Y : ℕ → ℕ → HField} {A : ℤ → HField}
    (data : Entry h (N - H) N Q t D q₀)
    (LD : LeadingData h (N - H) N p l A)
    (pQ : p ∣ Q) (low : 2 * Q + p ≤ N - H)
    (pre : Prepared h (N - H) Q p X Y)
    (hH : H ≤ N) (hδ : δ ≤ H) (L0 : 0 < L)
    (Lm : L ∣ N - H) (LU : L ∣ U) (Lw : L ∣ w)
    (old : U < H - δ) (pulse : H - δ < U + r) (last : U + r < H)
    (r0 : 0 < r) (rL : r < L) (sL : U + r - (H - δ) < L)
    (wold : w < H - δ) (w0 : 0 < w) (wU : w ≤ U)
    (divisor : directPrefixDivisor X (N - H) p (H - δ) = P) (LP : L ∣ P)
    (privateClass : ¬(L : ℤ) ∣ (N : ℤ) - b - p) :
    ∀ x : ℤ, 0 ≤ x → x + p ≤ (N : ℤ) - (U + r - w : ℕ) →
      (L : ℤ) ∣ x - b →
      tabC Y N (U + r - w) (x + p) = tabC Y N (U + r - w) x := by
  intro x x0 xN on
  obtain ⟨z, rfl⟩ := Int.eq_ofNat_of_zero_le x0
  have fit : z + p + (U + r - w) ≤ N := by omega
  have idx := overrun_short_higher_linked_grade hH hδ L0 Lm LU Lw old pulse last
    r0 rL sL wold w0 wU
  have grade : r + ((U - w) / L) * L = U + r - w := by omega
  have priv : ¬L ∣ N - z - p := by
    intro bad
    apply privateClass
    have d : (L : ℤ) ∣ (((N - z - p : ℕ) : ℤ)) := by exact_mod_cast bad
    have eq : (((N - z - p : ℕ) : ℤ)) = (N : ℤ) - z - p := by omega
    rw [eq] at d
    convert d.add on using 1
    ring
  have fit' : z + p + (r + ((U - w) / L) * L) ≤ N := by rwa [grade]
  have step := class_higher_private_p_step data LD pQ low pre hH hδ L0 rL (by omega)
    divisor LP idx.2.2.2.2 (by omega) fit' priv
  simpa only [grade] using step

/-- Physical interval for the common `Q/L` class in the long-leg case.
The class and each old shifted partner fit on the true side, uniformly in
the old cost; no short-orbit sum is substituted for this class. -/
theorem class_long_fitted_interval
    {N H U r L Q I w b : ℕ} [NeZero (Q / L)]
    (hH : H ≤ N) (L0 : 0 < L) (LQ : L ∣ Q)
    (b0 : 0 < b) (bL : b ≤ L)
    (QI : Q ≤ I) (Im : I ≤ N - H)
    (last : U + r < H) (wU : w ≤ U) :
    ∀ z : ZMod (Q / L),
      0 ≤ ((b + z.val * L : ℕ) : ℤ) ∧
      ((b + z.val * L : ℕ) : ℤ) + (U + r - w : ℕ) ≤ N ∧
      0 ≤ ((b + z.val * L : ℕ) : ℤ) + (N - I : ℕ) - H + w ∧
      ((b + z.val * L : ℕ) : ℤ) + (N - I : ℕ) - H + w +
        (U + r - w : ℕ) ≤ N := by
  intro z
  have per : Q / L * L = Q := Nat.div_mul_cancel LQ
  obtain ⟨pos, upper, -⟩ := overrun_complete_class_bounds L0 b0 bL z
  rw [per] at upper
  have upper' : ((b + z.val * L : ℕ) : ℤ) ≤ Q := by exact_mod_cast upper
  have nonneg : (0 : ℤ) ≤ ((b + z.val * L : ℕ) : ℤ) := by exact_mod_cast pos.le
  have nmi : (((N - I : ℕ) : ℤ)) = (N : ℤ) - I := by omega
  rw [nmi]
  omega

/-- Convert every active higher old `p`-step to the common anchor `Q`-step on
the same private class. This is the period-averaging bridge between the
different orbit lengths. -/
theorem class_higher_old_Q_step
    {F G : Diagram} {N H δ U r L p P w b Q t D q₀ l : ℕ}
    {h : Coequal F G N} {X Y : ℕ → ℕ → HField} {A : ℤ → HField}
    (data : Entry h (N - H) N Q t D q₀)
    (LD : LeadingData h (N - H) N p l A)
    (p0 : 0 < p) (pQ : p ∣ Q) (low : 2 * Q + p ≤ N - H)
    (pre : Prepared h (N - H) Q p X Y)
    (hH : H ≤ N) (hδ : δ ≤ H) (L0 : 0 < L)
    (Lm : L ∣ N - H) (LU : L ∣ U) (Lw : L ∣ w)
    (old : U < H - δ) (pulse : H - δ < U + r) (last : U + r < H)
    (r0 : 0 < r) (rL : r < L) (sL : U + r - (H - δ) < L)
    (wold : w < H - δ) (w0 : 0 < w) (wU : w ≤ U)
    (divisor : directPrefixDivisor X (N - H) p (H - δ) = P) (LP : L ∣ P)
    (privateClass : ¬(L : ℤ) ∣ (N : ℤ) - b - p) :
    ∀ x : ℤ, 0 ≤ x → x + Q ≤ (N : ℤ) - (U + r - w : ℕ) →
      (L : ℤ) ∣ x - b →
      tabC Y N (U + r - w) (x + Q) = tabC Y N (U + r - w) x := by
  have Pp : P ∣ p := by rw [← divisor]; exact Nat.gcd_dvd_left _ _
  have Lp : L ∣ p := LP.trans Pp
  intro x x0 xQ on
  apply class_step_of_divisible p0 Lp pQ _ x0 xQ on
  exact class_higher_old_p_step data LD pQ low pre hH hδ L0 Lm LU Lw old pulse last
    r0 rL sL wold w0 wU divisor LP privateClass

/-- Put the positive-old `p`-steps and the independently established leading
`Q`-step on the same actual `Q/L` class. The old shifts are the actual
`(N-I)-H+w`, not the shorter mirror shift `I`. -/
theorem class_long_actual_transport
    {F G : Diagram} {N H δ U r L p P I b Q t D q₀ l : ℕ}
    {h : Coequal F G N} {X Y : ℕ → ℕ → HField} {A : ℤ → HField}
    [NeZero L] [NeZero (Q / L)]
    (data : Entry h (N - H) N Q t D q₀)
    (LD : LeadingData h (N - H) N p l A)
    (p0 : 0 < p) (pQ : p ∣ Q) (low : 2 * Q + p ≤ N - H)
    (pre : Prepared h (N - H) Q p X Y)
    (hH : H ≤ N) (hδ : δ ≤ H) (Lm : L ∣ N - H) (LU : L ∣ U)
    (old : U < H - δ) (pulse : H - δ < U + r) (last : U + r < H)
    (r0 : 0 < r) (rL : r < L) (sL : U + r - (H - δ) < L)
    (QI : Q ≤ I) (Im : I ≤ N - H) (b0 : 0 < b) (bL : b ≤ L)
    (divisor : directPrefixDivisor X (N - H) p (H - δ) = P) (LP : L ∣ P)
    (activeMax : ∀ w < H - δ, tabX X N H w (N - I : ℕ) ≠ 0 → w ≤ U)
    (privateClass : ¬(L : ℤ) ∣ (N : ℤ) - b - p)
    (leadStep : ∀ x : ℤ, 0 ≤ x → x + Q ≤ (N : ℤ) - (U + r : ℕ) →
      (L : ℤ) ∣ x - b →
      tabC Y N (U + r) (x + Q) = tabC Y N (U + r) x) :
    ∀ w ∈ range (H - δ), tabX X N H w (N - I : ℕ) ≠ 0 →
      ∃ f : ZMod (Q / L) → HField, ∃ shift : ZMod (Q / L),
        ∀ z, tabC Y N (H - δ + (U + r - (H - δ)) - w)
            (b + z.val * L : ℕ) = f z ∧
          tabC Y N (H - δ + (U + r - (H - δ)) - w)
            (((b + z.val * L : ℕ) : ℤ) + (N - I : ℕ) - H + w) = f (z + shift) := by
  intro w hw ne
  have wold := mem_range.mp hw
  have wU := activeMax w wold ne
  have facts := arrayFacts data pre
  have grid := reverse_overrun_old_grid_of_counted hH hδ facts.X_skew divisor LP
  have Lw := overrun_old_cost_grid hH hδ Lm grid wold ne
  have Pp : P ∣ p := by rw [← divisor]; exact Nat.gcd_dvd_left _ _
  have Lp : L ∣ p := LP.trans Pp
  have LQ : L ∣ Q := Lp.trans pQ
  have qeq : L * (Q / L) = Q := by rw [Nat.mul_comm, Nat.div_mul_cancel LQ]
  have pshift := overrun_old_shift_dvd hH hδ facts.X_skew divisor wold ne
  have lshift : (L : ℤ) ∣ ((N - I : ℕ) : ℤ) - H + w := by
    have cast : (L : ℤ) ∣ (P : ℤ) := by exact_mod_cast LP
    exact cast.trans pshift
  obtain ⟨shift, shiftEq⟩ := lshift
  have grade : H - δ + (U + r - (H - δ)) - w = U + r - w := by omega
  have step : ∀ x : ℤ, 0 ≤ x → x + (L * (Q / L) : ℕ) ≤
        (N : ℤ) - (U + r - w : ℕ) →
      (L : ℤ) ∣ x - b →
      tabC Y N (U + r - w) (x + (L * (Q / L) : ℕ)) = tabC Y N (U + r - w) x := by
    by_cases wz : w = 0
    · subst w
      simpa only [Nat.sub_zero, qeq] using leadStep
    · simpa only [qeq] using class_higher_old_Q_step data LD p0 pQ low pre hH hδ (NeZero.pos L)
        Lm LU Lw old pulse last r0 rL sL wold (Nat.pos_of_ne_zero wz) wU divisor LP privateClass
  have fit : ∀ z : ZMod (Q / L),
      0 ≤ (b : ℤ) + (L : ℤ) * z.val ∧
      (b : ℤ) + (L : ℤ) * z.val ≤ (N : ℤ) - (U + r - w : ℕ) ∧
      0 ≤ (b : ℤ) + (L : ℤ) * z.val + L * shift ∧
      (b : ℤ) + (L : ℤ) * z.val + L * shift ≤ (N : ℤ) - (U + r - w : ℕ) := by
    intro z
    have bounds := class_long_fitted_interval hH (NeZero.pos L) LQ b0 bL QI Im last wU z
    push_cast at bounds
    rw [← shiftEq]
    simp only [mul_comm (z.val : ℤ) (L : ℤ)] at bounds
    omega
  obtain ⟨f, a, reads⟩ := overrun_leading_orbit_transport (Y := Y)
    (N := N) (T := U + r - w) (L := L) (M := Q / L)
    (NeZero.pos L) b shift step fit
  refine ⟨f, a, fun z => ⟨?_, ?_⟩⟩
  · simpa only [grade, Nat.cast_add, Nat.cast_mul, mul_comm] using (reads z).1
  · have arg : (((b + z.val * L : ℕ) : ℤ) + (N - I : ℕ) - H + w) =
        (b : ℤ) + (L : ℤ) * z.val + L * shift := by
      rw [← shiftEq]
      push_cast
      ring
    rw [grade, arg]
    exact (reads z).2

/-- One genuine common class with a nonzero actual multiplier clears its
actual mixed carrier entry. No statement is made at any other mixed site. -/
theorem class_one_mixed_site_zero
    {X₀ X Y : ℕ → ℕ → HField} {N H δ s L ρ i M : ℕ}
    [NeZero L] [NeZero M] {B : ZMod L → HField}
    (facts : ArrayFacts N (N - H) N X₀ X Y)
    (hH : H ≤ N) (hδ : δ ≤ H) (sδ : s ≤ δ)
    (η0 : 0 < δ - s) (ηL : δ - s < L)
    (paid : ∀ u, 0 < u → u ≤ s → ∀ a : ℤ, tabC Y N u a = 0)
    (grid : ∀ a b, a ≤ N → b ≤ N → a + b < N - δ → X a b ≠ 0 → L ∣ a ∧ L ∣ b)
    (lift : RegularLifts L ρ (δ - s) N B (fun a => tabX X N δ s a))
    (distinct : (ρ : ZMod L) ≠ ((δ - s : ℕ) : ZMod L))
    (i0 : 0 < i) (iN : i < N) (im : (i : ZMod L) = ρ)
    (site mate : ZMod M → ℕ) (z₀ : ZMod M)
    (fit : ∀ z, i + site z + mate z = N + (δ - s) ∧
      0 < site z ∧ site z < N ∧ 0 < mate z ∧ mate z < N ∧
      (site z : ZMod L) ≠ ρ ∧ (mate z : ZMod L) ≠ ρ ∧
      (site z : ZMod L) ≠ ((δ - s : ℕ) : ZMod L) ∧
      (mate z : ZMod L) ≠ ((δ - s : ℕ) : ZMod L))
    (same : ∀ z, (site z : ZMod L) = site z₀)
    (read : ∀ z, tabC Y N 0 (site z) = B (site z) ∧
      tabC Y N 0 (mate z) = B (mate z))
    (transport : ∀ w ∈ range (H - δ), tabX X N H w i ≠ 0 →
      ∃ f : ZMod M → HField, ∃ shift : ZMod M,
      ∀ z, tabC Y N (H - δ + s - w) (site z) = f z ∧
        tabC Y N (H - δ + s - w) ((site z : ℤ) + i - H + w) = f (z + shift))
    (nonzero : B (site z₀) + B (mate z₀) ≠ 0) :
    tabX X N δ s i = 0 := by
  have hom := overrun_one_mixed_cleared_by_transport facts hH hδ sδ paid grid lift distinct
    i0 iN im site mate z₀ fit same read transport
  obtain ⟨sum, j0, jN, k0, kN, jp, kp, je, ke⟩ := fit z₀
  obtain ⟨readBj, readBk⟩ := read z₀
  have defect := overrun_one_mixed_homogeneous_defect lift distinct sum im j0 jN k0 kN
    jp kp je ke readBj readBk (fun _ _ => rfl)
  rw [defect] at hom
  have diff := (mul_eq_zero.mp hom).resolve_right nonzero
  have first := overrun_first_mixed_value_zero lift η0 ηL distinct
  change tabX X N δ s ρ = 0 at first
  rw [first, sub_zero] at diff
  exact diff

/-- The common class and its actual partners form genuine one-mixed triples.
The two completion exceptions are explicit class conditions. -/
theorem class_long_fitted_triples
    {N η L ρ Q I b : ℕ} [NeZero L] [NeZero (Q / L)]
    (LQ : L ∣ Q) (LI : L ∣ I) (IN : I ≤ N)
    (b0 : 0 < b) (bL : b ≤ L) (QN : Q < N)
    (left : Q < I + η) (right : I + η < N + b)
    (_center : (N : ZMod L) = ρ)
    (jb : (b : ZMod L) ≠ ρ) (kb : ((η : ZMod L) - b) ≠ ρ)
    (je : (b : ZMod L) ≠ η) (bnonzero : (b : ZMod L) ≠ 0) :
    ∀ z : ZMod (Q / L),
      let j := b + z.val * L
      let k := I + η - j
      (N - I) + j + k = N + η ∧
      0 < j ∧ j < N ∧ 0 < k ∧ k < N ∧
      (j : ZMod L) ≠ ρ ∧ (k : ZMod L) ≠ ρ ∧
      (j : ZMod L) ≠ η ∧ (k : ZMod L) ≠ η := by
  intro z
  let j := b + z.val * L
  let k := I + η - j
  have per : Q / L * L = Q := Nat.div_mul_cancel LQ
  obtain ⟨jpos, jle, jmod⟩ := overrun_complete_class_bounds (NeZero.pos L) b0 bL z
  change 0 < j at jpos
  change j ≤ (Q / L) * L at jle
  rw [per] at jle
  have jmod' : (j : ZMod L) = b := jmod
  have jge : b ≤ j := by dsimp [j]; omega
  have kmod : (k : ZMod L) = (η : ZMod L) - b := by
    dsimp [k]
    rw [Nat.cast_sub (by omega : j ≤ I + η), Nat.cast_add,
      (ZMod.natCast_eq_zero_iff I L).2 LI, zero_add, jmod']
  change (N - I) + j + k = N + η ∧
    0 < j ∧ j < N ∧ 0 < k ∧ k < N ∧
    (j : ZMod L) ≠ ρ ∧ (k : ZMod L) ≠ ρ ∧
    (j : ZMod L) ≠ η ∧ (k : ZMod L) ≠ η
  refine ⟨by dsimp [k]; omega, jpos, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [k]; omega
  · dsimp [k]; omega
  · simpa only [jmod'] using jb
  · simpa only [kmod] using kb
  · simpa only [jmod'] using je
  · intro e
    apply bnonzero
    rw [kmod] at e
    linear_combination -e

/-- The least-cycle residue witness has the correct mixed-triple center at a
positive overrun. -/
theorem class_overrun_center {N H δ U r L : ℕ}
    (hH : H ≤ N) (hδ : δ ≤ H) (last : U + r < H)
    (pulse : H - δ ≤ U + r) (Lm : L ∣ N - H) :
    (N : ZMod L) - ((δ - (U + r - (H - δ)) : ℕ) : ZMod L) = U + r := by
  have eta : δ - (U + r - (H - δ)) = H - (U + r) := by omega
  have hm : ((N - H : ℕ) : ZMod L) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 Lm
  have hn : (N : ZMod L) = H := by
    have e : ((N - H : ℕ) : ZMod L) + H = N := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hH]
    simpa only [hm, zero_add] using e.symm
  rw [eta, Nat.cast_sub (by omega : U + r ≤ H), hn]
  push_cast
  ring

/-- Actual proper leading entries on private sites read the negative of the
two-box cycle; no value at a mixed lift is prescribed. -/
theorem class_profile_private_read {X₀ X Y : ℕ → ℕ → HField}
    {N H L : ℕ} [NeZero L] {C : ZMod L → HField}
    (facts : ArrayFacts N (N - H) N X₀ X Y)
    (profile : Boxes.Profile N (N - H) N X Y L C)
    {a : ℕ} (a0 : 0 < a) (aN : a < N) (priv : (a : ZMod L) ≠ N) :
    tabC Y N 0 a = -C a := by
  have off : ¬L ∣ N - a := by
    intro d
    apply priv
    have e := (ZMod.natCast_eq_zero_iff (N - a) L).2 d
    rw [Nat.cast_sub aN.le, sub_eq_zero] at e
    exact e.symm
  have val := profile.value a a0 aN (Or.inl off)
  unfold tabC zent
  rw [ite_eq_left (by omega)]
  have eq : ((N : ℤ) - a).toNat = N - a := by omega
  rw [eq]
  simp only [Nat.cast_zero, add_zero, Int.toNat_natCast]
  rw [facts.Y_skew]
  unfold diagList at val
  rw [ite_eq_left aN.le] at val
  rw [val]

/-- The fixed negative of the actual two-box cycle supplies the complete
`RegularLifts` profile inputs, including the first mixed representative. -/
theorem class_profile_cycle_inputs {X₀ X Y : ℕ → ℕ → HField}
    {N H L : ℕ} [NeZero L] {C : ZMod L → HField}
    (facts : ArrayFacts N (N - H) N X₀ X Y)
    (profile : Boxes.Profile N (N - H) N X Y L C) :
    (∀ p, Function.Periodic (fun z => -C z) p → p = 0) ∧
    (∀ z, (-C ((N : ZMod L) - z)) = -(-C z)) ∧
    (∀ a : ℕ, 0 < a → a < N →
      (a = N % L ∨ (a : ZMod L) ≠ N) → tabC Y N 0 a = -C a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p per
    apply profile.least p
    intro z
    exact neg_injective (per z)
  · intro z
    rw [profile.odd, neg_neg]
  · intro a a0 aN good
    rcases good with eq | priv
    · have al : a < L := by rw [eq]; exact Nat.mod_lt _ (NeZero.pos L)
      have val := profile.value a a0 aN (Or.inr al)
      unfold tabC zent
      rw [ite_eq_left (by omega)]
      have e : ((N : ℤ) - a).toNat = N - a := by omega
      rw [e]
      simp only [Nat.cast_zero, add_zero, Int.toNat_natCast]
      rw [facts.Y_skew]
      unfold diagList at val
      rw [ite_eq_left aN.le] at val
      rw [val]
    · exact class_profile_private_read facts profile a0 aN priv

set_option maxHeartbeats 800000 in
/-- The true anchor proves the tested-grade `Q`-step on the named safe class:
all positive old responses are paid by the independently established higher
linked-list `p`-steps on that same class. -/
theorem class_anchor_Q_step_from_earlier
    {F G : Diagram} {N H δ U r d L p P b Q t D q₀ l : ℕ}
    {h : Coequal F G N} {X Y : ℕ → ℕ → HField} {A : ℤ → HField}
    [NeZero L] {C : ZMod L → HField}
    (data : Entry h (N - H) N Q t D q₀)
    (LD : LeadingData h (N - H) N p l A)
    (p0 : 0 < p) (pQ : p ∣ Q) (low : 2 * Q + p ≤ N - H)
    (pre : Prepared h (N - H) Q p X Y)
    (hH : H ≤ N) (hδ : δ ≤ H) (δd : δ < d) (dL : d ≤ L)
    (Lm : L ∣ N - H) (LU : L ∣ U)
    (old : U < H - δ) (pulse : H - δ < U + r) (last : U + r < H)
    (r0 : 0 < r) (rL : r < L)
    (divisor : directPrefixDivisor X (N - H) p (H - δ) = P) (LP : L ∣ P)
    (anchorMax : ∀ w < H - δ, tabX X N H w (H + Q : ℕ) ≠ 0 → w ≤ U)
    (dN : d ∣ N)
    (paid : ∀ u, 0 < u → u < r → ∀ a b, a + b = N + u →
      Y a b ≠ 0 → d ∣ a ∧ d ∣ b)
    (profile : Boxes.Profile N (N - H) N X Y L C)
    (jb : (b : ZMod L) ≠ N)
    (kb : (((δ - (U + r - (H - δ)) : ℕ) : ZMod L) - b) ≠ N)
    (je : (b : ZMod L) ≠ ((δ - (U + r - (H - δ)) : ℕ) : ZMod L))
    (bnonzero : (b : ZMod L) ≠ 0) :
    ∀ x : ℤ, 0 ≤ x → x + Q ≤ (N : ℤ) - (U + r : ℕ) →
      (L : ℤ) ∣ x - b →
      tabC Y N (U + r) (x + Q) = tabC Y N (U + r) x := by
  intro x x0 xQ on
  let s := U + r - (H - δ)
  let η := δ - s
  let ρ := N % L
  let B : ZMod L → HField := fun z => -C z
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
  have Pp : P ∣ p := by rw [← divisor]; exact Nat.gcd_dvd_left _ _
  have Lp : L ∣ p := LP.trans Pp
  have LQ : L ∣ Q := Lp.trans pQ
  have Qm : Q ≤ N - H := by omega
  have Q0 : 0 < Q := by have := data.order; omega
  have xnz : x ≠ 0 := by
    intro e
    subst x
    apply bnonzero
    have cast : (((-(b : ℤ)) : ℤ) : ZMod L) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by simpa using on)
    push_cast at cast
    exact neg_eq_zero.mp cast
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le x0
  have j0 : 0 < j := by omega
  have jfit : j + Q + (U + r) ≤ N := by omega
  let k := N - (j + Q + (U + r))
  have jsame : (j : ZMod L) = b := by
    have cast : (((j : ℤ) - b : ℤ) : ZMod L) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 on
    push_cast at cast
    exact sub_eq_zero.mp cast
  have km : (k : ZMod L) = (η : ZMod L) - b := by
    dsimp [k, η, s]
    have hk : j + Q + (U + r) ≤ N := jfit
    rw [Nat.cast_sub hk, Nat.cast_add, Nat.cast_add, jsame,
      (ZMod.natCast_eq_zero_iff _ _).2 LQ, add_zero]
    have centerT := class_overrun_center hH hδ last (by omega) Lm
    have centerT' : (N : ZMod L) - ((δ - (U + r - (H - δ)) : ℕ) : ZMod L) =
        ((U + r : ℕ) : ZMod L) := by simpa only [Nat.cast_add] using centerT
    linear_combination centerT'
  have k0 : 0 < k := by
    by_contra no
    have kz : k = 0 := by omega
    apply je
    rw [kz, Nat.cast_zero] at km
    exact (sub_eq_zero.mp km.symm).symm
  have kN : k < N := by dsimp [k]; omega
  have jN : j < N := by omega
  have center : (N : ZMod L) = ρ := (ZMod.natCast_mod N L).symm
  have jp : (j : ZMod L) ≠ ρ := by rw [jsame, ← center]; exact jb
  have kp : (k : ZMod L) ≠ ρ := by rw [km, ← center]; exact kb
  have je' : (j : ZMod L) ≠ η := by rw [jsame]; exact je
  have ke' : (k : ZMod L) ≠ η := by
    intro e
    apply bnonzero
    rw [km] at e
    linear_combination -e
  have sum : H + Q + j + k = N + η := by
    have e : η = H - (U + r) := by dsimp [η, s]; omega
    dsimp [k]
    omega
  have readBj : tabC Y N 0 j = B j := by
    exact class_profile_private_read facts profile j0 jN (by rw [center]; exact jp)
  have readBk : tabC Y N 0 k = B k := by
    exact class_profile_private_read facts profile k0 kN (by rw [center]; exact kp)
  have anchorActive := overrun_anchor_active data hH Qm facts
  have privateClass : ¬(L : ℤ) ∣ (N : ℤ) - b - p := by
    intro d'
    apply jb
    have cast : (((N : ℤ) - b - p : ℤ) : ZMod L) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 d'
    have pzero : (p : ZMod L) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 Lp
    push_cast at cast
    rw [pzero, sub_zero, sub_eq_zero] at cast
    exact cast.symm
  have eq := overrun_anchor_Q_step facts hH hδ (by omega) old pulse last bounds.2.2.2.2.2.2
    Lp Lm LQ Qm pre.2 anchorActive paid' grid lift distinct sum j0 jN k0 kN jp kp je' ke'
    readBj readBk ?_
  · exact eq.symm
  · intro w w0 wold pw active
    have Lw : L ∣ w := Lp.trans pw
    have wU := anchorMax w wold active
    have oldStep := class_higher_old_p_step data LD pQ low pre hH hδ (NeZero.pos L)
      Lm LU Lw old pulse last r0 rL bounds.2.2.2.1 wold w0 wU divisor LP privateClass
    have shift : p ∣ Q + w := dvd_add pQ pw
    have on' : (L : ℤ) ∣ (j : ℤ) - b := on
    have cmp := class_step_of_divisible p0 Lp shift oldStep
      (x := (j : ℤ)) (by omega)
      (show (j : ℤ) + (Q + w : ℕ) ≤ (N : ℤ) - (U + r - w : ℕ) by omega) on'
    push_cast at cmp
    simpa only [add_assoc] using cmp.symm

/-- A nonzero actual-cycle increment is exactly a nonzero mixed multiplier
at complementary residue `η-b`. -/
theorem class_multiplier_of_increment {K : Type*} [Field K]
    {L N η T : ℕ} {C : ZMod L → K}
    (odd : ∀ z, C ((N : ZMod L) - z) = -C z)
    (center : (N : ZMod L) - η = T) (b : ZMod L)
    (increment : C b ≠ C (b + T)) :
    (-C b) + (-C ((η : ZMod L) - b)) ≠ 0 := by
  have e : (η : ZMod L) - b = (N : ZMod L) - (b + T) := by linear_combination -center
  rw [e, odd, neg_neg]
  simpa only [sub_eq_add_neg, add_comm] using sub_ne_zero.mpr (Ne.symm increment)

/-- The actual least `L`-cycle supplies a nonzero multiplier on a pair of
private residues whenever the tested cost is not divisible by `L`. This does
not assert avoidance of the second completion exception. -/
theorem class_nonzero_private_multiplier
    {N m n L T η : ℕ} [NeZero L] {X Y : ℕ → ℕ → HField} {C : ZMod L → HField}
    (profile : Boxes.Profile N m n X Y L C) (notT : ¬L ∣ T)
    (center : (n : ZMod L) - η = T) :
    ∃ j k : ZMod L, j + k = η ∧ j ≠ n ∧ k ≠ n ∧
      (-C j) + (-C k) ≠ 0 := by
  obtain ⟨j, jpriv, jshift, unequal⟩ := exists_class profile notT
  let k : ZMod L := η - j
  have sum : j + k = η := by dsimp [k]; ring
  have kpriv : k ≠ n := by
    intro e
    apply jshift
    dsimp [k] at e
    have t := center
    rw [← t]
    linear_combination -e
  have ck : C k = -C (j + T) := by
    have e : k = (n : ZMod L) - (j + T) := by dsimp [k]; linear_combination -center
    rw [e, profile.odd]
  refine ⟨j, k, sum, jpriv, kpriv, ?_⟩
  rw [ck, neg_neg]
  simpa only [sub_eq_add_neg, add_comm] using sub_ne_zero.mpr (Ne.symm unequal)

/-- The actual least cycle gives a positive representative of a private
nonzero-increment class. It does not promise that this class avoids the two
additional completion exceptions. -/
theorem class_actual_increment_witness
    {N m n L T η : ℕ} [NeZero L] {X Y : ℕ → ℕ → HField} {C : ZMod L → HField}
    (profile : Boxes.Profile N m n X Y L C) (notT : ¬L ∣ T)
    (center : (n : ZMod L) - η = T) :
    ∃ b : ℕ, 0 < b ∧ b ≤ L ∧ (b : ZMod L) ≠ n ∧
      ((η : ZMod L) - b) ≠ n ∧ C b ≠ C ((b : ZMod L) + T) := by
  obtain ⟨j, jpriv, jshift, unequal⟩ := exists_class profile notT
  let b := RegularLifts.rep j
  have bj : (b : ZMod L) = j := RegularLifts.rep_cast j
  have kpriv : (η : ZMod L) - j ≠ n := by
    intro e
    apply jshift
    rw [← center]
    linear_combination -e
  refine ⟨b, RegularLifts.rep_pos j, RegularLifts.rep_le j, ?_, ?_, ?_⟩
  · rwa [bj]
  · rwa [bj]
  · rwa [bj]

/-- Actual long mixed-carrier clearance on one named physical class.
The positive-old and leading means use the same `Q/L` orbit. Its multiplier
is a nonzero increment of the actual least cycle. -/
theorem class_long_actual_mixed_zero
    {F G : Diagram} {N H δ U r d L p P I b Q t D q₀ l : ℕ}
    {h : Coequal F G N} {X Y : ℕ → ℕ → HField} {A : ℤ → HField}
    [NeZero L] [NeZero (Q / L)] {C : ZMod L → HField}
    (data : Entry h (N - H) N Q t D q₀)
    (LD : LeadingData h (N - H) N p l A)
    (p0 : 0 < p) (pQ : p ∣ Q) (low : 2 * Q + p ≤ N - H)
    (pre : Prepared h (N - H) Q p X Y)
    (hH : H ≤ N) (hδ : δ ≤ H) (δd : δ < d) (dL : d ≤ L)
    (Lm : L ∣ N - H) (LU : L ∣ U) (LI : L ∣ I)
    (old : U < H - δ) (pulse : H - δ < U + r) (last : U + r < H)
    (r0 : 0 < r) (rL : r < L)
    (QI : Q ≤ I) (Im : I ≤ N - H) (b0 : 0 < b) (bL : b ≤ L)
    (divisor : directPrefixDivisor X (N - H) p (H - δ) = P) (LP : L ∣ P)
    (activeMax : ∀ w < H - δ, tabX X N H w (N - I : ℕ) ≠ 0 → w ≤ U)
    (anchorMax : ∀ w < H - δ, tabX X N H w (H + Q : ℕ) ≠ 0 → w ≤ U)
    (dN : d ∣ N)
    (paid : ∀ u, 0 < u → u < r → ∀ a b, a + b = N + u →
      Y a b ≠ 0 → d ∣ a ∧ d ∣ b)
    (profile : Boxes.Profile N (N - H) N X Y L C)
    (jb : (b : ZMod L) ≠ N)
    (kb : (((δ - (U + r - (H - δ)) : ℕ) : ZMod L) - b) ≠ N)
    (je : (b : ZMod L) ≠ ((δ - (U + r - (H - δ)) : ℕ) : ZMod L))
    (bnonzero : (b : ZMod L) ≠ 0)
    (increment : C b ≠ C ((b : ZMod L) + (U + r : ℕ))) :
    tabX X N δ (U + r - (H - δ)) (N - I : ℕ) = 0 := by
  let s := U + r - (H - δ)
  let η := δ - s
  let ρ := N % L
  let B : ZMod L → HField := fun z => -C z
  let site : ZMod (Q / L) → ℕ := fun z => b + z.val * L
  let mate : ZMod (Q / L) → ℕ := fun z => I + η - site z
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
  have LQ : L ∣ Q := (LP.trans Pp).trans pQ
  have Q0 : 0 < Q := by have := data.order; omega
  have i0 : 0 < N - I := by omega
  have iN : N - I < N := by omega
  have im : ((N - I : ℕ) : ZMod L) = ρ := by
    rw [Nat.cast_sub (by omega : I ≤ N), (ZMod.natCast_eq_zero_iff I L).2 LI, sub_zero]
    exact (ZMod.natCast_mod N L).symm
  have center : (N : ZMod L) = ρ := (ZMod.natCast_mod N L).symm
  have jρ : (b : ZMod L) ≠ ρ := by simpa only [center] using jb
  have kρ : ((η : ZMod L) - b) ≠ ρ := by simpa only [center] using kb
  have fit : ∀ z, (N - I) + site z + mate z = N + (δ - s) ∧
      0 < site z ∧ site z < N ∧ 0 < mate z ∧ mate z < N ∧
      (site z : ZMod L) ≠ ρ ∧ (mate z : ZMod L) ≠ ρ ∧
      (site z : ZMod L) ≠ ((δ - s : ℕ) : ZMod L) ∧
      (mate z : ZMod L) ≠ ((δ - s : ℕ) : ZMod L) :=
    class_long_fitted_triples LQ LI (by omega) b0 bL (by omega)
      (by omega) (by omega) center jρ kρ je bnonzero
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
    have Lp : L ∣ p := LP.trans Pp
    have pzero : (p : ZMod L) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 Lp
    push_cast at cast
    rw [pzero, sub_zero, sub_eq_zero] at cast
    exact cast.symm
  have leadStep := class_anchor_Q_step_from_earlier data LD p0 pQ low pre hH hδ δd dL
    Lm LU old pulse last r0 rL divisor LP anchorMax dN paid profile jb kb je bnonzero
  have transport := class_long_actual_transport data LD p0 pQ low pre hH hδ Lm LU old pulse last
    r0 rL bounds.2.2.2.1 QI Im b0 bL divisor LP activeMax privateClass leadStep
  have centerT := class_overrun_center hH hδ last (by omega) Lm
  have centerT' : (N : ZMod L) - (η : ZMod L) = ((U + r : ℕ) : ZMod L) := by
    simpa only [Nat.cast_add] using centerT
  have mult := class_multiplier_of_increment profile.odd centerT' (b : ZMod L) increment
  have siteZero : site 0 = b := by simp [site]
  have bQ : b ≤ Q := bL.trans (Nat.le_of_dvd Q0 LQ)
  have mateCast : (mate 0 : ZMod L) = (η : ZMod L) - b := by
    dsimp [mate]
    rw [siteZero, Nat.cast_sub (by omega : b ≤ I + η), Nat.cast_add,
      (ZMod.natCast_eq_zero_iff I L).2 LI, zero_add]
  have nz : B (site 0) + B (mate 0) ≠ 0 := by
    dsimp [B]
    rw [siteZero, mateCast]
    exact mult
  exact class_one_mixed_site_zero facts hH hδ (by omega) η0 ηL paid' grid lift distinct
    i0 iN im site mate 0 fit same reads transport nz

/-- The actual least cycle selects a nonzero private class. If that witness
also avoids the two completion exceptions, it clears every long mixed site.
The two exceptional witness positions are retained as an explicit alternative. -/
theorem class_long_least_witness_or_exception
    {F G : Diagram} {N H δ U r d L p P Q t D q₀ l : ℕ}
    {h : Coequal F G N} {X Y : ℕ → ℕ → HField} {A : ℤ → HField}
    [NeZero L] [NeZero (Q / L)] {C : ZMod L → HField}
    (data : Entry h (N - H) N Q t D q₀)
    (LD : LeadingData h (N - H) N p l A)
    (p0 : 0 < p) (pQ : p ∣ Q) (low : 2 * Q + p ≤ N - H)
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
       ∀ I, Q ≤ I → I ≤ N - H → L ∣ I →
         tabX X N δ (U + r - (H - δ)) (N - I : ℕ) = 0) := by
  have facts := arrayFacts data pre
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
  intro I QI Im LI
  have activeMax := overrun_active_cost_bounded hH hδ greatest
  exact class_long_actual_mixed_zero data LD p0 pQ low pre hH hδ δd dL Lm LU LI
    old pulse last r0 rL QI Im b0 bL divisor LP
    (fun w hw ne => activeMax w hw _ ne)
    (fun w hw ne => activeMax w hw _ ne)
    dN paid profile jb kb be bz increment

end SkewExistenceAyb.AfterChange
