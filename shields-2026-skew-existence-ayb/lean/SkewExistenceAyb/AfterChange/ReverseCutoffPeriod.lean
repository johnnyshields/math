/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.AfterChange.ReverseCutoffEquation
import SkewExistenceAyb.AfterChange.ReverseFitted

/-!
# Fitted regular period at the reverse pulse

The final linked equation is obtained on each actual fitting triple from the strict old
prefix.  The carrier layer at the pulse is never included in a truncated polarized array.
-/

namespace SkewExistenceAyb.AfterChange

open Finset SkewExistenceAyb History
open SkewGluing (Diagram)
open SkewExistenceAyb.Boxes SkewExistenceAyb.Induction

/-- Reindex the before-pulse costs by their score dates. -/
theorem reverse_score_reindex {K : Type*} [AddCommMonoid K]
    {s W v : ℕ} (s0 : 0 < s) (v0 : 0 < v) (vs : v < s)
    (g : ℕ → K) (support : ∀ w, w < W * s + v → ¬s ∣ w → g w = 0) :
    ∑ w ∈ range (W * s + v), g w = ∑ j ∈ range (W + 1), g (j * s) := by
  classical
  symm
  refine sum_of_injOn (fun j => j * s) (fun i hi j hj e => ?_) (fun j hj => ?_)
    (fun w hw missing => ?_) (fun j _ => rfl)
  · exact Nat.eq_of_mul_eq_mul_right s0 e
  · have hj' := mem_range.mp (mem_coe.mp hj)
    exact mem_coe.mpr (mem_range.mpr (by nlinarith))
  · have gw : g w = 0 := by
      apply support w (mem_range.mp hw)
      intro dvd
      obtain ⟨j, rfl⟩ := dvd
      have hw' := mem_range.mp hw
      have jW : j ≤ W := by nlinarith
      apply missing
      refine ⟨j, mem_coe.mpr (mem_range.mpr (by omega)), ?_⟩
      ring
    exact gw

/-- A retained nonzero carrier entry occurs at a score date divisible by the
counted prefix divisor. -/
theorem reverse_prefix_cost_grid {X : ℕ → ℕ → HField} {N H δ p s : ℕ}
    (hH : H ≤ N) (sm : s ∣ N - H)
    (skew : ∀ a b, X a b = -X b a)
    (divisor : directPrefixDivisor X (N - H) p (H - δ) = s)
    {w : ℕ} (hw : w < H - δ) {a : ℤ} (ne : tabX X N H w a ≠ 0) :
    s ∣ w := by
  unfold tabX zent at ne
  split_ifs at ne with fit
  · have ntot : ((N : ℤ) - a).toNat + (a + w - H).toNat = N - H + w := by omega
    have bound : ((N : ℤ) - a).toNat + (a + w - H).toNat < N - H + (H - δ) := by omega
    obtain ⟨d1, d2⟩ := directPrefixDivisor_grid skew divisor bound ne
    have sum : s ∣ N - H + w := ntot ▸ dvd_add d1 d2
    exact (Nat.dvd_add_right sm).mp sum
  · exact (ne rfl).elim

set_option maxHeartbeats 800000 in
/-- At the pulse, the linked table equation is the strict-prefix equation, reindexed
by the actual counted score dates. -/
theorem reverse_pulse_table_equation {X₀ X Y : ℕ → ℕ → HField}
    {N H δ p s W v y i τ γ : ℕ} {d : ℤ}
    (facts : ArrayFacts N (N - H) N X₀ X Y) (hH : H ≤ N) (hδ : δ ≤ H)
    (s0 : 0 < s) (v0 : 0 < v) (vs : v < s)
    (divisor : directPrefixDivisor X (N - H) p (H - δ) = s) (sm : s ∣ N - H)
    (cut : H - δ = W * s + v)
    (grid : ∀ a : ℤ, tabC Y N 0 a ≠ 0 → d ∣ a)
    {f : ℤ → HField} (odd : ∀ a, f (δ - a) = -f a)
    (period : ∀ a b, d ∣ a - b → f a = f b) (dN : d ∣ (N : ℤ))
    (profile : ∀ a : ℤ, 0 ≤ a → a ≤ N → tabX X N δ 0 a = f a)
    (total : y * s + (i * s + τ) + γ = N + v + ((N - H) / s + W) * s)
    (nτ : ¬s ∣ τ) (nγ : ¬s ∣ γ)
    (yN : y * s ≤ N) (βN : i * s + τ ≤ N) (γN : γ ≤ N) :
    ∑ j ∈ range (W + 1), score X ((N - H) / s) s j y *
      (table Y N v s τ (W - j) i -
        table Y N v s τ (W - j) ((i : ℤ) + y - ((N - H) / s : ℕ) - j)) = 0 := by
  let a := (N - H) / s
  have as : a * s = N - H := Nat.div_mul_cancel sm
  have nβ : ¬s ∣ i * s + τ := fun h => nτ ((Nat.dvd_add_right (dvd_mul_left s i)).1 h)
  have total' : y * s + (i * s + τ) + γ = N + (N - H) + (H - δ) := by
    change y * s + (i * s + τ) + γ = N + v + (a + W) * s at total
    rw [Nat.add_mul, as] at total
    omega
  have eq := reverse_cutoff_regular facts hδ grid odd period dN profile
    (i := (N : ℤ) - y * s) (j := (N : ℤ) - (i * s + τ))
    (k := (N : ℤ) - γ) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
    (reverse_prefix_grid_of_counted hH facts.X_skew divisor)
    (by simpa only [sub_sub_cancel, Nat.cast_add, Nat.cast_mul] using (Int.natCast_dvd_natCast.not.mpr nβ))
    (by simpa only [sub_sub_cancel] using (Int.natCast_dvd_natCast.not.mpr nγ))
  let g := fun w : ℕ => tabX X N H w ((N : ℤ) - y * s) *
    (tabC Y N (W * s + v - w) ((N : ℤ) - ((i : ℤ) * s + τ)) +
      tabC Y N (W * s + v - w) ((N : ℤ) - γ))
  have supp : ∀ w, w < W * s + v → ¬s ∣ w → g w = 0 := by
    intro w hw off
    have z : tabX X N H w ((N : ℤ) - y * s) = 0 := by
      by_contra ne
      exact off (reverse_prefix_cost_grid hH sm facts.X_skew divisor (by omega) ne)
    simp [g, z]
  rw [cut] at eq
  have reindex := reverse_score_reindex s0 v0 vs g supp
  change ∑ w ∈ range (W * s + v), g w = 0 at eq
  rw [reindex] at eq
  apply Eq.trans _ eq
  apply sum_congr rfl
  intro j hj
  have jW : j ≤ W := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have jfit : j * s ≤ H - δ := by rw [cut]; nlinarith
  have score_eq : tabX X N H (j * s) ((N : ℤ) - y * s) = score X a s j y := by
    unfold tabX zent score
    push_cast
    by_cases hy : y < a + j
    · have nonneg : 0 ≤ (N : ℤ) - y * s + j * s - H := by
        have hy' := Nat.mul_le_mul_right s (show y ≤ a + j by omega)
        rw [Nat.add_mul, as] at hy'
        omega
      rw [ite_eq_left ⟨by omega, nonneg⟩, ite_eq_left hy]
      have x1 : ((N : ℤ) - ((N : ℤ) - y * s)).toNat = y * s := by omega
      have x2 : ((N : ℤ) - y * s + j * s - H).toNat = (a + j - y) * s := by
        have ee : (N : ℤ) - y * s + j * s - H = (((a + j - y) * s : ℕ) : ℤ) := by
          push_cast [Nat.cast_sub (by omega : y ≤ a + j), Nat.cast_add, Nat.cast_mul]
          have as' : ((a * s : ℕ) : ℤ) = (N : ℤ) - H := by exact_mod_cast as
          push_cast at as'
          nlinarith
        rw [ee, Int.toNat_natCast]
      rw [x1, x2]
    · rw [ite_eq_right hy]
      by_cases heq : y = a + j
      · have sec : (N : ℤ) - y * s + j * s - H = 0 := by
          have as' : ((a * s : ℕ) : ℤ) = N - H := by exact_mod_cast as
          push_cast at as'
          rw [heq]; push_cast; nlinarith
        rw [sec]
        simp only [le_refl, and_true, Int.toNat_zero]
        split_ifs
        · rw [facts.X_skew, facts.X_row, neg_zero]
        · rfl
      · have neg : (N : ℤ) - y * s + j * s - H < 0 := by
          have hy' := Nat.mul_le_mul_right s (show a + j + 1 ≤ y by omega)
          rw [Nat.add_mul, Nat.add_mul, one_mul, as] at hy'
          omega
        rw [ite_eq_right (by omega)]
  dsimp only [g]
  rw [score_eq]
  congr 1
  have c : ((H - δ - j * s : ℕ) : ℤ) = (W - j) * s + v := by
    rw [Nat.cast_sub jfit, cut, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    ring
  have c' : ((W * s + v - j * s : ℕ) : ℤ) = (W - j : ℕ) * s + v := by
    rw [← cut]
    simpa only [Nat.cast_sub jW] using c
  have read1 : tabC Y N (W * s + v - j * s) ((N : ℤ) - ((i : ℤ) * s + τ)) =
      table Y N v s τ (W - j) i := by
    unfold tabC table
    change zent Y _ _ = zent Y _ _
    congr 1
    · ring
    · rw [c']
      ring
  have cutZ : (H : ℤ) - δ = (W : ℤ) * s + v := by
    have e := congrArg (Nat.cast : ℕ → ℤ) cut
    simpa only [Nat.cast_sub hδ, Nat.cast_add, Nat.cast_mul] using e
  have read2 : tabC Y N (W * s + v - j * s) ((N : ℤ) - γ) =
      -table Y N v s τ (W - j) ((i : ℤ) + y - a - j) := by
    unfold tabC table
    change zent Y _ _ = -zent Y _ _
    rw [zent_skew facts.Y_skew]
    congr 1
    congr 1
    · rw [c']
      have tt := congrArg (Nat.cast : ℕ → ℤ) total'
      push_cast [Nat.cast_sub hH, Nat.cast_sub hδ] at tt
      have aa : ((a * s : ℕ) : ℤ) = (N : ℤ) - H := by exact_mod_cast as
      push_cast at aa
      push_cast [Nat.cast_sub jW]
      linear_combination -tt + aa - cutZ
    · have tt := congrArg (Nat.cast : ℕ → ℤ) total'
      push_cast [Nat.cast_sub hH, Nat.cast_sub hδ] at tt
      have aa : ((a * s : ℕ) : ℤ) = (N : ℤ) - H := by exact_mod_cast as
      push_cast at aa
      push_cast [Nat.cast_sub jW]
      linear_combination tt - aa + cutZ
  rw [read1, read2]
  ring

/-- The fitted regular period through the last old score, including the exact pulse.
Earlier equations are polarized at their own strictly earlier totals; only the last
equation uses the local pulse cancellation. -/
theorem reverse_fitted_regular_period_at_pulse
    {F G : Diagram} {N H δ Q t D q₀ p l : ℕ} {h : Coequal F G N}
    {X Y : ℕ → ℕ → HField} {A : ℤ → HField}
    (data : Entry h (N - H) N Q t D q₀)
    (LD : LeadingData h (N - H) N p l A) (pQ : p ∣ Q)
    (low : 2 * Q + p ≤ N - H) (hH : H ≤ N)
    (pre : Prepared h (N - H) Q p X Y)
    {s v W τ σ : ℕ} (s0 : 0 < s) (v0 : 0 < v) (vs : v < s)
    (hδ : δ ≤ H) (cut : H - δ = W * s + v)
    (divisor : directPrefixDivisor X (N - H) p (H - δ) = s)
    {l' γ R d : ℤ} (split : RegularSplit s N ((N : ℤ) - N) v l' τ σ R γ)
    (hprefix : (((N - H) / s + W : ℕ) : ℤ) ≤ R)
    (grid0 : ∀ a : ℤ, tabC Y N 0 a ≠ 0 → d ∣ a)
    {f : ℤ → HField} (odd : ∀ a, f (δ - a) = -f a)
    (period : ∀ a b, d ∣ a - b → f a = f b) (dN : d ∣ (N : ℤ))
    (profile : ∀ a : ℤ, 0 ≤ a → a ≤ N → tabX X N δ 0 a = f a)
    {i : ℤ} (il : l' - ((N : ℤ) - σ) / s ≤ i)
    (ih : i + 1 ≤ ((N : ℤ) - τ) / s) :
    table Y N v s τ 0 (i + 1) = table Y N v s τ 0 i := by
  let m := N - H
  let a := m / s
  let S := prefixScoreExponents X m s W
  let H₀ := l' - ((N : ℤ) - σ) / s
  let V := table Y N v s τ
  have facts := arrayFacts data pre
  have sp : s ∣ p := by rw [← divisor]; exact Nat.gcd_dvd_left _ _
  have sm : s ∣ m := sp.trans LD.p_dvd
  have as : a * s = m := Nat.div_mul_cancel sm
  have hcut : H - δ ≤ (W + 1) * s := by rw [cut, Nat.add_mul, one_mul]; omega
  have gen : (S.gcd id).gcd (p / s) = 1 :=
    prefixScoreExponents_generate s0 sm hcut facts.X_skew facts.X_row facts.X_below divisor
  have localEq : ∀ w ≤ W, ∀ y i g : ℕ, 0 < y →
      y * s + (i * s + τ) + g = N + v + (m / s + w) * s →
      ¬s ∣ τ → ¬s ∣ g → y * s ≤ N → i * s + τ ≤ N → g ≤ N →
      ∑ j ∈ range (w + 1), score X (m / s) s j y *
        (table Y N v s τ (w - j) i -
          table Y N v s τ (w - j) ((i : ℤ) + y - (m / s : ℕ) - j)) = 0 := by
    intro w wW y i g y0 total nτ ng yN iN gN
    by_cases last : w = W
    · subst w
      exact reverse_pulse_table_equation facts hH hδ s0 v0 vs divisor sm cut
        grid0 odd period dN profile total nτ ng yN iN gN
    · have hw : w < W := by omega
      apply table_equation_regular facts as s0 vs y0 _ total nτ ng yN iN gN
      intro u u' fit ne
      apply directPrefixDivisor_grid facts.X_skew divisor _ ne
      have wbound : (a + w) * s + v < m + (H - δ) := by
        rw [Nat.add_mul, as, cut]
        have hmul := Nat.mul_lt_mul_of_pos_right hw s0
        omega
      omega
  have eqs := regular_fitted_equations_of_local data LD pQ low (Nat.sub_le N H) pre
    s0 sp split hprefix localEq
  have lists := regular_lists_of_fitted_equations data LD pQ low (Nat.sub_le N H) pre
    s0 sp split hprefix eqs
  have per : Function.Periodic (tableExt V H₀ (p / s) 0) ((S.gcd id).gcd (p / s) : ℕ) := by
    apply periodic_gcd (tableExt_periodic V H₀ (p / s) 0) S
    intro y hy x
    obtain ⟨j, jW, bound, active⟩ := mem_prefixScoreExponents.mp hy
    have z := (lists j jW).2 j le_rfl (m / s + j - y) (x + y)
    rw [Nat.sub_self] at z
    have eqx : x + y + ((m / s + j - y : ℕ) : ℤ) - (m / s : ℕ) - j = x := by
      rw [Nat.cast_sub bound]
      push_cast
      ring
    rw [eqx] at z
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left active)
  have agree := (lists 0 (Nat.zero_le W)).1
  have step := fitted_step agree per (by simpa using il) (by simpa [gen] using ih) (by positivity)
  simpa only [gen, Nat.cast_one] using step

/-- The fitted period in the reverse coordinates, on a regular pair of actual
off-grid exponents. -/
theorem reverse_tabC_regular_period_at_pulse
    {F G : Diagram} {N H δ Q t D q₀ p l : ℕ} {h : Coequal F G N}
    {X Y : ℕ → ℕ → HField} {A : ℤ → HField}
    (data : Entry h (N - H) N Q t D q₀)
    (LD : LeadingData h (N - H) N p l A) (pQ : p ∣ Q)
    (low : 2 * Q + p ≤ N - H) (hH : H ≤ N)
    (pre : Prepared h (N - H) Q p X Y)
    {s v W : ℕ} (s0 : 0 < s) (v0 : 0 < v) (vs : v < s)
    (hδ : δ ≤ H) (cut : H - δ = W * s + v)
    (divisor : directPrefixDivisor X (N - H) p (H - δ) = s)
    (room : (N - H) / s + W ≤ N / s)
    {d : ℤ} (grid0 : ∀ a : ℤ, tabC Y N 0 a ≠ 0 → d ∣ a)
    {f : ℤ → HField} (odd : ∀ a, f (δ - a) = -f a)
    (period : ∀ a b, d ∣ a - b → f a = f b) (dN : d ∣ (N : ℤ))
    (profile : ∀ a : ℤ, 0 ≤ a → a ≤ N → tabX X N δ 0 a = f a)
    {z : ℤ} (z0 : 0 ≤ z) (zN : z + s ≤ (N : ℤ) - v)
    (off1 : ¬(s : ℤ) ∣ (N : ℤ) - z - s)
    (off2 : ¬(s : ℤ) ∣ z + v) :
    tabC Y N v (z + s) = tabC Y N v z := by
  let b := ((N : ℤ) - z - s).toNat
  let c := (z + v).toNat
  let i := b / s
  let j := c / s
  let τ := b % s
  let σ := c % s
  let R := N / s
  let γ := N % s
  let q := i + j + 1
  have bz : (b : ℤ) = (N : ℤ) - z - s := Int.toNat_of_nonneg (by omega)
  have cz : (c : ℤ) = z + v := Int.toNat_of_nonneg (by omega)
  have bN : b + s ≤ N := by omega
  have cN : c + s ≤ N := by omega
  have total : b + c + s = N + v := by omega
  have bs : i * s + τ = b := by simpa only [i, τ, Nat.mul_comm] using Nat.div_add_mod b s
  have cs : j * s + σ = c := by simpa only [j, σ, Nat.mul_comm] using Nat.div_add_mod c s
  have Ns : R * s + γ = N := by simpa only [R, γ, Nat.mul_comm] using Nat.div_add_mod N s
  have τs : τ < s := Nat.mod_lt _ s0
  have σs : σ < s := Nat.mod_lt _ s0
  have γs : γ < s := Nat.mod_lt _ s0
  have τ0 : 0 < τ := Nat.pos_of_ne_zero fun hz => off1 (by
    rw [← bz]
    exact_mod_cast (Nat.dvd_of_mod_eq_zero hz))
  have σ0 : 0 < σ := Nat.pos_of_ne_zero fun hz => off2 (by
    rw [← cz]
    exact_mod_cast (Nat.dvd_of_mod_eq_zero hz))
  have qtot : N + v = q * s + τ + σ := by
    dsimp only [q]
    rw [Nat.add_mul, Nat.add_mul, one_mul]
    omega
  have sz : (0 : ℤ) < s := by exact_mod_cast s0
  have split : RegularSplit s N ((N : ℤ) - N) v q τ σ R γ :=
    { s_pos := sz
      v0 := Int.natCast_nonneg _
      vs := by exact_mod_cast vs
      e0 := by omega
      es := by rwa [sub_self]
      γ0 := Int.natCast_nonneg _
      γs := by exact_mod_cast γs
      total := by rw [sub_self, add_zero]; exact_mod_cast Ns.symm
      split := by exact_mod_cast qtot
      τ0 := by exact_mod_cast τ0
      τs := by exact_mod_cast τs
      σ0 := by exact_mod_cast σ0
      σs := by exact_mod_cast σs }
  have jc : (j : ℤ) + 1 ≤ ((N : ℤ) - σ) / s := by
    apply (Int.le_ediv_iff_mul_le sz).2
    have eq : ((j : ℤ) + 1) * s + σ = c + s := by
      exact_mod_cast (show (j + 1) * s + σ = c + s by rw [Nat.add_mul, one_mul]; omega)
    omega
  have il : (q : ℤ) - ((N : ℤ) - σ) / s ≤ i := by dsimp only [q]; push_cast; omega
  have ih : (i : ℤ) + 1 ≤ ((N : ℤ) - τ) / s := by
    apply (Int.le_ediv_iff_mul_le sz).2
    have eq : ((i : ℤ) + 1) * s + τ = b + s := by
      exact_mod_cast (show (i + 1) * s + τ = b + s by rw [Nat.add_mul, one_mul]; omega)
    omega
  have step := reverse_fitted_regular_period_at_pulse data LD pQ low hH pre s0 v0 vs hδ
    cut divisor split (by exact_mod_cast room) grid0 odd period dN profile il ih
  have read₀ := table_eq_entry Y bs (show b + (c + s) = N + v + 0 * s by omega)
  have read₁ := table_eq_entry Y (show (i + 1) * s + τ = b + s by
    rw [Nat.add_mul, one_mul]; omega) (show b + s + c = N + v + 0 * s by omega)
  rw [Nat.cast_add, Nat.cast_one] at read₁
  rw [read₁, read₀] at step
  unfold tabC zent
  rw [show (N : ℤ) - (z + s) = b by omega, show z + s + v = (c + s : ℕ) by omega,
    show (N : ℤ) - z = (b + s : ℕ) by omega, ← cz]
  simpa only [← Nat.cast_add, Int.natCast_nonneg, and_self, ite_true, Int.toNat_natCast]
    using step.symm

end SkewExistenceAyb.AfterChange
