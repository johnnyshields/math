/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.AfterChange.ReverseOverrunMixedClear
import SkewExistenceAyb.AfterChange.MeasuredPreChange

/-! # Earlier fitted partner transport at a reverse overrun

Positive old costs have strictly pre-pulse partner grades. The zero-cost
leading comparison is kept separately, because its partner is at the tested
last total and cannot be inferred from strictly earlier measurements.
-/
namespace SkewExistenceAyb.AfterChange

open Finset SkewExistenceAyb
open SkewGluing (Diagram)
open SkewExistenceAyb.History SkewExistenceAyb.Boxes SkewExistenceAyb.Induction
open private eq_of_fitted_steps from SkewExistenceAyb.AfterChange.MeasuredPreChange

/-- Every retained carrier entry shifts its opposite partner by a multiple of
the actual counted prefix divisor, not merely by a multiple of `L`. -/
theorem overrun_old_shift_dvd {X : ℕ → ℕ → HField} {N H δ p P w : ℕ}
    (hH : H ≤ N) (_hδ : δ ≤ H)
    (skew : ∀ a b, X a b = -X b a)
    (divisor : directPrefixDivisor X (N - H) p (H - δ) = P)
    (wold : w < H - δ) {i : ℤ} (ne : tabX X N H w i ≠ 0) :
    (P : ℤ) ∣ i - H + w := by
  unfold tabX zent at ne
  split_ifs at ne with fit
  · have bound : ((N : ℤ) - i).toNat + (i + w - H).toNat <
        (N - H) + (H - δ) := by omega
    have d := (directPrefixDivisor_grid skew divisor bound ne).2
    have cast : (P : ℤ) ∣ ((i + w - H).toNat : ℤ) := by exact_mod_cast d
    rw [Int.toNat_of_nonneg fit.2] at cast
    convert cast using 1
    ring
  · exact (ne rfl).elim

/-- A largest active carrier cost on the literal strict prefix supplies the
site-specific bound required by the overrun arithmetic. -/
theorem overrun_active_cost_bounded {X : ℕ → ℕ → HField} {N H δ U : ℕ}
    (hH : H ≤ N) (hδ : δ ≤ H)
    (greatest : ∀ a b, a ≤ N → b ≤ N → a + b < N - δ → X a b ≠ 0 →
      a + b ≤ N - H + U) :
    ∀ w < H - δ, ∀ i : ℤ, tabX X N H w i ≠ 0 → w ≤ U := by
  intro w wold i ne
  unfold tabX zent at ne
  split_ifs at ne with fit
  · have total : ((N : ℤ) - i).toNat + (i + w - H).toNat = N - H + w := by omega
    have bound := greatest _ _ (by omega) (by omega) (by omega) ne
    omega
  · exact (ne rfl).elim

/-- One complete old `L`-class in a period of length `M*L`, using only
positive representatives and keeping its residue fixed. -/
theorem overrun_complete_class_bounds {L M b : ℕ} [NeZero M]
    (_L0 : 0 < L) (b0 : 0 < b) (bL : b ≤ L) :
    ∀ z : ZMod M, 0 < b + z.val * L ∧ b + z.val * L ≤ M * L ∧
      ((b + z.val * L : ℕ) : ZMod L) = b := by
  intro z
  have zM := z.val_lt
  refine ⟨by omega, ?_, ?_⟩
  · nlinarith
  · simp

/-- Sufficient direct fitting bounds for every representative and its shifted
partner. A failed margin is not replaced by an assertion on padded positions. -/
theorem overrun_complete_class_direct_fit {N L M b grade : ℕ} [NeZero M]
    (L0 : 0 < L) (b0 : 0 < b) (bL : b ≤ L) (shift : ℤ)
    (low : -(b : ℤ) ≤ shift) (leftFit : M * L + grade ≤ N)
    (rightFit : (M * L : ℤ) + shift + grade ≤ N) :
    ∀ z : ZMod M,
      0 ≤ ((b + z.val * L : ℕ) : ℤ) ∧
      ((b + z.val * L : ℕ) : ℤ) + grade ≤ N ∧
      0 ≤ ((b + z.val * L : ℕ) : ℤ) + shift ∧
      ((b + z.val * L : ℕ) : ℤ) + shift + grade ≤ N := by
  intro z
  obtain ⟨pos, upper, -⟩ := overrun_complete_class_bounds L0 b0 bL z
  have upper' : ((b + z.val * L : ℕ) : ℤ) ≤ M * L := by exact_mod_cast upper
  have pos' : (b : ℤ) ≤ ((b + z.val * L : ℕ) : ℤ) := by exact_mod_cast (Nat.le_add_right b _)
  have left' : ((M * L + grade : ℕ) : ℤ) ≤ N := by exact_mod_cast leftFit
  push_cast at left'
  omega

/-- A positive retained old cost has a positive partner grade strictly before
the pulse. The maximum-active-cost hypothesis is needed for positivity. -/
theorem overrun_positive_old_partner_bounds {U r H δ L w : ℕ}
    (_hδ : δ ≤ H) (_old : U < H - δ) (pulse : H - δ < U + r)
    (_last : U + r < H) (r0 : 0 < r) (_L0 : 0 < L)
    (sL : U + r - (H - δ) < L)
    (wold : w < H - δ) (w0 : 0 < w) (wU : w ≤ U) (Lw : L ∣ w) :
    0 < U + r - w ∧ U + r - w < H - δ ∧ U + r - w < U + r := by
  have Lw' : L ≤ w := Nat.le_of_dvd w0 Lw
  omega

/-- The leading cost is exceptional: its partner is the tested total itself,
not a strictly pre-pulse grade. -/
theorem overrun_leading_partner_grade {U r H δ : ℕ}
    (_old : U < H - δ) (pulse : H - δ < U + r) :
    H - δ + (U + r - (H - δ)) = U + r ∧ H - δ < U + r := by omega

/-- The full fitted transport at one mixed lift. Positive old costs use
earlier comparisons at their own grades; the zero-cost leading comparison is
an explicit separate input at the tested total. Since each actual shift is a
multiple of the counted divisor `P`, no unjustified `L`-period is used. -/
theorem overrun_fitted_transport_of_comparisons
    {X Y : ℕ → ℕ → HField} {N H δ U r L p P i M : ℕ}
    [NeZero L] [NeZero M] (hH : H ≤ N) (hδ : δ ≤ H)
    (old : U < H - δ) (pulse : H - δ < U + r) (last : U + r < H)
    (r0 : 0 < r) (sL : U + r - (H - δ) < L)
    (skew : ∀ a b, X a b = -X b a)
    (divisor : directPrefixDivisor X (N - H) p (H - δ) = P) (LP : L ∣ P)
    (Lm : L ∣ N - H)
    (activeMax : ∀ w < H - δ, tabX X N H w i ≠ 0 → w ≤ U)
    (site : ZMod M → ℤ)
    (earlierCompare : ∀ w, 0 < w → w < H - δ → tabX X N H w i ≠ 0 →
      0 < U + r - w → U + r - w < H - δ → ∀ z,
      (P : ℤ) ∣ (site z + i - H + w) - site z →
      tabC Y N (U + r - w) (site z) = tabC Y N (U + r - w) (site z + i - H + w))
    (leadingCompare : tabX X N H 0 i ≠ 0 → ∀ z,
      (P : ℤ) ∣ (site z + i - H) - site z →
      tabC Y N (U + r) (site z) = tabC Y N (U + r) (site z + i - H)) :
    ∀ w ∈ range (H - δ), tabX X N H w i ≠ 0 →
      ∃ f : ZMod M → HField, ∃ shift : ZMod M,
        ∀ z, tabC Y N (H - δ + (U + r - (H - δ)) - w) (site z) = f z ∧
          tabC Y N (H - δ + (U + r - (H - δ)) - w)
            (site z + i - H + w) = f (z + shift) := by
  intro w hw ne
  have wold := mem_range.mp hw
  have wU := activeMax w wold ne
  have pshift : (P : ℤ) ∣ (i : ℤ) - H + w :=
    overrun_old_shift_dvd hH hδ skew divisor wold ne
  have grade : H - δ + (U + r - (H - δ)) - w = U + r - w := by omega
  let f : ZMod M → HField := fun z => tabC Y N (U + r - w) (site z)
  refine ⟨f, 0, fun z => ⟨?_, ?_⟩⟩
  · simp only [grade, f]
  · have pd : (P : ℤ) ∣ (site z + i - H + w) - site z := by
      convert pshift using 1
      ring
    have equal : tabC Y N (U + r - w) (site z) =
        tabC Y N (U + r - w) (site z + i - H + w) := by
      by_cases zero : w = 0
      · subst w
        simpa only [Nat.sub_zero, Nat.cast_zero, add_zero] using
          leadingCompare ne z (by simpa using pd)
      · have grid := reverse_overrun_old_grid_of_counted hH hδ skew divisor LP
        have Lw := overrun_old_cost_grid hH hδ Lm grid wold ne
        have bounds := overrun_positive_old_partner_bounds hδ old pulse last r0 (NeZero.pos L)
          sL wold (Nat.pos_of_ne_zero zero) wU Lw
        exact earlierCompare w (Nat.pos_of_ne_zero zero) wold ne bounds.1 bounds.2.1 z pd
    simp only [grade, f, add_zero]
    exact equal.symm

/-- Consequently the old products have zero mean whenever both actual fitted
comparisons above are available. -/
theorem overrun_old_mean_of_comparisons
    {X Y : ℕ → ℕ → HField} {N H δ U r L p P i M : ℕ}
    [NeZero L] [NeZero M] (hH : H ≤ N) (hδ : δ ≤ H)
    (old : U < H - δ) (pulse : H - δ < U + r) (last : U + r < H)
    (r0 : 0 < r) (sL : U + r - (H - δ) < L)
    (skew : ∀ a b, X a b = -X b a)
    (divisor : directPrefixDivisor X (N - H) p (H - δ) = P) (LP : L ∣ P)
    (Lm : L ∣ N - H)
    (activeMax : ∀ w < H - δ, tabX X N H w i ≠ 0 → w ≤ U)
    (site : ZMod M → ℤ)
    (earlierCompare : ∀ w, 0 < w → w < H - δ → tabX X N H w i ≠ 0 →
      0 < U + r - w → U + r - w < H - δ → ∀ z,
      (P : ℤ) ∣ (site z + i - H + w) - site z →
      tabC Y N (U + r - w) (site z) = tabC Y N (U + r - w) (site z + i - H + w))
    (leadingCompare : tabX X N H 0 i ≠ 0 → ∀ z,
      (P : ℤ) ∣ (site z + i - H) - site z →
      tabC Y N (U + r) (site z) = tabC Y N (U + r) (site z + i - H)) :
    ∑ z : ZMod M, ∑ w ∈ range (H - δ), tabX X N H w i *
      (tabC Y N (H - δ + (U + r - (H - δ)) - w) (site z) -
        tabC Y N (H - δ + (U + r - (H - δ)) - w) (site z + i - H + w)) = 0 := by
  exact overrun_old_mean_of_fitted_transport site
    (overrun_fitted_transport_of_comparisons hH hδ old pulse last r0 sL skew divisor LP Lm
      activeMax site earlierCompare leadingCompare)

/-- The measured old band gives a comparison between any two fitting points in
one `P`-class, retaining the simultaneous-class omission when it occurs. -/
theorem overrun_earlier_band_comparison
    {F G : Diagram} {N H p P Q t D q₀ l v W C : ℕ}
    {h : Coequal F G N} {X Y : ℕ → ℕ → HField} {A : ℤ → HField}
    (data : Entry h (N - H) N Q t D q₀)
    (LD : LeadingData h (N - H) N p l A)
    (pQ : p ∣ Q) (low : 2 * Q + p ≤ N - H)
    (pre : Prepared h (N - H) Q p X Y) (hH : H ≤ N)
    (v0 : 0 < v) (vP : v < P) (room : (N - H) / P + W ≤ N / P)
    (last : W * P + v < C) (cut : C ≤ (W + 1) * P)
    (divisor : directPrefixDivisor X (N - H) p C = P)
    {x y : ℤ} (x0 : 0 ≤ x) (xN : x + v ≤ N) (y0 : 0 ≤ y) (yN : y + v ≤ N)
    (dvd : (P : ℤ) ∣ y - x)
    (safe : (P : ℤ) ∣ (H : ℤ) + v → ¬(P : ℤ) ∣ x - H) :
    tabC Y N v x = tabC Y N v y := by
  have P0 : 0 < P := by omega
  have HP : (N : ℤ) - (N - H : ℕ) = H := by omega
  by_cases joint : (P : ℤ) ∣ (H : ℤ) + v
  · let f : ℤ → HField := fun z => if (P : ℤ) ∣ z - H then 0 else tabC Y N v z
    have step : ∀ z : ℤ, 0 ≤ z → z + P ≤ (N : ℤ) - v → f (z + P) = f z := by
      intro z z0 zN
      have eq : ((P : ℤ) ∣ z + P - H) ↔ (P : ℤ) ∣ z - H := by
        rw [show z + P - H = (z - H) + P by ring]
        exact dvd_add_self_right
      dsimp only [f]
      by_cases bad : (P : ℤ) ∣ z - H
      · simp only [ite_eq_left bad, ite_eq_left (eq.mpr bad)]
      · rw [ite_eq_right bad, ite_eq_right (fun c => bad (eq.mp c))]
        apply reverse_fitted_period_before_pulse data LD pQ low (Nat.sub_le N H) pre v0 vP
          room last cut divisor z0 (by omega)
        intro _
        rw [HP]
        exact bad
    have eq := eq_of_fitted_steps (P := (P : ℤ)) (M := (N : ℤ) - v)
      (by exact_mod_cast P0) step x0 (by omega) y0 (by omega) dvd
    have xoff := safe joint
    have yoff : ¬(P : ℤ) ∣ y - H := fun h' => xoff (by
      have e := h'.sub dvd
      convert e using 1
      ring)
    simpa only [f, ite_eq_right xoff, ite_eq_right yoff] using eq
  · apply eq_of_fitted_steps (P := (P : ℤ)) (M := (N : ℤ) - v)
      (by exact_mod_cast P0) ?_ x0 (by omega) y0 (by omega) dvd
    intro z z0 zN
    apply reverse_fitted_period_before_pulse data LD pQ low (Nat.sub_le N H) pre v0 vP
      room last cut divisor z0 (by omega)
    intro h'
    exfalso
    apply joint
    rwa [HP] at h'

/-- The same measured comparison, read by skew reflection when the reflected
pair is the one lying in the fitted interval. The reflected joint-class
condition remains explicit. -/
theorem overrun_earlier_band_reflected_comparison
    {F G : Diagram} {N H p P Q t D q₀ l v W C : ℕ}
    {h : Coequal F G N} {X Y : ℕ → ℕ → HField} {A : ℤ → HField}
    (data : Entry h (N - H) N Q t D q₀)
    (LD : LeadingData h (N - H) N p l A)
    (pQ : p ∣ Q) (low : 2 * Q + p ≤ N - H)
    (pre : Prepared h (N - H) Q p X Y) (hH : H ≤ N)
    (v0 : 0 < v) (vP : v < P) (room : (N - H) / P + W ≤ N / P)
    (last : W * P + v < C) (cut : C ≤ (W + 1) * P)
    (divisor : directPrefixDivisor X (N - H) p C = P)
    {x y : ℤ}
    (x0 : 0 ≤ (N : ℤ) - v - x) (xN : (N : ℤ) - v - x + v ≤ N)
    (y0 : 0 ≤ (N : ℤ) - v - y) (yN : (N : ℤ) - v - y + v ≤ N)
    (dvd : (P : ℤ) ∣ y - x)
    (safe : (P : ℤ) ∣ (H : ℤ) + v → ¬(P : ℤ) ∣ ((N : ℤ) - v - x) - H) :
    tabC Y N v x = tabC Y N v y := by
  have diff : (P : ℤ) ∣ ((N : ℤ) - v - y) - ((N : ℤ) - v - x) := by
    have e := dvd_neg.mpr dvd
    convert e using 1
    ring
  have eq := overrun_earlier_band_comparison data LD pQ low pre hH v0 vP room last cut
    divisor x0 xN y0 yN diff safe
  have skew := (arrayFacts data pre).Y_skew
  have sx := reverse_tabC_skew skew (N := N) (v := v) x
  have sy := reverse_tabC_skew skew (N := N) (v := v) y
  linear_combination sx - sy - eq

/-- Complete transport from the actual earlier fitted bands, with the one
simultaneous-class omission carried explicitly at each tested site. -/
theorem overrun_transport_from_earlier_bands
    {F G : Diagram} {N H δ U r L p P i M Q t D q₀ l : ℕ}
    {h : Coequal F G N} {X Y : ℕ → ℕ → HField} {A : ℤ → HField}
    [NeZero L] [NeZero M]
    (data : Entry h (N - H) N Q t D q₀)
    (LD : LeadingData h (N - H) N p l A)
    (pQ : p ∣ Q) (low : 2 * Q + p ≤ N - H)
    (pre : Prepared h (N - H) Q p X Y)
    (hH : H ≤ N) (hδ : δ ≤ H)
    (old : U < H - δ) (pulse : H - δ < U + r) (last : U + r < H)
    (r0 : 0 < r) (sL : U + r - (H - δ) < L)
    (divisor : directPrefixDivisor X (N - H) p (H - δ) = P) (LP : L ∣ P)
    (Lm : L ∣ N - H)
    (activeMax : ∀ w < H - δ, tabX X N H w i ≠ 0 → w ≤ U)
    (site : ZMod M → ℤ)
    (fitting : ∀ w, 0 < w → w < H - δ → tabX X N H w i ≠ 0 → ∀ z,
      (0 ≤ site z ∧ site z + (U + r - w : ℕ) ≤ N ∧
       0 ≤ site z + i - H + w ∧ site z + i - H + w + (U + r - w : ℕ) ≤ N ∧
       ((P : ℤ) ∣ (H : ℤ) + (U + r - w : ℕ) → ¬(P : ℤ) ∣ site z - H)) ∨
      (0 ≤ (N : ℤ) - (U + r - w : ℕ) - site z ∧
       (N : ℤ) - (U + r - w : ℕ) - site z + (U + r - w : ℕ) ≤ N ∧
       0 ≤ (N : ℤ) - (U + r - w : ℕ) - (site z + i - H + w) ∧
       (N : ℤ) - (U + r - w : ℕ) - (site z + i - H + w) + (U + r - w : ℕ) ≤ N ∧
       ((P : ℤ) ∣ (H : ℤ) + (U + r - w : ℕ) →
        ¬(P : ℤ) ∣ ((N : ℤ) - (U + r - w : ℕ) - site z) - H)))
    (bands : ∀ w, 0 < w → w < H - δ → tabX X N H w i ≠ 0 →
      ∃ W C, U + r - w < P ∧ (N - H) / P + W ≤ N / P ∧
        W * P + (U + r - w) < C ∧ C ≤ (W + 1) * P ∧
        directPrefixDivisor X (N - H) p C = P)
    (leadingCompare : tabX X N H 0 i ≠ 0 → ∀ z,
      (P : ℤ) ∣ (site z + i - H) - site z →
      tabC Y N (U + r) (site z) = tabC Y N (U + r) (site z + i - H)) :
    ∀ w ∈ range (H - δ), tabX X N H w i ≠ 0 →
      ∃ f : ZMod M → HField, ∃ shift : ZMod M,
        ∀ z, tabC Y N (H - δ + (U + r - (H - δ)) - w) (site z) = f z ∧
          tabC Y N (H - δ + (U + r - (H - δ)) - w)
            (site z + i - H + w) = f (z + shift) := by
  have facts := arrayFacts data pre
  apply overrun_fitted_transport_of_comparisons hH hδ old pulse last r0 sL facts.X_skew
    divisor LP Lm activeMax site ?_ leadingCompare
  intro w w0 wold ne grade0 _ z dvd
  obtain ⟨W, C, small, room, lastW, cut, div⟩ := bands w w0 wold ne
  rcases fitting w w0 wold ne z with ⟨x0, xN, y0, yN, safe⟩ | ⟨x0, xN, y0, yN, safe⟩
  · exact overrun_earlier_band_comparison data LD pQ low pre hH grade0 small room lastW cut div
      x0 xN y0 yN dvd safe
  · exact overrun_earlier_band_reflected_comparison data LD pQ low pre hH grade0 small room lastW cut div
      x0 xN y0 yN dvd safe

/-- In the measured small-grade range, the strictly earlier comparisons are
the actual pre-change theorem. The separate leading comparison at grade `U+r`
is still required if its carrier coefficient is nonzero. -/
theorem overrun_transport_from_measured_small_grades
    {F G : Diagram} {N H δ U r L p P i M Q t D q₀ l a g : ℕ}
    {h : Coequal F G N} {X Y : ℕ → ℕ → HField} {A : ℤ → HField}
    [NeZero L] [NeZero M]
    (data : Entry h (N - H) N Q t D q₀)
    (LD : LeadingData h (N - H) N p l A)
    (pQ : p ∣ Q) (low : 2 * Q + p ≤ N - H)
    (pre : Prepared h (N - H) Q p X Y)
    (hH : H ≤ N) (hδ : δ ≤ H)
    (old : U < H - δ) (pulse : H - δ < U + r) (last : U + r < H)
    (r0 : 0 < r) (sL : U + r - (H - δ) < L)
    (divisor : directPrefixDivisor X (N - H) p (H - δ) = P) (LP : L ∣ P)
    (Lm : L ∣ N - H) (gP : g ∣ P) (gH : g ∣ H) (ag : a ∣ g)
    (g0 : 0 < g) (gap : a + δ ≤ g)
    (activeMax : ∀ w < H - δ, tabX X N H w i ≠ 0 → w ≤ U)
    (small : ∀ w, 0 < w → w < H - δ → tabX X N H w i ≠ 0 → U + r - w < a)
    (site : ZMod M → ℤ)
    (fitting : ∀ w < H - δ, tabX X N H w i ≠ 0 → ∀ z,
      0 ≤ site z ∧ site z + (U + r - w : ℕ) ≤ N ∧
      0 ≤ site z + i - H + w ∧ site z + i - H + w + (U + r - w : ℕ) ≤ N)
    (leadingCompare : tabX X N H 0 i ≠ 0 → ∀ z,
      (P : ℤ) ∣ (site z + i - H) - site z →
      tabC Y N (U + r) (site z) = tabC Y N (U + r) (site z + i - H)) :
    ∀ w ∈ range (H - δ), tabX X N H w i ≠ 0 →
      ∃ f : ZMod M → HField, ∃ shift : ZMod M,
        ∀ z, tabC Y N (H - δ + (U + r - (H - δ)) - w) (site z) = f z ∧
          tabC Y N (H - δ + (U + r - (H - δ)) - w)
            (site z + i - H + w) = f (z + shift) := by
  have facts := arrayFacts data pre
  have dH : δ < H := by omega
  have div' : directPrefixDivisor X (N - H) p (N - (N - H) - δ) = P := by
    simpa only [Nat.sub_sub_self hH] using divisor
  have gH' : g ∣ N - (N - H) := by simpa only [Nat.sub_sub_self hH] using gH
  apply overrun_fitted_transport_of_comparisons hH hδ old pulse last r0 sL facts.X_skew
    divisor LP Lm activeMax site ?_ leadingCompare
  intro w w0 wold ne grade0 _ z dvd
  have ⟨x0, xN, y0, yN⟩ := fitting w wold ne z
  exact pre_change_period data LD pQ low (Nat.sub_le N H) pre div'
    (by simpa only [Nat.sub_sub_self hH] using dH) gP gH' ag g0 gap
    (U + r - w) grade0 (small w w0 wold ne) (site z) (site z + i - H + w)
    x0 xN y0 yN dvd

/-- Skewness gives the physical mirror of an older carrier entry at its own
cost, independently of any choice of periodic completion. -/
theorem overrun_old_carrier_mirror {K : Type*} [Field K] {X : ℕ → ℕ → K}
    {N H w : ℕ} (skew : ∀ a b, X a b = -X b a) (i : ℤ) :
    tabX X N H w ((N : ℤ) + H - w - i) = -tabX X N H w i := by
  unfold tabX
  rw [zent_skew skew]
  congr 2 <;> ring

/-- The older opposite partner also reflects at its own grade, including its
genuine padded endpoints. -/
theorem overrun_old_partner_mirror {K : Type*} [Field K] {Y : ℕ → ℕ → K}
    {N v : ℕ} (skew : ∀ a b, Y a b = -Y b a) (j : ℤ) :
    tabC Y N v ((N : ℤ) - v - j) = -tabC Y N v j := by
  have h := reverse_tabC_skew skew (N := N) (v := v) j
  linear_combination h

end SkewExistenceAyb.AfterChange
