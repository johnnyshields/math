/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.MinWeight
import SkewExistenceAyb.CyclicPass.SmallRegularLag
import SkewExistenceAyb.LagMarker.Subst
import SkewExistenceAyb.Layers.WholeLayerAnchor

/-!
# The actual vertical zero in the equal-head argument

The positive-cost points in the short rows are ruled out by the minimum weight and the
intrinsic least period of the grade-zero list.  The diagonal and the strict side are handled
separately; no value on an omitted joint pair is identified with zero.
-/

namespace SkewExistenceAyb.CyclicPass

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Layers SkewExistenceAyb.Shifted
open PowerSeries (coeff)

/-- A shift not divisible by the actual least period of grade zero has delay zero.
The minimum therefore kills any off-`p` carrier at a cost below `n`. -/
theorem small_regular_zero_delay {X W : ℕ → ℕ → HField} {N p n d u c : ℕ}
    (hm : MinWeight (carrierList X N) W n p)
    (hd : listPeriod (W 0) = d) (hu : u < n)
    (hc : ¬ p ∣ c) (hshift : ¬ p ∣ c + u) (hdelay : ¬ d ∣ c + u) :
    carrierList X N u c = 0 := by
  by_contra hx
  have per := hm u c hu.le hx hc hshift 0 (by omega)
  apply hdelay
  rw [← hd]
  exact listPeriod_dvd (W 0) per

/-- On the rows `D+j`, every actual normalized column from `D` onward vanishes.
The strict side, leading diagonal, and positive-cost strip use respectively strict
`p`-support, visible `d`-support, and the delay-zero minimum. -/
theorem small_regular_zero_strip {X W : ℕ → ℕ → HField} {N p n d D j c : ℕ}
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (leading : ∀ a, a ≤ N → X a (N - a) ≠ 0 → d ∣ a)
    (skX : ∀ a b, X a b = -X b a)
    (hm : MinWeight (carrierList X N) W n p) (hd : listPeriod (W 0) = d)
    (hD : 0 < D) (hdD : d ∣ D) (hj : 0 < j) (hjd : j < d)
    (hjn : j < n) (hrp : D + j < p) (hrN : D + j ≤ N)
    (hcD : D ≤ c) (hcN : c ≤ N) : X (D + j) (N - c) = 0 := by
  have offd : ¬ d ∣ D + j := by
    intro h
    have hjdiv : d ∣ j := by
      have := Nat.dvd_sub h hdD
      simpa using this
    exact (Nat.not_dvd_of_pos_of_lt hj hjd) hjdiv
  have offp : ¬ p ∣ D + j := Nat.not_dvd_of_pos_of_lt (by omega) hrp
  rcases lt_trichotomy c (D + j) with h | h | h
  · have hcpos : 0 < c := by omega
    have hcp : c < p := by omega
    have cOff : ¬ p ∣ c := Nat.not_dvd_of_pos_of_lt hcpos hcp
    have hz := small_regular_zero_delay hm hd (u := D + j - c) (c := c)
      (by omega) cOff (by simpa [show c + (D + j - c) = D + j by omega] using offp)
      (by simpa [show c + (D + j - c) = D + j by omega] using offd)
    unfold carrierList at hz
    rw [show c + (D + j - c) = D + j by omega, skX] at hz
    exact neg_eq_zero.mp hz
  · subst c
    by_contra hne
    exact offd (leading (D + j) hrN hne)
  · by_contra hne
    have hdiv := (strict (D + j) (N - c) (by omega) hne).1
    exact offp hdiv

/-- Strict `p`-support together with the leading `d`-support gives the visible `d`-grid
when `d ∣ p`.  Only actual entries in the visible triangle are addressed. -/
theorem small_regular_visible_grid {X : ℕ → ℕ → HField} {N p d : ℕ}
    (hdp : d ∣ p)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (leading : ∀ a, a ≤ N → X a (N - a) ≠ 0 → d ∣ a) :
    ∀ a c, ¬ d ∣ a → a ≤ c → c ≤ N → X a (N - c) = 0 := by
  intro a c ha hac hc
  by_contra hne
  rcases hac.eq_or_lt with h | h
  · subst c
    exact ha (leading a hc hne)
  · exact ha (hdp.trans ((strict a (N - c) (by omega) hne).1))

/-- The numerical hypotheses of the exceptional case give precisely the row bounds needed
above: all rows lie below `p` and each positive cost lies below `n`. -/
theorem small_regular_exception_bounds {p n d D i t j : ℕ}
    (hi : i < d) (hn : 2 * n ≤ p) (h2 : 2 * d ≤ p)
    (place : i + n = D + t) (htn : t < n) (hj : j ≤ t) :
    D + j < p ∧ j < n := by omega

/-- The requested literal substituted vertical zero, from the minimum and actual least
period, on the paper's exceptional numerical range. -/
theorem small_regular_vertical {F G : Diagram} {N p n d D i t : ℕ}
    (h : Coequal F G N) {φ : PowerSeries HField} {W : ℕ → ℕ → HField}
    (strict : ∀ a b, a + b < N → substXY φ (ent h.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (leading : ∀ a, a ≤ N → substXY φ (ent h.xM) a (N - a) ≠ 0 → d ∣ a)
    (hm : MinWeight (carrierList (substXY φ (ent h.xM)) N) W n p)
    (hd : listPeriod (W 0) = d) (hD : 0 < D) (hdD : d ∣ D)
    (hi : i < d) (hn : 2 * n ≤ p) (h2 : 2 * d ≤ p)
    (place : i + n = D + t) (htn : t < n) (htd : t < d) (hfit : D + t ≤ N) :
    ∀ j, 0 < j → j ≤ t → substXY φ (ent h.xM) (D + j) (N - D) = 0 := by
  intro j hj hjt
  obtain ⟨hp, hnj⟩ := small_regular_exception_bounds hi hn h2 place htn hjt
  exact small_regular_zero_strip strict leading (substXY_skew φ (ent h.xM) h.ent_skew)
    hm hd hD hdD hj (lt_of_le_of_lt hjt htd) hnj hp (by omega) le_rfl (by omega)

/-- Strict `p`-support gives the true last-column property at a lag `D<p`. -/
theorem small_regular_last_column {X : ℕ → ℕ → HField} {N p D : ℕ}
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (hD : 0 < D) (hDp : D < p) : ∀ a < N - D, X D a = 0 := by
  intro a ha
  by_contra hn
  exact (Nat.not_dvd_of_pos_of_lt hD hDp) ((strict D a (by omega) hn).1)

/-- With no earlier raw entries, the first-coefficient theorem locates the nonzero
lag pivot at the terminal column.  The true lag is supplied as agreement below `D`
and disagreement at `D`; no pivot nonvanishing is assumed. -/
theorem small_regular_pivot {F G : Diagram} {N p D : ℕ}
    (h : Coequal F G N) {φ : PowerSeries HField}
    (hD : 0 < D) (hDN : D ≤ N) (hDp : D < p)
    (low : ∀ i < D, uA h.left i = uA h.right i)
    (ne : uA h.left D ≠ uA h.right D)
    (h0 : PowerSeries.constantCoeff φ = 0) (h1 : PowerSeries.coeff 1 φ = 1)
    (strict : ∀ a b, a + b < N → substXY φ (ent h.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b) :
    substXY φ (ent h.xM) D (N - D) ≠ 0 ∧
      ∀ a < N - D, substXY φ (ent h.xM) D a = 0 := by
  have last := small_regular_last_column strict hD hDp
  have rect := LagMarker.rect_of_subst h (m := D) (r := D) hD le_rfl le_rfl hDN low h0 h1
    (fun i _ hi hiD _ _ => by omega) last
  have rawlast : ∀ a < N - D, ent h.xM D a = 0 := fun a ha => rect.1 D le_rfl a ha
  have ht : ¬ IsTranslate F G := fun ht => ne (congrFun
    (uA_congr h.left h.right (h.span_left.trans h.span_right.symm)
      fun k hk => words_of_isTranslate h.left ht hk) D)
  obtain ⟨l, _, _, _, _, llo, ⟨a, hla, _, simple⟩, _⟩ :=
    first_coefficient h.left h.right h.span_left h.span_right ht
  have hlD : l = D := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have equal := low l hlt
      have dn := dh_ne_zero_of_simple simple
      rw [equal, sub_self, dh_zero] at dn
      exact dn rfl
    · exact ne (llo D hgt)
  subst l
  have ratio : coeff D (uS h.right * (uS h.left)⁻¹) = uA h.right D - uA h.left D := by
    have e1 : coeff D (uS h.right * (uS h.left)⁻¹) =
        coeff D ((uS h.right - uS h.left) * (uS h.left)⁻¹) := by
      rw [sub_mul, PowerSeries.mul_inv_cancel _ (constantCoeff_uS h.left), map_sub,
        PowerSeries.coeff_one, ite_eq_right (by omega), sub_zero]
    rw [e1, PowerSeries.coeff_mul, sum_eq_single (D, 0)]
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, uS, uS,
        PowerSeries.constantCoeff_mk, uA_zero, inv_one, mul_one, map_sub, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk]
    · intro q hq hne
      rw [HasAntidiagonal.mem_antidiagonal] at hq
      have hq1 : q.1 < D := by
        have hq2 : q.2 ≠ 0 := fun z => hne (Prod.ext (show q.1 = D by omega) z)
        omega
      rw [map_sub, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, low q.1 hq1, sub_self,
        zero_mul]
    · intro hbad
      exact absurd (HasAntidiagonal.mem_antidiagonal.mpr (add_zero D)) hbad
  have top : ∀ a : ℕ+, D < (a : ℕ) → dh a (uA h.right D - uA h.left D) = 0 := by
    intro a ha
    by_cases hN : (a : ℕ) ≤ N
    · have zl := zlog_sub h hD low
      rw [← ratio, dh_row h a hN hDN hD (zl D (by omega))]
      apply Finset.sum_eq_zero
      intro b hb
      have hb' := Finset.mem_range.mp hb
      rw [rawlast b (by omega), zero_mul]
    · rw [dh_sub, dh_uA h.right (by rw [h.span_right]; omega),
        dh_uA h.left (by rw [h.span_left]; omega), sub_zero]
  have haD : (a : ℕ) = D := by
    by_contra hne
    have hgt : D < (a : ℕ) := by omega
    exact (dh_ne_zero_of_simple simple) (top a hgt)
  have dhD := dh_ne_zero_of_simple simple
  have eq := (row_of_letters h hD hDN hD hDN low top).2 a haD
  rw [eq] at dhD
  exact ⟨by rwa [rect.2.1], last⟩

/-- The exceptional physical input bundle: both the pivot and its last-column property,
the divisibility of the true lag by the visible grid, and all vertical tests. -/
theorem small_regular_pivot_and_vertical {F G : Diagram} {N p n d D i t : ℕ}
    (h : Coequal F G N) {φ : PowerSeries HField} {W : ℕ → ℕ → HField}
    (hD : 0 < D) (low : ∀ k < D, uA h.left k = uA h.right k)
    (ne : uA h.left D ≠ uA h.right D)
    (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (strict : ∀ a b, a + b < N → substXY φ (ent h.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (leading : ∀ a, a ≤ N → substXY φ (ent h.xM) a (N - a) ≠ 0 → d ∣ a)
    (hm : MinWeight (carrierList (substXY φ (ent h.xM)) N) W n p)
    (hd : listPeriod (W 0) = d)
    (hi : i < d) (hn : 2 * n ≤ p) (h2 : 2 * d ≤ p)
    (place : i + n = D + t) (htn : t < n) (htd : t < d) (hfit : D + t ≤ N) :
    substXY φ (ent h.xM) D (N - D) ≠ 0 ∧
      (∀ a < N - D, substXY φ (ent h.xM) D a = 0) ∧ d ∣ D ∧
      ∀ j, 0 < j → j ≤ t → substXY φ (ent h.xM) (D + j) (N - D) = 0 := by
  have hp : D + t < p := (small_regular_exception_bounds hi hn h2 place htn le_rfl).1
  obtain ⟨pivot, last⟩ := small_regular_pivot h hD (by omega) (by omega) low ne h0 h1 strict
  have hdD := leading D (by omega) pivot
  exact ⟨pivot, last, hdD,
    small_regular_vertical h strict leading hm hd hD hdD hi hn h2 place htn htd hfit⟩

/-- Exceptional small regular carrier zero, conditional only on the explicitly named actual
proper-opening comparison in addition to the physical equal-head data. -/
theorem small_regular_exceptional_zero {F G : Diagram} {N p n d D i t Q : ℕ}
    (h : Coequal F G N) {φ : PowerSeries HField} {W : ℕ → ℕ → HField}
    (hD : 0 < D) (low : ∀ k < D, uA h.left k = uA h.right k)
    (ne : uA h.left D ≠ uA h.right D)
    (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (strict : ∀ a b, a + b < N → substXY φ (ent h.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (leading : ∀ a, a ≤ N → substXY φ (ent h.xM) a (N - a) ≠ 0 → d ∣ a)
    (hm : MinWeight (carrierList (substXY φ (ent h.xM)) N) W n p)
    (hd : listPeriod (W 0) = d) (hdp : d ∣ p)
    (hi : i < d) (hn : 2 * n ≤ p) (h2 : 2 * d ≤ p)
    (place : i + n = D + t) (ht : 0 < t) (htn : t < n) (htd : t < d)
    (hfit : D + t ≤ N) (hDQ : D < Q)
    (opening : ∀ j, 0 < j → j ≤ t →
      (∀ k, 2 ≤ k → k ≤ j → coeff k φ = 0) →
      ∃ (P Z : Diagram) (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z),
        span P = span Z ∧
        (∀ k, 0 < k → k < j → coeff k (uS hZ * (uS hP)⁻¹) = 0) ∧
        coeff j (uS hZ * (uS hP)⁻¹) = -((Q : HField) * coeff (j + 1) φ)) :
    carrierList (substXY φ (ent h.xM)) N n i = 0 := by
  obtain ⟨pivot, last, hdD, vertical⟩ :=
    small_regular_pivot_and_vertical h hD low ne h0 h1 strict leading hm hd hi hn h2
      place htn htd hfit
  have grid := small_regular_visible_grid hdp strict leading
  obtain ⟨_, rows⟩ := small_regular_marker_grid h hD hdD htd hDQ low ne h0 h1 grid
    pivot last vertical opening
  exact small_regular_carrier_zero h (fun _ _ => rfl)
    (substXY_skew φ (ent h.xM) h.ent_skew) (by omega) place (rows t ht le_rfl).2

end SkewExistenceAyb.CyclicPass
