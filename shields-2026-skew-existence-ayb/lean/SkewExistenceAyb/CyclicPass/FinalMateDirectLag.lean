/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMateIndependent
import SkewExistenceAyb.CyclicPass.FinalTinyMixed
import SkewExistenceAyb.History.FlatTangent

/-!
# Physical caps at the localized direct lag

For the remaining stationary-mate case of `eq:terminal-weight`, the actual row
has `D = Lₙ` and the transverse entry is at cost `u < n < D`. The raw first
row is the response of two real coequal caps, before undoing any substitution.
-/

namespace SkewExistenceAyb.CyclicPass

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Coefficient
  SkewExistenceAyb.Layers SkewExistenceAyb.Shifted
open PowerSeries (coeff)

/-- The width-zero cap intersection follows from the true lag and strict support. In
particular its construction does not require the common substitution to be flat. -/
theorem final_direct_lag_caps {F G : Diagram} {N p D : ℕ}
    (h : Coequal F G N) {φ : PowerSeries HField} (D0 : 0 < D) (DN : D ≤ N) (Dp : D < p)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    (φ0 : PowerSeries.constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (strict : ∀ a b, a + b < N → substXY φ (ent h.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b) :
    GaussUnit (ent h.xM D (N - D)) ∧
      ∃ (P Z : Diagram) (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z),
        span P = D ∧ span Z = D ∧ cellSchur P = cellSchur Z ∧
        ∀ j < D, ent h.xM D (N - D + j) =
          ent h.xM D (N - D) * coeff j (uS hZ * (uS hP)⁻¹) := by
  obtain ⟨pivot, last⟩ := small_regular_pivot h D0 DN Dp low ne φ0 φ1 strict
  exact LagMarker.lag_caps_subst h D0 le_rfl (by omega) low ne φ0 φ1
    (fun i _ hi hiD _ _ => by omega) pivot last

/-- The localized carrier is exactly the transformed input quotient of the two
actual caps, multiplied by the genuine lag pivot. This finite form includes all
substitution terms and does not suppose flatness at any positive offset. -/
theorem final_direct_lag_cap_sum {F G : Diagram} {N p D u : ℕ}
    (h : Coequal F G N) {φ : PowerSeries HField}
    (D0 : 0 < D) (DN : D ≤ N) (Dp : D < p) (uD : u < D)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    (φ0 : PowerSeries.constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (strict : ∀ a b, a + b < N → substXY φ (ent h.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b) :
    ∃ (P Z : Diagram) (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z),
      span P = D ∧ span Z = D ∧ cellSchur P = cellSchur Z ∧
      GaussUnit (ent h.xM D (N - D)) ∧
      substXY φ (ent h.xM) D (N - D + u) = ent h.xM D (N - D) *
        ∑ j ∈ range (u + 1),
          powC φ (N - D + u) (N - D + j) * coeff j (uS hZ * (uS hP)⁻¹) := by
  obtain ⟨unit, P, Z, hP, hZ, sP, sZ, coeq, cap⟩ :=
    final_direct_lag_caps h D0 DN Dp low ne φ0 φ1 strict
  obtain ⟨_, last⟩ := small_regular_pivot h D0 DN Dp low ne φ0 φ1 strict
  have rect := LagMarker.rect_of_subst h (m := D) (r := D) D0 le_rfl le_rfl DN low φ0 φ1
    (fun i _ hi hiD _ _ => by omega) last
  refine ⟨P, Z, hP, hZ, sP, sZ, coeq, unit, ?_⟩
  rw [final_independent_subst_lag_row h φ φ0 φ1 D0 DN (by omega) low,
    show N - D + u + 1 = (N - D) + (u + 1) by omega, sum_range_add]
  have base : ∑ a ∈ range (N - D), powC φ (N - D + u) a * ent h.xM D a = 0 := by
    apply sum_eq_zero
    intro a ha
    rw [rect.1 D le_rfl a (mem_range.mp ha), mul_zero]
  rw [base, zero_add, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [cap j (by have := mem_range.mp hj; omega)]
  ring

/-- No private positive carrier at cost `j` can occur if the earlier-period lcm
fails to divide `j`. The skew mate is used to price the cost itself. -/
theorem final_direct_lag_forbidden_cost {X W : ℕ → ℕ → HField} {N p n j r : ℕ}
    (skX : ∀ a b, X a b = -X b a) (pN : p ∣ N)
    (periodP : ∀ z a, W z (a + p) = W z a)
    (minimum : MinWeight (carrierList X N) W n p)
    (hj : j ≤ n) (fit : r + j ≤ N) (roff : ¬ p ∣ r) (soff : ¬ p ∣ r + j)
    (forbid : ¬ periodLCM (fun z => listPeriod (W z)) (n - j) ∣ j) :
    carrierList X N j r = 0 := by
  by_contra nz
  have Lp := actual_periodLCM_dvd W (n - j) p (fun z _ => periodP z)
  exact forbid (carrier_two_axes skX pN Lp minimum rfl hj fit roff soff nz).2

/-- The diagonal of the normalized carrier is supported on `Lₙ`. -/
theorem final_direct_lag_diagonal {X W : ℕ → ℕ → HField} {N p n D i : ℕ}
    (pN : p ∣ N) (Dp : D ∣ p) (hD : D = periodLCM (fun z => listPeriod (W z)) n)
    (minimum : MinWeight (carrierList X N) W n p) (iN : i ≤ N) (off : ¬ D ∣ i) :
    X i (N - i) = 0 := by
  by_contra nz
  have ip : ¬ p ∣ i := fun h => off (Dp.trans h)
  have comp : ¬ p ∣ N - i := by
    intro hc
    apply ip
    simpa [Nat.sub_sub_self iN] using Nat.dvd_sub pN hc
  have a : carrierList X N 0 (N - i) ≠ 0 := by
    simpa [carrierList, Nat.sub_sub_self iN] using nz
  have h := carrier_dvd minimum _ (actual_periodLCM_dvd W) (Nat.zero_le n) a comp
    (by simpa using comp)
  simp only [Nat.sub_zero, Nat.add_zero, ← hD] at h
  apply off
  simpa [Nat.sub_sub_self iN] using Nat.dvd_sub (Dp.trans pN) h

/-- The actual visible and far marker strips follow at all offsets strictly below `D`.
The diagonal is cleared by the age-zero minimum, not by an assumed final grid. -/
theorem final_direct_lag_marker_strips {X W : ℕ → ℕ → HField} {N p n D s : ℕ}
    (pN : p ∣ N) (Dp : D ∣ p) (hs : s < D)
    (hD : D = periodLCM (fun z => listPeriod (W z)) n)
    (minimum : MinWeight (carrierList X N) W n p)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b) :
    (∀ i c, D < i → i ≤ D + s → i ≤ c → c ≤ N → X i (N - c) = 0) ∧
      ∀ y, D < y → y ≤ D + s → y + D ≤ N → X (y + D) (N - (y + D)) = 0 := by
  have off : ∀ i, D < i → i ≤ D + s → ¬ D ∣ i := by
    intro i hi is div
    exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega) : ¬ D ∣ i - D)
      (Nat.dvd_sub div (dvd_refl D))
  constructor
  · intro i c hi is ic cN
    rcases ic.lt_or_eq with lt | rfl
    · by_contra nz
      exact off i hi is (Dp.trans (strict i (N - c) (by omega) nz).1)
    · exact final_direct_lag_diagonal pN Dp hD minimum cN (off i hi is)
  · intro y hy ys fit
    apply final_direct_lag_diagonal pN Dp hD minimum fit
    intro d
    apply off y hy ys
    simpa using Nat.dvd_sub d (dvd_refl D)

/-- At every forbidden cost both true transverse and vertical marker entries are zero.
All four exponent reads are private since the width is below `D ≤ p/2`. -/
theorem final_direct_lag_marker_pair {X W : ℕ → ℕ → HField} {N p n D j : ℕ}
    (skX : ∀ a b, X a b = -X b a) (pN : p ∣ N)
    (periodP : ∀ z a, W z (a + p) = W z a)
    (minimum : MinWeight (carrierList X N) W n p)
    (two : 2 * D ≤ p) (fit : D + j ≤ N) (jD : j < D) (jn : j ≤ n)
    (forbid : ¬ periodLCM (fun z => listPeriod (W z)) (n - j) ∣ j) :
    X D (N - D + j) = 0 ∧ X (D + j) (N - D) = 0 := by
  have dp : ¬ p ∣ D := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have qp : ¬ p ∣ D - j := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have vp : ¬ p ∣ D + j := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have dp' := off_axis_box_reflect pN (b := D) (by omega) dp
  have qp' := off_axis_box_reflect pN (b := D - j) (by omega) qp
  have vp' := off_axis_box_reflect pN (b := D + j) fit vp
  constructor
  · have e := final_direct_lag_forbidden_cost skX pN periodP minimum jn
      (r := N - D) (by omega) dp' (by simpa [show N - (D - j) = N - D + j by omega] using qp') forbid
    simpa [carrierList, show N - (N - D) = D by omega] using e
  · have e := final_direct_lag_forbidden_cost skX pN periodP minimum jn
      (r := N - (D + j)) (by omega) vp' (by simpa [show N - (D + j) + j = N - D by omega] using dp') forbid
    simpa [carrierList, show N - (N - (D + j)) = D + j by omega,
      show N - (D + j) + j = N - D by omega] using e

/-- Both physical tests are paid through any prefix of forbidden positive costs. Thus the
substitution and the true lag-row response are flat through that prefix. -/
theorem final_direct_lag_prefix {F G : Diagram} {N p n D s : ℕ}
    (h : Coequal F G N) {φ : PowerSeries HField} {W : ℕ → ℕ → HField}
    (D0 : 0 < D) (pN : p ∣ N) (Dp : D ∣ p) (two : 2 * D ≤ p)
    (fit : D + s ≤ N) (hs : s < D) (sn : s ≤ n)
    (hD : D = periodLCM (fun z => listPeriod (W z)) n)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    (φ0 : PowerSeries.constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (periodP : ∀ z a, W z (a + p) = W z a)
    (strict : ∀ a b, a + b < N → substXY φ (ent h.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (minimum : MinWeight (carrierList (substXY φ (ent h.xM)) N) W n p)
    (forbid : ∀ j, 0 < j → j ≤ s → ¬ periodLCM (fun z => listPeriod (W z)) (n - j) ∣ j) :
    (∀ t, 2 ≤ t → t ≤ s + 1 → coeff t φ = 0) ∧
      ∀ j, 0 < j → j ≤ s → ent h.xM D (N - D + j) = 0 ∧
        (∀ a ≤ N, ent h.xM (D + j) a = 0) ∧
        ∀ a ≤ N, substXY φ (ent h.xM) (D + j) a = 0 := by
  obtain ⟨vis, far⟩ := final_direct_lag_marker_strips pN Dp hs hD minimum strict
  obtain ⟨pivot, last⟩ := small_regular_pivot h D0 (by omega) (by omega) low ne φ0 φ1 strict
  have tests : ∀ j, 0 < j → j ≤ s →
      substXY φ (ent h.xM) D (N - D + j) = 0 ∧
      substXY φ (ent h.xM) (D + j) (N - D) = 0 := by
    intro j j0 js
    exact final_direct_lag_marker_pair (substXY_skew φ (ent h.xM) h.ent_skew) pN periodP minimum
      two (by omega) (by omega) (by omega) (forbid j j0 js)
  simpa using LagMarker.lag_marker_tests_subst h (J₀ := 0) D0 D0 hs low ne φ0 φ1
    (by simpa using vis) (by simpa using pivot) (by simpa using last) (by simpa using far)
    (fun j j0 js => by simpa using (tests j j0 js).2)
    (fun j j0 js => by simpa using (tests j j0 js).1)

/-- A nonzero transverse coefficient, after the angle is cleared, forces a genuine
first cap discrepancy. Its cost is allowed by the terminal-weight divisibility and
is strictly below half the span of the caps. -/
theorem final_direct_lag_cap_candidate {F G : Diagram} {N p n D u : ℕ}
    (h : Coequal F G N) {φ : PowerSeries HField} {W : ℕ → ℕ → HField}
    (pN : p ∣ N) (two : 2 * D ≤ p) (fit : D + u ≤ N)
    (u0 : 0 < u) (hu : u < n) (un : n < D)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    (φ0 : PowerSeries.constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (flat : ∀ t, 2 ≤ t → t ≤ u + 1 → coeff t φ = 0)
    (periodP : ∀ z a, W z (a + p) = W z a)
    (strict : ∀ a b, a + b < N → substXY φ (ent h.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (minimum : MinWeight (carrierList (substXY φ (ent h.xM)) N) W n p)
    (active : substXY φ (ent h.xM) D (N - D + u) ≠ 0) :
    ∃ (P Z : Diagram) (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z) (s : ℕ),
      span P = D ∧ span Z = D ∧ cellSchur P = cellSchur Z ∧
      coeff u (uS hZ * (uS hP)⁻¹) ≠ 0 ∧
      0 < s ∧ s ≤ u ∧ 2 * s < D ∧ periodLCM (fun z => listPeriod (W z)) (n - s) ∣ s ∧
      coeff s (uS hZ * (uS hP)⁻¹) ≠ 0 ∧
      ∀ j, 0 < j → j < s → coeff j (uS hZ * (uS hP)⁻¹) = 0 := by
  classical
  obtain ⟨unit, P, Z, hP, hZ, sP, sZ, coeq, cap⟩ :=
    final_direct_lag_caps h (by omega) (by omega) (by omega) low ne φ0 φ1 strict
  obtain ⟨_, last⟩ := small_regular_pivot h (by omega) (by omega) (by omega) low ne φ0 φ1 strict
  have rect := LagMarker.rect_of_subst h (m := D) (r := D) (by omega) le_rfl le_rfl
    (by omega) low φ0 φ1 (fun i _ hi hiD _ _ => by omega) last
  have rawlast : ∀ a < N - D, ent h.xM D a = 0 := fun a ha => rect.1 D le_rfl a ha
  have read : ∀ j, 0 < j → j ≤ u →
      substXY φ (ent h.xM) D (N - D + j) = ent h.xM D (N - D + j) := by
    intro j j0 ju
    have eq := transverse_entry h (D := D) (m := D) (by omega) (by omega)
      j0 low rawlast φ0 φ1 (fun t t2 tj => flat t t2 (by omega))
    simpa [flat (j + 1) (by omega) (by omega)] using eq
  let R := uS hZ * (uS hP)⁻¹
  have top : coeff u R ≠ 0 := by
    intro zero
    change coeff u (uS hZ * (uS hP)⁻¹) = 0 at zero
    exact active (by rw [read u u0 le_rfl, cap u (by omega), zero, mul_zero])
  have ex : ∃ j, 0 < j ∧ j ≤ u ∧ coeff j R ≠ 0 := ⟨u, u0, le_rfl, top⟩
  let s := Nat.find ex
  obtain ⟨s0, su, nz⟩ := Nat.find_spec ex
  have early : ∀ j, 0 < j → j < s → coeff j R = 0 := by
    intro j j0 js
    by_contra ne
    exact (Nat.find_min ex js) ⟨j0, by omega, ne⟩
  have half := final_tiny_coequal_first_half hP hZ sP sZ coeq s0 early nz
  refine ⟨P, Z, hP, hZ, s, sP, sZ, coeq, top, s0, su, half, ?_, nz, early⟩
  by_contra forb
  have zero := (final_direct_lag_marker_pair (substXY_skew φ (ent h.xM) h.ent_skew)
    pN periodP minimum two (by omega) (by omega) (by omega) forb).1
  have rawzero := (read s s0 su).symm.trans zero
  rw [cap s (by omega)] at rawzero
  exact nz ((mul_eq_zero.mp rawzero).resolve_left unit.ne_zero)

/-- Once the original holder has paid the angle, the branch `D ≤ 2 L_(n-u)` is
impossible: the first cap cost is at least `L_(n-u)` but below `D/2`. -/
theorem final_direct_lag_half_exit {F G : Diagram} {N p n D u : ℕ}
    (h : Coequal F G N) {φ : PowerSeries HField} {W : ℕ → ℕ → HField}
    (pN : p ∣ N) (two : 2 * D ≤ p) (fit : D + u ≤ N)
    (u0 : 0 < u) (hu : u < n) (un : n < D)
    (border : D ≤ 2 * periodLCM (fun z => listPeriod (W z)) (n - u))
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    (φ0 : PowerSeries.constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (flat : ∀ t, 2 ≤ t → t ≤ u + 1 → coeff t φ = 0)
    (periodP : ∀ z a, W z (a + p) = W z a)
    (strict : ∀ a b, a + b < N → substXY φ (ent h.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (minimum : MinWeight (carrierList (substXY φ (ent h.xM)) N) W n p) :
    substXY φ (ent h.xM) D (N - D + u) = 0 := by
  by_contra active
  obtain ⟨_, _, _, _, s, _, _, _, _, s0, su, half, div, _, _⟩ :=
    final_direct_lag_cap_candidate h pN two fit u0 hu un low ne φ0 φ1 flat periodP strict
      minimum active
  have incl := periodLCM_mono (fun z => listPeriod (W z)) (by omega : n - u ≤ n - s)
  have le := Nat.le_of_dvd s0 (incl.trans div)
  omega

/-- The visible `D`-grid, not the final `p`-grid, is sufficient to clear the angle
through every cost below the true lag. The genuine holder is the original first
opening at `Q`, and either direct word can be the holder. -/
theorem final_direct_lag_exact_holder_flat {F G : Diagram} {N m p n D Q : ℕ}
    (h : Coequal F G N) {φ : PowerSeries HField} {W : ℕ → ℕ → HField}
    (Nm : N = m + p) (p0 : 0 < p) (pN : p ∣ N)
    (Q0 : 0 < Q) (Qm : Q < m) (pQ : p ∣ Q)
    (D0 : 0 < D) (Dp : D ∣ p) (hD : D = periodLCM (fun z => listPeriod (W z)) n)
    (rawBelow : VanishesBelow (ent h.xM) N m)
    (active : ent h.xM Q (m - Q) ≠ 0)
    (first : ∀ i < Q, ent h.xM i (m - i) = 0)
    (noWide : ∀ a e, h.Covers Q p a e → e ≤ Q + p)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    (φ0 : PowerSeries.constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (strict : ∀ a b, a + b < N → substXY φ (ent h.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (minimum : MinWeight (carrierList (substXY φ (ent h.xM)) N) W n p) :
    ∀ t, 2 ≤ t → t ≤ D → coeff t φ = 0 := by
  let Z := substXY φ (ent h.xM)
  have lower : ∀ a b, a + b < m → Z a b = 0 := by
    intro a b hab
    unfold Z substXY
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro j hj
    have := mem_range.mp hi
    have := mem_range.mp hj
    rw [rawBelow i j (by omega) (by omega) (by omega), mul_zero]
  have grid : ∀ a b, a + b ≤ N → Z a b ≠ 0 → D ∣ a ∧ D ∣ b := by
    intro a b fit nz
    by_cases lt : a + b < N
    · exact ⟨Dp.trans (strict a b lt nz).1, Dp.trans (strict a b lt nz).2⟩
    have da : D ∣ a := by
      by_contra off
      apply nz
      rw [show b = N - a by omega]
      exact final_direct_lag_diagonal pN Dp hD minimum (by omega) off
    exact ⟨da, by simpa [show N - a = b by omega] using Nat.dvd_sub (Dp.trans pN) da⟩
  have weights : 2 * Q < m := by
    have mq : Q ≤ m - Q := by
      by_contra lt
      apply active
      have z := first (m - Q) (by omega)
      rw [show m - (m - Q) = Q by omega] at z
      rw [h.ent_skew, z, neg_zero]
    by_contra no
    have eq : m - Q = Q := by omega
    have skew := h.ent_skew Q Q
    rw [eq] at active
    apply active
    linear_combination skew / 2
  have pM : p ∣ m := by
    simpa [show N - p = m by omega] using Nat.dvd_sub pN (dvd_refl p)
  obtain ⟨l, pl, _, cover, exactWidth, _⟩ := h.width Nm p0 rawBelow
    Q0 Qm (by simpa [diagList, ite_eq_left Qm.le] using active)
    (fun i hi => by simpa [diagList, ite_eq_left (by omega : i ≤ m)] using first i hi)
  have lp : l = p := by have := noWide Q (Q + l) cover; omega
  subst l
  have DN : D ≤ p := Nat.le_of_dvd p0 Dp
  rcases cover.1 with hF | hG
  · obtain ⟨A, I⟩ := exists_itemOf h.left hF (by rw [h.span_left]; exact cover.2.1)
    rw [show Q + p - Q = p by omega] at I
    exact History.flat_of_exact_width h I Nm Q0 weights D0 DN (Dp.trans pQ) (Dp.trans pM)
      exactWidth active low ne φ0 φ1 (fun _ _ => rfl) lower grid
  · obtain ⟨A, I⟩ := exists_itemOf h.right hG (by rw [h.span_right]; exact cover.2.1)
    rw [show Q + p - Q = p by omega] at I
    have swap : ∀ a b, -Z a b = substXY φ (ent h.swap.xM) a b := by
      intro a b
      unfold Z substXY
      simp only [h.ent_swap, mul_neg, sum_neg_distrib]
    refine History.flat_of_exact_width (X := fun a b => -Z a b) h.swap I Nm Q0 weights
      D0 DN (Dp.trans pQ) (Dp.trans pM) (fun a e c => exactWidth a e ⟨c.1.symm, c.2⟩)
      (by rw [h.ent_swap]; exact neg_ne_zero.mpr active) (fun i hi => (low i hi).symm) ne.symm
      φ0 φ1 swap (fun a b ab => by rw [lower a b ab, neg_zero]) ?_
    intro a b ab nz
    exact grid a b ab (fun c => nz (by rw [c, neg_zero]))

/-- The vertical mate of the surviving transverse coefficient is paid by genuine
full-window probes at the *small* carrier `D`. This uses `K ∤ u`, not `K ∣ u`. -/
theorem final_direct_lag_vertical {X W : ℕ → ℕ → HField} {N p n D u : ℕ}
    (skX : ∀ a b, X a b = -X b a) (pN : p ∣ N) (D0 : 0 < D) (two : 2 * D ≤ p)
    (wide : 4 * p ≤ N) (nD : n < D)
    (periodP : ∀ z a, W z (a + p) = W z a)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (positive : PositiveBox X W N p n u)
    (KD : listPeriod (W (n - u)) ∣ D) (Ku : ¬ listPeriod (W (n - u)) ∣ u) :
    X (D + u) (N - D) = 0 := by
  by_contra nz
  have off : ¬ p ∣ D := Nat.not_dvd_of_pos_of_lt D0 (by omega)
  have m : carrierList X N u D ≠ 0 := by
    simpa [carrierList, skX (N - D) (D + u)] using nz
  have aD := admissible_of_strict strict pN (i := D) (by omega) (Or.inr off)
  have front : ∀ b < p, W (n - u) (b + (D + u)) = W (n - u) b := by
    intro b bp
    have priv : b = 0 ∨ ¬ p ∣ b := by
      by_cases b0 : b = 0
      · exact Or.inl b0
      · exact Or.inr (Nat.not_dvd_of_pos_of_lt (by omega) bp)
    have ab := admissible_of_strict strict pN (i := b) (by omega) priv
    have t := positive D b aD ab (Or.inr off) priv (by omega)
    simpa only [Nat.add_assoc] using (sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left m)).symm
  have period : ∀ b, W (n - u) (b + (D + u)) = W (n - u) b := by
    intro b
    have left := periodic_mul (periodP (n - u)) (b / p) (b % p + (D + u))
    have right := periodic_mul (periodP (n - u)) (b / p) (b % p)
    rw [show b % p + (D + u) + b / p * p = b % p + p * (b / p) + (D + u) by ac_rfl,
      Nat.mod_add_div] at left
    rw [Nat.mul_comm (b / p) p, Nat.mod_add_div] at right
    exact left.trans ((front _ (Nat.mod_lt _ (by omega))).trans right.symm)
  exact Ku ((Nat.dvd_add_right KD).mp (listPeriod_dvd _ period))

/-- The current vertical payment can be upgraded to vanishing of the whole real
row `D+u` by the lag marker. This is separate from, and does not set to zero,
the transverse entry of row `D`. -/
theorem final_direct_lag_vertical_rows {F G : Diagram} {N p n D u : ℕ}
    (h : Coequal F G N) {φ : PowerSeries HField} {W : ℕ → ℕ → HField}
    (pN : p ∣ N) (D0 : 0 < D) (Dp : D ∣ p) (two : 2 * D ≤ p) (wide : 4 * p ≤ N)
    (u0 : 0 < u) (hu : u < n) (nD : n < D)
    (hD : D = periodLCM (fun z => listPeriod (W z)) n)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    (φ0 : PowerSeries.constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (flat : ∀ t, 2 ≤ t → t ≤ u + 1 → coeff t φ = 0)
    (periodP : ∀ z a, W z (a + p) = W z a)
    (strict : ∀ a b, a + b < N → substXY φ (ent h.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (minimum : MinWeight (carrierList (substXY φ (ent h.xM)) N) W n p)
    (positive : PositiveBox (substXY φ (ent h.xM)) W N p n u)
    (Ku : ¬ listPeriod (W (n - u)) ∣ u) :
    (∀ a ≤ N, ent h.xM (D + u) a = 0) ∧
      ∀ a ≤ N, substXY φ (ent h.xM) (D + u) a = 0 := by
  have KD : listPeriod (W (n - u)) ∣ D := by
    rw [hD]
    exact period_dvd_periodLCM _ (by omega)
  have test := final_direct_lag_vertical (substXY_skew φ (ent h.xM) h.ent_skew)
    pN D0 two wide nD periodP strict positive KD Ku
  obtain ⟨vis, far⟩ := final_direct_lag_marker_strips pN Dp (by omega : u < D) hD minimum strict
  obtain ⟨pivot, last⟩ := small_regular_pivot h D0 (by omega) (by omega) low ne φ0 φ1 strict
  have step := LagMarker.lag_marker_vertical_subst h (J₀ := 0) D0 D0 u0
    (by omega : u < D) low ne φ0 φ1 (by simpa using vis) (by simpa using pivot)
    (by simpa using last) (by simpa using far) (fun t ht tj => flat t ht (by omega))
    (by simpa using test)
  exact step.2 (flat (u + 1) (by omega) le_rfl)

/-- In the exact-width equal-head geometry, the localized branch
`D ≤ 2 L_(n-u)` is ruled out without a separate flatness hypothesis or an
opposite-reading owner at the cost `u`. -/
theorem final_direct_lag_original_holder_exit {F G : Diagram} {N m p n D Q u : ℕ}
    (h : Coequal F G N) {φ : PowerSeries HField} {W : ℕ → ℕ → HField}
    (Nm : N = m + p) (p0 : 0 < p) (pN : p ∣ N)
    (Q0 : 0 < Q) (Qm : Q < m) (pQ : p ∣ Q)
    (Dp : D ∣ p) (two : 2 * D ≤ p) (fit : D + u ≤ N)
    (u0 : 0 < u) (hu : u < n) (un : n < D)
    (hD : D = periodLCM (fun z => listPeriod (W z)) n)
    (border : D ≤ 2 * periodLCM (fun z => listPeriod (W z)) (n - u))
    (rawBelow : VanishesBelow (ent h.xM) N m)
    (active : ent h.xM Q (m - Q) ≠ 0)
    (first : ∀ i < Q, ent h.xM i (m - i) = 0)
    (noWide : ∀ a e, h.Covers Q p a e → e ≤ Q + p)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    (φ0 : PowerSeries.constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (periodP : ∀ z a, W z (a + p) = W z a)
    (strict : ∀ a b, a + b < N → substXY φ (ent h.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (minimum : MinWeight (carrierList (substXY φ (ent h.xM)) N) W n p) :
    substXY φ (ent h.xM) D (N - D + u) = 0 := by
  have flat := final_direct_lag_exact_holder_flat h Nm p0 pN Q0 Qm pQ (by omega) Dp hD rawBelow
    active first noWide low ne φ0 φ1 strict minimum
  exact final_direct_lag_half_exit h pN two fit u0 hu un border low ne φ0 φ1
    (fun t t2 tu => flat t t2 (by omega)) periodP strict minimum

end SkewExistenceAyb.CyclicPass
