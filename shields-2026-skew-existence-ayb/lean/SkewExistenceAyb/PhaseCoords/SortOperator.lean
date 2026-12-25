/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.PhaseCoords.Instantaneous

/-!
# The operator of `eq:sort-operator`

The algebra of `subsec:reverse-sort` after the two top predictions have been differentiated.
`sortOp b wA wB` is `M_b D_{wA} - D_{wB} M_b`.

* `sum_inverseSort`: with the four static forms `eq:four-static`, the summand of `eq:inverse-sort`
  is `eq:sort-operator`.
* `constant_subdiagonals`: if `eq:inverse-sort` vanishes identically in the static coefficients,
  every supported subdiagonal of `M_b D_{wA} - D_{wB} M_b` is constant (the two mixed derivatives).
* `sortOp_of_const`: constant lists kill every static term.
* `donor`: `eq:donor`, from the opposed free curve of the selected contribution.
-/

namespace SkewExistenceAyb.PhaseCoords

open PowerSeries Finset

variable {A : Type*} [CommRing A]

/-- The diagonal multiplication `D_w` by a list `w`. -/
noncomputable def diag (w : ℕ → ℤ) (x : PowerSeries A) : PowerSeries A :=
  mk fun n => (w n : A) * coeff n x

/-- `M_b D_{wA} - D_{wB} M_b`. -/
noncomputable def sortOp (b : PowerSeries A) (wA wB : ℕ → ℤ) (x : PowerSeries A) : PowerSeries A :=
  b * diag wA x - diag wB (b * x)

@[simp]
theorem coeff_diag (w : ℕ → ℤ) (x : PowerSeries A) (n : ℕ) :
    coeff n (diag w x) = (w n : A) * coeff n x := coeff_mk _ _

/-- The matrix of `sortOp`: its entry `(m, y)` is `b[m - y] (wA y - wB m)`. -/
theorem coeff_sortOp (b : PowerSeries A) (wA wB : ℕ → ℤ) (x : PowerSeries A) (m : ℕ) :
    coeff m (sortOp b wA wB x) =
      ∑ y ∈ range (m + 1), coeff (m - y) b * ((wA y : A) - wB m) * coeff y x := by
  rw [sortOp, map_sub, coeff_diag, mul_comm b, mul_comm b, coeff_mul, coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [coeff_diag]
  ring

/-- The column of `sortOp` applied to `P T ^ a`. -/
theorem coeff_sortOp_shift (b P : PowerSeries A) (wA wB : ℕ → ℤ) (a t : ℕ) :
    coeff (a + t) (sortOp b wA wB (P * X ^ a)) =
      ∑ n ∈ range (t + 1),
        coeff (t - n) b * ((wA (a + n) : A) - wB (a + t)) * coeff n P := by
  rw [coeff_sortOp, show a + t + 1 = a + (t + 1) by omega, sum_range_add]
  have : ∑ y ∈ range a,
      coeff (a + t - y) b * ((wA y : A) - wB (a + t)) * coeff y (P * X ^ a) = 0 :=
    sum_eq_zero fun y hy => by
      rw [mem_range] at hy
      rw [coeff_mul_X_pow', ite_eq_right (by omega : ¬a ≤ y), mul_zero]
  rw [this, zero_add]
  refine sum_congr rfl fun n _ => ?_
  rw [coeff_mul_X_pow', ite_eq_left (by omega : a ≤ a + n), Nat.add_sub_cancel_left,
    Nat.add_sub_add_left]

theorem coeff_sortOp_shift_of_lt (b P : PowerSeries A) (wA wB : ℕ → ℤ) {a m : ℕ} (h : m < a) :
    coeff m (sortOp b wA wB (P * X ^ a)) = 0 := by
  rw [coeff_sortOp]
  refine sum_eq_zero fun y hy => ?_
  rw [mem_range] at hy
  rw [coeff_mul_X_pow', ite_eq_right (by omega : ¬a ≤ y), mul_zero]

@[simp]
theorem sortOp_zero (b : PowerSeries A) (wA wB : ℕ → ℤ) : sortOp b wA wB 0 = 0 := by
  ext m
  rw [coeff_sortOp]
  simp

/-- A derivation that kills `b` commutes with `sortOp`. -/
theorem D_sortOp (d : Derivation ℤ A A) {b : PowerSeries A} (hb : ∀ i, d (coeff i b) = 0)
    (wA wB : ℕ → ℤ) (x : PowerSeries A) :
    D d (sortOp b wA wB x) = sortOp b wA wB (D d x) := by
  ext m
  rw [coeff_D, coeff_sortOp, coeff_sortOp, map_sum]
  refine sum_congr rfl fun y _ => ?_
  have hw : d ((wA y : A) - wB m) = 0 := by
    rw [map_sub, d.map_intCast, d.map_intCast, sub_self]
  rw [coeff_D, d.leibniz, d.leibniz, hb, hw]
  simp [mul_comm]

/-- **`eq:inverse-sort` is `eq:sort-operator`** on the four static forms `PF`, `b PF`, `Q Φ`,
`b Q Φ` of `eq:four-static` (on the words `A`, `B`, `B^*`, `A^*`): moving `b` across the
coefficient pairing. -/
theorem sum_inverseSort (b P F Q Φ : PowerSeries A) (wA wB : ℕ → ℤ) (h : ℕ) :
    ∑ i ∈ range (h + 1),
        ((wA i : A) * coeff i (P * F) * coeff (h - i) (b * (Q * Φ)) -
          (wB i : A) * coeff i (b * (P * F)) * coeff (h - i) (Q * Φ)) =
      coeff h (Q * Φ * sortOp b wA wB (P * F)) := by
  have pair : ∀ x y : PowerSeries A,
      ∑ i ∈ range (h + 1), coeff i x * coeff (h - i) y = coeff h (x * y) := fun x y => by
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [sum_sub_distrib]
  have h1 := pair (diag wA (P * F)) (b * (Q * Φ))
  have h2 := pair (diag wB (b * (P * F))) (Q * Φ)
  simp only [coeff_diag] at h1 h2
  rw [h1, h2, sortOp, ← map_sub]
  congr 1
  ring

/-- Constant lists kill `sortOp` through the horizon. -/
theorem sortOp_of_const (b x : PowerSeries A) {wA wB : ℕ → ℤ} {c : ℤ} {h : ℕ}
    (hc : ∀ i ≤ h, wA i = c ∧ wB i = c) {m : ℕ} (hm : m ≤ h) :
    coeff m (sortOp b wA wB x) = 0 := by
  rw [coeff_sortOp]
  refine sum_eq_zero fun y hy => ?_
  rw [mem_range] at hy
  rw [(hc y (by omega)).1, (hc m hm).2, sub_self, mul_zero, zero_mul]

theorem coeff_mul_of_vanishing {G W : PowerSeries A} {h : ℕ} (hW : ∀ m < h, coeff m W = 0) :
    coeff h (G * W) = constantCoeff G * coeff h W := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ',
    coeff_zero_eq_constantCoeff_apply, Nat.sub_zero,
    sum_eq_zero fun i hi => by
      rw [mem_range] at hi
      rw [hW _ (by omega : h - (i + 1) < h), mul_zero], zero_add]

/-! ### The two mixed derivatives -/

section Mixed

variable {ι : Type*} [DecidableEq ι]

/-- The left side of `eq:inverse-sort` in static coordinates: the contributions of the static
donors `γ ∈ Γ`, one for each residue class of ages, and the one possible selected contribution,
with coordinate `Φs` and true selected signal `Ps`.  Each class has its own two lists `wA γ`, `wB γ`
and its own last age `h γ`. -/
noncomputable def inverseSum (Γ : Finset ι) (b P Q : PowerSeries A) (F Φ : ι → PowerSeries A)
    (Φs Ps : PowerSeries A) (wA wB : ι → ℕ → ℤ) (h : ι → ℕ) (wAs wBs : ℕ → ℤ) (hs : ℕ) : A :=
  (∑ γ ∈ Γ, coeff (h γ) (Q * Φ γ * sortOp b (wA γ) (wB γ) (P * F γ))) +
    coeff hs (Q * Φs * sortOp b wAs wBs Ps)

/-- **The two mixed derivatives.**  Suppose `eq:inverse-sort` vanishes identically.  Let `γ₀` be a
donor and `j` a static argument that is not a donor, with `∂_j Φ_{γ₀}(F, K; 0) ≠ 0`; `δd` and `δj`
are the derivatives in the coefficients of these two arguments.  Every opposed coordinate obeys the
differentiation rule of `eq:instantaneous`, and nothing else depends on the two arguments.  Then on
every supported subdiagonal of `M_b D_{wA} - D_{wB} M_b` the entries do not change. -/
theorem constant_subdiagonals [IsDomain A] [CharZero A] {Γ : Finset ι}
    {b P Q Φs Ps Φs1 Φs2 : PowerSeries A} {F Φ Φ1 Φj Φ2 : ι → PowerSeries A}
    {wA wB : ι → ℕ → ℤ} {h : ι → ℕ} {wAs wBs : ℕ → ℤ} {hs : ℕ} {γ₀ : ι} (hγ : γ₀ ∈ Γ) {δd δj : ℕ →
        Derivation ℤ A A}
    (zero : inverseSum Γ b P Q F Φ Φs Ps wA wB h wAs wBs hs = 0)
    (db : ∀ l i, δd l (coeff i b) = 0) (jb : ∀ l i, δj l (coeff i b) = 0)
    (dP : ∀ l i, δd l (coeff i P) = 0) (jP : ∀ l i, δj l (coeff i P) = 0)
    (dQ : ∀ l i, δd l (coeff i Q) = 0) (jQ : ∀ l i, δj l (coeff i Q) = 0)
    (dPs : ∀ l i, δd l (coeff i Ps) = 0) (jPs : ∀ l i, δj l (coeff i Ps) = 0)
    (dF : ∀ γ ∈ Γ, Retimed (h γ₀ + 1) δd (F γ) (if γ = γ₀ then 1 else 0))
    (jF : ∀ γ ∈ Γ, Retimed (h γ₀ + 1) δj (F γ) 0)
    (dΦ : ∀ γ ∈ Γ, Retimed (h γ₀ + 1) δd (Φ γ) (Φ1 γ)) (jΦ : ∀ γ ∈ Γ, Retimed (h γ₀ + 1) δj (Φ γ)
        (Φj γ))
    (jΦ1 : ∀ γ ∈ Γ, Retimed (h γ₀ + 1) δj (Φ1 γ) (Φ2 γ))
    (dΦs : Retimed (h γ₀ + 1) δd Φs Φs1) (jΦs1 : Retimed (h γ₀ + 1) δj Φs1 Φs2)
    (P0 : constantCoeff P ≠ 0) (Q0 : constantCoeff Q ≠ 0) (Φ0 : constantCoeff (Φj γ₀) ≠ 0) :
    ∀ s, coeff s b ≠ 0 → ∀ a, a + 1 + s ≤ h γ₀ →
      wA γ₀ (a + 1) - wB γ₀ (a + 1 + s) = wA γ₀ a - wB γ₀ (a + s) := by
  -- the mixed derivative in `F γ₀ [a]` and `F j [l]`
  have mixed : ∀ a l, a < h γ₀ + 1 → l < h γ₀ + 1 →
      (∑ γ ∈ Γ, coeff (h γ) (X ^ (a + l) * (Q * Φ2 γ * sortOp b (wA γ) (wB γ) (P * F γ)))) +
        coeff hs (X ^ (a + l) * (Q * Φs2 * sortOp b wAs wBs Ps)) +
        coeff (h γ₀) (Q * Φj γ₀ * (X ^ l * sortOp b (wA γ₀) (wB γ₀) (P * X ^ a))) = 0 := by
    intro a l ha hl
    have dK : ∀ u v x, D (δd a) (sortOp b u v x) = sortOp b u v (D (δd a) x) :=
      fun u v => D_sortOp _ (db a) u v
    have jK : ∀ u v x, D (δj l) (sortOp b u v x) = sortOp b u v (D (δj l) x) :=
      fun u v => D_sortOp _ (jb l) u v
    have dQ0 : D (δd a) Q = 0 := by ext n; simp [dQ]
    have jQ0 : D (δj l) Q = 0 := by ext n; simp [jQ]
    have dP0 : D (δd a) P = 0 := by ext n; simp [dP]
    have jP0 : D (δj l) P = 0 := by ext n; simp [jP]
    have dPs0 : D (δd a) Ps = 0 := by ext n; simp [dPs]
    have jPs0 : D (δj l) Ps = 0 := by ext n; simp [jPs]
    have term : ∀ γ ∈ Γ, D (δj l) (D (δd a) (Q * Φ γ * sortOp b (wA γ) (wB γ) (P * F γ))) =
        X ^ (a + l) * (Q * Φ2 γ * sortOp b (wA γ) (wB γ) (P * F γ)) +
          (if γ = γ₀ then Q * Φj γ₀ * (X ^ l * sortOp b (wA γ₀) (wB γ₀) (P * X ^ a)) else 0) := by
      intro γ hγ'
      have e1 : D (δd a) (Q * Φ γ * sortOp b (wA γ) (wB γ) (P * F γ)) =
          Q * Φ γ * sortOp b (wA γ) (wB γ) (P * (X ^ a * if γ = γ₀ then 1 else 0)) +
            X ^ a * (Q * Φ1 γ * sortOp b (wA γ) (wB γ) (P * F γ)) := by
        simp only [D_mul, dK, dQ0, dP0, dF γ hγ' a ha, dΦ γ hγ' a ha, zero_mul, add_zero]
        ring
      have e2 : D (δj l) (Q * Φ γ * sortOp b (wA γ) (wB γ) (P * (X ^ a * if γ = γ₀ then 1 else 0)))
          =
          Q * (X ^ l * Φj γ) * sortOp b (wA γ) (wB γ) (P * (X ^ a * if γ = γ₀ then 1 else 0)) := by
        have : D (δj l) (if γ = γ₀ then (1 : PowerSeries A) else 0) = 0 := by
          split_ifs <;> simp
        simp only [D_mul (δj l), jK, jQ0, jP0, this, D_X_pow, jΦ γ hγ' l hl, zero_mul, mul_zero,
          add_zero, sortOp_zero]
        ring
      have e3 : D (δj l) (X ^ a * (Q * Φ1 γ * sortOp b (wA γ) (wB γ) (P * F γ))) =
          X ^ a * (Q * (X ^ l * Φ2 γ) * sortOp b (wA γ) (wB γ) (P * F γ)) := by
        simp only [D_mul (δj l), jK, jQ0, jP0, jF γ hγ' l hl, D_X_pow, jΦ1 γ hγ' l hl, zero_mul,
          mul_zero, add_zero, sortOp_zero]
        ring
      rw [e1, D_add, e2, e3, pow_add]
      split_ifs with c
      · rw [c, mul_one]
        ring
      · simp only [mul_zero, sortOp_zero]
        ring
    have sel : D (δj l) (D (δd a) (Q * Φs * sortOp b wAs wBs Ps)) =
        X ^ (a + l) * (Q * Φs2 * sortOp b wAs wBs Ps) := by
      have e1 : D (δd a) (Q * Φs * sortOp b wAs wBs Ps) = X ^ a * (Q * Φs1 * sortOp b wAs wBs Ps)
          := by
        simp only [D_mul (δd a), dK, dQ0, dPs0, dΦs a ha, zero_mul, mul_zero, add_zero,
          sortOp_zero]
        ring
      rw [e1, pow_add]
      simp only [D_mul (δj l), jK, jQ0, jPs0, D_X_pow, jΦs1 l hl, zero_mul, mul_zero, add_zero,
        sortOp_zero]
      ring
    have h0 := congrArg (fun x => δj l (δd a x)) zero
    simp only [inverseSum, map_add, map_sum, map_zero, ← coeff_D] at h0
    have pick : ∑ γ ∈ Γ, coeff (h γ) (if γ = γ₀ then
          Q * Φj γ₀ * (X ^ l * sortOp b (wA γ₀) (wB γ₀) (P * X ^ a)) else 0) =
        coeff (h γ₀) (Q * Φj γ₀ * (X ^ l * sortOp b (wA γ₀) (wB γ₀) (P * X ^ a))) := by
      rw [sum_eq_single γ₀ (fun γ _ hne => by rw [ite_eq_right hne, map_zero])
        (fun c => (c hγ).elim), ite_eq_left rfl]
    rw [sum_congr rfl fun γ hγ' => congrArg (coeff (h γ)) (term γ hγ'), sel] at h0
    simp only [map_add (coeff _), sum_add_distrib, pick] at h0
    rw [← h0]
    ring
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro bs a ha
    obtain ⟨l, hl⟩ : ∃ l, h γ₀ = a + l + 1 + s := ⟨h γ₀ - (a + 1 + s), by omega⟩
    set W := X ^ l * sortOp b (wA γ₀) (wB γ₀) (P * X ^ (a + 1)) - X ^ (l + 1) * sortOp b (wA γ₀)
        (wB γ₀) (P * X ^ a)
      with hW
    have diff : coeff (a + l + 1 + s) (Q * Φj γ₀ * W) = 0 := by
      rw [← hl]
      have h1 := mixed (a + 1) l (by omega) (by omega)
      have h2 := mixed a (l + 1) (by omega) (by omega)
      rw [show a + (l + 1) = a + 1 + l by omega] at h2
      rw [hW, mul_sub, map_sub]
      linear_combination h1 - h2
    have low : ∀ m ≤ a + l, coeff m W = 0 := by
      intro m hm
      rw [hW, map_sub, coeff_X_pow_mul', coeff_X_pow_mul']
      have z1 : (if l ≤ m then coeff (m - l) (sortOp b (wA γ₀) (wB γ₀) (P * X ^ (a + 1))) else 0) =
          0 := by
        split_ifs
        · exact coeff_sortOp_shift_of_lt _ _ _ _ (by omega)
        · rfl
      have z2 : (if l + 1 ≤ m then coeff (m - (l + 1)) (sortOp b (wA γ₀) (wB γ₀) (P * X ^ a)) else
          0) = 0 :=
          by
        split_ifs
        · exact coeff_sortOp_shift_of_lt _ _ _ _ (by omega)
        · rfl
      rw [z1, z2, sub_self]
    have level : ∀ t, coeff (a + l + 1 + t) W = ∑ n ∈ range (t + 1),
        coeff n P * coeff (t - n) b * ((wA γ₀ (a + n + 1) - wB γ₀ (a + 1 + t) - wA γ₀ (a + n) +
          wB γ₀ (a + t) : ℤ) : A) := by
      intro t
      rw [hW, map_sub, coeff_X_pow_mul', coeff_X_pow_mul',
        ite_eq_left (by omega : l ≤ a + l + 1 + t),
        ite_eq_left (by omega : l + 1 ≤ a + l + 1 + t),
        show a + l + 1 + t - l = a + 1 + t by omega,
        show a + l + 1 + t - (l + 1) = a + t by omega, coeff_sortOp_shift,
        coeff_sortOp_shift, ← sum_sub_distrib]
      refine sum_congr rfl fun n _ => ?_
      rw [show a + 1 + n = a + n + 1 by omega]
      push_cast
      ring
    have lower : ∀ t ≤ s, ∀ n ≤ t, t - n < s →
        coeff (t - n) b * ((wA γ₀ (a + n + 1) - wB γ₀ (a + 1 + t) - wA γ₀ (a + n) + wB γ₀ (a + t) :
            ℤ) : A)
          = 0 := by
      intro t ht n hn hlt
      by_cases c : coeff (t - n) b = 0
      · rw [c, zero_mul]
      have := ih (t - n) hlt c (a + n) (by omega)
      rw [show a + n + 1 + (t - n) = a + 1 + t by omega,
        show a + n + (t - n) = a + t by omega] at this
      rw [show wA γ₀ (a + n + 1) - wB γ₀ (a + 1 + t) - wA γ₀ (a + n) + wB γ₀ (a + t) = 0 by omega,
        Int.cast_zero, mul_zero]
    have van : ∀ m < a + l + 1 + s, coeff m W = 0 := by
      intro m hm
      by_cases c : m ≤ a + l
      · exact low m c
      obtain ⟨t, rfl⟩ : ∃ t, m = a + l + 1 + t := ⟨m - (a + l + 1), by omega⟩
      rw [level]
      refine sum_eq_zero fun n hn => ?_
      rw [mem_range] at hn
      rw [mul_assoc, lower t (by omega) n (by omega) (by omega), mul_zero]
    have top : coeff (a + l + 1 + s) W =
        constantCoeff P * coeff s b * ((wA γ₀ (a + 1) - wB γ₀ (a + 1 + s) - wA γ₀ a + wB γ₀ (a + s)
            : ℤ) : A)
          := by
      have rest : ∀ n ∈ range s, coeff (n + 1) P * coeff (s - (n + 1)) b *
          ((wA γ₀ (a + (n + 1) + 1) - wB γ₀ (a + 1 + s) - wA γ₀ (a + (n + 1)) + wB γ₀ (a + s) : ℤ)
              : A)
            = 0 := fun n hn => by
        rw [mem_range] at hn
        rw [mul_assoc, lower s le_rfl (n + 1) (by omega) (by omega), mul_zero]
      rw [level, sum_range_succ', sum_eq_zero rest, zero_add,
        coeff_zero_eq_constantCoeff_apply]
      simp only [Nat.sub_zero, Nat.add_zero]
    rw [coeff_mul_of_vanishing van, top, map_mul] at diff
    have : ((wA γ₀ (a + 1) - wB γ₀ (a + 1 + s) - wA γ₀ a + wB γ₀ (a + s) : ℤ) : A) = 0 := by
      simpa only [mul_eq_zero, Q0, Φ0, P0, bs, false_or] using diff
    rw [Int.cast_eq_zero] at this
    omega

omit [DecidableEq ι] in
/-- **`eq:donor`.**  Once the lists are constant all static terms vanish; the derivatives in the
coefficients of ages below the horizon of an opposed argument `j` of the selected contribution then
give `b D_{wA} P_* = D_{wB}(b P_*)` through the horizon.  The missing highest coefficient of that
curve could miss only the constant term, which vanishes because the two heads agree. -/
theorem donor [IsDomain A] {Γ : Finset ι} {b P Q Φs Ps Φsj : PowerSeries A}
    {F Φ Φj : ι → PowerSeries A} {wA wB : ι → ℕ → ℤ} {h : ι → ℕ} {wAs wBs : ℕ → ℤ} {hs : ℕ} {δj : ℕ
        → Derivation ℤ A A}
    (zero : inverseSum Γ b P Q F Φ Φs Ps wA wB h wAs wBs hs = 0)
    (jb : ∀ l i, δj l (coeff i b) = 0) (jP : ∀ l i, δj l (coeff i P) = 0)
    (jQ : ∀ l i, δj l (coeff i Q) = 0) (jPs : ∀ l i, δj l (coeff i Ps) = 0)
    (jF : ∀ γ ∈ Γ, Retimed hs δj (F γ) 0) (jΦ : ∀ γ ∈ Γ, Retimed hs δj (Φ γ) (Φj γ))
    (jΦs : Retimed hs δj Φs Φsj)
    (static : ∀ γ ∈ Γ, ∀ m ≤ h γ, coeff m (sortOp b (wA γ) (wB γ) (P * F γ)) = 0)
    (head : wAs 0 = wBs 0) (Q0 : constantCoeff Q ≠ 0) (Φ0 : constantCoeff Φsj ≠ 0) :
    ∀ m ≤ hs, coeff m (sortOp b wAs wBs Ps) = 0 := by
  have h0 : coeff 0 (sortOp b wAs wBs Ps) = 0 := by
    rw [coeff_sortOp]
    simp [head]
  have eqs : ∀ l < hs, coeff (hs - l) (Q * Φsj * sortOp b wAs wBs Ps) = 0 := by
    intro l hl
    have jK : ∀ u v x, D (δj l) (sortOp b u v x) = sortOp b u v (D (δj l) x) :=
      fun u v => D_sortOp _ (jb l) u v
    have jQ' : ∀ x, D (δj l) (Q * x) = Q * D (δj l) x := D_mul_of_const _ (jQ l)
    have jPs' : D (δj l) Ps = 0 := by ext n; simp [jPs]
    have term : ∀ γ ∈ Γ, coeff (h γ) (D (δj l) (Q * Φ γ * sortOp b (wA γ) (wB γ) (P * F γ))) = 0 :=
        by
      intro γ hγ
      have : D (δj l) (Q * Φ γ * sortOp b (wA γ) (wB γ) (P * F γ)) = (Q * (X ^ l * Φj γ)) * sortOp
          b (wA γ) (wB γ)
          (P * F γ) := by
        rw [mul_assoc, jQ', D_mul, jK, D_mul_of_const _ (jP l), jF γ hγ l hl, jΦ γ hγ l hl]
        simp only [mul_zero, sortOp_zero, zero_add]
        ring
      rw [this, coeff_mul]
      refine sum_eq_zero fun p hp => ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      rw [static γ hγ p.2 (by omega), mul_zero]
    have sel : D (δj l) (Q * Φs * sortOp b wAs wBs Ps) = X ^ l * (Q * Φsj * sortOp b wAs wBs Ps) :=
        by
      rw [mul_assoc, jQ', D_mul, jK, jPs', jΦs l hl]
      simp only [sortOp_zero, mul_zero, zero_add]
      ring
    have h1 := congrArg (δj l) zero
    simp only [inverseSum, map_add, map_sum, map_zero, ← coeff_D] at h1
    rw [sum_eq_zero term, zero_add, sel, coeff_X_pow_mul', ite_eq_left hl.le] at h1
    exact h1
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.eq_zero_or_pos m with rfl | m0
    · exact h0
    have h1 := eqs (hs - m) (by omega)
    rw [Nat.sub_sub_self hm, coeff_mul_of_vanishing fun k hk => ih k hk (by omega), map_mul] at h1
    simpa only [mul_eq_zero, Q0, Φ0, false_or] using h1

omit [DecidableEq ι] in
/-- **The two parts of the selected donor are transported separately by `b`.** -/
theorem donor_parts {b Ps : PowerSeries A} {wA wB : ℕ → ℤ} {h : ℕ}
    (hd : ∀ m ≤ h, coeff m (sortOp b wA wB Ps) = 0) :
    ∀ m ≤ h, coeff m (b * diag wA Ps) = (wB m : A) * coeff m (b * Ps) ∧
      coeff m (b * (Ps - diag wA Ps)) = (1 - (wB m : A)) * coeff m (b * Ps) := by
  intro m hm
  have h1 := hd m hm
  rw [sortOp, map_sub, coeff_diag, sub_eq_zero] at h1
  refine ⟨h1, ?_⟩
  rw [mul_sub, map_sub, h1]
  ring

end Mixed

end SkewExistenceAyb.PhaseCoords
