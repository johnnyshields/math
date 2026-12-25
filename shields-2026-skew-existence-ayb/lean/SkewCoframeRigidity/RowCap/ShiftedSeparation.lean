/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/RowCap/ShiftedSeparation.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.RowCap.Inverse
import SkewCofactorIndependence.Base.GeneratorMonomials

/-!
# Separation of shifted row caps

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The first differing coframe coefficient»
(`sec:fixed-caps`, `sc:shifted-cap-separation`).

For two distinct normalized strict components `E, E'` (a one-by-one unit or a normalized
connected block), the squared-index valuation of `R_s(E) - R_s(E')` is `s² + 2αs + K` for
constants `α ≥ 0` and `K` independent of the integer `s > 0`.  The proof reads the first row
length when the two first rows differ, and otherwise the initial form of the first unresolved
prefix residual of `sc:row-cap-prefix-initial`.

Sorry-free.
-/

namespace SkewCoframeRigidity.RowCap

open SkewCofactorIndependence

/-! ### Valuation of fractions: products, differences -/

/-- The valuation of a product of fractions is the sum of the valuations. -/
theorem fracVal_mul (q r : K) : fracVal (q * r) = fracVal q + fracVal r := by
  obtain ⟨p, d, hdp, rfl⟩ := IsFractionRing.div_surjective CompleteRing q
  obtain ⟨a, s, hsa, rfl⟩ := IsFractionRing.div_surjective CompleteRing r
  have hd := nonZeroDivisors.ne_zero hdp
  have hs := nonZeroDivisors.ne_zero hsa
  have e : toFrac p / toFrac d * (toFrac a / toFrac s) = toFrac (p * a) / toFrac (d * s) := by
    simp only [map_mul]
    field_simp
  rw [e, fracVal_div _ _ (mul_ne_zero hd hs), fracVal_div _ _ hd, fracVal_div _ _ hs,
    Base.monomialValuation_mul]
  by_cases hp : p = 0
  · simp [hp]
  by_cases ha : a = 0
  · simp [ha]
  rw [Base.leastWeight_mul hd hs, Base.monomialValuation_eq_coe hp,
    Base.monomialValuation_eq_coe ha]
  norm_cast
  rw [neg_add, add_add_add_comm]

/-- A strictly lower valuation survives subtraction. -/
theorem fracVal_sub_eq_of_lt {q r : K} (h : fracVal q < fracVal r) :
    fracVal (q - r) = fracVal q := by
  have h' : fracVal q < fracVal (-r) := by rwa [fracVal_neg]
  rw [sub_eq_add_neg]
  exact (frac_leading_add_of_lt h').1

/-- Equal valuations with different initial forms do not cancel. -/
theorem fracVal_sub_eq_of_initial_ne {q r : K} (hv : fracVal q = fracVal r)
    (hi : fracInitial q ≠ fracInitial r) : fracVal (q - r) = fracVal q := by
  have hq : q ≠ 0 := by
    rintro rfl
    have : r = 0 := fracVal_eq_top_iff.mp (by rw [← hv, fracVal_zero])
    exact hi (by rw [this])
  have hr : r ≠ 0 := by
    rintro rfl
    exact hq (fracVal_eq_top_iff.mp (by rw [hv, fracVal_zero]))
  obtain ⟨p, d, hdp, rfl⟩ := IsFractionRing.div_surjective CompleteRing q
  obtain ⟨a, s, hsa, rfl⟩ := IsFractionRing.div_surjective CompleteRing r
  have hd := nonZeroDivisors.ne_zero hdp
  have hs := nonZeroDivisors.ne_zero hsa
  have hp : p ≠ 0 := fun h => hq (by simp [h])
  have ha : a ≠ 0 := fun h => hr (by simp [h])
  obtain ⟨h₁, h₂⟩ := common_denom p d a s hd hs
  have hps : p * s ≠ 0 := mul_ne_zero hp hs
  have had : a * d ≠ 0 := mul_ne_zero ha hd
  have hds : d * s ≠ 0 := mul_ne_zero hd hs
  rw [fracVal_div _ _ hd, fracVal_div _ _ hs, Base.monomialValuation_eq_coe hp,
    Base.monomialValuation_eq_coe ha] at hv
  rw [fracInitial_div _ _ hd, fracInitial_div _ _ hs] at hi
  have hI : Base.initialForm sqWeight (p * s) ≠ Base.initialForm sqWeight (a * d) := by
    intro he
    apply hi
    rw [Base.initialForm_mul hp hs, Base.initialForm_mul ha hd] at he
    have hid := toFrac_ne_zero.mpr (Base.initialForm_ne_zero (w := sqWeight) hd)
    have his := toFrac_ne_zero.mpr (Base.initialForm_ne_zero (w := sqWeight) hs)
    rw [div_eq_div_iff hid his]
    have := congrArg toFrac he
    simp only [map_mul] at this
    rw [this]
  have hw : Base.leastWeight sqWeight (p * s) = Base.leastWeight sqWeight (a * d) := by
    rw [Base.leastWeight_mul hp hs, Base.leastWeight_mul ha hd]
    have h2 : Base.leastWeight sqWeight p - Base.leastWeight sqWeight d =
        Base.leastWeight sqWeight a - Base.leastWeight sqWeight s := by
      rw [← WithTop.coe_add, ← WithTop.coe_add] at hv
      have := WithTop.coe_injective hv
      linarith
    linarith
  have hlow : Base.WeightLowerBound sqWeight (p * s - a * d)
      (Base.leastWeight sqWeight (p * s)) := by
    intro e he
    by_cases h1 : (p * s).coeff e = 0
    · have h2 : (a * d).coeff e ≠ 0 := by
        intro h2
        apply he
        simp [h1, h2]
      rw [hw]
      exact Base.leastWeight_lowerBound _ _ e h2
    · exact Base.leastWeight_lowerBound _ _ e h1
  have hcomp : MvPolynomial.weightedHomogeneousComponent sqWeight
      (Base.leastWeight sqWeight (p * s)) (p * s - a * d) ≠ 0 := by
    rw [map_sub]
    have e1 : MvPolynomial.weightedHomogeneousComponent sqWeight
        (Base.leastWeight sqWeight (p * s)) (p * s) = Base.initialForm sqWeight (p * s) := rfl
    have e2 : MvPolynomial.weightedHomogeneousComponent sqWeight
        (Base.leastWeight sqWeight (p * s)) (a * d) = Base.initialForm sqWeight (a * d) := by
      rw [hw]; rfl
    rw [e1, e2]
    exact sub_ne_zero.mpr hI
  have hlw := Base.leastWeight_eq_of_component hlow hcomp
  have hne : p * s - a * d ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hcomp
    exact hcomp rfl
  have hsub : toFrac p / toFrac d - toFrac a / toFrac s =
      toFrac (p * s - a * d) / toFrac (d * s) := by
    rw [h₁, h₂, ← sub_div, ← map_sub]
  rw [hsub, fracVal_div _ _ hds, fracVal_div _ _ hd, Base.monomialValuation_eq_coe hne,
    Base.monomialValuation_eq_coe hp, hlw, Base.leastWeight_mul hp hs, Base.leastWeight_mul hd hs]
  norm_cast
  ring_nf


/-! ### Valuations of the unit cap and of prefix residuals -/

/-- The unit-letter cap `R_s = h_s` has squared-index valuation `s²`. -/
theorem fracVal_complete {s : ℤ} (hs : 0 ≤ s) :
    fracVal (toFrac (complete s)) = (((s : ℝ) ^ 2 : ℝ) : WithTop ℝ) := by
  rw [fracVal_toFrac]
  exact Base.monomialValuation_eq_of_homogeneous ((complete_ne_zero_iff s).2 hs)
    (complete_sq_homogeneous s hs)

namespace Flags

variable {n : ℕ} (J : Flags n)

/-- The squared-index valuation of a nonterminal prefix residual is the cost of its next pair. -/
theorem residual_valuation {c : ℤ} (hc : 0 < c) {k : ℕ} (hk : k < n) :
    fracVal (J.ratio c - (J.prefix k hk.le).ratio c) =
      ((J.prefix (k + 1) hk).stepCost c : WithTop ℝ) := by
  have h := (J.prefix_leading hc n le_rfl k hk).1
  simpa only [prefix_self] using h

end Flags

lemma stepCost_shift {m : ℕ} (J : Flags (m + 1)) (c : ℤ) :
    J.stepCost c = (c : ℝ) ^ 2 + 2 * (c : ℝ) * (J.x 0 : ℝ) + J.stepCost 0 := by
  simp only [Flags.stepCost, Int.cast_zero, add_zero]
  ring

/-! ### Strict components -/

/-- A normalized strict component of a proper matrix: a one-by-one unit, or a normalized
connected block of positive span. -/
inductive Component
  /-- The one-by-one unit. -/
  | unit : Component
  /-- A connected block of positive span, with normalized flags. -/
  | block {n : ℕ} (J : Flags n) : Component

namespace Component

/-- The first row length (zero for the unit). -/
def firstRow : Component → ℤ
  | unit => 0
  | block J => J.x 0

/-- The shifted row-cap ratio `R_s`, with `R_s = h_s` for the unit. -/
noncomputable def ratio : Component → ℤ → K
  | unit, s => toFrac (complete s)
  | block J, s => J.ratio s

/-- Literal equality of normalized flags (and of the two unit components). -/
def Same : Component → Component → Prop
  | unit, unit => True
  | block J, block L => J.SameFlags L
  | _, _ => False

theorem firstRow_nonneg (E : Component) : 0 ≤ E.firstRow := by
  cases E with
  | unit => exact le_rfl
  | block J => exact J.x_zero_pos.le

theorem valuation_ratio (E : Component) {s : ℤ} (hs : 0 < s) :
    fracVal (E.ratio s) = (((s : ℝ) ^ 2 + 2 * (s : ℝ) * (E.firstRow : ℝ) : ℝ) : WithTop ℝ) := by
  cases E with
  | unit => simpa [ratio, firstRow] using fracVal_complete hs.le
  | block J => exact J.fracVal_ratio hs

theorem Same.refl (E : Component) : E.Same E := by
  cases E with
  | unit => trivial
  | block J => exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-- `Same` is equality of components.  Not used by the proofs; it ties the literal-equality
hypothesis of `shifted_cap_separation` to equality of `Component`s. -/
theorem same_iff_eq (E E' : Component) : E.Same E' ↔ E = E' := by
  constructor
  · intro h
    cases E with
    | unit => cases E' with
      | unit => rfl
      | block L => exact h.elim
    | block J => cases E' with
      | unit => exact h.elim
      | block L =>
        obtain ⟨e, hx, hy⟩ := h
        subst e
        have : J = L := Flags.ext_xy (fun i => hx i) (fun i => hy i)
        rw [this]
  · rintro rfl
    exact Same.refl E

end Component


namespace Flags

private theorem prefix_zero_eq {n m : ℕ} (J : Flags n) (L : Flags m) (hx : J.x 0 = L.x 0) :
    J.prefix 0 (Nat.zero_le _) = L.prefix 0 (Nat.zero_le _) := by
  apply ext_xy
  · intro i
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    exact hx
  · intro i
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    exact J.y_zero.trans L.y_zero.symm

/-- If `L` extends all of `J` and `J.x 0 = L.x 0`, the difference of their ratios has the
valuation of the residual of `L`. -/
private theorem separation_of_prefix {n m : ℕ} (J : Flags n) (L : Flags m) (hnm : n < m)
    (hp : J.prefix n le_rfl = L.prefix n hnm.le) {s : ℤ} (hs : 0 < s) :
    fracVal (J.ratio s - L.ratio s) =
      (((L.prefix (n + 1) hnm).stepCost s : ℝ) : WithTop ℝ) := by
  have hJ : J = L.prefix n hnm.le := by rwa [prefix_self] at hp
  have h : J.ratio s - L.ratio s = -(L.ratio s - (L.prefix n hnm.le).ratio s) := by
    rw [← hJ]; ring
  rw [h, fracVal_neg, L.residual_valuation hs hnm]

/-- Two distinct normalized connected blocks with the same first row have a squared-index
separation `s² + 2s·a₁ + K` (`sc:shifted-cap-separation`, second case).

**Differs from the paper's route.** The paper reads the weight of the surviving initial form from
the next-neighbor monomial; here the squared-index valuation of each prefix residual is read from
its adjacent-prefix cost (`residual_valuation`), which is `s² + 2s·a₁` plus a constant, and the
initial forms are compared (as different Laurent monomials) only when the two costs coincide. -/
theorem block_separation {n m : ℕ} (J : Flags n) (L : Flags m) (hx : J.x 0 = L.x 0)
    (hne : ¬ J.SameFlags L) :
    ∃ K : ℝ, ∀ s : ℤ, 0 < s → fracVal (J.ratio s - L.ratio s) =
      (((s : ℝ) ^ 2 + 2 * (s : ℝ) * (J.x 0 : ℝ) + K : ℝ) : WithTop ℝ) := by
  classical
  let P : ℕ → Prop := fun k => ∃ hn : k ≤ n, ∃ hm : k ≤ m, J.prefix k hn = L.prefix k hm
  have P0 : P 0 := ⟨Nat.zero_le _, Nat.zero_le _, prefix_zero_eq J L hx⟩
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.findGreatest P n := ⟨_, rfl⟩
  have hPk : P k := hk ▸ Nat.findGreatest_spec (P := P) (Nat.zero_le n) P0
  have hkn : k ≤ n := hk ▸ Nat.findGreatest_le n
  obtain ⟨hkn', hkm, hpe⟩ := hPk
  by_cases hkn_eq : k = n
  · -- `J` is a prefix of `L`
    have hnm : n < m := by
      rcases Nat.lt_or_ge n m with h | h
      · exact h
      · exfalso
        have hmn : m = n := by omega
        subst hmn
        apply hne
        have : J = L := by
          have := hpe
          subst hkn_eq
          simpa only [prefix_self] using this
        subst this
        exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
    have hp : J.prefix n le_rfl = L.prefix n hnm.le := by
      subst hkn_eq
      exact hpe
    refine ⟨(L.prefix (n + 1) hnm).stepCost 0, fun s hs => ?_⟩
    rw [separation_of_prefix J L hnm hp hs, stepCost_shift (L.prefix (n + 1) hnm) s]
    congr 1
    rw [show (L.prefix (n + 1) hnm).x 0 = L.x 0 from rfl, hx]
  by_cases hkm_eq : k = m
  · -- `L` is a prefix of `J`
    have hmn : m < n := by omega
    have hp : L.prefix m le_rfl = J.prefix m hmn.le := by
      subst hkm_eq
      exact hpe.symm
    refine ⟨(J.prefix (m + 1) hmn).stepCost 0, fun s hs => ?_⟩
    have h := separation_of_prefix L J hmn hp hs
    rw [← fracVal_neg, neg_sub] at h
    rw [h, stepCost_shift (J.prefix (m + 1) hmn) s]
    change _ = _
    congr 1
  · -- both continue past the longest common prefix
    have hkn2 : k < n := lt_of_le_of_ne hkn hkn_eq
    have hkm2 : k < m := lt_of_le_of_ne hkm hkm_eq
    have hnP : ¬ P (k + 1) :=
      Nat.findGreatest_is_greatest (P := P) (hk ▸ Nat.lt_succ_self k) (Nat.succ_le_of_lt hkn2)
    have hprefix : (J.prefix k hkn').ratio = (L.prefix k hkm).ratio := by rw [hpe]
    have hdiff (s : ℤ) : J.ratio s - L.ratio s =
        (J.ratio s - (J.prefix k hkn').ratio s) - (L.ratio s - (L.prefix k hkm).ratio s) := by
      rw [show (J.prefix k hkn').ratio s = (L.prefix k hkm).ratio s from by rw [hpe]]
      ring
    have hvJ (s : ℤ) (hs : 0 < s) : fracVal (J.ratio s - (J.prefix k hkn').ratio s) =
        (((s : ℝ) ^ 2 + 2 * (s : ℝ) * (J.x 0 : ℝ) + (J.prefix (k + 1) hkn2).stepCost 0 : ℝ) :
          WithTop ℝ) := by
      rw [J.residual_valuation hs hkn2, stepCost_shift]
      rfl
    have hvL (s : ℤ) (hs : 0 < s) : fracVal (L.ratio s - (L.prefix k hkm).ratio s) =
        (((s : ℝ) ^ 2 + 2 * (s : ℝ) * (J.x 0 : ℝ) + (L.prefix (k + 1) hkm2).stepCost 0 : ℝ) :
          WithTop ℝ) := by
      rw [L.residual_valuation hs hkm2, stepCost_shift]
      have : (L.prefix (k + 1) hkm2).x 0 = J.x 0 := hx.symm
      rw [this]
    rcases lt_trichotomy ((J.prefix (k + 1) hkn2).stepCost 0)
        ((L.prefix (k + 1) hkm2).stepCost 0) with hlt | heq | hgt
    · refine ⟨(J.prefix (k + 1) hkn2).stepCost 0, fun s hs => ?_⟩
      rw [hdiff, fracVal_sub_eq_of_lt, hvJ s hs]
      rw [hvJ s hs, hvL s hs, WithTop.coe_lt_coe]
      linarith
    · refine ⟨(J.prefix (k + 1) hkn2).stepCost 0, fun s hs => ?_⟩
      rw [hdiff, fracVal_sub_eq_of_initial_ne, hvJ s hs]
      · rw [hvJ s hs, hvL s hs, heq]
      · intro hinit
        exact hnP ⟨hkn2, hkm2, J.prefix_succ_of_initial_eq L hs hkn2 hkm2 hpe hinit⟩
    · refine ⟨(L.prefix (k + 1) hkm2).stepCost 0, fun s hs => ?_⟩
      rw [hdiff, ← neg_sub, fracVal_neg, fracVal_sub_eq_of_lt, hvL s hs]
      rw [hvJ s hs, hvL s hs, WithTop.coe_lt_coe]
      linarith

end Flags


namespace Component

/-- Distinct first row lengths: the smaller length controls the valuation of the difference. -/
private theorem separation_of_lt (E E' : Component) (h : E.firstRow < E'.firstRow) {s : ℤ}
    (hs : 0 < s) :
    fracVal (E.ratio s - E'.ratio s) =
      (((s : ℝ) ^ 2 + 2 * (s : ℝ) * (E.firstRow : ℝ) : ℝ) : WithTop ℝ) := by
  rw [fracVal_sub_eq_of_lt, E.valuation_ratio hs]
  rw [E.valuation_ratio hs, E'.valuation_ratio hs, WithTop.coe_lt_coe]
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have h' : (E.firstRow : ℝ) < (E'.firstRow : ℝ) := by exact_mod_cast h
  nlinarith

/-- **Separation of shifted row caps** (`sc:shifted-cap-separation`).  For distinct normalized
strict components `E, E'` there is a constant `K`, independent of the integer `s > 0`, with
`ν(R_s(E) - R_s(E')) = s² + 2αs + K`, where `α = min(a₁, a₁') ≥ 0` is the smaller first row
length (the common one when the first rows agree). -/
theorem shifted_cap_separation (E E' : Component) (hne : ¬ E.Same E') :
    ∃ K : ℝ, ∀ s : ℤ, 0 < s → fracVal (E.ratio s - E'.ratio s) =
      (((s : ℝ) ^ 2 + 2 * ((min E.firstRow E'.firstRow : ℤ) : ℝ) * (s : ℝ) + K : ℝ) :
        WithTop ℝ) := by
  rcases lt_trichotomy E.firstRow E'.firstRow with h | h | h
  · refine ⟨0, fun s hs => ?_⟩
    rw [separation_of_lt E E' h hs, min_eq_left h.le]
    congr 1
    ring
  · cases E with
    | unit =>
      cases E' with
      | unit => exact absurd trivial hne
      | block L =>
        have := L.x_zero_pos
        simp only [firstRow] at h
        omega
    | block J =>
      cases E' with
      | unit =>
        have := J.x_zero_pos
        simp only [firstRow] at h
        omega
      | block L =>
        obtain ⟨K, hK⟩ := J.block_separation L h hne
        refine ⟨K, fun s hs => ?_⟩
        have hm : min (block J).firstRow (block L).firstRow = J.x 0 := by
          simp only [firstRow]
          rw [show L.x 0 = J.x 0 from h.symm]
          exact min_self _
        rw [ratio, ratio, hK s hs, hm]
        congr 1
        ring
  · refine ⟨0, fun s hs => ?_⟩
    rw [← neg_sub, fracVal_neg, separation_of_lt E' E h hs, min_eq_right h.le]
    congr 1
    ring

/-- When the first row lengths differ, the constant `K` of `shifted_cap_separation` is zero. -/
theorem shifted_cap_separation_of_firstRow_ne (E E' : Component)
    (h : E.firstRow ≠ E'.firstRow) {s : ℤ} (hs : 0 < s) :
    fracVal (E.ratio s - E'.ratio s) =
      (((s : ℝ) ^ 2 + 2 * ((min E.firstRow E'.firstRow : ℤ) : ℝ) * (s : ℝ) : ℝ) : WithTop ℝ) := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [separation_of_lt E E' h hs, min_eq_left h.le]
    congr 1
    ring
  · rw [← neg_sub, fracVal_neg, separation_of_lt E' E h hs, min_eq_right h.le]
    congr 1
    ring

end Component

end SkewCoframeRigidity.RowCap
