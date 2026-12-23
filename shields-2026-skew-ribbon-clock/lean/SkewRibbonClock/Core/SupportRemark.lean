/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonClock.Core.Repetition
import SkewRibbonClock.Core.Mixed

/-!
# Where `X` is supported, and the least exponents of its derivative columns

Formalizes `shields-2026-skew-ribbon-clock.tex`, sections `sec:support` (the weight of a mixed
derivative at zero) and `sec:generic-orders` (support and generic orders for the aligned pair).

With `X = zp F H` the series of `sec:boundary` (`1 + X = U_G / U_F`):

* `mcoef_zp_of_ne`: the mixed derivative of `X_k` at zero in the variables of `I` vanishes unless
  `k = σ(I)`, so the mixed derivative of the series is `X[I] z^{σ(I)}`
  (`zp_weight` is the homogeneity, `pderiv_zp_of_lt` the triangularity `X_k ∈ ℤ[v_1, …, v_k]`).
* `zp_eq_zero_of_not_dvd`: for the `T` of `prop:repetition`, `X_k = 0` unless `T ∣ k`
  (`0 < k < N`): `X` is supported on multiples of `T`.
* `expSet` is the set `S` of least exponents (up to `N`) of nonzero linear combinations of the
  columns `∂_{v_i} X`, `0 < i < N`, over the field of rational functions of the coordinates.
  Every switch lies in `S` (`switch_mem_expSet`) and `S ⊆ Tℤ` (`dvd_of_mem_expSet`), whence
  `T ∣ gcd S ∣ p` (`support_remark`).

The field is `FractionRing ℤ[v_1, v_2, …]`; the coordinates `v_N, v_{N+1}, …` do not occur in `X`,
and a field extension does not change the set of least exponents of the span of fixed columns.
Sorry-free.
-/

namespace SkewRibbonClock

open SkewRibbonCoarsenings Finset MvPolynomial

section Weight

/-- The mixed derivative at zero of `X_k` in the variables of `I` vanishes unless `k = σ(I)`. -/
theorem mcoef_zp_of_ne (F W : Finset ℕ) {k : ℕ} (I : Finset ℕ) (h : k ≠ sig I) :
    mcoef (zp F W k) I = 0 := by
  by_contra hne
  have := zp_weight F W k hne
  rw [wt_sqf] at this
  exact h this.symm

/-- `X_k` involves the coordinates `v_1, …, v_k` only. -/
theorem pderiv_zp_of_lt (F W : Finset ℕ) {k i : ℕ} (h : k < i) :
    pderiv i (zp F W k) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro hi
  obtain ⟨m, hm, him⟩ := (mem_vars_iff_mem_support _).mp hi
  have hw := zp_weight F W k (MvPolynomial.mem_support_iff.mp hm)
  have hle : i * m i ≤ m.sum (fun j e => j * e) :=
    Finset.single_le_sum (f := fun j => j * m j) (fun _ _ => Nat.zero_le _) him
  have hpos : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp him)
  have : i ≤ i * m i := Nat.le_mul_of_pos_right i hpos
  omega

/-- The derivative of `X_E` in its own coordinate is the indicator of a switch. -/
theorem pderiv_zp_self (F W : Finset ℕ) {E : ℕ} (hE : 0 < E) (hsw : sgn F E ≠ sgn W E) :
    pderiv E (zp F W E) = 1 := by
  rw [zp_rec F W hE, map_add, map_sum]
  have h1 : pderiv E (if sgn F E ≠ sgn W E then (X E : VRing) else 0) = 1 := by
    simp only [hsw, ne_eq, not_false_eq_true, ↓reduceIte, pderiv_X_self]
  have h2 : ∀ j ∈ Finset.Ioo 0 E,
      pderiv E (if sgn F j ≠ sgn W E then (X j * zp F W (E - j) : VRing) else 0) = 0 := by
    intro j hj
    have hj' := Finset.mem_Ioo.mp hj
    split_ifs
    · rw [Derivation.leibniz, pderiv_zp_of_lt F W (show E - j < E by omega),
        pderiv_X_of_ne (show j ≠ E by omega)]
      simp
    · simp
  rw [h1, Finset.sum_eq_zero h2, add_zero]

end Weight

section Support

variable {N : ℕ} {F H : Finset ℕ} {T : ℕ}

/-- The common word is `T`-periodic off `Tℤ` along translations by multiples of `T` inside
`(0, N)`. -/
theorem sgn_add_mul {N : ℕ} {F : Finset ℕ} {T : ℕ}
    (hper : ∀ k, 0 < k → k < N → ¬ T ∣ k → sgn F ((k + T) % N) = sgn F k) :
    ∀ m j, 0 < j → ¬ T ∣ j → T * m + j < N → sgn F (T * m + j) = sgn F j := by
  intro m
  induction m with
  | zero => intro j _ _ _; simp
  | succ m ih =>
    intro j hj hTj hlt
    have hk : ¬ T ∣ T * m + j := fun h => hTj ((Nat.dvd_add_right (Dvd.intro _ rfl)).mp h)
    have hlt' : T * m + j < N := by nlinarith [Nat.zero_le T]
    have e := hper (T * m + j) (by omega) hlt' hk
    have hmod : (T * m + j + T) % N = T * (m + 1) + j := by
      rw [Nat.mod_eq_of_lt (by nlinarith)]; ring
    rw [hmod] at e
    rw [e, ih j hj hTj hlt']

/-- **`X` is supported on multiples of `T`.**  For the `T` of `prop:repetition`, `X_k = 0` for
`0 < k < N` with `T ∤ k`. -/
theorem zp_eq_zero_of_not_dvd
    (hagree : ∀ k, 0 < k → k < N → ¬ T ∣ k → sgn F k = sgn H k)
    (hper : ∀ k, 0 < k → k < N → ¬ T ∣ k → sgn F ((k + T) % N) = sgn F k) :
    ∀ k, 0 < k → k < N → ¬ T ∣ k → zp F H k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk0 hkN hTk
    rw [zp_rec F H hk0, show (if sgn F k ≠ sgn H k then (X k : VRing) else 0) = 0 by
      simp [hagree k hk0 hkN hTk], zero_add]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := Finset.mem_Ioo.mp hj
    split_ifs with hcond
    · by_cases hz : T ∣ k - j
      · exfalso
        obtain ⟨m, hm⟩ := hz
        have hTj : ¬ T ∣ j := fun h => hTk (by
          have : k = (k - j) + j := by omega
          rw [this]; exact Dvd.dvd.add ⟨m, hm⟩ h)
        have e1 := sgn_add_mul hper m j hj'.1 hTj (by omega)
        have e2 : k = T * m + j := by omega
        apply hcond
        rw [← hagree k hk0 hkN hTk, e2, e1]
      · rw [ih (k - j) (by omega) (by omega) (by omega) hz, mul_zero]
    · rfl

end Support

section Exponents

/-- The field of rational functions in the coordinates `v_i`. -/
abbrev VField : Type := FractionRing VRing

/-- The column `∂_{v_i} X` of `X = zp F H`, as a series in `z` over the rational functions. -/
noncomputable def dcol (F H : Finset ℕ) (i : ℕ) : PowerSeries VField :=
  PowerSeries.mk fun k => algebraMap VRing VField (pderiv i (zp F H k))

/-- The set `S` of least exponents, up to `N`, of nonzero linear combinations of the columns
`∂_{v_i} X`, `0 < i < N`: `n ∈ S` when some combination vanishes below `z^n` and not at `z^n`. -/
def expSet (N : ℕ) (F H : Finset ℕ) : Set ℕ :=
  {n | n ≤ N ∧ ∃ c : ℕ → VField,
    (∀ k < n, PowerSeries.coeff k (∑ i ∈ Finset.Ioo 0 N, c i • dcol F H i) = 0) ∧
      PowerSeries.coeff n (∑ i ∈ Finset.Ioo 0 N, c i • dcol F H i) ≠ 0}

variable {N : ℕ} {F H : Finset ℕ} {T : ℕ}

theorem coeff_comb (c : ℕ → VField) (n : ℕ) :
    PowerSeries.coeff n (∑ i ∈ Finset.Ioo 0 N, c i • dcol F H i) =
      ∑ i ∈ Finset.Ioo 0 N, c i * algebraMap VRing VField (pderiv i (zp F H n)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PowerSeries.coeff_smul, dcol, PowerSeries.coeff_mk, smul_eq_mul]

/-- Every least exponent is a multiple of `T`. -/
theorem dvd_of_mem_expSet (hTN : T ∣ N)
    (hz : ∀ k, 0 < k → k < N → ¬ T ∣ k → zp F H k = 0) {n : ℕ} (hn : n ∈ expSet N F H) :
    T ∣ n := by
  obtain ⟨hnN, c, -, hne⟩ := hn
  by_contra hTn
  apply hne
  rw [coeff_comb]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hn0 : 0 < n := Nat.pos_of_ne_zero (fun h => hTn (h ▸ dvd_zero T))
  have hnN' : n < N := by
    rcases Nat.lt_or_ge n N with h | h
    · exact h
    · exfalso
      apply hTn
      have : n = N := by omega
      rw [this]; exact hTN
  rw [hz n hn0 hnN' hTn]
  simp

/-- A switch is a least exponent: the column `∂_{v_E} X` starts with `z^E`. -/
theorem switch_mem_expSet {E : ℕ} (hE : E ∈ switches N F H) : E ∈ expSet N F H := by
  have hE' := Finset.mem_filter.mp hE
  have hE0 := (Finset.mem_Ioo.mp hE'.1)
  refine ⟨hE0.2.le, fun i => if i = E then 1 else 0, fun k hk => ?_, ?_⟩
  · rw [coeff_comb]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i = E
    · subst hi
      rw [pderiv_zp_of_lt F H hk]; simp
    · simp [hi]
  · rw [coeff_comb, Finset.sum_eq_single E]
    · rw [pderiv_zp_self F H hE0.1 hE'.2]; simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_Ioo.mpr hE0) h

open Classical in
/-- `S` as a finite set. -/
noncomputable def expFinset (N : ℕ) (F H : Finset ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter (· ∈ expSet N F H)

theorem mem_expFinset {n : ℕ} : n ∈ expFinset N F H ↔ n ∈ expSet N F H := by
  classical
  rw [expFinset, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_le h.1, h⟩⟩

end Exponents

section Gcd

variable {N : ℕ} {F H : Finset ℕ} {p ℓ : ℕ} {B0 : ZMod p → ℤ}

/-- `N - E` is a switch with `E`. -/
theorem sub_mem_switches (hc : Consistent N F H) {E : ℕ} (hE : E ∈ switches N F H) :
    N - E ∈ switches N F H := by
  have hE' := Finset.mem_filter.mp hE
  have hE0 := Finset.mem_Ioo.mp hE'.1
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, ?_⟩
  have h := linear_rel hc hE0.1 hE0.2
  rw [sgn_rev N F hE0.1 hE0.2.le, sgn_rev N H hE0.1 hE0.2.le] at h
  have h1 := sgn_cases F E
  have h2 := sgn_cases H E
  have h3 := sgn_cases F (N - E)
  have h4 := sgn_cases H (N - E)
  intro heq
  have := hE'.2
  omega

/-- For the `T` of `prop:repetition`, with `S` the set of orders of nonzero combinations
of the columns `∂_{v_i} X`: `T ∣ gcd S ∣ p`. -/
theorem support_remark (hc : Consistent N F H) (hp : Profile N F H p ℓ B0) {T : ℕ} (hTp : T ∣ p)
    (hz : ∀ k, 0 < k → k < N → ¬ T ∣ k → zp F H k = 0) :
    T ∣ (expFinset N F H).gcd id ∧
      (expFinset N F H).gcd id ∣ p := by
  set g := (expFinset N F H).gcd id with hg
  have hmem : ∀ n, n ∈ expSet N F H → g ∣ n := fun n hn =>
    Finset.gcd_dvd (f := id) (mem_expFinset.mpr hn)
  refine ⟨Finset.dvd_gcd fun n hn => dvd_of_mem_expSet (hTp.trans hp.p_dvd) hz
    (mem_expFinset.mp hn), ?_⟩
  refine hp.p_greatest g ?_ fun E hE => hmem E (switch_mem_expSet hE)
  by_cases hsw : (switches N F H).Nonempty
  · obtain ⟨E, hE⟩ := hsw
    have h1 := hmem E (switch_mem_expSet hE)
    have h2 := hmem _ (switch_mem_expSet (sub_mem_switches hc hE))
    have hEN := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hE).1).2
    have : N = E + (N - E) := by omega
    rw [this]; exact h1.add h2
  · exfalso
    rw [Finset.not_nonempty_iff_eq_empty] at hsw
    have hN : N ∣ p := hp.p_greatest N dvd_rfl (by simp [hsw])
    have hpN : p = N := Nat.dvd_antisymm hp.p_dvd hN
    have := hp.three_le_quot
    rw [hpN, Nat.div_self (by have := hp.one_lt; omega)] at this
    omega

/-- The remark for the `T` that `prop:repetition` provides. -/
theorem support_remark_of_repetition (hc : Consistent N F H) (hp : Profile N F H p ℓ B0) :
    ∃ T, T ∣ p ∧ ℓ ∣ T ∧ (∀ e, ℓ ∣ e → Per N F e e → T ∣ e) ∧
      (∀ k, 0 < k → k < N → ¬ T ∣ k → zp F H k = 0) ∧
      T ∣ (expFinset N F H).gcd id ∧ (expFinset N F H).gcd id ∣ p := by
  obtain ⟨T, hTp, hlT, hagree, hper, hmin⟩ := repetition hc hp
  have hz := zp_eq_zero_of_not_dvd hagree hper
  exact ⟨T, hTp, hlT, hmin, hz, support_remark hc hp hTp hz⟩

end Gcd

end SkewRibbonClock
