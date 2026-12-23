/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-clock/lean/SkewRibbonClock/Core/Setting.lean (the mixed-derivative route to the repetition and descent steps; reused unchanged)
import SkewRibbonCoarsenings.Defs

/-!
# Sign words, the boundary recurrences and mixed coefficients

Formalizes `shields-2026-skew-ribbon-clock.tex`, sections `sec:boundary` and `sec:support`
(`eq:recurrence`, `eq:mixed`, and the admissible-permutation rule of `sec:support`).

A ribbon of weight `N` is its cut set `F ⊆ {1, …, N-1}`.  Its step word is `sgn F`, with a cut
positive and a noncut negative.  For a second cut set `W`, the polynomials `zp F W k` in the
coordinates `v_i = X i` are the solution of the recurrence `eq:recurrence` with `f = sgn F` and
`w = sgn W`; they stand for the coefficients of `U_W / U_F - 1`.  `Consistent N F H` says that the
three recurrences of `F` against `H`, `H*` and `F*` satisfy `1 + W = (1 + X)(1 + Y)` below `N`.

The mixed derivative of the paper at zero is the coefficient of a squarefree monomial
(`mcoef`): the polynomials have weight `k` in degree `k`, and every variable occurs to the first
power in the monomials that survive differentiation.  `adm F W I` is the paper's `X[I]`, and
`adm_rec` is the rule that it counts the admissible orderings of `I`.
Sorry-free.
-/

namespace SkewRibbonClock

open SkewRibbonCoarsenings MvPolynomial Finset

/-- The sign of the step at `k`: `+1` at a cut, `-1` at a noncut. -/
def sgn (S : Finset ℕ) (k : ℕ) : ℤ := if k ∈ S then 1 else -1

/-- The ring of polynomials in the coordinates `v_i = X i`. -/
abbrev VRing : Type := MvPolynomial ℕ ℤ

/-- The solution `Z_k` of `eq:recurrence` for the ribbon `F` (signs `f = sgn F`) against the word
`w = sgn W`:
`Z_k = [f_k ≠ w_k] v_k + ∑_{0<j<k} [f_j ≠ w_k] v_j Z_{k-j}`, and `Z_0 = 0`. -/
noncomputable def zp (F W : Finset ℕ) (k : ℕ) : VRing :=
  if hk : k = 0 then 0 else
    (if sgn F k ≠ sgn W k then X k else 0) +
      ∑ j ∈ (Finset.Ioo 0 k).attach,
        if sgn F j.1 ≠ sgn W k then X j.1 * zp F W (k - j.1) else 0
termination_by k
decreasing_by
  have := Finset.mem_Ioo.mp j.2
  omega

theorem zp_zero (F W : Finset ℕ) : zp F W 0 = 0 := by
  rw [zp]; simp

/-- `eq:recurrence`, unfolded for `0 < k`. -/
theorem zp_rec (F W : Finset ℕ) {k : ℕ} (hk : 0 < k) :
    zp F W k = (if sgn F k ≠ sgn W k then X k else 0) +
      ∑ j ∈ Finset.Ioo 0 k, if sgn F j ≠ sgn W k then X j * zp F W (k - j) else 0 := by
  have hk' : ¬ k = 0 := hk.ne'
  rw [zp]
  simp only [hk', dite_false]
  congr 1
  exact Finset.sum_attach (Finset.Ioo 0 k)
    (fun j => if sgn F j ≠ sgn W k then X j * zp F W (k - j) else 0)

/-- The three recurrences of `F` against `H`, `H*` and `F*` are compatible below `N`:
`W = X + Y + XY` with `X = zp F H`, `Y = zp F H*`, `W = zp F F*` (`sec:boundary`, the series
`1 + X = U_G / U_F`, `1 + Y = U_{G*} / U_F`, `(1 + X)(1 + Y) = U_{F*} / U_F`). -/
def Consistent (N : ℕ) (F H : Finset ℕ) : Prop :=
  ∀ k, 0 < k → k < N →
    zp F (revCuts N F) k =
      zp F H k + zp F (revCuts N H) k +
        ∑ i ∈ Finset.Ioo 0 k, zp F H i * zp F (revCuts N H) (k - i)

/-! ### Mixed coefficients -/

/-- The weight `σ(I) = ∑_{i ∈ I} i` of an index set. -/
def sig (I : Finset ℕ) : ℕ := ∑ i ∈ I, i

/-- The squarefree exponent vector of `I`. -/
noncomputable def sqf (I : Finset ℕ) : ℕ →₀ ℕ := ∑ i ∈ I, Finsupp.single i 1

/-- The mixed derivative at zero `(∏_{i ∈ I} ∂_{v_i}) P |_{v = 0}` of a polynomial all of whose
monomials have squarefree support on `I`'s weight: the coefficient of `∏_{i ∈ I} v_i`. -/
noncomputable def mcoef (P : VRing) (I : Finset ℕ) : ℤ := P.coeff (sqf I)

/-- The paper's `X[I]` (and `Y[I]`): the mixed coefficient of `zp F W` in weight `σ(I)`. -/
noncomputable def adm (F W : Finset ℕ) (I : Finset ℕ) : ℤ := mcoef (zp F W (sig I)) I

theorem coeff_add' (p q : VRing) (m : ℕ →₀ ℕ) : (p + q).coeff m = p.coeff m + q.coeff m := by
  simp

theorem sqf_apply (I : Finset ℕ) (x : ℕ) : sqf I x = if x ∈ I then 1 else 0 := by
  simp [sqf, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem mem_support_sqf {I : Finset ℕ} {x : ℕ} : x ∈ (sqf I).support ↔ x ∈ I := by
  rw [Finsupp.mem_support_iff, sqf_apply]
  split_ifs with h <;> simp [h]

theorem sqf_singleton (k : ℕ) : sqf {k} = Finsupp.single k 1 := by
  simp [sqf]

theorem sqf_sub_single {I : Finset ℕ} {j : ℕ} (hj : j ∈ I) :
    sqf I - Finsupp.single j 1 = sqf (I.erase j) := by
  ext x
  rw [Finsupp.tsub_apply, sqf_apply, sqf_apply, Finsupp.single_apply]
  by_cases hx : x = j
  · subst hx; simp [hj]
  · have : j ≠ x := fun h => hx h.symm
    simp [hx, this, Finset.mem_erase]

theorem sig_erase {I : Finset ℕ} {j : ℕ} (hj : j ∈ I) : sig I = j + sig (I.erase j) := by
  unfold sig
  exact (Finset.add_sum_erase I (fun i => i) hj).symm

/-- The weight of an exponent vector. -/
theorem wt_sub_single {m : ℕ →₀ ℕ} {j : ℕ} (hj : j ∈ m.support) :
    m.sum (fun i e => i * e) = (m - Finsupp.single j 1).sum (fun i e => i * e) + j := by
  have hle : Finsupp.single j 1 ≤ m := by
    rw [Finsupp.single_le_iff]; exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
  conv_lhs => rw [← tsub_add_cancel_of_le hle]
  rw [Finsupp.sum_add_index' (fun i => mul_zero i) (fun i a b => mul_add i a b)]
  simp

/-- Weighted homogeneity: every monomial of `zp F W k` has weight `k` in the weights `i ↦ i`. -/
theorem zp_weight (F W : Finset ℕ) (k : ℕ) {m : ℕ →₀ ℕ} (hm : (zp F W k).coeff m ≠ 0) :
    m.sum (fun i e => i * e) = k := by
  induction k using Nat.strong_induction_on generalizing m with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [zp_zero] at hm; simp at hm
    · rw [zp_rec F W hk, coeff_add'] at hm
      by_contra hne
      apply hm
      have h1 : (if sgn F k ≠ sgn W k then (X k : VRing) else 0).coeff m = 0 := by
        split_ifs
        · rw [coeff_X', if_neg]
          intro h
          apply hne
          rw [← h]
          simp
        · simp
      have h2 : (∑ j ∈ Ioo 0 k, if sgn F j ≠ sgn W k then X j * zp F W (k - j) else 0).coeff m
          = 0 := by
        rw [coeff_sum]
        apply Finset.sum_eq_zero
        intro j hj
        have hj' := Finset.mem_Ioo.mp hj
        split_ifs
        · rw [coeff_X_mul']
          split_ifs with hjm
          · by_contra hne2
            have := ih (k - j) (by omega) hne2
            apply hne
            rw [wt_sub_single hjm, this]
            omega
          · rfl
        · simp
      rw [h1, h2]; simp

/-- A first entry: `X[{k}] = [f_k ≠ w_k]`. -/
theorem adm_singleton (F W : Finset ℕ) {k : ℕ} (hk : 0 < k) :
    adm F W {k} = if sgn F k ≠ sgn W k then 1 else 0 := by
  unfold adm mcoef
  have hs : sig {k} = k := by simp [sig]
  rw [hs, zp_rec F W hk, coeff_add', sqf_singleton]
  have h2 : (∑ j ∈ Ioo 0 k, if sgn F j ≠ sgn W k then X j * zp F W (k - j) else 0).coeff
      (Finsupp.single k 1) = 0 := by
    rw [coeff_sum]
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Finset.mem_Ioo.mp hj
    split_ifs
    · rw [coeff_X_mul', if_neg]
      intro h
      rw [Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at h
      omega
    · simp
  rw [h2, add_zero]
  split_ifs <;> simp [coeff_X']

/-- The admissible-permutation rule (`sec:support`): for `|I| > 1`, removing the last entry `j`
leaves an admissible ordering of `I ∖ {j}` and `j` is allowed after weight
`σ(I ∖ {j}) = σ(I) - j` exactly when `f_j ≠ w_{σ(I)}`. -/
theorem adm_rec (F W : Finset ℕ) {I : Finset ℕ} (hI : ∀ i ∈ I, 0 < i) (hc : 1 < I.card) :
    adm F W I = ∑ j ∈ I, if sgn F j ≠ sgn W (sig I) then adm F W (I.erase j) else 0 := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc
  have hlt : ∀ j ∈ I, j < sig I := by
    intro j hj
    rw [sig_erase hj]
    have : 0 < sig (I.erase j) := by
      have hne : (I.erase j).Nonempty := by
        by_cases hja : j = a
        · exact ⟨b, Finset.mem_erase.mpr ⟨fun h => hab (hja.symm.trans h.symm), hb⟩⟩
        · exact ⟨a, Finset.mem_erase.mpr ⟨fun h => hja h.symm, ha⟩⟩
      obtain ⟨x, hx⟩ := hne
      exact lt_of_lt_of_le (hI x (Finset.mem_of_mem_erase hx))
        (Finset.single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hx)
    omega
  have hsigpos : 0 < sig I := lt_of_le_of_lt (Nat.zero_le _) (hlt a ha)
  unfold adm mcoef
  rw [zp_rec F W hsigpos, coeff_add']
  have h1 : (if sgn F (sig I) ≠ sgn W (sig I) then (X (sig I) : VRing) else 0).coeff (sqf I)
      = 0 := by
    split_ifs
    · rw [coeff_X', if_neg]
      intro h
      have ha' : a ∈ (sqf I).support := mem_support_sqf.mpr ha
      have hb' : b ∈ (sqf I).support := mem_support_sqf.mpr hb
      rw [← h, Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at ha' hb'
      exact hab (ha'.trans hb'.symm)
    · simp
  rw [h1, zero_add, coeff_sum]
  have key : ∀ j ∈ Ioo 0 (sig I),
      (if sgn F j ≠ sgn W (sig I) then X j * zp F W (sig I - j) else 0).coeff (sqf I)
        = if j ∈ I then (if sgn F j ≠ sgn W (sig I) then
            (zp F W (sig (I.erase j))).coeff (sqf (I.erase j)) else 0) else 0 := by
    intro j hj
    by_cases hjI : j ∈ I
    · simp only [hjI, if_true]
      split_ifs with hs
      · have e : sig I - j = sig (I.erase j) := by
          have := sig_erase hjI
          omega
        rw [coeff_X_mul', if_pos (mem_support_sqf.mpr hjI), sqf_sub_single hjI, e]
      · simp
    · simp only [hjI, if_false]
      split_ifs
      · rw [coeff_X_mul', if_neg (fun h => hjI (mem_support_sqf.mp h))]
      · simp
  rw [Finset.sum_congr rfl key, ← Finset.sum_filter]
  have hfil : (Ioo 0 (sig I)).filter (· ∈ I) = I := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ioo]
    exact ⟨fun h => h.2, fun h => ⟨⟨hI j h, hlt j h⟩, h⟩⟩
  rw [hfil]

end SkewRibbonClock
