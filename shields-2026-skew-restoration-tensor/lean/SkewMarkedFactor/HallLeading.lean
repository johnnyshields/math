-- TODO-COPIED: skew-area-induction/lean/SkewMarkedFactor/HallLeading.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-marked-factor/lean/SkewMarkedFactor/HallLeading.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewMarkedFactor/HallLeading.lean (spanning ribbon head inclusions)
import SkewMarkedFactor.DiscreteNegative
import SkewMarkedFactor.HallUnitRun

/-!
# Top-degree reduction for the Hall activity lemma

«Discrete interiors at a common period» (`sec:discrete`, `lem:hall-activity`) of
`shields-2026-skew-marked-factor.tex`.

Grade `Λ = ℚ[h₁, h₂, …]` by the number of factors (`cntWeight`, every `h_j` of degree one).  For a
binary profile `(r, l)` the interval fold `intervalFold hPos r l` is the sum of its top component
`leadFold r l`, homogeneous of degree `l.length + 1`, and a polynomial of lower degree.  The top
component drops every contraction at a zero gap, and it is the product of the unit-gap run
polynomials (`leadFold_eq_prod`).

`pDeriv k = hallLead k + hallLow k`, where `hallLead k` preserves the degree
(`h_j ↦ h_{j-k}` for `j > k`) and `hallLow k` lowers it (`h_k ↦ 1`).  Hence the degree-`l.length+1`
part of `pDeriv k (intervalFold hPos r l)` is `hallLead k (leadFold r l)`
(`pDeriv_intervalFold_sub_lead`), and `pDeriv k (intervalFold hPos r l) ≠ 0` as soon as
`hallLead k (leadFold r l) ≠ 0` (`pDeriv_intervalFold_ne_zero`).

`hallLead k` is locally nilpotent for `k > 0`, every unit-gap run polynomial of a binary profile
is nonzero (`intervalFold_hPos_ne_zero`), and one active factor makes their product active
by the last nonzero term in the iterated Leibniz rule (`hall_top_mul_ne_zero`).
-/

noncomputable section

namespace SkewMarkedFactor
namespace HallLeading

open SkewGluing SkewGluing.Plan MvPolynomial

/-! ### The number-of-factors grading -/

/-- The grading of `Λ` in which every `h_j`, `j ≥ 1`, has degree one. -/
def cntWeight : ℕ+ → ℕ := fun _ => 1

theorem isWH_hPos {r : ℕ} (hr : 0 < r) : IsWeightedHomogeneous cntWeight (hPos r) 1 := by
  have h := isWeightedHomogeneous_X ℚ cntWeight (⟨r, hr⟩ : ℕ+)
  have e : hPos r = X (⟨r, hr⟩ : ℕ+) := hPos_pnat ⟨r, hr⟩
  rw [e]
  exact h

theorem isWH_one : IsWeightedHomogeneous cntWeight (1 : Lambda) 0 :=
  isWeightedHomogeneous_one ℚ cntWeight

theorem isWH_sub {a b : Lambda} {m : ℕ} (ha : IsWeightedHomogeneous cntWeight a m)
    (hb : IsWeightedHomogeneous cntWeight b m) : IsWeightedHomogeneous cntWeight (a - b) m :=
  ha.sub hb

theorem weight_sub_single_cnt (d : ℕ+ →₀ ℕ) (i : ℕ+) (hi : i ∈ d.support) :
    Finsupp.weight cntWeight d = Finsupp.weight cntWeight (d - Finsupp.single i 1) + 1 := by
  have h1 : 1 ≤ d i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  have h2 : Finsupp.single i 1 ≤ d := by
    intro j
    by_cases hj : j = i
    · subst hj; simpa using h1
    · simp [Ne.symm hj]
  have h3 : d = (d - Finsupp.single i 1) + Finsupp.single i 1 :=
    (tsub_add_cancel_of_le h2).symm
  conv_lhs => rw [h3]
  rw [map_add]
  simp [Finsupp.weight_apply, Finsupp.sum_single_index, cntWeight]

/-! ### The degree-preserving and degree-lowering parts of `pDeriv` -/

/-- The degree-preserving part of `pDeriv k`: `h_j ↦ h_{j-k}` for `j > k`, and `0` otherwise. -/
def hallLead (k : ℕ) : Derivation ℚ Lambda Lambda :=
  MvPolynomial.mkDerivation ℚ fun m : ℕ+ => if k < (m : ℕ) then hPos ((m : ℕ) - k) else 0

/-- The degree-lowering part of `pDeriv k`: `h_k ↦ 1` and `h_j ↦ 0` for `j ≠ k`. -/
def hallLow (k : ℕ) : Derivation ℚ Lambda Lambda :=
  MvPolynomial.mkDerivation ℚ fun m : ℕ+ => if (m : ℕ) = k then 1 else 0

theorem hallLead_X (k : ℕ) (m : ℕ+) :
    hallLead k (X m) = if k < (m : ℕ) then hPos ((m : ℕ) - k) else 0 := by
  unfold hallLead
  exact MvPolynomial.mkDerivation_X ℚ _ m

theorem hallLow_X (k : ℕ) (m : ℕ+) : hallLow k (X m) = if (m : ℕ) = k then 1 else 0 := by
  unfold hallLow
  exact MvPolynomial.mkDerivation_X ℚ _ m

theorem pDeriv_eq_hallLead_add_hallLow (k : ℕ) : pDeriv k = hallLead k + hallLow k := by
  apply MvPolynomial.derivation_ext
  intro m
  rw [pDeriv_X, Derivation.add_apply, hallLead_X, hallLow_X]
  rcases lt_trichotomy (m : ℕ) k with h | h | h
  · have h1 : ¬ k < (m : ℕ) := by omega
    have h2 : ¬ (m : ℕ) = k := by omega
    have e : hh ((m : ℤ) - k) = 0 := hh_of_neg (by omega)
    rw [e, ite_eq_right h1, ite_eq_right h2]
    try simp
  · have h1 : ¬ k < (m : ℕ) := by omega
    have e : ((m : ℤ) - k) = 0 := by omega
    rw [e, hh_zero, ite_eq_right h1, ite_eq_left h]
    try simp
  · have h2 : ¬ (m : ℕ) = k := by omega
    have e : ((m : ℤ) - k) = (((m : ℕ) - k : ℕ) : ℤ) := by omega
    rw [e, hh_natCast, ite_eq_left h, ite_eq_right h2]
    try simp

/-! ### Homogeneity of the two parts -/

theorem mkDerivation_monomial_homog (g : ℕ+ → Lambda) (e : ℕ)
    (hg : ∀ m, IsWeightedHomogeneous cntWeight (g m) e) {a : ℕ} (d : ℕ+ →₀ ℕ) (c : ℚ)
    (hd : Finsupp.weight cntWeight d = a) :
    IsWeightedHomogeneous cntWeight (MvPolynomial.mkDerivation ℚ g (monomial d c)) (a + e - 1) := by
  classical
  rw [MvPolynomial.mkDerivation_monomial]
  have hsum : (d.sum fun i m => (monomial (d - Finsupp.single i 1) (m : ℚ)) • g i) =
      ∑ i ∈ d.support, (monomial (d - Finsupp.single i 1) ((d i : ℕ) : ℚ) * g i : Lambda) := by
    simp only [Finsupp.sum, smul_eq_mul]
  rw [hsum, MvPolynomial.smul_eq_C_mul]
  refine IsWeightedHomogeneous.C_mul ?_ c
  refine IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hw := weight_sub_single_cnt d i hi
  have h1 : IsWeightedHomogeneous cntWeight
      (monomial (d - Finsupp.single i 1) ((d i : ℕ) : ℚ)) (a - 1) :=
    isWeightedHomogeneous_monomial _ _ _ (by omega)
  have h2 := h1.mul (hg i)
  have e' : a - 1 + e = a + e - 1 := by omega
  rw [e'] at h2
  exact h2

theorem mkDerivation_homog (g : ℕ+ → Lambda) (e : ℕ)
    (hg : ∀ m, IsWeightedHomogeneous cntWeight (g m) e) {a : ℕ} {f : Lambda}
    (hf : IsWeightedHomogeneous cntWeight f a) :
    IsWeightedHomogeneous cntWeight (MvPolynomial.mkDerivation ℚ g f) (a + e - 1) := by
  classical
  have hmono : f = ∑ d ∈ f.support, monomial d (f.coeff d) := MvPolynomial.as_sum f
  have hd : ∀ d ∈ f.support, Finsupp.weight cntWeight d = a := fun d hd =>
    hf (MvPolynomial.mem_support_iff.mp hd)
  rw [hmono, map_sum]
  exact IsWeightedHomogeneous.sum _ _ _ fun d hdm =>
    mkDerivation_monomial_homog g e hg d _ (hd d hdm)

/-- `hallLead k` preserves the number-of-factors degree. -/
theorem hallLead_homog (k : ℕ) {a : ℕ} {f : Lambda} (hf : IsWeightedHomogeneous cntWeight f a) :
    IsWeightedHomogeneous cntWeight (hallLead k f) a := by
  have hgen : ∀ m : ℕ+, IsWeightedHomogeneous cntWeight
      (if k < (m : ℕ) then hPos ((m : ℕ) - k) else 0 : Lambda) 1 := by
    intro m
    by_cases hm : k < (m : ℕ)
    · rw [ite_eq_left hm]
      exact isWH_hPos (by omega)
    · rw [ite_eq_right hm]
      exact isWeightedHomogeneous_zero ℚ cntWeight 1
  unfold hallLead
  have h := mkDerivation_homog
    (fun m : ℕ+ => if k < (m : ℕ) then hPos ((m : ℕ) - k) else 0) 1 hgen hf
  have e : a + 1 - 1 = a := by omega
  rw [e] at h
  exact h

/-- `hallLow k` lowers the number-of-factors degree by one. -/
theorem hallLow_homog (k : ℕ) {a : ℕ} {f : Lambda} (hf : IsWeightedHomogeneous cntWeight f a) :
    IsWeightedHomogeneous cntWeight (hallLow k f) (a - 1) := by
  have hgen : ∀ m : ℕ+, IsWeightedHomogeneous cntWeight
      (if (m : ℕ) = k then 1 else 0 : Lambda) 0 := by
    intro m
    by_cases hm : (m : ℕ) = k
    · rw [ite_eq_left hm]
      exact isWH_one
    · rw [ite_eq_right hm]
      exact isWeightedHomogeneous_zero ℚ cntWeight 0
  unfold hallLow
  have h := mkDerivation_homog (fun m : ℕ+ => if (m : ℕ) = k then 1 else 0) 0 hgen hf
  have e : a + 0 - 1 = a - 1 := by omega
  rw [e] at h
  exact h

/-! ### Polynomials of degree below `n` -/

/-- Every monomial of `E` has fewer than `n` factors. -/
def LowDeg (n : ℕ) (E : Lambda) : Prop :=
  ∀ d : ℕ+ →₀ ℕ, E.coeff d ≠ 0 → Finsupp.weight cntWeight d < n

theorem lowDeg_zero (n : ℕ) : LowDeg n (0 : Lambda) := by
  intro d hd
  exact absurd (by simp) hd

theorem lowDeg_add {n : ℕ} {a b : Lambda} (ha : LowDeg n a) (hb : LowDeg n b) :
    LowDeg n (a + b) := by
  intro d hd
  by_cases h : a.coeff d = 0
  · apply hb d
    intro hb0
    apply hd
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h, hb0, add_zero]
  · exact ha d h

theorem lowDeg_sub {n : ℕ} {a b : Lambda} (ha : LowDeg n a) (hb : LowDeg n b) :
    LowDeg n (a - b) := by
  intro d hd
  by_cases h : a.coeff d = 0
  · apply hb d
    intro hb0
    apply hd
    rw [MvPolynomial.coeff_sub, h, hb0, sub_zero]
  · exact ha d h

theorem lowDeg_neg {n : ℕ} {E : Lambda} (h : LowDeg n E) : LowDeg n (-E) := by
  intro d hd
  apply h d
  intro h0
  apply hd
  rw [MvPolynomial.coeff_neg, h0, neg_zero]

theorem lowDeg_mono {n m : ℕ} {E : Lambda} (h : LowDeg n E) (hnm : n ≤ m) : LowDeg m E :=
  fun d hd => lt_of_lt_of_le (h d hd) hnm

theorem lowDeg_of_homogeneous {n j : ℕ} {x : Lambda}
    (hx : IsWeightedHomogeneous cntWeight x j) (hj : j < n) : LowDeg n x := by
  intro d hd
  rw [hx hd]
  exact hj

/-- A homogeneous polynomial of degree `n` with no monomial of degree `n` is zero. -/
theorem eq_zero_of_homog_lowDeg {n : ℕ} {x : Lambda}
    (hx : IsWeightedHomogeneous cntWeight x n) (hl : LowDeg n x) : x = 0 := by
  apply MvPolynomial.ext
  intro d
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_contra h
  have h1 := hx h
  have h2 := hl d h
  omega

theorem lowDeg_deriv (D : Derivation ℚ Lambda Lambda) {n n' : ℕ}
    (hD : ∀ (d : ℕ+ →₀ ℕ) (c : ℚ), Finsupp.weight cntWeight d < n →
      LowDeg n' (D (monomial d c)))
    {E : Lambda} (hE : LowDeg n E) : LowDeg n' (D E) := by
  classical
  have hmono : E = ∑ d ∈ E.support, monomial d (E.coeff d) := MvPolynomial.as_sum E
  rw [hmono, map_sum]
  refine Finset.sum_induction _ (LowDeg n') (fun a b ha hb => lowDeg_add ha hb)
    (lowDeg_zero _) ?_
  intro d hd
  exact hD d _ (hE d (MvPolynomial.mem_support_iff.mp hd))

theorem lowDeg_homog_mul {n m : ℕ} {y E : Lambda} (hy : IsWeightedHomogeneous cntWeight y m)
    (hE : LowDeg n E) : LowDeg (n + m) (y * E) := by
  classical
  have hmono : E = ∑ d ∈ E.support, monomial d (E.coeff d) := MvPolynomial.as_sum E
  rw [hmono, Finset.mul_sum]
  refine Finset.sum_induction _ (LowDeg (n + m)) (fun a b ha hb => lowDeg_add ha hb)
    (lowDeg_zero _) ?_
  intro d hd
  have hdl : Finsupp.weight cntWeight d < n := hE d (MvPolynomial.mem_support_iff.mp hd)
  have h := hy.mul (isWeightedHomogeneous_monomial cntWeight d (E.coeff d) rfl)
  exact lowDeg_of_homogeneous h (by omega)

theorem lowDeg_hallLead (k : ℕ) {n : ℕ} {E : Lambda} (hE : LowDeg n E) :
    LowDeg n (hallLead k E) :=
  lowDeg_deriv (hallLead k) (fun d c hd => lowDeg_of_homogeneous
    (hallLead_homog k (isWeightedHomogeneous_monomial cntWeight d c rfl)) hd) hE

theorem lowDeg_hallLow (k : ℕ) {n : ℕ} {E : Lambda} (hE : LowDeg n E) :
    LowDeg n (hallLow k E) :=
  lowDeg_deriv (hallLow k) (fun d c hd => lowDeg_of_homogeneous
    (hallLow_homog k (isWeightedHomogeneous_monomial cntWeight d c rfl)) (by omega)) hE

/-! ### Extraction of the top component of `pDeriv` -/

theorem pDeriv_add_split (k : ℕ) (L E : Lambda) :
    pDeriv k (L + E) = hallLead k L + (hallLead k E + hallLow k L + hallLow k E) := by
  rw [pDeriv_eq_hallLead_add_hallLow]
  simp only [Derivation.add_apply, map_add]
  ring

theorem lowDeg_rest {k n : ℕ} (hn : 0 < n) {L E : Lambda}
    (hL : IsWeightedHomogeneous cntWeight L n) (hE : LowDeg n E) :
    LowDeg n (hallLead k E + hallLow k L + hallLow k E) :=
  lowDeg_add (lowDeg_add (lowDeg_hallLead k hE)
    (lowDeg_of_homogeneous (hallLow_homog k hL) (by omega))) (lowDeg_hallLow k hE)

/-- If `L` is homogeneous of degree `n > 0` and `E` has degree below `n`, the degree-`n` part of
`pDeriv k (L + E)` is `hallLead k L`, so it is nonzero whenever `hallLead k L` is. -/
theorem pDeriv_ne_zero_of_lead (k : ℕ) {n : ℕ} (hn : 0 < n) {L E : Lambda}
    (hL : IsWeightedHomogeneous cntWeight L n) (hE : LowDeg n E) (h : hallLead k L ≠ 0) :
    pDeriv k (L + E) ≠ 0 := by
  intro h0
  rw [pDeriv_add_split] at h0
  have hR := lowDeg_rest (k := k) hn hL hE
  have hneg : hallLead k L = -(hallLead k E + hallLow k L + hallLow k E) := by
    linear_combination h0
  apply h
  apply eq_zero_of_homog_lowDeg (n := n) (hallLead_homog k hL)
  rw [hneg]
  exact lowDeg_neg hR

/-! ### The top component of an interval fold -/

theorem binaryProfile_of_le {r s : ℕ} {l : List (ℕ × ℕ)} (h : BinaryProfile r l)
    (hrs : r ≤ s) : BinaryProfile s l := by
  cases l with
  | nil => trivial
  | cons gu l =>
    obtain ⟨g, u⟩ := gu
    exact ⟨h.1, h.2.1.trans_le hrs, h.2.2⟩

/-- `intervalFold hPos` with every contraction at a zero gap dropped. -/
def leadFold : ℕ → List (ℕ × ℕ) → Lambda
  | r, [] => hPos r
  | r, (g, u) :: l =>
    if g = 0 then hPos r * leadFold u l
    else hPos r * leadFold u l - hPos g * leadFold (r + u - g) l

/-- For a binary profile, `leadFold` is homogeneous of degree `l.length + 1` and differs from
`intervalFold hPos` by a polynomial of lower degree. -/
theorem leadFold_homog_low : ∀ (l : List (ℕ × ℕ)) (r : ℕ), 0 < r → BinaryProfile r l →
    IsWeightedHomogeneous cntWeight (leadFold r l) (l.length + 1) ∧
      LowDeg (l.length + 1) (intervalFold hPos r l - leadFold r l)
  | [], r, hr, _ => by
    refine ⟨isWH_hPos hr, ?_⟩
    have e : intervalFold hPos r [] - leadFold r [] = 0 := sub_self _
    rw [e]
    exact lowDeg_zero _
  | (g, u) :: l, r, hr, hb => by
    have hlen : ((g, u) :: l).length + 1 = l.length + 1 + 1 := rfl
    rw [hlen]
    obtain ⟨hg, hgr, hgu, hu⟩ := hb
    have hup : 0 < u := by omega
    have hs : 0 < r + u - g := by omega
    obtain ⟨hL1, hlow1⟩ := leadFold_homog_low l u hup hu
    obtain ⟨hL2, hlow2⟩ :=
      leadFold_homog_low l (r + u - g) hs (binaryProfile_of_le hu (by omega))
    have hF2 : LowDeg (l.length + 1 + 1) (intervalFold hPos (r + u - g) l) := by
      have e : intervalFold hPos (r + u - g) l =
          leadFold (r + u - g) l + (intervalFold hPos (r + u - g) l - leadFold (r + u - g) l) := by
        ring
      rw [e]
      exact lowDeg_add (lowDeg_of_homogeneous hL2 (by omega)) (lowDeg_mono hlow2 (by omega))
    have hg' : g = 0 ∨ g = 1 := by omega
    rcases hg' with rfl | rfl
    · have hlead : leadFold r ((0, u) :: l) = hPos r * leadFold u l := by
        rw [leadFold, ite_eq_left rfl]
      have hint : intervalFold hPos r ((0, u) :: l) =
          hPos r * intervalFold hPos u l - hPos 0 * intervalFold hPos (r + u - 0) l := rfl
      refine ⟨?_, ?_⟩
      · rw [hlead]
        have h := (isWH_hPos hr).mul hL1
        have e : 1 + (l.length + 1) = l.length + 1 + 1 := by omega
        rw [e] at h
        exact h
      · rw [hint, hlead]
        have e : hPos r * intervalFold hPos u l - hPos 0 * intervalFold hPos (r + u - 0) l -
            hPos r * leadFold u l =
            hPos r * (intervalFold hPos u l - leadFold u l) -
              intervalFold hPos (r + u - 0) l := by
          rw [hPos_zero]
          ring
        rw [e]
        exact lowDeg_sub (lowDeg_homog_mul (isWH_hPos hr) hlow1) hF2
    · have h0 : ¬ (1 : ℕ) = 0 := by omega
      have hlead : leadFold r ((1, u) :: l) =
          hPos r * leadFold u l - hPos 1 * leadFold (r + u - 1) l := by
        rw [leadFold, ite_eq_right h0]
      have hint : intervalFold hPos r ((1, u) :: l) =
          hPos r * intervalFold hPos u l - hPos 1 * intervalFold hPos (r + u - 1) l := rfl
      have h1pos : IsWeightedHomogeneous cntWeight (hPos 1) 1 := isWH_hPos (by norm_num)
      refine ⟨?_, ?_⟩
      · rw [hlead]
        have h1 := (isWH_hPos hr).mul hL1
        have h2 := h1pos.mul hL2
        have e : 1 + (l.length + 1) = l.length + 1 + 1 := by omega
        rw [e] at h1 h2
        exact isWH_sub h1 h2
      · rw [hint, hlead]
        have e : hPos r * intervalFold hPos u l - hPos 1 * intervalFold hPos (r + u - 1) l -
            (hPos r * leadFold u l - hPos 1 * leadFold (r + u - 1) l) =
            hPos r * (intervalFold hPos u l - leadFold u l) -
              hPos 1 * (intervalFold hPos (r + u - 1) l - leadFold (r + u - 1) l) := by
          ring
        rw [e]
        exact lowDeg_sub (lowDeg_homog_mul (isWH_hPos hr) hlow1)
          (lowDeg_homog_mul h1pos hlow2)

/-- **Top component of `pDeriv k` on an interval fold.**  Up to a polynomial of degree below
`l.length + 1`, `pDeriv k (intervalFold hPos r l)` is `hallLead k (leadFold r l)`. -/
theorem pDeriv_intervalFold_sub_lead (k : ℕ) {r : ℕ} {l : List (ℕ × ℕ)} (hr : 0 < r)
    (hb : BinaryProfile r l) :
    LowDeg (l.length + 1)
      (pDeriv k (intervalFold hPos r l) - hallLead k (leadFold r l)) := by
  obtain ⟨hL, hlow⟩ := leadFold_homog_low l r hr hb
  have h1 : intervalFold hPos r l =
      leadFold r l + (intervalFold hPos r l - leadFold r l) := by ring
  rw [h1, pDeriv_add_split]
  have e : hallLead k (leadFold r l) +
      (hallLead k (intervalFold hPos r l - leadFold r l) + hallLow k (leadFold r l) +
        hallLow k (intervalFold hPos r l - leadFold r l)) - hallLead k (leadFold r l) =
      hallLead k (intervalFold hPos r l - leadFold r l) + hallLow k (leadFold r l) +
        hallLow k (intervalFold hPos r l - leadFold r l) := by ring
  rw [e]
  exact lowDeg_rest (by omega) hL hlow

/-- **Noncancellation from the top component.**  If `hallLead k` does not kill the top component
`leadFold r l`, then `pDeriv k` does not kill the interval fold. -/
theorem pDeriv_intervalFold_ne_zero (k : ℕ) {r : ℕ} {l : List (ℕ × ℕ)} (hr : 0 < r)
    (hb : BinaryProfile r l) (h : hallLead k (leadFold r l) ≠ 0) :
    pDeriv k (intervalFold hPos r l) ≠ 0 := by
  obtain ⟨hL, hlow⟩ := leadFold_homog_low l r hr hb
  have h1 : leadFold r l + (intervalFold hPos r l - leadFold r l) = intervalFold hPos r l := by
    ring
  have h2 := pDeriv_ne_zero_of_lead k (show 0 < l.length + 1 by omega) hL hlow h
  rwa [h1] at h2

/-! ### Unit-gap runs -/

/-- The rows after the first, cut at every zero gap: the later rows of the first run, and the
remaining runs as (first row, later rows).  It does not depend on the first row. -/
def runSplit : List (ℕ × ℕ) → List ℕ × List (ℕ × List ℕ)
  | [] => ([], [])
  | (g, u) :: l =>
    if g = 0 then ([], (u, (runSplit l).1) :: (runSplit l).2)
    else (u :: (runSplit l).1, (runSplit l).2)

/-- The runs of the profile `(r, l)`: (first row, later rows) of each run, in order. -/
def runList (r : ℕ) (l : List (ℕ × ℕ)) : List (ℕ × List ℕ) :=
  (r, (runSplit l).1) :: (runSplit l).2

/-- The product of the unit-gap run polynomials of all runs but the first. -/
def tailProd (l : List (ℕ × ℕ)) : Lambda :=
  ((runSplit l).2.map fun q => hallUnitRun q.1 q.2).prod

theorem runSplit_fst_zero (u : ℕ) (l : List (ℕ × ℕ)) : (runSplit ((0, u) :: l)).1 = [] := by
  simp [runSplit]

theorem runSplit_snd_zero (u : ℕ) (l : List (ℕ × ℕ)) :
    (runSplit ((0, u) :: l)).2 = (u, (runSplit l).1) :: (runSplit l).2 := by
  simp [runSplit]

theorem runSplit_fst_pos {g : ℕ} (hg : g ≠ 0) (u : ℕ) (l : List (ℕ × ℕ)) :
    (runSplit ((g, u) :: l)).1 = u :: (runSplit l).1 := by
  simp [runSplit, hg]

theorem runSplit_snd_pos {g : ℕ} (hg : g ≠ 0) (u : ℕ) (l : List (ℕ × ℕ)) :
    (runSplit ((g, u) :: l)).2 = (runSplit l).2 := by
  simp [runSplit, hg]

theorem tailProd_zero (u : ℕ) (l : List (ℕ × ℕ)) :
    tailProd ((0, u) :: l) = hallUnitRun u (runSplit l).1 * tailProd l := by
  simp [tailProd, runSplit_snd_zero]

theorem tailProd_pos {g : ℕ} (hg : g ≠ 0) (u : ℕ) (l : List (ℕ × ℕ)) :
    tailProd ((g, u) :: l) = tailProd l := by
  simp [tailProd, runSplit_snd_pos hg]

theorem binaryProfile_gaps {l : List (ℕ × ℕ)} : ∀ {r : ℕ}, BinaryProfile r l →
    ∀ p ∈ l, p.1 ≤ 1 := by
  induction l with
  | nil =>
    intro r _ p hp
    simp at hp
  | cons gu l ih =>
    intro r h p hp
    obtain ⟨g, u⟩ := gu
    obtain ⟨hg, -, -, hu⟩ := h
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hg
    · exact ih hu p hp'

/-- The top component of an interval fold with gaps in `{0, 1}` factors as the product of the
unit-gap run polynomials. -/
theorem leadFold_eq : ∀ (l : List (ℕ × ℕ)), (∀ p ∈ l, p.1 ≤ 1) → ∀ r : ℕ,
    leadFold r l = hallUnitRun r (runSplit l).1 * tailProd l
  | [], _, r => by
    simp [leadFold, runSplit, tailProd, hur_run_nil]
  | (g, u) :: l, hg, r => by
    have hg1 : g ≤ 1 := hg (g, u) (List.mem_cons_self ..)
    have hl : ∀ p ∈ l, p.1 ≤ 1 := fun p hp => hg p (List.mem_cons_of_mem _ hp)
    have ih := leadFold_eq l hl
    by_cases h0 : g = 0
    · subst h0
      rw [leadFold, ite_eq_left rfl, ih u, runSplit_fst_zero, tailProd_zero, hur_run_nil]
    · obtain rfl : g = 1 := by omega
      rw [leadFold, ite_eq_right h0, ih u, ih (r + u - 1), runSplit_fst_pos h0, tailProd_pos h0,
        hur_run_cons]
      ring

theorem leadFold_eq_prod {l : List (ℕ × ℕ)} (hg : ∀ p ∈ l, p.1 ≤ 1) (r : ℕ) :
    leadFold r l = ((runList r l).map fun q => hallUnitRun q.1 q.2).prod := by
  rw [leadFold_eq l hg r]
  simp [runList, tailProd]

/-- The runs of a binary profile are binary profiles with positive first row. -/
theorem runSplit_binary : ∀ (l : List (ℕ × ℕ)) (r : ℕ), BinaryProfile r l →
    BinaryProfile r ((runSplit l).1.map fun u => (1, u)) ∧
      ∀ q ∈ (runSplit l).2, 0 < q.1 ∧ BinaryProfile q.1 (q.2.map fun u => (1, u))
  | [], r, _ => by
    refine ⟨?_, ?_⟩
    · simp [runSplit, BinaryProfile]
    · simp [runSplit]
  | (g, u) :: l, r, hb => by
    obtain ⟨hg, hgr, hgu, hu⟩ := hb
    obtain ⟨ih1, ih2⟩ := runSplit_binary l u hu
    by_cases h0 : g = 0
    · subst h0
      refine ⟨?_, ?_⟩
      · rw [runSplit_fst_zero]
        trivial
      · rw [runSplit_snd_zero]
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨(show 0 < u by omega), ih1⟩
        · exact ih2 q hq'
    · obtain rfl : g = 1 := by omega
      refine ⟨?_, ?_⟩
      · rw [runSplit_fst_pos h0]
        exact ⟨le_rfl, hgr, hgu, ih1⟩
      · rw [runSplit_snd_pos h0]
        exact ih2

/-- If some gap is nonzero, some run has at least two rows. -/
theorem exists_long_run : ∀ l : List (ℕ × ℕ), (∃ p ∈ l, p.1 ≠ 0) →
    (runSplit l).1 ≠ [] ∨ ∃ q ∈ (runSplit l).2, q.2 ≠ []
  | [], ⟨p, hp, _⟩ => by simp at hp
  | (g, u) :: l, h => by
    by_cases h0 : g = 0
    · subst h0
      obtain ⟨p, hp, hp0⟩ := h
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact (hp0 rfl).elim
      · rcases exists_long_run l ⟨p, hp', hp0⟩ with h1 | ⟨q, hq, hq0⟩
        · right
          refine ⟨(u, (runSplit l).1), ?_, h1⟩
          rw [runSplit_snd_zero]
          exact List.mem_cons_self ..
        · right
          refine ⟨q, ?_, hq0⟩
          rw [runSplit_snd_zero]
          exact List.mem_cons_of_mem _ hq
    · left
      rw [runSplit_fst_pos h0]
      exact List.cons_ne_nil _ _

/-! ### Nonvanishing of unit-gap runs -/

theorem specAlg_hPos_negComplete (x : ℚ) (r : ℕ) :
    specAlg (-x) (hPos r) = negComplete x r := by
  cases r with
  | zero => simp [negComplete, hPos_zero]
  | succ n => exact spec_hPos_negative x n

theorem map_intervalFold {R : Type*} [CommRing R] (φ : Lambda →+* R) (H : ℕ → R)
    (hH : ∀ j, φ (hPos j) = H j) (l : List (ℕ × ℕ)) :
    ∀ r : ℕ, φ (intervalFold hPos r l) = intervalFold H r l := by
  induction l with
  | nil =>
    intro r
    simp only [intervalFold, hH]
  | cons gu l ih =>
    intro r
    obtain ⟨g, u⟩ := gu
    simp only [intervalFold, map_sub, map_mul, hH, ih]

/-- A binary profile's interval fold is nonzero, by its sign at the negative fractional
alphabet. -/
theorem intervalFold_hPos_ne_zero {r : ℕ} (hr : 0 < r) {l : List (ℕ × ℕ)}
    (hb : BinaryProfile r l) : intervalFold hPos r l ≠ 0 := by
  intro h0
  have hx₀ : (0 : ℚ) < 1 / 2 := by norm_num
  have hx₁ : (1 / 2 : ℚ) < 1 := by norm_num
  have hpos := (signed_interval_specialization_pos hx₀ hx₁ l).1 r hr hb
  rw [intervalFold_sign (1 / 2) l r hr hb] at hpos
  have hmap := map_intervalFold (specAlg (-(1 / 2 : ℚ))).toRingHom (negComplete (1 / 2))
    (fun j => specAlg_hPos_negComplete (1 / 2) j) l r
  rw [h0, map_zero] at hmap
  rw [← hmap, mul_zero] at hpos
  exact lt_irrefl _ hpos

theorem unitRun_ne_zero_of_runList {r : ℕ} {l : List (ℕ × ℕ)} (hr : 0 < r)
    (hb : BinaryProfile r l) : ∀ q ∈ runList r l, hallUnitRun q.1 q.2 ≠ 0 := by
  obtain ⟨h1, h2⟩ := runSplit_binary l r hb
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq'
  · exact intervalFold_hPos_ne_zero hr h1
  · obtain ⟨hp, hbq⟩ := h2 q hq'
    exact intervalFold_hPos_ne_zero hp hbq

theorem hallLow_eq_pderiv (k : ℕ+) : hallLow (k : ℕ) = MvPolynomial.pderiv k := by
  apply MvPolynomial.derivation_ext
  intro m
  rw [hallLow_X]
  by_cases h : m = k
  · subst m
    rw [ite_eq_left rfl, MvPolynomial.pderiv_X_self]
  · have h' : ¬ ((m : ℕ) = (k : ℕ)) := fun e => h (PNat.coe_injective e)
    rw [ite_eq_right h', MvPolynomial.pderiv_X_of_ne h]

/-- The leading Hall operator agrees with the degree-preserving derivation on positive modes. -/
theorem hallLead_eq_hallTopDeriv (k : ℕ+) : hallLead (k : ℕ) = hallTopDeriv k := by
  rw [hallTopDeriv, ← hallLow_eq_pderiv]
  exact eq_sub_of_add_eq (pDeriv_eq_hallLead_add_hallLow _).symm

private theorem prod_ne_zero (L : List Lambda) (hne : ∀ f ∈ L, f ≠ 0) :
    L.prod ≠ 0 := by
  induction L with
  | nil => simp
  | cons f L ih =>
    exact mul_ne_zero (hne f (List.mem_cons_self ..))
      (ih fun g hg => hne g (List.mem_cons_of_mem _ hg))

/-- A product of nonzero run polynomials with one active factor is active. -/
theorem hallLead_prod_ne_zero {k : ℕ} (hk : 0 < k) (L : List Lambda) (hne : ∀ f ∈ L, f ≠ 0)
    (hact : ∃ f ∈ L, hallLead k f ≠ 0) : hallLead k L.prod ≠ 0 := by
  let kp : ℕ+ := ⟨k, hk⟩
  have hd : hallLead k = hallTopDeriv kp := hallLead_eq_hallTopDeriv kp
  rw [hd] at hact ⊢
  induction L with
  | nil => simp at hact
  | cons f L ih =>
    obtain ⟨g, hg, hact⟩ := hact
    have ht : ∀ q ∈ L, q ≠ 0 := fun q hq => hne q (List.mem_cons_of_mem _ hq)
    rw [List.prod_cons]
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hall_top_mul_ne_zero kp hact (prod_ne_zero L ht)
    · rw [mul_comm]
      exact hall_top_mul_ne_zero kp (ih ht ⟨g, hg, hact⟩) (hne f (List.mem_cons_self ..))

/-! ### The reduction -/

/-- **Reduction from unit-gap activity to `pDeriv k ≠ 0`.**  Let `(r, l)` be a binary profile.  If
`hallLead k` does not kill the unit-gap run polynomial of some run, then
`pDeriv k (intervalFold hPos r l) ≠ 0`.  No intermediate fact is assumed: the runs are nonzero
by `intervalFold_hPos_ne_zero`, the product does not cancel by `hallLead_prod_ne_zero`, and the
top component is extracted by `pDeriv_intervalFold_ne_zero`. -/
theorem pDeriv_intervalFold_ne_zero_of_active_run {k : ℕ} (hk : 0 < k) {r : ℕ}
    {l : List (ℕ × ℕ)} (hr : 0 < r) (hb : BinaryProfile r l)
    (hact : ∃ q ∈ runList r l, hallLead k (hallUnitRun q.1 q.2) ≠ 0) :
    pDeriv k (intervalFold hPos r l) ≠ 0 := by
  apply pDeriv_intervalFold_ne_zero k hr hb
  rw [leadFold_eq_prod (binaryProfile_gaps hb) r]
  apply hallLead_prod_ne_zero hk
  · intro f hf
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
    exact unitRun_ne_zero_of_runList hr hb q hq
  · obtain ⟨q, hq, h⟩ := hact
    exact ⟨_, List.mem_map.mpr ⟨q, hq, rfl⟩, h⟩

/-- Modes two and three: an active run for `hallLead 2` or `hallLead 3` gives `pDeriv 2` or
`pDeriv 3` nonzero on the interval fold. -/
theorem pDeriv_two_or_three_ne_zero {r : ℕ} {l : List (ℕ × ℕ)} (hr : 0 < r)
    (hb : BinaryProfile r l)
    (hact : ∃ q ∈ runList r l,
      hallLead 2 (hallUnitRun q.1 q.2) ≠ 0 ∨ hallLead 3 (hallUnitRun q.1 q.2) ≠ 0) :
    pDeriv 2 (intervalFold hPos r l) ≠ 0 ∨ pDeriv 3 (intervalFold hPos r l) ≠ 0 := by
  obtain ⟨q, hq, h | h⟩ := hact
  · exact Or.inl (pDeriv_intervalFold_ne_zero_of_active_run (by norm_num) hr hb ⟨q, hq, h⟩)
  · exact Or.inr (pDeriv_intervalFold_ne_zero_of_active_run (by norm_num) hr hb ⟨q, hq, h⟩)

end HallLeading
end SkewMarkedFactor

end
