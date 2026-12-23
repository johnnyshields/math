/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCoarsenings.LocalAlternativeProof
import SkewRibbonCoarsenings.OddCharacteristic

/-!
# Recognition over an arbitrary coefficient ring

Formalizes `shields-2026-skew-ribbon-coarsenings.tex`, sections `sec:recognition` and `sec:depth`
(`cor:modular-budget`, `eq:ring-recognition`, `cor:odd-characteristic`,
`eq:signed-ring-recognition`, `rem:exact-scope`).

For a commutative unital ring `A`, `ringImage A : Λ_ℤ →+* A[h₁, h₂, …]` is the coefficientwise
image `F ↦ F_A`, and `truncLTA A s F` is the sum of the homogeneous components of ordinary degree
`< s`, so `F_A^{[≤ H(n)]}` is `truncLTA A (H n + 1) (ringImage A F)`.  The hypothesis on `A` is
`(2 : A) ≠ 0` (hence `1 ≠ 0`); neither `2` nor any factorial is inverted.  The proofs use only that
the integer coefficient difference supplied by `prop:budget` lies in `{-2, -1, 1, 2}` and that
each such integer is nonzero in `A`.  Sorry-free.
-/

namespace SkewRibbonCoarsenings

open MvPolynomial

/-- The coefficientwise image `F ↦ F_A` of `Λ_ℤ` in `A[h₁, h₂, …]`. -/
noncomputable def ringImage (A : Type*) [CommRing A] : Lam →+* MvPolynomial ℕ+ A :=
  MvPolynomial.map (Int.castRingHom A)

lemma coeff_ringImage {A : Type*} [CommRing A] (f : Lam) (d : ℕ+ →₀ ℕ) :
    (ringImage A f).coeff d = ((f.coeff d : ℤ) : A) := by
  simp [ringImage, MvPolynomial.coeff_map]

/-- The ordinary-degree truncation `F^{[< s]}` of a polynomial over `A`. -/
noncomputable def truncLTA (A : Type*) [CommRing A] (s : ℕ) (f : MvPolynomial ℕ+ A) :
    MvPolynomial ℕ+ A :=
  ∑ i ∈ Finset.range s, MvPolynomial.homogeneousComponent i f

lemma coeff_truncLTA {A : Type*} [CommRing A] (s : ℕ) (f : MvPolynomial ℕ+ A) (m : ℕ+ →₀ ℕ) :
    (truncLTA A s f).coeff m = if Finsupp.degree m < s then f.coeff m else 0 := by
  unfold truncLTA
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_homogeneousComponent]
  rw [Finset.sum_ite_eq (Finset.range s) (Finsupp.degree m) (fun _ => f.coeff m)]
  simp

/-- A nonzero integer of absolute value at most two stays nonzero in a ring with `2 ≠ 0`. -/
lemma intCast_ne_zero_of_mem {A : Type*} [CommRing A] (h2 : (2 : A) ≠ 0) {D : ℤ}
    (hD : D ∈ ({-2, -1, 1, 2} : Set ℤ)) : ((D : ℤ) : A) ≠ 0 := by
  have h1 : (1 : A) ≠ 0 := fun h => h2 (by
    have : (2 : A) = 1 + 1 := by norm_num
    rw [this, h]; simp)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD
  rcases hD with rfl | rfl | rfl | rfl
  · simpa using h2
  · simpa using h1
  · simpa using h1
  · simpa using h2

/-- `(2 : ZMod q) ≠ 0` for `q ≥ 3`. -/
lemma two_ne_zero_zmod {q : ℕ} (hq : 3 ≤ q) : (2 : ZMod q) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  omega

/-- Base change: equal integral inventories have equal truncated images over `A`. -/
lemma truncLTA_eq_of_eq {A : Type*} [CommRing A] (s : ℕ) {f g : Lam} (h : f = g) :
    truncLTA A s (ringImage A f) = truncLTA A s (ringImage A g) := by rw [h]

/-- The coefficient of the truncation at a monomial of ordinary degree at most `s` is the image of
the integer coefficient. -/
lemma coeff_truncLTA_ringImage {A : Type*} [CommRing A] {s : ℕ} (f : Lam) {d : ℕ+ →₀ ℕ}
    (hd : d.degree ≤ s) :
    (truncLTA A (s + 1) (ringImage A f)).coeff d = ((f.coeff d : ℤ) : A) := by
  rw [coeff_truncLTA, if_pos (by omega), coeff_ringImage]

/-- `cor:modular-budget`, `eq:ring-recognition`: for a budget `H` as in `prop:budget` and a
commutative unital ring `A` with `2 ≠ 0`, the ordinary coefficients through `H(n)` of the images
`(G_β)_A`, `(G_γ)_A` agree exactly when `G_β = G_γ` over `ℤ`.  A coefficient difference in
`{-2, -1, 1, 2}` supplied by `prop:budget` survives in `A`; nothing is inverted. -/
theorem ring_recognition {H : ℕ → ℕ} (hH : MonotoneDvd H) (hc : BudgetCovers H)
    {A : Type*} [CommRing A] (h2 : (2 : A) ≠ 0) {n : ℕ} (hn : 1 ≤ n) {S S' : Finset ℕ}
    (hS : IsCutSet n S) (hS' : IsCutSet n S') :
    truncLTA A (H n + 1) (ringImage A (G n S)) = truncLTA A (H n + 1) (ringImage A (G n S')) ↔
      G n S = G n S' := by
  refine ⟨fun h => ?_, truncLTA_eq_of_eq _⟩
  by_contra hne
  rcases budget_recognition hH (localAlternative_of_covers hc) hn hS hS' with
    ⟨⟨hw, _⟩, _⟩ | ⟨⟨lam, hpos, _, hcard, hdiff, _⟩, _⟩
  · exact hne hw.G_eq
  · have hd : (Multiset.toFinsupp (posParts lam)).degree ≤ H n := by
      rw [degree_toFinsupp, card_posParts hpos]; exact hcard
    have h1 := congrArg (fun f => f.coeff (Multiset.toFinsupp (posParts lam))) h
    simp only [coeff_truncLTA_ringImage _ hd, coeff_G (by omega) hS lam hpos,
      coeff_G (by omega) hS' lam hpos] at h1
    refine intCast_ne_zero_of_mem h2 (D := (mult n S lam : ℤ) - mult n S' lam) hdiff ?_
    push_cast
    rw [sub_eq_zero]
    exact_mod_cast h1

/-- `cor:modular-budget`, full images: equality of the complete images `(G_β)_A = (G_γ)_A` is also
equivalent to `G_β = G_γ` over `ℤ`. -/
theorem ring_recognition_full {H : ℕ → ℕ} (hH : MonotoneDvd H) (hc : BudgetCovers H)
    {A : Type*} [CommRing A] (h2 : (2 : A) ≠ 0) {n : ℕ} (hn : 1 ≤ n) {S S' : Finset ℕ}
    (hS : IsCutSet n S) (hS' : IsCutSet n S') :
    ringImage A (G n S) = ringImage A (G n S') ↔ G n S = G n S' :=
  ⟨fun h => (ring_recognition hH hc h2 hn hS hS').mp (by rw [h]),
    fun h => by rw [h]⟩

/-- `cor:modular-budget`, final clause: for `q ≥ 3`, the truncations through `H(n)` of the images
in `ZMod q` agree exactly when `G_β = G_γ`. -/
theorem ring_recognition_zmod {H : ℕ → ℕ} (hH : MonotoneDvd H) (hc : BudgetCovers H) {q : ℕ}
    (hq : 3 ≤ q) {n : ℕ} (hn : 1 ≤ n) {S S' : Finset ℕ} (hS : IsCutSet n S)
    (hS' : IsCutSet n S') :
    truncLTA (ZMod q) (H n + 1) (ringImage (ZMod q) (G n S)) =
      truncLTA (ZMod q) (H n + 1) (ringImage (ZMod q) (G n S')) ↔ G n S = G n S' :=
  ring_recognition hH hc (two_ne_zero_zmod hq) hn hS hS'

/-! ### `cor:odd-characteristic` over a ring -/

lemma two_le_of_card_ne {n : ℕ} {S S' : Finset ℕ} (hS : IsCutSet n S) (hS' : IsCutSet n S')
    (h : S.card ≠ S'.card) : 2 ≤ n := by
  by_contra hn
  have h1 : ∀ T : Finset ℕ, IsCutSet n T → T = ∅ := by
    intro T hT
    refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
    have := Finset.mem_Ioo.mp (hT hx)
    omega
  rw [h1 S hS, h1 S' hS'] at h
  exact h rfl

lemma neg_one_pow_eq_of_parity {a b : ℕ} (h : Even a ↔ Even b) :
    (-1 : ℤ) ^ a = (-1) ^ b := by
  rcases Nat.even_or_odd a with ha | ha
  · rw [ha.neg_one_pow, (h.mp ha).neg_one_pow]
  · have hb : Odd b := Nat.not_even_iff_odd.mp (fun hb => Nat.not_even_iff_odd.mpr ha (h.mpr hb))
    rw [ha.neg_one_pow, hb.neg_one_pow]

/-- `cor:odd-characteristic`: if `r_β ≠ r_γ` for compositions of weight `n` and `H` is a budget as
in `prop:budget`, the difference has an `h`-coefficient in `{-2, -1, 1, 2}` of ordinary degree at
most `H(n)`.  For lengths of opposite parity the coefficient of `h_n` differs by `±2` (one block);
for equal parity `eq:ribbon-expansion` changes each unsigned coefficient difference only by a sign,
and `prop:budget` applies. -/
theorem ribbon_difference_coeff {H : ℕ → ℕ} (hH : MonotoneDvd H) (hc : BudgetCovers H) {n : ℕ}
    (hn : 1 ≤ n) {S S' : Finset ℕ} (hS : IsCutSet n S) (hS' : IsCutSet n S')
    (hne : ribbon n S ≠ ribbon n S') :
    ∃ d : ℕ+ →₀ ℕ, d.degree ≤ H n ∧
      ((ribbon n S).coeff d - (ribbon n S').coeff d) ∈ ({-2, -1, 1, 2} : Set ℤ) := by
  by_cases hpar : Even S.card ↔ Even S'.card
  · have hG : G n S ≠ G n S' := fun h => hne ((ribbon_eq_iff hn hS hS').mpr h)
    rcases budget_recognition hH (localAlternative_of_covers hc) hn hS hS' with
      ⟨⟨hw, _⟩, _⟩ | ⟨⟨lam, hpos, _, hcard, hdiff, _⟩, _⟩
    · exact absurd hw.G_eq hG
    · refine ⟨Multiset.toFinsupp (posParts lam), ?_, ?_⟩
      · rw [degree_toFinsupp, card_posParts hpos]; exact hcard
      · rw [coeff_ribbon hn hS, coeff_ribbon hn hS', coeff_G (by omega) hS lam hpos,
          coeff_G (by omega) hS' lam hpos]
        have hs : (-1 : ℤ) ^ (S.card + 1 + (Multiset.toFinsupp (posParts lam)).degree) =
            (-1) ^ (S'.card + 1 + (Multiset.toFinsupp (posParts lam)).degree) :=
          neg_one_pow_eq_of_parity (by simp only [Nat.even_add, hpar])
        rw [hs, ← mul_sub]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdiff ⊢
        rcases neg_one_pow_eq_or ℤ (S'.card + 1 + (Multiset.toFinsupp (posParts lam)).degree) with
          h1 | h1 <;> rw [h1] <;> omega
  · have h2n : 2 ≤ n := two_le_of_card_ne hS hS' (fun h => hpar (by rw [h]))
    refine ⟨Finsupp.single (Nat.toPNat n hn) 1, ?_, ?_⟩
    · have := hc.two n h2n
      have hdeg : (Finsupp.single (Nat.toPNat n hn) 1).degree = 1 := by simp
      omega
    · rw [coeff_ribbon_single hn hS hn, coeff_ribbon_single hn hS' hn, if_pos rfl, if_pos rfl]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases Nat.even_or_odd S.card with ha | ha
      · have hb : Odd S'.card := Nat.not_even_iff_odd.mp (fun hb => hpar ⟨fun _ => hb, fun _ => ha⟩)
        rw [ha.neg_one_pow, hb.neg_one_pow]; omega
      · have hb : Even S'.card := by
          by_contra hb
          exact hpar ⟨fun h => absurd h (Nat.not_even_iff_odd.mpr ha), fun h => absurd h hb⟩
        rw [ha.neg_one_pow, hb.neg_one_pow]; omega

/-- `cor:odd-characteristic`, `eq:signed-ring-recognition`: for compositions of weight `n`, a
budget `H` as in `prop:budget` and a commutative unital ring `A` with `2 ≠ 0`, the ordinary
coefficients through `H(n)` of `(r_β)_A` and `(r_γ)_A` agree exactly when `r_β = r_γ` over `ℤ`.
(`rem:exact-scope` is respected: this makes no claim that the signed cumulative frontier equals
the unsigned one; see `exact_scope_signed`.) -/
theorem signed_ring_recognition {H : ℕ → ℕ} (hH : MonotoneDvd H) (hc : BudgetCovers H)
    {A : Type*} [CommRing A] (h2 : (2 : A) ≠ 0) {n : ℕ} (hn : 1 ≤ n) {S S' : Finset ℕ}
    (hS : IsCutSet n S) (hS' : IsCutSet n S') :
    truncLTA A (H n + 1) (ringImage A (ribbon n S)) =
        truncLTA A (H n + 1) (ringImage A (ribbon n S')) ↔ ribbon n S = ribbon n S' := by
  refine ⟨fun h => ?_, truncLTA_eq_of_eq _⟩
  by_contra hne
  obtain ⟨d, hd, hdiff⟩ := ribbon_difference_coeff hH hc hn hS hS' hne
  have h1 := congrArg (fun f => f.coeff d) h
  simp only [coeff_truncLTA_ringImage _ hd] at h1
  refine intCast_ne_zero_of_mem h2 hdiff ?_
  push_cast
  rw [sub_eq_zero]
  exact_mod_cast h1

/-- `eq:signed-ring-recognition` for the budget `B`. -/
theorem signed_ring_recognition_arithBound {A : Type*} [CommRing A] (h2 : (2 : A) ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) {S S' : Finset ℕ} (hS : IsCutSet n S) (hS' : IsCutSet n S') :
    truncLTA A (arithBound n + 1) (ringImage A (ribbon n S)) =
        truncLTA A (arithBound n + 1) (ringImage A (ribbon n S')) ↔ ribbon n S = ribbon n S' :=
  signed_ring_recognition monotoneDvd_arithBound budgetCovers_arithBound h2 hn hS hS'

/-- `cor:odd-characteristic`, final assertion: over a commutative unital ring `A` with `2 ≠ 0`
(for instance `A = 𝔽_q`, `q` an odd prime, or `ZMod q` with `q ≥ 3`), equality of the full images
of two ribbon Schur functions forces equal weights (the one-block coefficient `±1` is nonzero in
`A`) and then equality over `ℤ`.  The weights are not assumed equal. -/
theorem ribbon_image_eq_iff {A : Type*} [CommRing A] (h2 : (2 : A) ≠ 0) {n n' : ℕ}
    (hn : 1 ≤ n) (hn' : 1 ≤ n') {S S' : Finset ℕ} (hS : IsCutSet n S) (hS' : IsCutSet n' S') :
    ringImage A (ribbon n S) = ringImage A (ribbon n' S') ↔ ribbon n S = ribbon n' S' := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have h1 : (1 : A) ≠ 0 := fun h => h2 (by
    have : (2 : A) = 1 + 1 := by norm_num
    rw [this, h]; simp)
  have hcn := congrArg (fun f => f.coeff (Finsupp.single (Nat.toPNat n hn) 1)) h
  simp only [coeff_ringImage] at hcn
  rw [coeff_ribbon_single hn hS hn, coeff_ribbon_single hn' hS' hn] at hcn
  by_cases hne : n = n'
  · subst hne
    have hfull : ringImage A (ribbon n S) = ringImage A (ribbon n S') := h
    refine (signed_ring_recognition_arithBound h2 hn hS hS').mp ?_
    rw [hfull]
  · rw [if_pos rfl, if_neg hne] at hcn
    exfalso
    have : ((-1 : ℤ) ^ S.card : ℤ) ≠ 0 := pow_ne_zero _ (by norm_num)
    rcases neg_one_pow_eq_or ℤ S.card with h' | h' <;> rw [h'] at hcn <;> simp at hcn <;> exact h1 hcn

end SkewRibbonCoarsenings
