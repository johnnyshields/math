/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCoarsenings.Assembly
import SkewRibbonCoarsenings.OddCharacteristic

/-!
# The gcd reformulation of the full-inventory parity question

Formalizes `shields-2026-skew-ribbon-coarsenings.tex`, the closing questions (`q:full-parity`),
which uses `thm:main-recognition`.

The positive gcd of the coefficients of a nonzero equal-weight difference `G_β - G_γ` is one or
two (`coeffGcd_eq_one_or_two`).  Hence "equality of the full inventories modulo two implies
equality over `ℤ`" is equivalent to "every such nonzero difference is primitive"
(`fullParity_iff_primitive`).  The question itself is not asserted.  Sorry-free.
-/

namespace SkewRibbonCoarsenings

open MvPolynomial

/-- The gcd of the coefficients of `f ∈ Λ_ℤ`, a nonnegative integer (zero for `f = 0`). -/
noncomputable def coeffGcd (f : Lam) : ℤ := f.support.gcd f.coeff

/-- The coefficient gcd divides every coefficient (`q:full-parity`). -/
lemma coeffGcd_dvd_coeff (f : Lam) (d : ℕ+ →₀ ℕ) : coeffGcd f ∣ f.coeff d := by
  by_cases h : d ∈ f.support
  · exact Finset.gcd_dvd h
  · rw [MvPolynomial.notMem_support_iff.1 h]; exact dvd_zero _

/-- A common divisor of all coefficients divides the coefficient gcd (`q:full-parity`). -/
lemma dvd_coeffGcd {f : Lam} {c : ℤ} (h : ∀ d, c ∣ f.coeff d) : c ∣ coeffGcd f :=
  Finset.dvd_gcd fun d _ => h d

/-- The coefficient gcd is nonnegative (`q:full-parity`). -/
lemma coeffGcd_nonneg (f : Lam) : 0 ≤ coeffGcd f :=
  Int.nonneg_of_normalize_eq_self (Finset.normalize_gcd (s := f.support) (f := f.coeff))

/-- `q:full-parity`, first reformulation step (`thm:main-recognition`): for equal-weight
compositions with `G_β ≠ G_γ`, the positive gcd of the coefficients of `G_β - G_γ` is one or two.
A certificate supplies a coefficient `Δm ∈ {-2, -1, 1, 2}`, and the gcd divides it. -/
theorem coeffGcd_eq_one_or_two {n : ℕ} (hn : 1 ≤ n) {S S' : Finset ℕ} (hS : IsCutSet n S)
    (hS' : IsCutSet n S') (hne : G n S ≠ G n S') :
    coeffGcd (G n S - G n S') = 1 ∨ coeffGcd (G n S - G n S') = 2 := by
  obtain ⟨hx, -⟩ := thm_main_recognition hn hS hS'
  have hcert : ∃ lam, CoarseCertificate arithBound n S S' lam := by
    rcases hx with ⟨_, h⟩ | ⟨h, _⟩
    · exact absurd ‹G n S = G n S'› hne
    · exact h
  obtain ⟨lam, hpos, -, -, hdiff, -⟩ := hcert
  have hc : (G n S - G n S').coeff (Multiset.toFinsupp (posParts lam)) =
      (mult n S lam : ℤ) - mult n S' lam := by
    rw [MvPolynomial.coeff_sub, coeff_G (by omega) hS lam hpos, coeff_G (by omega) hS' lam hpos]
  have hd := coeffGcd_dvd_coeff (G n S - G n S') (Multiset.toFinsupp (posParts lam))
  rw [hc] at hd
  have hg0 := coeffGcd_nonneg (G n S - G n S')
  set g := coeffGcd (G n S - G n S')
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdiff
  have hm0 : (mult n S lam : ℤ) - mult n S' lam ≠ 0 := by omega
  have hle : g ≤ |(mult n S lam : ℤ) - mult n S' lam| :=
    Int.le_of_dvd (abs_pos.2 hm0) ((dvd_abs _ _).2 hd)
  have hg : g ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hd
    exact hm0 hd
  have habs : |(mult n S lam : ℤ) - mult n S' lam| ≤ 2 := by
    rcases hdiff with h | h | h | h <;> rw [h] <;> norm_num
  omega

/-- Equality modulo two of two elements of `Λ_ℤ` is evenness of every coefficient of the
difference, that is, of the gcd of the coefficients. -/
theorem modq_two_eq_iff_two_dvd_coeffGcd (f g : Lam) :
    modq 2 f = modq 2 g ↔ (2 : ℤ) ∣ coeffGcd (f - g) := by
  constructor
  · intro h
    refine dvd_coeffGcd fun d => ?_
    have := congrArg (fun x : MvPolynomial ℕ+ (ZMod 2) => x.coeff d) h
    simp only [coeff_modq] at this
    rw [MvPolynomial.coeff_sub]
    have h2 := (ZMod.intCast_eq_intCast_iff_dvd_sub (g.coeff d) (f.coeff d) 2).1 this.symm
    simpa using h2
  · intro h
    ext d
    rw [coeff_modq, coeff_modq]
    have := h.trans (coeffGcd_dvd_coeff (f - g) d)
    rw [MvPolynomial.coeff_sub] at this
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub (g.coeff d) (f.coeff d) 2).2 (by simpa using this) |>.symm

/-- `q:full-parity`, pairwise: for compositions of weight `n`, "equality of the full inventories
modulo two implies equality over `ℤ`" holds for the pair if and only if a nonzero difference
`G_β - G_γ` has coefficient gcd one. -/
theorem parity_implies_eq_iff_primitive {n : ℕ} (hn : 1 ≤ n) {S S' : Finset ℕ}
    (hS : IsCutSet n S) (hS' : IsCutSet n S') :
    (modq 2 (G n S) = modq 2 (G n S') → G n S = G n S') ↔
      (G n S ≠ G n S' → coeffGcd (G n S - G n S') = 1) := by
  rw [modq_two_eq_iff_two_dvd_coeffGcd]
  constructor
  · intro h hne
    rcases coeffGcd_eq_one_or_two hn hS hS' hne with h1 | h2
    · exact h1
    · exact absurd (h (by rw [h2])) hne
  · intro h heq
    by_contra hne
    have := h hne
    rw [this] at heq
    omega

/-- The posed question of `q:full-parity`: equality of full inventories modulo two implies
equality over `ℤ`, for compositions of equal weight.  Stated, not asserted. -/
def FullParityQuestion : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (S S' : Finset ℕ), IsCutSet n S → IsCutSet n S' →
    modq 2 (G n S) = modq 2 (G n S') → G n S = G n S'

/-- Every nonzero equal-weight difference `G_β - G_γ` is primitive (coefficient gcd one). -/
def PrimitiveDifferences : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (S S' : Finset ℕ), IsCutSet n S → IsCutSet n S' →
    G n S ≠ G n S' → coeffGcd (G n S - G n S') = 1

/-- `q:full-parity`, the reformulation: by `thm:main-recognition` the first question asks exactly
whether every nonzero equal-weight difference is primitive. -/
theorem fullParity_iff_primitive : FullParityQuestion ↔ PrimitiveDifferences :=
  ⟨fun h n hn S S' hS hS' => (parity_implies_eq_iff_primitive hn hS hS').1 (h n hn S S' hS hS'),
   fun h n hn S S' hS hS' => (parity_implies_eq_iff_primitive hn hS hS').2 (h n hn S S' hS hS')⟩

end SkewRibbonCoarsenings
