-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveContactNonzero.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveContactNonzero.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveContactNonzero.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveContactMinor

/-!
# The nonzero contact cofactors of the lower native coframe

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:positive-section`): "Let `g` be its actual lower native
`q`-cap coframe, and put `l = [H_{<q} g]_{<q}`.  Write `g_τ = [z^τ] g` and `l_τ = [z^τ] l`.  Both
are nonzero actual contact-cofactor ratios."

Let `P` be the profile of `E`, `X' = {x ∈ ξ_E : 0 < x < q}` and `Y' = {y ∈ ζ_E : y < q}`.  When the
native system is square (`LowSquare`: `|Y'| = |X'| + 1`) and the phase `τ ∈ (0, q)` is a column and
not a row of `E`, three minors of `h_1, …, h_{q-1}` are nonzero polynomials:

* the native determinant, rows `X'`, columns `Y' ∖ {0}`;
* the numerator of `g_τ`, rows `X'`, columns `Y' ∖ {τ}`;
* the numerator of `l_τ`, rows `X' ∪ {τ}`, columns `Y'`.

Each is the minor of a label-nondecreasing injection (`ζ_i ↦ ξ_{i+1}` above the removed column,
`ζ_i ↦ ξ_i` below), hence has its diagonal monomial with coefficient one.  At a specialization
where their product is nonzero the native system has a unique solution, `g_τ ≠ 0` (a vanishing `g_τ`
puts the vector in the kernel of the numerator minor), and `l_τ ≠ 0` (a vanishing `l_τ` puts it in
the kernel of the third minor).  This gives the contact half of `PositiveNative`
(`positive_contact_nonzero_profile`).

**Differs from the paper's route.**  The paper reads `g_τ` and `l_τ` as Cramer quotients of the
three minors; here the quotient formulas are not needed, only that a vector with constant term one
cannot lie in the kernel of either numerator minor.

Sorry-free.
-/

namespace SkewRibbonPeriod

open PowerSeries SkewGluing MvPolynomial Finset

/-! ### The truncated lists -/

section Lists

variable {m : ℕ} (P : Profile m) (q : ℕ)

/-- The upper list of a profile strictly between `0` and `q`. -/
noncomputable def lowX : Finset ℤ :=
  (univ.image P.xi).filter fun x => 0 < x ∧ x < q

/-- The lower list of a profile strictly below `q`. -/
noncomputable def lowY : Finset ℤ :=
  (univ.image P.zeta).filter fun y => y < q

/-- **The native system is square**: one more column than rows below `q`. -/
def LowSquare : Prop := (lowY P q).card = (lowX P q).card + 1

/-- The next index, the last index being fixed. -/
def nxt (j : Fin (m + 1)) : Fin (m + 1) := ⟨min (j.val + 1) m, by omega⟩

theorem nxt_val {j : Fin (m + 1)} (h : j.val < m) : (nxt j).val = j.val + 1 := by
  simp only [nxt]; omega

theorem nxt_inj {j₁ j₂ : Fin (m + 1)} (h₁ : j₁.val < m) (h₂ : j₂.val < m) (h : nxt j₁ = nxt j₂) :
    j₁ = j₂ := by
  have := congrArg Fin.val h
  rw [nxt_val h₁, nxt_val h₂] at this
  exact Fin.ext (by omega)

theorem zeta_le_xi_nxt (j : Fin (m + 1)) : P.zeta j ≤ P.xi (nxt j) := by
  by_cases h : j.val < m
  · have e : nxt j = (⟨j.val, h⟩ : Fin m).succ := Fin.ext (by rw [nxt_val h]; simp)
    have e' : j = (⟨j.val, h⟩ : Fin m).castSucc := Fin.ext (by simp)
    rw [e]
    conv_lhs => rw [e']
    exact P.zeta_le_xi_succ _
  · have e : nxt j = j := Fin.ext (by simp only [nxt]; omega)
    rw [e]
    have := P.xi_sub_zeta j
    have := P.r_pos j
    omega

theorem val_lt_of_zeta_pos {j : Fin (m + 1)} (h : 0 < P.zeta j) : j.val < m := by
  by_contra hj
  have : j = Fin.last m := Fin.ext (by simp; omega)
  rw [this, P.zeta_last] at h
  omega

theorem mem_lowX {x : ℤ} : x ∈ lowX P q ↔ x ∈ univ.image P.xi ∧ 0 < x ∧ x < q := by
  simp [lowX]

theorem mem_lowY {y : ℤ} : y ∈ lowY P q ↔ y ∈ univ.image P.zeta ∧ y < q := by
  simp [lowY]

/-- **A row below `q` follows every column below `q`**: under `LowSquare`, `ζ_j < q` forces
`ξ_{j+1} < q`. -/
theorem xi_nxt_lt (hsq : LowSquare P q) {j : Fin (m + 1)} (hj : j.val < m) (hq : P.zeta j < q) :
    P.xi (nxt j) < q := by
  by_contra hge
  push Not at hge
  have h1 : lowX P q ⊆ (Finset.Ioi (nxt j)).image P.xi := by
    intro x hx
    obtain ⟨hxm, -, hxq⟩ := (mem_lowX P q).1 hx
    obtain ⟨i, -, rfl⟩ := mem_image.1 hxm
    refine mem_image.2 ⟨i, mem_Ioi.2 ?_, rfl⟩
    by_contra hle
    push Not at hle
    have := P.xi_strictAnti.antitone hle
    omega
  have h2 : (Finset.Ici j).image P.zeta ⊆ lowY P q := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
    exact (mem_lowY P q).2 ⟨mem_image.2 ⟨i, mem_univ _, rfl⟩,
      lt_of_le_of_lt (P.zeta_strictAnti.antitone (mem_Ici.1 hi)) hq⟩
  have c1 := card_le_card h1
  have c2 := card_le_card h2
  rw [card_image_of_injective _ P.xi_strictAnti.injective, Fin.card_Ioi] at c1
  rw [card_image_of_injective _ P.zeta_strictAnti.injective, Fin.card_Ici] at c2
  have h3 := nxt_val hj
  have hsq' : (lowY P q).card = (lowX P q).card + 1 := hsq
  omega

/-! ### The label-nondecreasing injections -/

/-- The injection from the columns other than `p` into the rows: shift above `p`, stay below. -/
def shiftσ (p : ℤ) (j : Fin (m + 1)) : ℤ :=
  if p < P.zeta j then P.xi (nxt j) else P.xi j

/-- The index set of the columns below `q` other than `p`. -/
noncomputable def icSet (p : ℤ) : Finset (Fin (m + 1)) :=
  univ.filter fun j => P.zeta j < q ∧ P.zeta j ≠ p

theorem lowY_erase (p : ℤ) : (lowY P q).erase p = (icSet P q p).image P.zeta := by
  ext y
  simp only [mem_erase, mem_lowY, mem_image, icSet, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hyp, ⟨i, rfl⟩, hyq⟩; exact ⟨i, ⟨hyq, hyp⟩, rfl⟩
  · rintro ⟨i, ⟨hq, hp⟩, rfl⟩; exact ⟨hp, ⟨i, rfl⟩, hq⟩

section Shift

variable {P q} {p : ℤ} (hsq : LowSquare P q) (hp : p ∈ univ.image P.zeta) (hp0 : 0 ≤ p)
  (hpq : p < q)

include hsq hp hp0 hpq in
theorem shiftσ_mem {j : Fin (m + 1)} (hjq : P.zeta j < q) (hjp : P.zeta j ≠ p) :
    shiftσ P p j ∈ lowX P q := by
  obtain ⟨n, -, hn⟩ := mem_image.1 hp
  rw [mem_lowX]
  unfold shiftσ
  by_cases h : p < P.zeta j
  · rw [if_pos h]
    have hjm : j.val < m := val_lt_of_zeta_pos P (by omega)
    exact ⟨mem_image.2 ⟨_, mem_univ _, rfl⟩, P.xi_pos _, xi_nxt_lt P q hsq hjm hjq⟩
  · rw [if_neg h]
    have hlt : P.zeta j < p := lt_of_le_of_ne (not_lt.1 h) hjp
    have hnj : n < j := by
      by_contra hc
      push Not at hc
      have := P.zeta_strictAnti.antitone hc
      omega
    have hj1 : 1 ≤ j.val := by
      have : n.val < j.val := hnj
      omega
    set j0 : Fin (m + 1) := ⟨j.val - 1, by omega⟩ with hj0
    have hj0m : j0.val < m := by have := j.isLt; simp [hj0]; omega
    have hnx : nxt j0 = j := Fin.ext (by rw [nxt_val hj0m]; simp [hj0]; omega)
    have hn0 : n ≤ j0 := by
      have : n.val < j.val := hnj
      show n.val ≤ j.val - 1
      omega
    have hz0 : P.zeta j0 < q := by
      have := P.zeta_strictAnti.antitone hn0
      omega
    have := xi_nxt_lt P q hsq hj0m hz0
    rw [hnx] at this
    exact ⟨mem_image.2 ⟨_, mem_univ _, rfl⟩, P.xi_pos _, this⟩

include hp hp0 in
theorem shiftσ_injOn : Set.InjOn (shiftσ P p) (icSet P q p : Set (Fin (m + 1))) := by
  obtain ⟨n, -, hn⟩ := mem_image.1 hp
  have mixed : ∀ j₁ j₂ : Fin (m + 1), p < P.zeta j₁ → P.zeta j₂ < p →
      P.xi (nxt j₁) ≠ P.xi j₂ := by
    intro j₁ j₂ h1 h2 he
    have h3 : nxt j₁ = j₂ := P.xi_strictAnti.injective he
    have hjm : j₁.val < m := val_lt_of_zeta_pos P (by
      have := P.zeta_nonneg j₁
      omega)
    have h4 : j₁ < n := by
      by_contra hc
      push Not at hc
      have := P.zeta_strictAnti.antitone hc
      omega
    have h5 : n < j₂ := by
      by_contra hc
      push Not at hc
      have := P.zeta_strictAnti.antitone hc
      omega
    have h6 := nxt_val hjm
    rw [h3] at h6
    have : j₁.val < n.val := h4
    have : n.val < j₂.val := h5
    omega
  intro j₁ hj₁ j₂ hj₂ he
  simp only [Finset.mem_coe, icSet, mem_filter, mem_univ, true_and] at hj₁ hj₂
  unfold shiftσ at he
  by_cases a : p < P.zeta j₁ <;> by_cases b : p < P.zeta j₂
  · rw [if_pos a, if_pos b] at he
    exact nxt_inj (val_lt_of_zeta_pos P (by have := P.zeta_nonneg j₁; omega))
      (val_lt_of_zeta_pos P (by have := P.zeta_nonneg j₂; omega))
      (P.xi_strictAnti.injective he)
  · rw [if_pos a, if_neg b] at he
    exact absurd he (mixed j₁ j₂ a (lt_of_le_of_ne (not_lt.1 b) hj₂.2))
  · rw [if_neg a, if_pos b] at he
    exact absurd he.symm (mixed j₂ j₁ b (lt_of_le_of_ne (not_lt.1 a) hj₁.2))
  · rw [if_neg a, if_neg b] at he
    exact P.xi_strictAnti.injective he

theorem zeta_le_shiftσ (p : ℤ) (j : Fin (m + 1)) : P.zeta j ≤ shiftσ P p j := by
  unfold shiftσ
  split_ifs
  · exact zeta_le_xi_nxt P j
  · have := P.xi_sub_zeta j
    have := P.r_pos j
    omega

end Shift

end Lists

/-! ### Series with prescribed support -/

section Series

variable {K : Type*} [Field K]

/-- The series `∑_{y ∈ Y} c_y z^y`. -/
noncomputable def cofSeries (Y : Finset ℤ) (cc : ℤ → K) : K⟦X⟧ :=
  ∑ y ∈ Y, PowerSeries.C (cc y) * PowerSeries.X ^ y.toNat

theorem coeff_cofSeries {Y : Finset ℤ} (hY : ∀ y ∈ Y, 0 ≤ y) (cc : ℤ → K) (k : ℕ) :
    coeff k (cofSeries Y cc) = if (k : ℤ) ∈ Y then cc k else 0 := by
  unfold cofSeries
  rw [map_sum]
  have : ∀ y ∈ Y, coeff k (PowerSeries.C (cc y) * PowerSeries.X ^ y.toNat) =
      if y = (k : ℤ) then cc y else 0 := by
    intro y hy
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    have := hY y hy
    by_cases h : y = k
    · subst h; simp
    · rw [if_neg h, if_neg]
      · simp
      · omega
  rw [Finset.sum_congr rfl this]
  by_cases h : (k : ℤ) ∈ Y
  · rw [Finset.sum_eq_single (k : ℤ)]
    · simp [h]
    · intro b _ hb; simp [hb]
    · intro hk; exact absurd h hk
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun y hy => by
      rw [if_neg]; rintro rfl; exact h hy

theorem coeff_mul_cofSeries {Y : Finset ℤ} (cc : ℤ → K) (H : K⟦X⟧) (x : ℕ) :
    coeff x (H * cofSeries Y cc) =
      ∑ y ∈ Y, cc y * (if y.toNat ≤ x then coeff (x - y.toNat) H else 0) := by
  unfold cofSeries
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e : H * (PowerSeries.C (cc y) * PowerSeries.X ^ y.toNat) =
      PowerSeries.C (cc y) * (H * PowerSeries.X ^ y.toNat) := by ring
  rw [e, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']

variable [Algebra ℚ K]

theorem coeff_rawMul {Y : Finset ℤ} (hY : ∀ y ∈ Y, 0 ≤ y) (cc : ℤ → K) (φ : Lambda →+* K)
    (x : ℕ) :
    coeff x (rawSeries φ * cofSeries Y cc) = ∑ y ∈ Y, cc y * φ (hh ((x : ℤ) - y)) := by
  rw [coeff_mul_cofSeries]
  refine Finset.sum_congr rfl fun y hy => ?_
  have := hY y hy
  by_cases h : y.toNat ≤ x
  · rw [if_pos h, coeff_rawSeries]
    congr 3
    omega
  · rw [if_neg h, hh_of_neg (by omega)]
    simp

theorem coeff_sectionLow {q : ℕ} (H g : K⟦X⟧) (k : ℕ) :
    coeff k (sectionLow q H g) = if k < q then coeff k (H * g) else 0 := by
  unfold sectionLow
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]

end Series

/-! ### The theorem -/

section Main

variable {m : ℕ} {P : Profile m} {q : ℕ}

private theorem lowY_nonneg (y : ℤ) (hy : y ∈ lowY P q) : 0 ≤ y := by
  obtain ⟨hy, -⟩ := (mem_lowY P q).1 hy
  obtain ⟨i, -, rfl⟩ := mem_image.1 hy
  exact P.zeta_nonneg i

/-- **The contact half of the native cap data.**  For a profile `P` with `LowSquare`, and a phase
`τ` with `0 < τ < q` that is a column and not a row of `P`, there is a nonzero polynomial `D` of the
labels such that at every specialization `φ₀` with `φ₀(D) ≠ 0` the lower native coframe `g`, supported
on the columns of `P` below `q` and solving the rows of `P` in `(0, q)`, exists with `g_τ ≠ 0` and
`l_τ ≠ 0` for `l = [H₀ g]_{<q}`. -/
theorem positive_contact_nonzero_profile (hsq : LowSquare P q) {τ : ℕ} (hτ0 : 0 < τ) (hτq : τ < q)
    (hτY : (τ : ℤ) ∈ univ.image P.zeta) (hτX : (τ : ℤ) ∉ univ.image P.xi) :
    ∃ D : Lambda, D ≠ 0 ∧ ∀ (K : Type) (_ : Field K) (_ : CharZero K) (φ₀ : Lambda →+* K),
      φ₀ D ≠ 0 → ∃ g : K⟦X⟧,
        PositiveNative q τ (univ.image P.xi) (univ.image P.zeta) g
          (sectionLow q (rawSeries φ₀) g) := by
  classical
  have hsq' : (lowY P q).card = (lowX P q).card + 1 := hsq
  have hz0 : (0 : ℤ) ∈ univ.image P.zeta := mem_image.2 ⟨Fin.last m, mem_univ _, P.zeta_last⟩
  have hY0 : (0 : ℤ) ∈ lowY P q := (mem_lowY P q).2 ⟨hz0, by exact_mod_cast (hτ0.trans hτq)⟩
  have hYτ : (τ : ℤ) ∈ lowY P q := (mem_lowY P q).2 ⟨hτY, by exact_mod_cast hτq⟩
  have hτq' : (τ : ℤ) < q := by exact_mod_cast hτq
  have hτ0' : (0 : ℤ) < τ := by exact_mod_cast hτ0
  have hτXl : (τ : ℤ) ∉ lowX P q := fun h => hτX ((mem_lowX P q).1 h).1
  -- cardinalities
  set k := (lowX P q).card with hk
  have c0 : ((lowY P q).erase 0).card = k := by rw [card_erase_of_mem hY0]; omega
  have cτ : ((lowY P q).erase τ).card = k := by rw [card_erase_of_mem hYτ]; omega
  have c3R : (insert (τ : ℤ) (lowX P q)).card = k + 1 := by rw [card_insert_of_notMem hτXl]
  -- the three minors
  have hR : (lowX P q).card = k := rfl
  have hC3 : (lowY P q).card = k + 1 := hsq'
  have d1 : betaDet (decK (lowX P q) hR) (decK ((lowY P q).erase 0) c0) ≠ 0 := by
    refine betaDet_decK_ne_zero hR c0 (icSet P q 0) P.zeta (shiftσ P 0) ?_ (lowY_erase P q 0)
      (shiftσ_injOn hz0 le_rfl) (fun j hj => ?_) (fun j _ => zeta_le_shiftσ 0 j)
    · exact P.zeta_strictAnti.injective.injOn
    · simp only [icSet, mem_filter, mem_univ, true_and] at hj
      exact shiftσ_mem hsq hz0 le_rfl (by exact_mod_cast (hτ0.trans hτq)) hj.1 hj.2
  have d2 : betaDet (decK (lowX P q) hR) (decK ((lowY P q).erase τ) cτ) ≠ 0 := by
    refine betaDet_decK_ne_zero hR cτ (icSet P q τ) P.zeta (shiftσ P τ) ?_ (lowY_erase P q τ)
      (shiftσ_injOn hτY hτ0'.le) (fun j hj => ?_) (fun j _ => zeta_le_shiftσ τ j)
    · exact P.zeta_strictAnti.injective.injOn
    · simp only [icSet, mem_filter, mem_univ, true_and] at hj
      exact shiftσ_mem hsq hτY hτ0'.le hτq' hj.1 hj.2
  let σ3 : Fin (m + 1) → ℤ := fun j => if P.zeta j = τ then τ else shiftσ P τ j
  have hσ3 : ∀ j, P.zeta j < q → P.zeta j ≠ τ → σ3 j ∈ lowX P q := fun j hj hne => by
    simp only [σ3, if_neg hne]
    exact shiftσ_mem hsq hτY hτ0'.le hτq' hj hne
  have d3 : betaDet (decK (insert (τ : ℤ) (lowX P q)) c3R) (decK (lowY P q) hC3) ≠ 0 := by
    have hcu : lowY P q = (univ.filter fun j => P.zeta j < q).image P.zeta := by
      ext y
      simp only [mem_lowY, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨i, rfl⟩, hq⟩; exact ⟨i, hq, rfl⟩
      · rintro ⟨i, hq, rfl⟩; exact ⟨⟨i, rfl⟩, hq⟩
    refine betaDet_decK_ne_zero c3R hC3 (univ.filter fun j => P.zeta j < q) P.zeta σ3 ?_ hcu
      ?_ (fun j hj => ?_) (fun j _ => ?_)
    · exact P.zeta_strictAnti.injective.injOn
    · intro j₁ hj₁ j₂ hj₂ he
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hj₁ hj₂
      by_cases a : P.zeta j₁ = τ <;> by_cases b : P.zeta j₂ = τ
      · exact P.zeta_strictAnti.injective (a.trans b.symm)
      · have h2 := shiftσ_mem hsq hτY hτ0'.le hτq' hj₂ b
        simp only [σ3, if_pos a, if_neg b] at he
        rw [← he] at h2
        exact absurd ((mem_lowX P q).1 h2).1 hτX
      · have h1 := shiftσ_mem hsq hτY hτ0'.le hτq' hj₁ a
        simp only [σ3, if_neg a, if_pos b] at he
        rw [he] at h1
        exact absurd ((mem_lowX P q).1 h1).1 hτX
      · simp only [σ3, if_neg a, if_neg b] at he
        exact shiftσ_injOn hτY hτ0'.le (Finset.mem_coe.2 (by simp only [icSet, mem_filter, mem_univ, true_and]; exact ⟨hj₁, a⟩))
          (Finset.mem_coe.2 (by simp only [icSet, mem_filter, mem_univ, true_and]; exact ⟨hj₂, b⟩)) he
    · simp only [mem_filter, mem_univ, true_and] at hj
      by_cases a : P.zeta j = τ
      · simp [σ3, a]
      · exact mem_insert_of_mem (hσ3 j hj a)
    · by_cases a : P.zeta j = τ
      · simp [σ3, a]
      · simp only [σ3, if_neg a]; exact zeta_le_shiftσ τ j
  refine ⟨betaDet (decK (lowX P q) hR) (decK ((lowY P q).erase 0) c0) *
      betaDet (decK (lowX P q) hR) (decK ((lowY P q).erase τ) cτ) *
      betaDet (decK (insert (τ : ℤ) (lowX P q)) c3R) (decK (lowY P q) hC3),
    mul_ne_zero (mul_ne_zero d1 d2) d3, ?_⟩
  intro K _ _ φ hφ
  rw [map_mul, map_mul] at hφ
  obtain ⟨⟨e1, e2⟩, e3⟩ := (mul_ne_zero_iff.1 hφ).imp_left mul_ne_zero_iff.1
  obtain ⟨c, hc⟩ := minor_solve φ hR c0 e1 (fun r => - φ (hh r))
  set cc : ℤ → K := fun y => if y = 0 then 1 else c y with hcc
  have hrows : ∀ r ∈ lowX P q, ∑ y ∈ lowY P q, cc y * φ (hh (r - y)) = 0 := by
    intro r hr
    rw [← Finset.add_sum_erase _ _ hY0]
    have : ∑ y ∈ (lowY P q).erase 0, cc y * φ (hh (r - y)) =
        ∑ y ∈ (lowY P q).erase 0, c y * φ (hh (r - y)) :=
      Finset.sum_congr rfl fun y hy => by simp [hcc, (mem_erase.1 hy).1]
    rw [this, hc r hr]
    simp [hcc]
  have hcc0 : cc 0 = 1 := by simp [hcc]
  set g : K⟦X⟧ := cofSeries (lowY P q) cc with hg
  have hgc : ∀ k : ℕ, coeff k g = if (k : ℤ) ∈ lowY P q then cc k else 0 :=
    coeff_cofSeries lowY_nonneg cc
  have hlc : ∀ x : ℕ, coeff x (sectionLow q (rawSeries φ) g) =
      if x < q then ∑ y ∈ lowY P q, cc y * φ (hh ((x : ℤ) - y)) else 0 := by
    intro x
    rw [coeff_sectionLow, coeff_rawMul lowY_nonneg]
  have hg0 : coeff 0 g = 1 := by
    rw [hgc, if_pos (by simpa using hY0)]; simpa using hcc0
  refine ⟨g, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply]; exact hg0
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_sectionLow, if_pos (hτ0.trans hτq),
      coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_rawSeries,
      ← coeff_zero_eq_constantCoeff_apply, hg0, one_mul]
  · intro k hk
    rw [hgc, if_neg]
    · intro h
      have := ((mem_lowY P q).1 h).2
      omega
  · intro k hk
    rw [coeff_sectionLow, if_neg (by omega)]
  · intro k _ hk
    rw [hgc] at hk
    by_contra hnot
    exact hk (by rw [if_neg]; exact fun h => hnot ((mem_lowY P q).1 h).1)
  · intro x hx hx0 hxq
    have hxn : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg hx0.le
    rw [hlc, if_pos (by omega), hxn]
    exact hrows x ((mem_lowX P q).2 ⟨hx, hx0, hxq⟩)
  · have hcτ : coeff τ g = cc τ := by rw [hgc, if_pos hYτ]
    rw [hcτ]
    intro hz
    have hk := minor_kernel_zero φ hR cτ e2 cc (fun r hr => by
      have := hrows r hr
      rw [← Finset.add_sum_erase _ _ hYτ, hz, zero_mul, zero_add] at this
      exact this) 0 (mem_erase.2 ⟨by exact_mod_cast hτ0.ne, hY0⟩)
    rw [hcc0] at hk
    exact one_ne_zero hk
  · have hlτ : coeff τ (sectionLow q (rawSeries φ) g) =
        ∑ y ∈ lowY P q, cc y * φ (hh ((τ : ℤ) - y)) := by
      rw [hlc, if_pos hτq]
    rw [hlτ]
    intro hz
    have hk := minor_kernel_zero φ c3R hC3 e3 cc (fun r hr => by
      rcases mem_insert.1 hr with rfl | hr
      · exact hz
      · exact hrows r hr) 0 hY0
    rw [hcc0] at hk
    exact one_ne_zero hk

end Main

/-! ### At a positive phase -/

section Phase

variable {E J : Diagram} {q u R τ : ℕ}

/-- **The native system of a diagram is square** (statement;
`scripts/check_positive_contact.py`): below the period, the lower list of `E` has one more entry
than the upper list restricted to `(0, q)`. -/
def NativeSquare (E : Diagram) (q : ℕ) : Prop := LowSquare (cellProfile E).2 q

/-- A positive phase is a column of `E`. -/
theorem phase_mem_betaY (h : PositivePhaseData E q u R τ J) : (τ : ℤ) ∈ betaY E := by
  have h0 : (0 : ℤ) ∈ betaY J :=
    mem_image.2 ⟨Fin.last _, mem_univ _, (cellProfile J).2.zeta_last⟩
  have := ((h.quot.2 ((q : ℤ) * 0 + τ)).2 ⟨0, h0, rfl⟩).1
  simpa using this

/-- A positive phase is not a row of `E`. -/
theorem phase_not_mem_betaX (hJ : IsConnectedSkew J) (hq : 0 < q)
    (h : PositivePhaseData E q u R τ J) : (τ : ℤ) ∉ betaX E := by
  intro hmem
  obtain ⟨x', hx', hx⟩ := (h.quot.1 (τ : ℤ)).1 ⟨hmem, by simp⟩
  have h1 := (betaX_bounds hJ hx').1
  have : (q : ℤ) * x' = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · omega
  · omega

/-- **The contact cofactors of the lower native coframe are nonzero** (`eq:positive-section`).
For a connected `E` with square native system and a positive phase `τ`, outside a nonzero
polynomial `D` of the labels the lower native coframe exists with `g_τ ≠ 0` and `l_τ ≠ 0`. -/
theorem positive_contact_nonzero (hJ : IsConnectedSkew J) (hsq : NativeSquare E q)
    (h : PositivePhaseData E q u R τ J) :
    ∃ D : Lambda, D ≠ 0 ∧ ∀ (K : Type) (_ : Field K) (_ : CharZero K) (φ₀ : Lambda →+* K),
      φ₀ D ≠ 0 → ∃ g : K⟦X⟧,
        PositiveNative q τ (betaX E) (betaY E) g (sectionLow q (rawSeries φ₀) g) :=
  positive_contact_nonzero_profile hsq h.tau_pos (h.tau_lt.trans h.width_lt)
    (phase_mem_betaY h)
    (phase_not_mem_betaX hJ (lt_of_le_of_lt (Nat.zero_le _) (h.tau_lt.trans h.width_lt)) h)

end Phase

end SkewRibbonPeriod
