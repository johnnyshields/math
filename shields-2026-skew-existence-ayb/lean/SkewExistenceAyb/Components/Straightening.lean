/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Coset.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import SkewExistenceAyb.Components.Tableaux

/-!
# Straightening of column alternations of colorings

For a skew diagram `D` and a coloring `U : D → Fin m`, `colAlt U` is the alternating sum, over
the column permutations, of the tables counting the cells of each row carrying each color.  The
alternations of the colorings of content `γ` span a space with basis the alternations of the
semistandard tableaux (the combinatorial content of `lem:color-rank`), provided `|D|!` is
invertible in the field.

**Differs from the paper's route.**  The straightening terminates by the strict increase of
`∑ (column) * (color)` rather than by lexicographic descent, and the independence of the
semistandard alternations uses the maximality of `∑ (row) * (color)` rather than first tabloids.
-/

namespace SkewExistenceAyb.Components

open Finset SkewGluing Equiv

variable {D : Diagram} {m : ℕ}

/-- The permutations of the cells which preserve every column. -/
def colGroup (D : Diagram) : Subgroup (Perm D) where
  carrier := {σ | ∀ x, (σ x).1.2 = x.1.2}
  one_mem' _ := rfl
  mul_mem' {σ τ} hσ hτ x := (hσ (τ x)).trans (hτ x)
  inv_mem' {σ} hσ x := by
    have := hσ (σ⁻¹ x)
    rw [Perm.coe_inv, apply_symm_apply] at this
    exact this.symm

instance : DecidablePred (· ∈ colGroup D) := fun σ =>
  inferInstanceAs (Decidable (∀ x, (σ x).1.2 = x.1.2))

/-- The number of cells of each row carrying each color. -/
def rowColor (U : D → Fin m) : ℤ × Fin m → ℕ := fun p => #{x : D | x.1.1 = p.1 ∧ U x = p.2}

/-- The strict increase down the columns. -/
def ColStrict (U : D → Fin m) : Prop :=
  ∀ x y : D, x.1.2 = y.1.2 → x.1.1 < y.1.1 → (U x : ℕ) < U y

section

variable (K : Type*) [Field K]

/-- The sign of a permutation in `K`. -/
def sgn (σ : Perm D) : K := ((Perm.sign σ : ℤ) : K)

/-- The column alternation of a coloring. -/
noncomputable def colAlt (U : D → Fin m) : (ℤ × Fin m → ℕ) →₀ K :=
  ∑ σ : colGroup D, sgn K σ.1 • Finsupp.single (rowColor (U ∘ ⇑σ.1⁻¹)) 1

end

variable {K : Type*} [Field K]

theorem sgn_mul (σ τ : Perm D) : sgn K (σ * τ) = sgn K σ * sgn K τ := by
  simp [sgn]

theorem sgn_mul_self (σ : Perm D) : sgn K σ * sgn K σ = 1 := by
  rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [sgn, h]

theorem sgn_swap {x y : D} (h : x ≠ y) : sgn K (swap x y) = -1 := by
  simp [sgn, Perm.sign_swap h]

/-- Permuting the colors inside the columns changes the sign. -/
theorem colAlt_comp (U : D → Fin m) {τ : Perm D} (hτ : τ ∈ colGroup D) :
    colAlt K (U ∘ τ) = sgn K τ • colAlt K U := by
  unfold colAlt
  rw [smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight (⟨τ, hτ⟩ : colGroup D)⁻¹) _ _ fun σ => ?_
  have e : (U ∘ τ) ∘ ⇑σ.1⁻¹ = U ∘ ⇑(σ.1 * τ⁻¹)⁻¹ := by
    rw [mul_inv_rev, inv_inv]
    rfl
  simp only [coe_mulRight, Subgroup.coe_mul, Subgroup.coe_inv]
  rw [e, smul_smul, sgn_mul, mul_comm (sgn K τ), mul_assoc]
  have : sgn K τ⁻¹ * sgn K τ = 1 := by
    rw [← sgn_mul, inv_mul_cancel]
    simp [sgn]
  rw [this, mul_one]

theorem cells_factorial_ne_zero (hK : (D.card.factorial : K) ≠ 0) (G : Subgroup (Perm D))
    [Fintype G] : (Fintype.card G : K) ≠ 0 := by
  have h : Fintype.card G ∣ D.card.factorial := by
    have := Subgroup.card_subgroup_dvd_card G
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_perm,
      Fintype.card_coe] at this
  intro h0
  obtain ⟨k, hk⟩ := h
  exact hK (by rw [hk, Nat.cast_mul, h0, zero_mul])

/-- A color repeated in a column annihilates the alternation. -/
theorem colAlt_eq_zero (hK : (D.card.factorial : K) ≠ 0) {U : D → Fin m} {x y : D}
    (hne : x ≠ y) (hc : x.1.2 = y.1.2) (hU : U x = U y) : colAlt K U = 0 := by
  have hτ : swap x y ∈ colGroup D := by
    intro z
    rcases eq_or_ne z x with rfl | hx
    · rw [swap_apply_left, hc]
    rcases eq_or_ne z y with rfl | hy
    · rw [swap_apply_right, hc]
    · rw [swap_apply_of_ne_of_ne hx hy]
  have e : U ∘ swap x y = U := by
    funext z
    rcases eq_or_ne z x with rfl | hx
    · simp [hU]
    rcases eq_or_ne z y with rfl | hy
    · simp [hU]
    · simp [swap_apply_of_ne_of_ne hx hy]
  have h := colAlt_comp (K := K) U hτ
  rw [e, sgn_swap hne, neg_one_smul] at h
  have h2 : (2 : K) ≠ 0 := by
    have : 2 ∣ D.card.factorial := Nat.dvd_factorial two_pos
      (one_lt_card.2 ⟨x.1, x.2, y.1, y.2, fun h => hne (Subtype.ext h)⟩)
    obtain ⟨k, hk⟩ := this
    intro h0
    exact hK (by rw [hk, Nat.cast_mul, Nat.cast_ofNat, h0, zero_mul])
  have : (2 : K) • colAlt K U = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 this).resolve_left h2

/-! ### Sorting the columns -/

/-- The row weight of a coloring. -/
def rowWeight (U : D → Fin m) : ℤ := ∑ x : D, x.1.1 * (U x : ℕ)

theorem rowWeight_eq_of_rowColor_eq {U V : D → Fin m} (h : rowColor U = rowColor V) :
    rowWeight U = rowWeight V := by
  have key : ∀ W : D → Fin m, rowWeight W
      = ∑ p ∈ (D.image Prod.fst) ×ˢ (univ : Finset (Fin m)), p.1 * (p.2 : ℕ) * rowColor W p := by
    intro W
    unfold rowWeight
    rw [← sum_fiberwise_of_maps_to (g := fun x : D => (x.1.1, W x))
      (t := (D.image Prod.fst) ×ˢ (univ : Finset (Fin m)))
      (fun x _ => mem_product.2 ⟨mem_image_of_mem _ x.2, mem_univ _⟩)]
    refine sum_congr rfl fun p _ => ?_
    have : univ.filter (fun x : D => (x.1.1, W x) = p)
        = univ.filter (fun x : D => x.1.1 = p.1 ∧ W x = p.2) :=
      filter_congr fun x _ => Prod.ext_iff
    rw [sum_congr rfl (g := fun _ => p.1 * (p.2 : ℕ)) fun x hx => by
      rw [mem_filter] at hx
      rw [← hx.2], sum_const, this, nsmul_eq_mul, mul_comm]
    rfl
  rw [key, key, h]

theorem ColStrict.injOn {U : D → Fin m} (hU : ColStrict U) {x y : D} (hc : x.1.2 = y.1.2)
    (h : U x = U y) : x = y := by
  rcases lt_trichotomy x.1.1 y.1.1 with r | r | r
  · exact absurd (hU x y hc r) (by rw [h]; exact lt_irrefl _)
  · exact Subtype.ext (Prod.ext r hc)
  · exact absurd (hU y x hc.symm r) (by rw [h]; exact lt_irrefl _)

/-- The only column permutation preserving column strictness is the identity. -/
theorem eq_one_of_colStrict {U : D → Fin m} {σ : Perm D} (hσ : σ ∈ colGroup D)
    (hU : ColStrict U) (hV : ColStrict (U ∘ σ)) : σ = 1 := by
  have count : ∀ W : D → Fin m, ColStrict W → ∀ x : D,
      #{y : D | y.1.2 = x.1.2 ∧ W y < W x} = #{y : D | y.1.2 = x.1.2 ∧ y.1.1 < x.1.1} := by
    intro W hW x
    congr 1
    refine filter_congr fun y _ => and_congr_right fun hc => ⟨fun h => ?_, fun h => hW y x hc h⟩
    rcases lt_trichotomy y.1.1 x.1.1 with r | r | r
    · exact r
    · have : y = x := Subtype.ext (Prod.ext r hc)
      exact absurd (this ▸ h) (lt_irrefl _)
    · exact absurd (hW x y hc.symm r) (not_lt.2 (Fin.lt_def.1 h).le)
  ext1 x
  have h1 : #{y : D | y.1.2 = x.1.2 ∧ (U ∘ σ) y < (U ∘ σ) x}
      = #{y : D | y.1.2 = x.1.2 ∧ U y < U (σ x)} := by
    refine card_bij (fun y _ => σ y) (fun y hy => ?_) (fun a _ b _ h => σ.injective h)
      fun z hz => ⟨σ⁻¹ z, ?_, by simp⟩
    · simp only [mem_filter, mem_univ, true_and, Function.comp_apply] at hy ⊢
      exact ⟨(hσ y).trans hy.1, hy.2⟩
    · simp only [mem_filter, mem_univ, true_and, Function.comp_apply] at hz ⊢
      have := (colGroup D).inv_mem hσ z
      exact ⟨this.trans hz.1, by simpa using hz.2⟩
  have h2 : #{y : D | y.1.2 = x.1.2 ∧ y.1.1 < x.1.1}
      = #{y : D | y.1.2 = (σ x).1.2 ∧ y.1.1 < (σ x).1.1} := by
    rw [← count _ hV, h1, ← count _ hU, hσ]
  have mono : ∀ a b : D, a.1.2 = b.1.2 → a.1.1 < b.1.1 →
      #{y : D | y.1.2 = a.1.2 ∧ y.1.1 < a.1.1} < #{y : D | y.1.2 = b.1.2 ∧ y.1.1 < b.1.1} := by
    intro a b hc h
    refine card_lt_card ((ssubset_iff_of_subset fun y hy => ?_).2 ⟨a, ?_, by simp⟩)
    · simp only [mem_filter, mem_univ, true_and] at hy ⊢
      exact ⟨hy.1.trans hc, hy.2.trans h⟩
    · simp only [mem_filter, mem_univ, true_and]
      exact ⟨hc, h⟩
  change σ x = x
  rcases lt_trichotomy (σ x).1.1 x.1.1 with r | r | r
  · exact absurd (mono _ _ (hσ x) r) (by omega)
  · exact Subtype.ext (Prod.ext r (hσ x))
  · exact absurd (mono _ _ (hσ x).symm r) (by omega)

/-- A column rearrangement of maximal row weight is column strict. -/
theorem colStrict_of_max {U : D → Fin m}
    (hinj : ∀ x y : D, x.1.2 = y.1.2 → U x = U y → x = y)
    (hmax : ∀ τ ∈ colGroup D, rowWeight (U ∘ τ) ≤ rowWeight U) : ColStrict U := by
  intro x y hc hr
  by_contra h
  have hne : x ≠ y := by rintro rfl; omega
  have hlt : (U y : ℕ) < U x :=
    lt_of_le_of_ne (not_lt.1 h) fun e => hne (hinj x y hc (Fin.ext e.symm))
  have hτ : swap x y ∈ colGroup D := by
    intro z
    rcases eq_or_ne z x with rfl | hx
    · rw [swap_apply_left, hc]
    rcases eq_or_ne z y with rfl | hy
    · rw [swap_apply_right, hc]
    · rw [swap_apply_of_ne_of_ne hx hy]
  have key : rowWeight (U ∘ swap x y) - rowWeight U
      = (y.1.1 - x.1.1) * ((U x : ℕ) - (U y : ℕ) : ℤ) := by
    unfold rowWeight
    rw [← sum_sub_distrib, ← sum_subset (subset_univ {x, y}), sum_pair hne]
    · simp only [Function.comp_apply, swap_apply_left, swap_apply_right]
      ring
    · intro z _ hz
      rw [mem_insert, mem_singleton, not_or] at hz
      simp [swap_apply_of_ne_of_ne hz.1 hz.2]
  have := hmax _ hτ
  have : 0 < (y.1.1 - x.1.1) * ((U x : ℕ) - (U y : ℕ) : ℤ) :=
    mul_pos (by omega) (by omega)
  omega

theorem exists_colStrict {U : D → Fin m} (hinj : ∀ x y : D, x.1.2 = y.1.2 → U x = U y → x = y) :
    ∃ τ ∈ colGroup D, ColStrict (U ∘ τ) := by
  obtain ⟨τ, -, hτ⟩ := exists_max_image (univ : Finset (colGroup D))
    (fun τ => rowWeight (U ∘ τ.1)) univ_nonempty
  refine ⟨τ.1, τ.2, colStrict_of_max (fun x y hc h => τ.1.injective (hinj _ _ ?_ h))
    fun ρ hρ => ?_⟩
  · rw [τ.2, τ.2, hc]
  · exact hτ ⟨τ.1 * ρ, mul_mem τ.2 hρ⟩ (mem_univ _)

/-- A column-strict coloring is the unique column rearrangement of maximal row weight. -/
theorem rowWeight_le {U : D → Fin m} (hU : ColStrict U) {σ : Perm D} (hσ : σ ∈ colGroup D) :
    rowWeight (U ∘ σ) ≤ rowWeight U ∧ (rowWeight (U ∘ σ) = rowWeight U → σ = 1) := by
  have top : ∀ τ : colGroup D, (∀ ρ : colGroup D, rowWeight (U ∘ ρ.1) ≤ rowWeight (U ∘ τ.1)) →
      τ.1 = 1 := by
    intro τ h
    refine eq_one_of_colStrict τ.2 hU (colStrict_of_max (fun x y hc e => τ.1.injective ?_)
      fun ρ hρ => h ⟨τ.1 * ρ, mul_mem τ.2 hρ⟩)
    exact hU.injOn (by rw [τ.2, τ.2, hc]) e
  obtain ⟨τ, -, hτ⟩ := exists_max_image (univ : Finset (colGroup D))
    (fun τ => rowWeight (U ∘ τ.1)) univ_nonempty
  have h1 := top τ fun ρ => hτ ρ (mem_univ _)
  have h2 : rowWeight (U ∘ τ.1) = rowWeight U := by rw [h1]; rfl
  refine ⟨h2 ▸ hτ ⟨σ, hσ⟩ (mem_univ _), fun e => ?_⟩
  exact top ⟨σ, hσ⟩ fun ρ => (hτ ρ (mem_univ _)).trans (h2.trans e.symm).le

/-! ### The Garnir relation -/

/-- The column weight of a coloring. -/
def colWeight (U : D → Fin m) : ℤ := ∑ x : D, x.1.2 * (U x : ℕ)

theorem colWeight_comp {U : D → Fin m} {τ : Perm D} (hτ : τ ∈ colGroup D) :
    colWeight (U ∘ τ) = colWeight U := by
  refine Fintype.sum_equiv τ _ _ fun x => ?_
  rw [Function.comp_apply, hτ]

theorem card_content_comp (U : D → Fin m) (τ : Perm D) (i : Fin m) :
    content (U ∘ τ) i = content U i := by
  refine card_bij (fun x _ => τ x) (fun x hx => ?_) (fun a _ b _ h => τ.injective h)
    fun z hz => ⟨τ⁻¹ z, ?_, by simp⟩
  · simpa using hx
  · simpa using hz

theorem rowColor_comp_rowPreserving (U : D → Fin m) {ρ : Perm D}
    (hρ : ∀ x, (ρ x).1.1 = x.1.1) : rowColor (U ∘ ρ) = rowColor U := by
  funext p
  refine card_bij (fun x _ => ρ x) (fun x hx => ?_) (fun a _ b _ h => ρ.injective h)
    fun z hz => ⟨ρ⁻¹ z, ?_, by simp⟩
  · simp only [mem_filter, mem_univ, true_and, Function.comp_apply] at hx ⊢
    exact ⟨(hρ x).trans hx.1, hx.2⟩
  · simp only [mem_filter, mem_univ, true_and, Function.comp_apply] at hz ⊢
    refine ⟨?_, by simpa using hz.2⟩
    have := hρ (ρ⁻¹ z)
    rw [Perm.coe_inv, apply_symm_apply] at this
    rw [Perm.coe_inv, ← this]
    exact hz.1

/-- The span of the alternations of the semistandard fillings of content `γ`. -/
noncomputable abbrev semistandardSpan (D : Diagram) (K : Type*) [Field K] (γ : Fin m → ℕ) :
    Submodule K ((ℤ × Fin m → ℕ) →₀ K) :=
  Submodule.span K (Set.range fun U : {T : SSYT D m // ∀ i, content T.1 i = γ i} =>
    colAlt K U.1.1)

/-- Column strictness and weak rows give a semistandard filling. -/
theorem isSemistandard_of_adjacent (hD : IsSkew D) {U : D → Fin m} (hU : ColStrict U)
    (hrow : ∀ x y : D, x.1.1 = y.1.1 → y.1.2 = x.1.2 + 1 → (U x : ℕ) ≤ U y) :
    IsSemistandard D fun x => (U x : ℕ) := by
  have along : ∀ (k : ℕ) (x y : D), x.1.1 = y.1.1 → y.1.2 = x.1.2 + k → (U x : ℕ) ≤ U y := by
    intro k
    induction k with
    | zero =>
      intro x y h1 h2
      have : x = y := Subtype.ext (Prod.ext h1 (by omega))
      rw [this]
    | succ k ih =>
      intro x y h1 h2
      have hz : (x.1.1, x.1.2 + k) ∈ D :=
        hD x.1 x.2 y.1 y.2 h1.le (by omega) x.1.1 (mem_Icc.2 ⟨le_rfl, h1.le⟩) (x.1.2 + k)
          (mem_Icc.2 ⟨by omega, by omega⟩)
      exact (ih x ⟨_, hz⟩ rfl rfl).trans (hrow ⟨_, hz⟩ y h1 (by simp only; omega))
  intro x y h1 h2
  have hz : (x.1.1, y.1.2) ∈ D :=
    hD x.1 x.2 y.1 y.2 h1 h2 x.1.1 (mem_Icc.2 ⟨le_rfl, h1⟩) y.1.2 (mem_Icc.2 ⟨h2, le_rfl⟩)
  have a : (U x : ℕ) ≤ U ⟨_, hz⟩ :=
    along (y.1.2 - x.1.2).toNat x ⟨_, hz⟩ rfl (by simp only; omega)
  have b : (U ⟨_, hz⟩ : ℕ) ≤ U y := by
    rcases h1.lt_or_eq with h | h
    · exact (hU ⟨_, hz⟩ y rfl h).le
    · have : (⟨_, hz⟩ : D) = y := Subtype.ext (Prod.ext h rfl)
      rw [this]
  refine ⟨a.trans b, fun hc hr => ?_⟩
  exact hU x y hc hr

/-- **The straightening algorithm**: every column alternation of content `γ` lies in the span of
the semistandard ones. -/
theorem colAlt_mem_semistandardSpan (hD : IsSkew D) (hK : (D.card.factorial : K) ≠ 0)
    {γ : Fin m → ℕ} (U : D → Fin m) (hγ : ∀ i, content U i = γ i) :
    colAlt K U ∈ semistandardSpan D K γ := by
  classical
  -- reduce any coloring to a column-strict one of the same column weight
  have reduce : ∀ V : D → Fin m, (∀ i, content V i = γ i) →
      (∀ W : D → Fin m, (∀ i, content W i = γ i) → ColStrict W → colWeight W = colWeight V →
        colAlt K W ∈ semistandardSpan D K γ) → colAlt K V ∈ semistandardSpan D K γ := by
    intro V hV h
    by_cases hinj : ∀ x y : D, x.1.2 = y.1.2 → V x = V y → x = y
    · obtain ⟨τ, hτ, hs⟩ := exists_colStrict hinj
      have h2 := h (V ∘ τ) (fun i => by rw [card_content_comp, hV]) hs (colWeight_comp hτ)
      rw [colAlt_comp V hτ] at h2
      have := Submodule.smul_mem _ (sgn K τ) h2
      rwa [smul_smul, sgn_mul_self, one_smul] at this
    · push Not at hinj
      obtain ⟨x, y, hc, he, hne⟩ := hinj
      rw [colAlt_eq_zero hK hne hc he]
      exact zero_mem _
  refine reduce U hγ fun W hW hs hw => ?_
  clear hw
  induction hn : #{V : D → Fin m | colWeight W < colWeight V} using Nat.strong_induction_on
    generalizing W with
  | _ n ih =>
  by_cases hrow : ∀ x y : D, x.1.1 = y.1.1 → y.1.2 = x.1.2 + 1 → (W x : ℕ) ≤ W y
  · exact Submodule.subset_span
      ⟨⟨⟨W, isSemistandard_of_adjacent hD hs hrow⟩, hW⟩, rfl⟩
  push Not at hrow
  obtain ⟨p, q, hpr, hpc, hpq⟩ := hrow
  set A : Finset D := {x | x.1.2 = p.1.2 ∧ p.1.1 ≤ x.1.1} with hA
  set B : Finset D := {x | x.1.2 = q.1.2 ∧ x.1.1 ≤ p.1.1} with hB
  have hAB : Disjoint A B := disjoint_left.2 fun x ha hb => by
    simp only [hA, hB, mem_filter, mem_univ, true_and] at ha hb
    omega
  set G : Subgroup (Perm D) :=
    { carrier := {π | ∀ x ∉ A ∪ B, π x = x}
      one_mem' := fun _ _ => rfl
      mul_mem' := fun {a b} ha hb x hx => by rw [Perm.mul_apply, hb x hx, ha x hx]
      inv_mem' := fun {a} ha x hx => by
        nth_rewrite 1 [← ha x hx]
        rw [Perm.coe_inv, symm_apply_apply] } with hG
  have memG : ∀ π : Perm D, π ∈ G ↔ ∀ x ∉ A ∪ B, π x = x := fun _ => Iff.rfl
  have stable : ∀ π ∈ G, ∀ x ∈ A ∪ B, π x ∈ A ∪ B := by
    intro π hπ x hx
    by_contra h
    have := hπ _ h
    exact h (by rw [π.injective this]; exact hx)
  -- the relation
  have garnir : ∑ π : G, sgn K π.1 • colAlt K (W ∘ π.1) = 0 := by
    simp only [colAlt, smul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun σ _ => ?_
    -- two positions of `A ∪ B` are sent into one row
    obtain ⟨a, ha, b, hb, hab, hr⟩ : ∃ a ∈ A ∪ B, ∃ b ∈ A ∪ B, a ≠ b ∧
        (σ.1 a).1.1 = (σ.1 b).1.1 := by
      set R : Finset ℤ := (univ.filter fun x : D => x.1.2 = p.1.2 ∨ x.1.2 = q.1.2).image
        fun x : D => x.1.1 with hR
      have hRsub : R ⊆ A.image (fun x => x.1.1) ∪ B.image fun x => x.1.1 := by
        intro i hi
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
        simp only [mem_filter, mem_univ, true_and] at hx
        rw [mem_union, mem_image, mem_image]
        rcases le_or_gt x.1.1 p.1.1 with h | h
        · right
          rcases hx with hx | hx
          · have hz : (x.1.1, q.1.2) ∈ D :=
              hD x.1 x.2 q.1 q.2 (by omega) (by omega) x.1.1 (mem_Icc.2 ⟨le_rfl, by omega⟩)
                q.1.2 (mem_Icc.2 ⟨by omega, le_rfl⟩)
            exact ⟨⟨_, hz⟩, by simp [hB, h], rfl⟩
          · exact ⟨x, by simp [hB, hx, h], rfl⟩
        · left
          rcases hx with hx | hx
          · exact ⟨x, by simp [hA, hx, h.le], rfl⟩
          · have hz : (x.1.1, p.1.2) ∈ D :=
              hD p.1 p.2 x.1 x.2 h.le (by omega) x.1.1 (mem_Icc.2 ⟨h.le, le_rfl⟩)
                p.1.2 (mem_Icc.2 ⟨le_rfl, by omega⟩)
            exact ⟨⟨_, hz⟩, by simp [hA, h.le], rfl⟩
      have hcard : R.card < (A ∪ B).card := by
        have h1 : p.1.1 ∈ A.image (fun x => x.1.1) ∩ B.image fun x => x.1.1 := by
          rw [mem_inter, mem_image, mem_image]
          exact ⟨⟨p, by simp [hA], rfl⟩, q, by simp [hB, hpr], hpr.symm⟩
        have h2 := card_union_add_card_inter (A.image fun x => x.1.1) (B.image fun x => x.1.1)
        have h3 := card_pos.2 ⟨_, h1⟩
        have h4 := card_le_card hRsub
        have h5 : (A.image fun x => x.1.1).card ≤ A.card := card_image_le
        have h6 : (B.image fun x => x.1.1).card ≤ B.card := card_image_le
        rw [card_union_of_disjoint hAB]
        omega
      refine exists_ne_map_eq_of_card_lt_of_maps_to hcard fun x hx => ?_
      refine mem_image.2 ⟨σ.1 x, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
      rw [σ.2]
      rcases mem_union.1 hx with h | h
      · exact .inl (mem_filter.1 h).2.1
      · exact .inr (mem_filter.1 h).2.1
    have hs : swap a b ∈ G := by
      intro x hx
      exact swap_apply_of_ne_of_ne (fun h => hx (h ▸ ha)) fun h => hx (h ▸ hb)
    refine sum_involution (fun π _ => π * ⟨swap a b, hs⟩) (fun π _ => ?_) (fun π _ _ h => ?_)
      (fun _ _ => mem_univ _) fun π _ => ?_
    · have e : (W ∘ (π.1 * swap a b)) ∘ ⇑σ.1⁻¹
          = ((W ∘ π.1) ∘ ⇑σ.1⁻¹) ∘ ⇑(swap (σ.1 a) (σ.1 b)) := by
        funext x
        have : swap a b (σ.1⁻¹ x) = σ.1⁻¹ (swap (σ.1 a) (σ.1 b) x) := by
          have h := σ.1.symm.injective.swap_apply (σ.1 a) (σ.1 b) x
          rw [symm_apply_apply, symm_apply_apply] at h
          exact h
        simp only [Function.comp_apply, Perm.mul_apply, this]
      have hρ : ∀ x, (swap (σ.1 a) (σ.1 b) x).1.1 = x.1.1 := by
        intro x
        rcases eq_or_ne x (σ.1 a) with rfl | h1
        · rw [swap_apply_left, hr]
        rcases eq_or_ne x (σ.1 b) with rfl | h2
        · rw [swap_apply_right, hr]
        · rw [swap_apply_of_ne_of_ne h1 h2]
      rw [Subgroup.coe_mul, e, rowColor_comp_rowPreserving _ hρ, sgn_mul, sgn_swap hab, mul_neg_one,
        neg_smul]
      exact add_neg_cancel _
    · have h' := congrArg Subtype.val h
      rw [Subgroup.coe_mul] at h'
      exact hab (swap_eq_one_iff.1 (mul_eq_left.1 h'))
    · refine Subtype.ext ?_
      simp only [Subgroup.coe_mul, mul_assoc, swap_mul_self, mul_one]
  -- the terms in the column group are multiples of `colAlt W`, the others are reducible
  have rest : ∀ π : G, π.1 ∉ colGroup D →
      colAlt K (W ∘ π.1) ∈ semistandardSpan D K γ := by
    intro π hπ
    refine reduce (W ∘ π.1) (fun i => by rw [card_content_comp, hW]) fun V hV hVs hVw => ?_
    have gain : colWeight W < colWeight (W ∘ π.1) := by
      set d : D → ℤ := fun y => (π.1⁻¹ y).1.2 - y.1.2 with hd
      have hsum : ∑ y, d y = 0 := by
        rw [hd, sum_sub_distrib, Equiv.sum_comp π.1⁻¹ fun y => y.1.2, sub_self]
      have diff : colWeight (W ∘ π.1) - colWeight W
          = ∑ y, d y * ((W y : ℕ) - (W q : ℕ) : ℤ) := by
        have e1 : colWeight (W ∘ π.1) = ∑ y, (π.1⁻¹ y).1.2 * (W y : ℕ) := by
          refine Fintype.sum_equiv π.1 _ _ fun x => ?_
          rw [Perm.coe_inv, symm_apply_apply, Function.comp_apply]
        rw [e1, colWeight, ← sum_sub_distrib]
        have : ∑ y, d y * ((W y : ℕ) - (W q : ℕ) : ℤ)
            = ∑ y, d y * (W y : ℕ) - (∑ y, d y) * (W q : ℕ) := by
          rw [sum_mul, ← sum_sub_distrib]
          exact sum_congr rfl fun y _ => by ring
        rw [this, hsum, zero_mul, sub_zero]
        exact sum_congr rfl fun y _ => by rw [hd]; ring
      -- the sign of each term
      have hcol : ∀ y ∈ A ∪ B, y.1.2 = p.1.2 ∨ y.1.2 = q.1.2 := by
        intro y hy
        rcases mem_union.1 hy with h | h
        · exact .inl (mem_filter.1 h).2.1
        · exact .inr (mem_filter.1 h).2.1
      have inv_mem : π.1⁻¹ ∈ G := inv_mem π.2
      have big : ∀ y ∈ A, (W q : ℕ) < W y := by
        intro y hy
        obtain ⟨-, h1, h2⟩ := mem_filter.1 hy
        rcases h2.lt_or_eq with h | h
        · exact hpq.trans (hs p y h1.symm h)
        · have : y = p := Subtype.ext (Prod.ext h.symm h1)
          rw [this]
          exact hpq
      have small : ∀ y ∈ B, (W y : ℕ) ≤ W q := by
        intro y hy
        obtain ⟨-, h1, h2⟩ := mem_filter.1 hy
        rcases h2.lt_or_eq with h | h
        · exact (hs y q h1 (hpr ▸ h)).le
        · have : y = q := Subtype.ext (Prod.ext (h.trans hpr) h1)
          rw [this]
      have nonneg : ∀ y, 0 ≤ d y * ((W y : ℕ) - (W q : ℕ) : ℤ) := by
        intro y
        by_cases hy : y ∈ A ∪ B
        · have h := hcol _ (stable _ inv_mem y hy)
          rcases mem_union.1 hy with hA' | hB'
          · have h1 := (mem_filter.1 hA').2.1
            have h2 := big y hA'
            exact mul_nonneg (by simp only [hd]; omega) (by omega)
          · have h1 := (mem_filter.1 hB').2.1
            have h2 := small y hB'
            exact mul_nonneg_of_nonpos_of_nonpos (by simp only [hd]; omega) (by omega)
        · have : d y = 0 := by simp only [hd, inv_mem y hy, sub_self]
          rw [this, zero_mul]
      have pos : ∃ y, 0 < d y * ((W y : ℕ) - (W q : ℕ) : ℤ) := by
        by_contra h
        push Not at h
        have zero : ∀ y, d y * ((W y : ℕ) - (W q : ℕ) : ℤ) = 0 := fun y =>
          le_antisymm (h y) (nonneg y)
        have dA : ∀ y ∈ A, d y = 0 := fun y hy =>
          (mul_eq_zero.1 (zero y)).resolve_right (by have := big y hy; omega)
        have dle : ∀ y ∉ A, d y ≤ 0 := by
          intro y hy
          by_cases hB' : y ∈ B
          · have h' := hcol _ (stable _ inv_mem y (mem_union_right _ hB'))
            have h1 := (mem_filter.1 hB').2.1
            simp only [hd]
            omega
          · have : y ∉ A ∪ B := by simp [hy, hB']
            simp only [hd, inv_mem y this, sub_self, le_refl]
        have dzero : ∀ y, d y = 0 := by
          have hle : ∀ y, d y ≤ 0 := fun y =>
            if hy : y ∈ A then (dA y hy).le else dle y hy
          intro y
          exact (sum_eq_zero_iff_of_nonpos fun y _ => hle y).1 hsum y (mem_univ _)
        refine hπ (inv_inv π.1 ▸ (colGroup D).inv_mem fun y => ?_)
        have := dzero y
        simp only [hd] at this
        omega
      obtain ⟨y, hy⟩ := pos
      have := sum_pos' (s := univ) (fun z _ => nonneg z) ⟨y, mem_univ _, hy⟩
      omega
    refine ih _ ?_ V hV hVs rfl
    rw [← hn, hVw]
    refine card_lt_card ((ssubset_iff_of_subset fun V' hV' => ?_).2
      ⟨W ∘ π.1, mem_filter.2 ⟨mem_univ _, gain⟩, by simp⟩)
    simp only [mem_filter, mem_univ, true_and] at hV' ⊢
    exact gain.trans hV'
  -- conclude
  set inC : Finset G := {π : G | π.1 ∈ colGroup D} with hinC
  have hsplit := sum_filter_add_sum_filter_not univ (fun π : G => π.1 ∈ colGroup D)
    fun π => sgn K π.1 • colAlt K (W ∘ π.1)
  rw [garnir] at hsplit
  have h1 : ∑ π ∈ inC, sgn K π.1 • colAlt K (W ∘ π.1) = (inC.card : K) • colAlt K W := by
    rw [sum_congr rfl (g := fun _ => colAlt K W) fun π hπ => ?_, sum_const, Nat.cast_smul_eq_nsmul]
    rw [colAlt_comp W (mem_filter.1 hπ).2, smul_smul, sgn_mul_self, one_smul]
  have h2 : (inC.card : K) ≠ 0 := by
    have e : inC.card = Fintype.card (G ⊓ colGroup D : Subgroup (Perm D)) := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun π => ⟨π.1.1, π.1.2, (mem_filter.1 π.2).2⟩
          invFun := fun π => ⟨⟨π.1, π.2.1⟩, mem_filter.2 ⟨mem_univ _, π.2.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [e]
    exact cells_factorial_ne_zero hK _
  have h3 : (inC.card : K) • colAlt K W ∈ semistandardSpan D K γ := by
    rw [← h1, hinC, eq_neg_of_add_eq_zero_left hsplit]
    refine neg_mem (sum_mem fun π hπ => Submodule.smul_mem _ _ (rest π (mem_filter.1 hπ).2))
  have := Submodule.smul_mem _ (inC.card : K)⁻¹ h3
  rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at this

/-! ### Independence -/

/-- A semistandard filling is determined by its row colors. -/
theorem eq_of_rowColor_eq {U V : D → Fin m} (hU : IsSemistandard D fun x => (U x : ℕ))
    (hV : IsSemistandard D fun x => (V x : ℕ)) (h : rowColor U = rowColor V) : U = V := by
  by_contra hne
  obtain ⟨x0, hx0⟩ : ∃ x, U x ≠ V x := not_forall.1 fun e => hne (funext e)
  -- the leftmost disagreement of a row
  obtain ⟨x, hx, hmin⟩ := exists_min_image ({x : D | x.1.1 = x0.1.1 ∧ U x ≠ V x} : Finset D)
    (fun x => x.1.2) ⟨x0, by simp [hx0]⟩
  simp only [mem_filter, mem_univ, true_and] at hx hmin
  have key : ∀ U V : D → Fin m, IsSemistandard D (fun x => (V x : ℕ)) → rowColor U = rowColor V →
      (∀ y : D, y.1.1 = x.1.1 → y.1.2 < x.1.2 → U y = V y) → (U x : ℕ) < V x → False := by
    intro U V hV h agree hlt
    have hc := congrFun h (x.1.1, U x)
    refine absurd hc (ne_of_gt (card_lt_card ((ssubset_iff_of_subset fun y hy => ?_).2
      ⟨x, by simp, by simp [(Fin.lt_def.2 hlt).ne']⟩)))
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    have hyx : y.1.2 < x.1.2 := by
      by_contra hc
      have := (hV x y hy.1.symm.le (not_lt.1 hc)).1
      simp only [hy.2] at this
      omega
    exact ⟨hy.1, (agree y hy.1 hyx).trans hy.2⟩
  have agree : ∀ y : D, y.1.1 = x.1.1 → y.1.2 < x.1.2 → U y = V y := by
    intro y h1 h2
    by_contra hc
    exact absurd (hmin y ⟨h1.trans hx.1, hc⟩) (not_le.2 h2)
  rcases lt_trichotomy (U x : ℕ) (V x) with hlt | heq | hlt
  · exact key U V hV h agree hlt
  · exact hx.2 (Fin.ext heq)
  · exact key V U hU h.symm (fun y a b => (agree y a b).symm) hlt

theorem linearIndependent_colAlt (γ : Fin m → ℕ) :
    LinearIndependent K fun U : {T : SSYT D m // ∀ i, content T.1 i = γ i} => colAlt K U.1.1 := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  obtain ⟨U0, hU0⟩ := not_forall.1 hne
  obtain ⟨U, hU, hmax⟩ := exists_max_image
    ({U | c U ≠ 0} : Finset {T : SSYT D m // ∀ i, content T.1 i = γ i})
    (fun U => rowWeight U.1.1) ⟨U0, by simpa using hU0⟩
  simp only [mem_filter, mem_univ, true_and] at hU hmax
  have strict : ∀ V : SSYT D m, ColStrict V.1 := fun V x y h1 h2 =>
    (V.2 x y h2.le h1.le).2 h1 h2
  have coeff : ∀ V : {T : SSYT D m // ∀ i, content T.1 i = γ i}, c V ≠ 0 →
      colAlt K V.1.1 (rowColor U.1.1) = if V = U then 1 else 0 := by
    intro V hV
    have only : ∀ σ : colGroup D, rowColor (V.1.1 ∘ ⇑σ.1⁻¹) = rowColor U.1.1 → σ = 1 ∧ V = U := by
      intro σ h
      have w := rowWeight_le (strict V.1) (inv_mem σ.2)
      have e := rowWeight_eq_of_rowColor_eq h
      have h1 : σ.1⁻¹ = 1 := w.2 (le_antisymm w.1 (e ▸ hmax V hV))
      rw [inv_eq_one] at h1
      refine ⟨Subtype.ext h1, Subtype.ext (Subtype.ext (eq_of_rowColor_eq V.1.2 U.1.2 ?_))⟩
      rw [← h, h1, inv_one]
      rfl
    unfold colAlt
    rw [Finsupp.finsetSum_apply]
    split_ifs with h
    · rw [sum_eq_single (1 : colGroup D)]
      · have : V.1.1 ∘ ⇑(1 : colGroup D).1⁻¹ = U.1.1 := by
          rw [h, OneMemClass.coe_one, inv_one]
          rfl
        rw [this]
        simp [sgn]
      · intro σ _ hσ
        rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero]
        exact fun e => hσ (only σ e.symm).1
      · exact fun h => absurd (mem_univ _) h
    · refine sum_eq_zero fun σ _ => ?_
      rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero]
      exact fun e => h (only σ e.symm).2
  have := congrArg (fun f => f (rowColor U.1.1)) hc
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.zero_apply, smul_eq_mul] at this
  rw [sum_eq_single U] at this
  · rw [coeff U hU, if_pos rfl, mul_one] at this
    exact hU this
  · intro V _ hV
    by_cases h : c V = 0
    · rw [h, zero_mul]
    · rw [coeff V h, if_neg hV, mul_zero]
  · exact fun h => absurd (mem_univ _) h

/-- **The rank of the colored alternations**: the semistandard fillings index a basis. -/
theorem finrank_semistandardSpan (γ : Fin m → ℕ) :
    Module.finrank K (semistandardSpan D K γ) = kostka D γ := by
  rw [semistandardSpan, finrank_span_eq_card (linearIndependent_colAlt γ), kostka,
    Nat.card_eq_fintype_card]

end SkewExistenceAyb.Components
