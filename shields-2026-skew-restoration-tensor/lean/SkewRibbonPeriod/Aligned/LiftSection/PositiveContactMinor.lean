-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveContactMinor.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveContactMinor.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveContactMinor.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveSectionAssemble

/-!
# Jacobi-Trudi minors on finite sets of labels

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:positive-section`): "Both are nonzero actual
contact-cofactor ratios."

For finite sets `R`, `C` of integers of the same size `k`, `decK` lists them in decreasing order and
`betaDet (decK R) (decK C)` is the minor `det (h_{r - c})`.  It is a nonzero polynomial as soon as
an injection `C → R` does not decrease labels (`betaDet_decK_ne_zero`), because its sorted rows then
lie weakly above its sorted columns and the diagonal monomial has coefficient one.  At a
specialization where the minor is nonzero, a vector `c` supported on `C` with every `R`-row of the
minor vanishing is zero (`minor_kernel_zero`), and every right-hand side is attained
(`minor_solve`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Finset

/-- The elements of a finite set of `k` integers in decreasing order. -/
noncomputable def decK (S : Finset ℤ) {k : ℕ} (h : S.card = k) : Fin k → ℤ :=
  fun i => S.orderEmbOfFin h (Fin.rev i)

section Dec

variable {S : Finset ℤ} {k : ℕ} (h : S.card = k)

theorem decK_strictAnti : StrictAnti (decK S h) :=
  fun _ _ hab => (S.orderEmbOfFin h).strictMono (Fin.rev_lt_rev.2 hab)

theorem decK_mem (i : Fin k) : decK S h i ∈ S := S.orderEmbOfFin_mem h _

theorem decK_image : univ.image (decK S h) = S := by
  ext x
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; exact decK_mem h i
  · intro hx
    have : x ∈ Set.range (S.orderEmbOfFin h) := by rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨j, hj⟩ := this
    exact ⟨Fin.rev j, by simp [decK, hj]⟩

end Dec

/-- **Sorted pairing from a label-nondecreasing injection.**  If `C` is the image of `IC` under `u`,
and `σ` maps `IC` injectively into `R` with `u ≤ σ`, then the `i`th largest element of `C` is at most
the `i`th largest element of `R`. -/
theorem decK_le {ι : Type*} [DecidableEq ι] {R C : Finset ℤ} {k : ℕ} (hR : R.card = k)
    (hC : C.card = k) (IC : Finset ι) (u σ : ι → ℤ) (hu : Set.InjOn u IC)
    (hCu : C = IC.image u) (hσ : Set.InjOn σ IC) (hσR : ∀ i ∈ IC, σ i ∈ R)
    (hle : ∀ i ∈ IC, u i ≤ σ i) (i : Fin k) : decK C hC i ≤ decK R hR i := by
  by_contra hlt
  push_neg at hlt
  set t := decK C hC i with ht
  -- the first `i + 1` elements of `C` are at least `t`
  have h1 : (Finset.Iic i).image (decK C hC) ⊆ C.filter (fun c => t ≤ c) := by
    intro c hc
    simp only [mem_image, mem_Iic] at hc
    obtain ⟨j, hji, rfl⟩ := hc
    exact mem_filter.2 ⟨decK_mem hC j, (decK_strictAnti hC).antitone hji⟩
  have h2 : (Finset.Iic i).card = (i : ℕ) + 1 := by simp
  have h3 : (Finset.Iic i).card ≤ (C.filter (fun c => t ≤ c)).card := by
    have := card_le_card h1
    rwa [card_image_of_injective _ (decK_strictAnti hC).injective] at this
  set A := IC.filter (fun a => t ≤ u a) with hA
  have h4 : C.filter (fun c => t ≤ c) = A.image u := by
    ext c
    simp only [mem_filter, hCu, mem_image, hA]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hc⟩; exact ⟨a, ⟨ha, hc⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hc⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, hc⟩
  have h5 : (C.filter (fun c => t ≤ c)).card ≤ A.card := by rw [h4]; exact card_image_le
  have h6 : A.image σ ⊆ R.filter (fun r => t ≤ r) := by
    intro r hr
    simp only [mem_image, hA, mem_filter] at hr
    obtain ⟨a, ⟨ha, hta⟩, rfl⟩ := hr
    exact mem_filter.2 ⟨hσR a ha, le_trans hta (hle a ha)⟩
  have h7 : A.card ≤ (R.filter (fun r => t ≤ r)).card := by
    have := card_le_card h6
    rwa [card_image_of_injOn (hσ.mono (by intro a ha; exact (mem_filter.1 ha).1))] at this
  have h8 : R.filter (fun r => t ≤ r) ⊆ (Finset.Iio i).image (decK R hR) := by
    intro r hr
    obtain ⟨hrR, hrt⟩ := mem_filter.1 hr
    have : r ∈ univ.image (decK R hR) := by rw [decK_image hR]; exact hrR
    obtain ⟨j, -, rfl⟩ := mem_image.1 this
    refine mem_image.2 ⟨j, mem_Iio.2 ?_, rfl⟩
    by_contra hji
    push_neg at hji
    have := (decK_strictAnti hR).antitone hji
    omega
  have h9 : (R.filter (fun r => t ≤ r)).card ≤ (i : ℕ) := by
    have := card_le_card h8
    rwa [card_image_of_injective _ (decK_strictAnti hR).injective, Fin.card_Iio] at this
  omega

/-- **The minor of a label-nondecreasing injection is a nonzero polynomial.** -/
theorem betaDet_decK_ne_zero {ι : Type*} [DecidableEq ι] {R C : Finset ℤ} {k : ℕ}
    (hR : R.card = k) (hC : C.card = k) (IC : Finset ι) (u σ : ι → ℤ) (hu : Set.InjOn u IC)
    (hCu : C = IC.image u) (hσ : Set.InjOn σ IC) (hσR : ∀ i ∈ IC, σ i ∈ R)
    (hle : ∀ i ∈ IC, u i ≤ σ i) : betaDet (decK R hR) (decK C hC) ≠ 0 := by
  intro h0
  have := (betaDet_extremal (decK_strictAnti hR) (decK_strictAnti hC)
    (decK_le hR hC IC u σ hu hCu hσ hσR hle)).1
  rw [h0] at this
  simp at this

section Kernel

variable {K : Type*} [Field K]

theorem minor_det_eq (φ : Lambda →+* K) {R C : Finset ℤ} {k : ℕ} (hR : R.card = k)
    (hC : C.card = k) :
    φ (betaDet (decK R hR) (decK C hC)) =
      (Matrix.of fun i j : Fin k => φ (hh (decK R hR i - decK C hC j))).det := by
  unfold betaDet
  rw [RingHom.map_det]
  congr 1

/-- A sum over `C` is a sum over its decreasing enumeration. -/
theorem sum_decK {C : Finset ℤ} {k : ℕ} (hC : C.card = k) (F : ℤ → K) :
    ∑ y ∈ C, F y = ∑ j : Fin k, F (decK C hC j) := by
  conv_lhs => rw [← decK_image hC]
  exact Finset.sum_image fun a _ b _ hab => (decK_strictAnti hC).injective hab

/-- **A vector in the kernel of a nonsingular minor vanishes.** -/
theorem minor_kernel_zero (φ : Lambda →+* K) {R C : Finset ℤ} {k : ℕ} (hR : R.card = k)
    (hC : C.card = k) (hdet : φ (betaDet (decK R hR) (decK C hC)) ≠ 0) (c : ℤ → K)
    (h : ∀ r ∈ R, ∑ y ∈ C, c y * φ (hh (r - y)) = 0) : ∀ y ∈ C, c y = 0 := by
  set M : Matrix (Fin k) (Fin k) K := Matrix.of fun i j => φ (hh (decK R hR i - decK C hC j))
    with hM
  have hd : M.det ≠ 0 := by rw [← minor_det_eq φ hR hC]; exact hdet
  have hv : M.mulVec (fun j => c (decK C hC j)) = 0 := by
    funext i
    have := h _ (decK_mem hR i)
    rw [sum_decK hC] at this
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.of_apply, Pi.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hz := Matrix.eq_zero_of_mulVec_eq_zero hd hv
  intro y hy
  rw [← decK_image hC] at hy
  obtain ⟨j, -, rfl⟩ := mem_image.1 hy
  exact congrFun hz j

/-- **A nonsingular minor attains every right-hand side.** -/
theorem minor_solve (φ : Lambda →+* K) {R C : Finset ℤ} {k : ℕ} (hR : R.card = k)
    (hC : C.card = k) (hdet : φ (betaDet (decK R hR) (decK C hC)) ≠ 0) (b : ℤ → K) :
    ∃ c : ℤ → K, ∀ r ∈ R, ∑ y ∈ C, c y * φ (hh (r - y)) = b r := by
  set M : Matrix (Fin k) (Fin k) K := Matrix.of fun i j => φ (hh (decK R hR i - decK C hC j))
    with hM
  have hd : IsUnit M.det := (isUnit_iff_ne_zero).2 (by rw [← minor_det_eq φ hR hC]; exact hdet)
  set v : Fin k → K := M⁻¹.mulVec (fun i => b (decK R hR i)) with hv
  have hMv : M.mulVec v = fun i => b (decK R hR i) := by
    rw [hv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, Matrix.one_mulVec]
  refine ⟨fun y => ∑ j, if decK C hC j = y then v j else 0, fun r hr => ?_⟩
  have hcj : ∀ j, (∑ j', if decK C hC j' = decK C hC j then v j' else 0) = v j := by
    intro j
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      rw [if_neg]
      exact fun h => hj' ((decK_strictAnti hC).injective h)
    · simp
  rw [sum_decK hC]
  simp only [hcj]
  rw [← decK_image hR] at hr
  obtain ⟨i, -, rfl⟩ := mem_image.1 hr
  have := congrFun hMv i
  rw [← this]
  simp only [Matrix.mulVec, dotProduct, hM, Matrix.of_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end Kernel

end SkewRibbonPeriod
