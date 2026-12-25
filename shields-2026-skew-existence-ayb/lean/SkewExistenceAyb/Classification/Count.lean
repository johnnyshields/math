/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Classification.Factorization
import SkewGluing.OlsonHarris.Plan.Assemble

/-!
# `thm:connected`(ii): the size of the connected class

Finiteness of the connected class, and `|𝒞(F)| = 2^r` for every irreducible factorization, from
`thm:first-mark` and the tensor corollary.
-/

namespace SkewExistenceAyb.Classification

open SkewGluing

/-- The rows (or columns) of a connected diagram fill the interval between any two of them. -/
private theorem uIcc_subset_image {D : Diagram} (hD : IsEdgeConnected D) (f : ℤ × ℤ → ℤ)
    (hf : ∀ a b, CellAdj a b → |a - b|.1 ≤ 1 ∧ |a - b|.2 ≤ 1 → |f a - f b| ≤ 1)
    {a x : ℤ × ℤ} (ha : a ∈ D) (hx : x ∈ D) : Finset.uIcc (f a) (f x) ⊆ D.image f := by
  have key := hD.2 a ha x hx
  clear hx
  induction key with
  | refl =>
    intro i hi
    rw [Finset.uIcc_self, Finset.mem_singleton] at hi
    exact Finset.mem_image.mpr ⟨a, ha, hi.symm⟩
  | @tail b c _ hbc ih =>
    intro i hi
    have h1 : |f b - f c| ≤ 1 := by
      refine hf b c hbc.2.2 ?_
      have := hbc.2.2
      unfold CellAdj at this
      have := abs_nonneg (b.1 - c.1)
      have := abs_nonneg (b.2 - c.2)
      change |b.1 - c.1| ≤ 1 ∧ |b.2 - c.2| ≤ 1
      exact ⟨by linarith, by linarith⟩
    rw [abs_le] at h1
    rw [Finset.mem_uIcc] at hi
    by_cases hic : i = f c
    · exact Finset.mem_image.mpr ⟨c, hbc.2.1, hic.symm⟩
    · apply ih
      rw [Finset.mem_uIcc]
      omega

/-- A connected diagram through the origin lies in the box of side its area. -/
theorem subset_box {D : Diagram} (hD : IsEdgeConnected D) (h0 : (0 : ℤ × ℤ) ∈ D) :
    D ⊆ Finset.Icc (-(D.card : ℤ)) D.card ×ˢ Finset.Icc (-(D.card : ℤ)) D.card := by
  intro x hx
  have key : ∀ f : ℤ × ℤ → ℤ, f 0 = 0 →
      (∀ a b, CellAdj a b → |a - b|.1 ≤ 1 ∧ |a - b|.2 ≤ 1 → |f a - f b| ≤ 1) →
      f x ∈ Finset.Icc (-(D.card : ℤ)) D.card := by
    intro f hf0 hf
    have h := Finset.card_le_card (uIcc_subset_image hD f hf h0 hx)
    have h' := h.trans Finset.card_image_le
    rw [hf0, Int.card_uIcc] at h'
    rw [Finset.mem_Icc]
    omega
  rw [Finset.mem_product]
  refine ⟨key Prod.fst rfl fun a b _ h => ?_, key Prod.snd rfl fun a b _ h => ?_⟩
  · exact h.1
  · exact h.2

theorem sw_normalize {D : Diagram} (hD : D.Nonempty) : sw (SkewGluing.normalize D) = 0 := by
  unfold SkewGluing.normalize
  rw [sw_translate hD, add_neg_cancel]

theorem isTranslate_normalize (D : Diagram) : IsTranslate D (SkewGluing.normalize D) := ⟨_, rfl⟩

theorem normalize_eq_self {D : Diagram} (h : sw D = 0) : SkewGluing.normalize D = D := by
  unfold SkewGluing.normalize
  rw [h, neg_zero, translate_zero]

theorem normalize_eq_iff {D D' : Diagram} (hD : D.Nonempty) :
    SkewGluing.normalize D = SkewGluing.normalize D' ↔ IsTranslate D D' := by
  constructor
  · intro h
    refine (isTranslate_normalize D).trans ?_
    rw [h]
    exact IsTranslate.symm (isTranslate_normalize D')
  · rintro ⟨t, rfl⟩
    exact (normalize_translate hD t).symm

theorem normalize_mem_normalizedSchurClass {F G : Diagram} (hG : IsConnectedSkew G)
    (hs : cellSchur G = cellSchur F) : SkewGluing.normalize G ∈ normalizedSchurClass F :=
  ⟨(isTranslate_normalize G).isConnectedSkew hG,
    (isTranslate_normalize G).cellSchur_eq.trans hs, sw_normalize hG.2.1⟩

/-- **The connected class is finite.** -/
theorem normalizedSchurClass_finite {F : Diagram} (hF : IsConnectedSkew F) :
    (normalizedSchurClass F).Finite := by
  refine Set.Finite.subset
    (Finset.finite_toSet (Finset.Icc (-(F.card : ℤ)) F.card ×ˢ
      Finset.Icc (-(F.card : ℤ)) F.card).powerset) fun G hG => ?_
  obtain ⟨hGc, hs, hsw⟩ := hG
  have hcard : G.card = F.card := Plan.card_eq_of_cellSchur_eq hGc hF hs
  have h0 : (0 : ℤ × ℤ) ∈ G := hsw ▸ sw_mem hGc.2.1
  rw [Finset.mem_coe, Finset.mem_powerset, ← hcard]
  exact subset_box hGc.2 h0

theorem normalizedSchurClass_congr {F G : Diagram} (h : IsTranslate F G) :
    normalizedSchurClass F = normalizedSchurClass G := by
  unfold normalizedSchurClass
  rw [h.cellSchur_eq]

open scoped Classical in
/-- The class of a diagram without a proper chart is its half-turn orbit. -/
theorem ncard_of_not_hasProperChart (hFM : FirstMarkStatement) {E : Diagram}
    (hE : IsConnectedSkew E) (hr : ¬ HasProperChart E) :
    (normalizedSchurClass E).ncard = if IsSelfTurned E then 1 else 2 := by
  have hE' : IsConnectedSkew (rotate E) := isConnectedSkew_rotate hE
  have hclass : normalizedSchurClass E =
      {SkewGluing.normalize E, SkewGluing.normalize (rotate E)} := by
    ext G
    constructor
    · rintro ⟨hG, hs, hsw⟩
      rw [Set.mem_insert_iff, Set.mem_singleton_iff, ← normalize_eq_self hsw]
      by_contra h
      push Not at h
      refine hr (hFM E hE ⟨G, hG, hs, fun hc => h.1 ?_, fun hc => h.2 ?_⟩)
      · exact ((normalize_eq_iff hE.2.1).mpr hc).symm
      · exact ((normalize_eq_iff hE'.2.1).mpr hc).symm
    · rintro (rfl | rfl)
      · exact normalize_mem_normalizedSchurClass hE rfl
      · exact normalize_mem_normalizedSchurClass hE' (cellSchur_rotate E)
  rw [hclass]
  have hiff : SkewGluing.normalize E = SkewGluing.normalize (rotate E) ↔ IsSelfTurned E :=
    normalize_eq_iff hE.2.1
  split_ifs with h
  · rw [hiff.mpr h, Set.pair_eq_singleton, Set.ncard_singleton]
  · exact Set.ncard_pair fun hc => h (hiff.mp hc)

open scoped Classical in
theorem asymmetryCount_nil (E : Diagram) :
    (⟨E, []⟩ : Presentation).asymmetryCount = if IsSelfTurned E then 0 else 1 := by
  unfold Presentation.asymmetryCount Presentation.factors
  split_ifs with h <;> simp [h]

open scoped Classical in
theorem asymmetryCount_snoc (E : Diagram) (l : List MarkedInner) (ω : MarkedInner) :
    (⟨E, l ++ [ω]⟩ : Presentation).asymmetryCount =
      (⟨E, l⟩ : Presentation).asymmetryCount + if IsSelfTurned ω.E then 0 else 1 := by
  unfold Presentation.asymmetryCount Presentation.factors
  rw [List.map_append, ← List.cons_append, List.countP_append]
  split_ifs with h <;> simp [h]

/-- The count for the product of an irreducible factorization. -/
theorem ncard_product (hFM : FirstMarkStatement) (hfree : MinimalChartDivisorFreeStatement)
    (hcount : FiberCountStatement) {E₁ : Diagram} {l : List MarkedInner}
    (h : IsIrreducibleFactorization E₁ l) :
    (normalizedSchurClass (product E₁ l)).ncard =
      2 ^ (⟨E₁, l⟩ : Presentation).asymmetryCount := by
  classical
  induction h with
  | first hc hr =>
    rw [product_nil, ncard_of_not_hasProperChart hFM hc hr, asymmetryCount_nil]
    split_ifs <;> rfl
  | step l ω _ hm ih =>
    set χ : Chart := ⟨product E₁ l, ω⟩ with hχ
    have hp : χ.period = (χ.period.toNat : ℤ) :=
      (Int.toNat_of_nonneg hm.1.2.2.2.period_pos.le).symm
    have h := hcount χ χ.period.toNat hm.1 hp
      (hfree χ (ω.compose (product E₁ l)) χ.period.toNat hm hp)
    have hpar : χ.parent = ω.compose (product E₁ l) := rfl
    rw [hpar] at h
    rw [product_append_singleton, h, asymmetryCount_snoc, pow_add]
    change (if IsSelfTurned ω.E then (normalizedSchurClass (product E₁ l)).ncard
      else 2 * (normalizedSchurClass (product E₁ l)).ncard) = _
    rw [ih]
    split_ifs
    · rw [pow_zero, mul_one]
    · rw [pow_one, mul_comm]

/-- **`thm:connected`(ii)**, from `thm:first-mark` and the tensor corollary. -/
theorem connectedCount_of (hFM : FirstMarkStatement) (hfree : MinimalChartDivisorFreeStatement)
    (hcount : FiberCountStatement) : ConnectedCountStatement := by
  intro F P hP hPF
  rw [← normalizedSchurClass_congr hPF]
  exact ncard_product hFM hfree hcount hP

/-- `r` is independent of the irreducible factorization. -/
theorem asymmetryCount_unique (hFM : FirstMarkStatement)
    (hfree : MinimalChartDivisorFreeStatement) (hcount : FiberCountStatement) {F : Diagram}
    {P Q : Presentation} (hP : IsIrreducibleFactorization P.first P.marks)
    (hQ : IsIrreducibleFactorization Q.first Q.marks) (hPF : P.Presents F)
    (hQF : Q.Presents F) : P.asymmetryCount = Q.asymmetryCount := by
  have h := connectedCount_of hFM hfree hcount
  exact Nat.pow_right_injective le_rfl ((h F P hP hPF).symm.trans (h F Q hQ hQF))

end SkewExistenceAyb.Classification
