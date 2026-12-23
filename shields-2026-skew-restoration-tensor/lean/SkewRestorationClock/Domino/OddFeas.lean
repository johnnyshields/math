/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/OddFeas.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.PaddedEval
import SkewRestorationClock.Domino.HeadDef

/-!
# Feasible selections of the Toeplitz matrix of `exp`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): "All feasible sorted minors are nonzero there."

For finite sets `K` (columns) and `R` (rows) of `Fin p`, `cnt S x` counts the elements of `S` at most
`x`.  The pair is *feasible* (`Feas K R`) when `|K| = |R|` and `cnt R x ≤ cnt K x` for every `x`: the
cumulative column count minus row count (the weak height) is nonnegative.

* `sorted_of_feas`, `feas_of_sorted`: feasibility is the sorted condition `k_a ≤ r_a`.
* `inj_of_feas`: for a feasible pair no nonzero vector supported on `K` is annihilated by the rows
  `R` of the Toeplitz matrix `Mq` of `exp` (the selected square is invertible at `exp z`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open Finset Shields Matrix

variable {p : ℕ}

/-- The coefficient `1 / k!` of the heat `exp z`. -/
noncomputable def hq (k : ℕ) : ℚ := ((k.factorial : ℕ) : ℚ)⁻¹

/-- The lower triangular Toeplitz matrix of `exp z`, truncated to size `p`. -/
noncomputable def Mq (p : ℕ) : Matrix (Fin p) (Fin p) ℚ :=
  Matrix.of fun x c => if (c : ℕ) ≤ (x : ℕ) then hq ((x : ℕ) - c) else 0

theorem Mq_apply (x c : Fin p) : Mq p x c = if (c : ℕ) ≤ (x : ℕ) then hq ((x : ℕ) - c) else 0 := rfl

theorem Mq_eq_zero {x c : Fin p} (h : (x : ℕ) < c) : Mq p x c = 0 := by
  rw [Mq_apply, if_neg (by omega)]


/-- **A feasible selection**: equal sizes and a nonnegative weak height. -/
def Feas (K R : Finset (Fin p)) : Prop := K.card = R.card ∧ ∀ x : ℕ, cnt R x ≤ cnt K x

theorem sorted_of_feas {K R : Finset (Fin p)} {k : ℕ} (hK : K.card = k) (hR : R.card = k)
    (hF : ∀ x : ℕ, cnt R x ≤ cnt K x) (a : Fin k) :
    K.orderEmbOfFin hK a ≤ R.orderEmbOfFin hR a := by
  classical
  by_contra hlt
  push Not at hlt
  set t := R.orderEmbOfFin hR a with ht
  have h1 : a.val + 1 ≤ cnt R (t : ℕ) := by
    have hsub : (univ.filter fun b : Fin k => b ≤ a).image (R.orderEmbOfFin hR) ⊆
        R.filter fun c : Fin p => (c : ℕ) ≤ (t : ℕ) := by
      intro c hc
      simp only [mem_image, mem_filter, mem_univ, true_and] at hc ⊢
      obtain ⟨b, hb, rfl⟩ := hc
      exact ⟨Finset.orderEmbOfFin_mem R hR b, by
        have := (R.orderEmbOfFin hR).monotone hb
        exact_mod_cast this⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (R.orderEmbOfFin hR).injective] at hc
    have : (univ.filter fun b : Fin k => b ≤ a).card = a.val + 1 := by
      have e : (univ.filter fun b : Fin k => b ≤ a) = Finset.Iic a := by ext; simp
      rw [e, Fin.card_Iic]
    unfold cnt; omega
  have h2 : cnt K (t : ℕ) ≤ a.val := by
    have hsub : (K.filter fun c : Fin p => (c : ℕ) ≤ (t : ℕ)) ⊆
        (univ.filter fun b : Fin k => b < a).image (K.orderEmbOfFin hK) := by
      intro c hc
      simp only [mem_filter] at hc
      have : c ∈ Set.range (K.orderEmbOfFin hK) := by
        rw [Finset.range_orderEmbOfFin]; exact hc.1
      obtain ⟨b, rfl⟩ := this
      simp only [mem_image, mem_filter, mem_univ, true_and]
      refine ⟨b, ?_, rfl⟩
      by_contra hba
      push Not at hba
      have := (K.orderEmbOfFin hK).monotone hba
      have h3 : (K.orderEmbOfFin hK a : ℕ) ≤ (t : ℕ) := le_trans (by exact_mod_cast this) hc.2
      have h4 : (t : ℕ) < (K.orderEmbOfFin hK a : ℕ) := by exact_mod_cast hlt
      omega
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (K.orderEmbOfFin hK).injective] at hc
    have : (univ.filter fun b : Fin k => b < a).card = a.val := by
      have e : (univ.filter fun b : Fin k => b < a) = Finset.Iio a := by ext; simp
      rw [e, Fin.card_Iio]
    unfold cnt; omega
  have := hF (t : ℕ)
  omega

theorem feas_of_sorted {K R : Finset (Fin p)} {k : ℕ} (hK : K.card = k) (hR : R.card = k)
    (hs : ∀ a : Fin k, K.orderEmbOfFin hK a ≤ R.orderEmbOfFin hR a) (x : ℕ) :
    cnt R x ≤ cnt K x := by
  classical
  have e : (R.filter fun c : Fin p => (c : ℕ) ≤ x) =
      (univ.filter fun b : Fin k => ((R.orderEmbOfFin hR b : Fin p) : ℕ) ≤ x).image
        (R.orderEmbOfFin hR) := by
    ext c
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hc, hcx⟩
      have : c ∈ Set.range (R.orderEmbOfFin hR) := by
        rw [Finset.range_orderEmbOfFin]; exact hc
      obtain ⟨b, rfl⟩ := this
      exact ⟨b, hcx, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem R hR b, hb⟩
  have hsub : (univ.filter fun b : Fin k => ((R.orderEmbOfFin hR b : Fin p) : ℕ) ≤ x).image
      (K.orderEmbOfFin hK) ⊆ K.filter fun c : Fin p => (c : ℕ) ≤ x := by
    intro c hc
    simp only [mem_image, mem_filter, mem_univ, true_and] at hc ⊢
    obtain ⟨b, hb, rfl⟩ := hc
    exact ⟨Finset.orderEmbOfFin_mem K hK b, le_trans (by exact_mod_cast hs b) hb⟩
  unfold cnt
  rw [e, Finset.card_image_of_injective _ (R.orderEmbOfFin hR).injective]
  calc _ = ((univ.filter fun b : Fin k => ((R.orderEmbOfFin hR b : Fin p) : ℕ) ≤ x).image
        (K.orderEmbOfFin hK)).card := by
          rw [Finset.card_image_of_injective _ (K.orderEmbOfFin hK).injective]
    _ ≤ _ := Finset.card_le_card hsub

/-- **The selected square of a feasible pair is invertible at `exp z`.** -/
theorem inj_of_feas {K R : Finset (Fin p)} (hF : Feas K R) (w : Fin p → ℚ)
    (hw : ∀ c, c ∉ K → w c = 0) (h : ∀ i ∈ R, ∑ c, Mq p i c * w c = 0) : w = 0 := by
  classical
  obtain ⟨hcard, hcnt⟩ := hF
  set k := K.card with hk
  have hR : R.card = k := hcard.symm
  let kE := K.orderEmbOfFin (rfl : K.card = k)
  let rE := R.orderEmbOfFin hR
  have hs := sorted_of_feas (rfl : K.card = k) hR hcnt
  let N : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun u v => Mq p (rE u) (kE v)
  have hI' : (R.map Fin.valEmbedding).card = k := by rw [card_map, hR]
  have hC' : (K.map Fin.valEmbedding).card = k := by rw [card_map]
  have hle' : ∀ a, a < (K.map Fin.valEmbedding).card →
      nthElem (K.map Fin.valEmbedding) a ≤ nthElem (R.map Fin.valEmbedding) a := by
    intro a ha
    rw [hC'] at ha
    have e1 := nthElem_map_val K (rfl : K.card = k) ⟨a, ha⟩
    have e2 := nthElem_map_val R hR ⟨a, ha⟩
    simp only at e1 e2
    rw [e1, e2]
    exact_mod_cast hs ⟨a, ha⟩
  have hpos := det_expEntry_pos' _ _ hI' hC' hle'
  have hcast : (N.map (Rat.cast : ℚ → ℝ)) =
      Matrix.of fun u v : Fin k => expEntry (nthElem (R.map Fin.valEmbedding) u)
        (nthElem (K.map Fin.valEmbedding) v) := by
    ext u v
    simp only [N, Matrix.map_apply, Matrix.of_apply, Mq_apply, hq]
    rw [nthElem_map_val R hR u, nthElem_map_val K (rfl : K.card = k) v]
    simp only [expEntry]
    split_ifs <;> simp <;> rfl
  have hdet : N.det ≠ 0 := by
    intro h0
    have := RingHom.map_det (Rat.castHom ℝ) N
    rw [h0, map_zero] at this
    have h2 : (Rat.castHom ℝ).mapMatrix N = N.map (Rat.cast : ℚ → ℝ) := rfl
    rw [h2, hcast] at this
    exact absurd this.symm (ne_of_gt hpos)
  have hv : N *ᵥ (fun v => w (kE v)) = 0 := by
    funext u
    have hu : rE u ∈ R := Finset.orderEmbOfFin_mem R hR u
    have := h (rE u) hu
    rw [Matrix.mulVec, dotProduct]
    simp only [N, Matrix.of_apply, Pi.zero_apply]
    rw [← this]
    have himg : ∀ x, x ∈ K ↔ x ∈ univ.image kE := by
      intro x
      simp only [mem_image, mem_univ, true_and]
      constructor
      · intro hx
        have : x ∈ Set.range kE := by rw [Finset.range_orderEmbOfFin]; exact hx
        exact this
      · rintro ⟨v, rfl⟩; exact Finset.orderEmbOfFin_mem K rfl v
    have e1 : ∑ i, Mq p (rE u) (kE i) * w (kE i) =
        ∑ c ∈ univ.image kE, Mq p (rE u) c * w c :=
      (Finset.sum_image (f := fun c => Mq p (rE u) c * w c) (g := kE)
        (fun a _ b _ h => kE.injective h)).symm
    have e2 : ∑ c ∈ univ.image kE, Mq p (rE u) c * w c = ∑ c, Mq p (rE u) c * w c :=
      Finset.sum_subset (Finset.subset_univ _) (fun c _ hc => by
        rw [hw c (fun hcK => hc ((himg c).mp hcK)), mul_zero])
    exact e1.trans e2
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hv
  funext c
  by_cases hc : c ∈ K
  · have : c ∈ Set.range kE := by rw [Finset.range_orderEmbOfFin]; exact hc
    obtain ⟨v, rfl⟩ := this
    exact congrFun h0 v
  · exact hw c hc

end SkewRestorationClock.Domino
