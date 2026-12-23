-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/CapHighNu.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/CapHighNu.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/CapHighNu.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.CapHigh
import SkewRibbonPeriod.Main.Filter.HighBridge

/-!
# The cap-high equations at the diagonal value `ν`

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `eq:cap-high`): the cap-high equations are identities in
`h_0 = ν`, the physical comparison being `ν = 1`.

`obsReadNu λ R k = ∑_{e ≤ k} (k - λ - e) h^ν_{k-e} R_e` is the clocked reading with the diagonal
value `ν`, over polynomials with coefficients in `ℚ((ν⁻¹))`-series over `LamK`.  The scaling
`h_k ↦ ν⁻¹ h_k` (`nuScaleK`) is a ring homomorphism, and `nuScaleK (obsRead λ R k) =
ν⁻¹ · obsReadNu λ (R.map nuScaleK) k` (`nuScaleK_obsRead`).

`cap_high_nu`: if the clocked reading of the scaled source product `nuProduct` vanishes at `m`, the
scaled solutions `ξ`, `η` of the return systems solve the same systems with the entries `h^ν`
against the `ν`-readings of the scaled base coframes, and
`(m - s - λ) [z^s](R⁰_ν L⁰_ν) = [z^s](R⁰_ν X_ν + L⁰_ν Y_ν)` for every `s ≤ m - a`.

**Differs from the paper's route.**  The homogeneity `f_ν(h) = ν f_1(h / ν)` is carried by the ring
map `nuScaleK`, so the `ν`-identity is the image of the physical one rather than a separate
scaling argument.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing Finset HahnSeries

/-- The clocked reading with the diagonal value `ν`:
`∑_{e ≤ k} (k - λ - e) h^ν_{k-e} R_e`. -/
noncomputable def obsReadNu (lam : ℚ) (R : Polynomial (HahnSeries ℤ LamK)) (k : ℤ) :
    HahnSeries ℤ LamK :=
  ∑ e ∈ range (k.toNat + 1),
    (((k : HahnSeries ℤ LamK) - (lam : HahnSeries ℤ LamK) - (e : HahnSeries ℤ LamK)) *
      hnu (k - e)) * R.coeff e

/-- **The scaling carries the physical reading to the `ν`-reading.** -/
theorem nuScaleK_obsRead (lam : ℚ) (R : Polynomial LamK) (k : ℤ) :
    nuScaleK (obsRead lam R k) = tinv * obsReadNu lam (R.map nuScaleK) k := by
  unfold obsRead obsReadNu
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_mul, map_mul, nuScaleK_iota, nuScale_hh_eq, Polynomial.coeff_map]
  simp only [map_sub, map_intCast, map_ratCast, map_natCast]
  ring

/-- The `ν`-reading vanishes iff the physical reading does. -/
theorem obsReadNu_eq_zero_iff (lam : ℚ) (R : Polynomial LamK) (k : ℤ) :
    obsReadNu lam (R.map nuScaleK) k = 0 ↔ obsRead lam R k = 0 := by
  constructor
  · intro h
    apply nuScaleK_injective
    rw [nuScaleK_obsRead, h, mul_zero, map_zero]
  · intro h
    have := nuScaleK_obsRead lam R k
    rw [h, map_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left tinv_ne_zero

variable {n : ℕ} (I C : Fin n → ℤ) (N : ℤ)

/-- The scaled polynomial `x_R = ∑ ξ_i z^{m - I_i}` with coefficients in `ℚ((ν⁻¹))`. -/
noncomputable def capXNu (ξ : Fin n → HahnSeries ℤ LamK) (a m : ℤ) :
    Polynomial (HahnSeries ℤ LamK) :=
  ∑ i ∈ univ.filter (fun i => I i ≤ m ∧ ¬ I i < a),
    Polynomial.C (ξ i) * Polynomial.X ^ (m - I i).toNat

/-- The scaled polynomial `y_L = ∑ η_j z^{m - N + C_j}`. -/
noncomputable def capYNu (η : Fin n → HahnSeries ℤ LamK) (a m : ℤ) :
    Polynomial (HahnSeries ℤ LamK) :=
  ∑ j ∈ univ.filter (fun j => N - m ≤ C j ∧ ¬ N - a < C j),
    Polynomial.C (η j) * Polynomial.X ^ (m - N + C j).toNat

theorem map_capX (ξ : Fin n → LamK) (a m : ℤ) :
    (capX I ξ a m).map nuScaleK = capXNu I (fun i => nuScaleK (ξ i)) a m := by
  simp [capX, capXNu, Polynomial.map_sum]

theorem map_capY (η : Fin n → LamK) (a m : ℤ) :
    (capY C N η a m).map nuScaleK = capYNu C N (fun j => nuScaleK (η j)) a m := by
  simp [capY, capYNu, Polynomial.map_sum]

/-- **The cap-high equations at the diagonal value `ν`** (`eq:cap-high`).  If the `ν`-reading of the
scaled source product vanishes at `m`, there are `ξ`, `η` over `ℚ((ν⁻¹))` solving the return
systems with the entries `h^ν` against the `ν`-readings of the scaled base coframes, and
`(m - s - λ)[z^s](R⁰_ν L⁰_ν) = [z^s](R⁰_ν x_R + L⁰_ν y_L)` for every `s ≤ m - a`. -/
theorem cap_high_nu (hκ : (jtMatrix I C).det ≠ 0) (hC : ∀ j, 0 ≤ C j)
    (hI : ∀ i, I i ≤ N) (a m : ℤ) (ham : a ≤ m + 1) (hm0 : 0 ≤ m) (hm2 : m < 2 * a)
    (hcardR : Fintype.card {i // I i ≤ m} = Fintype.card {j // C j ≤ m})
    (hcardL : Fintype.card {i // N - m ≤ I i} = Fintype.card {j // N - m ≤ C j})
    (hcardR' : Fintype.card {i // I i ≤ a - 1} = Fintype.card {j // C j ≤ a - 1})
    (hcardL' : Fintype.card {i // N - (a - 1) ≤ I i} = Fintype.card {j // N - (a - 1) ≤ C j})
    (lam : ℚ) (h0 : obsReadNu lam (nuProduct I C N) m = 0) :
    ∃ ξ η : Fin n → HahnSeries ℤ LamK,
      (∀ j, (C j ≤ m ∧ ¬ C j < a) →
        ∑ i ∈ univ.filter (fun i => I i ≤ m ∧ ¬ I i < a), hnu (I i - C j) * ξ i =
          obsReadNu lam ((leftBase I C N a).map nuScaleK) (m - C j)) ∧
      (∀ i, (N - m ≤ I i ∧ ¬ N - a < I i) →
        ∑ j ∈ univ.filter (fun j => N - m ≤ C j ∧ ¬ N - a < C j), hnu (I i - C j) * η j =
          obsReadNu lam ((rightBase I C a).map nuScaleK) (m - (N - I i))) ∧
      ∀ s : ℕ, (s : ℤ) ≤ m - a →
        (((m - s : ℤ) : HahnSeries ℤ LamK) - (lam : HahnSeries ℤ LamK)) *
            ((rightBase I C a).map nuScaleK * (leftBase I C N a).map nuScaleK).coeff s =
          ((rightBase I C a).map nuScaleK * capXNu I ξ a m).coeff s +
            ((leftBase I C N a).map nuScaleK * capYNu C N η a m).coeff s := by
  have h0' : obsRead lam (srcR I C * srcL I C N) m = 0 := by
    rw [← obsReadNu_eq_zero_iff]; exact h0
  obtain ⟨ξ, η, hξ, hη, hs⟩ := cap_high I C N hκ hC hI a m ham hm0 hm2 hcardR hcardL hcardR'
    hcardL' lam h0'
  refine ⟨fun i => nuScaleK (ξ i), fun j => nuScaleK (η j), ?_, ?_, ?_⟩
  · intro j hj
    have h1 := congrArg nuScaleK (hξ j hj)
    rw [map_sum, nuScaleK_obsRead] at h1
    simp only [map_mul, nuScaleK_iota, nuScale_hh_eq] at h1
    apply mul_left_cancel₀ tinv_ne_zero
    rw [← h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro i hi
    have h1 := congrArg nuScaleK (hη i hi)
    rw [map_sum, nuScaleK_obsRead] at h1
    simp only [map_mul, nuScaleK_iota, nuScale_hh_eq] at h1
    apply mul_left_cancel₀ tinv_ne_zero
    rw [← h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · intro s hsm
    have h1 := congrArg nuScaleK (hs s hsm)
    simp only [map_mul, map_sub, map_intCast, map_ratCast] at h1
    rw [← map_capX, ← map_capY, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_mul,
      Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_map, ← map_add]
    exact h1

/-- **The cap-high equations of a clocked zero at the diagonal value `ν`** (`eq:cap-high`,
`eq:whole-observers`).  For the beta lists `ξ`, `ζ` of a source with a clocked zero
`clockDer q λ (det JT(ξ, ζ)) = 0`, the source system `I = ξ ∘ succ`, `C = ζ ∘ castSucc`,
`N = ξ 0` satisfies the conclusion of `cap_high_nu` at the slot `m = ξ 0 - q`. -/
theorem cap_high_nu_of_clock {n : ℕ} (ξ ζ : Fin (n + 1) → ℤ) (hξ : StrictAnti ξ)
    (hζ : StrictAnti ζ) (hz : ζ (Fin.last n) = 0) (hne : ∀ i, ζ i < ξ i) {q : ℕ} (hq : 0 < q)
    (lam : ℚ) (hN0 : 0 < ξ 0) (hm : 0 ≤ ξ 0 - q)
    (hW : clockDer q lam (jtMatrix ξ ζ).det = 0)
    (hκ : (jtMatrix (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc)).det ≠ 0) (a : ℤ)
    (ham : a ≤ ξ 0 - q + 1) (hm2 : ξ 0 - q < 2 * a)
    (hcardR : Fintype.card {i // (ξ ∘ Fin.succ) i ≤ ξ 0 - q} =
      Fintype.card {j // (ζ ∘ Fin.castSucc) j ≤ ξ 0 - q})
    (hcardL : Fintype.card {i // ξ 0 - (ξ 0 - q) ≤ (ξ ∘ Fin.succ) i} =
      Fintype.card {j // ξ 0 - (ξ 0 - q) ≤ (ζ ∘ Fin.castSucc) j})
    (hcardR' : Fintype.card {i // (ξ ∘ Fin.succ) i ≤ a - 1} =
      Fintype.card {j // (ζ ∘ Fin.castSucc) j ≤ a - 1})
    (hcardL' : Fintype.card {i // ξ 0 - (a - 1) ≤ (ξ ∘ Fin.succ) i} =
      Fintype.card {j // ξ 0 - (a - 1) ≤ (ζ ∘ Fin.castSucc) j}) :
    ∃ x y : Fin n → HahnSeries ℤ LamK,
      (∀ j, ((ζ ∘ Fin.castSucc) j ≤ ξ 0 - q ∧ ¬ (ζ ∘ Fin.castSucc) j < a) →
        ∑ i ∈ univ.filter (fun i => (ξ ∘ Fin.succ) i ≤ ξ 0 - q ∧ ¬ (ξ ∘ Fin.succ) i < a),
            hnu ((ξ ∘ Fin.succ) i - (ζ ∘ Fin.castSucc) j) * x i =
          obsReadNu lam ((leftBase (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc) (ξ 0) a).map nuScaleK)
            (ξ 0 - q - (ζ ∘ Fin.castSucc) j)) ∧
      (∀ i, (ξ 0 - (ξ 0 - q) ≤ (ξ ∘ Fin.succ) i ∧ ¬ ξ 0 - a < (ξ ∘ Fin.succ) i) →
        ∑ j ∈ univ.filter (fun j => ξ 0 - (ξ 0 - q) ≤ (ζ ∘ Fin.castSucc) j ∧
              ¬ ξ 0 - a < (ζ ∘ Fin.castSucc) j),
            hnu ((ξ ∘ Fin.succ) i - (ζ ∘ Fin.castSucc) j) * y j =
          obsReadNu lam ((rightBase (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc) a).map nuScaleK)
            (ξ 0 - q - (ξ 0 - (ξ ∘ Fin.succ) i))) ∧
      ∀ s : ℕ, (s : ℤ) ≤ ξ 0 - q - a →
        (((ξ 0 - q - s : ℤ) : HahnSeries ℤ LamK) - (lam : HahnSeries ℤ LamK)) *
            ((rightBase (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc) a).map nuScaleK *
              (leftBase (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc) (ξ 0) a).map nuScaleK).coeff s =
          ((rightBase (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc) a).map nuScaleK *
              capXNu (ξ ∘ Fin.succ) x a (ξ 0 - q)).coeff s +
            ((leftBase (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc) (ξ 0) a).map nuScaleK *
              capYNu (ζ ∘ Fin.castSucc) (ξ 0) y a (ξ 0 - q)).coeff s := by
  have hC : ∀ j, 0 ≤ (ζ ∘ Fin.castSucc) j := fun j => by
    have := hζ (Fin.castSucc_lt_last j)
    simp only [Function.comp]; omega
  have hI : ∀ i, (ξ ∘ Fin.succ) i ≤ ξ 0 := fun i => by
    have := hξ (Fin.succ_pos i)
    simp only [Function.comp]; omega
  have h0 := obsRead_clock_zero ξ ζ hξ hζ hz hne hq lam hN0 hm hW hκ
  exact cap_high_nu _ _ _ hκ hC hI a (ξ 0 - q) ham hm (by omega) hcardR hcardL hcardR' hcardL' lam
    ((obsReadNu_eq_zero_iff lam _ _).mpr h0)

end SkewRibbonPeriod.Response
