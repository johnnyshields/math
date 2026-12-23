-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterMixed/MixedEHallNu.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterMixed/MixedEHallNu.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterMixed/MixedEHallNu.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterMixed.MixedEHall
import SkewRibbonPeriod.Main.FilterWindows.HorizonCap

/-!
# The Hall cap-high equations at the diagonal value `ν`, at the horizon `k g`

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `eq:cap-high`: `D(z) = w_c (1 - T_R - T_L)`) and section "Type and clock
compatibility" (`prop:clocks`: "the mixed relation is its original Hall high equation").

The scaling `h_k ↦ ν⁻¹ h_k` carries the Hall reading to the `ν`-reading `readNu`
(`nuScaleK_readH`), so `cap_high_hall` becomes `cap_high_nu_hall`: the solutions of the return
systems against the unweighted readings of the scaled base coframes satisfy
`[z^s](R⁰_ν L⁰_ν) = [z^s](R⁰_ν x_R + L⁰_ν y_L)`.  `cap_high_nu_at_hall` is the statement for a
source `S` with the Hall zero `δ_{k g} s_S = 0` at the horizon `k g`.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing Finset HahnSeries

/-- **The scaling carries the Hall reading to the `ν`-reading.** -/
theorem nuScaleK_readH (R : Polynomial LamK) (k : ℤ) :
    nuScaleK (readH R k) = tinv * readNu (R.map nuScaleK) k := by
  unfold readH readNu readGen
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_mul, nuScaleK_iota, nuScale_hh_eq, Polynomial.coeff_map]
  ring

variable {n : ℕ} (I C : Fin n → ℤ) (N : ℤ)

/-- **The Hall cap-high equations at the diagonal value `ν`** (`eq:cap-high`). -/
theorem cap_high_nu_hall (hκ : (jtMatrix I C).det ≠ 0) (hC : ∀ j, 0 ≤ C j)
    (hI : ∀ i, I i ≤ N) (a m : ℤ) (ham : a ≤ m + 1) (hm0 : 0 ≤ m) (hm2 : m < 2 * a)
    (hcardR : Fintype.card {i // I i ≤ m} = Fintype.card {j // C j ≤ m})
    (hcardL : Fintype.card {i // N - m ≤ I i} = Fintype.card {j // N - m ≤ C j})
    (hcardR' : Fintype.card {i // I i ≤ a - 1} = Fintype.card {j // C j ≤ a - 1})
    (hcardL' : Fintype.card {i // N - (a - 1) ≤ I i} = Fintype.card {j // N - (a - 1) ≤ C j})
    (h0 : readH (srcR I C * srcL I C N) m = 0) :
    ∃ ξ η : Fin n → HahnSeries ℤ LamK,
      (∀ j, (C j ≤ m ∧ ¬ C j < a) →
        ∑ i ∈ univ.filter (fun i => I i ≤ m ∧ ¬ I i < a), hnu (I i - C j) * ξ i =
          readNu ((leftBase I C N a).map nuScaleK) (m - C j)) ∧
      (∀ i, (N - m ≤ I i ∧ ¬ N - a < I i) →
        ∑ j ∈ univ.filter (fun j => N - m ≤ C j ∧ ¬ N - a < C j), hnu (I i - C j) * η j =
          readNu ((rightBase I C a).map nuScaleK) (m - (N - I i))) ∧
      ∀ s : ℕ, (s : ℤ) ≤ m - a →
        ((rightBase I C a).map nuScaleK * (leftBase I C N a).map nuScaleK).coeff s =
          ((rightBase I C a).map nuScaleK * capXNu I ξ a m).coeff s +
            ((leftBase I C N a).map nuScaleK * capYNu C N η a m).coeff s := by
  obtain ⟨ξ, η, hξ, hη, hs⟩ := cap_high_hall I C N hκ hC hI a m ham hm0 hm2 hcardR hcardL hcardR'
    hcardL' h0
  refine ⟨fun i => nuScaleK (ξ i), fun j => nuScaleK (η j), ?_, ?_, ?_⟩
  · intro j hj
    have h1 := congrArg nuScaleK (hξ j hj)
    rw [map_sum, nuScaleK_readH] at h1
    simp only [map_mul, nuScaleK_iota, nuScale_hh_eq] at h1
    apply mul_left_cancel₀ tinv_ne_zero
    rw [← h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro i hi
    have h1 := congrArg nuScaleK (hη i hi)
    rw [map_sum, nuScaleK_readH] at h1
    simp only [map_mul, nuScaleK_iota, nuScale_hh_eq] at h1
    apply mul_left_cancel₀ tinv_ne_zero
    rw [← h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · intro s hsm
    have h1 := congrArg nuScaleK (hs s hsm)
    rw [← map_capX, ← map_capY, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_mul,
      Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_map, ← map_add]
    exact h1

/-- **`O_H = 0` as a vanishing slot reading.** -/
theorem readH_hall_zero {n : ℕ} (ξ ζ : Fin (n + 1) → ℤ) (hξ : StrictAnti ξ)
    (hζ : StrictAnti ζ) (hz : ζ (Fin.last n) = 0) (hne : ∀ i, ζ i < ξ i) {q : ℕ} (hq : 0 < q)
    (hN0 : 0 < ξ 0) (hm : 0 ≤ ξ 0 - q)
    (hW : hallDer q (jtMatrix ξ ζ).det = 0)
    (hκ : (jtMatrix (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc)).det ≠ 0) :
    readH (srcR (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc) *
      srcL (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc) (ξ 0)) (ξ 0 - q) = 0 := by
  rw [readH_eq_sum _ hm ((ξ 0 - q).toNat + 1) (by omega)]
  exact SkewRibbonPeriod.hall_read_eq_zero ξ ζ hξ hζ hz hne hq hN0 hW hκ _ (by omega)

/-- **The Hall cap-high equations of a Hall zero at the diagonal value `ν`**, for the beta lists of
a source. -/
theorem cap_high_nu_of_hall {n : ℕ} (ξ ζ : Fin (n + 1) → ℤ) (hξ : StrictAnti ξ)
    (hζ : StrictAnti ζ) (hz : ζ (Fin.last n) = 0) (hne : ∀ i, ζ i < ξ i) {q : ℕ} (hq : 0 < q)
    (hN0 : 0 < ξ 0) (hm : 0 ≤ ξ 0 - q)
    (hW : hallDer q (jtMatrix ξ ζ).det = 0)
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
          readNu ((leftBase (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc) (ξ 0) a).map nuScaleK)
            (ξ 0 - q - (ζ ∘ Fin.castSucc) j)) ∧
      (∀ i, (ξ 0 - (ξ 0 - q) ≤ (ξ ∘ Fin.succ) i ∧ ¬ ξ 0 - a < (ξ ∘ Fin.succ) i) →
        ∑ j ∈ univ.filter (fun j => ξ 0 - (ξ 0 - q) ≤ (ζ ∘ Fin.castSucc) j ∧
              ¬ ξ 0 - a < (ζ ∘ Fin.castSucc) j),
            hnu ((ξ ∘ Fin.succ) i - (ζ ∘ Fin.castSucc) j) * y j =
          readNu ((rightBase (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc) a).map nuScaleK)
            (ξ 0 - q - (ξ 0 - (ξ ∘ Fin.succ) i))) ∧
      ∀ s : ℕ, (s : ℤ) ≤ ξ 0 - q - a →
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
  have h0 := readH_hall_zero ξ ζ hξ hζ hz hne hq hN0 hm hW hκ
  exact cap_high_nu_hall _ _ _ hκ hC hI a (ξ 0 - q) ham hm (by omega) hcardR hcardL hcardR' hcardL'
    h0

end SkewRibbonPeriod.Response

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response

/-- **The Hall cap-high equations of a Hall zero at the horizon `k g`.** -/
theorem cap_high_nu_at_hall {S : Diagram} {g L r k : ℕ} (hSc : IsConnectedSkew S)
    (hPS : HasPHeights S g r) (hspS : span S = L * g + r) (hr0 : 0 < r) (hrg : r < g)
    (hk1 : 1 ≤ k) (hkL : k < L)
    (hW : Response.hallDer (k * g) (cellProfile S).2.schur = 0) :
    ∃ xv yv : Fin (cellProfile S).1 → HahnSeries ℤ LamK,
      (∀ j, (srcCols S j ≤ (span S : ℤ) - ((k * g : ℕ) : ℤ) ∧
          ¬ srcCols S j < ((L * g : ℕ) : ℤ) - (k * g : ℕ)) →
        ∑ i ∈ Finset.univ.filter (fun i => srcRows S i ≤ (span S : ℤ) - ((k * g : ℕ) : ℤ) ∧
              ¬ srcRows S i < ((L * g : ℕ) : ℤ) - (k * g : ℕ)),
            hnu (srcRows S i - srcCols S j) * xv i =
          readNu ((leftBase (srcRows S) (srcCols S) (span S : ℤ)
            (((L * g : ℕ) : ℤ) - (k * g : ℕ))).map nuScaleK)
            ((span S : ℤ) - ((k * g : ℕ) : ℤ) - srcCols S j)) ∧
      (∀ i, ((span S : ℤ) - ((span S : ℤ) - ((k * g : ℕ) : ℤ)) ≤ srcRows S i ∧
            ¬ (span S : ℤ) - (((L * g : ℕ) : ℤ) - (k * g : ℕ)) < srcRows S i) →
        ∑ j ∈ Finset.univ.filter (fun j =>
              (span S : ℤ) - ((span S : ℤ) - ((k * g : ℕ) : ℤ)) ≤ srcCols S j ∧
              ¬ (span S : ℤ) - (((L * g : ℕ) : ℤ) - (k * g : ℕ)) < srcCols S j),
            hnu (srcRows S i - srcCols S j) * yv j =
          readNu ((rightBase (srcRows S) (srcCols S)
            (((L * g : ℕ) : ℤ) - (k * g : ℕ))).map nuScaleK)
            ((span S : ℤ) - ((k * g : ℕ) : ℤ) - ((span S : ℤ) - srcRows S i))) ∧
      ∀ s : ℕ, (s : ℤ) ≤ (span S : ℤ) - ((k * g : ℕ) : ℤ) - (((L * g : ℕ) : ℤ) - (k * g : ℕ)) →
        ((rightBase (srcRows S) (srcCols S)
                (((L * g : ℕ) : ℤ) - (k * g : ℕ))).map nuScaleK *
              (leftBase (srcRows S) (srcCols S) (span S : ℤ)
                (((L * g : ℕ) : ℤ) - (k * g : ℕ))).map nuScaleK).coeff s =
          ((rightBase (srcRows S) (srcCols S)
                (((L * g : ℕ) : ℤ) - (k * g : ℕ))).map nuScaleK *
              capXNu (srcRows S) xv (((L * g : ℕ) : ℤ) - (k * g : ℕ))
                ((span S : ℤ) - ((k * g : ℕ) : ℤ))).coeff s +
            ((leftBase (srcRows S) (srcCols S) (span S : ℤ)
                (((L * g : ℕ) : ℤ) - (k * g : ℕ))).map nuScaleK *
              capYNu (srcCols S) (span S : ℤ) yv (((L * g : ℕ) : ℤ) - (k * g : ℕ))
                ((span S : ℤ) - ((k * g : ℕ) : ℤ))).coeff s := by
  obtain ⟨c1, c2, c3, c4⟩ := horizon_cards hSc hPS hspS hr0 hrg hk1 hkL
  have hg : 0 < g := by omega
  have hNz : (span S : ℤ) = (L : ℤ) * g + r := by exact_mod_cast hspS
  have hxi := span_eq_xi_zero hSc
  have hqz : ((k * g : ℕ) : ℤ) = (k : ℤ) * g := by push_cast; ring
  have hLz : ((L * g : ℕ) : ℤ) = (L : ℤ) * g := by push_cast; ring
  have hB2 : (k : ℤ) + 1 ≤ L := by exact_mod_cast hkL
  have hBg : (g : ℤ) ≤ (k : ℤ) * g := by
    have : (1 : ℤ) ≤ k := by exact_mod_cast hk1
    nlinarith
  have hLg : (k : ℤ) * g + g ≤ (L : ℤ) * g := by nlinarith
  have hrg' : (r : ℤ) < g := by exact_mod_cast hrg
  have hr0' : (0 : ℤ) < r := by exact_mod_cast hr0
  have hpos : 0 < (cellProfile S).2.xi 0 := (cellProfile S).2.xi_pos 0
  have hqpos : 0 < k * g := Nat.mul_pos (by omega) hg
  have hqm : (0 : ℤ) ≤ (cellProfile S).2.xi 0 - ((k * g : ℕ) : ℤ) := by omega
  have e1 : (cellProfile S).2.xi 0 - ((cellProfile S).2.xi 0 - ((k * g : ℕ) : ℤ)) =
      ((k * g : ℕ) : ℤ) := by ring
  have e2 : ((L * g : ℕ) : ℤ) - (k * g : ℕ) - 1 =
      (span S : ℤ) - ((k * g : ℕ) : ℤ) - r - 1 := by omega
  have e3 : (cellProfile S).2.xi 0 - (((L * g : ℕ) : ℤ) - (k * g : ℕ) - 1) =
      ((k * g : ℕ) : ℤ) + r + 1 := by omega
  obtain ⟨xv, yv, h1, h2, h3⟩ := cap_high_nu_of_hall (cellProfile S).2.xi
    (cellProfile S).2.zeta (cellProfile S).2.xi_strictAnti (cellProfile S).2.zeta_strictAnti
    (cellProfile S).2.zeta_last
    (fun i => by have := (cellProfile S).2.r_pos i; have := (cellProfile S).2.xi_sub_zeta i; omega)
    (q := k * g) hqpos hpos hqm hW (srcDet_ne_zero hSc)
    (((L * g : ℕ) : ℤ) - (k * g : ℕ)) (by omega) (by omega)
    (by rw [← hxi]; exact c1) (by rw [e1]; exact c3) (by rw [e2]; exact c2)
    (by rw [e3]; exact c4)
  rw [← hxi] at h1 h2 h3
  exact ⟨xv, yv, h1, h2, h3⟩

end SkewRibbonPeriod
