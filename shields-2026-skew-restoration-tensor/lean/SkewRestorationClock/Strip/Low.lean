/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/Low.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Strip.Pairing

/-!
# `α_L` depends on the low letters only

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`sec:windows`,
`lem:strip`): "`α_L ≠ 0` depends only on the marked inner and low letters."

"Depends only on the letters `h_1, …, h_w`" is stated as: every derivation `D` with `D h_i = 0`
for `i ≤ w` kills it.  `deriv_diagU_low`: if the closed word of a connected diagram `B` has height
`1` at `q`, the signal coefficients `U_B[k]`, `k ≤ q`, are killed (the cut at `q` makes them the
solution of the head system, which has constant coefficients `h_i`, `i ≤ q`, and constant right
side).  With `σ_0` and `ρ_{ω∘cell}` of `chi_pairing` this gives `alpha_low`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon PowerSeries

theorem derOn_mul {K : Type*} [Field K] (D : DerOn K) (a b : K) :
    D (a * b) = a * D b + b * D a := by
  have := Derivation.leibniz D a b
  simpa [smul_eq_mul] using this

theorem deriv_coeff_mul_low (D : DerOn LambdaField) {f g : LambdaField⟦X⟧} {q : ℕ}
    (hf : ∀ i ≤ q, D (coeff i f) = 0) (hg : ∀ i ≤ q, D (coeff i g) = 0) :
    ∀ i ≤ q, D (coeff i (f * g)) = 0 := by
  intro i hi
  rw [coeff_mul, map_sum]
  refine Finset.sum_eq_zero fun x hx => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [derOn_mul, hf x.1 (by omega), hg x.2 (by omega)]
  simp

/-- **The head signal is killed by derivations vanishing on the low letters.** -/
theorem deriv_diagU_low {B : Diagram} (hB : IsConnectedSkew B) {q : ℕ} (hq : q < span B)
    (hh : heightB B q = 1) (D : DerOn LambdaField) (hD : ∀ i ≤ q, D (coeff i jtSeries) = 0) :
    ∀ k ≤ q, D (coeff k (diagU B)) = 0 := by
  set P := (cellProfile B).2 with hP
  have hspan : Prof.span P = span B := span_cellProfile hB
  have hL := Prof.isPaddedInverse_properPaddedInverse P
  have hS := isStripSignal_smul_unitU hL (Prof.properPadded_zero_notMem P)
    (a := (1 : LambdaField)) one_ne_zero
  rw [map_one, one_mul] at hS
  have hcut := (cut_iff_heightB P (p := q) (by omega)).mpr
    (by rw [heightB_cellProfile hB (by omega)]; exact hh)
  have key := strip_unique_below (u := serD D (diagU B)) (v := 0) hL (q := q) hcut
    (by
      rw [coeff_serD, coeff_zero_diagU B, derOn_map_one D]; simp)
    (fun k hkq hk0 hknot => by
      rw [coeff_serD]
      have := hS.supp k hk0 hknot
      simp only [diagU] at this ⊢
      rw [this, map_zero])
    (fun k _ _ _ => by simp)
    (fun i hi hiq => by
      have h1 : coeff i (serD D (jtSeries * diagU B)) = 0 := by
        rw [coeff_serD]
        have := hS.vanish i hi
        simp only [diagU] at this ⊢
        rw [this, map_zero]
      rw [serD_mul, map_add] at h1
      have h2 : coeff i (serD D jtSeries * diagU B) = 0 := by
        rw [coeff_mul]
        refine Finset.sum_eq_zero fun x hx => ?_
        have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        rw [coeff_serD, hD x.1 (by omega), zero_mul]
      rw [h2, zero_add] at h1
      exact h1)
    (fun i hi hiq => by simp)
  intro k hk
  have := key ⟨k, by omega⟩ (by simpa using hk)
  rw [coeff_serD] at this
  simpa using this

/-- **The coarse signal is killed when the coarse letters are.**  Let `L_c` be a padded inverse of
the proper square of a profile `P` over the series `H_c` (the coarse letters).  If `D` kills the
coefficients of `H_c` through the span, it kills those of `U = 1 - L_c H_c`. -/
theorem deriv_unitU_coarse {n : ℕ} (P : Profile n) {Hc : LambdaField⟦X⟧}
    {Lc : Matrix (Fin (Prof.span P + 1)) (Fin (Prof.span P + 1)) LambdaField}
    (hLc : IsPaddedInverse (mulMat (Prof.span P) Hc) Lc (Finset.univ.image (Prof.properCol P))
      (Finset.univ.image (Prof.properRow P)))
    (D : DerOn LambdaField) (hD : ∀ i ≤ Prof.span P, D (coeff i Hc) = 0) :
    ∀ k ≤ Prof.span P, D (coeff k (unitU (Prof.span P) Lc Hc)) = 0 := by
  have hS := isStripSignal_smul_unitU hLc (Prof.properPadded_zero_notMem P)
    (a := (1 : LambdaField)) one_ne_zero
  rw [map_one, one_mul] at hS
  have hcut : ((Finset.univ.image (Prof.properRow P)).filter fun i : Fin (Prof.span P + 1) =>
        (i : ℕ) ≤ Prof.span P).card =
      ((Finset.univ.image (Prof.properCol P)).filter fun i : Fin (Prof.span P + 1) =>
        (i : ℕ) ≤ Prof.span P).card := by
    rw [Finset.filter_true_of_mem (fun i _ => by have := i.2; omega),
      Finset.filter_true_of_mem (fun i _ => by have := i.2; omega),
      Finset.card_image_of_injective _ (Prof.properRow_injective P),
      Finset.card_image_of_injective _ (Prof.properCol_injective P)]
  have h0 : coeff 0 (unitU (Prof.span P) Lc Hc) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply]
    exact constantCoeff_unitU _ _ (hLc.row_eq_zero 0 (Prof.properPadded_zero_notMem P))
  have key := strip_unique_below (u := serD D (unitU (Prof.span P) Lc Hc)) (v := 0) hLc
    (q := Prof.span P) hcut
    (by rw [coeff_serD, h0, derOn_map_one D]; simp)
    (fun k hkq hk0 hknot => by
      rw [coeff_serD, hS.supp k hk0 hknot, map_zero])
    (fun k _ _ _ => by simp)
    (fun i hi hiq => by
      have h1 : coeff i (serD D (Hc * unitU (Prof.span P) Lc Hc)) = 0 := by
        rw [coeff_serD, hS.vanish i hi, map_zero]
      rw [serD_mul, map_add] at h1
      have h2 : coeff i (serD D Hc * unitU (Prof.span P) Lc Hc) = 0 := by
        rw [coeff_mul]
        refine Finset.sum_eq_zero fun x hx => ?_
        have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        rw [coeff_serD, hD x.1 (by omega), zero_mul]
      rw [h2, zero_add] at h1
      exact h1)
    (fun i hi hiq => by simp)
  intro k hk
  have := key ⟨k, by omega⟩ (by simpa using hk)
  rw [coeff_serD] at this
  simpa using this

theorem heightB_zero (B : Diagram) : heightB B 0 = 1 := by
  unfold heightB wordHeight
  simp [wordY_zero, wordX_zero]

variable {ω : MarkedInner} {s t p : ℕ} {R : Diagram} {N : ℕ} {c : LambdaField⟦X⟧}

/-- **`σ_0` is killed.** -/
theorem deriv_sigma0 (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t)
    (hR : IsConnectedSkew R) (hspR : span R = N) (hN : 1 ≤ N) (D : DerOn LambdaField)
    (hD : ∀ i ≤ ω.width, D (coeff i jtSeries) = 0) :
    D (coeff s (diagSignal (ω.compose R) (xPortLabel ω.case))) = 0 := by
  have hC' := hω.isConnectedSkew_compose hR
  have hsR := span_compose_nat hω hp hR
  rw [hspR] at hsR
  obtain ⟨⟨hs0, hs1, ht0, ht1⟩, -, -, hmix, hw0, hwp⟩ := MarkedInner.HasPhases.facts hω hph
  have hsw : s ≤ ω.width := by
    have : (s : ℤ) ≤ ω.width := hs1
    omega
  have hp0 : 0 < p := by omega
  have hh : heightB (ω.compose R) (0 * p + ω.width) = 1 := by
    rw [heightB_compose_head hω hp hf hR (by omega), heightB_zero]
  have hU := deriv_diagU_low hC' (q := ω.width) (by have := Nat.mul_pos hN hp0; omega)
    (by simpa using hh) D hD
  cases hxl : xPortLabel ω.case
  · simp only [diagSignal]
    exact deriv_coeff_mul_low D hD hU s hsw
  · simp only [diagSignal]
    exact hU s hsw


variable {A : Diagram}

/-- **`ρ_S` is killed.**  The half-turn of `S = A ∘_ω E` is `ω* ∘ A*`, whose head has height `1`. -/
theorem deriv_rho (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hA : IsConnectedSkew A)
    (D : DerOn LambdaField) (hD : ∀ i ≤ ω.width, D (coeff i jtSeries) = 0) :
    D (rhoRefl ω s (ω.compose A)) = 0 := by
  have hp0 : 0 < p := by omega
  have hC := hω.isConnectedSkew_compose hA
  have hsA := span_compose_nat hω hp hA
  have hAr : IsConnectedSkew (rotate A) := isConnectedSkew_rotate hA
  have hωr : ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  have hpr : ω.rotate.period = p := by rw [MarkedInner.period_rotate]; exact hp
  have hspr : span (rotate A) = span A := span_rotate
  have hM : 1 ≤ span A := Words.span_pos hA
  have hh : heightB (rotate (ω.compose A)) (0 * p + ω.rotate.width) = 1 := by
    rw [← MarkedInner.rotate_compose hA.2.1 ω, heightB_compose_head hωr hpr hf hAr (by omega),
      heightB_zero]
  rw [MarkedInner.width_rotate] at hh
  have hrot : IsConnectedSkew (rotate (ω.compose A)) := isConnectedSkew_rotate hC
  have hU := deriv_diagU_low hrot (q := ω.width)
    (by rw [span_rotate, hsA]; have := Nat.mul_pos hM hp0; omega) (by simpa using hh) D hD
  unfold rhoRefl
  split_ifs
  · exact hU _ (by omega)
  · rw [map_neg, deriv_coeff_mul_low D hD hU _ (by omega), neg_zero]

/-- **`α_L` depends on the low letters only**: every derivation vanishing on `h_1, …, h_w` kills
`α_L = χ_{ω∘cell} / c_1`. -/
theorem alpha_low (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t)
    (hR : IsConnectedSkew R) (hspR : span R = N) (hN : 1 < N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0)
    (hHc : ∀ i, coeff i c = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)))
    (D : DerOn LambdaField) (hD : ∀ i ≤ ω.width, D (coeff i jtSeries) = 0) :
    D (coeff (p + ω.width) (jtSeries * diagU (ω.compose cell1)) / coeff 1 c) = 0 := by
  rw [chiRatio_eq hω hp hf hph hR hspR hN hRrow hσ hHc, derOn_mul,
    deriv_sigma0 hω hp hf hph hR hspR (by omega) D hD,
    deriv_rho hω hp hf cell1_connected D hD]
  simp

end SkewRestorationClock.Strip
