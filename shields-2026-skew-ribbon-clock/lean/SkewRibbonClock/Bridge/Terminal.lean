/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonClock.Bridge.BoundaryProduct
import SkewRibbonClock.Bridge.Independence

/-!
# Terminal sums and the reflected quotient

Formalizes `shields-2026-skew-ribbon-clock.tex`, sections `sec:boundary` and
`sec:generic-orders` (the terminal sums after `eq:recurrence` and the reflected comparison
in `prop:generic-orders`).

In the coordinates of `F`, `boundary_product` gives the terminal equation for the mate and
identifies `1 + X + Y + XY` with the quotient for `F*` through degree `N`.  To compare the
support of `U_H / U_F` with that of `U_{F*} / U_{H*}`, recover the coordinates of `H*` from
its boundary solution and substitute them into the latter quotient.  The substitution gives
the former quotient coefficient by coefficient.  Applying the same argument to the reflected,
swapped pair gives the reverse implication for nonvanishing.
-/

namespace SkewRibbonClock

open SkewRibbonAYB SkewRibbonCoarsenings Finset MvPolynomial

variable {N : ℕ} {F H : Finset ℕ}

private theorem ribbon_rev_eq (hN : 0 < N) (hF : IsCutSet N F) :
    ribbon N (revCuts N F) = ribbon N F :=
  (schur_eq_iff_G_eq hN (revCuts_isCutSet hF) hF).mpr (G_revCuts N F hF)

private theorem cancel_coeffs {B P Q : PowerSeries VRing}
    (hB : PowerSeries.constantCoeff B = 1)
    (h : ∀ i ≤ N, PowerSeries.coeff i (B * P) = PowerSeries.coeff i (B * Q)) :
    ∀ i ≤ N, PowerSeries.coeff i P = PowerSeries.coeff i Q := by
  have hc := coeff_eq_zero_of_mul_eq_zero (N := N) (D := P - Q) hB fun i hi => by
    rw [mul_sub, map_sub, h i hi, sub_self]
  intro i hi
  exact sub_eq_zero.mp (by rw [← map_sub]; exact hc i hi)

/-- The mate satisfies the terminal equation in the coordinates of `F`.  The product identity
holds in these coordinates through degree `N`, not only at the proper indices. -/
theorem terminal_boundary_product (hN : 0 < N) (hF : IsCutSet N F) (hH : IsCutSet N H)
    (heq : ribbon N F = ribbon N H) :
    PowerSeries.coeff N (Hser N F * (Aser F * (1 + Zser F H))) = 0 ∧
      ∀ i ≤ N, PowerSeries.coeff i (1 + Zser F (revCuts N F)) =
        PowerSeries.coeff i ((1 + Zser F H) * (1 + Zser F (revCuts N H))) := by
  let h := fun i => PowerSeries.coeff i (Hser N F)
  have hmk : PowerSeries.mk h = Hser N F := by ext i; rw [PowerSeries.coeff_mk]
  have hu : IsUnit (h 0) := by
    simp [h, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_Hser]
  have hA : IsBoundary N (Hser N F) F (Aser F) := by
    have hz : Zser F F = 0 := by ext i; simp [Zser, zp_self]
    simpa [hz] using isBoundary_A_mul (F := F) F hF
  have hp := boundary_product hN hF hH heq h hu (UF := Aser F)
    (UF' := Aser F * (1 + Zser F (revCuts N F))) (UG := Aser F * (1 + Zser F H))
    (UG' := Aser F * (1 + Zser F (revCuts N H)))
  rw [hmk] at hp
  obtain ⟨hχ, hprod⟩ := hp hA (isBoundary_A_mul _ (revCuts_isCutSet hF))
    (isBoundary_A_mul _ hH) (isBoundary_A_mul _ (revCuts_isCutSet hH))
  constructor
  · rw [← hχ, Hser_mul_Aser, Vser, PowerSeries.coeff_mk]
    simp [serV, hN.ne']
  · refine cancel_coeffs (B := Aser F * Aser F) (by simp [constantCoeff_Aser]) ?_
    intro i hi
    rw [mul_assoc (Aser F) (Aser F), hprod i hi, mul_mul_mul_comm]

/-- The coefficient identity `W = X + Y + XY`, including the terminal coefficient. -/
theorem zp_product_through (hN : 0 < N) (hF : IsCutSet N F) (hH : IsCutSet N H)
    (heq : ribbon N F = ribbon N H) {k : ℕ} (hk : k ≤ N) :
    zp F (revCuts N F) k = zp F H k + zp F (revCuts N H) k +
      ∑ j ∈ Ioo 0 k, zp F H j * zp F (revCuts N H) (k - j) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp [zp_zero]
  have e := (terminal_boundary_product hN hF hH heq).2 k hk
  unfold Zser at e
  rwa [coeff_one_add_mul_one_add _ _ (zp_zero F H) (zp_zero F (revCuts N H)) hk0,
    map_add, PowerSeries.coeff_one, ite_eq_right hk0.ne', PowerSeries.coeff_mk, zero_add] at e

/-! ## The two terminal sums -/

/-- At degree `N` both the cut sum and the proper noncut sum give the coefficient of `Z`. -/
def TerminalSums (N : ℕ) (F : Finset ℕ) (z : ℕ → VRing) : Prop :=
  z N = ∑ j ∈ F, X j * z (N - j) ∧
  z N = ∑ j ∈ Ioo 0 N \ F, X j * z (N - j)

private theorem sum_of_terminal_zero {S : Finset ℕ} (hN : 0 < N) (hS : IsCutSet N S)
    {z : ℕ → VRing} (hz : z 0 = 0)
    (ht : PowerSeries.coeff N (Aser S * (1 + PowerSeries.mk z)) = 0) :
    z N = ∑ j ∈ S, X j * z (N - j) := by
  have hNS : N ∉ S := fun h => lt_irrefl _ (mem_Ioo.mp (hS h)).2
  have hs : ∑ j ∈ Ioo 0 N, serA S j * z (N - j) = -(∑ j ∈ S, X j * z (N - j)) := by
    have hf : (Ioo 0 N).filter (· ∈ S) = S := by
      ext j
      exact mem_filter.trans ⟨And.right, fun hj => ⟨hS hj, hj⟩⟩
    conv_rhs => rw [← sum_neg_distrib, ← hf, sum_filter]
    refine sum_congr rfl fun j hj => ?_
    simp [serA, (mem_Ioo.mp hj).1.ne', ite_mul]
  rw [Aser, coeff_mk_mul_one_add _ _ hz hN, hs] at ht
  apply sub_eq_zero.mp
  simpa [serA, hN.ne', hNS, sub_eq_add_neg] using ht

/-- Both terminal sums hold for the quotient against any Schur-equal mate. -/
theorem zp_terminal_sums (hN : 0 < N) (hF : IsCutSet N F) (hH : IsCutSet N H)
    (heq : ribbon N F = ribbon N H) : TerminalSums N F (zp F H) := by
  have hNH : N ∉ H := fun h => lt_irrefl _ (mem_Ioo.mp (hH h)).2
  refine ⟨sum_of_terminal_zero hN hF (zp_zero F H) (coeff_A_noncut F H hN hNH), ?_⟩
  have hV : Vser N F = Aser (Ioo 0 N \ F) := by
    ext j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [Vser, Aser, serV, serA]
    · simp [Vser, Aser, serV, serA, hj]
  have ht := (terminal_boundary_product hN hF hH heq).1
  rw [← mul_assoc, Hser_mul_Aser, hV] at ht
  exact sum_of_terminal_zero hN (fun _ hj => (mem_sdiff.mp hj).1) (zp_zero F H) ht

/-- The two terminal sums for `X`, `Y` and `X + Y + XY`, respectively. -/
theorem terminal_sums (hN : 0 < N) (hF : IsCutSet N F) (hH : IsCutSet N H)
    (heq : ribbon N F = ribbon N H) :
    TerminalSums N F (zp F H) ∧ TerminalSums N F (zp F (revCuts N H)) ∧
    TerminalSums N F (fun k => zp F H k + zp F (revCuts N H) k +
      ∑ j ∈ Ioo 0 k, zp F H j * zp F (revCuts N H) (k - j)) := by
  refine ⟨zp_terminal_sums hN hF hH heq,
    zp_terminal_sums hN hF (revCuts_isCutSet hH) (heq.trans (ribbon_rev_eq hN hH).symm), ?_⟩
  have hp := zp_terminal_sums hN hF (revCuts_isCutSet hF) (ribbon_rev_eq hN hF).symm
  dsimp only [TerminalSums]
  rw [← zp_product_through hN hF hH heq le_rfl]
  refine ⟨hp.1.trans ?_, hp.2.trans ?_⟩ <;>
    exact sum_congr rfl fun j _ => congrArg (X j * ·)
      (zp_product_through hN hF hH heq (Nat.sub_le N j))

/-! ## Change of coordinates for the reflected comparison -/

/-- Evaluating the boundary vector in coordinates `v` gives the corresponding quotient
multiplied by its denominator, even if the input series is specified only through `N`. -/
private theorem boundary_in_coords {B C : Finset ℕ} (hC : IsCutSet N C) (v : ℕ → VRing)
    {η U : PowerSeries VRing} (hη : PowerSeries.constantCoeff η = 1) (hU : IsBoundary N η C U)
    (hv : ∀ i ≤ N, PowerSeries.coeff i η = PowerSeries.coeff i (coordH N B v)) :
    ∀ i ≤ N, PowerSeries.coeff i U =
      PowerSeries.coeff i (coordU B v * (1 + PowerSeries.map (evV v) (Zser B C))) := by
  let L := CutList.ofFinset N C hC
  have hL : cutSetOf L = C := cutSetOf_ofFinset hC
  have hm := ((Rvec_isBoundary hgen hgen_zero L).map (evH N B)).map (evV v)
  rw [map_evH_mk_hgen, hL] at hm
  have hb : IsBoundary N η C (PowerSeries.map (evV v)
      (PowerSeries.map (evH N B) (ser (Rvec hgen L)))) := by
    refine ⟨hm.zero, hm.proper, fun k hk => ?_⟩
    have hkN := (mem_Ioo.mp (hC hk)).2
    rw [coeff_mul_congr k (fun j hj => hv j (hj.trans hkN.le)) (fun _ _ => rfl)]
    exact hm.cut k hk
  intro i hi
  rw [IsBoundary.coeff_eq hη hU hb i hi, PowerSeries.coeff_map, PowerSeries.coeff_map,
    ser, PowerSeries.coeff_mk, evH_Rvec L i hi, hL, ← PowerSeries.coeff_map,
    map_mul, map_add, map_one, coordU]

/-- In the coordinates recovered from the boundary pair of `H*`, the quotient for
`(H*, F*)` evaluates to the quotient for `(F, H)` through degree `N`. -/
theorem evV_reflected_zp (hN : 0 < N) (hF : IsCutSet N F) (hH : IsCutSet N H)
    (heq : ribbon N F = ribbon N H) {i : ℕ} (hi : i ≤ N) :
    evV (coords (revCuts N H) (Hser N F) (Aser F * (1 + Zser F (revCuts N H))))
      (zp (revCuts N H) (revCuts N F) i) = zp F H i := by
  let U := Aser F * (1 + Zser F (revCuts N H))
  let v := coords (revCuts N H) (Hser N F) U
  have hη := constantCoeff_Hser N F
  have hχ := (terminal_boundary_product hN hF (revCuts_isCutSet hH)
    (heq.trans (ribbon_rev_eq hN hH).symm)).1
  obtain ⟨hu, _, hv⟩ := recover hN (revCuts_isCutSet hH) hη
    (isBoundary_A_mul _ (revCuts_isCutSet hH)) hχ
  have hb := boundary_in_coords (revCuts_isCutSet hF) v hη
    (isBoundary_A_mul _ (revCuts_isCutSet hF)) hv
  have hprod := (terminal_boundary_product hN hF hH heq).2
  have hU : PowerSeries.constantCoeff U = 1 := by simp [U, constantCoeff_Aser, Zser, zp_zero]
  have hc : ∀ j ≤ N, PowerSeries.coeff j (1 + PowerSeries.map (evV v)
      (Zser (revCuts N H) (revCuts N F))) = PowerSeries.coeff j (1 + Zser F H) := by
    refine cancel_coeffs hU ?_
    intro j hj
    rw [coeff_mul_congr j (fun k hk => hu k (hk.trans hj)) (fun _ _ => rfl), ← hb j hj,
      coeff_mul_congr j (fun _ _ => rfl) (fun k hk => hprod k (hk.trans hj)),
      mul_comm (1 + Zser F H), ← mul_assoc]
  have e := hc i hi
  rw [map_add, map_add, add_right_inj, PowerSeries.coeff_map, Zser, Zser,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk] at e
  exact e

/-- Reflection and exchange preserve each supported index of the quotient, including `N`.
The two polynomials are in their respective first ribbons' coordinates. -/
theorem reflected_zp_ne_iff {N : ℕ} {F H : Finset ℕ} (hN : 0 < N) (hF : IsCutSet N F)
    (hH : IsCutSet N H) (heq : ribbon N F = ribbon N H) {i : ℕ} (hi : i ≤ N) :
    zp F H i ≠ 0 ↔ zp (revCuts N H) (revCuts N F) i ≠ 0 := by
  constructor
  · intro hx hz
    apply hx
    rw [← evV_reflected_zp hN hF hH heq hi, hz, map_zero]
  · intro hx hz
    have hr : ribbon N (revCuts N H) = ribbon N (revCuts N F) := by
      rw [ribbon_rev_eq hN hH, ribbon_rev_eq hN hF, heq]
    have e := evV_reflected_zp hN (revCuts_isCutSet hH) (revCuts_isCutSet hF) hr hi
    rw [revCuts_revCuts hF, revCuts_revCuts hH, hz, map_zero] at e
    exact hx e.symm

end SkewRibbonClock
