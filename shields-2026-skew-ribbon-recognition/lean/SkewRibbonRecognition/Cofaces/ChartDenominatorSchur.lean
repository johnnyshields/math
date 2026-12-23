/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.FixedSystemOrd
import SkewRibbonRecognition.Cofaces.ChartBaseSystem
import SkewRibbonRecognition.Cofaces.BaseSpec
import SkewRibbonRecognition.Cofaces.ChartTransferOrd

/-!
# The chart denominator system is square and interlaced

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart`, `ph:first-response`): the system
`∑_{y ≠ t} G'_y h_{x - y} + h_{x - t} = 0` of the ordinary chart denominator has rows
`X_J \ {r + s}` and columns `Y_J \ {t}`.

* `chart_counts`: the two sets have equal size and `#{cols ≥ θ} ≤ #{rows ≥ θ}` for every `θ`.
* `base_chart_det_ne_zero`: the Jacobi-Trudi matrix of the wave-free alphabet on the decreasing
  listings of these sets has nonzero determinant.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

section Counts

variable {μ : MarkedInner} (hl : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) {s t : ℤ}
  (hph : μ.IsPhases s t)
include hl hW hca hph

/-- **The chart denominator system is square and interlaced.** -/
theorem chart_counts {n : ℤ} (hn : n ∈ betaY μ.E) :
    ((betaY μ.E).erase n).card = ((betaX μ.E).erase (μ.period + s)).card ∧
      ∀ θ, cnt ((betaY μ.E).erase n) θ ≤ cnt ((betaX μ.E).erase (μ.period + s)) θ := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, hts, hv1, hvr, hsp, -, -, -, -, -, -, -, -, -, hr, hhpos⟩ :=
    ordWords hl hW hca hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hpos : ∀ z : ℤ, 0 ≤ z → z < span μ.E → 1 ≤ hwd μ.E z := fun z h1 h2 =>
    hhpos z h1 (by omega)
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  set r := μ.period
  set v : ℤ := (μ.width : ℤ)
  set N : ℤ := (span μ.E : ℤ)
  have hX : ∀ x, x ∈ betaX μ.E ↔ 1 ≤ x ∧ x ≤ N ∧ Xw μ.E x = 1 := mem_betaX_iff_Xw hJ
  have hY : ∀ y, y ∈ betaY μ.E ↔ 0 ≤ y ∧ y < N ∧ Yw μ.E y = 1 := mem_betaY_iff_Yw hJ
  obtain ⟨-, -, -, -, hWX⟩ := ordinary_row_flag hl hW hca hph
  have hrsX : r + s ∈ betaX μ.E := hWX s (mem_ordMarkRows.2 (Or.inl rfl))
  -- the main window
  have hmain : ∀ θ, cnt ((betaY μ.E).erase 0) θ + (if θ ≤ r + s then 1 else 0) ≤
      cnt (betaX μ.E) θ ∧ (θ ≤ 0 → cnt ((betaY μ.E).erase 0) θ + 1 = cnt (betaX μ.E) θ) := by
    intro θ
    have h0Y : (0 : ℤ) ∈ betaY μ.E := (hY 0).mpr ⟨le_rfl, by omega, Yw_zero _⟩
    by_cases hθ0 : θ ≤ 0
    · have f1 : cnt (betaX μ.E) θ = (betaX μ.E).card := by
        unfold cnt; congr 1; exact Finset.filter_true_of_mem fun x hx => by
          have := (hX x).mp hx; omega
      have f2 : cnt ((betaY μ.E).erase 0) θ = (betaY μ.E).card - 1 := by
        unfold cnt
        rw [Finset.filter_true_of_mem fun x hx => by
          have := (hY x).mp (Finset.mem_of_mem_erase hx); omega]
        exact Finset.card_erase_of_mem h0Y
      have hcY : 0 < (betaY μ.E).card := Finset.card_pos.mpr ⟨0, h0Y⟩
      rw [f1, f2, ite_eq_left (by omega), card_betaX_eq_betaY]
      exact ⟨by omega, fun _ => by omega⟩
    refine ⟨?_, fun h => absurd h hθ0⟩
    by_cases hθN : N < θ
    · have : cnt ((betaY μ.E).erase 0) θ = 0 := by
        unfold cnt; rw [Finset.card_eq_zero]
        exact Finset.filter_false_of_mem fun x hx => by
          have := (hY x).mp (Finset.mem_of_mem_erase hx); omega
      rw [this, ite_eq_right (by omega)]; exact Nat.zero_le _
    have hk := tail_count hJ (r := N) (θ := θ) (by omega) (by omega) le_rfl
    have hN1 : hwd μ.E (N - 1) = 1 := by
      have := (mixed_heights hl).2.2; rwa [show μ.period + μ.width - 1 = N - 1 by omega] at this
    rw [hN1] at hk
    have e1 : (betaX μ.E).filter (fun x => θ ≤ x) =
        insert N (((betaX μ.E).filter (· < N)).filter (fun x => θ ≤ x)) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        have := (hX x).mp h1
        rcases (show x = N ∨ x < N by omega) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨⟨h1, h⟩, h2⟩
      · rintro (rfl | ⟨⟨h1, -⟩, h2⟩)
        · exact ⟨(hX N).mpr ⟨by omega, le_rfl, Xw_span (by omega)⟩, by omega⟩
        · exact ⟨h1, h2⟩
    have e2 : ((betaY μ.E).erase 0).filter (fun x => θ ≤ x) =
        ((betaY μ.E).filter (· < N)).filter (fun x => θ ≤ x) := by
      ext x; simp only [Finset.mem_erase, Finset.mem_filter]
      constructor
      · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨⟨h1, ((hY x).mp h1).2.1⟩, h2⟩
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨⟨by omega, h1⟩, h2⟩
    have hNn : N ∉ ((betaX μ.E).filter (· < N)).filter (fun x => θ ≤ x) := by
      simp only [Finset.mem_filter]; omega
    unfold cnt
    rw [e1, e2, Finset.card_insert_of_notMem hNn]
    have := hpos (θ - 1) (by omega) (by omega)
    split_ifs <;> omega
  have hrows : ∀ θ, cnt ((betaX μ.E).erase (r + s)) θ + (if θ ≤ r + s then 1 else 0) =
      cnt (betaX μ.E) θ := fun θ => by
    unfold cnt
    by_cases hθ : θ ≤ r + s
    · have h3 := Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hrsX, hθ⟩)
      rw [if_pos hθ, Finset.filter_erase]
      exact h3
    · rw [if_neg hθ, Finset.filter_erase,
        Finset.erase_eq_of_notMem (fun h => hθ (Finset.mem_filter.1 h).2)]
      rfl
  -- the normalizing column `n` against the column `0`
  have hn0 : ∀ θ, cnt ((betaY μ.E).erase n) θ ≤ cnt ((betaY μ.E).erase 0) θ ∧
      (θ ≤ 0 → cnt ((betaY μ.E).erase n) θ = cnt ((betaY μ.E).erase 0) θ) := by
    intro θ
    have h0Y : (0 : ℤ) ∈ betaY μ.E := (hY 0).mpr ⟨le_rfl, by omega, Yw_zero _⟩
    have hn0' := ((hY n).mp hn).1
    have e1 := card_filter_erase (betaY μ.E) hn θ
    have e0 := card_filter_erase (betaY μ.E) h0Y θ
    unfold cnt
    constructor
    · split_ifs at e1 e0 <;> omega
    · intro hθ; rw [ite_eq_left (by omega)] at e1 e0; omega
  refine ⟨?_, fun θ => ?_⟩
  · have hcard : ∀ S : Finset ℤ, (∀ x ∈ S, 0 ≤ x) → cnt S 0 = S.card := fun S hS => by
      unfold cnt; congr 1; exact Finset.filter_true_of_mem hS
    have hR : ∀ x ∈ (betaX μ.E).erase (r + s), 0 ≤ x := fun x hx => by
      have := (hX x).mp (Finset.mem_of_mem_erase hx); omega
    have hC : ∀ x ∈ (betaY μ.E).erase n, 0 ≤ x := fun x hx => by
      have := (hY x).mp (Finset.mem_of_mem_erase hx); omega
    rw [← hcard _ hR, ← hcard _ hC]
    have h1 := hrows 0
    rw [if_pos (by omega)] at h1
    have := (hmain 0).2 le_rfl
    have := (hn0 0).2 le_rfl
    omega
  · have h1 := hrows θ
    have := (hmain θ).1
    have := (hn0 θ).1
    omega

end Counts

section Det

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℤ}
  (hph : L.μ.IsPhases s t)
include hc hW hph

/-- **The chart denominator system is invertible.**  For the decreasing listings `ξ` of
`X_J \ {r + s}` and `ζ` of `Y_J \ {t}`, the Jacobi-Trudi matrix of the wave-free alphabet is
invertible. -/
theorem base_chart_det_ne_zero {k : ℕ} (hR : ((betaX L.μ.E).erase (L.μ.period + s)).card = k)
    (hC : ((betaY L.μ.E).erase t).card = k) :
    (jtK (landingBaseAlphabet L s.toNat t.toNat)
      (decEnum ((betaX L.μ.E).erase (L.μ.period + s)) hR)
      (decEnum ((betaY L.μ.E).erase t) hC)).det ≠ 0 := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hl hW hc hph
  have htY : t ∈ betaY L.μ.E := (mem_betaY_iff_Yw hJ t).2 ⟨ht0, by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hYt, -⟩ := ordWords hl hW hc hph
    omega, by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hYt, -⟩ := ordWords hl hW hc hph
    exact hYt⟩
  obtain ⟨-, hcount⟩ := chart_counts hl hW hc hph htY
  have hle : ∀ i, decEnum ((betaY L.μ.E).erase t) hC i ≤
      decEnum ((betaX L.μ.E).erase (L.μ.period + s)) hR i :=
    decEnum_le_of_count hR hC hcount
  obtain ⟨R, _, f, φ, hRl, hf, hfR, hφ⟩ := base_spec (L := L) hc hW hph
  have hfR' : landingBaseAlphabet L s.toNat t.toNat = fun n => f (hRl n) := (funext hfR).symm
  rw [hfR']
  have hξ := decEnum_strictAnti ((betaX L.μ.E).erase (L.μ.period + s)) hR
  have hζ := decEnum_strictAnti ((betaY L.μ.E).erase t) hC
  have hbX : ∀ i, decEnum ((betaX L.μ.E).erase (L.μ.period + s)) hR i ≤ span L.μ.E := fun i => by
    have := decEnum_mem ((betaX L.μ.E).erase (L.μ.period + s)) hR i
    have := (mem_betaX_iff_Xw hJ _).1 (Finset.mem_of_mem_erase this)
    omega
  have hbY : ∀ j, 0 ≤ decEnum ((betaY L.μ.E).erase t) hC j := fun j => by
    have := decEnum_mem ((betaY L.μ.E).erase t) hC j
    have := (mem_betaY_iff_Yw hJ _).1 (Finset.mem_of_mem_erase this)
    omega
  refine jtK_det_ne_zero_of_spec f hf φ hRl (span L.μ.E + 1) (fun n hn => hφ n (by omega)) _ _
    (fun i j => by have := hbX i; have := hbY j; omega) ?_
  rw [← jtK_hΛ_eq_jtF]
  exact hΛK_detK hξ hζ hle

end Det

section Cramer

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℤ}
  (hph : L.μ.IsPhases s t)
include hc hW hph

/-- **Cramer's rule for the base denominator.**  With the decreasing listings `ξ`, `ζ` of
`X_J \ {r + s}` and `Y_J \ {t}`, the coefficient of the wave-free denominator at the `j`-th
column is a ratio of two minors of the wave-free alphabet. -/
theorem base_chart_cramer {k : ℕ} (hR : ((betaX L.μ.E).erase (L.μ.period + s)).card = k)
    (hC : ((betaY L.μ.E).erase t).card = k) (j : Fin k) :
    (landingBaseG L s.toNat t.toNat).coeff
        (decEnum ((betaY L.μ.E).erase t) hC j).toNat =
      -(((jtK (landingBaseAlphabet L s.toNat t.toNat)
          (decEnum ((betaX L.μ.E).erase (L.μ.period + s)) hR)
          (decEnum ((betaY L.μ.E).erase t) hC)).updateCol j fun i =>
        landingBaseAlphabet L s.toNat t.toNat
          (decEnum ((betaX L.μ.E).erase (L.μ.period + s)) hR i - t)).det) /
        (jtK (landingBaseAlphabet L s.toNat t.toNat)
          (decEnum ((betaX L.μ.E).erase (L.μ.period + s)) hR)
          (decEnum ((betaY L.μ.E).erase t) hC)).det := by
  have hdet := base_chart_det_ne_zero hc hW hph hR hC
  exact chartDenominator_cramer (landingBaseAlphabet L s.toNat t.toNat) _ _ t
    (fun y => (landingBaseG L s.toNat t.toNat).coeff y.toNat) hdet
    (fun i => base_chart_system hc hW hph _ _ (decEnum_strictAnti _ hR).injective
      (decEnum_strictAnti _ hC).injective
      (fun x => ⟨fun h => by
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
          exact decEnum_mem _ hR i, fun h => Finset.mem_image.2 (by
          obtain ⟨i, hi⟩ := exists_decEnum _ hR h; exact ⟨i, Finset.mem_univ _, hi⟩)⟩)
      (fun y => ⟨fun h => by
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
          exact decEnum_mem _ hC i, fun h => Finset.mem_image.2 (by
          obtain ⟨i, hi⟩ := exists_decEnum _ hC h; exact ⟨i, Finset.mem_univ _, hi⟩)⟩) i) j

end Cramer

end SkewRibbonRecognition
