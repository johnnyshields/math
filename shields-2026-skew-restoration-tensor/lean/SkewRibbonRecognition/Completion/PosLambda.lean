-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosLambda.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosLambda.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosLambda.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosPiChain
import SkewRibbonRecognition.Completion.PosPiCoord
import SkewRibbonRecognition.Completion.SelfEmptyLambda

/-!
# The positive chart over `Frac Λ`

For a positive case-(a) landing `μ` with phases `s, t`: the cuts
`B₀ = B₊ ∪ B₋`, `C₀ = C₊ ∪ C₋` (as sets of natural numbers) admit a chart
`H P = Q` to every degree over the fraction field of `Λ`, with `P(0) ≠ 0` and algebraically
independent coordinates.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Finset

/-- The marked and private rows, as natural numbers. -/
noncomputable def posB0 (μ : MarkedInner) : Finset ℕ := (cutBp μ ∪ cutBm μ).image Int.toNat

/-- The marked and private columns, as natural numbers. -/
noncomputable def posC0 (μ : MarkedInner) (t : ℤ) : Finset ℕ :=
  (cutCp μ t ∪ cutCm μ).image Int.toNat

theorem ChartRecurrenceP.mono {K : Type} [Field K] {r L L' t : ℕ} {C B0 : Finset ℕ} {h : ℕ → K}
    {g q : ℕ → ℕ → K} (hrec : ChartRecurrenceP r L t C B0 h g q) (hL : L' ≤ L) :
    ChartRecurrenceP r L' t C B0 h g q := fun n hn =>
  hrec n (le_trans hn (Nat.sub_le_sub_right (Nat.mul_le_mul_left r (by omega)) 1))

section Pos

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty)

include hl hc hph hW

theorem posB0_facts : (∀ b ∈ posB0 μ, 0 < b ∧ b < μ.period.toNat) ∧
    (∀ c ∈ posC0 μ t, c < μ.period.toNat) ∧ (posC0 μ t).card = (posB0 μ).card := by
  have hd := ordinaryNativeData hl hc hph hW
  have hE := hl.1.1
  have hXpos : ∀ x ∈ betaX μ.E, 1 ≤ x := fun x hx => ((mem_betaX_iff_Xw hE x).1 hx).1
  have hYnn : ∀ x ∈ betaY μ.E, 0 ≤ x := fun x hx => ((mem_betaY_iff_Yw hE x).1 hx).1
  have hBnn : ∀ x ∈ cutBp μ ∪ cutBm μ, 1 ≤ x := fun x hx => by
    rcases Finset.mem_union.1 hx with h | h
    · exact hXpos _ (Finset.mem_filter.1 h).1
    · exact hXpos _ (Finset.mem_filter.1 h).1
  have hCnn : ∀ x ∈ cutCp μ t ∪ cutCm μ, 0 ≤ x := fun x hx => by
    rcases Finset.mem_union.1 hx with h | h
    · exact hYnn _ (Finset.mem_filter.1 h).1
    · exact hYnn _ (Finset.mem_filter.1 h).1
  have hBlt : ∀ x ∈ cutBp μ ∪ cutBm μ, x < μ.period := fun x hx => by
    rcases Finset.mem_union.1 hx with h | h
    · have := (hd.hp x h).2; have := hd.hv; omega
    · exact (hd.hm x h).2.trans_lt (by omega) |>.trans_le le_rfl
  have hClt : ∀ x ∈ cutCp μ t ∪ cutCm μ, x < μ.period := fun x hx => by
    rcases Finset.mem_union.1 hx with h | h
    · have := (hd.hp' x h).2; have := hd.hv; omega
    · have := (hd.hm' x h).2; omega
  have hinjB : Set.InjOn Int.toNat ((cutBp μ ∪ cutBm μ : Finset ℤ) : Set ℤ) := fun x hx y hy hxy => by
    have := hBnn x hx; have := hBnn y hy; omega
  have hinjC : Set.InjOn Int.toNat ((cutCp μ t ∪ cutCm μ : Finset ℤ) : Set ℤ) := fun x hx y hy hxy => by
    have := hCnn x hx; have := hCnn y hy; omega
  have hdisjB : Disjoint (cutBp μ) (cutBm μ) := Finset.disjoint_left.2 fun x hx hx' => by
    have := (hd.hp x hx).2; have := (hd.hm x hx').1; omega
  have hdisjC : Disjoint (cutCp μ t) (cutCm μ) := Finset.disjoint_left.2 fun x hx hx' => by
    have := (hd.hp' x hx).2; have := (hd.hm' x hx').1; omega
  refine ⟨fun b hb => ?_, fun c hc => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
    have := hBnn x hx; have := hBlt x hx; omega
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
    have := hCnn x hx; have := hClt x hx; omega
  · unfold posB0 posC0
    rw [Finset.card_image_of_injOn hinjC, Finset.card_image_of_injOn hinjB,
      Finset.card_union_of_disjoint hdisjB, Finset.card_union_of_disjoint hdisjC, hd.hcp, hd.hcm]

set_option maxHeartbeats 1600000 in
/-- **The positive chart over `Frac Λ`.** -/
theorem pos_lambda_chart (L : ℕ) :
    ∃ g q : ℕ → ℕ → FractionRing Lambda,
      ChartRecurrenceP μ.period.toNat L t.toNat (posC0 μ t) (posB0 μ) (fun n => hΛK n) g q ∧
      posPi (posC0 μ t) t.toNat g ≠ 0 ∧
      AlgebraicIndependent ℚ (posCoords μ.period.toNat L (posC0 μ t) (posB0 μ) g q) := by
  classical
  obtain ⟨hr, hsp⟩ := period_span hl
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  obtain ⟨hBf, hCf, hcard⟩ := posB0_facts hl hc hph hW
  have hd := ordinaryNativeData hl hc hph hW
  have hE := hl.1.1
  have hXpos : ∀ x ∈ betaX μ.E, 1 ≤ x := fun x hx => ((mem_betaX_iff_Xw hE x).1 hx).1
  have hYnn : ∀ x ∈ betaY μ.E, 0 ≤ x := fun x hx => ((mem_betaY_iff_Yw hE x).1 hx).1
  have hBnn : ∀ x ∈ cutBp μ ∪ cutBm μ, 0 ≤ x := fun x hx => by
    rcases Finset.mem_union.1 hx with h | h
    · have := hXpos _ (Finset.mem_filter.1 h).1; omega
    · have := hXpos _ (Finset.mem_filter.1 h).1; omega
  have hCnn : ∀ x ∈ cutCp μ t ∪ cutCm μ, 0 ≤ x := fun x hx => by
    rcases Finset.mem_union.1 hx with h | h
    · exact hYnn _ (Finset.mem_filter.1 h).1
    · exact hYnn _ (Finset.mem_filter.1 h).1
  have hcardZ : (cutBp μ ∪ cutBm μ).card = (cutCp μ t ∪ cutCm μ).card := by
    have hdisjB : Disjoint (cutBp μ) (cutBm μ) := Finset.disjoint_left.2 fun x hx hx' => by
      have := (hd.hp x hx).2; have := (hd.hm x hx').1; omega
    have hdisjC : Disjoint (cutCp μ t) (cutCm μ) := Finset.disjoint_left.2 fun x hx hx' => by
      have := (hd.hp' x hx).2; have := (hd.hm' x hx').1; omega
    rw [Finset.card_union_of_disjoint hdisjB, Finset.card_union_of_disjoint hdisjC, hd.hcp, hd.hcm]
  have hdet := pos_levelZero_ne_zero hl hc hph hW
  have hsol : ∀ b : ℕ → FractionRing Lambda, ∃ x : ℕ → FractionRing Lambda,
      ∀ i ∈ posB0 μ, chartLow (posC0 μ t) (fun n => hΛK n) x i = b i :=
    lowOnto_of_jtDet (fun n => hΛK n) hΛ (fun n => by simp [hΛ, hΛK]) (fun n hn => hΛ_of_neg hn)
      rfl hcardZ.symm hBnn hCnn hdet
  obtain ⟨g, q, hrec⟩ := exists_chartP (by omega : 0 < μ.period.toNat) (t := t.toNat) hBf hsol L
  have hπ : posPi (posC0 μ t) t.toNat g ≠ 0 := by
    have htn : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht0
    by_cases ht : t = 0
    · have h0 : 0 ∉ posC0 μ t := by
        intro hm
        obtain ⟨x, hx, hx0⟩ := Finset.mem_image.1 hm
        have := hCnn x hx
        have hx0' : x = 0 := by omega
        subst hx0'
        rcases Finset.mem_union.1 hx with h | h
        · exact (Finset.mem_filter.1 h).2.2 ht.symm
        · have := (hd.hm' 0 h).1; omega
      have : t.toNat = 0 := by omega
      rw [this, posPi_t_zero h0]; exact one_ne_zero
    · have htpos : 0 < t.toNat := by omega
      have h0C : (0 : ℤ) ∈ cutCp μ t ∪ cutCm μ := Finset.mem_union_left _ (by
        simp only [cutCp, Finset.mem_filter]
        exact ⟨zero_mem_betaY _, by omega, fun h => ht h.symm⟩)
      have htC : ((t.toNat : ℕ) : ℤ) ∉ cutCp μ t ∪ cutCm μ := by
        rw [htn]
        intro hm
        rcases Finset.mem_union.1 hm with h | h
        · exact (Finset.mem_filter.1 h).2.2 rfl
        · have := (hd.hm' t h).1; omega
      have hswap := pos_levelZero_swap_ne_zero hl hc hph hW (by omega : 0 < t)
      have hswap' : jtDet hΛ (cutBp μ ∪ cutBm μ)
          (insert ((t.toNat : ℕ) : ℤ) ((cutCp μ t ∪ cutCm μ).erase 0)) ≠ 0 := by
        rw [htn]; exact hswap
      have hrec0 : ChartRecurrenceP μ.period.toNat 0 t.toNat
          ((cutCp μ t ∪ cutCm μ).image Int.toNat) ((cutBp μ ∪ cutBm μ).image Int.toNat)
          (fun n => hΛK n) g q := hrec.mono (Nat.zero_le L)
      exact posPi_ne_zero (r := μ.period.toNat) htpos (h := fun n => hΛK n) hΛ (fun n => by simp [hΛ, hΛK])
        (fun n hn => hΛ_of_neg hn) rfl hcardZ.symm
        (fun x hx => ⟨hBnn x hx, by have := (hBf x.toNat (Finset.mem_image_of_mem _ hx)).2; omega⟩)
        hCnn h0C htC hdet hswap' hrec0
  refine ⟨g, q, hrec, hπ, ?_⟩
  exact posCoords_independent μ.period.toNat L (posC0 μ t) (posB0 μ) (by omega) hBf hCf hcard hrec (by simp [hΛK, hh]) hπ
    (lambdaLetters_independent _)

end Pos

end SkewRibbonRecognition
