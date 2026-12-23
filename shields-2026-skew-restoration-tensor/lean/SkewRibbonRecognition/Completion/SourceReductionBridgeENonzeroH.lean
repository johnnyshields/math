-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionBridgeENonzeroH.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionBridgeENonzeroH.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionBridgeENonzeroH.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionBridgeESetsH
import SkewRibbonRecognition.Cofaces.OrdFlagsH
import SkewRibbonRecognition.Cofaces.OrdRowsH
import SkewRibbonRecognition.Comparison.OrdinaryPoint

/-!
# The marked and private minors of an ordinary finer are nonzero

Formalizes the hypotheses `hB`, `hC'`, `hA` of the endpoint records of
`shields-2026-skew-ribbon-recognition.tex` (`rt:principal-star`, "The actual source blocks and
endpoint records") for the cuts of an ordinary finer `J` over the fraction field of `Λ`: the weak
minor `B = JT(B₊, C₊)`, the private minor `C = JT(B₋, C₋)` and the normalizing coefficient
`A = G₀ = JT(B₊ ∪ {s}, C₊ ∪ {t})` are nonzero.  Each is a Jacobi--Trudi determinant of two
interlaced lists, read off the height-one diagonals `v` and `r - 1` of the closed words
(`ordinary_counts`, `tail_count`, `det_listing_ne_zero`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Finset

/-- An interlaced pair of equal-size lists has a nonzero Jacobi--Trudi determinant. -/
theorem jtDet_ne_zero_of_interlacedH (R C : Finset ℤ) (hcard : R.card = C.card)
    (hcount : ∀ θ, (C.filter (θ ≤ ·)).card ≤ (R.filter (θ ≤ ·)).card) :
    jtDet hΛ R C ≠ 0 := by
  classical
  rw [jtDet_eq hΛ (k := R.card) rfl hcard.symm]
  unfold jtDetK
  exact det_listing_ne_zero (fun i : Fin R.card => R.orderEmbOfFin rfl i)
    (fun j : Fin R.card => C.orderEmbOfFin hcard.symm j) (R.orderEmbOfFin rfl).injective
    (C.orderEmbOfFin hcard.symm).injective
    (fun y => ⟨fun hy => by
      have : y ∈ Set.range (R.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hy
      exact this, fun ⟨i, hi⟩ => hi ▸ R.orderEmbOfFin_mem rfl i⟩)
    (fun y => ⟨fun hy => by
      have : y ∈ Set.range (C.orderEmbOfFin hcard.symm) := by
        rw [Finset.range_orderEmbOfFin]; exact hy
      exact this, fun ⟨i, hi⟩ => hi ▸ C.orderEmbOfFin_mem hcard.symm i⟩)
    hcount

/-- Above the first column the rows dominate the columns on a window ending at a diagonal of
height one: `#(Y ∩ [θ, q)) ≤ #(X ∩ [θ, q))` for `θ ≥ 1`. -/
theorem tail_leH {J : Diagram} (hJ : IsConnectedSkew J) {q θ : ℤ} (hq1 : 1 ≤ q)
    (hqN : q ≤ (span J : ℤ)) (hq : hwd J (q - 1) = 1) (hθ : 1 ≤ θ) :
    (((betaY J).filter (· < q)).filter (θ ≤ ·)).card ≤
      (((betaX J).filter (· < q)).filter (θ ≤ ·)).card := by
  by_cases hθq : θ ≤ q
  · have h1 := tail_count hJ (r := q) (θ := θ) (by omega) hθq hqN
    have h2 := hwd_pos hJ (k := θ - 1) (by omega) (by omega)
    omega
  · have e : ∀ S : Finset ℤ, ((S.filter (· < q)).filter (θ ≤ ·)).card = 0 := fun S =>
      Finset.card_eq_zero.2 (Finset.filter_false_of_mem fun x hx => by
        have := (Finset.mem_filter.1 hx).2; omega)
    rw [e, e]

section Ordinary3

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.HasPhases s t)
  

include hl hc hph 

/-- **The marked weak minor** `B = JT(B₊, C₊)` is nonzero. -/
theorem ordinary_B_ne_zeroH : jtDet hΛ (cutBp μ) (cutCp μ t) ≠ 0 := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hE := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phasesH hl hc hph
  obtain ⟨-, hY1, -, -⟩ := ordinary_slotsH hl hc hph
  obtain ⟨hv1, -, -⟩ := mixed_heights hl
  have htY : t ∈ betaY μ.E := (mem_betaY_iff_Yw hE t).2 ⟨ht0, by omega, hY1⟩
  obtain ⟨hcard, hcount⟩ := ordinary_counts hE (q := (μ.width : ℤ) + 1) (n := t) (by omega)
    (by omega) (by simpa using hv1) htY (by omega)
  have e1 : cutBp μ = (betaX μ.E).filter (· < (μ.width : ℤ) + 1) := by
    ext x; simp [cutBp, Int.lt_add_one_iff]
  have e2 : cutCp μ t = ((betaY μ.E).filter (· < (μ.width : ℤ) + 1)).erase t := by
    ext x
    simp only [cutCp, Finset.mem_filter, Finset.mem_erase, Int.lt_add_one_iff]
    tauto
  rw [e1, e2]
  exact jtDet_ne_zero_of_interlacedH _ _ hcard.symm hcount

/-- **The private minor** `C = JT(B₋, C₋)` is nonzero. -/
theorem ordinary_C_ne_zeroH : jtDet hΛ (cutBm μ) (cutCm μ) ≠ 0 := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hE := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phasesH hl hc hph
  obtain ⟨-, hr1, -⟩ := mixed_heights hl
  have hd := ordinaryNativeDataH hl hc hph
  refine jtDet_ne_zero_of_interlacedH _ _ hd.hcm fun θ => ?_
  by_cases hθ : θ ≤ (μ.width : ℤ) + 1
  · have f1 : ∀ S : Finset ℤ, (∀ x ∈ S, (μ.width : ℤ) < x) → (S.filter (θ ≤ ·)) = S :=
      fun S hS => Finset.filter_true_of_mem fun x hx => by have := hS x hx; omega
    rw [f1 _ (fun x hx => (Finset.mem_filter.1 hx).2.1), f1 _ (fun x hx => (Finset.mem_filter.1 hx).2.1)]
    exact hd.hcm.symm.le
  · have h := tail_leH hE (q := μ.period) (θ := θ) (by omega) (by omega) hr1
      (by omega)
    have g1 : cutBm μ = ((betaX μ.E).filter (· < μ.period)).filter ((μ.width : ℤ) < ·) := by
      ext x; simp only [cutBm, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
      · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨h1, h2, h3⟩
    have g2 : cutCm μ = ((betaY μ.E).filter (· < μ.period)).filter ((μ.width : ℤ) < ·) := by
      ext x; simp only [cutCm, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
      · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨h1, h2, h3⟩
    have k1 : ∀ S : Finset ℤ, (((S.filter (· < μ.period)).filter ((μ.width : ℤ) < ·)).filter
        (θ ≤ ·)) = (S.filter (· < μ.period)).filter (θ ≤ ·) := fun S => by
      ext x; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨⟨h1, h2⟩, h4⟩
      · rintro ⟨⟨h1, h2⟩, h4⟩; exact ⟨⟨⟨h1, h2⟩, by omega⟩, h4⟩
    rw [g1, g2, k1, k1]
    exact h

/-- **The normalizing coefficient** `A = G₀ = JT(B₊ ∪ {s}, C₊ ∪ {t})` is nonzero. -/
theorem ordinary_A_ne_zeroH :
    jtDet hΛ (insert s (cutBp μ)) (insert t (cutCp μ t)) ≠ 0 := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hE := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phasesH hl hc hph
  obtain ⟨hX1, hY1, -, -⟩ := ordinary_slotsH hl hc hph
  obtain ⟨hv1, -, -⟩ := mixed_heights hl
  have htY : t ∈ betaY μ.E := (mem_betaY_iff_Yw hE t).2 ⟨ht0, by omega, hY1⟩
  have hsX : s ∉ betaX μ.E := fun hm => by
    have := ((mem_betaX_iff_Xw hE s).1 hm).2.2; omega
  have hsB : s ∉ cutBp μ := fun hm => hsX (Finset.mem_filter.1 hm).1
  have htC : t ∉ cutCp μ t := fun hm => (Finset.mem_filter.1 hm).2.2 rfl
  have e2 : insert t (cutCp μ t) = (betaY μ.E).filter (· < (μ.width : ℤ) + 1) := by
    ext x
    simp only [cutCp, Finset.mem_insert, Finset.mem_filter, Int.lt_add_one_iff]
    constructor
    · rintro (rfl | ⟨h1, h2, h3⟩)
      · exact ⟨htY, by omega⟩
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases hx : x = t
      · exact Or.inl hx
      · exact Or.inr ⟨h1, h2, hx⟩
  have e1 : cutBp μ = (betaX μ.E).filter (· < (μ.width : ℤ) + 1) := by
    ext x; simp [cutBp, Int.lt_add_one_iff]
  have hc1 := hwd_eq_cardH hE (k := μ.width) (by omega) (by omega)
  rw [hv1] at hc1
  have hcard : (insert s (cutBp μ)).card = (insert t (cutCp μ t)).card := by
    rw [e2, Finset.card_insert_of_notMem hsB, e1]
    have : (betaY μ.E).filter (· < (μ.width : ℤ) + 1) = (betaY μ.E).filter (· ≤ (μ.width : ℤ)) := by
      ext x; simp [Int.lt_add_one_iff]
    rw [this]
    have : (betaX μ.E).filter (· < (μ.width : ℤ) + 1) = (betaX μ.E).filter (· ≤ (μ.width : ℤ)) := by
      ext x; simp [Int.lt_add_one_iff]
    rw [this]
    omega
  refine jtDet_ne_zero_of_interlacedH _ _ hcard fun θ => ?_
  rw [e2]
  by_cases hθ : 1 ≤ θ
  · have h := tail_leH hE (q := (μ.width : ℤ) + 1) (θ := θ) (by omega) (by omega)
      (by simpa using hv1) hθ
    rw [← e1] at h
    calc _ ≤ ((cutBp μ).filter (θ ≤ ·)).card := by rw [← e1] at *; exact h
      _ ≤ _ := by
        refine Finset.card_le_card fun x hx => ?_
        simp only [Finset.mem_filter, Finset.mem_insert] at hx ⊢
        exact ⟨Or.inr hx.1, hx.2⟩
  · have f1 : ∀ S : Finset ℤ, (∀ x ∈ S, 0 ≤ x) → (S.filter (θ ≤ ·)) = S :=
      fun S hS => Finset.filter_true_of_mem fun x hx => by have := hS x hx; omega
    rw [f1 _ (fun x hx => ((mem_betaY_iff_Yw hE x).1 (Finset.mem_filter.1 hx).1).1),
      f1 _ (fun x hx => by
        rcases Finset.mem_insert.1 hx with rfl | hx
        · omega
        · have := ((mem_betaX_iff_Xw hE x).1 (Finset.mem_filter.1 hx).1).1; omega)]
    have hcard' := hcard
    rw [e2] at hcard'
    exact hcard'.symm.le

end Ordinary3

end SkewRibbonRecognition
