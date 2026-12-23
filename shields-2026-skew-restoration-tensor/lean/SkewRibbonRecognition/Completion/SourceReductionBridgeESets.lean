-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionBridgeESets.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionBridgeESets.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionBridgeESets.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryBlocks
import SkewRibbonRecognition.Completion.SourceReductionEndRecords

/-!
# The beta sets of the composed source `E = V ∘_μ J`

Formalizes the first bridge step of `shields-2026-skew-ribbon-recognition.tex` (`rt:principal-star`,
"The actual source blocks and endpoint records"): for an ordinary finer `J` of case (a) with
phases `(s, t)`, the row and column beta sets of the actual source are the native lists
`I_M`, `C_M` together with the coarse rows `r x + s` and columns `r y + t`,
```
X_E = I_M ∪ (r X_V + s),     Y_E = C_M ∪ (r Y_V + t),
```
where the marked and private cuts of `J` are
`B₊ = X_J ∩ [1, v]`, `B₋ = X_J ∩ (v, r)`, `C₊ = (Y_J ∩ [0, v]) ∖ {t}`, `C₋ = Y_J ∩ (v, r)`.
These cuts satisfy `NativeData` (`ordinaryNativeData`): the equal sizes come from the heights
`1` at `v` and `r - 1` of the closed words.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Finset

/-- The marked cut `B₊ = X_J ∩ [1, v]` of the finer. -/
noncomputable def cutBp (μ : MarkedInner) : Finset ℤ := (betaX μ.E).filter (· ≤ μ.width)

/-- The private cut `B₋ = X_J ∩ (v, r)` of the finer. -/
noncomputable def cutBm (μ : MarkedInner) : Finset ℤ :=
  (betaX μ.E).filter (fun b => (μ.width : ℤ) < b ∧ b < μ.period)

/-- The marked cut `C₊ = (Y_J ∩ [0, v]) ∖ {t}` of the finer. -/
noncomputable def cutCp (μ : MarkedInner) (t : ℤ) : Finset ℤ :=
  (betaY μ.E).filter (fun c => c ≤ μ.width ∧ c ≠ t)

/-- The private cut `C₋ = Y_J ∩ (v, r)` of the finer. -/
noncomputable def cutCm (μ : MarkedInner) : Finset ℤ :=
  (betaY μ.E).filter (fun c => (μ.width : ℤ) < c ∧ c < μ.period)

/-- Membership in the union of the first `2 M + 1` native blocks. -/
theorem mem_chainUnion_native (r : ℤ) (Bp Bm : Finset ℤ) (M : ℕ) (k : ℤ) :
    k ∈ chainUnion (nativeBlock r Bp Bm) (2 * M + 1) ↔
      (∃ q : ℕ, q ≤ M ∧ ∃ b ∈ Bp, k = q * r + b) ∨
        (∃ q : ℕ, q < M ∧ ∃ b ∈ Bm, k = q * r + b) := by
  unfold chainUnion
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨a, ha, hk⟩
    unfold nativeBlock at hk
    by_cases he : a % 2 = 0
    · rw [if_pos he] at hk
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hk
      exact Or.inl ⟨a / 2, by omega, b, hb, by ring⟩
    · rw [if_neg he] at hk
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hk
      exact Or.inr ⟨a / 2, by omega, b, hb, by ring⟩
  · rintro (⟨q, hq, b, hb, rfl⟩ | ⟨q, hq, b, hb, rfl⟩)
    · refine ⟨2 * q, by omega, ?_⟩
      unfold nativeBlock
      rw [if_pos (by omega), show 2 * q / 2 = q by omega]
      exact Finset.mem_image.2 ⟨b, hb, by ring⟩
    · refine ⟨2 * q + 1, by omega, ?_⟩
      unfold nativeBlock
      rw [if_neg (by omega), show (2 * q + 1) / 2 = q by omega]
      exact Finset.mem_image.2 ⟨b, hb, by ring⟩

section Ordinary

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)

include hl hc hph hW hV

/-- **The row beta set of the actual source.**  `X_E = I_M ∪ (r X_V + s)`. -/
theorem ordinary_betaX_eq :
    betaX (μ.compose V) =
      chainUnion (nativeBlock μ.period (cutBp μ) (cutBm μ)) (2 * span V + 1) ∪
        (betaX V).image (fun x => x * μ.period + s) := by
  ext k
  rw [ordinary_rows_iff hl hc hph hW hV, Finset.mem_union, mem_chainUnion_native,
    Finset.mem_image]
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨q, hq, b, hb, hbr, hqb, rfl⟩)
    · exact Or.inr ⟨x, hx, rfl⟩
    · by_cases hbv : b ≤ μ.width
      · exact Or.inl (Or.inl ⟨q, hq, b, Finset.mem_filter.2 ⟨hb, hbv⟩, rfl⟩)
      · have hqm : q < span V := by
          rcases hqb with h | h
          · exact_mod_cast h
          · omega
        exact Or.inl (Or.inr ⟨q, hqm, b,
          Finset.mem_filter.2 ⟨hb, by omega, hbr⟩, rfl⟩)
  · rintro ((⟨q, hq, b, hb, rfl⟩ | ⟨q, hq, b, hb, rfl⟩) | ⟨x, hx, rfl⟩)
    · obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
      exact Or.inr ⟨q, hq, b, hb1, by omega, Or.inr hb2, rfl⟩
    · obtain ⟨hb1, hb2, hb3⟩ := Finset.mem_filter.1 hb
      exact Or.inr ⟨q, hq.le, b, hb1, hb3, Or.inl (by exact_mod_cast hq), rfl⟩
    · exact Or.inl ⟨x, hx, rfl⟩

/-- **The column beta set of the actual source.**  `Y_E = C_M ∪ (r Y_V + t)`. -/
theorem ordinary_betaY_eq :
    betaY (μ.compose V) =
      chainUnion (nativeBlock μ.period (cutCp μ t) (cutCm μ)) (2 * span V + 1) ∪
        (betaY V).image (fun y => y * μ.period + t) := by
  ext k
  rw [ordinary_cols_iff hl hc hph hW hV, Finset.mem_union, mem_chainUnion_native,
    Finset.mem_image]
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  constructor
  · rintro (⟨y, hy, rfl⟩ | ⟨q, hq, c, hc', hcr, hct, hqc, rfl⟩)
    · exact Or.inr ⟨y, hy, rfl⟩
    · by_cases hcv : c ≤ μ.width
      · exact Or.inl (Or.inl ⟨q, hq, c, Finset.mem_filter.2 ⟨hc', hcv, hct⟩, rfl⟩)
      · have hqm : q < span V := by
          rcases hqc with h | h
          · exact_mod_cast h
          · omega
        exact Or.inl (Or.inr ⟨q, hqm, c,
          Finset.mem_filter.2 ⟨hc', by omega, hcr⟩, rfl⟩)
  · rintro ((⟨q, hq, c, hc', rfl⟩ | ⟨q, hq, c, hc', rfl⟩) | ⟨y, hy, rfl⟩)
    · obtain ⟨hb1, hb2, hb3⟩ := Finset.mem_filter.1 hc'
      exact Or.inr ⟨q, hq, c, hb1, by omega, hb3, Or.inr hb2, rfl⟩
    · obtain ⟨hb1, hb2, hb3⟩ := Finset.mem_filter.1 hc'
      exact Or.inr ⟨q, hq.le, c, hb1, hb3, by omega, Or.inl (by exact_mod_cast hq), rfl⟩
    · exact Or.inl ⟨y, hy, rfl⟩

end Ordinary

/-! ### The cuts satisfy `NativeData` -/

/-- The closed-word sums count the beta sets: for `0 ≤ k < N`, `∑_{i ≤ k} (Y_i - X_i)` is
`#(Y ∩ [0, k]) - #(X ∩ [0, k])`. -/
theorem hwd_eq_card {E : Diagram} (hE : IsConnectedSkew E) {k : ℤ} (hk : k < (span E : ℤ))
    (h0 : 0 ≤ k) :
    hwd E k = ((betaY E).filter (· ≤ k)).card - ((betaX E).filter (· ≤ k)).card := by
  unfold hwd
  rw [Finset.sum_sub_distrib]
  have hy : ∑ i ∈ Finset.Icc (0 : ℤ) k, Yw E i = (((betaY E).filter (· ≤ k)).card : ℤ) := by
    have : ∀ i ∈ Finset.Icc (0 : ℤ) k, Yw E i = if i ∈ betaY E then 1 else 0 := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      by_cases hm : i ∈ betaY E
      · rw [if_pos hm]; exact ((mem_betaY_iff_Yw hE i).1 hm).2.2
      · rw [if_neg hm]
        rcases Yw_bit hE (k := i) (by omega) (by omega) with h | h
        · exact h
        · exact absurd ((mem_betaY_iff_Yw hE i).2 ⟨by omega, by omega, h⟩) hm
    rw [Finset.sum_congr rfl this, Finset.sum_boole]
    congr 2
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h3, h2⟩
      exact ⟨⟨((mem_betaY_iff_Yw hE i).1 h3).1, h2⟩, h3⟩
  have hx : ∑ i ∈ Finset.Icc (0 : ℤ) k, Xw E i = (((betaX E).filter (· ≤ k)).card : ℤ) := by
    have : ∀ i ∈ Finset.Icc (0 : ℤ) k, Xw E i = if i ∈ betaX E then 1 else 0 := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      by_cases hm : i ∈ betaX E
      · rw [if_pos hm]; exact ((mem_betaX_iff_Xw hE i).1 hm).2.2
      · rw [if_neg hm]
        rcases Xw_bit hE (k := i) (by omega) (by omega) with h | h
        · exact h
        · rcases (show i = 0 ∨ 1 ≤ i by omega) with h' | h'
          · rw [h', Xw_zero]
          · exact absurd ((mem_betaX_iff_Xw hE i).2 ⟨h', by omega, h⟩) hm
    rw [Finset.sum_congr rfl this, Finset.sum_boole]
    congr 2
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h3, h2⟩
      exact ⟨⟨by have := ((mem_betaX_iff_Xw hE i).1 h3).1; omega, h2⟩, h3⟩
  rw [hy, hx]

theorem card_filter_split (S : Finset ℤ) {a b : ℤ} (hab : a ≤ b) :
    (S.filter (· ≤ b)).card =
      (S.filter (· ≤ a)).card + (S.filter (fun c => a < c ∧ c ≤ b)).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : c ≤ a
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h1, by omega, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, by omega⟩
      · exact ⟨h1, h3⟩
  · refine Finset.disjoint_left.2 fun c hc hc' => ?_
    simp only [Finset.mem_filter] at hc hc'
    omega

section Ordinary2

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty)

include hl hc hph hW

/-- **The cuts of an ordinary finer are native data.** -/
theorem ordinaryNativeData :
    NativeData μ.period μ.width (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hE := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  obtain ⟨-, hY1, -, -⟩ := ordinary_slots hl hc hph hW
  obtain ⟨hv1, hr1, -⟩ := mixed_heights hl
  have hXpos : ∀ x ∈ betaX μ.E, 1 ≤ x := fun x hx => ((mem_betaX_iff_Xw hE x).1 hx).1
  have hYnn : ∀ x ∈ betaY μ.E, 0 ≤ x := fun x hx => ((mem_betaY_iff_Yw hE x).1 hx).1
  have htY : t ∈ betaY μ.E := (mem_betaY_iff_Yw hE t).2 ⟨ht0, by omega, hY1⟩
  have e1 := hwd_eq_card hE (k := μ.width) (by omega) (by omega)
  have e2 := hwd_eq_card hE (k := μ.period - 1) (by omega) (by omega)
  rw [hv1] at e1
  rw [hr1, card_filter_split (betaY μ.E) (a := μ.width) (b := μ.period - 1) (by omega),
    card_filter_split (betaX μ.E) (a := μ.width) (b := μ.period - 1) (by omega)] at e2
  have hcp : (cutCp μ t).card = (cutBp μ).card := by
    have : cutCp μ t = ((betaY μ.E).filter (· ≤ (μ.width : ℤ))).erase t := by
      ext c; simp only [cutCp, Finset.mem_filter, Finset.mem_erase]; tauto
    rw [this, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨htY, by omega⟩)]
    unfold cutBp
    omega
  have hcm : (cutCm μ).card = (cutBm μ).card := by
    have a1 : cutCm μ = (betaY μ.E).filter (fun c => (μ.width : ℤ) < c ∧ c ≤ μ.period - 1) := by
      ext c; simp only [cutCm, Finset.mem_filter]; constructor <;> rintro ⟨h1, h2, h3⟩ <;>
        exact ⟨h1, h2, by omega⟩
    have a2 : cutBm μ = (betaX μ.E).filter (fun c => (μ.width : ℤ) < c ∧ c ≤ μ.period - 1) := by
      ext c; simp only [cutBm, Finset.mem_filter]; constructor <;> rintro ⟨h1, h2, h3⟩ <;>
        exact ⟨h1, h2, by omega⟩
    rw [a1, a2]
    omega
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, hcp.symm, hcm.symm⟩
  · intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    exact ⟨by linarith [hXpos x h1], h2⟩
  · intro x hx
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hx
    exact ⟨h2, by omega⟩
  · intro x hx
    obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 hx
    exact ⟨hYnn x h1, h2⟩
  · intro x hx
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hx
    exact ⟨h2, by omega⟩

end Ordinary2

end SkewRibbonRecognition
