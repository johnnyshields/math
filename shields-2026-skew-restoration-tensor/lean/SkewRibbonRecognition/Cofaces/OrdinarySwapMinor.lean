-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinarySwapMinor.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinarySwapMinor.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinarySwapMinor.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryHeights
import SkewRibbonRecognition.Completion.SourceReductionBridgeENonzero

/-!
# The swapped marked minor of an ordinary finer is nonzero

Formalizes the nonvanishing of the numerator minor in
`shields-2026-skew-ribbon-recognition.tex`,
`ph:ordinary-zero`: for a mark row `b` of the finer, the Jacobi--Trudi determinant of the row list
with `b` replaced by the absent returned row `s` against the marked columns,
`det JT(X_W \ b, Y_W \ t)` in the paper's notation, is nonzero.

* `ordinary_swap_counts`: the replaced row list and the marked column list have equal size and are
  interlaced, from `ordinary_hwd_ge_two` and the tail counts.
* `ordinary_swap_det_ne_zero`: the determinant is nonzero.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Finset

section Swap

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty)
include hl hc hph hW

/-- **The replaced row list is interlaced with the marked columns.** -/
theorem ordinary_swap_counts {b : ℤ} (hb : b ∈ cutBp μ) :
    (insert s ((cutBp μ).erase b)).card = (cutCp μ t).card ∧
      ∀ θ, ((cutCp μ t).filter (θ ≤ ·)).card ≤
        ((insert s ((cutBp μ).erase b)).filter (θ ≤ ·)).card := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hE := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  obtain ⟨hX1, hY1, -, -⟩ := ordinary_slots hl hc hph hW
  obtain ⟨hv1, -, -⟩ := mixed_heights hl
  have htY : t ∈ betaY μ.E := (mem_betaY_iff_Yw hE t).2 ⟨ht0, by omega, hY1⟩
  have hsX : s ∉ betaX μ.E := fun hm => by
    have := ((mem_betaX_iff_Xw hE s).1 hm).2.2; omega
  have hsB : s ∉ (cutBp μ).erase b := fun hm => hsX (Finset.mem_filter.1
    (Finset.mem_of_mem_erase hm)).1
  have hbv : b ≤ μ.width := (Finset.mem_filter.1 hb).2
  have hb1 : 1 ≤ b := ((mem_betaX_iff_Xw hE b).1 (Finset.mem_filter.1 hb).1).1
  obtain ⟨hcard, -⟩ := ordinary_counts hE (q := (μ.width : ℤ) + 1) (n := t) (by omega)
    (by omega) (by simpa using hv1) htY (by omega)
  have e1 : cutBp μ = (betaX μ.E).filter (· < (μ.width : ℤ) + 1) := by
    ext x; simp [cutBp]
  have e2 : cutCp μ t = ((betaY μ.E).filter (· < (μ.width : ℤ) + 1)).erase t := by
    ext x
    simp only [cutCp, Finset.mem_filter, Finset.mem_erase, Int.lt_add_one_iff]
    tauto
  have hCB : (cutCp μ t).card = (cutBp μ).card := by rw [e2, e1]; exact hcard
  have hRcard : (insert s ((cutBp μ).erase b)).card = (cutBp μ).card := by
    rw [Finset.card_insert_of_notMem hsB, Finset.card_erase_of_mem hb]
    have := Finset.card_pos.mpr ⟨b, hb⟩
    omega
  refine ⟨by rw [hRcard, hCB], fun θ => ?_⟩
  have nn : ∀ x ∈ insert s ((cutBp μ).erase b), 0 ≤ x := fun x hx => by
    rcases Finset.mem_insert.1 hx with rfl | hx
    · omega
    · have := ((mem_betaX_iff_Xw hE x).1
        (Finset.mem_filter.1 (Finset.mem_of_mem_erase hx)).1).1; omega
  have nnC : ∀ x ∈ cutCp μ t, 0 ≤ x := fun x hx =>
    ((mem_betaY_iff_Yw hE x).1 (Finset.mem_filter.1 hx).1).1
  by_cases hθ0 : θ ≤ 0
  · rw [Finset.filter_true_of_mem fun x hx => by have := nnC x hx; omega,
      Finset.filter_true_of_mem fun x hx => by have := nn x hx; omega, hRcard, hCB]
  by_cases hθv : (μ.width : ℤ) + 1 < θ
  · rw [Finset.card_eq_zero.mpr (Finset.filter_false_of_mem fun x hx => by
      have h1 := Finset.mem_filter.1 hx
      omega)]
    exact Nat.zero_le _
  -- the counts at `θ`
  have hT := tail_count hE (r := (μ.width : ℤ) + 1) (θ := θ) (by omega) (by omega)
    (by omega)
  rw [← e1, show (μ.width : ℤ) + 1 - 1 = μ.width by ring, hv1] at hT
  have hYe := card_filter_erase ((betaY μ.E).filter (· < (μ.width : ℤ) + 1)) (y := t)
    (Finset.mem_filter.2 ⟨htY, by omega⟩) θ
  rw [← e2] at hYe
  have hBe := card_filter_erase (cutBp μ) hb θ
  have hRs : (((insert s ((cutBp μ).erase b)).filter (θ ≤ ·)).card : ℤ) =
      (((cutBp μ).erase b).filter (θ ≤ ·)).card + if θ ≤ s then 1 else 0 := by
    rw [Finset.filter_insert]
    by_cases h : θ ≤ s
    · rw [ite_eq_left h, ite_eq_left h, Finset.card_insert_of_notMem (fun hm => hsB
        (Finset.mem_filter.1 hm).1)]; push_cast; ring
    · rw [ite_eq_right h, ite_eq_right h]; simp
  have hpos : 1 ≤ hwd μ.E (θ - 1) := hwd_pos hE (by omega) (by omega)
  have key : (if θ ≤ b then 1 else 0 : ℤ) ≤ hwd μ.E (θ - 1) - 1 +
      (if θ ≤ t then 1 else 0) + (if θ ≤ s then 1 else 0) := by
    by_cases h1 : θ ≤ b
    · by_cases h2 : θ ≤ s
      · rw [ite_eq_left h1, ite_eq_left h2]; split_ifs <;> omega
      · by_cases h3 : θ ≤ t
        · rw [ite_eq_left h1, ite_eq_left h3, ite_eq_right h2]; omega
        · have := ordinary_hwd_ge_two hl hc hph hW (k := θ - 1) (by omega) (by omega)
            (by omega)
          rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3]; omega
    · rw [ite_eq_right h1]; split_ifs <;> omega
  omega

/-- **The swapped marked minor is nonzero.**  For a row `b` of the marked cut `B₊`, the
Jacobi--Trudi determinant of `(B₊ ∖ b) ∪ {s}` against `C₊` is nonzero. -/
theorem ordinary_swap_det_ne_zero {b : ℤ} (hb : b ∈ cutBp μ) :
    jtDet hΛ (insert s ((cutBp μ).erase b)) (cutCp μ t) ≠ 0 := by
  obtain ⟨hcard, hcount⟩ := ordinary_swap_counts hl hc hph hW hb
  exact jtDet_ne_zero_of_interlaced _ _ hcard hcount

end Swap

end SkewRibbonRecognition

/-! ### The full native lists -/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Finset

section Full

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty)
include hl hc hph hW

/-- **Tail counts of the full native lists.**  For `0 ≤ θ ≤ r`,
`#(B ∩ [θ, ∞)) - #(C ∩ [θ, ∞)) = h_J(θ - 1) - 1 + [θ ≤ t]`, with `B = X_J ∩ (0, r)` and
`C = (Y_J ∩ [0, r)) ∖ {t}`. -/
theorem ordinary_native_tail {θ : ℤ} (h0 : 0 ≤ θ) (h1 : θ ≤ μ.period) :
    (((nativeRows μ).filter (θ ≤ ·)).card : ℤ) - ((nativeCols μ t).filter (θ ≤ ·)).card =
      hwd μ.E (θ - 1) - 1 + (if θ ≤ t then 1 else 0) := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hE := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  obtain ⟨-, hY1, -, -⟩ := ordinary_slots hl hc hph hW
  obtain ⟨-, hr1, -⟩ := mixed_heights hl
  have htY : t ∈ betaY μ.E := (mem_betaY_iff_Yw hE t).2 ⟨ht0, by omega, hY1⟩
  have hT := tail_count hE h0 h1 (by omega)
  rw [hr1] at hT
  have hYe := card_filter_erase ((betaY μ.E).filter (· < μ.period)) (y := t)
    (Finset.mem_filter.2 ⟨htY, by omega⟩) θ
  unfold nativeRows nativeCols
  omega

/-- **The full replaced row list is interlaced with the native columns.**  For a row `b` of the
marked cut, `(B ∖ b) ∪ {s}` and `C` have equal size and interlace. -/
theorem ordinary_swap_counts_full {b : ℤ} (hb : b ∈ cutBp μ) :
    (insert s ((nativeRows μ).erase b)).card = (nativeCols μ t).card ∧
      ∀ θ, ((nativeCols μ t).filter (θ ≤ ·)).card ≤
        ((insert s ((nativeRows μ).erase b)).filter (θ ≤ ·)).card := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hE := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  obtain ⟨hX1, -, -, -⟩ := ordinary_slots hl hc hph hW
  have hbv : b ≤ μ.width := (Finset.mem_filter.1 hb).2
  have hbX := (Finset.mem_filter.1 hb).1
  have hb1 : 1 ≤ b := ((mem_betaX_iff_Xw hE b).1 hbX).1
  have hbN : b ∈ nativeRows μ := Finset.mem_filter.2 ⟨hbX, by omega⟩
  have hsX : s ∉ betaX μ.E := fun hm => by
    have := ((mem_betaX_iff_Xw hE s).1 hm).2.2; omega
  have hsB : s ∉ (nativeRows μ).erase b := fun hm => hsX (Finset.mem_filter.1
    (Finset.mem_of_mem_erase hm)).1
  have t0 := ordinary_native_tail hl hc hph hW (θ := 0) le_rfl (by omega)
  rw [show (0 : ℤ) - 1 = -1 by ring, hwd_neg_one] at t0
  have nnR : ∀ x ∈ nativeRows μ, 0 ≤ x := fun x hx => by
    have := ((mem_betaX_iff_Xw hE x).1 (Finset.mem_filter.1 hx).1).1; omega
  have nnC : ∀ x ∈ nativeCols μ t, 0 ≤ x := fun x hx =>
    ((mem_betaY_iff_Yw hE x).1 (Finset.mem_filter.1 (Finset.mem_of_mem_erase hx)).1).1
  have f0 : ∀ S : Finset ℤ, (∀ x ∈ S, 0 ≤ x) → (S.filter ((0 : ℤ) ≤ ·)) = S := fun S hS =>
    Finset.filter_true_of_mem fun x hx => hS x hx
  rw [f0 _ nnR, f0 _ nnC, ite_eq_left ht0] at t0
  have hRcard : (insert s ((nativeRows μ).erase b)).card = (nativeRows μ).card := by
    rw [Finset.card_insert_of_notMem hsB, Finset.card_erase_of_mem hbN]
    have := Finset.card_pos.mpr ⟨b, hbN⟩
    omega
  refine ⟨by omega, fun θ => ?_⟩
  have nn : ∀ x ∈ insert s ((nativeRows μ).erase b), 0 ≤ x := fun x hx => by
    rcases Finset.mem_insert.1 hx with rfl | hx
    · omega
    · exact nnR x (Finset.mem_of_mem_erase hx)
  by_cases hθ0 : θ ≤ 0
  · rw [Finset.filter_true_of_mem fun x hx => by have := nnC x hx; omega,
      Finset.filter_true_of_mem fun x hx => by have := nn x hx; omega]
    omega
  by_cases hθr : μ.period < θ
  · rw [Finset.card_eq_zero.mpr (Finset.filter_false_of_mem fun x hx => by
      have h1 := Finset.mem_filter.1 (Finset.mem_of_mem_erase hx)
      omega)]
    exact Nat.zero_le _
  have hT := ordinary_native_tail hl hc hph hW (θ := θ) (by omega) (by omega)
  have hBe := card_filter_erase (nativeRows μ) hbN θ
  have hRs : (((insert s ((nativeRows μ).erase b)).filter (θ ≤ ·)).card : ℤ) =
      (((nativeRows μ).erase b).filter (θ ≤ ·)).card + if θ ≤ s then 1 else 0 := by
    rw [Finset.filter_insert]
    by_cases h : θ ≤ s
    · rw [ite_eq_left h, ite_eq_left h, Finset.card_insert_of_notMem (fun hm => hsB
        (Finset.mem_filter.1 hm).1)]; push_cast; ring
    · rw [ite_eq_right h, ite_eq_right h]; simp
  have hpos : 1 ≤ hwd μ.E (θ - 1) := hwd_pos hE (by omega) (by omega)
  have key : (if θ ≤ b then 1 else 0 : ℤ) ≤ hwd μ.E (θ - 1) - 1 +
      (if θ ≤ t then 1 else 0) + (if θ ≤ s then 1 else 0) := by
    by_cases h1 : θ ≤ b
    · by_cases h2 : θ ≤ s
      · rw [ite_eq_left h1, ite_eq_left h2]; split_ifs <;> omega
      · by_cases h3 : θ ≤ t
        · rw [ite_eq_left h1, ite_eq_left h3, ite_eq_right h2]; omega
        · have := ordinary_hwd_ge_two hl hc hph hW (k := θ - 1) (by omega) (by omega)
            (by omega)
          rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3]; omega
    · rw [ite_eq_right h1]; split_ifs <;> omega
  omega

/-- **The native lists are interlaced.** -/
theorem ordinary_native_counts :
    (nativeRows μ).card = (nativeCols μ t).card ∧
      ∀ θ, ((nativeCols μ t).filter (θ ≤ ·)).card ≤ ((nativeRows μ).filter (θ ≤ ·)).card := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hE := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have t0 := ordinary_native_tail hl hc hph hW (θ := 0) le_rfl (by omega)
  rw [show (0 : ℤ) - 1 = -1 by ring, hwd_neg_one] at t0
  have nnR : ∀ x ∈ nativeRows μ, 0 ≤ x := fun x hx => by
    have := ((mem_betaX_iff_Xw hE x).1 (Finset.mem_filter.1 hx).1).1; omega
  have nnC : ∀ x ∈ nativeCols μ t, 0 ≤ x := fun x hx =>
    ((mem_betaY_iff_Yw hE x).1 (Finset.mem_filter.1 (Finset.mem_of_mem_erase hx)).1).1
  have f0 : ∀ S : Finset ℤ, (∀ x ∈ S, 0 ≤ x) → (S.filter ((0 : ℤ) ≤ ·)) = S := fun S hS =>
    Finset.filter_true_of_mem fun x hx => hS x hx
  rw [f0 _ nnR, f0 _ nnC, ite_eq_left ht0] at t0
  have hcard : (nativeRows μ).card = (nativeCols μ t).card := by omega
  refine ⟨hcard, fun θ => ?_⟩
  by_cases hθ0 : θ ≤ 0
  · rw [Finset.filter_true_of_mem fun x hx => by have := nnC x hx; omega,
      Finset.filter_true_of_mem fun x hx => by have := nnR x hx; omega]
    omega
  by_cases hθr : μ.period < θ
  · rw [Finset.card_eq_zero.mpr (Finset.filter_false_of_mem fun x hx => by
      have h1 := Finset.mem_filter.1 (Finset.mem_of_mem_erase hx)
      omega)]
    exact Nat.zero_le _
  have hT := ordinary_native_tail hl hc hph hW (θ := θ) (by omega) (by omega)
  have hpos : 1 ≤ hwd μ.E (θ - 1) := hwd_pos hE (by omega) (by omega)
  omega

/-- **`[u^0] L_b ≠ 0` at a marked row.**  For any listings `ρ`, `κ` of the native rows and columns
and a row `ρ β` of the marked cut, the Jacobi--Trudi determinant of `ρ` with `ρ β` replaced by
`s`, over that of `ρ`, is nonzero. -/
theorem ordinary_zero_order_ne_zero {k : ℕ} (ρ κ : Fin k → ℤ) (hρi : Function.Injective ρ)
    (hκi : Function.Injective κ) (hρ : ∀ y, y ∈ nativeRows μ ↔ ∃ i, ρ i = y)
    (hκ : ∀ y, y ∈ nativeCols μ t ↔ ∃ j, κ j = y) {β : Fin k} (hβ : ρ β ∈ cutBp μ) :
    (Matrix.of fun i j => hΛ (Function.update ρ β s i - κ j)).det /
      (Matrix.of fun i j => hΛ (ρ i - κ j)).det ≠ 0 := by
  classical
  have hE := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  obtain ⟨hX1, -, -, -⟩ := ordinary_slots hl hc hph hW
  have hsX : s ∉ betaX μ.E := fun hm => by
    have := ((mem_betaX_iff_Xw hE s).1 hm).2.2; omega
  have hsρ : ∀ i, ρ i ≠ s := fun i h => by
    have := (Finset.mem_filter.1 ((hρ (ρ i)).2 ⟨i, rfl⟩)).1
    rw [h] at this; exact hsX this
  refine div_ne_zero ?_ ?_
  · have hinj : Function.Injective (Function.update ρ β s) := by
      intro i j hij
      by_cases hi : i = β <;> by_cases hj : j = β
      · rw [hi, hj]
      · rw [hi, Function.update_self, Function.update_of_ne hj] at hij
        exact absurd hij.symm (hsρ j)
      · rw [hj, Function.update_self, Function.update_of_ne hi] at hij
        exact absurd hij (hsρ i)
      · rw [Function.update_of_ne hi, Function.update_of_ne hj] at hij; exact hρi hij
    refine det_listing_ne_zero (Function.update ρ β s) κ hinj hκi
      (R := insert s ((nativeRows μ).erase (ρ β))) ?_ hκ
      (ordinary_swap_counts_full hl hc hph hW hβ).2
    intro y
    rw [Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨hy, hyN⟩)
      · exact ⟨β, Function.update_self ..⟩
      · obtain ⟨i, rfl⟩ := (hρ y).1 hyN
        refine ⟨i, ?_⟩
        rw [Function.update_of_ne]
        rintro rfl; exact hy rfl
    · rintro ⟨i, rfl⟩
      by_cases hi : i = β
      · subst hi; rw [Function.update_self]; exact Or.inl rfl
      · rw [Function.update_of_ne hi]
        exact Or.inr ⟨fun h => hi (hρi h), (hρ _).2 ⟨i, rfl⟩⟩
  · exact det_listing_ne_zero ρ κ hρi hκi hρ hκ (ordinary_native_counts hl hc hph hW).2

end Full

end SkewRibbonRecognition
