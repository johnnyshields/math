/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsSrcCorner.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.SourceBlock
import SkewRestorationClock.Operators.SpanHeadChart
import SkewRestorationClock.Operators.HeadSum
import SkewRestorationClock.Operators.HeadProfile
import SkewRestorationClock.Ribbon.Reduction
import SkewRestorationClock.Operators.HeadsCorner
import SkewRestorationClock.Operators.Chi
import SkewRestorationClock.Ribbon.Letters
import SkewRestorationClock.Ribbon.SortedPairing

/-!
# The corners of the heads determine each other across boards

Formalizes `shields-2026-skew-restoration-clock.tex`, «An internal component spanning the head»
(`sec:heads`, `lem:span-head`): "A cut head spans if it has a positive component from `0` to `w`.
Its upper corner is then `1/χ_C`, and otherwise zero.  Partial fractions in `h_w` determine the two
corners at each index as an unordered pair, including multiplicity."

Let `D = ∂_{h_w}` on `Frac Λ`.

* `window_corner_dichotomy`: the corner of a window block of a padded inverse is `0`, or the block
  is `fullPaddedInverse P` of a profile of span `w` (the window is one positive component).
* `chi_deriv_one`: `D χ_P = 1` for the terminal Schur complement of a profile of span `w`.
* `corner_sq`: every window corner `x` satisfies `D x = -x²`: it is `0`, or `χ_P⁻¹`.
* `pair_eq_of_sq`: if `a + b = c + d` and `D = -square` on all four, then `{a, b} = {c, d}`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon

/-! ### The arithmetic of corners -/

/-- Two pairs with equal sums and equal sums of squares are equal as unordered pairs. -/
theorem pair_eq_of_sq {F : Type*} [Field F] [CharZero F] {a b c d : F} (hs : a + b = c + d)
    (hq : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hcd : c * d = a * b := by
    have h2 : (2 : F) * (c * d) = 2 * (a * b) := by
      have e1 : (c + d) ^ 2 = (a + b) ^ 2 := by rw [hs]
      linear_combination e1 + hq
    exact mul_left_cancel₀ two_ne_zero h2
  have hprod : (a - c) * (a - d) = 0 := by
    have hb : b = c + d - a := by linear_combination hs
    subst hb
    linear_combination hcd
  rcases mul_eq_zero.mp hprod with h | h
  · left
    have : a = c := sub_eq_zero.mp h
    exact ⟨this, by linear_combination hs - this⟩
  · right
    have : a = d := sub_eq_zero.mp h
    exact ⟨this, by linear_combination hs - this⟩

/-- A derivation sends `x⁻¹` to `-x⁻¹²` when it sends `x` to `1`. -/
theorem deriv_inv_of_deriv_one {F : Type*} [Field F] (D : Derivation ℤ F F) {x : F}
    (hx : D x = 1) : D x⁻¹ = -(x⁻¹ ^ 2) := by
  rw [Derivation.leibniz_inv, hx]
  simp

/-- The corners of four heads, each `0` or the inverse of a terminal Schur complement of
derivative `1` or zero, with equal sums, form the same unordered pair. -/
theorem corner_pair_eq {F : Type*} [Field F] [CharZero F] (D : Derivation ℤ F F) {a b c d : F}
    (ha : D a = -(a ^ 2)) (hb : D b = -(b ^ 2)) (hc : D c = -(c ^ 2)) (hd : D d = -(d ^ 2))
    (hs : a + b = c + d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  refine pair_eq_of_sq hs ?_
  have := congrArg D hs
  rw [map_add, map_add, ha, hb, hc, hd] at this
  linear_combination (-1 : F) * this

/-! ### The terminal Schur complement of a profile -/

/-- `∂_{h_w} χ_P = 1` for a profile of span `w`: the terminal Schur complement is monic in `h_w`. -/
theorem chi_deriv_one {n : ℕ} (P : Profile n) {w : ℕ} (hs : Prof.span P = w)
    (D : DerOn LambdaField) (hD : serD D jtSeries = (X : PowerSeries LambdaField) ^ w) :
    D (coeff w (valueV w (hs ▸ Prof.properPaddedInverse P) jtSeries)) = 1 := by
  subst hs
  have hL := Prof.isPaddedInverse_properPaddedInverse P
  rw [partial_chi_monomial D hL le_rfl hD, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
    map_mul, Prof.unitU_zero P]
  obtain ⟨hAt, h0t, -⟩ := board_antiT hL (Prof.properPadded_zero_notMem P)
    (Prof.properPadded_last_notMem P)
  rw [constantCoeff_unitU _ _ (hAt.row_eq_zero 0 h0t)]
  simp

/-- The corner of a spanning head `fullPaddedInverse P` satisfies `D x = -x²`. -/
theorem fullPadded_corner_sq {n : ℕ} (P : Profile n) {w : ℕ} (hs : Prof.span P = w)
    (D : DerOn LambdaField) (hD : serD D jtSeries = (X : PowerSeries LambdaField) ^ w) :
    D ((hs ▸ Prof.fullPaddedInverse P) 0 (Fin.last w)) =
      -(((hs ▸ Prof.fullPaddedInverse P) 0 (Fin.last w)) ^ 2) := by
  rw [fullPadded_corner_window P hs]
  exact deriv_inv_of_deriv_one D (chi_deriv_one P hs D hD)

/-! ### The dichotomy of a window block -/

/-- **A window block has corner `0` or is a spanning head.**  A padded inverse `B` of `M_H` on the
window `[0, w]`, `w > 0`, has `B 0 w = 0`, or it is `fullPaddedInverse P` of a profile `P` of span
`w` (the selection is one positive component from `0` to `w`). -/
theorem window_corner_dichotomy {w : ℕ} (hw0 : 0 < w)
    {B : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} {C I : Finset (Fin (w + 1))}
    (hB : IsPaddedInverse (mulMat w jtSeries) B C I) :
    B 0 (Fin.last w) = 0 ∨
      ∃ (n : ℕ) (P : Profile n) (hs : Prof.span P = w), B = hs ▸ Prof.fullPaddedInverse P := by
  classical
  by_cases hz : B 0 (Fin.last w) = 0
  · exact Or.inl hz
  right
  obtain ⟨e, he⟩ := exists_sorted_pairing (padded_card_eq hB)
  obtain ⟨h0, hl, hsame⟩ := entry_ne_zero_same_comp hB e (Fin.zero_le _) hz
  have hstart : ∀ s : C, 0 < ((s : Fin (w + 1)) : ℕ) → ¬ IsStart e s := by
    intro s hs hst
    set c : C := ⟨0, h0⟩ with hc
    set c' : C := e.symm ⟨Fin.last w, hl⟩ with hc'
    have hec' : ((e c' : Fin (w + 1)) : ℕ) = w := by
      rw [hc', Equiv.apply_symm_apply]; simp
    have hsc' : ((s : Fin (w + 1)) : ℕ) ≤ ((c' : Fin (w + 1)) : ℕ) := by
      by_contra hn
      have := he c' s (by omega)
      have h2 := (e s : Fin (w + 1)).2
      omega
    have hcs : ((c : Fin (w + 1)) : ℕ) < ((s : Fin (w + 1)) : ℕ) := by simpa [hc] using hs
    have hcstart : IsStart e c := fun d hd => by simp [hc] at hd
    have h1 : compIdx e c = 1 := by
      unfold compIdx
      rw [Finset.card_eq_one]
      refine ⟨c, ?_⟩
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, -⟩
        exact Subtype.ext (Fin.ext (by simpa [hc] using hx))
      · rintro rfl
        exact ⟨le_rfl, hcstart⟩
    have h2 : 2 ≤ compIdx e c' := by
      unfold compIdx
      have hsub : ({c, s} : Finset C) ⊆ Finset.univ.filter
          (fun x : C => ((x : Fin (w + 1)) : ℕ) ≤ ((c' : Fin (w + 1)) : ℕ) ∧ IsStart e x) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with rfl | rfl
        · exact ⟨by omega, hcstart⟩
        · exact ⟨hsc', hst⟩
      have hne : c ≠ s := fun h => by rw [h] at hcs; exact lt_irrefl _ hcs
      have := Finset.card_le_card hsub
      rwa [Finset.card_pair hne] at this
    have : compIdx e c = compIdx e c' := hsame
    omega
  obtain ⟨n, P, hs, hhead, -, -⟩ := head_eq_full_of_sorted hw0 hB e he h0 hl hstart
  exact ⟨n, P, hs, hhead⟩

/-- Every window corner satisfies `D x = -x²`. -/
theorem corner_sq {w : ℕ} (hw0 : 0 < w)
    {B : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} {C I : Finset (Fin (w + 1))}
    (hB : IsPaddedInverse (mulMat w jtSeries) B C I) (D : DerOn LambdaField)
    (hD : serD D jtSeries = (X : PowerSeries LambdaField) ^ w) :
    D (B 0 (Fin.last w)) = -((B 0 (Fin.last w)) ^ 2) := by
  rcases window_corner_dichotomy hw0 hB with h | ⟨n, P, hs, hP⟩
  · rw [h]; simp
  · rw [hP]
    exact fullPadded_corner_sq P hs D hD
/-! ### The corners of the source and the mate heads -/

/-- The block of a window has corner `0`, or is the full padded inverse of a profile of span `w`. -/
def CornerDich {w : ℕ} (B : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) : Prop :=
  B 0 (Fin.last w) = 0 ∨
    ∃ (n : ℕ) (P : Profile n) (hs : Prof.span P = w), B = hs ▸ Prof.fullPaddedInverse P

/-- **The corners of the two source heads and the two mate heads form the same unordered pair.**
For a chart of a ribbon outer, the corner of the principal block at the window `t p` of the source
board `L_F` and of its turn `antiT L_F`, and of the mate board `L_H` and its turn, satisfy
`{a, b} = {c, d}`: the sum is the common sum of the `𝒦`-blocks (`head_common_sum`) and each corner
is `0` or the inverse of a terminal Schur complement of derivative one (`corner_sq`). -/
theorem source_mate_corner_data {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) {t : ℕ} (ht : t < span χ.D) (hm : Prof.span PH = Prof.span PF)
    {w : ℕ} (hwid : w = χ.ω.width) (hw0 : 0 < w) (hw : t * p + (w + 1) ≤ Prof.span PF + 1) :
    let a := blk (Prof.properPaddedInverse PF) (t * p) (t * p) (w + 1) 0 (Fin.last w)
    let b := blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (w + 1) 0 (Fin.last w)
    let c := blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (w + 1) 0 (Fin.last w)
    let d := blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (w + 1) 0
      (Fin.last w)
    ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
      CornerDich (blk (Prof.properPaddedInverse PF) (t * p) (t * p) (w + 1)) ∧
      CornerDich (blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (w + 1)) ∧
      CornerDich (blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (w + 1)) ∧
      CornerDich (blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (w + 1)) := by
  intro a b c d
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  obtain ⟨_, ⟨cF, cF', cFa, cFa'⟩, ⟨cH, cH', cHa, cHa'⟩⟩ :=
    chart_head_cuts hchart hF' hD PF PH v hFeq hS ht
  have e : t * p + χ.ω.width + 1 = t * p + (w + 1) := by omega
  rw [e] at cF' cFa' cH' cHa'
  obtain ⟨hF2, h0F2, -⟩ := board_antiT hF h0F hlF
  obtain ⟨hH2, h0H2, -⟩ := board_antiT hH h0H hlH
  obtain ⟨Dr, hDr⟩ := exists_letter_derivation w w hw0 le_rfl
  have hsum := head_common_sum hw hF hH h0F h0H hlF hlH hK cF cF' cFa cFa' cH cH' cHa cHa'
  have hUF : constantCoeff (unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hF.row_eq_zero 0 h0F)
  have hUF' : constantCoeff (unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF))
      jtSeries) = 1 := constantCoeff_unitU _ _ (hF2.row_eq_zero 0 h0F2)
  have hUH : constantCoeff (unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)
  have hUH' : constantCoeff (unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH))
      jtSeries) = 1 := constantCoeff_unitU _ _ (hH2.row_eq_zero 0 h0H2)
  have hcorner := congrFun (congrFun hsum 0) (Fin.last w)
  simp only [Matrix.add_apply] at hcorner
  rw [kOp_corner _ _ _ hUF hUF', kOp_corner _ _ _ hUF' hUF, kOp_corner _ _ _ hUH hUH',
    kOp_corner _ _ _ hUH' hUH] at hcorner
  have sqa := corner_sq hw0 (isPaddedInverse_blk hF hw cF cF') Dr hDr
  have sqb := corner_sq hw0 (isPaddedInverse_blk hF2 hw cFa cFa') Dr hDr
  have sqc := corner_sq hw0 (isPaddedInverse_blk hH hw cH cH') Dr hDr
  have sqd := corner_sq hw0 (isPaddedInverse_blk hH2 hw cHa cHa') Dr hDr
  exact ⟨corner_pair_eq Dr sqa sqb sqc sqd hcorner,
    window_corner_dichotomy hw0 (isPaddedInverse_blk hF hw cF cF'),
    window_corner_dichotomy hw0 (isPaddedInverse_blk hF2 hw cFa cFa'),
    window_corner_dichotomy hw0 (isPaddedInverse_blk hH hw cH cH'),
    window_corner_dichotomy hw0 (isPaddedInverse_blk hH2 hw cHa cHa')⟩
/-! ### Which source heads span -/

/-- The terminal Schur complement of a profile of span `w` is nonzero. -/
theorem chi_ne_zero {n : ℕ} (P : Profile n) {w : ℕ} (hw0 : 0 < w) (hs : Prof.span P = w) :
    coeff w (valueV w (hs ▸ Prof.properPaddedInverse P) jtSeries) ≠ 0 := by
  obtain ⟨Dr, hDr⟩ := exists_letter_derivation w w hw0 le_rfl
  intro h
  have := chi_deriv_one P hs Dr hDr
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- The corner of a spanning block is the inverse of the terminal Schur complement. -/
theorem corner_of_spanning {w : ℕ} {B : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    {n : ℕ} {P : Profile n} {hs : Prof.span P = w} (h : B = hs ▸ Prof.fullPaddedInverse P) :
    B 0 (Fin.last w) = (coeff w (valueV w (hs ▸ Prof.properPaddedInverse P) jtSeries))⁻¹ := by
  rw [h]
  exact fullPadded_corner_window P hs

/-- **Exactly one source head spans when the minus mate head has corner `0`.**  If the plus head of
the mate is the full padded inverse of `P` and the corner of the minus head of the mate is `0`, then
one of the two source heads is the full padded inverse of a profile with the terminal Schur
complement of `P`, and the corner of the other is `0`. -/
theorem source_corners_one_spans {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) {t : ℕ} (ht : t < span χ.D) (hm : Prof.span PH = Prof.span PF)
    {w : ℕ} (hwid : w = χ.ω.width) (hw0 : 0 < w) (hw : t * p + (w + 1) ≤ Prof.span PF + 1)
    {n : ℕ} (P : Profile n) (hs : Prof.span P = w)
    (hhead : blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (w + 1) =
      hs ▸ Prof.fullPaddedInverse P)
    (hd0 : blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (w + 1) 0 (Fin.last w) =
      0) :
    ((∃ (n' : ℕ) (PS : Profile n') (hs' : Prof.span PS = w),
        blk (Prof.properPaddedInverse PF) (t * p) (t * p) (w + 1) =
          hs' ▸ Prof.fullPaddedInverse PS ∧
        coeff w (valueV w (hs' ▸ Prof.properPaddedInverse PS) jtSeries) =
          coeff w (valueV w (hs ▸ Prof.properPaddedInverse P) jtSeries)) ∧
      blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (w + 1) 0 (Fin.last w) = 0) ∨
    (blk (Prof.properPaddedInverse PF) (t * p) (t * p) (w + 1) 0 (Fin.last w) = 0 ∧
      ∃ (n' : ℕ) (PS : Profile n') (hs' : Prof.span PS = w),
        blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (w + 1) =
          hs' ▸ Prof.fullPaddedInverse PS ∧
        coeff w (valueV w (hs' ▸ Prof.properPaddedInverse PS) jtSeries) =
          coeff w (valueV w (hs ▸ Prof.properPaddedInverse P) jtSeries)) := by
  obtain ⟨hpair, da, db, -, -⟩ :=
    source_mate_corner_data hchart hF' hD PF PH v hFeq hS ht hm hwid hw0 hw
  have hc := corner_of_spanning hhead
  have hne := inv_ne_zero (chi_ne_zero P hw0 hs)
  rw [← hc] at hne
  have key : ∀ B : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField,
      CornerDich B → B 0 (Fin.last w) =
        blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (w + 1) 0 (Fin.last w) →
      ∃ (n' : ℕ) (PS : Profile n') (hs' : Prof.span PS = w), B = hs' ▸ Prof.fullPaddedInverse PS ∧
        coeff w (valueV w (hs' ▸ Prof.properPaddedInverse PS) jtSeries) =
          coeff w (valueV w (hs ▸ Prof.properPaddedInverse P) jtSeries) := by
    intro B hB heq
    rcases hB with h0 | ⟨n', PS, hs', hPS⟩
    · exact absurd (h0 ▸ heq) (Ne.symm hne)
    · refine ⟨n', PS, hs', hPS, ?_⟩
      have h1 := corner_of_spanning hPS
      rw [h1, hc] at heq
      exact inv_injective heq
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨key _ da h1, h2.trans hd0⟩
  · exact Or.inr ⟨h1.trans hd0, key _ db h2⟩

/-- **Exactly one source head spans when the plus mate head has corner `0`.**  The mirror of
`source_corners_one_spans`: the minus head of the mate is the full padded inverse of `P'`. -/
theorem source_corners_one_spans_minus {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) {t : ℕ} (ht : t < span χ.D) (hm : Prof.span PH = Prof.span PF)
    {w : ℕ} (hwid : w = χ.ω.width) (hw0 : 0 < w) (hw : t * p + (w + 1) ≤ Prof.span PF + 1)
    {n : ℕ} (P' : Profile n) (hs' : Prof.span P' = w)
    (hheadm : blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (w + 1) =
      hs' ▸ Prof.fullPaddedInverse P')
    (hc0 : blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (w + 1) 0 (Fin.last w) = 0) :
    ((∃ (n' : ℕ) (PS : Profile n') (hs'' : Prof.span PS = w),
        blk (Prof.properPaddedInverse PF) (t * p) (t * p) (w + 1) =
          hs'' ▸ Prof.fullPaddedInverse PS ∧
        coeff w (valueV w (hs'' ▸ Prof.properPaddedInverse PS) jtSeries) =
          coeff w (valueV w (hs' ▸ Prof.properPaddedInverse P') jtSeries)) ∧
      blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (w + 1) 0 (Fin.last w) = 0) ∨
    (blk (Prof.properPaddedInverse PF) (t * p) (t * p) (w + 1) 0 (Fin.last w) = 0 ∧
      ∃ (n' : ℕ) (PS : Profile n') (hs'' : Prof.span PS = w),
        blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (w + 1) =
          hs'' ▸ Prof.fullPaddedInverse PS ∧
        coeff w (valueV w (hs'' ▸ Prof.properPaddedInverse PS) jtSeries) =
          coeff w (valueV w (hs' ▸ Prof.properPaddedInverse P') jtSeries)) := by
  obtain ⟨hpair, da, db, -, -⟩ :=
    source_mate_corner_data hchart hF' hD PF PH v hFeq hS ht hm hwid hw0 hw
  have hd := corner_of_spanning hheadm
  have hne := inv_ne_zero (chi_ne_zero P' hw0 hs')
  rw [← hd] at hne
  have key : ∀ B : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField,
      CornerDich B → B 0 (Fin.last w) =
        blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (w + 1) 0 (Fin.last w) →
      ∃ (n' : ℕ) (PS : Profile n') (hs'' : Prof.span PS = w), B = hs'' ▸ Prof.fullPaddedInverse PS ∧
        coeff w (valueV w (hs'' ▸ Prof.properPaddedInverse PS) jtSeries) =
          coeff w (valueV w (hs' ▸ Prof.properPaddedInverse P') jtSeries) := by
    intro B hB heq
    rcases hB with h0 | ⟨n', PS, hs'', hPS⟩
    · exact absurd (h0 ▸ heq) (Ne.symm hne)
    · refine ⟨n', PS, hs'', hPS, ?_⟩
      have h1 := corner_of_spanning hPS
      rw [h1, hd] at heq
      exact inv_injective heq
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h1.trans hc0, key _ db h2⟩
  · exact Or.inl ⟨key _ da h1, h2.trans hc0⟩

/-- The corner of the minus head at the window `a` is the corner of the plus head at the reflected
window `a'`: `antiT` reverses the window and fixes the corner. -/
theorem minus_corner_eq_plus_reflected {m w a a' : ℕ}
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (h : a' + (w + 1) + a = m + 1) :
    blk (antiT L) a a (w + 1) 0 (Fin.last w) = blk L a' a' (w + 1) 0 (Fin.last w) := by
  rw [blk_antiT L h, antiT_apply, Fin.rev_last, Fin.rev_zero]

/-- **The terminal Schur complements of the two mate heads agree iff the plus corners at the two
reflected windows agree.**  If the plus head at the window `a` is the full padded inverse of `P`, the
minus head at `a` is that of `P'`, and the plus heads at `a` and at the reflected window `a'` have
the same corner, then `χ_P = χ_{P'}`. -/
theorem chieq_of_reflected_corner {m w a a' : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} (h : a' + (w + 1) + a = m + 1)
    {n n' : ℕ} (P : Profile n) (P' : Profile n') (hs : Prof.span P = w) (hs' : Prof.span P' = w)
    (hP : blk L a a (w + 1) = hs ▸ Prof.fullPaddedInverse P)
    (hP' : blk (antiT L) a a (w + 1) = hs' ▸ Prof.fullPaddedInverse P')
    (hc : blk L a a (w + 1) 0 (Fin.last w) = blk L a' a' (w + 1) 0 (Fin.last w)) :
    coeff w (valueV w (hs ▸ Prof.properPaddedInverse P) jtSeries) =
      coeff w (valueV w (hs' ▸ Prof.properPaddedInverse P') jtSeries) := by
  have e1 := corner_of_spanning hP
  have e2 := corner_of_spanning hP'
  rw [minus_corner_eq_plus_reflected L h, ← hc, e1] at e2
  exact inv_injective e2

/-- **Both source heads span when both mate heads span.**  If both heads of the mate are full
padded inverses (of `P`, `P'`), both source heads are full padded inverses of profiles whose
terminal Schur complements are those of `P` and `P'`, in one order or the other. -/
theorem source_corners_both_span {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) {t : ℕ} (ht : t < span χ.D) (hm : Prof.span PH = Prof.span PF)
    {w : ℕ} (hwid : w = χ.ω.width) (hw0 : 0 < w) (hw : t * p + (w + 1) ≤ Prof.span PF + 1)
    {n n' : ℕ} (P : Profile n) (P' : Profile n') (hs : Prof.span P = w) (hs' : Prof.span P' = w)
    (hhead : blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (w + 1) =
      hs ▸ Prof.fullPaddedInverse P)
    (hheadm : blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (w + 1) =
      hs' ▸ Prof.fullPaddedInverse P') :
    ∃ (m₁ m₂ : ℕ) (S₁ : Profile m₁) (S₂ : Profile m₂) (h₁ : Prof.span S₁ = w)
      (h₂ : Prof.span S₂ = w),
      blk (Prof.properPaddedInverse PF) (t * p) (t * p) (w + 1) = h₁ ▸ Prof.fullPaddedInverse S₁ ∧
      blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (w + 1) =
        h₂ ▸ Prof.fullPaddedInverse S₂ ∧
      ((coeff w (valueV w (h₁ ▸ Prof.properPaddedInverse S₁) jtSeries) =
          coeff w (valueV w (hs ▸ Prof.properPaddedInverse P) jtSeries) ∧
        coeff w (valueV w (h₂ ▸ Prof.properPaddedInverse S₂) jtSeries) =
          coeff w (valueV w (hs' ▸ Prof.properPaddedInverse P') jtSeries)) ∨
      (coeff w (valueV w (h₁ ▸ Prof.properPaddedInverse S₁) jtSeries) =
          coeff w (valueV w (hs' ▸ Prof.properPaddedInverse P') jtSeries) ∧
        coeff w (valueV w (h₂ ▸ Prof.properPaddedInverse S₂) jtSeries) =
          coeff w (valueV w (hs ▸ Prof.properPaddedInverse P) jtSeries))) := by
  obtain ⟨hpair, da, db, -, -⟩ :=
    source_mate_corner_data hchart hF' hD PF PH v hFeq hS ht hm hwid hw0 hw
  have hc := corner_of_spanning hhead
  have hd := corner_of_spanning hheadm
  have key : ∀ (B : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField),
      CornerDich B → ∀ {m' : ℕ} (Q : Profile m') (hq : Prof.span Q = w),
      B 0 (Fin.last w) = (coeff w (valueV w (hq ▸ Prof.properPaddedInverse Q) jtSeries))⁻¹ →
      ∃ (m₁ : ℕ) (S : Profile m₁) (h₁ : Prof.span S = w), B = h₁ ▸ Prof.fullPaddedInverse S ∧
        coeff w (valueV w (h₁ ▸ Prof.properPaddedInverse S) jtSeries) =
          coeff w (valueV w (hq ▸ Prof.properPaddedInverse Q) jtSeries) := by
    intro B hB m' Q hq heq
    rcases hB with h0 | ⟨n₁, PS, hs₁, hPS⟩
    · exact absurd (h0 ▸ heq) (Ne.symm (inv_ne_zero (chi_ne_zero Q hw0 hq)))
    · refine ⟨n₁, PS, hs₁, hPS, ?_⟩
      rw [corner_of_spanning hPS] at heq
      exact inv_injective heq
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨m₁, S₁, k₁, e₁, x₁⟩ := key _ da P hs (h1.trans hc)
    obtain ⟨m₂, S₂, k₂, e₂, x₂⟩ := key _ db P' hs' (h2.trans hd)
    exact ⟨m₁, m₂, S₁, S₂, k₁, k₂, e₁, e₂, Or.inl ⟨x₁, x₂⟩⟩
  · obtain ⟨m₁, S₁, k₁, e₁, x₁⟩ := key _ da P' hs' (h1.trans hd)
    obtain ⟨m₂, S₂, k₂, e₂, x₂⟩ := key _ db P hs (h2.trans hc)
    exact ⟨m₁, m₂, S₁, S₂, k₁, k₂, e₁, e₂, Or.inr ⟨x₁, x₂⟩⟩

end SkewRestorationClock.Operators
