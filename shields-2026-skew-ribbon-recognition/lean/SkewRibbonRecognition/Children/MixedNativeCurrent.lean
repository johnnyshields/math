/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.NativeFold
import SkewRibbonRecognition.Cofaces.BaseSupport
import SkewRibbonRecognition.Completion.MixedShapeBranch
import SkewRibbonRecognition.Cofaces.MixedValueRow
/-!
# Native rows at a mixed finite comparison

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-native`.

The native row closure and its gcd consequences in `ph:mixed-native` are independent of the
mixed denominator matrix. In particular no denominator reader is needed.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied Comparison

/-- The row part of `ph:mixed-native`, on the whole current of the actual mixed landing. -/
theorem mixed_native_rows_of_current {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L) (hc : L.μ.case = .d) :
    let r := L.μ.period.toNat
    let B := mixRowSet L.μ.E r
    let g := Int.gcd (r : ℤ) L.δ
    ShiftClosedOn B r L.δ (fun _ => True) ∧ FullOrEmptyAll B g r ∧
      2 ≤ g ∧ g < r ∧ ¬ g ∣ L.μ.width := by
  classical
  dsimp only
  let μ := L.μ
  let r := μ.period.toNat
  let v := μ.width
  let B := mixRowSet μ.E r
  have hl : μ.IsLegal := L.legal
  have hW : μ.W.Nonempty := nonempty_of_mixed hl (Or.inr hc)
  obtain ⟨s, t, hph⟩ := (show μ.IsLegalNonempty from ⟨hl, hW⟩).exists_phases
  have hph' : μ.HasPhases s t := Or.inr ⟨hW, hph⟩
  have hJ : IsConnectedSkew μ.E := hl.1.1
  have hEc : IsConnectedSkew L.E := hl.isConnectedSkew_compose L.connV
  obtain ⟨hr1, hsp⟩ := period_span hl
  obtain ⟨-, -, _, hv⟩ := mixed_phases hl hc hph'
  have hrz : (r : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  have hr := hl.2.2.1.2
  have hvr : v < r := by change (μ.width : ℤ) < μ.period at hr; dsimp [v]; omega
  have hw : L.w < r := by
    have hw' : (L.w : ℤ) < μ.period := L.w_lt
    omega
  have hv0 : 0 < v := by dsimp [v]; omega
  have hδ : L.δ = (v : ℤ) - L.w := rfl
  have hspanJ : (span μ.E : ℤ) = (r : ℤ) + v := by rw [hrz, hsp]
  have hspanE : (span L.E : ℤ) = (L.M : ℤ) * r + v := by
    rw [hrz]
    exact MarkedInner.span_compose L.connV hl
  have hM : 2 ≤ L.M := le_trans (by decide) L.span_ge
  have hMpos : (1 : ℤ) ≤ L.M := by omega
  have hMr : ((L.M - 1) * r : ℕ) = ((L.M : ℤ) - 1) * r := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  have hMr0 : 0 ≤ ((L.M : ℤ) - 1) * r := mul_nonneg (by omega) (by omega)
  have hrM : (r : ℤ) ≤ (L.M : ℤ) * r := by nlinarith
  have hs0 : 0 ≤ s := by have := hph.1; omega
  have ht0 := hph.2.2.1
  lift s to ℕ using hs0
  lift t to ℕ using ht0
  obtain ⟨_, _, _, hκ⟩ := landing_listing_facts hc hph'
  simp only [Int.toNat_natCast] at hκ
  obtain ⟨ht0, hts, hsv, _⟩ := mixed_phases hl hc hph'
  have hscol : (s : ℤ) ∈ nativeCols μ t := by
    refine Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr ⟨?_, by omega⟩⟩
    exact (mem_betaY_iff_Yw hJ _).mpr ⟨by omega, by omega, (mixed_slots hl hc hph').1⟩
  obtain ⟨σ, hσ⟩ := (hκ s).mp hscol
  have hsh := mixedShape_of_current hb hcur hc hph' σ hσ
  have hsupp := landing_base_hsupp_lists hc hph' (by simpa using hσ)
  simp only [Int.toNat_natCast] at hsupp
  have hmates := mates_of_ctx hb
  have hB (x : ℕ) : x ∈ B ↔ 0 < x ∧ x < r ∧ (x : ℤ) ∈ betaX μ.E := by
    change x ∈ mixRowSet μ.E r ↔ _
    rw [mem_mixRowSet_iff hJ (by omega)]
    exact ⟨fun ⟨hx, hx0, hX⟩ => ⟨hx0, hx, hX⟩, fun ⟨hx0, hx, hX⟩ => ⟨hx, hx0, hX⟩⟩
  have hXh (x : ℤ) (hx : 0 ≤ x) (hxv : x ≤ v) :
      x ∈ betaX μ.E ↔ (r : ℤ) + x ∈ betaX μ.E := by
    rw [mem_betaX_iff_Xw hJ, mem_betaX_iff_Xw hJ, hrz,
      mixed_Xw_high hl hc hph' hx (by exact hxv)]
    constructor
    · rintro ⟨_, _, h⟩
      exact ⟨by omega, by omega, h⟩
    · rintro ⟨_, _, h⟩
      have hxne : x ≠ 0 := fun h0 => by rw [h0, Xw_zero] at h; omega
      exact ⟨by omega, by omega, h⟩
  have hclosed := native_rows_shiftClosed (XJ := betaX μ.E) (XE := betaX L.E)
    (M := L.M) (𝓑 := B) (r := r) (v := v) (w := L.w) (δ := L.δ)
    hvr hv0 hw L.w_ne hδ hM hB (fun _ hx => betaX_pos hx)
    (by rw [Nat.cast_add, ← hspanJ]; exact span_mem_betaX hJ) hXh
    (by
      intro x hx hxn
      rw [hMr, mem_betaX_iff_wordB hEc (by linarith) (by push_cast at hxn; linarith),
        mem_betaX_iff_wordB hJ (by omega) (by push_cast at hxn; omega)]
      have hwin := hl.words_compose_last L.connV
        (k := ((L.M : ℤ) - 1) * r + x) (by
          change ((L.M : ℤ) - 1) * μ.period + μ.width + 1 ≤ _
          rw [← hrz]; linarith) (by
          change _ ≤ (span L.E : ℤ) - 1
          rw [hspanE]; push_cast at hxn; linarith)
      have hL : L.M = span L.V := rfl
      rw [← hrz, ← hL, show ((L.M : ℤ) - 1) * r + x - ((L.M : ℤ) - 1) * r = x by ring] at hwin
      change wordB (μ.compose L.V) (((L.M : ℤ) - 1) * r + x) = 1 ↔ wordB μ.E x = 1
      rw [hwin.2])
    (by
      intro x hx hx0 hxw
      have hm := hmates.1 x hx hx0 hxw
      change ((span L.E : ℤ) - L.w) + x ∈ betaX L.E at hm
      rw [hspanE] at hm
      convert hm using 1
      push_cast; rw [hδ]; ring)
    (by
      intro x hx hxr
      rw [mem_betaX_iff_wordB hEc (by omega) (by rw [hspanE]; linarith),
        mem_betaX_iff_wordB hJ (by omega) (by omega)]
      rw [show wordB L.E x = wordB μ.E x from
        hl.wordB_compose_first L.connV (by omega) (by omega)])
    (by
      intro i hvi hin _ htn hi hrow
      push_cast at hin htn
      have hI : i < (span L.μ.E : ℤ) := by
        change i < (span μ.E : ℤ)
        rw [hspanJ]
        exact hin
      have hT : i - L.δ < (span L.μ.E : ℤ) := by
        change i - L.δ < (span μ.E : ℤ)
        rw [hspanJ]
        exact htn
      exact hsupp _ hrow hT (hsh.1 i hvi hI hi hT))
  have hvB : v ∈ B := (hB v).2 ⟨hv0, hvr, (hXh v (by omega) le_rfl).mpr (by
    rw [← hspanJ]; exact span_mem_betaX hJ)⟩
  have hδnd : ¬ (r : ℤ) ∣ L.δ := by
    rintro ⟨k, hk⟩
    have hr0 : (0 : ℤ) < r := by omega
    have hn : L.w ≠ v := L.w_ne
    rcases lt_trichotomy k 0 with hk0 | rfl | hk0
    · have : (r : ℤ) * k ≤ -(r : ℤ) := by nlinarith
      omega
    · simp at hk; omega
    · have : (r : ℤ) ≤ (r : ℤ) * k := by nlinarith
      omega
  have hBlt (x : ℕ) (hx : x ∈ B) : x < r := ((hB x).mp hx).2.1
  have hr0 : 0 < r := Nat.zero_lt_of_lt hvr
  exact ⟨hclosed, fullOrEmptyAll_of_shiftClosed hBlt hr0 rfl hclosed,
    gcd_facts hBlt hr0 rfl hclosed (fun h => Nat.not_lt_zero _ ((hB 0).mp h).1) hvB hδnd⟩

end SkewRibbonRecognition
