-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/ActualFlags.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/ActualFlags.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/ActualFlags.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.ActualSeam
import SkewRibbonRecognition.Comparison.MateImplications

/-!
# The flag conditions of the live crossing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:ordinary-flags`, and the live crossing in the proof of
`ph:finite-block`): "An apparent wrapped row at `k = a - 1` would have phase `b < w`; `ph:UM` would
force the input `i` to be a present finer row, contrary to its availability."

These are the flag-shape premises of `actual_pulse_crossing` and `actual_pulse_crossing_two`,
derived from the actual flags of the landing.

* `ordinary_s_not_mem_betaX`: at an ordinary finer the returned phase `s` is not a row of `J`
  (`X_J ∩ [0, r) = X_W \ {s} ⊔ B₋`), so no native row has phase `s` (`hsB`).
* `mem_betaX_compose_of_lt`: below the period, the rows of the source `E = V ∘_μ J` are those
  of `J`.
* `mate_row_mem`: with the mate implications `ph:UM` of `E`, a row `0 < b < w` of `J` has its
  mate `r + δ + b` again a row of `J`; this is the neutral cancellation: the neutral numerator
  meets a raised fixed row only at a finer row, where its coefficient is zero.
* `mem_landingRows`, `landingRows_ne_phase`, `landingRows_wrap`: the same on the native row list
  `B₀ = X_J ∩ (0, r)` of the landing chart.
* `mixed_resp_iff`: the response clause of `MixedZeroReaders` (a field and a response nonzero at
  every row and zero at every shifted available input) is equivalent to the flag statement that
  no shifted available input is a row.
* `wrap_excluded`: with the mate implications `ph:UM` of `E`, an available input `i` never meets
  the wrapped row: `i - δ ≠ r + b` for every row `0 < b < r` of `J` (`hwrap`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

/-- **`ph:ordinary-flags`, the returned phase.**  For a legal marked inner of case (a) with phases
`(s, t)`, `s` is not a row of the finer. -/
theorem ordinary_s_not_mem_betaX {μ : MarkedInner} (hμ : μ.IsLegal) {s t : ℤ}
    (hph : μ.HasPhases s t) (hc : μ.case = .a) : s ∉ betaX μ.E := by
  intro hs
  have hE := hμ.1.1
  obtain ⟨h1, h2, h3⟩ := (mem_betaX_iff_Xw hE s).1 hs
  have hp := hμ.compose_ports hph cell1_connected 0 le_rfl (by rw [span_cell1]; omega)
  rw [cell1, MarkedInner.compose_singleton', hc] at hp
  simp only [portDecode, zero_mul, zero_add, Prod.mk.injEq, Xw_zero] at hp
  rw [Xw_translate hE _ h1 h2, h3] at hp
  exact absurd hp.1 (by norm_num)

/-- Below the period, the rows of the source `μ ∘ V` are the rows of the finer. -/
theorem mem_betaX_compose_of_lt {μ : MarkedInner} (hμ : μ.IsLegal) {V : Diagram}
    (hV : IsConnectedSkew V) {b : ℤ} (hb : b ∈ betaX μ.E) (hbr : b < μ.period) :
    b ∈ betaX (μ.compose V) := by
  have hE := hμ.1.1
  have hC := hμ.isConnectedSkew_compose hV
  obtain ⟨h1, h2, h3⟩ := (mem_betaX_iff_Xw hE b).1 hb
  have hN := MarkedInner.span_compose hV hμ
  have hsV := span_pos hV
  have hw : (0 : ℤ) ≤ μ.width := by positivity
  have hbC : b < (span (μ.compose V) : ℤ) := by rw [hN]; nlinarith
  obtain ⟨-, hsp⟩ := period_span hμ
  refine mem_betaX_of_Xw hC h1 hbC.le ?_
  rw [Xw_of_mem h1 hbC, hμ.wordB_compose_first hV h1 (by omega), ← Xw_of_mem h1 (by omega), h3]

/-- **The mate of a low row is a finer row** (proof of `ph:finite-block`, neutral cancellation).
At a landing whose source `E` satisfies the mate implications `ph:UM`, a row `0 < b < w` of `J`
below the period has its mate `r + δ + b` again a row of `J`. -/
theorem mate_row_mem (L : LandingData) (hM : Mates L.E L.w L.Q) {b : ℤ} (hb : b ∈ betaX L.μ.E)
    (hbr : b < L.μ.period) (hbw : b < L.w) : L.μ.period + L.δ + b ∈ betaX L.μ.E := by
  have hμ := L.legal
  have hJ := hμ.1.1
  have hV := L.connV
  obtain ⟨hr, hspJ⟩ := period_span hμ
  have hb1 := ((mem_betaX_iff_Xw hJ b).1 hb).1
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hMV := L.span_ge
  have hbE : b ∈ betaX L.E := mem_betaX_compose_of_lt hμ hV hb hbr
  have hQb := hM.1 b hbE (by omega) hbw
  have hEc : IsConnectedSkew L.E := hμ.isConnectedSkew_compose hV
  have hN : (span L.E : ℤ) = (span L.V : ℤ) * L.μ.period + L.μ.width :=
    MarkedInner.span_compose hV hμ
  have hQ : L.Q = (span L.E : ℤ) - L.w := rfl
  have hpos : L.Q + b = ((span L.V : ℤ) - 1) * L.μ.period + (L.μ.period + L.δ + b) := by
    rw [hQ, hN, hδ]; ring
  have hmul : ((span L.V : ℤ) - 1) * L.μ.period = (span L.V : ℤ) * L.μ.period - L.μ.period := by
    ring
  obtain ⟨hq1, hq2, hq3⟩ := (mem_betaX_iff_Xw hEc _).1 hQb
  have hwr := L.w_lt
  have hlt : L.Q + b < (span L.E : ℤ) := by rw [hQ]; linarith
  rw [Xw_of_mem hq1 hlt] at hq3
  have hlo : ((span L.V : ℤ) - 1) * L.μ.period + L.μ.width + 1 ≤ L.Q + b := by
    rw [hpos, hδ]; linarith
  have hlast := (hμ.words_compose_last hV (k := L.Q + b) hlo
    (by unfold LandingData.E at hlt; linarith)).2
  unfold LandingData.E at hq3
  rw [hlast, show L.Q + b - ((span L.V : ℤ) - 1) * L.μ.period = L.μ.period + L.δ + b by
    rw [hpos]; ring] at hq3
  have hiN : L.μ.period + L.δ + b < (span L.μ.E : ℤ) := by rw [hspJ, hδ]; linarith
  have hi1 : 1 ≤ L.μ.period + L.δ + b := by rw [hδ]; linarith
  exact mem_betaX_of_Xw hJ hi1 hiN.le (by rw [Xw_of_mem hi1 hiN, hq3])

/-- **The wrapped row is excluded** (proof of `ph:finite-block`).  At a landing whose source `E`
satisfies the mate implications `ph:UM`, an available numerator input `i` (a missing row of `J`
in `(v, N_J)`) never meets the wrapped row: `i - δ ≠ r + b` for every row `b < r` of `J`. -/
theorem wrap_excluded (L : LandingData) (hM : Mates L.E L.w L.Q) {i : ℤ}
    (hi : i ∈ availableRows L.μ.E L.μ.width) {b : ℤ} (hb : b ∈ betaX L.μ.E)
    (hbr : b < L.μ.period) : i - L.δ ≠ L.μ.period + b := by
  intro h
  unfold availableRows at hi
  rw [Finset.mem_filter, Finset.mem_Ioo] at hi
  obtain ⟨⟨hiv, hiN⟩, hiX⟩ := hi
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  obtain ⟨-, hspJ⟩ := period_span L.legal
  have hbw : b < L.w := by rw [hδ] at h; omega
  apply hiX
  convert mate_row_mem L hM hb hbr hbw using 1
  omega

/-- **The response clause of the mixed readers is a flag statement.**  A field `K` and a response
`resp : ℤ → K` nonzero at every row of `J` below `N_J` and zero at `i - δ` for every available
input `i` with `i - δ < N_J` exist exactly when no such `i - δ` is a row of `J`: the nonvanishing
clause is met by the indicator of the rows, and conversely forces the vanishing clause onto the
flags. -/
theorem mixed_resp_iff (J : Diagram) (v : ℕ) (δ : ℤ) :
    (∃ (K : Type) (_ : Field K) (resp : ℤ → K),
        (∀ x ∈ betaX J, x < (span J : ℤ) → resp x ≠ 0) ∧
        ∀ i : ℤ, (v : ℤ) < i → i < (span J : ℤ) → i ∉ betaX J → i - δ < (span J : ℤ) →
          resp (i - δ) = 0) ↔
      ∀ i : ℤ, (v : ℤ) < i → i < (span J : ℤ) → i ∉ betaX J → i - δ < (span J : ℤ) →
        i - δ ∉ betaX J := by
  classical
  constructor
  · rintro ⟨K, _, resp, hne, hz⟩ i h1 h2 h3 h4 hx
    exact hne _ hx h4 (hz i h1 h2 h3 h4)
  · intro h
    refine ⟨ℚ, inferInstance, fun x => if x ∈ betaX J then 1 else 0, fun x hx _ => ?_,
      fun i h1 h2 h3 h4 => ?_⟩
    · simp [hx]
    · simp [h i h1 h2 h3 h4]

/-- Every entry of the native row list of a landing is a row of the finer below the period. -/
theorem mem_landingRows {L : LandingData} {x : ℤ} (hx : x ∈ landingRows L) :
    x ∈ betaX L.μ.E ∧ x < L.μ.period := by
  have hμ := L.legal
  obtain ⟨hr, hsp⟩ := period_span hμ
  unfold landingRows at hx
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
  unfold SkewGluing.FoldSupplied.mixRowSet at hk
  rw [Finset.mem_filter, Finset.mem_range] at hk
  obtain ⟨hkr, hk1, hkB⟩ := hk
  have hkr' : (k : ℤ) < L.μ.period := by
    have := Int.toNat_of_nonneg (show (0 : ℤ) ≤ L.μ.period by omega); omega
  refine ⟨mem_betaX_of_Xw hμ.1.1 (by exact_mod_cast hk1) (by omega) ?_, hkr'⟩
  rw [Xw_of_mem (by exact_mod_cast hk1) (by omega)]
  exact_mod_cast hkB

/-- **`hsB` on the landing.**  At an ordinary finer no entry of the native row list has the
returned phase `s`. -/
theorem landingRows_ne_phase {L : LandingData} {s t : ℤ} (hph : L.μ.HasPhases s t)
    (hc : L.μ.case = .a) {x : ℤ} (hx : x ∈ landingRows L) : x ≠ s := by
  rintro rfl
  exact ordinary_s_not_mem_betaX L.legal hph hc (mem_landingRows hx).1

/-- **`hwrap` on the landing.**  An available input never meets the wrapped row of an entry of the
native row list. -/
theorem landingRows_wrap (L : LandingData) (hM : Mates L.E L.w L.Q) {i : ℤ}
    (hi : i ∈ availableRows L.μ.E L.μ.width) {x : ℤ} (hx : x ∈ landingRows L) :
    i - L.δ ≠ L.μ.period + x :=
  wrap_excluded L hM hi (mem_landingRows hx).1 (mem_landingRows hx).2

end SkewRibbonRecognition.Comparison
