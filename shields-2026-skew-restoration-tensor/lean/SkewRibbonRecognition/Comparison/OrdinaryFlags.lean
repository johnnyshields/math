-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/OrdinaryFlags.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/OrdinaryFlags.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/OrdinaryFlags.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.ActualSupport
import SkewRibbonRecognition.Endpoints.BitsBetas
import SkewGluing.Decoder.Native
import SkewGluing.FoldSupplied.MixedChart
import SkewRibbonRecognition.Comparison.TwoCopyWords

/-!
# The ordinary flags of the finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:ordinary-flags`):
`X_J = (r + X_W) ⊔ B_- ⊔ (X_W \ {s})`, `Y_J = (r + (Y_W \ {t})) ⊔ C_- ⊔ Y_W`, with
`B_-, C_- ⊂ (v, r)`.

Composing the finer `J = μ.E` of a legal marked inner with a single cell reproduces `J` up to
translation, and both words of the composite have period `r` away from the variable residues
(`IsLegal.periodExcept_both`).  So a position `0 < x < v` of `J` and its mate `r + x` carry the same
row bit unless `x = s`, and the same column bit unless `x = t` (`ordinary_row_mate`,
`ordinary_col_mate`).  With `r + s ∈ X_J` (`ordinary_rs_mem_betaX`) and `N_J = r + v ∈ X_J`, this
is the row half of the flags at every position up to `v`; the column half adds `0 ∈ Y_J`.

`ordinary_list_flags` reads these off the native lists `B₀ ⊆ X_J ∩ (0, r)` and
`C₀ ⊇ (Y_J ∩ [0, r)) \ {t}`, in the form consumed by `neutral_keyed_two_wave`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

variable {μ : MarkedInner}

/-- The closed row and column words of the finer agree at `x` and `x + r` for `0 < x < v` off the
variable residues. -/
theorem finer_period (hμ : μ.IsLegal) {s t : ℤ} (hph : μ.HasPhases s t) {x : ℤ} (h1 : 1 ≤ x)
    (h2 : x < μ.width) :
    (x % μ.period ∉ holesB μ.case s t → wordB μ.E x = wordB μ.E (x + μ.period)) ∧
      (x % μ.period ∉ holesA μ.case s t → wordA μ.E x = wordA μ.E (x + μ.period)) := by
  obtain ⟨hr, hsp⟩ := period_span hμ
  have hE := hμ.1.1
  have hP := hμ.periodExcept_both hph cell1_connected
  have hC : μ.compose cell1 = translate (μ.origin {(0, 0)} (0, 0)) μ.E := by
    rw [cell1, MarkedInner.compose_singleton']
  have hspC : (span (μ.compose cell1) : ℤ) = μ.period + μ.width := by
    rw [MarkedInner.span_compose cell1_connected hμ, span_cell1]; ring
  have hrnat : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  have hmem : x ∈ Finset.Icc (1 : ℤ) (((span (μ.compose cell1) - 1 : ℕ) : ℤ) -
      (μ.period.toNat : ℕ)) := by
    rw [Finset.mem_Icc, hrnat]
    have : ((span (μ.compose cell1) - 1 : ℕ) : ℤ) = μ.period + μ.width - 1 := by
      have := span_pos (hμ.isConnectedSkew_compose cell1_connected)
      push_cast [Nat.cast_sub (by omega : 1 ≤ span (μ.compose cell1))]
      omega
    omega
  have hw : ∀ k, 1 ≤ k → k < μ.period + μ.width →
      wordB (μ.compose cell1) k = wordB μ.E k ∧ wordA (μ.compose cell1) k = wordA μ.E k := by
    intro k hk1 hk2
    have e1 := Xw_translate hE (μ.origin {(0, 0)} (0, 0)) hk1 (by omega)
    have e2 := Yw_translate hE (μ.origin {(0, 0)} (0, 0)) hk1 (by omega)
    rw [← hC, Xw_of_mem hk1 (by omega), Xw_of_mem hk1 (by omega)] at e1
    rw [← hC, Yw_of_mem hk1 (by omega), Yw_of_mem hk1 (by omega)] at e2
    exact ⟨e1, e2⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := hP.2 x hmem (by rwa [hrnat])
    rw [hrnat, (hw x h1 (by omega)).1, (hw (x + μ.period) (by omega) (by omega)).1] at this
    exact this
  · have := hP.1 x hmem (by rwa [hrnat])
    rw [hrnat, (hw x h1 (by omega)).2, (hw (x + μ.period) (by omega) (by omega)).2] at this
    exact this

/-- **The row mates of the ordinary flags.**  In case (a), for `0 < x < v`, `x ≠ s`: `x ∈ X_J` iff
`r + x ∈ X_J`. -/
theorem ordinary_row_mate (hμ : μ.IsLegal) {s t : ℤ} (hph : μ.HasPhases s t)
    (hc : μ.case = .a) {x : ℤ} (h1 : 1 ≤ x) (h2 : x < μ.width) (hxs : x ≠ s) :
    x ∈ betaX μ.E ↔ μ.period + x ∈ betaX μ.E := by
  obtain ⟨hr, hsp⟩ := period_span hμ
  have hnar := hμ.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hE := hμ.1.1
  have hxr : x % μ.period = x := Int.emod_eq_of_lt (by omega) (by omega)
  have h := (finer_period hμ hph h1 h2).1 (by rw [hc, hxr]; simpa [holesB] using hxs)
  rw [Endpoints.wordB_eq_betaX hE h1 (by omega),
    Endpoints.wordB_eq_betaX hE (by omega) (by omega), add_comm x] at h
  constructor
  · intro hx; simp only [hx, ite_true] at h; by_contra hn; simp only [hn, ite_false] at h; exact one_ne_zero h
  · intro hx; simp only [hx, ite_true] at h; by_contra hn; simp only [hn, ite_false] at h; exact zero_ne_one h

/-- **The column mates of the ordinary flags.**  In case (a), for `0 < x < v`, `x ≠ t`: `x ∈ Y_J`
iff `r + x ∈ Y_J`. -/
theorem ordinary_col_mate (hμ : μ.IsLegal) {s t : ℤ} (hph : μ.HasPhases s t)
    (hc : μ.case = .a) {x : ℤ} (h1 : 1 ≤ x) (h2 : x < μ.width) (hxt : x ≠ t) :
    x ∈ betaY μ.E ↔ μ.period + x ∈ betaY μ.E := by
  obtain ⟨hr, hsp⟩ := period_span hμ
  have hnar := hμ.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hE := hμ.1.1
  have hxr : x % μ.period = x := Int.emod_eq_of_lt (by omega) (by omega)
  have h := (finer_period hμ hph h1 h2).2 (by rw [hc, hxr]; simpa [holesA] using hxt)
  rw [Endpoints.wordA_eq_betaY hE h1 (by omega),
    Endpoints.wordA_eq_betaY hE (by omega) (by omega), add_comm x] at h
  constructor
  · intro hx; simp only [hx, ite_true] at h; by_contra hn; simp only [hn, ite_false] at h; exact one_ne_zero h
  · intro hx; simp only [hx, ite_true] at h; by_contra hn; simp only [hn, ite_false] at h; exact zero_ne_one h

/-- **`r + t` is not a column of the finer in case (a).** -/
theorem ordinary_rt_not_mem_betaY (hμ : μ.IsLegal) {s t : ℤ} (hph : μ.HasPhases s t)
    (hc : μ.case = .a) : μ.period + t ∉ betaY μ.E := by
  have hp := port_one hμ hph
  rw [hc] at hp
  simp only [portDecode, Prod.mk.injEq, one_mul] at hp
  obtain ⟨hr, hsp⟩ := period_span hμ
  obtain ⟨-, -, ht0, htw⟩ := hasPhases_bounds hph
  exact not_mem_betaY_of_Yw hμ.1.1 (by omega) (by omega) hp.2

/-- **The ordinary flags in list form.**  For a legal case-(a) inner of period `r`, width `v` and
phases `(s, t)`, with native rows `B₀` among the rows of `J` in `(0, r)` and native columns `C₀`
covering the columns of `J` in `[0, r)` other than `t`: every native row is a row, its mate below
the width is a row, every column below `r` other than `t` is native, every column `r + y` with
`y < v` has `y` native and at most `v`, and `r + t` is not a column. -/
theorem ordinary_list_flags (hμ : μ.IsLegal) {s t : ℕ} (hph : μ.HasPhases s t)
    (hc : μ.case = .a) {r v : ℕ} (hr : (r : ℤ) = μ.period) (hv : (v : ℤ) = μ.width) {k : ℕ}
    (B₀ C₀ : Fin k → ℕ) (hBm : ∀ b, B₀ b ∈ FoldSupplied.mixRowSet μ.E r)
    (hCm : ∀ y ∈ (FoldSupplied.nativeColSet μ.E r).erase t, ∃ c, C₀ c = y)
    (hCv : ∀ c, C₀ c < r) (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) :
    (∀ b, ((B₀ b : ℕ) : ℤ) ∈ betaX μ.E) ∧
    (∀ b, B₀ b ≤ v → ((r + B₀ b : ℕ) : ℤ) ∈ betaX μ.E) ∧
    (∀ y : ℕ, y < r → y ≠ t → (y : ℤ) ∈ betaY μ.E → ∃ c, C₀ c = y) ∧
    (∀ y : ℕ, y < v → ((r + y : ℕ) : ℤ) ∈ betaY μ.E → ∃ c, C₀ c = y ∧ C₀ c ≤ v) ∧
    ((r + t : ℕ) : ℤ) ∉ betaY μ.E := by
  obtain ⟨hr1, hsp⟩ := period_span hμ
  have hnar := hμ.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hs0, hsw, ht0, htw⟩ := hasPhases_bounds hph
  have hE := hμ.1.1
  have hrow : ∀ b, 1 ≤ B₀ b ∧ B₀ b < r ∧ ((B₀ b : ℕ) : ℤ) ∈ betaX μ.E := by
    intro b
    have h := hBm b
    simp only [FoldSupplied.mixRowSet, Finset.mem_filter, Finset.mem_range] at h
    refine ⟨h.2.1, h.1, ?_⟩
    have hw := h.2.2
    rw [Endpoints.wordB_eq_betaX hE (by exact_mod_cast h.2.1) (by omega)] at hw
    by_contra hn
    rw [ite_eq_right_iff.mpr (fun h' => absurd h' hn)] at hw
    exact zero_ne_one hw
  have hcol : ∀ y : ℕ, y < r → (y : ℤ) ∈ betaY μ.E → y ∈ FoldSupplied.nativeColSet μ.E r := by
    intro y hy hY
    unfold FoldSupplied.nativeColSet
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · rw [h0]; exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy, h0, ?_⟩)
      rw [Endpoints.wordA_eq_betaY hE (by exact_mod_cast h0) (by omega)]
      simp [hY]
  have hrt : ((r + t : ℕ) : ℤ) ∉ betaY μ.E := by
    push_cast; rw [hr]; exact ordinary_rt_not_mem_betaY hμ hph hc
  refine ⟨fun b => (hrow b).2.2, fun b hb => ?_, fun y hy hyt hY => ?_, fun y hy hY => ?_, hrt⟩
  · obtain ⟨h1, h2, h3⟩ := hrow b
    push_cast; rw [hr]
    rcases (show B₀ b < v ∨ B₀ b = v by omega) with hbv | hbv
    · by_cases hbs : (B₀ b : ℤ) = s
      · rw [hbs]; exact ordinary_rs_mem_betaX hμ hph hc
      · exact (ordinary_row_mate hμ hph hc (by exact_mod_cast h1) (by omega) hbs).mp h3
    · rw [hbv, hv, ← hsp]; exact Endpoints.mem_betaX_iff.mpr ⟨0, (span_eq_xi_zero hE).symm⟩
  · exact hCm y (Finset.mem_erase.mpr ⟨hyt, hcol y hy hY⟩)
  · have hyt : y ≠ t := by rintro rfl; exact hrt hY
    have hYy : (y : ℤ) ∈ betaY μ.E := by
      rcases Nat.eq_zero_or_pos y with h0 | h0
      · rw [h0]; exact_mod_cast Endpoints.mem_betaY_iff.mpr ⟨Fin.last _, Profile.zeta_last _⟩
      · refine (ordinary_col_mate hμ hph hc (by exact_mod_cast h0) (by omega)
          (by exact_mod_cast hyt)).mpr ?_
        push_cast at hY; rwa [hr] at hY
    obtain ⟨c, hc'⟩ := hCm y (Finset.mem_erase.mpr ⟨hyt, hcol y (by omega) hYy⟩)
    exact ⟨c, hc', by omega⟩

end SkewRibbonRecognition.Comparison
