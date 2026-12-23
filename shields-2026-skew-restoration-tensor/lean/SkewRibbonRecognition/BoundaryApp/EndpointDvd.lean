-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/BoundaryApp/EndpointDvd.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/BoundaryApp/EndpointDvd.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/BoundaryApp/EndpointDvd.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.BoundaryApp.EndpointMixed
import SkewRibbonRecognition.Endpoints.EndWindows
import SkewRibbonRecognition.Boundary.CarriedSigned
import SkewGluing.Decoder.Ports
import SkewRibbonRecognition.Comparison.TwoCopyWords

/-!
# The endpoint period divides the shift

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Endpoint cap splices and the genuine
gcd-one exit" (`app:boundary`, `ge:endpoint-splice`): "We next prove `g ∣ δ`, keeping the two
missing seam ports. [...] The strict end-window agreements and equal genuine outer row counts give
the exact count `ge:eq:seam-count-zero` [...] Every failure of divisibility therefore returns a literal
case."

For a carried lower-FULL pair (the chart of `T` through the same mark as that of `S`), let `σ` be
the common row phase and `z_j = j g + σ`, `1 ≤ j < m`, the proper row ports.  The row word of the
outer is read at the ports (`port_closedX`), and the number of rows of a connected diagram is the
sum of its closed row word, or of its closed column word (`sum_closedX_eq_numRows`,
`sum_closedY_eq_numRows`), so equal outer functions give equal port sums.  If `g ∤ δ`, the shared
comparison `ge:eq:splice-shared` and the end windows make the source ports below `N` equal a native
bit `b` of `T`, and the target ports above `δ` a native bit `c` of `S`; the count then gives `b = c`
(`port_count`), every source port equals `b`, and the outer is a line (`endpoint_carried_dvd`).
`endpoint_splice_dvd` is `ge:endpoint-splice` with the frame, the carried mixed exclusion and the
carried divisibility proved.

The crossed alternative, where the chart of `T` carries the rotated mark, is reduced to the carried
one by the identical end windows and equal-period mark uniqueness; that step is
`EndpointCrossedCarried`, and `endpointPeriodDvd_of_crossed` assembles `EndpointPeriodDvd`.

**Differs from the paper's route.**  The count is read directly in type (a), type (b) and EMPTY
through the row ports, without antitransposing type (b); the seam values enter only in the
subcase `b = c = 1` with a port at `N`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison
  SkewRibbonRecognition.Endpoints MarkedInner Finset SkewCofactorIndependence SkewCoframeRigidity

/-! ### Row counts from the closed words -/

theorem card_betaX_eq_numRows {D : Diagram} (hD : IsConnectedSkew D) :
    (betaX D).card = numRows D := by
  unfold betaX
  rw [card_image_of_injective _ (cellProfile D).2.xi_strictAnti.injective, card_univ,
    Fintype.card_fin]
  exact (cellProfile_spec hD).1

theorem card_betaY_eq_numRows {D : Diagram} (hD : IsConnectedSkew D) :
    (betaY D).card = numRows D := by
  unfold betaY
  rw [card_image_of_injective _ (cellProfile D).2.zeta_strictAnti.injective, card_univ,
    Fintype.card_fin]
  exact (cellProfile_spec hD).1

/-- The number of rows is the sum of the closed row word over `[1, N]`. -/
theorem sum_closedX_eq_numRows {D : Diagram} (hD : IsConnectedSkew D) :
    ∑ x ∈ Icc 1 (span D), closedX D x = (numRows D : ℤ) := by
  have hbin := closedX_binary hD
  rw [sum_congr rfl (g := fun x => if closedX D x = 1 then (1 : ℤ) else 0) (fun x hx => by
      rcases hbin x (mem_Icc.1 hx).2 with h | h <;> simp [h]), sum_boole,
    ← card_betaX_eq_numRows hD]
  have e : betaX D = ((Icc 1 (span D)).filter fun x => closedX D x = 1).image (Nat.cast : ℕ → ℤ) := by
    ext k
    rw [Comparison.mem_betaX_iff_Xw hD, mem_image]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨k.toNat, mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩, by omega⟩
      rw [← Xw_natCast, Int.toNat_of_nonneg (by omega)]; exact h3
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
      obtain ⟨h1, h2⟩ := mem_Icc.1 hx1
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by rw [Xw_natCast]; exact hx2⟩
  rw [e, card_image_of_injective _ Nat.cast_injective]

/-- The number of rows is the sum of the closed column word over `[0, N)`. -/
theorem sum_closedY_eq_numRows {D : Diagram} (hD : IsConnectedSkew D) :
    ∑ y ∈ range (span D), closedY D y = (numRows D : ℤ) := by
  have hbin := closedY_binary hD
  rw [sum_congr rfl (g := fun x => if closedY D x = 1 then (1 : ℤ) else 0) (fun x hx => by
      rcases hbin x (by have := mem_range.1 hx; omega) with h | h <;> simp [h]), sum_boole,
    ← card_betaY_eq_numRows hD]
  have e : betaY D = ((range (span D)).filter fun x => closedY D x = 1).image (Nat.cast : ℕ → ℤ) := by
    ext k
    rw [Comparison.mem_betaY_iff_Yw hD, mem_image]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨k.toNat, mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩, by omega⟩
      rw [← Yw_natCast, Int.toNat_of_nonneg (by omega)]; exact h3
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
      have := mem_range.1 hx1
      exact ⟨by positivity, by exact_mod_cast this, by rw [Yw_natCast]; exact hx2⟩
  rw [e, card_image_of_injective _ Nat.cast_injective]

/-! ### The ports read the outer -/

/-- At a proper legal ordinary or EMPTY chart, the closed row word of the parent at the row port
`j g + σ` reads the outer: its row word in type (a) and EMPTY, its complemented column word in
type (b). -/
theorem port_closedX {ω : MarkedInner} {A F : Diagram} (hχ : (Chart.mk A ω).IsProperLegal)
    (hmix : ¬ ω.case.IsMixed) (hF : (Chart.mk A ω).IsChartOf F) {σ τ : ℕ}
    (hrel : BridgePhases ω σ τ) {j : ℕ} (hj : j ≤ span A) :
    (ω.case = .a → closedX F (j * ω.period.toNat + σ) = closedX A j) ∧
      (ω.case = .b → closedX F (j * ω.period.toNat + σ) = 1 - closedY A j) := by
  have hω : ω.IsLegal := hχ.2.2.2
  have hA : IsConnectedSkew A := hχ.1
  have hPc : IsConnectedSkew (ω.compose A) := hω.isConnectedSkew_compose hA
  have hgc : ((ω.period.toNat : ℕ) : ℤ) = ω.period := hω.period_toNat_cast
  have hN : (span (ω.compose A) : ℤ) = (span A : ℤ) * ω.period + ω.widthZ := span_compose hA hω
  have hab : ω.case = .a ∨ ω.case = .b := by
    cases h : ω.case with
    | a => exact Or.inl rfl
    | b => exact Or.inr rfl
    | c => exact absurd (by rw [h]; exact Or.inl rfl) hmix
    | d => exact absurd (by rw [h]; exact Or.inr rfl) hmix
  have hσ : (σ : ℤ) ≤ ω.widthZ := by
    rcases hrel with ⟨-, rfl, -⟩ | ⟨s, t, hph, ha, hb⟩
    · unfold widthZ; simp
    · rcases hab with hc | hc
      · rw [(ha hc).1]; exact hph.2.1
      · rw [(hb hc).1]; exact hph.2.2.2.1.le
  obtain ⟨v, rfl⟩ := hF
  have hpos : j * ω.period.toNat + σ ≤ span (ω.compose A) := by
    have h0 : 0 ≤ ω.period := by have := hω.period_pos; omega
    have h1 : ((j * ω.period.toNat + σ : ℕ) : ℤ) ≤ span (ω.compose A) := by
      push_cast; rw [hgc, hN]
      have : (j : ℤ) ≤ span A := by exact_mod_cast hj
      have := mul_le_mul_of_nonneg_right this h0
      linarith
    exact_mod_cast h1
  have hcast : (((j * ω.period.toNat + σ : ℕ) : ℕ) : ℤ) = (j : ℤ) * ω.period + σ := by
    push_cast; rw [hgc]
  have e : closedX (SkewGluing.translate v (Chart.mk A ω).parent) (j * ω.period.toNat + σ) =
      Xw (ω.compose A) ((j : ℤ) * ω.period + σ) := by
    change closedX (SkewGluing.translate v (ω.compose A)) _ = _
    rw [closedX_translate hPc v hpos, ← Xw_natCast, hcast]
  rw [e]
  rcases hrel with ⟨hW, rfl, rfl⟩ | ⟨s, t, hph, ha, hb⟩
  · have hports := hω.compose_ports (s := 0) (t := 0) (Or.inl ⟨hW, rfl, rfl⟩) hA j
      (by positivity) (by exact_mod_cast hj)
    have hca : ω.case = .a := (IsLegalEmpty.isEmptyMark ⟨hω, hW⟩).2.2
    rw [hca] at hports
    simp only [portDecode, Prod.mk.injEq] at hports
    refine ⟨fun _ => ?_, fun h => absurd (hca.symm.trans h) (by decide)⟩
    simp only [Nat.cast_zero, add_zero] at hports ⊢
    rw [hports.1, Xw_natCast]
  · have hW : ω.W.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hW
      have := width_pos_of_phases hph; rw [width_zero_of_empty hW] at this; omega
    have hports := hω.compose_ports (Or.inr ⟨hW, hph⟩) hA j (by positivity) (by exact_mod_cast hj)
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · rw [hc] at hports
      simp only [portDecode, Prod.mk.injEq] at hports
      rw [(ha hc).1, hports.1, Xw_natCast]
    · rw [hc] at hports
      simp only [portDecode, Prod.mk.injEq] at hports
      rw [(hb hc).1, ← Yw_natCast]
      linarith [hports.2]

/-- **The port sum.**  At a proper legal ordinary or EMPTY chart of outer span `m`, the closed row
word of the parent summed over the proper row ports is `rows A - 1` in type (a) and EMPTY, and
`m - rows A` in type (b). -/
theorem port_sum {ω : MarkedInner} {A F : Diagram} (hχ : (Chart.mk A ω).IsProperLegal)
    (hmix : ¬ ω.case.IsMixed) (hF : (Chart.mk A ω).IsChartOf F) {σ τ : ℕ}
    (hrel : BridgePhases ω σ τ) :
    ∑ j ∈ Ico 1 (span A), closedX F (j * ω.period.toNat + σ) =
      if ω.case = .b then (span A : ℤ) - numRows A else (numRows A : ℤ) - 1 := by
  have hA : IsConnectedSkew A := hχ.1
  have hm := two_le_span_of_two_le_card hA hχ.2.1
  have hp := fun j (hj : j ∈ Ico 1 (span A)) => port_closedX hχ hmix hF hrel (j := j)
    (by have := mem_Ico.1 hj; omega)
  split_ifs with hc
  · rw [sum_congr rfl fun j hj => (hp j hj).2 hc, sum_sub_distrib, sum_const, Nat.card_Ico,
      nsmul_eq_mul, mul_one]
    have hY := sum_closedY_eq_numRows hA
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), closedY_zero] at hY
    push_cast [show 1 ≤ span A by omega]
    linarith
  · have hca : ω.case = .a := by
      cases h : ω.case with
      | a => rfl
      | b => exact absurd h hc
      | c => exact absurd (by rw [h]; exact Or.inl rfl) hmix
      | d => exact absurd (by rw [h]; exact Or.inr rfl) hmix
    rw [sum_congr rfl fun j hj => (hp j hj).1 hca]
    have hX := sum_closedX_eq_numRows hA
    rw [show Icc 1 (span A) = Ico 1 (span A + 1) by rfl, sum_Ico_succ_top (by omega),
      closedX_span (by omega)] at hX
    linarith

/-! ### The count -/

/-- **`ge:eq:seam-count-zero`, read at the ports.**  Source ports below `N` carry `b`, the port at `N`
is zero, and those above carry `c`; target ports below `δ` carry `b`, the port at `δ` is zero, and
those above carry `c`.  With equal sums and a port strictly between `δ` and `N`: `b = c`, and if
`b = 1` a port at `N` forces a port at `δ`. -/
theorem port_count {m g σ δ N : ℕ} {PS PT : ℕ → ℤ} {b c : ℤ} (hb : b = 0 ∨ b = 1)
    (hc : c = 0 ∨ c = 1)
    (hS : ∀ j ∈ Ico 1 m, PS j = if j * g + σ < N then b else if j * g + σ = N then 0 else c)
    (hT : ∀ j ∈ Ico 1 m, PT j = if j * g + σ < δ then b else if j * g + σ = δ then 0 else c)
    (hsum : ∑ j ∈ Ico 1 m, PS j = ∑ j ∈ Ico 1 m, PT j) (hδN : δ < N)
    {j₀ : ℕ} (hj₀ : j₀ ∈ Ico 1 m) (h₀ : δ < j₀ * g + σ ∧ j₀ * g + σ < N) :
    b = c ∧ (b = 1 → ∀ j ∈ Ico 1 m, j * g + σ = N → ∃ j' ∈ Ico 1 m, j' * g + σ = δ) := by
  have hd : ∑ j ∈ Ico 1 m, (PS j - PT j) = 0 := by rw [sum_sub_distrib, hsum, sub_self]
  have dval : ∀ j ∈ Ico 1 m, PS j - PT j =
      (if j * g + σ = δ then b else 0) + (if δ < j * g + σ ∧ j * g + σ < N then b - c else 0) -
        (if j * g + σ = N then c else 0) := by
    intro j hj
    rw [hS j hj, hT j hj]
    split_ifs <;> first | omega | ring
  have d0 := dval j₀ hj₀
  rw [if_neg (by omega), if_pos h₀, if_neg (by omega)] at d0
  have key : b = c := by
    rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
    · rfl
    · -- every difference is nonpositive, one is negative
      have hlt : ∑ j ∈ Ico 1 m, (PS j - PT j) < ∑ j ∈ Ico 1 m, (0 : ℤ) := by
        refine sum_lt_sum (fun j hj => ?_) ⟨j₀, hj₀, by rw [d0]; norm_num⟩
        rw [dval j hj]; split_ifs <;> norm_num
      rw [hd, sum_const_zero] at hlt; exact absurd hlt (lt_irrefl _)
    · have hlt : ∑ j ∈ Ico 1 m, (0 : ℤ) < ∑ j ∈ Ico 1 m, (PS j - PT j) := by
        refine sum_lt_sum (fun j hj => ?_) ⟨j₀, hj₀, by rw [d0]; norm_num⟩
        rw [dval j hj]; split_ifs <;> norm_num
      rw [hd, sum_const_zero] at hlt; exact absurd hlt (lt_irrefl _)
    · rfl
  refine ⟨key, fun hb1 j hj hjN => ?_⟩
  subst key; subst hb1
  by_contra hno
  push_neg at hno
  have hlt : ∑ j ∈ Ico 1 m, (PS j - PT j) < ∑ j ∈ Ico 1 m, (0 : ℤ) := by
    refine sum_lt_sum (fun i hi => ?_) ⟨j, hj, ?_⟩
    · rw [dval i hi, if_neg (hno i hi)]; split_ifs <;> norm_num
    · rw [dval j hj, if_neg (hno j hj), hjN, if_pos rfl]; split_ifs <;> omega
  rw [hd, sum_const_zero] at hlt; exact absurd hlt (lt_irrefl _)

/-! ### The end windows -/

/-- **The end windows, on the row word.**  The first `δ` diagonals of `T` and of `S` read the same
row word, and so do the last `δ`. -/
theorem endpoint_window_rows (L : LandingData) (n : ℕ) (hy : EndpointHyp L)
    (hph : EndpointSpliceStatement L n) :
    (∀ x : ℤ, 0 < x → x < L.δ → wordB (childT L) x = wordB (childS L) x) ∧
      ∀ x : ℤ, 0 < x → x < L.δ →
        wordB (childS L) ((span L.μ.E : ℤ) + x) = wordB (childT L) ((span L.μ.E : ℤ) + x) := by
  obtain ⟨⟨hBc, hDc, hBs, hDs, hSc', hTc', -⟩, -⟩ := hph hy
  obtain ⟨O, -⟩ := hy.upper
  have hWne := endpoint_nonempty L hy
  have hpc := hy.contacts
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, hWne⟩
  have hwv : (L.w : ℤ) < L.μ.width := by exact_mod_cast hy.w_lt
  have hWc : IsConnectedSkew L.μ.W := hl.nonemptyMark.2.1
  have hEc : IsConnectedSkew L.μ.E := hl.isConnectedSkew_E
  have hspan : (span L.μ.W : ℤ) = L.μ.width := rfl
  have hwz : L.μ.widthZ = (L.μ.width : ℤ) := rfl
  have hp : Pinches L (L.μ.width : ℤ) 0 := pinches_of_original L hWne hpc (by omega) O
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hq := hl.width_lt_period
  have hN : (span L.μ.E : ℤ) = L.μ.period + L.μ.width := hl.span_eq
  have hpl : heightAt L.μ.W (L.w : ℤ) = 1 := hp.2.2.1
  have hpd : heightAt L.μ.W (L.δ - 1) = 1 := hp.2.2.2
  have hlastW : heightAt L.μ.W ((L.μ.width : ℤ) - 1) = 1 := by
    have := heightAt_last hWc; rwa [hspan] at this
  set Jd := betaDiagramOf (cellProfile L.μ.E).2 with hJd
  set Bd := betaDiagramOf (cellProfile (capB L)).2 with hBd
  set Dd := betaDiagramOf (cellProfile (capD L)).2 with hDd
  have nJ : IsNorm Jd := betaDiagramOf_isNorm _
  have nB : IsNorm Bd := betaDiagramOf_isNorm _
  have nD : IsNorm Dd := betaDiagramOf_isNorm _
  have rJ : Jd.row 0 = (span L.μ.E : ℤ) := xi_zero_cellProfile hEc
  have rB : Bd.row 0 = L.δ := by
    have := xi_zero_cellProfile hBc; rw [hBs] at this; exact this
  have rD : Dd.row 0 = L.δ := by
    have := xi_zero_cellProfile hDc; rw [hDs] at this; exact this
  have rS : (spliceS L).row 0 = L.δ + (span L.μ.E : ℤ) := by
    change (splice Dd Jd nD nJ).row 0 = _; rw [splice_row_zero, rD, rJ]
  have rT : (spliceT L).row 0 = (span L.μ.E : ℤ) + L.δ := by
    change (splice Jd Bd nJ nB).row 0 = _; rw [splice_row_zero, rJ, rB]
  have wB : ∀ x : ℤ, 1 ≤ x → x < L.δ → SkewGluing.wordB (capB L) x = SkewGluing.wordB L.μ.W x := by
    intro x h1 h2
    by_cases h0 : L.w = 0
    · have : capB L = L.μ.W := by simp [capB, h0]
      rw [this]
    · have hb : capB L = contentWindow L.μ.W 0 (L.δ - 1) := by simp [capB, h0]
      rw [hb, wordB_contentWindow hWc (lo := 0) (hi := L.δ - 1) le_rfl (by omega) (by omega)
        (heightAt_zero hWc) hpd (k := x) h1 (by omega), zero_add]
  have wD : ∀ x : ℤ, 1 ≤ x → x < L.δ →
      SkewGluing.wordB (capD L) x = SkewGluing.wordB L.μ.W ((L.w : ℤ) + x) := by
    intro x h1 h2
    by_cases h0 : L.w = 0
    · have : capD L = L.μ.W := by simp [capD, h0]
      rw [this]; simp [h0]
    · have hd : capD L = contentWindow L.μ.W (L.w : ℤ) ((L.μ.width : ℤ) - 1) := by simp [capD, h0]
      rw [hd]
      exact wordB_contentWindow hWc (lo := (L.w : ℤ)) (hi := (L.μ.width : ℤ) - 1) (by omega)
        (by omega) (by omega) hpl hlastW (k := x) h1 (by omega)
  have hph' : L.μ.IsPhases L.μ.widthZ 0 := hpc
  refine ⟨fun x h0 h1 => ?_, fun x h0 h1 => ?_⟩
  · unfold childT childS
    rw [wordB_betaCells _ (spliceT_norm L) hTc' (by omega) (by rw [rT]; omega),
      wordB_betaCells _ (spliceS_norm L) hSc' (by omega) (by rw [rS]; omega)]
    change (betaWord (splice Jd Bd nJ nB) x).2 = (betaWord (splice Dd Jd nD nJ) x).2
    rw [betaWord_splice_low Jd Bd nJ nB h0 (by rw [rB]; exact h1),
      betaWord_splice_low Dd Jd nD nJ h0 (by rw [rJ]; omega),
      betaWord_profile hBc (by omega) (by rw [hBs]; exact h1),
      betaWord_profile hEc (by omega) (by omega)]
    simp only
    rw [wB x (by omega) h1, wordB_E_eq_W hl hph' (by omega) (by omega)]
  · unfold childT childS
    rw [wordB_betaCells _ (spliceT_norm L) hTc' (by omega) (by rw [rT]; omega),
      wordB_betaCells _ (spliceS_norm L) hSc' (by omega) (by rw [rS]; omega)]
    change (betaWord (splice Dd Jd nD nJ) _).2 = (betaWord (splice Jd Bd nJ nB) _).2
    have e1 := betaWord_splice_high Dd Jd nD nJ (x := x) h0
    rw [rJ] at e1
    have e2 := betaWord_splice_high Jd Bd nJ nB (x := (span L.μ.E : ℤ) - L.δ + x) (by omega)
    rw [rB] at e2
    rw [show (span L.μ.E : ℤ) + x = x + (span L.μ.E : ℤ) by ring, e1,
      show x + (span L.μ.E : ℤ) = ((span L.μ.E : ℤ) - L.δ + x) + L.δ by ring, e2,
      betaWord_profile hDc (by omega) (by rw [hDs]; exact h1),
      betaWord_profile hEc (by omega) (by omega)]
    simp only
    rw [wD x (by omega) h1,
      show (span L.μ.E : ℤ) - L.δ + x = L.μ.period + ((L.w : ℤ) + x) by rw [hN, hδ]; ring,
      wordB_E_shift hl hph' (by omega) (by omega), wordB_E_eq_W hl hph' (by omega) (by omega)]

/-! ### The divisibility at a carried pair -/

/-- A diagram whose interior row word, or interior column word, is constant is a line. -/
theorem line_of_const {A : Diagram} (hA : IsConnectedSkew A) (hm : 2 ≤ span A) {b : ℤ}
    (hb : b = 0 ∨ b = 1)
    (h : (∀ j ∈ Ico 1 (span A), closedX A j = b) ∨ (∀ j ∈ Ico 1 (span A), closedY A j = b)) :
    LineOuter A := by
  have hrc := span_add_one_eq_numRows_add_numCols hA
  have hrows : (numRows A : ℤ) = 1 ∨ (numRows A : ℤ) = span A := by
    rcases h with h | h
    · have hX := sum_closedX_eq_numRows hA
      rw [show Icc 1 (span A) = Ico 1 (span A + 1) by rfl, sum_Ico_succ_top (by omega),
        closedX_span (by omega), sum_congr rfl h, sum_const, Nat.card_Ico, nsmul_eq_mul] at hX
      rcases hb with rfl | rfl
      · left; linarith
      · right; push_cast [show 1 ≤ span A by omega] at hX; linarith
    · have hY := sum_closedY_eq_numRows hA
      rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), closedY_zero, sum_congr rfl h,
        sum_const, Nat.card_Ico, nsmul_eq_mul] at hY
      rcases hb with rfl | rfl
      · left; linarith
      · right; push_cast [show 1 ≤ span A by omega] at hY; linarith
  rcases hrows with h1 | h1
  · exact Or.inl (isRowDiagram_of_numRows_eq_one (by exact_mod_cast h1))
  · right
    rw [isColumnDiagram_iff_transpose]
    apply isRowDiagram_of_numRows_eq_one
    change numCols A = 1
    have : (numCols A : ℤ) = 1 := by linarith
    exact_mod_cast this

/-- **`ge:endpoint-splice`, `g ∣ δ` at a carried pair.**  If the chart of `T` carries the mark of
the lower-FULL chart of `S`, `g ≤ δ` and the outer is not a line, then `g ∣ δ`. -/
theorem endpoint_carried_dvd {L : LandingData} {n : ℕ} {χ : Chart} (ctx : EndpointLowerChart L n χ)
    (hnl : ¬ LineOuter χ.D) (hmix : ¬ χ.ω.case.IsMixed) (hle : χ.period ≤ L.δ) {A' : Diagram}
    (hA' : IsConnectedSkew A') (hA'2 : 2 ≤ A'.card) (hQ : cellSchur A' = cellSchur χ.D)
    (hT : (Chart.mk A' χ.ω).IsChartOf (childT L)) : χ.period ∣ L.δ := by
  obtain ⟨hy, hph, -, -, hχ, -⟩ := ctx
  obtain ⟨hSc, hspS, hSJ, -, hB_N⟩ := childS_words L n hy hph
  obtain ⟨hTc, hspT, hTJ, -, hB_δ⟩ := childT_words L n hy hph
  obtain ⟨wlow, whigh⟩ := endpoint_window_rows L n hy hph
  obtain ⟨-, hδ0, hδv, hvr⟩ := hy.shiftNat_eq
  have hNJ := span_E_nat (⟨L.legal, hy.nonempty⟩ : L.μ.IsLegalNonempty)
  have hrc := L.legal.period_toNat_cast
  set N : ℕ := span L.μ.E with hNdef
  set δN : ℕ := L.δ.toNat with hδN
  have hδc : (δN : ℤ) = L.δ := Int.toNat_of_nonneg hδ0.le
  have hχp : χ.IsProperLegal := hχ.1
  have hχT : (Chart.mk A' χ.ω).IsProperLegal := ⟨hA', hA'2, hχp.2.2.1, hχp.2.2.2⟩
  have hχS : (Chart.mk χ.D χ.ω).IsChartOf (childS L) := hχ.2.1
  set g : ℕ := χ.ω.period.toNat with hgdef
  have hgc : ((g : ℕ) : ℤ) = χ.ω.period := hχp.2.2.2.period_toNat_cast
  have hg0 : 0 < g := by have := hχp.2.2.2.period_pos; omega
  have hgδ : g ≤ δN := by
    have : (g : ℤ) ≤ δN := by rw [hgc, hδc]; exact hle
    exact_mod_cast this
  by_contra hndvd
  have hnd : ¬ g ∣ δN := fun h => hndvd (by
    change χ.ω.period ∣ L.δ; rw [← hgc, ← hδc]; exact_mod_cast h)
  have hH : span (childS L) = δN + N := by have := hspS; omega
  have hHT : span (childT L) = δN + N := by have := hspT; omega
  -- the phase words
  obtain ⟨hNS, σ, τ, hrel, capS, -⟩ := chart_bridge_ordinary hχp hmix hχS
  obtain ⟨hNT, σ', τ', hrel', capT, -⟩ := chart_bridge_ordinary hχT hmix hT
  obtain ⟨rfl, -⟩ := bridgePhases_unique hmix hrel hrel'
  set m := span χ.D with hm
  set a := χ.ω.width with ha
  have hmT : span A' = m := by
    have h1 : span A' * g + a = m * g + a := by
      change span (childT L) = span A' * g + a at hNT
      change span (childS L) = m * g + a at hNS
      omega
    exact Nat.eq_of_mul_eq_mul_right hg0 (Nat.add_right_cancel h1)
  change PhaseCaps g (span A') a σ (closedX (childT L)) at capT
  rw [hmT] at capT
  have hag : a < g := by
    by_cases hW : χ.ω.W = ∅
    · rw [ha, MarkedInner.width_eq_zero_of_eq_empty hW]; exact hg0
    · have := (show χ.ω.IsLegalNonempty from
        ⟨hχp.2.2.2, Finset.nonempty_iff_ne_empty.mpr hW⟩).width_lt_period
      have h2 : ((a : ℕ) : ℤ) < (g : ℤ) := by rw [hgc]; exact this
      omega
  have hσa := capS.le
  have hHm : δN + N = m * g + a := by rw [← hH]; exact hNS
  have hrN : δN < L.μ.period.toNat := by omega
  -- a port strictly between `δ` and `N`
  have hroom : δN + g < N := by omega
  have hdm : δN / g * g + δN % g = δN := by rw [Nat.mul_comm]; exact Nat.div_add_mod δN g
  have hml := Nat.mod_lt δN hg0
  obtain ⟨j₀, hz₀⟩ : ∃ j₀, δN < j₀ * g + σ ∧ j₀ * g + σ ≤ δN + g := by
    by_cases h : δN % g < σ
    · exact ⟨δN / g, by omega, by omega⟩
    · exact ⟨δN / g + 1, by rw [Nat.add_mul, one_mul]; omega, by rw [Nat.add_mul, one_mul]; omega⟩
  obtain ⟨z₀, hz₀def⟩ : ∃ z, z = j₀ * g + σ := ⟨_, rfl⟩
  rw [← hz₀def] at hz₀
  have hz₀N : z₀ < N := by omega
  have hj₀1 : 1 ≤ j₀ := by
    by_contra h0; have : j₀ = 0 := by omega
    rw [this, zero_mul, zero_add] at hz₀def; omega
  have hj₀m : j₀ < m := by
    by_contra h
    have : m * g ≤ j₀ * g := Nat.mul_le_mul_right g (by omega)
    omega
  have hmod : ∀ j, (j * g + σ) % g = σ := fun j => by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hz₀m : z₀ % g = σ := by rw [hz₀def]; exact hmod j₀
  have resAdd : ∀ x y, x % g = y % g → (x + δN) % g = (y + δN) % g :=
    fun x y h => Nat.ModEq.add_right δN h
  have hσg : σ % g = σ := Nat.mod_eq_of_lt (by omega)
  have hδne : (z₀ + δN) % g ≠ σ := by
    intro h
    have h1 : z₀ + 0 ≡ z₀ + δN [MOD g] := by
      unfold Nat.ModEq; rw [h, add_zero, hz₀m]
    have := Nat.ModEq.add_left_cancel' z₀ h1
    exact hnd (Nat.dvd_of_mod_eq_zero (by unfold Nat.ModEq at this; rw [← this]; simp))
  have hδne' : (z₀ - δN) % g ≠ σ := by
    intro h
    have h1 := resAdd (z₀ - δN) σ (by rw [h, hσg])
    rw [Nat.sub_add_cancel (by omega), hz₀m] at h1
    have h2 : σ + 0 ≡ σ + δN [MOD g] := by
      unfold Nat.ModEq; rw [add_zero, hσg]; exact h1
    have := Nat.ModEq.add_left_cancel' σ h2
    exact hnd (Nat.dvd_of_mod_eq_zero (by unfold Nat.ModEq at this; rw [← this]; simp))
  set b := closedX (childT L) (z₀ + δN) with hbdef
  set c := closedX (childS L) (z₀ - δN) with hcdef
  have hbin : b = 0 ∨ b = 1 := closedX_binary hTc _ (by omega)
  have hcin : c = 0 ∨ c = 1 := closedX_binary hSc _ (by omega)
  -- the shared comparison on the row word
  have shared : ∀ x : ℕ, 0 < x → x < N → closedX (childS L) x = closedX (childT L) (x + δN) := by
    intro x h0 h1
    rw [closedX_interior h0 (by omega), closedX_interior (by omega) (by omega)]
    have e1 := (hSJ (x : ℤ) (by omega) (by omega)).2
    have e2 := (hTJ (x : ℤ) (by omega) (by omega)).2
    have e3 : ((x + δN : ℕ) : ℤ) = (x : ℤ) + L.δ := by push_cast; omega
    rw [e1, e3, ← e2]
  -- the four kinds of ports
  have srcLow : ∀ j, 1 ≤ j → j * g + σ < N → closedX (childS L) (j * g + σ) = b := by
    intro j hj1 hjN
    have hj0 : 0 < j * g + σ := by
      have : 1 * g ≤ j * g := Nat.mul_le_mul_right g hj1
      omega
    rw [shared _ hj0 hjN]
    have hres := resAdd (j * g + σ) z₀ (by rw [hmod j, hz₀m])
    exact capT.word.native_eq (by omega) (by omega) hres (by rw [hres]; exact hδne)
  have tgtHigh : ∀ j, j < m → δN < j * g + σ → closedX (childT L) (j * g + σ) = c := by
    intro j hjm hjδ
    have hzH : j * g + σ < δN + N := by
      have : j * g + σ < m * g := by
        have : (j + 1) * g ≤ m * g := Nat.mul_le_mul_right g (by omega)
        rw [Nat.add_mul, one_mul] at this; omega
      omega
    have e := shared (j * g + σ - δN) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at e
    rw [← e]
    have hres : (j * g + σ - δN) % g = (z₀ - δN) % g := by
      apply Nat.ModEq.add_right_cancel' δN
      unfold Nat.ModEq
      rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega), hmod j, hz₀m]
    exact capS.word.native_eq (by omega) (by omega) hres (by rw [hres]; exact hδne')
  have hSrc : ∀ j ∈ Ico 1 m, closedX (childS L) (j * g + σ) =
      if j * g + σ < N then b else if j * g + σ = N then 0 else c := by
    intro j hj
    obtain ⟨hj1, hjm⟩ := mem_Ico.1 hj
    split_ifs with h1 h2
    · exact srcLow j hj1 h1
    · rw [h2, closedX_interior (by omega) (by omega)]; exact hB_N
    · have hzH : j * g + σ < δN + N := by
        have : (j + 1) * g ≤ m * g := Nat.mul_le_mul_right g (by omega)
        rw [Nat.add_mul, one_mul] at this; omega
      have e := whigh ((j * g + σ - N : ℕ) : ℤ) (by omega) (by omega)
      rw [show ((span L.μ.E : ℕ) : ℤ) + ((j * g + σ - N : ℕ) : ℤ) = ((j * g + σ : ℕ) : ℤ) by
        push_cast [show N ≤ j * g + σ by omega]; ring] at e
      rw [closedX_interior (by omega) (by omega), e, ← closedX_interior (P := childT L)
        (by omega) (by omega)]
      exact tgtHigh j hjm (by omega)
  have hTgt : ∀ j ∈ Ico 1 m, closedX (childT L) (j * g + σ) =
      if j * g + σ < δN then b else if j * g + σ = δN then 0 else c := by
    intro j hj
    obtain ⟨hj1, hjm⟩ := mem_Ico.1 hj
    split_ifs with h1 h2
    · have hj0 : 0 < j * g + σ := by
        have : 1 * g ≤ j * g := Nat.mul_le_mul_right g hj1
        omega
      have e := wlow ((j * g + σ : ℕ) : ℤ) (by exact_mod_cast hj0)
        (by rw [← hδc]; exact_mod_cast h1)
      rw [closedX_interior hj0 (by omega), e,
        ← closedX_interior (P := childS L) hj0 (by omega)]
      exact srcLow j hj1 (by omega)
    · rw [h2, closedX_interior (by omega) (by omega)]
      have := hB_δ; rw [← hδc] at this; exact this
    · exact tgtHigh j hjm (by omega)
  -- equal outer row counts
  have hrows := numRows_eq_of_cellSchur_eq hA' hχp.1 hQ
  have sS := port_sum hχp hmix hχS hrel
  have sT := port_sum hχT hmix hT hrel'
  rw [hmT] at sT
  change ∑ j ∈ Ico 1 m, closedX (childT L) (j * g + σ) = _ at sT
  change ∑ j ∈ Ico 1 m, closedX (childS L) (j * g + σ) = _ at sS
  have hsum : ∑ j ∈ Ico 1 m, closedX (childS L) (j * g + σ) =
      ∑ j ∈ Ico 1 m, closedX (childT L) (j * g + σ) := by
    rw [sS, sT, hrows]
  obtain ⟨hbc, hseam⟩ := port_count hbin hcin hSrc hTgt hsum (by omega)
    (mem_Ico.2 ⟨hj₀1, hj₀m⟩) ⟨hz₀def ▸ hz₀.1, hz₀def ▸ hz₀N⟩
  -- every source port carries `b`
  have hall : ∀ j ∈ Ico 1 m, closedX (childS L) (j * g + σ) = b := by
    intro j hj
    rw [hSrc j hj]
    split_ifs with h1 h2
    · rfl
    · rcases hbin with hb0 | hb1
      · exact hb0.symm
      · exfalso
        obtain ⟨j', hj', hj'δ⟩ := hseam hb1 j hj h2
        obtain ⟨hj'1, -⟩ := mem_Ico.1 hj'
        have hσ0 : σ ≠ 0 := by
          intro h0; apply hnd; rw [← hj'δ, h0, add_zero]; exact Dvd.intro_left _ rfl
        have hres : (z₀ - δN) % g = 0 % g := by
          rw [← hj'δ, hz₀def, show j₀ * g + σ - (j' * g + σ) = (j₀ - j') * g by
            rw [Nat.sub_mul]; omega]
          simp
        have e := capS.word.native_eq (x := z₀ - δN) (y := 0) (by omega) (by omega) hres
          (by rw [hres, Nat.zero_mod]; exact fun h => hσ0 h.symm)
        rw [closedX_zero] at e
        rw [← hcdef] at e
        rw [hbc, e] at hb1
        exact absurd hb1 (by norm_num)
    · exact hbc.symm
  -- the outer is a line
  apply hnl
  have hm2 : 2 ≤ m := two_le_span_of_two_le_card hχp.1 hχp.2.1
  have hp := fun j (hj : j ∈ Ico 1 m) => port_closedX hχp hmix hχS hrel (j := j)
    (by have := mem_Ico.1 hj; omega)
  rcases (show χ.ω.case = .a ∨ χ.ω.case = .b by
      cases h : χ.ω.case with
      | a => exact Or.inl rfl
      | b => exact Or.inr rfl
      | c => exact absurd (by rw [h]; exact Or.inl rfl) hmix
      | d => exact absurd (by rw [h]; exact Or.inr rfl) hmix) with hca | hcb
  · exact line_of_const hχp.1 hm2 hbin
      (Or.inl fun j hj => by rw [← (hp j hj).1 hca]; exact hall j hj)
  · refine line_of_const hχp.1 hm2 (b := 1 - b) (by rcases hbin with h | h <;> simp [h])
      (Or.inr fun j hj => ?_)
    have := (hp j hj).2 hcb
    rw [hall j hj] at this; linarith

/-- **`ge:endpoint-splice`, the crossed lower-FULL pair at `g ≤ δ`.**  "Since `g ≤ δ`, the identical
actual end windows reconstruct the same unmarked `K`.  If its marks were crossed ordinary, rotation
would give the same-type displacement on this one inner; equal-period mark uniqueness gives the
same full mark."  A nonline ordinary or EMPTY lower-FULL chart of `S` with `g ≤ δ`, whose mate chart
of `T` carries the rotated mark, has a mate chart of `T` through the same mark with the same outer
function. -/
def EndpointCrossedCarried (L : LandingData) (n : ℕ) : Prop :=
  ∀ χ : Chart, EndpointLowerChart L n χ → ¬ LineOuter χ.D → ¬ χ.ω.case.IsMixed →
    χ.period ≤ L.δ → ∀ A' : Diagram, IsConnectedSkew A' → 2 ≤ A'.card →
      cellSchur A' = cellSchur χ.D → (Chart.mk A' χ.ω.rotate).IsChartOf (childT L) →
      ∃ A'' : Diagram, IsConnectedSkew A'' ∧ 2 ≤ A''.card ∧ cellSchur A'' = cellSchur χ.D ∧
        (Chart.mk A'' χ.ω).IsChartOf (childT L)

/-- **`EndpointPeriodDvd`**, from the carried count and the crossed reduction. -/
theorem endpointPeriodDvd_of_crossed (L : LandingData) (n : ℕ) (hX : EndpointCrossedCarried L n) :
    EndpointPeriodDvd L n := by
  intro χ ctx hnl hmix hle
  obtain ⟨-, -, -, -, -, hT⟩ := id ctx
  obtain ⟨F', ⟨A', hA', hA'2, hQ, hF⟩, u, hu⟩ := hT
  rcases hF with rfl | rfl
  · exact endpoint_carried_dvd ctx hnl hmix hle hA' hA'2 hQ ⟨u, hu⟩
  · obtain ⟨A'', h1, h2, h3, h4⟩ := hX χ ctx hnl hmix hle A' hA' hA'2 hQ ⟨u, hu⟩
    exact endpoint_carried_dvd ctx hnl hmix hle h1 h2 h3 h4

/-- **`ge:endpoint-splice`**, with the `00`-seam frame, the carried mixed exclusion and the carried
divisibility proved. -/
theorem endpoint_splice_dvd (L : LandingData) (n : ℕ) (hy : EndpointHyp L)
    (hph : EndpointSpliceStatement L n) (hJ : SkewRibbonPeriod.JointBelow n)
    (hXM : EndpointCrossedMixedExclusion L n) (hLe : EndpointPeriodLe L n)
    (hXC : EndpointCrossedCarried L n) : EndpointSpliceConclusion L :=
  endpoint_splice_frame L n hy hph hJ hXM hLe (endpointPeriodDvd_of_crossed L n hXC)

end SkewRibbonRecognition
