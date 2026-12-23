-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/HighHead.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/HighHead.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/HighHead.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.ZeroSecondResponse

/-!
# Principal comparisons at every maximal head

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Principal comparisons at every maximal head"
(`app:boundary`, `ge:high-head`).

Let `μ` be a legal type-(d) mark on `J = μ.E`, of period `r` and width `v`, `N = r + v`, and let
`S`, `T` be connected children of span `H`, `v < H < N`, cut from `J` at the edits `b`, `k`
(`L = N - H`).  The statements below take the lower-FULL outcome of the equal children as input.

* `high_head_ordinary`: an ordinary or EMPTY lower root gives the divisor exit at every head.  The
  child `S` compares with its own `g`-translate, so `f ∣ g`; the positive overlap aligns the row
  ports, makes a crossed chart carried, and gives `f ∣ L`; the two windows decode `J`.
* `high_head_literal`: a literal rotation is impossible, and for `H > r` a literal child pair folds
  `J` by `ge:literal-mixed`.
* `high_head_above`: for `H > r` every lower root goes through `ge:two-window` on `J`.
* `period_bounds_of_head`, `high_head_ordinary_of_head`: the maximal-head bound
  `2 H ≥ N + δ + |v - s - t|`, with `g = gcd(r, δ) ≥ 2` and `g ∤ v`, gives `g ≤ H - L`, `g < v` and
  `2 g < H`, so `high_head_ordinary` applies with `g` the complete native row period.
* `head_ne_period`: the head `H = r` does not occur.
* `high_head`: the assembly from `Jlower`, `s_S = s_T` and `|S| < n`: for `H > r`, the divisor exit;
  and at every head an ordinary or EMPTY outcome gives the divisor exit.

The alternatives left at `H < r` (literal children, mixed roots) are those of
`ge:zero-second-response`, which consumes them after `ph:vanishing`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied MarkedInner Finset

/-- On the inner of a type-(d) mark, the column word does not increase under the shift `r` on the
first `v + 1` positions. -/
theorem col_shift_le_J {μ : MarkedInner} (hl : μ.IsLegalNonempty) (hcd : μ.case = .d) {s t : ℤ}
    (hph : μ.IsPhases s t) :
    ∀ x ≤ μ.width, closedY μ.E (x + μ.period.toNat) ≤ closedY μ.E x := by
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.mixWords hl hcd hph
  have hv1 := hw.v_pos; have hvr := hw.v_lt; have hts := hw.t_lt; have hsv := hw.s_le
  have hs1 := hw.s_pos
  have hNJ := span_E_nat hl
  have hJc : IsConnectedSkew μ.E := hl.isConnectedSkew_E
  have hbin := closedY_binary hJc
  have colJ := native_col_J hl hcd hph
  rw [hNJ] at hbin colJ
  set r := μ.period.toNat
  set v := μ.width
  have cT : closedY μ.E t.toNat = 1 := by
    rcases Nat.eq_zero_or_pos t.toNat with h0 | hpos
    · rw [h0]; exact closedY_zero _
    · rw [closedY_interior hpos (by omega)]; exact mixWords_A_t hl hcd hph hpos
  have cS : closedY μ.E s.toNat = 1 := by
    rw [closedY_interior (by omega) (by omega)]; exact mixWords_A_s hl hcd hph
  have cT' : closedY μ.E (t.toNat + r) = 0 := by
    rw [closedY_interior (by omega) (by omega)]
    rcases Nat.eq_zero_or_pos t.toNat with h0 | hpos
    · rw [h0, zero_add]
      have := hw.A_r
      rw [ite_eq_right (by omega)] at this
      exact_mod_cast this
    · have := hw.copyA t.toNat hpos (by omega)
      rw [ite_eq_right (by omega), ite_eq_left rfl, mixWords_A_t hl hcd hph hpos] at this
      push_cast at this ⊢
      rw [add_comm]; linarith
  have cS' : closedY μ.E (s.toNat + r) = 0 := by
    rcases Nat.lt_or_ge s.toNat v with hlt | hge
    · rw [closedY_interior (by omega) (by omega)]
      have := hw.copyA s.toNat hs1 hlt
      rw [ite_eq_left rfl, ite_eq_right (by omega), mixWords_A_s hl hcd hph] at this
      push_cast at this ⊢
      rw [add_comm]; linarith
    · rw [show s.toNat + r = span μ.E by omega]; exact closedY_span (by omega)
  intro x hx
  have hxr : (x + r) % r = x % r := Nat.add_mod_right x r
  have hxm : x % r = x := Nat.mod_eq_of_lt (by omega)
  by_cases h1 : x = t.toNat
  · rw [h1, cT, cT']; norm_num
  by_cases h2 : x = s.toNat
  · rw [h2, cS, cS']; norm_num
  rw [colJ _ (by omega) (by rw [hxr, hxm]; exact h1) (by rw [hxr, hxm]; exact h2),
    colJ x (by omega) (by rw [hxm]; exact h1) (by rw [hxm]; exact h2), hxr]

section HighHead

variable {μ : MarkedInner} (hl : μ.IsLegalNonempty) (hcd : μ.case = .d) {H L b k : ℕ}
    (hLH : L + H = μ.period.toNat + μ.width) (hvH : μ.width < H)
    (hHN : H < μ.period.toNat + μ.width)
    (hbL : L ≤ b) (hbH : b < H) (hkL : L < k) (hkH : k ≤ H) (hbr : b < μ.period.toNat)
    (hvk : μ.width < k) (hbk : b ≠ k) {S T : Diagram}
    (hS : IsConnectedSkew S) (hT : IsConnectedSkew T) (hNS : span S = H) (hNT : span T = H)
    (cutXS : ∀ x ≤ H, closedX S x = closedX μ.E x)
    (cutYS : ∀ x ≤ H, closedY S x = closedY μ.E x - if x = k then 1 else 0)
    (cutXT : ∀ x ≤ H, closedX T x = closedX μ.E (x + L))
    (cutYT : ∀ x ≤ H, closedY T x = closedY μ.E (x + L) + if x + L = b then 1 else 0)
include hl hcd hLH hvH hHN hbL hbH hkL hkH hbr hvk hbk hS hT hNS hNT cutXS cutYS cutXT cutYT

omit hkL hkH hbr hvk hT in
/-- **`ge:high-head`, the literal alternatives.**  A literal rotation of the children is
impossible, and for `H > r` literal children fold `J` by `ge:literal-mixed`. -/
theorem high_head_literal (hrm : RotationMates S T) (hHr : μ.period.toNat < H) :
    ZeroSecondConclusion μ := by
  have hNJ := span_E_nat hl
  set r := μ.period.toNat with hrdef
  set v := μ.width with hvdef
  rcases hrm with ⟨u, hu⟩ | ⟨u, hu⟩
  · have hX : ∀ x ≤ H, closedX μ.E (x + L) = closedX μ.E x := by
      intro x hx
      have e := closedX_translate hS u (k := x) (by omega)
      rw [← hu, cutXT x hx, cutXS x hx] at e
      exact e
    have hY : ∀ x ≤ H, closedY μ.E (x + L) ≤ closedY μ.E x := by
      intro x hx
      have e := closedY_translate hS u (k := x) (by omega)
      rw [← hu, cutYT x hx, cutYS x hx] at e
      split_ifs at e <;> linarith
    obtain ⟨χ, hχ, hpar, hp, -, -, -⟩ := literal_mixed_aligned hl hcd
      (Or.inl ⟨0, (SkewGluing.translate_zero).symm⟩) (L := L) (H := H)
      (by omega) (by omega) (by omega) (by rw [hNJ]; omega) hX hY
    have hgr : Nat.gcd r L ∣ r := Nat.gcd_dvd_left r L
    have hglt : Nat.gcd r L < r := by
      have := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right r L); omega
    have hGχ := period_toNat hχ.2.2.2
    have hpN : χ.ω.period.toNat = Nat.gcd r L := by
      have : (χ.ω.period.toNat : ℤ) = (Nat.gcd r L : ℤ) := by rw [hGχ]; exact hp
      exact_mod_cast this
    exact zero_second_finish hl χ.ω χ.D hχ
      ⟨0, by rw [SkewGluing.translate_zero]; exact hpar.symm⟩
      (by rw [hpN]; exact hgr) (by rw [hpN]; exact hglt)
  · exfalso
    have hSpos : 0 < span S := by omega
    have hrS := isConnectedSkew_rotate hS
    have e1 : ∀ y ≤ H, closedX T y = closedY S (H - y) := by
      intro y hy
      rw [hu, closedX_translate hrS u (by rw [span_rotate]; omega),
        closedX_rotate hS hSpos (by omega), hNS]
    have e2 : ∀ y ≤ H, closedY T y = closedX S (H - y) := by
      intro y hy
      rw [hu, closedY_translate hrS u (by rw [span_rotate]; omega),
        closedY_rotate hS hSpos (by omega), hNS]
    have a1 := e2 (b - L) (by omega)
    have a2 := e1 (H - b) (by omega)
    rw [cutYT _ (by omega), cutXS _ (by omega), show b - L + L = b by omega,
      ite_eq_left rfl] at a1
    rw [cutXT _ (by omega), cutYS _ (by omega), show H - (H - b) = b by omega,
      show H - b + L = H - (b - L) by omega, ite_eq_right hbk] at a2
    linarith

omit hvk hS hT in
/-- **`ge:high-head`, ordinary and EMPTY roots, at every head.**  Let the native row word of `J`
have period `g ∣ r`, `2 ≤ g`, with `g ≤ H - L`, `g < v` and `2 g < H`.  If `S` carries a proper
chart through a full legal ordinary or EMPTY marked inner `K` and `T` one through `K` or `K*`, then
`J` has the divisor exit. -/
theorem high_head_ordinary {g : ℕ} (hg2 : 2 ≤ g) (hgr : g ∣ μ.period.toNat)
    (hrow : ∀ x y, x < μ.period.toNat → y < μ.period.toNat → x % g = y % g →
      mnB (wordB μ.E) x = mnB (wordB μ.E) y)
    (hgA : g ≤ H - L) (hgv : g < μ.width) (hgH : 2 * g < H)
    {K : MarkedInner} {DS A' : Diagram}
    (hχS : (Chart.mk DS K).IsProperLegal) (hSc : (Chart.mk DS K).IsChartOf S)
    (hTch : ((Chart.mk A' K).IsProperLegal ∧ (Chart.mk A' K).IsChartOf T) ∨
      ((Chart.mk A' K.rotate).IsProperLegal ∧ (Chart.mk A' K.rotate).IsChartOf T))
    (hmix : ¬ K.case.IsMixed) : ZeroSecondConclusion μ := by
  obtain ⟨s, t, hph⟩ := hl.exists_phases
  have hwd := SkewGluing.FoldSupplied.IsLegalNonempty.mixWords hl hcd hph
  have hv1 := hwd.v_pos; have hvr := hwd.v_lt
  have hNJ := span_E_nat hl
  have rowJ := native_row_J hl hcd hph
  rw [hNJ] at rowJ
  set r := μ.period.toNat with hrdef
  set v := μ.width with hvdef
  have hKl : K.IsLegal := hχS.2.2.2
  have hf := two_le_period hχS
  have hGK := period_toNat hKl
  set f := K.period.toNat with hfdef
  have hf2 : 2 ≤ f := by have := hf; rw [← hGK] at this; exact_mod_cast this
  have hJc : IsConnectedSkew μ.E := hl.isConnectedSkew_E
  -- the chart of `S` bounds the period: `2 f ≤ H`
  have h2f : 2 * f ≤ H := by
    have hm2 := two_le_span_of_two_le_card hχS.1 hχS.2.1
    have hNSK : (span S : ℤ) = (span DS : ℤ) * K.period + K.width := by
      obtain ⟨v', hv'⟩ := hSc
      change S = SkewGluing.translate v' (K.compose DS) at hv'
      rw [hv', span_translate]; exact span_compose hχS.1 hKl
    rw [hNS, ← hGK] at hNSK
    have : (2 * f : ℤ) ≤ (span DS : ℤ) * f := by
      have : (2 : ℤ) ≤ span DS := by exact_mod_cast hm2
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have : (0 : ℤ) ≤ K.width := by positivity
    have : ((2 * f : ℕ) : ℤ) ≤ (H : ℤ) := by rw [hNSK]; push_cast; linarith
    exact_mod_cast this
  -- the row word of `J` has period `g` on `[0, N]`
  have hrowJ : ∀ x, x + g ≤ r + v → closedX μ.E (x + g) = closedX μ.E x := by
    intro x hx
    rw [rowJ _ hx, rowJ x (by omega)]
    apply hrow _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    rw [Nat.mod_mod_of_dvd _ hgr, Nat.mod_mod_of_dvd _ hgr, Nat.add_mod_right]
  -- `S` against its own `g`-translate: `f ∣ g`
  have hfg : f ∣ g := by
    refine zero_port_carried hχS hχS hmix hSc hSc rfl (u := g) (by omega) (by rw [hNS]; omega)
      fun x hx => ?_
    rw [hNS] at hx
    rw [cutXS _ (by omega), cutXS _ (by omega)]
    exact hrowJ x (by omega)
  have hfgle : f ≤ g := Nat.le_of_dvd (by omega) hfg
  -- the positive overlap: `T` is carried and `f ∣ L`
  have pos : ∀ x ≤ span S - L, closedX S (x + L) = closedX T x := by
    intro x hx
    rw [hNS] at hx
    rw [cutXS _ (by omega), cutXT _ (by omega)]
  obtain ⟨hχT, hTc⟩ := carried_of_window hχS hSc hTch hmix (by rw [hNS, hNT]) (u := L)
    (by omega) (by rw [hNS]; omega) (Or.inr pos)
  have hfL : f ∣ L := zero_port_carried hχT hχS hmix hTc hSc (by rw [hNS, hNT]) (u := L)
    (by omega) (by rw [hNT]; omega) (fun x hx => by rw [hNT, ← hNS] at hx; exact pos x hx)
  obtain ⟨A, hAχ, hAc, -, -⟩ := two_window_decode hJc (by rw [hNJ]; omega) hNS hNT
    (by omega) (α := b) (β := k) ⟨hbL, by omega⟩ ⟨by omega, hkH⟩ hbk cutXS cutYS cutXT cutYT
    hχS hSc hχT hTc (Or.inl hmix) hf hfL
  have hdr : f ∣ r := hfg.trans hgr
  have hdlt : f < r := by omega
  obtain ⟨χ, hχ, hpar, -, -, -, -, -⟩ := Chart.exists_parent_eq hAχ hAc
  exact zero_second_finish hl K A hAχ hAc hdr hdlt

omit hS hT in
/-- **`ge:high-head`, every root above the period.**  For `H > r`, the lower root goes through
`ge:two-window` on `J` itself. -/
theorem high_head_above (hHr : μ.period.toNat < H) {K : MarkedInner} {DS A' : Diagram}
    (hχS : (Chart.mk DS K).IsProperLegal) (hSc : (Chart.mk DS K).IsChartOf S)
    (hTch : ((Chart.mk A' K).IsProperLegal ∧ (Chart.mk A' K).IsChartOf T) ∨
      ((Chart.mk A' K.rotate).IsProperLegal ∧ (Chart.mk A' K.rotate).IsChartOf T)) :
    ZeroSecondConclusion μ := by
  obtain ⟨s, t, hph⟩ := hl.exists_phases
  have hwd := SkewGluing.FoldSupplied.IsLegalNonempty.mixWords hl hcd hph
  have hv1 := hwd.v_pos; have hvr := hwd.v_lt
  have hNJ := span_E_nat hl
  have rowJ := native_row_J hl hcd hph
  rw [hNJ] at rowJ
  have hJc : IsConnectedSkew μ.E := hl.isConnectedSkew_E
  obtain ⟨D, hDe⟩ : ∃ D, D + μ.width = H := ⟨H - μ.width, by omega⟩
  set r := μ.period.toNat with hrdef
  set v := μ.width with hvdef
  have hKl : K.IsLegal := hχS.2.2.2
  have hf := two_le_period hχS
  have hGK := period_toNat hKl
  set f := K.period.toNat with hfdef
  have hf2 : 2 ≤ f := by have := hf; rw [← hGK] at this; exact_mod_cast this
  have h2f : 2 * f ≤ H := by
    have hm2 := two_le_span_of_two_le_card hχS.1 hχS.2.1
    have hNSK : (span S : ℤ) = (span DS : ℤ) * K.period + K.width := by
      obtain ⟨v', hv'⟩ := hSc
      change S = SkewGluing.translate v' (K.compose DS) at hv'
      rw [hv', span_translate]; exact span_compose hχS.1 hKl
    rw [hNS, ← hGK] at hNSK
    have : (2 * f : ℤ) ≤ (span DS : ℤ) * f := by
      have : (2 : ℤ) ≤ span DS := by exact_mod_cast hm2
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have : (0 : ℤ) ≤ K.width := by positivity
    have : ((2 * f : ℕ) : ℤ) ≤ (H : ℤ) := by rw [hNSK]; push_cast; linarith
    exact_mod_cast this
  have hneg : ∀ x ≤ H - D, closedX T (x + D) = closedX S x := by
    intro x hx
    have e : x + D + L = x + r := by omega
    rw [cutXT _ (by omega), cutXS _ (by omega), e, rowJ _ (by omega), rowJ x (by omega),
      Nat.add_mod_right]
  have hcol : ∀ x ≤ H - D, closedY T (x + D) ≤ closedY S x := by
    intro x hx
    have e : x + D + L = x + r := by omega
    rw [cutYT _ (by omega), cutYS _ (by omega), e,
      ite_eq_right (show x + r ≠ b by omega), ite_eq_right (show x ≠ k by omega)]
    have := col_shift_le_J hl hcd hph x (by omega)
    linarith
  have hcov1 : f - 1 ≤ H - min L D := by
    rcases le_total L D with hle | hle
    · rw [min_eq_left hle]; omega
    · rw [min_eq_right hle]; omega
  have hcov2 : Nat.gcd f (min L D) - 1 ≤ H - max L D := by
    rcases le_total L D with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
      have := Nat.gcd_le_right (m := f) (n := L) (by omega)
      omega
    · rw [min_eq_right hle, max_eq_left hle]
      have := Nat.gcd_le_right (m := f) (n := D) (by omega)
      omega
  have hrLD : r = L + D := by omega
  by_cases hmix : K.case.IsMixed
  swap
  · obtain ⟨hfL, hfD, -, -, ⟨AJ, hAJ, hAJc, -, -⟩, -⟩ :=
      two_window_ordinary hJc (by rw [hNJ]; omega) hNS hNT (by omega) (by omega)
        (α := b) (β := k) ⟨hbL, by omega⟩ ⟨by omega, hkH⟩ hbk cutXS cutYS cutXT cutYT
        hneg hχS hSc hTch hmix hf hcov1 hcov2
    have hdr : f ∣ r := by rw [hrLD]; exact Nat.dvd_add hfL hfD
    exact zero_second_finish hl K AJ hAJ hAJc hdr (by omega)
  obtain ⟨-, -, -, K', hK'l, hK'd, hK'p, hg2, -, -, -, ⟨AJ, hAJ, hAJc, -, -⟩, -⟩ :=
    two_window_mixed hJc (by rw [hNJ]; omega) hNS hNT (by omega) (by omega) (by omega)
      (α := b) (β := k) ⟨hbL, by omega⟩ ⟨by omega, hkH⟩ hbk cutXS cutYS cutXT cutYT
      hneg hcol hχS hSc hTch hmix hf hcov1 hcov2
  have hGK' := period_toNat hK'l
  have hK'N : K'.period.toNat = Nat.gcd (Nat.gcd f L) D := by
    have : (K'.period.toNat : ℤ) = (Nat.gcd (Nat.gcd f L) D : ℤ) := by rw [hGK']; exact hK'p
    exact_mod_cast this
  have hgL : Nat.gcd (Nat.gcd f L) D ∣ L := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have hgD : Nat.gcd (Nat.gcd f L) D ∣ D := Nat.gcd_dvd_right _ _
  have hgf : Nat.gcd (Nat.gcd f L) D ≤ f :=
    Nat.le_of_dvd (by omega) ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
  have hdr : K'.period.toNat ∣ r := by rw [hK'N, hrLD]; exact Nat.dvd_add hgL hgD
  have hdlt : K'.period.toNat < r := by rw [hK'N]; omega
  exact zero_second_finish hl K' AJ hAJ hAJc hdr hdlt

/-- **`ge:high-head`**, assembled from lower FULL.  With `s_S = s_T`, `|S| < n` and `Jlower` below
`n`: for `H > r` every outcome gives the divisor exit; at every head, an ordinary or EMPTY lower
root gives it, once the native row word of `J` has period `g` with `g ≤ H - L`, `g < v`,
`2 g < H`. -/
theorem high_head (hst : cellSchur S = cellSchur T) {n : ℕ}
    (hJ : SkewRibbonPeriod.JointBelow n) (hSn : S.card < n) :
    (μ.period.toNat < H → ZeroSecondConclusion μ) ∧
    (∀ g : ℕ, 2 ≤ g → g ∣ μ.period.toNat →
      (∀ x y, x < μ.period.toNat → y < μ.period.toNat → x % g = y % g →
        mnB (wordB μ.E) x = mnB (wordB μ.E) y) →
      g ≤ H - L → g < μ.width → 2 * g < H →
      ∀ (K : MarkedInner) (DS A' : Diagram), (Chart.mk DS K).IsProperLegal →
        (Chart.mk DS K).IsChartOf S →
        (((Chart.mk A' K).IsProperLegal ∧ (Chart.mk A' K).IsChartOf T) ∨
          ((Chart.mk A' K.rotate).IsProperLegal ∧ (Chart.mk A' K.rotate).IsChartOf T)) →
        ¬ K.case.IsMixed → ZeroSecondConclusion μ) := by
  refine ⟨fun hHr => ?_, fun g hg2 hgr hrow hgA hgv hgH K DS A' hχS hSc hTch hmix =>
    high_head_ordinary hl hcd hLH hvH hHN hbL hbH hkL hkH hbr hbk hNS hNT cutXS cutYS
      cutXT cutYT hg2 hgr hrow hgA hgv hgH hχS hSc hTch hmix⟩
  by_cases hrm : RotationMates S T
  · exact high_head_literal hl hcd hLH hvH hHN hbL hbH hbk hS hNS hNT cutXS cutYS
      cutXT cutYT hrm hHr
  obtain ⟨χ, hmin, hTf⟩ := (lower_full_all hJ hS hSn).2.2 T ⟨hT, hst.symm⟩ hrm
  obtain ⟨hχp, hχS, -⟩ := hmin
  obtain ⟨F', ⟨A', hA', hA'2, -, hF'⟩, u, hu⟩ := hTf
  have hKl : χ.ω.IsLegal := hχp.2.2.2
  have hTch : ((Chart.mk A' χ.ω).IsProperLegal ∧ (Chart.mk A' χ.ω).IsChartOf T) ∨
      ((Chart.mk A' χ.ω.rotate).IsProperLegal ∧ (Chart.mk A' χ.ω.rotate).IsChartOf T) := by
    rcases hF' with rfl | rfl
    · exact Or.inl ⟨⟨hA', hA'2, hχp.2.2.1, hKl⟩, u, hu⟩
    · refine Or.inr ⟨⟨hA', hA'2, ?_, isLegal_rotate hKl⟩, u, hu⟩
      change 2 ≤ (SkewGluing.rotate χ.ω.E).card
      rw [Chart.card_rotate]; exact hχp.2.2.1
  exact high_head_above hl hcd hLH hvH hHN hbL hbH hkL hkH hbr hvk hbk hNS hNT cutXS
    cutYS cutXT cutYT hHr (K := χ.ω) (DS := χ.D) hχp hχS hTch

omit hcd hbL hbH hkL hkH hbr hvk hbk hS hT hNS hNT cutXS cutYS cutXT cutYT in
/-- **The maximal-head bound gives the period bounds** (proof of `ge:high-head`).  With
`δ = v - w > 0`, `g = gcd(r, δ) ≥ 2`, `g ∤ v`, and the earned bound
`2 H ≥ N + δ + |v - s - t|`: `g ≤ H - L`, `g < v`, and `2 g < H`. -/
theorem period_bounds_of_head {w : ℕ} {s t : ℤ} (hδ : 0 < (μ.width : ℤ) - w)
    (hg2 : 2 ≤ Nat.gcd μ.period.toNat (μ.width - w))
    (hgv : ¬ Nat.gcd μ.period.toNat (μ.width - w) ∣ μ.width)
    (hhead : (μ.period.toNat : ℤ) + μ.width + ((μ.width : ℤ) - w) + |(μ.width : ℤ) - s - t|
      ≤ 2 * H) :
    Nat.gcd μ.period.toNat (μ.width - w) ≤ H - L ∧
      Nat.gcd μ.period.toNat (μ.width - w) < μ.width ∧
      2 * Nat.gcd μ.period.toNat (μ.width - w) < H := by
  have hvr : μ.width < μ.period.toNat := by
    have := hl.width_lt_period
    have hG := period_toNat hl.1
    have hwz : μ.widthZ = (μ.width : ℤ) := rfl
    omega
  set r := μ.period.toNat
  set v := μ.width
  have hwv : w < v := by omega
  have hw0 : 0 < w := by
    by_contra h0
    have hw : w = 0 := by omega
    apply hgv
    have := Nat.gcd_dvd_right r (v - w)
    rwa [hw, Nat.sub_zero] at this ⊢
  have hgδ : Nat.gcd r (v - w) ≤ v - w := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
  have hab := abs_nonneg ((v : ℤ) - s - t)
  have hgr : Nat.gcd r (v - w) ∣ r := Nat.gcd_dvd_left _ _
  have h2g : 2 * Nat.gcd r (v - w) ≤ r := by
    obtain ⟨c, hc⟩ := hgr
    have : 2 ≤ c := by
      by_contra hc2
      interval_cases c <;> omega
    nlinarith
  refine ⟨by push_cast at hhead; omega, by omega, ?_⟩
  push_cast at hhead
  omega

omit hvk hS hT in
/-- **`ge:high-head`, ordinary and EMPTY roots, from the maximal-head bound.**  With
`δ = v - w > 0`, complete native row period `g = gcd(r, δ) ≥ 2`, `g ∤ v`, and
`2 H ≥ N + δ + |v - s - t|`, an ordinary or EMPTY lower root gives the divisor exit at every
head. -/
theorem high_head_ordinary_of_head {w : ℕ} {s t : ℤ} (hδ : 0 < (μ.width : ℤ) - w)
    (hg2 : 2 ≤ Nat.gcd μ.period.toNat (μ.width - w))
    (hgv : ¬ Nat.gcd μ.period.toNat (μ.width - w) ∣ μ.width)
    (hhead : (μ.period.toNat : ℤ) + μ.width + ((μ.width : ℤ) - w) + |(μ.width : ℤ) - s - t|
      ≤ 2 * H)
    (hrow : ∀ x y, x < μ.period.toNat → y < μ.period.toNat →
      x % Nat.gcd μ.period.toNat (μ.width - w) = y % Nat.gcd μ.period.toNat (μ.width - w) →
      mnB (wordB μ.E) x = mnB (wordB μ.E) y)
    {K : MarkedInner} {DS A' : Diagram}
    (hχS : (Chart.mk DS K).IsProperLegal) (hSc : (Chart.mk DS K).IsChartOf S)
    (hTch : ((Chart.mk A' K).IsProperLegal ∧ (Chart.mk A' K).IsChartOf T) ∨
      ((Chart.mk A' K.rotate).IsProperLegal ∧ (Chart.mk A' K.rotate).IsChartOf T))
    (hmix : ¬ K.case.IsMixed) : ZeroSecondConclusion μ := by
  obtain ⟨hgA, hgv', hgH⟩ := period_bounds_of_head hl hLH hvH hHN hδ hg2 hgv hhead
  exact high_head_ordinary hl hcd hLH hvH hHN hbL hbH hkL hkH hbr hbk hNS hNT cutXS cutYS
    cutXT cutYT hg2 (Nat.gcd_dvd_left _ _) hrow hgA hgv' hgH hχS hSc hTch hmix

omit hbL hbH hkL hkH hbr hvk hbk hT hNT cutYS cutXT cutYT in
/-- **`ge:high-head`, the head `H = r` is impossible**: the head `H` is a present row of `S`,
while the native row class of zero is absent from `J`. -/
theorem head_ne_period : H ≠ μ.period.toNat := by
  intro hHr
  obtain ⟨s, t, hph⟩ := hl.exists_phases
  have hNJ := span_E_nat hl
  have rowJ := native_row_J hl hcd hph
  have hc := cutXS H le_rfl
  rw [← hNS, closedX_span (by rw [hNS]; omega), hNS, rowJ H (by rw [hNJ]; omega), hHr,
    Nat.mod_self] at hc
  simp [mnB] at hc

end HighHead

end SkewRibbonRecognition
