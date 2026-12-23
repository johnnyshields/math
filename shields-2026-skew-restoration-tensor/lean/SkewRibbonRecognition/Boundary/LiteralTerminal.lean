-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/LiteralTerminal.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/LiteralTerminal.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/LiteralTerminal.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.TerminalSigned
import SkewRibbonRecognition.Boundary.InnerFold
import SkewRibbonRecognition.BoundaryApp.Rectangle
import SkewRibbonRecognition.BoundaryApp.EndpointSplice

/-!
# The literal terminal children

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "The original terminal coface and its
genuine endpoint exits" (`app:boundary`, `ge:terminal-signed`), the case `T = S`: the full cut
identities give an `L`-comparison of `J`, the finite rectangle construction `ge:rectangle` gives
an actual period-`L` chart of `J` (or `J` is a rectangle at `L = 1`), and the comparison of that
chart with itself under the original shift `r` either aligns, folds at `d = gcd(L, r) ≥ 2`, or
returns the endpoint `s = v`, `t = 0`.

* `ord_two_copy`: the two-copy comparison of a positive type-(a) legal mark,
  `X_J(x + r) - X_J(x) = [x = s]`, `Y_J(x + r) - Y_J(x) = -[x = t]` on `[0, v]`.
* `rotate_rectangle`: a rectangle is a translate of its rotation.
* `literal_terminal`: the conclusion of the literal case.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied MarkedInner Finset

/-! ### The two-copy comparison of the original mark -/

/-- **The two copies of a type-(a) mark.** -/
theorem ord_two_copy {μ : MarkedInner} (hl : μ.IsLegalNonempty) (hca : μ.case = .a) {s t : ℤ}
    (hph : μ.IsPhases s t) :
    ∀ x ≤ μ.width, closedX μ.E (x + μ.period.toNat) - closedX μ.E x =
        (if x = s.toNat then 1 else 0) ∧
      closedY μ.E (x + μ.period.toNat) - closedY μ.E x = -(if x = t.toNat then 1 else 0) := by
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.ordWords hl hca hph
  have hv1 := hw.v_pos; have hvr := hw.v_lt; have ht := hw.t_lt; have hs2 := hw.s_le
  have hs1 := hw.s_pos
  have hN : span μ.E = μ.period.toNat + μ.width := span_E_nat hl
  set r := μ.period.toNat
  set v := μ.width
  intro x hx
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · rw [zero_add, closedX_zero, closedY_zero, closedX_interior (by omega) (by omega),
      closedY_interior (by omega) (by omega)]
    have e1 := hw.B_r
    have e2 := hw.A_r
    rw [e1, e2, ite_eq_right (show (0 : ℕ) ≠ s.toNat by omega)]
    rcases Nat.eq_zero_or_pos t.toNat with h0 | hpos
    · rw [ite_eq_right (by omega), ite_eq_left h0.symm]; norm_num
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)]; norm_num
  rcases Nat.lt_or_ge x v with hxv | hxv
  · rw [closedX_interior (by omega) (by omega), closedY_interior (by omega) (by omega),
      closedX_interior hx0 (by omega), closedY_interior hx0 (by omega)]
    have e1 := hw.copyB x hx0 hxv
    have e2 := hw.copyA x hx0 hxv
    rw [show ((x + r : ℕ) : ℤ) = ((r + x : ℕ) : ℤ) by rw [Nat.add_comm], e1, e2]
    constructor <;> ring
  · have hxv' : x = v := by omega
    subst hxv'
    rw [show μ.width + r = span μ.E by omega, closedX_span (by omega), closedY_span (by omega),
      closedX_interior hx0 (by omega), closedY_interior hx0 (by omega)]
    have e1 := hw.B_v
    have e2 := hw.A_v
    rw [e1, e2, ite_eq_right (show μ.width ≠ t.toNat by omega)]
    by_cases hsv : s.toNat < μ.width
    · rw [ite_eq_left hsv, ite_eq_right (by omega)]; norm_num
    · rw [ite_eq_right hsv, ite_eq_left (by omega)]; norm_num

/-! ### Rectangles -/

/-- A rectangle is a translate of its rotation. -/
theorem rotate_rectangle {P : Diagram} (hP : IsRectangleDiagram P) :
    ∃ w, SkewGluing.rotate P = SkewGluing.translate w P := by
  obtain ⟨a, b, c, d, -, -, rfl⟩ := hP
  refine ⟨(-(a + b), -(c + d)), ?_⟩
  ext ⟨x, y⟩
  simp only [SkewGluing.rotate, SkewGluing.translate, Finset.mem_image, Finset.product_eq_sprod,
    Finset.mem_product, Finset.mem_Icc, Prod.exists, Prod.mk.injEq, Prod.neg_mk, Prod.mk_add_mk]
  constructor
  · rintro ⟨x', y', ⟨⟨h1, h2⟩, h3, h4⟩, rfl, rfl⟩
    exact ⟨a + b - x', c + d - y', ⟨⟨by omega, by omega⟩, by omega, by omega⟩, by ring, by ring⟩
  · rintro ⟨x', y', ⟨⟨h1, h2⟩, h3, h4⟩, rfl, rfl⟩
    exact ⟨a + b - x', c + d - y', ⟨⟨by omega, by omega⟩, by omega, by omega⟩, by ring, by ring⟩

/-! ### The literal case -/

/-- **The literal `L`-comparison.**  Let `μ` be a legal type-(a) mark of period `r` and width
`v`, phases `(s, t)`, on `J = μ.E`, and let `J` satisfy an `L`-comparison with one row error at
`eX` and one column error at `eY`, with `1 ≤ L ≤ s`, `t + L ≤ v` and `h_J(L - 1) = 1`.  Then `J` is
a translate of `J*`, or `J` has an actual proper legal chart whose period divides `r` and is below
`r`, or `s = v` and `t = 0`. -/
theorem literal_core {μ : MarkedInner} (hl : μ.IsLegalNonempty) (hca : μ.case = .a)
    {s t : ℤ} (hph : μ.IsPhases s t) {L eX eY : ℕ}
    (hL1 : 1 ≤ L) (hLs : L ≤ s.toNat) (htv : t.toNat + L ≤ μ.width)
    (hH : closedHeight μ.E (L - 1) = 1)
    (hX : ∀ x, x + L ≤ span μ.E → closedX μ.E (x + L) - closedX μ.E x = if x = eX then 1 else 0)
    (hY : ∀ x, x + L ≤ span μ.E → closedY μ.E (x + L) - closedY μ.E x =
      if x = eY then -1 else 0) :
    (∃ w, SkewGluing.rotate μ.E = SkewGluing.translate w μ.E) ∨
      (∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf μ.E ∧ χ.period ∣ μ.period ∧
        χ.period < μ.period) ∨
      (s.toNat = μ.width ∧ t.toNat = 0) := by
  have hJ : IsConnectedSkew μ.E := hl.isConnectedSkew_E
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.ordWords hl hca hph
  have hv1 := hw.v_pos; have hvr := hw.v_lt; have ht := hw.t_lt; have hs2 := hw.s_le
  have hNJ : span μ.E = μ.period.toNat + μ.width := span_E_nat hl
  have hrZ : ((μ.period.toNat : ℕ) : ℤ) = μ.period := hl.1.period_toNat_cast
  set r := μ.period.toNat with hrdef
  set v := μ.width with hvdef
  set N := span μ.E with hNdef
  obtain ⟨hrect2, hrect1⟩ := rectangle_statement μ.E L (N / L) (N % L) eX eY hJ hL1
    (by omega) (Nat.div_add_mod' N L).symm
    (by
      have : 2 * L ≤ N := by omega
      exact (Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.mul_comm]; omega))
    (Nat.mod_lt _ (by omega)) hH hX hY
  rcases Nat.eq_or_lt_of_le hL1 with hL | hL
  · exact Or.inl (rotate_rectangle (hrect1 hL.symm))
  obtain ⟨χ, hχ, hχJ, hχper, hχmix, hχw, -, -, -⟩ := hrect2 hL
  have hχL : χ.ω.period.toNat = L := by
    change χ.period.toNat = L; rw [hχper]; simp
  by_cases hLr : L ∣ r
  · refine Or.inr (Or.inl ⟨χ, hχ, hχJ, ?_, ?_⟩)
    · rw [hχper, ← hrZ]; exact_mod_cast hLr
    · rw [hχper, ← hrZ]; exact_mod_cast (show L < r by omega)
  -- the comparison of the chart with itself under the shift `r`
  obtain ⟨hNχ, pX, pY, hrel, cX, cY⟩ := chart_bridge_ordinary hχ hχmix hχJ
  rw [hχL] at hNχ cX cY
  have hm2 := two_le_span_of_two_le_card hχ.1 hχ.2.1
  have hag : χ.ω.width < L := by rw [hχw]; exact Nat.mod_lt _ (by omega)
  have hpX := cX.le
  have hpY := cY.le
  have h2c := ord_two_copy hl hca hph
  obtain ⟨c, hc01, -, -, -, -, f1, f1', hc0, hc1⟩ := window_ports cX cY cX cY hL hm2 hag
    (show 0 < r by omega) (V := v) (eX := s.toNat) (eY := t.toNat) (by omega)
    (Or.inl ⟨hLs, by omega⟩) hs2 ht.le
    (fun x hx => (h2c x hx).1) (fun x hx => (h2c x hx).2)
    (add_mod_ne_self_of_not_dvd (by omega) hLr) (add_mod_ne_self_of_not_dvd (by omega) hLr)
  have hc0' : c = 0 := by
    rcases hc01 with h | h
    · exact h
    · obtain ⟨h1, -⟩ := hc1 h; omega
  subst hc0'
  obtain ⟨hcapX, hcapY⟩ := hc0 rfl
  have hPX := periodic_of_agree (by omega) (fun _ _ => rfl) f1
  have hPY' := periodic_of_agree (by omega) (fun _ _ => rfl) f1'
  have hPY : ∀ x < L, filledNative (closedY μ.E) pY 0 ((x + r) % L) =
      filledNative (closedY μ.E) pY 0 x := by
    intro x hx
    have e := hPY' x hx
    rw [filledNative_compl, filledNative_compl] at e
    linarith
  set d := Nat.gcd r L with hddef
  have hdL : d < L := by
    rcases (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right r L)).lt_or_eq with h | h
    · exact h
    · exact absurd (h ▸ Nat.gcd_dvd_left r L) hLr
  by_cases hd1 : d = 1
  · -- `d = 1`: both filled words are constant
    right; right
    have hcX := classConst_of_shift (show 0 < L by omega) hPX
    have hcY := classConst_of_shift (show 0 < L by omega) hPY
    rw [← hddef, hd1] at hcX hcY
    have zX : ∀ z < L, filledNative (closedX μ.E) pX 0 z = 0 := by
      intro z hz
      rw [hcX z 0 hz (by omega) (by rw [Nat.mod_one, Nat.mod_one])]
      unfold filledNative; split_ifs <;> simp [closedX_zero]
    have hpY0 : pY = 0 := by
      by_contra hne
      have e1 := hcY pY 0 (by omega) (by omega) (by rw [Nat.mod_one, Nat.mod_one])
      unfold filledNative at e1
      rw [ite_eq_left rfl, ite_eq_right (Ne.symm hne), closedY_zero] at e1
      norm_num at e1
    -- the closed top `X_J(N) = 1` sits at residue `a`, so `pX = a`
    have hpXa : pX = χ.ω.width := by
      by_contra hne
      have e := cX.word.add_mul_eq (span χ.D) χ.ω.width (by omega)
        (by rw [Nat.mod_eq_of_lt hag]; exact Ne.symm hne)
      rw [show χ.ω.width + span χ.D * L = N by omega, closedX_span (by omega)] at e
      have := zX χ.ω.width hag
      unfold filledNative at this
      rw [ite_eq_right (Ne.symm hne)] at this
      rw [this] at e
      norm_num at e
    exact ⟨by omega, by omega⟩
  -- `d ≥ 2`: the fold
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_right _ (by omega)
  have hχeq : χ = Chart.mk χ.D χ.ω := rfl
  rw [hχeq] at hχ hχJ
  obtain ⟨χ', h1, h2, h3⟩ := fold_chart_any hχ hχJ hχmix hrel (ρ := r) (c := 0) (Or.inl rfl)
    (by rw [hχL]; exact hPX) (by rw [hχL]; exact hPY) (by rw [hχL]; omega)
    (by rw [hχL]; exact hdL)
  refine Or.inr (Or.inl ⟨χ', h1, h2, ?_, ?_⟩)
  · rw [h3, hχL, ← hrZ]; exact_mod_cast Nat.gcd_dvd_left r L
  · rw [h3, hχL, ← hrZ]; exact_mod_cast (show d < r by omega)


/-- **`ge:terminal-signed`, literal children.**  Let `μ` be a legal type-(a) mark of period `r`
and width `v`, phases `(s, t)`, on `J = μ.E`, and let the cut children of `J` at the shift `L` be
literally equal, with `1 ≤ L ≤ s`, `t + L ≤ v`, `L ≤ ℓ` and `h_J(L - 1) = 1`.  Then `J` is a
translate of `J*`, or `J` has an actual proper legal chart whose period divides `r` and is below
`r`, or `s = v` and `t = 0`. -/
theorem literal_terminal {μ : MarkedInner} (hl : μ.IsLegalNonempty) (hca : μ.case = .a)
    {s t : ℤ} (hph : μ.IsPhases s t) {S T : Diagram} {h L j ℓ : ℕ}
    (hc : SignedCuts μ.E h L j ℓ S T) (hlit : ∃ u, T = SkewGluing.translate u S)
    (hL1 : 1 ≤ L) (hLs : L ≤ s.toNat) (htv : t.toNat + L ≤ μ.width) (hLℓ : L ≤ ℓ)
    (hH : closedHeight μ.E (L - 1) = 1) :
    (∃ w, SkewGluing.rotate μ.E = SkewGluing.translate w μ.E) ∨
      (∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf μ.E ∧ χ.period ∣ μ.period ∧
        χ.period < μ.period) ∨
      (s.toNat = μ.width ∧ t.toNat = 0) := by
  have hJ : IsConnectedSkew μ.E := hl.isConnectedSkew_E
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.ordWords hl hca hph
  have hv1 := hw.v_pos; have hvr := hw.v_lt; have ht := hw.t_lt; have hs2 := hw.s_le
  have hNJ : span μ.E = μ.period.toNat + μ.width := span_E_nat hl
  have hrZ : ((μ.period.toNat : ℕ) : ℤ) = μ.period := hl.1.period_toNat_cast
  set r := μ.period.toNat with hrdef
  set v := μ.width with hvdef
  set N := span μ.E with hNdef
  have hN := hc.span_L
  have hlc := literal_children hc hlit
  -- the `L`-comparison of `J`
  have hX : ∀ x, x + L ≤ N → closedX μ.E (x + L) - closedX μ.E x =
      if x = ℓ - L then 1 else 0 := by
    intro x hx
    rw [(hlc x (by omega)).1]
    by_cases h1 : x = ℓ - L
    · rw [ite_eq_left (by omega), ite_eq_left h1]
    · rw [ite_eq_right (by omega), ite_eq_right h1]
  have hY : ∀ x, x + L ≤ N → closedY μ.E (x + L) - closedY μ.E x =
      if x = j then -1 else 0 := by
    intro x hx
    rw [(hlc x (by omega)).2]
    split_ifs <;> norm_num
  exact literal_core hl hca hph hL1 hLs htv hH hX hY

end SkewRibbonRecognition
