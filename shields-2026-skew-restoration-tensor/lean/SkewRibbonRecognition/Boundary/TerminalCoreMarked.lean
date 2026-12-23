-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/TerminalCoreMarked.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/TerminalCoreMarked.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/TerminalCoreMarked.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.TerminalCore
import SkewRibbonRecognition.Children.TerminalChildrenMarked

/-!
# The terminal orientation with mark factors

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ge:terminal-signed`: the terminal `G`- and
`P`-pair theorems with the coface relation carrying a ratio `m₁ / m₂` of mark factors of ceiling at
most the width.  The proofs are those of `terminal_core`, `terminal_core_any`, `terminal_P_core`,
`terminal_P_any`, with the children from `terminal_children_marked`, `terminal_P_children_marked`;
under the own-field swap of a negative `ε` the two marks exchange.

* `terminal_core_marked`, `terminal_core_any_marked`, `terminal_P_core_marked`,
  `terminal_P_any_marked`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied MarkedInner Finset

theorem terminal_core_marked {μ : MarkedInner} (hl : μ.IsLegalNonempty)
    (hca : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t) (jk : Fin (cellProfile μ.E).1)
    {m₁ m₂ : Lambda} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hm₁v : m₁ ∈ lowLetters μ.width)
    (hm₂v : m₂ ∈ lowLetters μ.width)
    {J₂ : Diagram} (hJ₂ : J₂ = μ.rotate.E) (jk' : Fin (cellProfile J₂).1) {c : ℚ}
    (heq : cofaceG (cellProfile J₂).2 jk' = (c : FractionRing Lambda) * (algebraMap Lambda (FractionRing Lambda) m₁ / algebraMap Lambda (FractionRing Lambda) m₂) *
      cofaceG (cellProfile μ.E).2 jk)
    (hjr : μ.period ≤ properCols (cellProfile μ.E).2 jk)
    (hε : properCols (cellProfile J₂).2 jk' =
      properCols (cellProfile μ.E).2 jk + ((μ.width : ℤ) - s - t))
    (hε0 : 0 ≤ (μ.width : ℤ) - s - t) {n : ℕ} (hJn : SkewRibbonPeriod.JointBelow n)
    (hn : μ.E.card < n) :
    (∃ w, SkewGluing.rotate μ.E = SkewGluing.translate w μ.E) ∨
      (∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf μ.E ∧ χ.period ∣ μ.period ∧
        χ.period < μ.period) ∨
      (s.toNat = μ.width ∧ t.toNat = 0) := by
  subst hJ₂
  have hJ : IsConnectedSkew μ.E := hl.isConnectedSkew_E
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.ordWords hl hca hph
  have hv1 := hw.v_pos; have hvr := hw.v_lt; have ht := hw.t_lt; have hs2 := hw.s_le
  have hs1 := hw.s_pos
  have hNJ : span μ.E = μ.period.toNat + μ.width := span_E_nat hl
  have hrZ : ((μ.period.toNat : ℕ) : ℤ) = μ.period := hl.1.period_toNat_cast
  have hs0 := hph.1; have ht0 := hph.2.2.1
  have hsN : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg (by omega)
  have htN : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg (by omega)
  set r := μ.period.toNat with hrdef
  set v := μ.width with hvdef
  set N := span μ.E with hNdef
  obtain ⟨h, S, T, hc, hst, hSa, hTa, hjh, hkh, hhN⟩ :=
    terminal_children_marked hJ jk jk' (J := μ.E) hm₁ hm₂ hm₁v hm₂v (by omega)
      (by change (μ.width : ℤ) < properCols (cellProfile μ.rotate.E).2 jk'; omega) heq
  set jZ := properCols (cellProfile μ.E).2 jk with hjZ
  set j := jZ.toNat with hjdef
  set L := N - h with hLdef
  set ℓ := N - (properCols (cellProfile (SkewGluing.rotate μ.E)).2 jk').toNat with hℓdef
  have hjj : (j : ℤ) = jZ := Int.toNat_of_nonneg (by omega)
  have hkk : ((properCols (cellProfile (SkewGluing.rotate μ.E)).2 jk').toNat : ℤ) =
      jZ + ((v : ℤ) - s - t) := by
    rw [Int.toNat_of_nonneg (by change 0 ≤ properCols (cellProfile μ.rotate.E).2 jk'; omega)]
    exact hε
  change properCols (cellProfile μ.rotate.E).2 jk' ≤ (h : ℤ) at hkh
  have hkh' : ((properCols (cellProfile (SkewGluing.rotate μ.E)).2 jk').toNat : ℤ) ≤ h := by
    rw [Int.toNat_of_nonneg (by change 0 ≤ properCols (cellProfile μ.rotate.E).2 jk'; omega)]
    exact hkh
  have hjr' : r ≤ j := by omega
  have hjh' : j ≤ h := by omega
  have hrh : r ≤ h := by omega
  have hLv : L ≤ v := by omega
  have hℓv : ℓ ≤ v := by omega
  have hLℓ : L ≤ ℓ := by omega
  have hjN : j < N := by omega
  obtain ⟨hL1, hH1⟩ := signedCuts_heights hJ hc hjN hjh' hLℓ (by omega)
  have hLs : L ≤ s.toNat := terminal_L_le hl hca hph hL1 hLv hH1
  have hbal : ℓ + j + (v - s.toNat - t.toNat) = h + L := by omega
  -- the two comparisons, in their normal order
  have two := ord_two_copy hl hca hph
  have hW : ∀ x ≤ v, closedX T (x + (r - L)) - closedX S x = (if x = s.toNat then 1 else 0) ∧
      closedY T (x + (r - L)) - closedY S x = -(if x = t.toNat then 1 else 0) :=
    fun x hx => hc.signed_W (r := r) (v := v) (by omega) (by omega) hvr hℓv hjr'
      (fun y hy => (two y hy).1) (fun y hy => (two y hy).2) hx
  have hG : ∀ x, L ≤ x → x ≤ h → closedX T (x - L) - closedX S x = -(if x = ℓ then 1 else 0) ∧
      closedY T (x - L) - closedY S x = if x = j then 1 else 0 :=
    fun x h1 h2 => hc.signed_G h1 h2
  have hST : span S = span T := by rw [hc.spanS, hc.spanT]
  -- the rotated children
  have rotExit : (∃ u, T = SkewGluing.translate u (SkewGluing.rotate S)) →
      ∃ w, SkewGluing.rotate μ.E = SkewGluing.translate w μ.E :=
    fun hrot => rotated_children hJ hc (by omega) (by omega) (by omega) hrot
  -- the literal children
  have litExit : (∃ u, T = SkewGluing.translate u S) →
      (∃ w, SkewGluing.rotate μ.E = SkewGluing.translate w μ.E) ∨
        (∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf μ.E ∧ χ.period ∣ μ.period ∧
          χ.period < μ.period) ∨ (s.toNat = μ.width ∧ t.toNat = 0) :=
    fun hlit => literal_terminal hl hca hph hc hlit hL1 hLs (by omega) hLℓ hH1
  by_cases hrm : RotationMates S T
  · rcases hrm with hlit | hrot
    · exact litExit hlit
    · exact Or.inl (rotExit hrot)
  -- lower FULL on `S`
  have hSn : S.card < n := lt_trans hSa hn
  obtain ⟨χ, hmin, hTf⟩ := (lower_full_all hJn hc.connS hSn).2.2 T ⟨hc.connT, hst.symm⟩ hrm
  obtain ⟨hχp, hχS, -⟩ := hmin
  obtain ⟨F', ⟨A', hA', hA'2, hQ, hF'⟩, u, hu⟩ := hTf
  have hKl : χ.ω.IsLegal := hχp.2.2.2
  have hχS' : (Chart.mk χ.D χ.ω).IsChartOf S := hχS
  have hχp' : (Chart.mk χ.D χ.ω).IsProperLegal := hχp
  have hTch : ((Chart.mk A' χ.ω).IsProperLegal ∧ (Chart.mk A' χ.ω).IsChartOf T) ∨
      ((Chart.mk A' χ.ω.rotate).IsProperLegal ∧ (Chart.mk A' χ.ω.rotate).IsChartOf T) := by
    rcases hF' with rfl | rfl
    · exact Or.inl ⟨⟨hA', hA'2, hχp.2.2.1, hKl⟩, u, hu⟩
    · refine Or.inr ⟨⟨hA', hA'2, ?_, isLegal_rotate hKl⟩, u, hu⟩
      change 2 ≤ (SkewGluing.rotate χ.ω.E).card
      rw [Chart.card_rotate]; exact hχp.2.2.1
  have hAB : cellSchur χ.D = cellSchur A' := hQ.symm
  -- a line outer
  have hline : ¬ (LineOuter χ.D ∨ LineOuter A') := fun hl' =>
    hrm (mates_of_line hχp' hχS' hTch hAB hl')
  have hm2 := two_le_span_of_two_le_card hχp.1 hχp.2.1
  have hm3 : 3 ≤ span χ.D := by
    by_contra h3
    exact hline (Or.inl (line_of_span_two hχp.1 (by omega)))
  have hSspan : span S = h := hc.spanS
  -- mixed lower roots
  by_cases hmix : χ.ω.case.IsMixed
  · exfalso
    rcases hTch with ⟨hχ', hT⟩ | ⟨hχ', hT⟩
    · exact carried_mixed_excluded hχp' hχS' hχ' hT hmix hST hc.connS hc.connT hm3
        (R := r) (V := v) (L := L) (D := r - L) (p := s.toNat) (q := t.toNat) (ℓ := ℓ) (j := j)
        (by omega) rfl (by omega) (by omega) hLs (by omega) hLℓ hℓv hjr' (by omega)
        (Or.inl ⟨rfl, rfl⟩) hW (fun x h1 h2 => hG x h1 (by omega))
    · exact hrm (crossedMixedRoot χ.ω χ.D A' S T r v L (r - L) s.toNat t.toNat ℓ j hχp' hχS' hχ' hT hmix hAB
        hST hm3 (by omega) rfl (by omega) (by omega) hLs (by omega) hLℓ hℓv hjr' (by omega)
        (by omega) hW (fun x h1 h2 => hG x h1 (by omega)))
  -- ordinary and EMPTY lower roots: the long window
  rcases lt_or_ge L χ.ω.period.toNat with hLg | hgL
  · exfalso
    exact hrm (long_window hχp' hχS' hmix hTch hAB hST (by omega) hLg ⟨hLℓ, by omega⟩
      (fun x h1 h2 => (hG x h1 (by omega)).1))
  rcases terminal_root hJ (r := r) (V := v) (D := r - L) (p := s.toNat) (q := t.toNat)
      (e₁ := s.toNat) (e₂ := t.toNat) (α := ℓ) (β := j) hc (by omega) (by omega) (by omega)
      hLs (by omega) hLℓ hℓv hjr' hjh' (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hW hG hχp' hχS'
      hTch hmix hgL with hrot | hlit | ⟨M, AJ, h1, h2, h3, h4, -, -⟩ | hend | ⟨hℓL, hjH, hgLd, hrow, -⟩
  · exact Or.inl hrot
  · exact litExit hlit
  · refine Or.inr (Or.inl ⟨Chart.mk AJ M, h1, h2, ?_, ?_⟩)
    · change M.period ∣ μ.period; rw [← hrZ]; exact h3
    · change M.period < μ.period; rw [← hrZ]; exact h4
  · exact Or.inr (Or.inr hend.2)
  -- the gcd-one shared cap test: the true missing row `X_J(s) = 0`
  exfalso
  have hsJ : closedX μ.E s.toNat = 0 := by
    rw [closedX_interior (by omega) (by omega)]; exact hw.capB
  have hXS := hc.cutXS s.toNat (by omega)
  rw [hsJ] at hXS
  set g := χ.ω.period.toNat with hgdef
  have hgs : s.toNat % g = 0 := by
    by_contra hne
    have := ((hrow rfl s.toNat (by omega)).1 hne).1
    omega
  have hsL : L < s.toNat := by
    rcases Nat.lt_or_ge L s.toNat with h' | h'
    · exact h'
    · exact absurd (show g ∣ L by rw [show L = s.toNat by omega]; exact Nat.dvd_of_mod_eq_zero hgs)
        hgLd
  have e := (hG s.toNat (by omega) (by omega)).1
  rw [hXS, if_neg (by omega)] at e
  have hmod : (s.toNat - L) % g ≠ 0 := by
    intro h0
    apply hgLd
    have h1 := Nat.dvd_of_mod_eq_zero hgs
    have h2 := Nat.dvd_of_mod_eq_zero h0
    have := Nat.dvd_sub h1 h2
    rwa [show s.toNat - (s.toNat - L) = L by omega] at this
  have := ((hrow rfl (s.toNat - L) (by omega)).1 hmod).2
  omega

theorem terminal_core_any_marked {μ : MarkedInner} (hl : μ.IsLegalNonempty)
    (hca : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t) (jk : Fin (cellProfile μ.E).1)
    (jk' : Fin (cellProfile μ.rotate.E).1)
    {m₁ m₂ : Lambda} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hm₁v : m₁ ∈ lowLetters μ.width)
    (hm₂v : m₂ ∈ lowLetters μ.width)
    {c : ℚ}
    (heq : cofaceG (cellProfile μ.rotate.E).2 jk' = (c : FractionRing Lambda) * (algebraMap Lambda (FractionRing Lambda) m₁ / algebraMap Lambda (FractionRing Lambda) m₂) *
      cofaceG (cellProfile μ.E).2 jk)
    (hjr : μ.period ≤ properCols (cellProfile μ.E).2 jk)
    (hjr' : μ.period ≤ properCols (cellProfile μ.rotate.E).2 jk')
    (hε : properCols (cellProfile μ.rotate.E).2 jk' =
      properCols (cellProfile μ.E).2 jk + ((μ.width : ℤ) - s - t))
    {n : ℕ} (hJn : SkewRibbonPeriod.JointBelow n) (hn : μ.E.card < n) :
    (∃ w, SkewGluing.rotate μ.E = SkewGluing.translate w μ.E) ∨
      (∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf μ.E ∧ χ.period ∣ μ.period ∧
        χ.period < μ.period) ∨
      (s.toNat = μ.width ∧ t.toNat = 0) := by
  rcases le_or_gt 0 ((μ.width : ℤ) - s - t) with hε0 | hε0
  · exact terminal_core_marked hl hca hph jk hm₁ hm₂ hm₁v hm₂v rfl jk' heq hjr hε hε0 hJn hn
  -- the own-field swap
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [Rat.cast_zero, zero_mul, zero_mul] at heq
    exact cofaceG_ne_zero _ _ heq
  have hl' := MarkedInner.isLegal_rotate hl.1
  have hW' : μ.rotate.W.Nonempty := by
    obtain ⟨x, hx⟩ := hl.2
    refine ⟨-(x + μ.v), ?_⟩
    change -(x + μ.v) ∈ SkewGluing.rotate μ.upper
    simp only [SkewGluing.rotate, Finset.mem_image]
    exact ⟨x + μ.v, by simp [MarkedInner.upper, mem_translate, hx], rfl⟩
  have hca' : μ.rotate.case = .a := by rw [MarkedInner.rotate_case, hca]; rfl
  have hlR : μ.rotate.IsLegalNonempty := ⟨hl', hW'⟩
  have hphR := hl.isPhases_rotate hph
  have hwR : μ.rotate.width = μ.width := MarkedInner.width_rotate μ
  have hwZ : μ.widthZ = (μ.width : ℤ) := rfl
  rw [hwZ] at hphR
  have hcard : μ.rotate.E.card < n := by
    rw [MarkedInner.rotate_E, Chart.card_rotate]; exact hn
  have hφ1 : algebraMap Lambda (FractionRing Lambda) m₁ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda (FractionRing Lambda))).mpr hm₁
  have hφ2 : algebraMap Lambda (FractionRing Lambda) m₂ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda (FractionRing Lambda))).mpr hm₂
  have heq' : cofaceG (cellProfile μ.E).2 jk = ((c⁻¹ : ℚ) : FractionRing Lambda) *
      (algebraMap Lambda (FractionRing Lambda) m₂ / algebraMap Lambda (FractionRing Lambda) m₁) * cofaceG (cellProfile μ.rotate.E).2 jk' := by
    rw [heq]
    have hcq : (c : FractionRing Lambda) ≠ 0 := by exact_mod_cast hc0
    push_cast
    field_simp
  have hs0 := hph.1; have ht0 := hph.2.2.1
  rcases terminal_core_marked hlR hca' hphR jk' hm₂ hm₁ (by rw [hwR]; exact hm₂v)
      (by rw [hwR]; exact hm₁v) (J₂ := μ.E)
      (by rw [MarkedInner.rotate_rotate]) jk heq'
      (by rw [MarkedInner.period_rotate]; exact hjr')
      (by rw [hwR, hε]; ring) (by rw [hwR]; omega) hJn hcard with ⟨w, hw⟩ | ⟨χ, h1, h2, h3, h4⟩ |
      ⟨e1, e2⟩
  · left
    refine ⟨-w, ?_⟩
    have := congrArg SkewGluing.rotate hw
    rw [MarkedInner.rotate_E, SkewGluing.rotate_rotate, rotate_translate_eq] at this
    rw [this, SkewGluing.rotate_rotate]
  · right; left
    rw [MarkedInner.period_rotate] at h3 h4
    rw [MarkedInner.rotate_E] at h2
    exact chart_of_rotate_chart h1 h2 h3 h4
  · right; right
    rw [hwR] at e1
    have hsv := hph.2.1; have htv := hph.2.2.2.1
    rw [hwZ] at hsv htv
    omega

/-! ### The terminal `P`-pair -/

theorem terminal_P_core_marked {μ : MarkedInner} (hl : μ.IsLegalNonempty) (hca : μ.case = .a) {s t : ℤ}
    (hph : μ.IsPhases s t)
    {m₁ m₂ : Lambda} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hm₁v : m₁ ∈ lowLetters μ.width)
    (hm₂v : m₂ ∈ lowLetters μ.width)
    {i i' : ℤ} (hi0 : 0 < i) (hne : ∀ x, (cellProfile μ.E).2.xi x ≠ i)
    (hiN : i < (cellProfile μ.E).2.xi 0) {J₂ : Diagram} (hJ₂ : J₂ = μ.rotate.E) (hi0' : 0 < i')
    (hne' : ∀ x, (cellProfile J₂).2.xi x ≠ i') (hiN' : i' < (cellProfile J₂).2.xi 0) {c : ℚ}
    (heq : cofaceP (cellProfile J₂).2 i' = (c : FractionRing Lambda) * (algebraMap Lambda (FractionRing Lambda) m₁ / algebraMap Lambda (FractionRing Lambda) m₂) *
      cofaceP (cellProfile μ.E).2 i)
    (hir : μ.period ≤ i) (hε : i' = i + ((μ.width : ℤ) - s - t))
    (hε0 : 0 ≤ (μ.width : ℤ) - s - t) {n : ℕ} (hJn : SkewRibbonPeriod.JointBelow n)
    (hn : μ.E.card < n) :
    (∃ w, SkewGluing.rotate μ.E = SkewGluing.translate w μ.E) ∨
      (∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf μ.E ∧ χ.period ∣ μ.period ∧
        χ.period < μ.period) ∨
      (s.toNat = μ.width ∧ t.toNat = 0) := by
  subst hJ₂
  have hJ : IsConnectedSkew μ.E := hl.isConnectedSkew_E
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.ordWords hl hca hph
  have hv1 := hw.v_pos; have hvr := hw.v_lt; have ht := hw.t_lt; have hs2 := hw.s_le
  have hs1 := hw.s_pos
  have hNJ : span μ.E = μ.period.toNat + μ.width := span_E_nat hl
  have hrZ : ((μ.period.toNat : ℕ) : ℤ) = μ.period := hl.1.period_toNat_cast
  have hs0 := hph.1; have ht0 := hph.2.2.1
  have hsN : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg (by omega)
  have htN : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg (by omega)
  set r := μ.period.toNat with hrdef
  set v := μ.width with hvdef
  set N := span μ.E with hNdef
  obtain ⟨h, S, T, hc, hst, hSa, hTa, hah, hah', hhN⟩ :=
    terminal_P_children_marked hJ hi0 hne hiN hi0' hne' hiN' hm₁ hm₂ hm₁v hm₂v (by omega) (by omega) heq
  set J' := antitranspose μ.E with hJ'def
  have hJ' : IsConnectedSkew J' := isConnectedSkew_antitranspose hJ
  have hNJ' : span J' = N := span_antitranspose
  set j := i.toNat with hjdef
  set L := N - h with hLdef
  set ℓ := N - i'.toNat with hℓdef
  have hjj : (j : ℤ) = i := Int.toNat_of_nonneg (by omega)
  have hii : ((i'.toNat : ℕ) : ℤ) = i' := Int.toNat_of_nonneg (by omega)
  have hjr' : r ≤ j := by omega
  have hjh' : j ≤ h := by omega
  have hLv : L ≤ v := by omega
  have hℓv : ℓ ≤ v := by omega
  have hLℓ : L ≤ ℓ := by omega
  have hjN : j < span J' := by omega
  obtain ⟨hL1, hH1'⟩ := signedCuts_heights hJ' hc hjN hjh' hLℓ (by omega)
  have hH1 : closedHeight μ.E (L - 1) = 1 := by
    rw [← closedHeight_antitranspose hJ (by omega)]; exact hH1'
  have hLs : L ≤ s.toNat := terminal_L_le hl hca hph hL1 hLv hH1
  have hbal : ℓ + j + (v - s.toNat - t.toNat) = h + L := by omega
  -- the complements
  have cX : ∀ y ≤ N, closedX J' y = 1 - closedY μ.E y := fun y hy => closedX_antitranspose hJ hy
  have cY : ∀ y ≤ N, closedY J' y = 1 - closedX μ.E y := fun y hy => closedY_antitranspose hJ hy
  -- the two comparisons; the first in its exchanged order
  have two := ord_two_copy hl hca hph
  have two' : ∀ x ≤ v, closedX J' (x + r) - closedX J' x = (if x = t.toNat then 1 else 0) ∧
      closedY J' (x + r) - closedY J' x = -(if x = s.toNat then 1 else 0) := by
    intro x hx
    rw [cX _ (by omega), cX _ (by omega), cY _ (by omega), cY _ (by omega)]
    obtain ⟨e1, e2⟩ := two x hx
    constructor <;> linarith
  have hW : ∀ x ≤ v, closedX T (x + (r - L)) - closedX S x = (if x = t.toNat then 1 else 0) ∧
      closedY T (x + (r - L)) - closedY S x = -(if x = s.toNat then 1 else 0) :=
    fun x hx => hc.signed_W (r := r) (v := v) (by omega) (by omega) hvr hℓv hjr'
      (fun y hy => (two' y hy).1) (fun y hy => (two' y hy).2) hx
  have hG : ∀ x, L ≤ x → x ≤ h → closedX T (x - L) - closedX S x = -(if x = ℓ then 1 else 0) ∧
      closedY T (x - L) - closedY S x = if x = j then 1 else 0 :=
    fun x h1 h2 => hc.signed_G h1 h2
  have hST : span S = span T := by rw [hc.spanS, hc.spanT]
  have rotExit : (∃ u, T = SkewGluing.translate u (SkewGluing.rotate S)) →
      ∃ w, SkewGluing.rotate μ.E = SkewGluing.translate w μ.E := fun hrot => by
    obtain ⟨w, hw'⟩ := rotated_children hJ' hc (by omega) (by omega) (by omega) hrot
    exact rotate_of_rotate_at hw'
  have litExit : (∃ u, T = SkewGluing.translate u S) →
      (∃ w, SkewGluing.rotate μ.E = SkewGluing.translate w μ.E) ∨
        (∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf μ.E ∧ χ.period ∣ μ.period ∧
          χ.period < μ.period) ∨ (s.toNat = μ.width ∧ t.toNat = 0) := by
    intro hlit
    have hlc := literal_children hc hlit
    refine literal_core hl hca hph hL1 hLs (by omega) hH1 (eX := j) (eY := ℓ - L)
      (fun x hx => ?_) (fun x hx => ?_)
    · have e := (hlc x (by omega)).2
      rw [cY _ (by omega), cY _ (by omega)] at e
      by_cases hx' : x = j
      · rw [if_pos hx'] at e ⊢; linarith
      · rw [if_neg hx'] at e ⊢; linarith
    · have e := (hlc x (by omega)).1
      rw [cX _ (by omega), cX _ (by omega)] at e
      by_cases hx' : x = ℓ - L
      · rw [if_pos (by omega)] at e; rw [if_pos hx']; linarith
      · rw [if_neg (by omega)] at e; rw [if_neg hx']; linarith
  by_cases hrm : RotationMates S T
  · rcases hrm with hlit | hrot
    · exact litExit hlit
    · exact Or.inl (rotExit hrot)
  have hSn : S.card < n := lt_trans hSa hn
  obtain ⟨χ, hmin, hTf⟩ := (lower_full_all hJn hc.connS hSn).2.2 T ⟨hc.connT, hst.symm⟩ hrm
  obtain ⟨hχp, hχS, -⟩ := hmin
  obtain ⟨F', ⟨A', hA', hA'2, hQ, hF'⟩, u, hu⟩ := hTf
  have hKl : χ.ω.IsLegal := hχp.2.2.2
  have hχS' : (Chart.mk χ.D χ.ω).IsChartOf S := hχS
  have hχp' : (Chart.mk χ.D χ.ω).IsProperLegal := hχp
  have hTch : ((Chart.mk A' χ.ω).IsProperLegal ∧ (Chart.mk A' χ.ω).IsChartOf T) ∨
      ((Chart.mk A' χ.ω.rotate).IsProperLegal ∧ (Chart.mk A' χ.ω.rotate).IsChartOf T) := by
    rcases hF' with rfl | rfl
    · exact Or.inl ⟨⟨hA', hA'2, hχp.2.2.1, hKl⟩, u, hu⟩
    · refine Or.inr ⟨⟨hA', hA'2, ?_, isLegal_rotate hKl⟩, u, hu⟩
      change 2 ≤ (SkewGluing.rotate χ.ω.E).card
      rw [Chart.card_rotate]; exact hχp.2.2.1
  have hAB : cellSchur χ.D = cellSchur A' := hQ.symm
  have hline : ¬ (LineOuter χ.D ∨ LineOuter A') := fun hl' =>
    hrm (mates_of_line hχp' hχS' hTch hAB hl')
  have hm2 := two_le_span_of_two_le_card hχp.1 hχp.2.1
  have hm3 : 3 ≤ span χ.D := by
    by_contra h3
    exact hline (Or.inl (line_of_span_two hχp.1 (by omega)))
  have hSspan : span S = h := hc.spanS
  by_cases hmix : χ.ω.case.IsMixed
  · exfalso
    rcases hTch with ⟨hχ', hT⟩ | ⟨hχ', hT⟩
    · exact carried_mixed_excluded hχp' hχS' hχ' hT hmix hST hc.connS hc.connT hm3
        (R := r) (V := v) (L := L) (D := r - L) (p := s.toNat) (q := t.toNat) (ℓ := ℓ) (j := j)
        (by omega) rfl (by omega) (by omega) hLs (by omega) hLℓ hℓv hjr' (by omega)
        (Or.inr ⟨rfl, rfl⟩) hW (fun x h1 h2 => hG x h1 (by omega))
    · rcases le_or_gt χ.ω.period.toNat L with hgL | hLg
      · exact hrm (Or.inr (crossed_mixed_exch hχp' hχS' hχ' hT hmix hST hc.connS hc.connT
          (R := r) (V := v) (L := L) (D := r - L) (p := s.toNat) (q := t.toNat) (ℓ := ℓ) (j := j)
          (by omega) rfl (by omega) hgL hLs (by omega) hLℓ hℓv hjr' (by omega) (by omega) hW
          (fun x h1 h2 => hG x h1 (by omega))))
      · exact hline (Or.inl (crossed_mixed_high hχp' hχS' hχ' hT hmix hST hc.connS hc.connT
          (by omega) hLg (fun x h1 h2 => hG x h1 (by omega))))
  rcases lt_or_ge L χ.ω.period.toNat with hLg | hgL
  · exfalso
    exact hrm (long_window hχp' hχS' hmix hTch hAB hST (by omega) hLg ⟨hLℓ, by omega⟩
      (fun x h1 h2 => (hG x h1 (by omega)).1))
  rcases terminal_root hJ' (r := r) (V := v) (D := r - L) (p := s.toNat) (q := t.toNat)
      (e₁ := t.toNat) (e₂ := s.toNat) (α := ℓ) (β := j) hc (by omega) (by omega) (by omega)
      hLs (by omega) hLℓ hℓv hjr' hjh' (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hW hG hχp' hχS'
      hTch hmix hgL with hrot | hlit | ⟨M, AJ, h1, h2, h3, h4, -, hMmix⟩ | hend |
      ⟨hℓL, hjH, hgLd, hrow, -⟩
  · obtain ⟨w, hw'⟩ := hrot; exact Or.inl (rotate_of_rotate_at hw')
  · exact litExit hlit
  · obtain ⟨χ', k1, k2, k3⟩ := chart_of_at_chart h1 h2 hMmix
    refine Or.inr (Or.inl ⟨χ', k1, k2, ?_, ?_⟩)
    · rw [k3]; rw [← hrZ]; exact h3
    · rw [k3]; rw [← hrZ]; exact h4
  · exact Or.inr (Or.inr hend.2)
  -- the gcd-one shared cap test, read through the antitranspose
  right; right
  set g := χ.ω.period.toNat with hgdef
  have hg0 : 0 < g := by have := hKl.period_pos; have := hKl.period_toNat_cast; omega
  obtain hrw := hrow rfl
  have dvdL : ∀ x y, x ≤ y → y - x = L → x % g = y % g → g ∣ L := fun x y hxy hyx hm => by
    have := Nat.sub_mod_eq_zero_of_mod_eq hm.symm
    rw [hyx] at this; exact Nat.dvd_of_mod_eq_zero this
  -- `t = 0`: otherwise `Y_J(r) = 1` puts `r` and `r - L` in the class of zero
  have ht0' : t.toNat = 0 := by
    by_contra htne
    have hYr : closedY μ.E r = 1 := by
      rw [closedY_interior (by omega) (by omega)]
      have := hw.A_r; rw [if_pos (by omega)] at this; exact this
    have h1 : r % g = 0 := by
      by_contra hne'
      have := ((hrw r (by omega)).1 hne').1
      rw [hc.cutXS r (by omega), cX r (by omega), hYr] at this; norm_num at this
    have h2 : (r - L) % g = 0 := by
      by_contra hne'
      have := ((hrw (r - L) (by omega)).1 hne').2
      rw [hc.cutXT _ (by omega), show r - L + L = r by omega, cX r (by omega), hYr,
        if_neg (by omega)] at this
      norm_num at this
    exact hgLd (dvdL (r - L) r (by omega) (by omega) (by rw [h1, h2]))
  -- `s = v`: otherwise `X_J(v) = 1` puts `v` and `v - L` in the class of the width
  have hsv : s.toNat = v := by
    by_contra hsne
    have hXv : closedX μ.E v = 1 := by
      rw [closedX_interior (by omega) (by omega)]
      have := hw.B_v; rw [if_pos (by omega)] at this; exact this
    have h1 : v % g = χ.ω.width := by
      by_contra hne'
      have := ((hrw v (by omega)).2 hne').1
      rw [hc.cutYS v (by omega), cY v (by omega), hXv, if_neg (by omega)] at this
      norm_num at this
    have h2 : (v - L) % g = χ.ω.width := by
      by_contra hne'
      have := ((hrw (v - L) (by omega)).2 hne').2
      rw [hc.cutYT _ (by omega), show v - L + L = v by omega, cY v (by omega), hXv] at this
      norm_num at this
    exact hgLd (dvdL (v - L) v (by omega) (by omega) (by rw [h1, h2]))
  exact ⟨hsv, ht0'⟩

theorem terminal_P_any_marked {μ : MarkedInner} (hl : μ.IsLegalNonempty) (hca : μ.case = .a) {s t : ℤ}
    (hph : μ.IsPhases s t)
    {m₁ m₂ : Lambda} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hm₁v : m₁ ∈ lowLetters μ.width)
    (hm₂v : m₂ ∈ lowLetters μ.width)
    {i i' : ℤ} (hi0 : 0 < i) (hne : ∀ x, (cellProfile μ.E).2.xi x ≠ i)
    (hiN : i < (cellProfile μ.E).2.xi 0) (hi0' : 0 < i')
    (hne' : ∀ x, (cellProfile μ.rotate.E).2.xi x ≠ i')
    (hiN' : i' < (cellProfile μ.rotate.E).2.xi 0) {c : ℚ}
    (heq : cofaceP (cellProfile μ.rotate.E).2 i' = (c : FractionRing Lambda) * (algebraMap Lambda (FractionRing Lambda) m₁ / algebraMap Lambda (FractionRing Lambda) m₂) *
      cofaceP (cellProfile μ.E).2 i)
    (hir : μ.period ≤ i) (hir' : μ.period ≤ i') (hε : i' = i + ((μ.width : ℤ) - s - t))
    {n : ℕ} (hJn : SkewRibbonPeriod.JointBelow n) (hn : μ.E.card < n) :
    (∃ w, SkewGluing.rotate μ.E = SkewGluing.translate w μ.E) ∨
      (∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf μ.E ∧ χ.period ∣ μ.period ∧
        χ.period < μ.period) ∨
      (s.toNat = μ.width ∧ t.toNat = 0) := by
  rcases le_or_gt 0 ((μ.width : ℤ) - s - t) with hε0 | hε0
  · exact terminal_P_core_marked hl hca hph hm₁ hm₂ hm₁v hm₂v hi0 hne hiN rfl hi0' hne' hiN' heq hir hε hε0 hJn hn
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [Rat.cast_zero, zero_mul, zero_mul] at heq
    exact cofaceP_ne_zero _ _ hi0' hne' hiN' heq
  have hl' := MarkedInner.isLegal_rotate hl.1
  have hW' : μ.rotate.W.Nonempty := by
    obtain ⟨x, hx⟩ := hl.2
    refine ⟨-(x + μ.v), ?_⟩
    change -(x + μ.v) ∈ SkewGluing.rotate μ.upper
    simp only [SkewGluing.rotate, Finset.mem_image]
    exact ⟨x + μ.v, by simp [MarkedInner.upper, mem_translate, hx], rfl⟩
  have hca' : μ.rotate.case = .a := by rw [MarkedInner.rotate_case, hca]; rfl
  have hlR : μ.rotate.IsLegalNonempty := ⟨hl', hW'⟩
  have hphR := hl.isPhases_rotate hph
  have hwR : μ.rotate.width = μ.width := MarkedInner.width_rotate μ
  have hwZ : μ.widthZ = (μ.width : ℤ) := rfl
  rw [hwZ] at hphR
  have hcard : μ.rotate.E.card < n := by
    rw [MarkedInner.rotate_E, Chart.card_rotate]; exact hn
  have hφ1 : algebraMap Lambda (FractionRing Lambda) m₁ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda (FractionRing Lambda))).mpr hm₁
  have hφ2 : algebraMap Lambda (FractionRing Lambda) m₂ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda (FractionRing Lambda))).mpr hm₂
  have heq' : cofaceP (cellProfile μ.E).2 i = ((c⁻¹ : ℚ) : FractionRing Lambda) *
      (algebraMap Lambda (FractionRing Lambda) m₂ / algebraMap Lambda (FractionRing Lambda) m₁) * cofaceP (cellProfile μ.rotate.E).2 i' := by
    rw [heq]
    have hcq : (c : FractionRing Lambda) ≠ 0 := by exact_mod_cast hc0
    push_cast
    field_simp
  have hs0 := hph.1; have ht0 := hph.2.2.1
  have hRR : μ.rotate.rotate.E = μ.E := by rw [MarkedInner.rotate_rotate]
  rcases terminal_P_core_marked hlR hca' hphR hm₂ hm₁ (by rw [hwR]; exact hm₂v)
      (by rw [hwR]; exact hm₁v) hi0' hne' hiN' (J₂ := μ.E) hRR.symm hi0 hne hiN heq'
      (by rw [MarkedInner.period_rotate]; exact hir') (by rw [hwR, hε]; ring)
      (by rw [hwR]; omega) hJn hcard with ⟨w, hw⟩ | ⟨χ, h1, h2, h3, h4⟩ | ⟨e1, e2⟩
  · left
    refine ⟨-w, ?_⟩
    have := congrArg SkewGluing.rotate hw
    rw [MarkedInner.rotate_E, SkewGluing.rotate_rotate, rotate_translate_eq] at this
    rw [this, SkewGluing.rotate_rotate]
  · right; left
    rw [MarkedInner.period_rotate] at h3 h4
    rw [MarkedInner.rotate_E] at h2
    exact chart_of_rotate_chart h1 h2 h3 h4
  · right; right
    rw [hwR] at e1
    have hsv := hph.2.1; have htv := hph.2.2.2.1
    rw [hwZ] at hsv htv
    omega

end SkewRibbonRecognition
