-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/AmplifiedCore.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/AmplifiedCore.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/AmplifiedCore.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.TerminalCore

/-!
# The amplified comparison on a two-copy diagram

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Amplified ordinary and EMPTY comparisons"
(`sec:boundary`, `ge:ordinary-amplified`), the boundary argument on the actual
`Z = Row₂ ∘_μ J`, stated for any connected `Z` of span `N = 2r + v`, `v < r`, with

* the two-copy comparison `X_Z(x + r) - X_Z(x) = [x = p]`, `Y_Z(x + r) - Y_Z(x) = -[x = q]` on
  `[0, r + v]`, with `r ≤ p` and `p + q ≤ r + v`,
* the genuine missing row `X_Z(p) = 0`,
* every proper chart of `Z` of period divisible by `r` (the outer-independent minimality of
  `Shields2026CornerDescent`),
* a `G`-pair `G*_{j₂ + ε} = c G_{j₂}` between the cofaces of `Z` and `Z*` with `j₂ > r + v`,
  `ε = r + v - p - q` and target `N - j₂ - ε < r`.

`amplified_core`: `Z` is a translate of `Z*`.  Every other outcome of the signed comparison
(`ge:terminal-signed`) builds a proper root of `Z` of period below `r`: a literal pair the
rectangle root of period `L`, a carried root of period `g ∣ L` the decoded root, a fold the root of
period `d ∣ L`, and the gcd-one shared caps meet the missing row.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied MarkedInner Finset

/-- A proper legal chart has period at least two. -/
theorem two_le_period_of_proper {K : MarkedInner} {A : Diagram}
    (hχ : (Chart.mk A K).IsProperLegal) : 2 ≤ K.period.toNat := by
  have hω : K.IsLegal := hχ.2.2.2
  have hc := hω.period_toNat_cast
  have := two_le_span_of_two_le_card hω.1.1 hχ.2.2.1
  by_cases hW : K.W = ∅
  · have h1 := (show K.IsLegalEmpty from ⟨hω, hW⟩).span_eq
    omega
  · have hl : K.IsLegalNonempty := ⟨hω, Finset.nonempty_iff_ne_empty.2 hW⟩
    have := hl.width_lt_period
    have := hl.width_pos
    omega

/-- **`ge:ordinary-amplified`, the boundary argument**, from the enlarged cut children
`ge:eq:ordinary-private-cuts` of `Z`: the head `h`, the deleted column `j > V = r + v`, the deleted
row `ℓ < r`, and the pair weight `ℓ + j + (V - p - q) = h + L`. -/
theorem amplified_children {Z : Diagram} (hZ : IsConnectedSkew Z) {r v p q : ℕ}
    (hN : span Z = 2 * r + v) (hvr : v < r) (hpr : r ≤ p) (hpq : p + q ≤ r + v)
    (two : ∀ x ≤ r + v, closedX Z (x + r) - closedX Z x = (if x = p then 1 else 0) ∧
      closedY Z (x + r) - closedY Z x = -(if x = q then 1 else 0))
    (hXp : closedX Z p = 0)
    (hroot : ∀ χ : Chart, χ.IsProperLegal → χ.IsChartOf Z → (r : ℤ) ∣ χ.period)
    {h j ℓ : ℕ} {S T : Diagram} (hc : SignedCuts Z h (span Z - h) j ℓ S T)
    (hst : cellSchur S = cellSchur T) (hjV : r + v < j) (hjh : j ≤ h) (hhN : h < span Z)
    (hLℓ : span Z - h ≤ ℓ) (hℓr : ℓ < r) (hbal : ℓ + j + (r + v - p - q) = h + (span Z - h))
    {n : ℕ} (hJn : SkewRibbonPeriod.JointBelow n) (hSn : S.card < n) :
    ∃ w, SkewGluing.rotate Z = SkewGluing.translate w Z := by
  -- a proper chart of period below `r` is impossible
  have noRoot : ∀ χ : Chart, χ.IsProperLegal → χ.IsChartOf Z → χ.period < r → False := by
    intro χ h1 h2 h3
    have hd := hroot χ h1 h2
    have hp : 0 < χ.period := h1.2.2.2.period_pos
    have := Int.le_of_dvd hp hd
    omega
  set N := span Z with hNdef
  set V := r + v with hVdef
  set L := N - h with hLdef
  have hjV' : V < j := hjV
  have hjN : j < N := by omega
  obtain ⟨hL1, hH1⟩ := signedCuts_heights hZ hc hjN hjh hLℓ (by omega)
  have hLr : L < r := by omega
  have hD : 0 < r - L := by omega
  have hjh' := hjh
  -- the two comparisons
  have hW : ∀ x ≤ V, closedX T (x + (r - L)) - closedX S x = (if x = p then 1 else 0) ∧
      closedY T (x + (r - L)) - closedY S x = -(if x = q then 1 else 0) := by
    intro x hx
    have e : x + (r - L) + L = x + r := by omega
    refine ⟨?_, ?_⟩
    · rw [hc.cutXT _ (by omega), hc.cutXS _ (by omega), e, if_neg (by omega), sub_zero]
      exact (two x hx).1
    · rw [hc.cutYT _ (by omega), hc.cutYS _ (by omega), e, if_neg (by omega), sub_zero]
      exact (two x hx).2
  have hG : ∀ x, L ≤ x → x ≤ h → closedX T (x - L) - closedX S x = -(if x = ℓ then 1 else 0) ∧
      closedY T (x - L) - closedY S x = if x = j then 1 else 0 :=
    fun x h1 h2 => hc.signed_G h1 h2
  have hST : span S = span T := by rw [hc.spanS, hc.spanT]
  have hSspan : span S = h := hc.spanS
  -- the literal pair: the rectangle root of period `L`
  have litExit : (∃ u, T = SkewGluing.translate u S) →
      ∃ w, SkewGluing.rotate Z = SkewGluing.translate w Z := by
    intro hlit
    have hlc := literal_children hc hlit
    have hX : ∀ x, x + L ≤ N → closedX Z (x + L) - closedX Z x = if x = ℓ - L then 1 else 0 := by
      intro x hx
      rw [(hlc x (by omega)).1]
      by_cases h1 : x = ℓ - L
      · rw [ite_eq_left (by omega), ite_eq_left h1]
      · rw [ite_eq_right (by omega), ite_eq_right h1]
    have hY : ∀ x, x + L ≤ N → closedY Z (x + L) - closedY Z x = if x = j then -1 else 0 := by
      intro x hx
      rw [(hlc x (by omega)).2]
      split_ifs <;> norm_num
    obtain ⟨hrect2, hrect1⟩ := rectangle_statement Z L (N / L) (N % L) (ℓ - L) j hZ hL1
      (by omega) (Nat.div_add_mod' N L).symm
      (by
        have : 2 * L ≤ N := by omega
        exact (Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.mul_comm]; omega))
      (Nat.mod_lt _ (by omega)) hH1 hX hY
    rcases Nat.eq_or_lt_of_le hL1 with hL | hL
    · exact rotate_rectangle (hrect1 hL.symm)
    · obtain ⟨χ, h1, h2, h3, -⟩ := hrect2 hL
      exact (noRoot χ h1 h2 (by rw [h3]; exact_mod_cast hLr)).elim
  by_cases hrm : RotationMates S T
  · rcases hrm with hlit | hrot
    · exact litExit hlit
    · exact rotated_children hZ hc (by omega) (by omega) (by omega) hrot
  exfalso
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
  -- mixed lower roots
  by_cases hmix : χ.ω.case.IsMixed
  · rcases hTch with ⟨hχ', hT⟩ | ⟨hχ', hT⟩
    · exact carried_mixed_excluded hχp' hχS' hχ' hT hmix hST hc.connS hc.connT hm3
        (R := r) (V := V) (L := L) (D := r - L) (p := p) (q := q) (ℓ := ℓ) (j := j)
        (by omega) rfl hD (by omega) (by omega) hpq hLℓ (by omega) (by omega) (by omega)
        (Or.inl ⟨rfl, rfl⟩) hW (fun x h1 h2 => hG x h1 (by omega))
    · exact hrm (crossedMixedRoot χ.ω χ.D A' S T r V L (r - L) p q ℓ j hχp' hχS' hχ' hT hmix hAB
        hST hm3 (by omega) rfl hD (by omega) (by omega) hpq hLℓ (by omega) (by omega) (by omega)
        (by omega) hW (fun x h1 h2 => hG x h1 (by omega)))
  -- ordinary and EMPTY lower roots
  set g := χ.ω.period.toNat with hgdef
  have hg2 : 2 ≤ g := two_le_period_of_proper hχp'
  rcases lt_or_ge L g with hLg | hgL
  · exact hrm (long_window hχp' hχS' hmix hTch hAB hST (by omega) hLg ⟨hLℓ, by omega⟩
      (fun x h1 h2 => (hG x h1 (by omega)).1))
  -- `g ∣ L`: the root decoded from the carried pair
  have decode : g ∣ L → ((Chart.mk A' χ.ω).IsProperLegal ∧ (Chart.mk A' χ.ω).IsChartOf T) →
      False := by
    intro hgLd ⟨hχ', hT⟩
    obtain ⟨AZ, h1, h2, -, -⟩ := signed_decode hZ hc hLℓ (by omega) (by omega) hχp' hχS' hχ' hT
      (Or.inl hmix) (by have := hKl.period_toNat_cast; omega) hgLd
    exact noRoot _ h1 h2 (by
      change χ.ω.period < r
      have := hKl.period_toNat_cast
      have : g ≤ L := hgL
      omega)
  have hcar : ((Chart.mk A' χ.ω).IsProperLegal ∧ (Chart.mk A' χ.ω).IsChartOf T) ∨
      ∃ u, T = SkewGluing.translate u (SkewGluing.rotate S) := by
    rcases hTch with h1 | ⟨hχ', hT'⟩
    · exact Or.inl h1
    rcases crossed_cover hχp' hχ' hmix hχS' hT' hST (R := r) (V := V) (L := L) (D := r - L)
      (by omega) rfl hD hgL (by omega) hpq hLℓ (by omega) (by omega) (by omega)
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hW (fun x h1 h2 => hG x h1 (by omega))
      with hrot | ⟨hrotS, -⟩
    · exact Or.inl (chart_of_rotate_equiv hrot.symm hχ' hT')
    · exact Or.inr hrotS
  rcases hcar with hcar | hrotS
  swap
  · exact hrm (Or.inr hrotS)
  by_cases hgLd : g ∣ L
  · exact decode hgLd hcar
  obtain ⟨hχ', hT⟩ := hcar
  rcases carried_signed_fold hχp' hχ' hmix hχS' hT hZ (R := r) (V := V) (D := r - L)
    (by rw [hSspan]; exact hc) (by omega) rfl hD hgL (by omega) hpq hLℓ (by omega) (by omega)
    (by omega) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hW (fun x h1 h2 => hG x h1 (by omega))
    with hlit | ⟨M, AZ, h1, h2, h3, h4, -⟩ | ⟨hgL', -⟩ | ⟨hℓL, hjH, -, hrow, -⟩
  · exact hrm (Or.inl hlit)
  · refine noRoot _ h1 h2 ?_
    change M.period < r
    rw [h3]
    have : Nat.gcd g (Nat.gcd L (r - L)) ≤ L :=
      Nat.le_of_dvd (by omega) ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
    exact_mod_cast (show Nat.gcd g (Nat.gcd L (r - L)) < r by omega)
  · exact hgLd hgL'
  -- the gcd-one shared caps meet the missing row `X_Z(p) = 0`
  have hrw := hrow rfl
  have hpS := hc.cutXS p (by omega)
  rw [hXp] at hpS
  have hgp : p % g = 0 := by
    by_contra hne
    have := ((hrw p (by omega)).1 hne).1
    omega
  have e := (hG p (by omega) (by omega)).1
  rw [hpS, if_neg (by omega)] at e
  have hmod : (p - L) % g ≠ 0 := by
    intro h0
    apply hgLd
    have := Nat.dvd_sub (Nat.dvd_of_mod_eq_zero hgp) (Nat.dvd_of_mod_eq_zero h0)
    rwa [show p - (p - L) = L by omega] at this
  have := ((hrw (p - L) (by omega)).1 hmod).2
  omega

/-- **`ge:ordinary-amplified`, the boundary argument**, from a `G`-pair between the cofaces of `Z`
and `Z*` with a rational constant. -/
theorem amplified_core {Z : Diagram} (hZ : IsConnectedSkew Z) {r v p q : ℕ}
    (hN : span Z = 2 * r + v) (hvr : v < r) (hpr : r ≤ p) (hpq : p + q ≤ r + v)
    (two : ∀ x ≤ r + v, closedX Z (x + r) - closedX Z x = (if x = p then 1 else 0) ∧
      closedY Z (x + r) - closedY Z x = -(if x = q then 1 else 0))
    (hXp : closedX Z p = 0)
    (hroot : ∀ χ : Chart, χ.IsProperLegal → χ.IsChartOf Z → (r : ℤ) ∣ χ.period)
    (jk : Fin (cellProfile Z).1) {Z₂ : Diagram} (hZ₂ : Z₂ = SkewGluing.rotate Z)
    (jk' : Fin (cellProfile Z₂).1) {c : ℚ}
    (heq : cofaceG (cellProfile Z₂).2 jk' = (c : FractionRing Lambda) *
      cofaceG (cellProfile Z).2 jk)
    (hj₂ : ((r + v : ℕ) : ℤ) < properCols (cellProfile Z).2 jk)
    (hε : properCols (cellProfile Z₂).2 jk' =
      properCols (cellProfile Z).2 jk + ((r + v - p - q : ℕ) : ℤ))
    (hℓr : (span Z : ℤ) - properCols (cellProfile Z₂).2 jk' < r)
    {n : ℕ} (hJn : SkewRibbonPeriod.JointBelow n) (hZn : Z.card ≤ n) :
    ∃ w, SkewGluing.rotate Z = SkewGluing.translate w Z := by
  subst hZ₂
  obtain ⟨h, S, T, hc, hst, hSa, -, hjh, hkh, hhN⟩ := terminal_children hZ jk jk' heq
  have hj0 := properCols_pos (cellProfile Z).2 jk
  have hkk : ((properCols (cellProfile (SkewGluing.rotate Z)).2 jk').toNat : ℤ) =
      properCols (cellProfile (SkewGluing.rotate Z)).2 jk' :=
    Int.toNat_of_nonneg (by push_cast at hj₂ hε; omega)
  have hjj : ((properCols (cellProfile Z).2 jk).toNat : ℤ) = properCols (cellProfile Z).2 jk :=
    Int.toNat_of_nonneg (by omega)
  push_cast at hj₂ hε
  exact amplified_children hZ hN hvr hpr hpq two hXp hroot hc hst (by omega) (by omega) hhN
    (by omega) (by omega) (by omega) hJn (lt_of_lt_of_le hSa hZn)

/-- **`ge:ordinary-amplified`, the boundary argument for either sign of `ε`.**  For
`ε = r + v - p - q < 0` the two own fields are swapped: the pair is read on `Z*`, whose two-copy
comparison has `p* = r + v - q`, `q* = r + v - p` and the missing row `X_{Z*}(p*) = Y_Z(r + q) = 0`. -/
theorem amplified_any {Z : Diagram} (hZ : IsConnectedSkew Z) {r v p q : ℕ}
    (hN : span Z = 2 * r + v) (hvr : v < r) (hpr : r ≤ p) (hpV : p ≤ r + v) (hqv : q ≤ v)
    (two : ∀ x ≤ r + v, closedX Z (x + r) - closedX Z x = (if x = p then 1 else 0) ∧
      closedY Z (x + r) - closedY Z x = -(if x = q then 1 else 0))
    (hXp : closedX Z p = 0)
    (hroot : ∀ χ : Chart, χ.IsProperLegal → χ.IsChartOf Z → (r : ℤ) ∣ χ.period)
    (jk : Fin (cellProfile Z).1) (jk' : Fin (cellProfile (SkewGluing.rotate Z)).1) {c : ℚ}
    (heq : cofaceG (cellProfile (SkewGluing.rotate Z)).2 jk' = (c : FractionRing Lambda) *
      cofaceG (cellProfile Z).2 jk)
    (hj₂ : ((r + v : ℕ) : ℤ) < properCols (cellProfile Z).2 jk)
    (hk₂ : ((r + v : ℕ) : ℤ) < properCols (cellProfile (SkewGluing.rotate Z)).2 jk')
    (hε : properCols (cellProfile (SkewGluing.rotate Z)).2 jk' =
      properCols (cellProfile Z).2 jk + ((r + v : ℤ) - p - q))
    (hℓj : (span Z : ℤ) - properCols (cellProfile Z).2 jk < r)
    (hℓk : (span Z : ℤ) - properCols (cellProfile (SkewGluing.rotate Z)).2 jk' < r)
    {n : ℕ} (hJn : SkewRibbonPeriod.JointBelow n) (hZn : Z.card ≤ n) :
    ∃ w, SkewGluing.rotate Z = SkewGluing.translate w Z := by
  rcases le_or_gt (p + q) (r + v) with hpq | hpq
  · exact amplified_core hZ hN hvr hpr hpq two hXp hroot jk rfl jk' heq hj₂
      (by rw [hε]; push_cast [Nat.sub_sub, Nat.cast_sub hpq]; ring) hℓk hJn hZn
  -- the swap
  have hZc' : IsConnectedSkew (SkewGluing.rotate Z) := isConnectedSkew_rotate hZ
  have hpos : 0 < span Z := by omega
  have hN' : span (SkewGluing.rotate Z) = 2 * r + v := by rw [span_rotate]; exact hN
  have hYq : closedY Z (q + r) = 0 := by
    have e := (two q (by omega)).2
    rw [if_pos rfl] at e
    have b1 := closedY_binary hZ q (by omega)
    have b2 := closedY_binary hZ (q + r) (by omega)
    omega
  have two' : ∀ x ≤ r + v, closedX (SkewGluing.rotate Z) (x + r) -
        closedX (SkewGluing.rotate Z) x = (if x = r + v - q then 1 else 0) ∧
      closedY (SkewGluing.rotate Z) (x + r) - closedY (SkewGluing.rotate Z) x =
        -(if x = r + v - p then 1 else 0) := by
    intro x hx
    rw [closedX_rotate hZ hpos (by omega), closedX_rotate hZ hpos (by omega),
      closedY_rotate hZ hpos (by omega), closedY_rotate hZ hpos (by omega)]
    obtain ⟨e1, e2⟩ := two (r + v - x) (by omega)
    rw [show r + v - x + r = span Z - x by omega] at e1 e2
    rw [show span Z - (x + r) = r + v - x by omega]
    constructor
    · by_cases h1 : x = r + v - q
      · rw [if_pos h1]; rw [if_pos (show r + v - x = q by omega)] at e2; linarith
      · rw [if_neg h1]; rw [if_neg (show ¬ r + v - x = q by omega)] at e2; linarith
    · by_cases h1 : x = r + v - p
      · rw [if_pos h1]; rw [if_pos (show r + v - x = p by omega)] at e1; linarith
      · rw [if_neg h1]; rw [if_neg (show ¬ r + v - x = p by omega)] at e1; linarith
  have hXp' : closedX (SkewGluing.rotate Z) (r + v - q) = 0 := by
    rw [closedX_rotate hZ hpos (by omega), show span Z - (r + v - q) = q + r by omega]; exact hYq
  have hroot' : ∀ χ : Chart, χ.IsProperLegal → χ.IsChartOf (SkewGluing.rotate Z) →
      (r : ℤ) ∣ χ.period := by
    intro χ h1 h2
    obtain ⟨u, hu⟩ := h2
    exact hroot χ.rotate h1.rotate ⟨-u, by
      rw [Chart.parent_rotate h1, ← rotate_translate_eq, ← hu, SkewGluing.rotate_rotate]⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [Rat.cast_zero, zero_mul] at heq
    exact cofaceG_ne_zero _ _ heq
  have heq' : cofaceG (cellProfile Z).2 jk = ((c⁻¹ : ℚ) : FractionRing Lambda) *
      cofaceG (cellProfile (SkewGluing.rotate Z)).2 jk' := by
    rw [heq, ← mul_assoc, ← Rat.cast_mul, inv_mul_cancel₀ hc0, Rat.cast_one, one_mul]
  have hε' : properCols (cellProfile Z).2 jk = properCols (cellProfile (SkewGluing.rotate Z)).2 jk'
      + ((r + v - (r + v - q) - (r + v - p) : ℕ) : ℤ) := by
    rw [show r + v - (r + v - q) - (r + v - p) = p + q - (r + v) by omega,
      Nat.cast_sub (by omega)]
    push_cast; rw [hε]; ring
  obtain ⟨w, hw⟩ := amplified_core hZc' hN' hvr (p := r + v - q) (q := r + v - p) (by omega)
    (by omega) two' hXp' hroot' jk' (Z₂ := Z) (SkewGluing.rotate_rotate).symm jk heq'
    hk₂ hε' (by rw [hN']; rw [hN] at hℓj; exact hℓj) hJn (by rw [Chart.card_rotate]; exact hZn)
  refine ⟨-w, ?_⟩
  have := congrArg SkewGluing.rotate hw
  rw [SkewGluing.rotate_rotate, rotate_translate_eq] at this
  rw [this, SkewGluing.rotate_rotate]

end SkewRibbonRecognition
