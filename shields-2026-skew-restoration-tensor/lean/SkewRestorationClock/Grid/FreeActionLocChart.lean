/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionLocChart.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionNbChart
import SkewRestorationClock.Grid.FreeActionTurnedLoc

/-!
# The regularity facts `hloc` of `lem:free-action` at a free head of a chart source

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, proof): "For a parent end the ordinary identity specializes on the regular
prefix before the first selected occurrence; no later denominator is needed.  Each strip has the
actual cut after the head."

At a free head `a = 1` or `a = t` of a chart source and any Schur mate, the congruence
`eq:normal-border` through degree `a p + w`,
`U_{P₂} U_{ωK^* ∘ AK^*} ≡ U_{ω ∘ DL} U_{ω^* ∘ DR^*}`, comes with the regularity at the prime of
all four signals through that degree, and no height of an outer is used:

* the board of the mate is regular below its first occurrence (`locSeries_prefix_le`), and
  `a p + w < O₂.a 1` (`head_bounds`);
* the first occurrence of the mate is a composite over `ωK`, and its half-turn is regular through
  the span of the prime (`locSeries_diagU_comp_turn`), `a p + w ≤ s` (`head_bounds`);
* a source end that is an occurrence component is regular through the span of the prime
  (`locSeries_diagU_comp`, `locSeries_diagU_comp_turn`);
* a source end that is the whole chart is the other factor of the border product with regular
  factors and a regular opposite end of constant term one (`locSeries_left_of_border`,
  `locSeries_right_of_border`).  The matched border `i` has at most one parent end, because
  `O₁.r ≥ 1`.

`normalBorder_loc_chart_source` is `normalBorder_chart_source` with these four facts and the
bound `a p + w ≤ s` added to the conclusion.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Compensation SkewRestorationClock.Domino PowerSeries

theorem fSmall_toLoc {f : Lambda} {x : LambdaField} (h : FSmall f x) : FLoc f x := by
  obtain ⟨a, b, -, hb, h⟩ := h
  exact ⟨a, b, hb, h⟩

theorem SmallSeries.toLoc {f : Lambda} {m : ℕ} {X : PowerSeries LambdaField}
    (h : SmallSeries f m X) : LocSeries f m X := fun d hd => fSmall_toLoc (h d hd)

theorem LocSeries.sub' {f : Lambda} (hf : Prime f) {m : ℕ} {X Y : PowerSeries LambdaField}
    (hX : LocSeries f m X) (hY : LocSeries f m Y) : LocSeries f m (X - Y) := fun d hd => by
  rw [map_sub, sub_eq_add_neg]
  exact FLoc.add hf (hX d hd) (FLoc.neg (hY d hd))

/-- **A border factor from the product, the opposite factor and the other side.**  If
`U_P U_Y ≡ U_L U_R` modulo the prime through degree `m`, `U_P`, `U_Y` and `U_R` are regular
through degree `m` and `U_R` has constant term one, then `U_L` is regular through degree `m`. -/
theorem locSeries_left_of_border {f : Lambda} (hf : Prime f) {m : ℕ}
    {UP UY UL UR : PowerSeries LambdaField} (h : SmallSeries f m (UP * UY - UL * UR))
    (hP : LocSeries f m UP) (hY : LocSeries f m UY) (hR : LocSeries f m UR)
    (h0 : constantCoeff UR = 1) : LocSeries f m UL := by
  have hinv : LocSeries f m UR⁻¹ := LocSeries.inv hf hR h0
  have hmul : UR * UR⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [h0]; exact one_ne_zero)
  have heq : UL = (UP * UY - (UP * UY - UL * UR)) * UR⁻¹ := by
    calc UL = UL * (UR * UR⁻¹) := by rw [hmul, mul_one]
      _ = (UP * UY - (UP * UY - UL * UR)) * UR⁻¹ := by ring
  rw [heq]
  exact LocSeries.mul hf (LocSeries.sub' hf (LocSeries.mul hf hP hY) h.toLoc) hinv

/-- The same for the right factor, the left factor having constant term one. -/
theorem locSeries_right_of_border {f : Lambda} (hf : Prime f) {m : ℕ}
    {UP UY UL UR : PowerSeries LambdaField} (h : SmallSeries f m (UP * UY - UL * UR))
    (hP : LocSeries f m UP) (hY : LocSeries f m UY) (hL : LocSeries f m UL)
    (h0 : constantCoeff UL = 1) : LocSeries f m UR := by
  refine locSeries_left_of_border hf (UL := UR) (UR := UL) ?_ hP hY hL h0
  rwa [mul_comm UR UL]

/-- The outer of an occurrence component has the span `t` with `s = t p + w`. -/
theorem span_outer_of_occ {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ} (O : ProfileOcc P f s)
    {k : ℕ} (hk : k < O.r) {ω : MarkedInner} {D : Diagram} {v : ℤ × ℤ} {p w : ℕ}
    (hω : ω.IsLegal) (hp : ω.period = p) (hwid : ω.width = w) (hD : IsConnectedSkew D)
    (hcells : (compProfile (O.flags.comp k hk)).cells = translate v (ω.compose D)) :
    span D * p + w = s := by
  have h1 : Prof.span (compProfile (O.flags.comp k hk)) = s := by
    rw [span_compProfile]
    have := O.e_eq k hk
    omega
  have h2 : SkewGluing.span (compProfile (O.flags.comp k hk)).cells =
      Prof.span (compProfile (O.flags.comp k hk)) := Prof.span_cells
  rw [hcells, SkewGluing.span_translate, span_compose_nat hω hp hD, hwid] at h2
  omega

/-- **`eq:normal-border` at a free head of a chart source and any Schur mate, with the regularity
of the four signals.**  The hypotheses are those of `normalBorder_chart_source`; the conclusion
adds `a p + w ≤ s` and the regularity at the prime of the board of the mate, of the half-turn of
the first occurrence of the mate and of the two source ends through degree `a p + w`. -/
theorem normalBorder_loc_chart_source {r p w M a : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    {ωK : MarkedInner} (hωK : ωK.IsLegal) (hperK : ωK.period = p) (hKspan : span ωK.E = p + w)
    (hKwin : WindowsAgree p ωK.E P₂.cells)
    (ha : a = 1 ∨ a * p + w = B - A)
    (hfree : ∀ a₀ l, LargeComp P₂ p w a₀ l → ¬ (a₀ ≤ a ∧ a ≤ a₀ + l)) :
    ∃ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (i : ℕ) (DL DR : Diagram),
      i ≤ S.O₁.r ∧ IsConnectedSkew DL ∧ IsConnectedSkew DR ∧
      (i = 0 ∧ DL = χ.D ∨ ∃ (k : ℕ) (hk : k < S.O₁.r), i = k + 1 ∧ ∃ u : ℤ × ℤ,
        (compProfile (S.O₁.flags.comp k hk)).cells = translate u (χ.ω.compose DL)) ∧
      (i = S.O₁.r ∧ DR = χ.D ∨ ∃ (k : ℕ) (hk : k < S.O₁.r), i = k ∧ ∃ u : ℤ × ℤ,
        (compProfile (S.O₁.flags.comp k hk)).cells = translate u (χ.ω.compose DR)) ∧
      ∃ (AK : Diagram) (t : ℕ), IsConnectedSkew AK ∧ B - A = t * p + w ∧ 1 ≤ t ∧ span AK = t ∧
      (span DL = M ∨ span DL = t) ∧ (span DR = M ∨ span DR = t) ∧
      (∃ (D₀ : Diagram) (u₀ : ℤ × ℤ), IsConnectedSkew D₀ ∧ span D₀ = t ∧
        (compProfile h0).cells = translate u₀ (ωK.compose D₀)) ∧
      (∃ a₀ : ℕ, a < a₀ ∧ a₀ + t ≤ M) ∧
      (∃ uK : ℤ × ℤ, (compProfile (S.O₂.flags.comp 0 S.O₂.r_pos)).cells =
        translate uK (ωK.compose AK)) ∧ a * p + w ≤ B - A ∧
      SmallSeries (compProfile h0).schur (a * p + w)
        (unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *
            diagU (ωK.rotate.compose (rotate AK)) -
          diagU (χ.ω.compose DL) * diagU (χ.ω.rotate.compose (rotate DR))) ∧
      LocSeries (compProfile h0).schur (a * p + w)
        (unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ∧
      LocSeries (compProfile h0).schur (a * p + w) (diagU (ωK.rotate.compose (rotate AK))) ∧
      LocSeries (compProfile h0).schur (a * p + w) (diagU (χ.ω.compose DL)) ∧
      LocSeries (compProfile h0).schur (a * p + w) (diagU (χ.ω.rotate.compose (rotate DR))) := by
  classical
  have hω : χ.ω.IsLegal := hχ.2.2.2
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hspD, hwid] at hspF
  rw [hwid] at hwp
  rw [hspD] at hM2
  have hp0 : 0 < p := by omega
  obtain ⟨u, hu⟩ := hch
  have hxi : P₁.xi 0 = P₂.xi 0 := by
    have h1 := span_eq_of_cellSchur_eq P₁.isConnectedSkew_cells P₂.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
    rw [Prof.span_cells (P := P₁), Prof.span_cells (P := P₂)] at h1
    have a1 := P₁.xi_pos 0
    have a2 := P₂.xi_pos 0
    have : (P₁.xi 0).toNat = (P₂.xi 0).toNat := h1
    omega
  have hP := Cell.properDet_eq_of_schur_eq hS hxi
  obtain ⟨hgridL, -⟩ := chart_source_children hS hχ ⟨u, hu⟩ hper hwid hspD hIH hωK hperK hKspan
    hKwin
  obtain ⟨S, ⟨i0, hi0, hAi0⟩, -⟩ := setting_of_component_of_chart ⟨hχ, hper⟩ hu hwid hS hP h0 hl
  obtain ⟨t, hst⟩ := exists_t_of_setting S hl hwp
  have ht1 : 1 ≤ t := by
    by_contra h
    have : t = 0 := by omega
    subst this
    omega
  have hwin : ∀ k ≤ S.O₂.r, WindowsAgree p (S.cellOf k) P₂.cells :=
    windows_of_chart S hχ ⟨u, hu⟩ hper hwid hp2 hM2 hwp hl hspF ht1 (by rw [hwid]; exact hst)
  have hc1 : IsPosComp (profRows P₂, profCols P₂) (S.O₂.a 1) (S.O₂.e 0) :=
    S.O₂.flags.comp 0 S.O₂.r_pos
  have he0 : S.O₂.e 0 = S.O₂.a 1 + (B - A) := S.O₂.e_eq 0 S.O₂.r_pos
  obtain ⟨a₀, l₀, hA₀, hB₀⟩ := hgridL _ _ hc1 (by omega)
  have hl₀ : l₀ = t := by
    have h2 : (a₀ + l₀) * p = a₀ * p + l₀ * p := by ring
    have : l₀ * p = t * p := by omega
    exact Nat.eq_of_mul_eq_mul_right hp0 this
  have hLC : LargeComp P₂ p w a₀ t := ⟨_, _, hc1, by omega, hA₀, by rw [← hl₀]; exact hB₀⟩
  have hb0 : 0 < S.O₂.a 1 := by have := isPosComp_start_pos P₂ hc1; omega
  have hgrid : p ∣ S.O₂.a 1 := ⟨a₀, by rw [hA₀]; ring⟩
  have haa : a = 1 ∨ a = t := by
    rcases ha with h | h
    · exact Or.inl h
    · right
      have : a * p = t * p := by omega
      exact Nat.eq_of_mul_eq_mul_right hp0 this
  have hfr : ¬ (S.O₂.a 1 ≤ a * p ∧ a * p + w ≤ S.O₂.a 1 + (B - A)) := by
    rintro ⟨h1, h2⟩
    refine hfree a₀ t hLC ⟨?_, ?_⟩
    · exact Nat.le_of_mul_le_mul_right (by rw [hA₀] at h1; exact h1) hp0
    · have h3 : a * p ≤ (a₀ + t) * p := by
        have : (a₀ + t) * p = a₀ * p + t * p := by ring
        omega
      exact Nat.le_of_mul_le_mul_right h3 hp0
  have hLH := chart_largeHeights (χ := χ) ⟨hχ, hper⟩ hu
  have hocc₁ : ∀ (k : ℕ) (hk : k < S.O₁.r), ∃ (Dk : Diagram) (u : ℤ × ℤ), IsConnectedSkew Dk ∧
      (compProfile (S.O₁.flags.comp k hk)).cells = translate u (χ.ω.compose Dk) := by
    intro k hk
    obtain ⟨D, hD, -, u', hu'⟩ := exists_composite_occ P₁ S.O₁ hω hωp hp2 hχ.1 hu hLH ht1
      (by rw [hwid]; exact hst) hk
    exact ⟨D, u', hD, hu'⟩
  obtain ⟨AK, uK, MD, hAK, -, -, -, hocc₂⟩ := hocc_of_windows S hωK hperK hwp hKspan hKwin hwin
    (fun k hk1 hk2 hk3 => hIH A B h0 hl S k hk1 hk2 hk3) ht1 hst (Nat.lt_succ_self t) 0
    S.O₂.r_pos
  obtain ⟨i, DL, DR, hi, hDL, hDR, hL, hR, hsm⟩ := border_small_ends_head S.hf S.hfs S.hs S.hd
    S.O₁ S.O₂ S.hM S.hMne S.hP (fun k hk => S.O₁.mate_occ_eq hk) (fun k hk => S.O₂.mate_occ_eq hk)
    hwp ht1 hst hb0 hgrid haa hfr hω hχ.1 hu hocc₁ hωK hAK hocc₂
  obtain ⟨hb1, hb2⟩ := head_bounds hwp ht1 hst hb0 hgrid haa hfr
  have hUP := locSeries_prefix_le S.hf S.O₂ S.hs hb2
  have hUY := locSeries_diagU_comp_turn S.hf S.O₂ S.hs S.hd S.O₂.r_pos hωK hAK hocc₂ hb1
  have hr1 : 0 < S.O₁.r := S.O₁.r_pos
  have hc0L : constantCoeff (diagU (χ.ω.compose DL)) = 1 := constantCoeff_diagU _
  have hc0R : constantCoeff (diagU (χ.ω.rotate.compose (rotate DR))) = 1 := constantCoeff_diagU _
  have key : LocSeries (compProfile h0).schur (a * p + w) (diagU (χ.ω.compose DL)) ∧
      LocSeries (compProfile h0).schur (a * p + w) (diagU (χ.ω.rotate.compose (rotate DR))) := by
    rcases hL with ⟨hi0, hDL0⟩ | ⟨k, hk, hik, u₁, hu₁⟩
    · rcases hR with ⟨hir, -⟩ | ⟨k, hk, hik, u₂, hu₂⟩
      · omega
      · have hRloc := locSeries_diagU_comp_turn S.hf S.O₁ S.hs S.hd hk hω hDR hu₂ hb1
        exact ⟨locSeries_left_of_border S.hf hsm hUP hUY hRloc hc0R, hRloc⟩
    · have hLloc := locSeries_diagU_comp S.hf S.O₁ S.hs S.hd hk hu₁ hb1
      rcases hR with ⟨hir, -⟩ | ⟨k', hk', hik', u₂, hu₂⟩
      · exact ⟨hLloc, locSeries_right_of_border S.hf hsm hUP hUY hLloc hc0L⟩
      · exact ⟨hLloc, locSeries_diagU_comp_turn S.hf S.O₁ S.hs S.hd hk' hω hDR hu₂ hb1⟩
  have hwK : ωK.width = w := by
    have hspE : (span ωK.E : ℤ) = ωK.period + ωK.width := hωK.1.span_eq
    rw [hKspan, hperK] at hspE
    exact_mod_cast (by omega : (ωK.width : ℤ) = w)
  have hspAK : span AK = t := by
    have := span_outer_of_occ S.O₂ S.O₂.r_pos hωK hperK hwK hAK hocc₂
    rw [hst] at this
    exact Nat.eq_of_mul_eq_mul_right hp0 (by omega)
  have hspL : span DL = M ∨ span DL = t := by
    rcases hL with ⟨-, h⟩ | ⟨k, hk, -, u₁, hu₁⟩
    · left; rw [h]; exact hspD
    · right
      have := span_outer_of_occ S.O₁ hk hω hωp hwid hDL hu₁
      rw [hst] at this
      exact Nat.eq_of_mul_eq_mul_right hp0 (by omega)
  have hspR : span DR = M ∨ span DR = t := by
    rcases hR with ⟨-, h⟩ | ⟨k, hk, -, u₁, hu₁⟩
    · left; rw [h]; exact hspD
    · right
      have := span_outer_of_occ S.O₁ hk hω hωp hwid hDR hu₁
      rw [hst] at this
      exact Nat.eq_of_mul_eq_mul_right hp0 (by omega)
  have hD₀ : ∃ (D₀ : Diagram) (u₀ : ℤ × ℤ), IsConnectedSkew D₀ ∧ span D₀ = t ∧
      (compProfile h0).cells = translate u₀ (ωK.compose D₀) := by
    obtain ⟨D₀, u₀, MD, hD₀, hsD, hMD, hle, hc⟩ := hocc_of_windows S hωK hperK hwp hKspan hKwin hwin
      (fun k hk1 hk2 hk3 => hIH A B h0 hl S k hk1 hk2 hk3) ht1 hst (Nat.lt_succ_self t) i0 hi0
    have hMDt : MD = t := le_antisymm (Nat.lt_succ_iff.1 hMD) (Nat.le_of_mul_le_mul_right hle hp0)
    have hAB : A < B := h0.1
    have hea : S.O₂.e i0 = B := by rw [S.O₂.e_eq i0 hi0, hAi0]; exact Nat.add_sub_of_le hAB.le
    have hcells : (compProfile h0).cells = (compProfile (S.O₂.flags.comp i0 hi0)).cells := by
      have key : ∀ (a b a' b' : ℕ) (h : IsPosComp (profRows P₂, profCols P₂) a b)
          (h' : IsPosComp (profRows P₂, profCols P₂) a' b'), a = a' → b = b' →
          (compProfile h).cells = (compProfile h').cells := by
        intro a b a' b' h h' e1 e2
        subst e1; subst e2; rfl
      exact key _ _ _ _ _ _ hAi0.symm hea.symm
    exact ⟨D₀, u₀, hD₀, hsD.trans hMDt, hcells.trans hc⟩
  have hlargeM : ∃ a₀ : ℕ, a < a₀ ∧ a₀ + t ≤ M := by
    refine ⟨a₀, ?_, ?_⟩
    · by_contra hcon
      have h1 : a₀ ≤ a := Nat.not_lt.1 hcon
      have h2 : a ≤ a₀ + t := by
        have := hLC.pos
        rcases haa with h | h <;> omega
      exact hfree a₀ t hLC ⟨h1, h2⟩
    · have hspP₁ : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
      have hspP₂ : Prof.span P₂ = M * p + w :=
        (span_eq_of_schur_eq' P₂ P₁ hS.symm).trans hspP₁
      have heM : S.O₂.e 0 ≤ Prof.span P₂ := (rows_lt_span P₂ (posComp_b hc1).1).le
      rw [hB₀, hl₀, hspP₂] at heM
      have : (a₀ + t) * p ≤ M * p := by omega
      exact Nat.le_of_mul_le_mul_right this hp0
  exact ⟨S, i, DL, DR, hi, hDL, hDR, hL, hR, AK, t, hAK, hst, ht1, hspAK, hspL, hspR, hD₀, hlargeM,
    ⟨uK, hocc₂⟩, hb1, hsm, hUP, hUY, key.1, key.2⟩

end SkewRestorationClock.Grid
