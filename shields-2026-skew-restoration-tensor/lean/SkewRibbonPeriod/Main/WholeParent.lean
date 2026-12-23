-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/WholeParent.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/WholeParent.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/WholeParent.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.PhaseConfinement
import SkewRibbonPeriod.Main.WholeStructure
import SkewRibbonPeriod.Reduction.FreshDescent.Chain
import SkewRibbonPeriod.Reduction.LineEntryI
import SkewRibbonPeriod.Reduction.CoreChartAll
import SkewRibbonPeriod.Reduction.MixedCore
import SkewRibbonPeriod.Reduction.HeightChain
import SkewRibbonPeriod.Aligned.AlignedAssembly

/-!
# The parent clause of the whole-parent structure

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Periodic cores and actual boundary
comparisons" (`sec:geometry`, `prop:whole-structure`): on the original unit-bearing parents
`𝒫(g, c)` holds.

The two whole cores carry proper legal charts with the original periods and line outers
(`coreChartPair_distinct_all`), and `fresh_descent_chain` descends them along a `DescentChain` whose
index `D₀` is the product of the stripped periods.  Outers stay lines down the chain (each step
keeps the outer up to `ι`, each line transport keeps its function).  At the terminal line
alternative both whole parents are lines (`terminal_parents_line`): read as row-line actions, a
column outer of at least two cells would force the terminal periods to divide
(`terminal_row_outer_column`), and a row outer gives a one-row parent.  A line has `𝒯(1, 0)`
(`hasT_line`), and `lem:propagation` carries `𝒯` up every stripped factor (`hasT_propagation`),
across translations and line transports (`hasT_of_descentChain`).  `D₀` divides both periods
`A g`, `B g`, so `D₀ ∣ g`; grouping gives `𝒯(g, c)` on the whole core, and `hasT_coreDiagram_iff`
gives `𝒫(g, c)` on either parent (`wholeParentP_both`, `wholeParentP`).

`period_rigidity_whole` is `thm:main` with the binder `WholeParentP` discharged, and
`period_rigidity_lift` replaces `AlignedReconstruction` by the noncell core lift
(`aligned_reconstruction_of_lift`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- `𝒯(D, v)` passes to a translate. -/
theorem hasT_translate {S : Diagram} {D v : ℕ} (h : HasT S D v) (t : ℤ × ℤ) :
    HasT (SkewGluing.translate t S) D v := by
  obtain ⟨hS, hvD, hN, hper, hsing⟩ := h
  have hsp : span (SkewGluing.translate t S) = span S := span_translate t
  have hD : 0 < D := by omega
  have hlt : (span S / D) * D ≤ span S := Nat.div_mul_le_self _ _
  refine ⟨isConnectedSkew_translate t hS, hvD, by rw [hsp]; exact hN, fun k hk1 hk2 => ?_,
    fun j hj => ?_⟩
  · rw [hsp] at hk2
    rw [wordA_translate hS t (by push_cast; omega) (by push_cast; omega),
      wordA_translate hS t (k := (k : ℤ)) (by omega) (by omega),
      wordB_translate hS t (by push_cast; omega) (by push_cast; omega),
      wordB_translate hS t (k := (k : ℤ)) (by omega) (by omega)]
    exact hper k hk1 hk2
  · rw [hsp] at hj
    have hj1 : (j + 1) * D ≤ (span S / D) * D := Nat.mul_le_mul_right _ hj
    obtain ⟨s1, s2⟩ := hsing j hj
    have e1 : v + j * D < span S := by nlinarith
    have e2 : (j + 1) * D - 1 < span S := by
      have : 0 < (j + 1) * D := Nat.mul_pos (by omega) hD
      omega
    rw [isSingletonAt_iff_height] at s1 s2 ⊢
    rw [isSingletonAt_iff_height]
    exact ⟨by rw [height_translate_at hS t e1]; exact s1,
      by rw [height_translate_at hS t e2]; exact s2⟩

/-- A row has `𝒯(1, 0)`: every diagonal is the single cell of the row. -/
theorem hasT_row {S : Diagram} (hS : IsConnectedSkew S) (hr : IsRowDiagram S) : HasT S 1 0 := by
  obtain ⟨r, hr⟩ := hr
  have hd : ∀ n : ℕ, n < span S →
      diagLo S (minContent S + n) = r ∧ diagHi S (minContent S + n) = r := by
    intro n hn
    have hm := mem_contents_of_lt hS hn
    exact ⟨hr _ (diagLo_mem hm), hr _ (diagHi_mem hm)⟩
  have hw : ∀ k : ℕ, 1 ≤ k → k < span S → wordA S k = 0 ∧ wordB S k = 0 := by
    intro k h1 h2
    obtain ⟨a1, b1⟩ := hd (k - 1) (by omega)
    obtain ⟨a2, b2⟩ := hd k h2
    have e : minContent S + (k : ℤ) - 1 = minContent S + ((k - 1 : ℕ) : ℤ) := by omega
    unfold wordA wordB bitA bitB
    rw [e, a1, b1, a2, b2]
    simp
  refine ⟨hS, one_pos, by simp, fun k hk1 hk2 => ?_, fun j hj => ?_⟩
  · simp only [Nat.div_one, mul_one] at hk2
    obtain ⟨a1, b1⟩ := hw (k + 1) (by omega) (by omega)
    obtain ⟨a2, b2⟩ := hw k hk1 (by omega)
    exact ⟨by rw [a1, a2], by rw [b1, b2]⟩
  · simp only [Nat.div_one] at hj
    unfold IsSingletonAt
    simp only [mul_one, zero_add, Nat.add_sub_cancel]
    obtain ⟨a, b⟩ := hd j hj
    exact ⟨by rw [a, b], by rw [a, b]⟩

/-- A line has `𝒯(1, 0)`. -/
theorem hasT_line {S : Diagram} (hS : IsConnectedSkew S) (hl : IsLine S) : HasT S 1 0 := by
  rcases hl with h | h
  · exact hasT_row hS h
  · have := hasT_antitranspose
      (hasT_row (isConnectedSkew_antitranspose hS) (isRowDiagram_antitranspose h))
    rwa [antitranspose_antitranspose] at this

/-- A row native over a row outer gives a row parent. -/
theorem isRowDiagram_parent {ρ : Chart} (hρ : ρ.IsProperLegal) (hr : IsRowDiagram ρ.ω.E)
    (hD : IsRowDiagram ρ.D) : IsRowDiagram ρ.parent := by
  obtain ⟨s, u, h⟩ := exists_rowMark_of_row hρ.2.2.2 hρ.2.2.1 hr
  obtain ⟨hc, hp⟩ := h.cellProfile_compose hρ.1
  have h0 := (profile_rows_zero_iff_row hρ.1).2 hD
  apply (profile_rows_zero_iff_row hc).1
  rw [hp]
  exact h0

/-- **Terminal row-line actions give row parents.**  With row natives, a line outer that is not a
column (a column of at least two cells would force `Q ∣ P`) is a row, the other outer is then a row
too, and both parents are rows. -/
theorem terminal_parents_row {ρ ρ' : Chart} {Ft Ht : Diagram} (hρ : ρ.IsProperLegal)
    (hρ' : ρ'.IsProperLegal) (hF : ρ.IsChartOf Ft) (hH : ρ'.IsChartOf Ht)
    (hs : cellSchur Ft = cellSchur Ht) (hr : IsRowDiagram ρ.ω.E) (hr' : IsRowDiagram ρ'.ω.E)
    (hl : IsLine ρ.D) (hnd : ¬ ρ'.period.toNat ∣ ρ.period.toNat) :
    IsRowDiagram Ft ∧ IsRowDiagram Ht := by
  have hrow : IsRowDiagram ρ.D := by
    rcases hl with h | h
    · exact h
    · exact absurd (terminal_row_outer_column hρ hρ' hF hH hs hr hr' h) hnd
  have hrow' := terminal_row_outer_row hρ hρ' hF hH hs hr hr' hrow
  obtain ⟨t, rfl⟩ := hF
  obtain ⟨t', rfl⟩ := hH
  exact ⟨isRowDiagram_translate t (isRowDiagram_parent hρ hr hrow),
    isRowDiagram_translate t' (isRowDiagram_parent hρ' hr' hrow')⟩

/-- **The terminal whole parents are lines** (`prop:whole-structure`). -/
theorem terminal_parents_line {ρ ρ' : Chart} {Ft Ht : Diagram} (hρ : ρ.IsProperLegal)
    (hρ' : ρ'.IsProperLegal) (hF : ρ.IsChartOf Ft) (hH : ρ'.IsChartOf Ht)
    (hs : cellSchur Ft = cellSchur Ht) (hax : CommonAxis ρ.ω.E ρ'.ω.E) (hl : IsLine ρ.D)
    (hnd : ¬ ρ'.period.toNat ∣ ρ.period.toNat) : IsLine Ft ∧ IsLine Ht := by
  rcases hax with ⟨hr, hr'⟩ | ⟨hc, hc'⟩
  · obtain ⟨a, b⟩ := terminal_parents_row hρ hρ' hF hH hs hr hr' hl hnd
    exact ⟨Or.inl a, Or.inl b⟩
  · obtain ⟨ρr, hρr, hρP, hρper, hρrow, hρD⟩ := column_to_row hρ hc
    obtain ⟨ρr', hρr', hρP', hρper', hρrow', -⟩ := column_to_row hρ' hc'
    have hρF : ρr.IsChartOf (antitranspose Ft) := by
      obtain ⟨t0, ht0⟩ := hF
      refine ⟨atVec t0, ?_⟩
      rw [ht0, antitranspose_translate, ← hρP]
    have hρ'H : ρr'.IsChartOf (antitranspose Ht) := by
      obtain ⟨t0, ht0⟩ := hH
      refine ⟨atVec t0, ?_⟩
      rw [ht0, antitranspose_translate, ← hρP']
    have hs2 : cellSchur (antitranspose Ft) = cellSchur (antitranspose Ht) := by
      rw [cellSchur_antitranspose, cellSchur_antitranspose, hs]
    have hl2 : IsLine ρr.D := sameFn_line_of_sameUpToAT hρ.1 hρr.1 hρD hl
    have hnd2 : ¬ ρr'.period.toNat ∣ ρr.period.toNat := by rw [hρper, hρper']; exact hnd
    obtain ⟨a, b⟩ := terminal_parents_row hρr hρr' hρF hρ'H hs2 hρrow hρrow' hl2 hnd2
    have a' := isLine_antitranspose (Or.inl a : IsLine (antitranspose Ft))
    have b' := isLine_antitranspose (Or.inl b : IsLine (antitranspose Ht))
    rw [antitranspose_antitranspose] at a' b'
    exact ⟨a', b'⟩

/-- **`lem:propagation` along the descent chain.**  Along a `DescentChain` of index `g` whose
displayed charts have line outers and nondividing periods, both parents have `𝒯` of period `g`. -/
theorem hasT_of_descentChain {F H : Diagram} {χ χ' : Chart} {g : ℕ}
    (h : DescentChain F H χ χ' g) (hχ : χ.IsProperLegal) (hF : χ.IsChartOf F)
    (hχ' : χ'.IsProperLegal) (hH : χ'.IsChartOf H) (hl : IsLine χ.D) (hl' : IsLine χ'.D)
    (hnd1 : ¬ χ.period ∣ χ'.period) (hnd2 : ¬ χ'.period ∣ χ.period) :
    (∃ v, HasT F g v) ∧ ∃ v, HasT H g v := by
  induction h with
  | @terminal F H χ χ' _ _ _ _ hs hax =>
    have hp : 0 < χ.period := hχ.2.2.2.period_pos
    have hq : 0 < χ'.period := hχ'.2.2.2.period_pos
    have hnd : ¬ χ'.period.toNat ∣ χ.period.toNat := fun hd => hnd2 ((dvd_iff_toNat hq hp).2 hd)
    obtain ⟨a, b⟩ := terminal_parents_line hχ hχ' hF hH hs hax hl hnd
    exact ⟨⟨0, hasT_line (connected_of_isChartOf hχ hF) a⟩,
      ⟨0, hasT_line (connected_of_isChartOf hχ' hH) b⟩⟩
  | @step F H χ χ' χ₁ χ₁' κ κ' d g hs _ ih =>
    have hl1 : IsLine χ₁.D := sameFn_line_of_sameUpToAT hχ.1 hs.proper.1 hs.outer hl
    have hl1' : IsLine χ₁'.D := sameFn_line_of_sameUpToAT hχ'.1 hs.proper'.1 hs.outer' hl'
    have n1 : ¬ χ₁.period ∣ χ₁'.period := by
      intro hdv; apply hnd1
      rw [← hs.per, ← hs.per']; exact mul_dvd_mul_right hdv _
    have n2 : ¬ χ₁'.period ∣ χ₁.period := by
      intro hdv; apply hnd2
      rw [← hs.per, ← hs.per']; exact mul_dvd_mul_right hdv _
    obtain ⟨⟨v₁, h1⟩, ⟨v₁', h1'⟩⟩ := ih hs.proper ⟨0, (SkewGluing.translate_zero).symm⟩
      hs.proper' ⟨0, (SkewGluing.translate_zero).symm⟩ hl1 hl1' n1 n2
    have hκ2 : 2 ≤ κ.period := by rw [hs.period_eq]; exact_mod_cast hs.two_le
    have hκ'2 : 2 ≤ κ'.period := by rw [hs.period_eq']; exact hκ2
    have e : κ.period.toNat = d := by rw [hs.period_eq]; simp
    have e' : κ'.period.toNat = d := by rw [hs.period_eq']; exact e
    obtain ⟨t, hpar⟩ := hs.parent
    obtain ⟨t', hpar'⟩ := hs.parent'
    have T := hasT_translate (hasT_propagation hs.legal hκ2 h1) t
    have T' := hasT_translate (hasT_propagation hs.legal' hκ'2 h1') t'
    rw [e, ← hpar] at T
    rw [e', ← hpar'] at T'
    exact ⟨⟨_, T⟩, ⟨_, T'⟩⟩
  | @transport F H χ χ' χ₂ g ht _ ih =>
    obtain ⟨-, hχ₂, hω, hsD, hχ₂H⟩ := ht
    have hl2 : IsLine χ₂.D := isLine_of_sameFn hχ.1 hχ₂.1 (Or.inl hsD) hl
    have hper : χ₂.period = χ.period := by change χ₂.ω.period = χ.ω.period; rw [hω]
    obtain ⟨⟨v, hTH⟩, hTH'⟩ := ih hχ₂ hχ₂H hχ' hH hl2 hl' (by rw [hper]; exact hnd1)
      (by rw [hper]; exact hnd2)
    obtain ⟨u, hu⟩ := eq_translate_of_cellSchur_eq_of_isLine hχ.1 hl hχ₂.1.1 hsD
    obtain ⟨tH, htH⟩ := hχ₂H
    obtain ⟨tF, htF⟩ := hF
    have e : H = SkewGluing.translate (tH + χ.ω.outerShift u) χ.parent := by
      rw [htH, ← SkewGluing.translate_translate]
      congr 1
      change χ₂.ω.compose χ₂.D = _
      rw [hω, hu, compose_translate_outer u hχ.1.2.1]
      rfl
    have e2 : F = SkewGluing.translate tF (SkewGluing.translate (-(tH + χ.ω.outerShift u)) H) := by
      rw [e, translate_neg_translate_cancel, htF]
    exact ⟨⟨v, by rw [e2]; exact hasT_translate (hasT_translate hTH _) _⟩, hTH'⟩
  | @transport' F H χ χ' χ₂ g ht _ ih =>
    obtain ⟨-, hχ₂, hω, hsD, hχ₂F⟩ := ht
    have hl2 : IsLine χ₂.D := isLine_of_sameFn hχ'.1 hχ₂.1 (Or.inl hsD) hl'
    have hper : χ₂.period = χ'.period := by change χ₂.ω.period = χ'.ω.period; rw [hω]
    obtain ⟨hTF, ⟨v, hTF'⟩⟩ := ih hχ hF hχ₂ hχ₂F hl hl2 (by rw [hper]; exact hnd1)
      (by rw [hper]; exact hnd2)
    obtain ⟨u, hu⟩ := eq_translate_of_cellSchur_eq_of_isLine hχ'.1 hl' hχ₂.1.1 hsD
    obtain ⟨tF, htF⟩ := hχ₂F
    obtain ⟨tH, htH⟩ := hH
    have e : F = SkewGluing.translate (tF + χ'.ω.outerShift u) χ'.parent := by
      rw [htF, ← SkewGluing.translate_translate]
      congr 1
      change χ₂.ω.compose χ₂.D = _
      rw [hω, hu, compose_translate_outer u hχ'.1.2.1]
      rfl
    have e2 : H = SkewGluing.translate tH (SkewGluing.translate (-(tF + χ'.ω.outerShift u)) F) := by
      rw [e, translate_neg_translate_cancel, htH]
    exact ⟨hTF, ⟨v, by rw [e2]; exact hasT_translate (hasT_translate hTF' _) _⟩⟩

/-- **`prop:whole-structure`, the parent clause, for either original parent.**  In the hard domain
both parents have `𝒫(g, c)`. -/
theorem wholeParentP_both {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ')
    {A B g L r : ℕ} (hd1 : markKind χ.ω = .distinct) (hd2 : markKind χ'.ω = .distinct)
    (hDl : IsLine χ.D) (hCl : IsLine χ'.D) (hpA : c.p = A * g) (hqB : c.q = B * g)
    (hB2 : 2 ≤ B) (hcop : Nat.Coprime A B) (hspan : span F = L * g + r) (hr0 : 0 < r)
    (hrg : r < g) : HasP χ.parent g r ∧ HasP χ'.parent g r := by
  have hχ := c.minF.1
  have hχF := c.minF.2.1
  have hχ' := c.minH.1
  have hχ'H := c.minH.2.1
  have hFc := connected_of_isChartOf hχ hχF
  have hHc := connected_of_isChartOf hχ' hχ'H
  have hp : 0 < χ.period := hχ.2.2.2.period_pos
  have hq : 0 < χ'.period := hχ'.2.2.2.period_pos
  have hg0 : 0 < g := by omega
  have ep : χ.period = ((A * g : ℕ) : ℤ) := by
    have : c.p = χ.period.toNat := rfl
    omega
  have eq' : χ'.period = ((B * g : ℕ) : ℤ) := by
    have : c.q = χ'.period.toNat := rfl
    omega
  have hnd1 : ¬ χ.period ∣ χ'.period := fun h =>
    absurd (Int.le_of_dvd hq h) (not_le.mpr c.larger)
  have hnd2 : ¬ χ'.period ∣ χ.period := by
    intro h
    rw [ep, eq'] at h
    have h' : B ∣ A := Nat.dvd_of_mul_dvd_mul_right hg0 (Int.natCast_dvd_natCast.mp h)
    have := Nat.Coprime.eq_one_of_dvd hcop.symm h'
    omega
  have d := coreChartPair_distinct_all mixedCoreChart hχ hχ' hχF hχ'H hd1 hd2 c.schur
  obtain ⟨ψ, ψ', hψ, hψ', hψF, hψ'H, hper, hper', -, -, ho, ho', -, -⟩ := d.chart
  have hcard : (coreDiagram F).card = n := by rw [card_coreDiagram hFc]; exact c.area
  have hFF : FullFiberClass (coreDiagram F) := by
    rcases core_full (by rw [hcard]; exact c.joint) d.zeroFreeF with ⟨hno, -⟩ | ⟨-, h⟩
    · exact absurd ⟨ψ, hψ, hψF⟩ hno
    · exact h
  have n1 : ¬ ψ.period ∣ ψ'.period := by rw [hper, hper']; exact hnd1
  have n2 : ¬ ψ'.period ∣ ψ.period := by rw [hper, hper']; exact hnd2
  obtain ⟨D₀, hch, -⟩ :=
    fresh_descent_chain n c.joint _ _ ψ ψ' hψ hψF hψ' hψ'H d.schur hcard hFF n1 n2
  have hψl : IsLine ψ.D := isLine_of_sameFn hχ.1 hψ.1 ho hDl
  have hψ'l : IsLine ψ'.D := isLine_of_sameFn hχ'.1 hψ'.1 ho' hCl
  obtain ⟨⟨v, hT⟩, ⟨v', hT'⟩⟩ := hasT_of_descentChain hch hψ hψF hψ' hψ'H hψl hψ'l n1 n2
  obtain ⟨d1, d2⟩ := hch.dvd_period
  rw [hper, ep] at d1
  rw [hper', eq'] at d2
  have hD₀g : D₀ ∣ g := by
    have := Nat.dvd_gcd (Int.natCast_dvd_natCast.mp d1) (Int.natCast_dvd_natCast.mp d2)
    rwa [Nat.gcd_mul_right, Nat.Coprime.gcd_eq_one hcop, one_mul] at this
  obtain ⟨e, he⟩ := hD₀g
  have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have heg : e * D₀ = g := by rw [he, Nat.mul_comm]
  have hspanH : span H = L * g + r := by
    rw [← hspan]; exact (span_eq_of_cellSchur_eq hFc hHc c.schur).symm
  -- grouping on a core, then the parent
  have finish : ∀ {G : Diagram} {ρ : Chart} {w : ℕ}, ρ.IsProperLegal → ρ.IsChartOf G →
      IsConnectedSkew G → span G = L * g + r → HasT (coreDiagram G) D₀ w → HasP ρ.parent g r := by
    intro G ρ w hρ hρG hGc hsG hTw
    have hG := hasT_group hTw he0
    rw [heg] at hG
    obtain ⟨t, ht⟩ := hρG
    have hS := connected_of_chart_parent hρ
    have hcore : coreDiagram G = coreDiagram ρ.parent := by
      rw [ht]; exact coreDiagram_translate hS t
    have hsp : span (coreDiagram G) = L * g + r := by rw [span_coreDiagram hGc, hsG]
    rw [hsp, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrg, hcore] at hG
    exact (hasT_coreDiagram_iff hS).mp hG
  exact ⟨finish hχ hχF hFc hspan hT, finish hχ' hχ'H hHc hspanH hT'⟩

/-- **`prop:whole-structure`, the parent clause.**  In the hard domain the larger-period parent
has `𝒫(g, c)`. -/
theorem wholeParentP : WholeParentP := by
  intro n F H χ χ' c A B g L r hd1 hd2 hDl hCl hpA hqB _ hB2 hcop hspan hr0 hrg
  exact (wholeParentP_both c hd1 hd2 hDl hCl hpA hqB hB2 hcop hspan hr0 hrg).1

/-- **`thm:main`**, with `prop:whole-structure` (parent clause) and `lem:phase-confinement`
discharged. -/
theorem period_rigidity_whole (hRC : RibbonClassification)
    (hAR : AlignedReconstruction) (hEmp : EmptyExit) (hZ1 : ZeroRemainderOneEmpty)
    (hZ2 : ZeroRemainderLines) (hTwo : TwoCoincidentEntryStatement)
    (hOne : CoincidentEntryOfRibbon) (hSync : ClockSynchronization)
    (hSS : ScalarSynchronization)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (hJ : JointBelow n)
    (hline : ∀ G : Diagram, connectedClass (cellSchur F) G → ¬ HasProperLineInnerChart G)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n)
    (hF : χ.IsSourceMinimal F) (hH : χ'.IsSourceMinimal H)
    (hpq : χ'.period ≤ χ.period) (hD : interior χ.D = ∅) :
    χ.period = χ'.period :=
  period_rigidity_of_wholeParentP hRC hAR hEmp hZ1 hZ2 hTwo hOne hSync wholeParentP hSS hJ hline
    hs hn hF hH hpq hD

/-- **`thm:main`**, with `prop:whole-structure` discharged and aligned reconstruction reduced to the
noncell core lift `NoncellCoreLift`. -/
theorem period_rigidity_lift (hRC : RibbonClassification)
    (hNL : NoncellCoreLift) (hEmp : EmptyExit) (hZ1 : ZeroRemainderOneEmpty)
    (hZ2 : ZeroRemainderLines) (hTwo : TwoCoincidentEntryStatement)
    (hOne : CoincidentEntryOfRibbon) (hSync : ClockSynchronization)
    (hSS : ScalarSynchronization)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (hJ : JointBelow n)
    (hline : ∀ G : Diagram, connectedClass (cellSchur F) G → ¬ HasProperLineInnerChart G)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n)
    (hF : χ.IsSourceMinimal F) (hH : χ'.IsSourceMinimal H)
    (hpq : χ'.period ≤ χ.period) (hD : interior χ.D = ∅) :
    χ.period = χ'.period :=
  period_rigidity_whole hRC (aligned_reconstruction_of_lift hNL) hEmp hZ1 hZ2 hTwo hOne hSync hSS
    hJ hline hs hn hF hH hpq hD

end SkewRibbonPeriod
