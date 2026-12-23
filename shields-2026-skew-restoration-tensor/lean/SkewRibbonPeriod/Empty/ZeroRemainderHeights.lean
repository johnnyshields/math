-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/ZeroRemainderHeights.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/ZeroRemainderHeights.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/ZeroRemainderHeights.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.WholeParent
import SkewRibbonPeriod.Main.WholeLowCorner
import SkewRibbonPeriod.Response.Producers.CoreInputs
import SkewRibbonPeriod.Empty.ZeroRemainderWindows
import SkewRibbonPeriod.Reduction.CoincidentCoreChain
import SkewRibbonPeriod.Fold.LineOuter
import SkewRibbonPeriod.Response.Producers.CoreWindows

/-!
# Whole `𝒫(g, 0)` in the zero-remainder geometry

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, proof of `prop:zero-remainder`): "Take actual whole cores and fresh factors … Thus
both whole terminal parents are rows … Propagating back up the actual empty-factor chains gives
whole `𝒫(g, 0)`, private singleton pins at `j g, (j + 1) g - 1`, and proper component spans below
`g`."

* `isRowDiagram_coreDiagram`, `exists_core_chart_line`: the core of a
  ribbon is a row, so a core chart of a distinct mark on a line outer, or of a nondistinct mark on
  a ribbon outer, has a line outer.
* `isLine_outer_of_hasT`: a chart of a parent with `𝒯(D₀, v)`, of period a multiple of `D₀`, has
  a line outer (its ports are `D₀`-periodic).
* `hasT_both_of_descentChain`: along a `DescentChain` whose first displayed outer is a line, both
  parents have `𝒯` at the chain index.  The terminal line alternative needs one line outer
  (`terminal_parents_line`); at a line transport from the second side, `𝒯` on the first parent
  makes the transported outer a line, so the second parent is a translate of the first.
* `hasP_both_of_core_line`: if a core chart of one parent of a nondividing comparison of periods
  `A g`, `B g`, `gcd (A, B) = 1`, has a line outer and `g` divides the span, both parents have
  `𝒫(g, 0)`.
* `HasPHeights.hasP`: the height form of `𝒫` gives the word-difference form.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- The row of `m` cells read from zero bits. -/
theorem isRowDiagram_fromBits_zero {m : ℕ} {A B : ℕ → ℤ}
    (h0 : ∀ k : ℕ, 1 ≤ k → k < m → A k = 0 ∧ B k = 0) : IsRowDiagram (fromBits m A B) := by
  refine ⟨0, fun x hx => ?_⟩
  unfold fromBits at hx
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_Icc] at hx
  obtain ⟨k, hk, i, ⟨h1, h2⟩, rfl⟩ := hx
  have e1 : bitsLo A k = 0 := by
    unfold bitsLo
    rw [Finset.sum_eq_zero fun j hj => (h0 (j + 1) (by omega)
      (by rw [Finset.mem_range] at hj; omega)).1]
    simp
  have e2 : heightWord A B k = 1 := by
    unfold heightWord
    rw [Finset.sum_eq_zero fun j hj => by
      obtain ⟨a, b⟩ := h0 (j + 1) (by omega) (by rw [Finset.mem_range] at hj; omega)
      rw [a, b]; simp]
    simp
  rw [e1] at h1 h2
  rw [e2] at h2
  show i = 0
  omega

/-- The two words of a ribbon agree at every interior position. -/
theorem words_eq_of_ribbon {S : Diagram} (hS : IsConnectedSkew S) (hI : interior S = ∅) {k : ℤ}
    (h1 : 1 ≤ k) (h2 : k < span S) : wordA S k = wordB S k := by
  obtain ⟨-, -, -, -, hsing⟩ := hasPHeights_ribbon hS hI
  simp only [Nat.div_one, mul_one, zero_add] at hsing
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n := ⟨k.toNat, by omega⟩
  have a := (hsing n (by omega)).1
  have b := (hsing (n - 1) (by omega)).1
  rw [isSingletonAt_iff_height] at a b
  have e := height_step_words S n
  have c : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  rw [c] at b
  omega

/-- **The core of a ribbon is a row.** -/
theorem isRowDiagram_coreDiagram {D : Diagram} (hD : IsConnectedSkew D) (hI : interior D = ∅) :
    IsRowDiagram (coreDiagram D) := by
  unfold coreDiagram
  refine isRowDiagram_fromBits_zero fun k h1 h2 => ?_
  have e := words_eq_of_ribbon hD hI (k := k) (by exact_mod_cast h1) (by exact_mod_cast h2)
  unfold coreA coreB
  constructor <;> simp [e]

/-- The column of `m` cells read from unit bits. -/
theorem isColumnDiagram_fromBits_one {m : ℕ} {A B : ℕ → ℤ}
    (h1 : ∀ k : ℕ, 1 ≤ k → k < m → A k = 1 ∧ B k = 1) : IsColumnDiagram (fromBits m A B) := by
  refine ⟨0, fun x hx => ?_⟩
  unfold fromBits at hx
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_Icc] at hx
  obtain ⟨k, hk, i, ⟨h1', h2⟩, rfl⟩ := hx
  have e1 : bitsLo A k = -(k : ℤ) := by
    unfold bitsLo
    rw [Finset.sum_congr rfl fun j hj => (h1 (j + 1) (by omega)
      (by rw [Finset.mem_range] at hj; omega)).1]
    simp
  have e2 : heightWord A B k = 1 := by
    unfold heightWord
    rw [Finset.sum_eq_zero fun j hj => by
      obtain ⟨a, b⟩ := h1 (j + 1) (by omega) (by rw [Finset.mem_range] at hj; omega)
      rw [a, b]; simp]
    simp
  rw [e1] at h1' h2
  rw [e2] at h2
  change i + (k : ℤ) = 0
  omega

/-- A line outer in the sense of the fold is a line. -/
theorem isLine_of_isLineOuter {D : Diagram} {m : ℕ} (h : IsLineOuter D m) : IsLine D := by
  obtain ⟨lam, hl, t, rfl⟩ := h
  rcases hl with rfl | rfl
  · exact Or.inl (isRowDiagram_translate t (isRowDiagram_fromBits_zero fun _ _ _ => ⟨rfl, rfl⟩))
  · refine Or.inr ?_
    obtain ⟨c, hc⟩ := isColumnDiagram_fromBits_one (m := m) (A := fun _ => (1 : ℤ))
      (B := fun _ => (1 : ℤ)) fun _ _ _ => ⟨rfl, rfl⟩
    refine ⟨c + t.2, fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have := hc y hy
    simp only [Prod.snd_add]
    unfold FoldSupplied.lineOuter at hy
    omega

/-- **The outer of a chart of a `𝒯` parent is a line**, when the chart period is a multiple of
the `𝒯` period. -/
theorem isLine_outer_of_hasT {χ : Chart} (hχ : χ.IsProperLegal) {F : Diagram} (hF : χ.IsChartOf F)
    {D₀ v : ℕ} (hT : HasT F D₀ v) (hdvd : (D₀ : ℤ) ∣ χ.period) : IsLine χ.D := by
  obtain ⟨hD, hDc, hEc, hω⟩ := hχ
  have hp0 : 0 < χ.ω.period := hω.period_pos
  obtain ⟨P, hPz⟩ : ∃ P : ℕ, χ.ω.period = (P : ℤ) := ⟨χ.ω.period.toNat, by omega⟩
  have hD0 : 0 < D₀ := by have := hT.2.1; omega
  obtain ⟨a, ha⟩ : D₀ ∣ P := by
    have : (D₀ : ℤ) ∣ (P : ℤ) := by rw [← hPz]; exact hdvd
    exact_mod_cast this
  have hY : IsConnectedSkew χ.parent := hω.isConnectedSkew_compose hD
  obtain ⟨t0, ht0⟩ := hF
  have hspF : span F = span χ.parent := by rw [ht0, span_translate]
  have hsp := span_compose hD hω
  change ((span χ.parent : ℕ) : ℤ) = _ at hsp
  have hM : 2 ≤ span χ.D := two_le_span_of_two_le_card hD hDc
  set L := span χ.D with hL
  set c := χ.ω.width with hc
  have hcP : c < P := by have := hω.2.2.1.2; change (c : ℤ) < _ at this; omega
  have hspN : span χ.parent = L * P + c := by
    have : (span χ.parent : ℤ) = ((L * P + c : ℕ) : ℤ) := by rw [hsp, hPz]; push_cast; ring
    exact_mod_cast this
  -- the `𝒯` residue sits below the width
  have hv : v ≤ c := by
    obtain ⟨-, hvD, hN, -⟩ := hT
    have h1 : span F % D₀ = v := by
      rw [hN, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hvD]
    have h2 : span F % D₀ = c % D₀ := by
      rw [hspF, hspN, ha, Nat.add_comm, Nat.mul_comm L, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    rw [← h1, h2]; exact Nat.mod_le _ _
  have hLP : L * P ≤ span F / D₀ * D₀ := by
    rw [ha, show L * (D₀ * a) = (L * a) * D₀ by ring]
    refine Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le hD0).2 ?_)
    rw [hspF, hspN, ha]; nlinarith
  have hshift : ∀ k : ℕ, c < k → k + P < L * P →
      wordA F ((k + P : ℕ) : ℤ) = wordA F k ∧ wordB F ((k + P : ℕ) : ℤ) = wordB F k := by
    intro k hk hkP
    have := Response.hasT_word_shift hT a (k := k) (by omega) (by
      have : k + a * D₀ = k + P := by rw [ha]; ring
      rw [this]; omega)
    rwa [show k + a * D₀ = k + P by rw [ha]; ring] at this
  by_cases hW : χ.ω.W.Nonempty
  · refine isLine_of_isLineOuter (isLineOuter_of_ports ⟨hD, hDc, hEc, hω⟩ hW ⟨t0, ht0⟩ hPz rfl
      hcP hM rfl (fun k hk hkP => (hshift k hk hkP).1) (fun k hk hkP => (hshift k hk hkP).2))
  · -- an empty mark: the joins read the outer
    have he : χ.ω.IsLegalEmpty := ⟨hω, Finset.not_nonempty_iff_eq_empty.mp hW⟩
    have hc0 : c = 0 := by simp [hc, width, span, contents, he.2]
    have hPn : χ.ω.period.toNat = P := by rw [hPz]; simp
    have hP0 : 0 < P := by omega
    have hjoin : ∀ j : ℕ, 1 ≤ j → j < L →
        wordA χ.D j = wordA F ((j * P : ℕ) : ℤ) ∧ wordB χ.D j = wordB F ((j * P : ℕ) : ℤ) := by
      intro j h1 h2
      obtain ⟨a1, b1⟩ := word_compose_empty_join he hD h1 h2
      rw [hPn] at a1 b1
      have hj1 : (1 : ℤ) ≤ ((j * P : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos h1 hP0
      have hj2 : ((j * P : ℕ) : ℤ) < span χ.parent := by
        rw [hspN, hc0]; push_cast
        exact_mod_cast Nat.mul_lt_mul_of_pos_right h2 hP0
      rw [ht0, wordA_translate hY t0 hj1 hj2, wordB_translate hY t0 hj1 hj2]
      exact ⟨a1.symm, b1.symm⟩
    have hconst : ∀ j : ℕ, 1 ≤ j → j < L →
        wordA χ.D j = wordA χ.D 1 ∧ wordB χ.D j = wordB χ.D 1 := by
      intro j
      induction j with
      | zero => intro h; omega
      | succ j ih =>
        intro h1 h2
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · exact ⟨rfl, rfl⟩
        obtain ⟨a1, b1⟩ := ih hj (by omega)
        obtain ⟨a2, b2⟩ := hjoin (j + 1) h1 h2
        obtain ⟨a3, b3⟩ := hjoin j hj (by omega)
        obtain ⟨a4, b4⟩ := hshift (j * P) (by rw [hc0]; exact Nat.mul_pos hj hP0)
          (by rw [show j * P + P = (j + 1) * P by ring]
              exact Nat.mul_lt_mul_of_pos_right h2 hP0)
        rw [show j * P + P = (j + 1) * P by ring] at a4 b4
        exact ⟨by rw [a2, a4, ← a3, a1], by rw [b2, b4, ← b3, b1]⟩
    exact isLine_of_isLineOuter (isLineOuter_of_const_bits hD hM rfl
      (fun k h1 h2 => (hconst k h1 h2).1) (fun k h1 h2 => (hconst k h1 h2).2))

/-- **`lem:propagation` along a descent chain, both sides, from one line outer.** -/
theorem hasT_both_of_descentChain {F H : Diagram} {χ χ' : Chart} {g : ℕ}
    (h : DescentChain F H χ χ' g) (hχ : χ.IsProperLegal) (hF : χ.IsChartOf F)
    (hχ' : χ'.IsProperLegal) (hH : χ'.IsChartOf H) (hl : IsLine χ.D)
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
    have n1 : ¬ χ₁.period ∣ χ₁'.period := by
      intro hdv; apply hnd1
      rw [← hs.per, ← hs.per']; exact mul_dvd_mul_right hdv _
    have n2 : ¬ χ₁'.period ∣ χ₁.period := by
      intro hdv; apply hnd2
      rw [← hs.per, ← hs.per']; exact mul_dvd_mul_right hdv _
    obtain ⟨⟨v₁, h1⟩, ⟨v₁', h1'⟩⟩ := ih hs.proper ⟨0, (SkewGluing.translate_zero).symm⟩
      hs.proper' ⟨0, (SkewGluing.translate_zero).symm⟩ hl1 n1 n2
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
    obtain ⟨⟨v, hTH⟩, hTH'⟩ := ih hχ₂ hχ₂H hχ' hH hl2 (by rw [hper]; exact hnd1)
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
  | @transport' F H χ χ' χ₂ g ht hch ih =>
    obtain ⟨-, hχ₂, hω, hsD, hχ₂F⟩ := ht
    have hper : χ₂.period = χ'.period := by change χ₂.ω.period = χ'.ω.period; rw [hω]
    obtain ⟨⟨v, hTF⟩, -⟩ := ih hχ hF hχ₂ hχ₂F hl (by rw [hper]; exact hnd1)
      (by rw [hper]; exact hnd2)
    -- the transported outer is a line, so `H` is a translate of `F`
    have hl2 : IsLine χ₂.D := isLine_outer_of_hasT hχ₂ hχ₂F hTF hch.dvd_period.2
    have hl' : IsLine χ'.D := isLine_of_sameFn hχ₂.1 hχ'.1 (Or.inl hsD.symm) hl2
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
    exact ⟨⟨v, hTF⟩, ⟨v, by rw [e2]; exact hasT_translate (hasT_translate hTF _) _⟩⟩

/-- A collapsed core outer of a ribbon is a row. -/
theorem isLine_of_collapse {D D' : Diagram} (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D')
    (h : CoreOuterCollapse D D') (hI : interior D = ∅) : IsLine D' := by
  have hr := isRowDiagram_coreDiagram hD hI
  obtain ⟨t, ht⟩ := eq_translate_of_cellSchur_eq_of_isLine (coreDiagram_isConnectedSkew hD)
    (Or.inl hr) hD'.1 h
  rw [ht]; exact Or.inl (isRowDiagram_translate t hr)

/-- The height form of `𝒫` gives the word-difference form. -/
theorem HasPHeights.hasP {S : Diagram} {D v : ℕ} (h : HasPHeights S D v) : HasP S D v := by
  obtain ⟨hS, hvD, hN, hper, hsing⟩ := h
  refine ⟨hS, hvD, hN, fun k hk1 hk2 => ?_, hsing⟩
  have a := hper k hk1 hk2
  have b : SkewGluing.height S (minContent S + ((k - 1 + D : ℕ) : ℤ)) =
      SkewGluing.height S (minContent S + ((k - 1 : ℕ) : ℤ)) := by
    rcases Nat.lt_or_ge v (k - 1) with h | h
    · exact hper (k - 1) h (by omega)
    · have hk : k - 1 = v := by omega
      have hL : 1 < span S / D := by
        by_contra hc
        have : span S / D * D ≤ 1 * D := Nat.mul_le_mul_right _ (by omega)
        omega
      obtain ⟨s0, -⟩ := hsing 0 (by omega)
      obtain ⟨s1, -⟩ := hsing 1 hL
      rw [isSingletonAt_iff_height] at s0 s1
      rw [hk]
      simp only [zero_mul, add_zero, one_mul] at s0 s1
      rw [s0, s1]
  have e1 := height_step_words S ((k + D : ℕ) : ℤ)
  have e2 := height_step_words S (k : ℤ)
  have c1 : ((k + D : ℕ) : ℤ) - 1 = ((k - 1 + D : ℕ) : ℤ) := by push_cast; omega
  have c2 : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
  rw [c1] at e1
  rw [c2] at e2
  linarith

/-- A core chart of `χ.parent`, read on the core of a parent `F` of `χ`. -/
theorem core_chart_on {χ : Chart} {F : Diagram} (hχ : χ.IsProperLegal) (hF : χ.IsChartOf F)
    {ψ : Chart} (hψ : ψ.IsChartOf (coreDiagram χ.parent)) : ψ.IsChartOf (coreDiagram F) := by
  obtain ⟨s, hs⟩ := hF
  have e : coreDiagram F = coreDiagram χ.parent := by
    rw [hs]; exact coreDiagram_translate (connected_of_chart_parent hχ) s
  rw [e]; exact hψ

/-- Some core chart of any proper legal chart, with its period. -/
theorem exists_core_chart {χ : Chart} {F : Diagram} (hχ : χ.IsProperLegal) (hF : χ.IsChartOf F) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (coreDiagram F) ∧ ψ.period = χ.period := by
  by_cases hm : χ.ω.case.IsMixed
  · obtain ⟨ψ, h1, h2, h3, -⟩ := mixedCoreChart χ hχ hm
    exact ⟨ψ, h1, core_chart_on hχ hF h2, h3⟩
  · obtain ⟨ψ, h1, h2, h3, -⟩ := core_chart_of_ordinary hχ hm
    exact ⟨ψ, h1, core_chart_on hχ hF h2, h3⟩

/-- A core chart with a line outer: from a distinct mark on a line outer, or a nondistinct mark on
a ribbon outer. -/
theorem exists_core_chart_line {χ : Chart} {F : Diagram} (hχ : χ.IsProperLegal)
    (hF : χ.IsChartOf F)
    (hl : (markKind χ.ω = .distinct ∧ IsLine χ.D) ∨ (markKind χ.ω ≠ .distinct ∧ interior χ.D = ∅)) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (coreDiagram F) ∧ ψ.period = χ.period ∧
      IsLine ψ.D := by
  rcases hl with ⟨hk, hD⟩ | ⟨hk, hI⟩
  · obtain ⟨ψ, h1, h2, h3, -, h5, -⟩ := core_chart_distinct_all mixedCoreChart hχ hk
    exact ⟨ψ, h1, core_chart_on hχ hF h2, h3, isLine_of_sameFn hχ.1 h1.1 h5 hD⟩
  · obtain ⟨ψ, h1, h2, h3, -, h5, -⟩ :=
      core_chart_collapse_ord hχ (not_mixed_of_ne_distinct hχ hk) hk
    exact ⟨ψ, h1, core_chart_on hχ hF h2, h3, isLine_of_collapse hχ.1 h1.1 h5 hI⟩

/-- **Whole `𝒫(g, 0)` on both parents**, from a core chart of the first with a line outer. -/
theorem hasP_both_of_core_line {n : ℕ} (hJ : JointBelow n) {F H : Diagram}
    (hFc : IsConnectedSkew F) (hHc : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hn : F.card = n) {ψ ψ' : Chart} (hψ : ψ.IsProperLegal) (hψF : ψ.IsChartOf (coreDiagram F))
    (hψ' : ψ'.IsProperLegal) (hψ'H : ψ'.IsChartOf (coreDiagram H)) {A B g : ℕ} (hg : 0 < g)
    (hA : 2 ≤ A) (hB : 2 ≤ B) (hAB : Nat.Coprime A B) (hpA : ψ.period = ((A * g : ℕ) : ℤ))
    (hqB : ψ'.period = ((B * g : ℕ) : ℤ)) (hl : IsLine ψ.D) (hN : g ∣ span F) :
    HasP F g 0 ∧ HasP H g 0 := by
  have hcard : (coreDiagram F).card = n := by rw [card_coreDiagram hFc]; exact hn
  have hFF : FullFiberClass (coreDiagram F) := by
    rcases core_full (by rw [hcard]; exact hJ) (zeroFreeDiagram_coreDiagram hFc) with
      ⟨hno, -⟩ | ⟨-, h⟩
    · exact absurd ⟨ψ, hψ, hψF⟩ hno
    · exact h
  have n1 : ¬ ψ.period ∣ ψ'.period := by rw [hpA, hqB]; exact not_dvd_of_coprime hA hAB hg
  have n2 : ¬ ψ'.period ∣ ψ.period := by
    rw [hpA, hqB]; exact not_dvd_of_coprime hB hAB.symm hg
  obtain ⟨D₀, hch, -⟩ := fresh_descent_chain n hJ _ _ ψ ψ' hψ hψF hψ' hψ'H
    (cellSchur_coreDiagram_eq hFc hHc hs) hcard hFF n1 n2
  obtain ⟨⟨v, hT⟩, ⟨v', hT'⟩⟩ := hasT_both_of_descentChain hch hψ hψF hψ' hψ'H hl n1 n2
  obtain ⟨d1, d2⟩ := hch.dvd_period
  rw [hpA] at d1
  rw [hqB] at d2
  have hD₀g : D₀ ∣ g := by
    have := Nat.dvd_gcd (Int.natCast_dvd_natCast.mp d1) (Int.natCast_dvd_natCast.mp d2)
    rwa [Nat.gcd_mul_right, Nat.Coprime.gcd_eq_one hAB, one_mul] at this
  obtain ⟨e, he⟩ := hD₀g
  have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hspH : span H = span F := (span_eq_of_cellSchur_eq hFc hHc hs).symm
  have fin : ∀ {G : Diagram} {w : ℕ}, IsConnectedSkew G → g ∣ span G →
      HasT (coreDiagram G) D₀ w → HasP G g 0 := by
    intro G w hG hNG hTw
    have hGr := hasT_group hTw he0
    rw [show e * D₀ = g by rw [he, Nat.mul_comm], span_coreDiagram hG,
      Nat.mod_eq_zero_of_dvd hNG] at hGr
    exact (hasT_coreDiagram_iff hG).mp hGr
  exact ⟨fin hFc hN hT, fin hHc (by rw [hspH]; exact hN) hT'⟩

end SkewRibbonPeriod
