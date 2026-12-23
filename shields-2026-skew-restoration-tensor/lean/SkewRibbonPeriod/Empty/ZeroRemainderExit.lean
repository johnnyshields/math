-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/ZeroRemainderExit.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/ZeroRemainderExit.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/ZeroRemainderExit.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.SeamExit
import SkewRibbonPeriod.ChangeOuter

/-!
# The zero-remainder exit from the body equality

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, `prop:zero-remainder`), conditional on its body equality: "All `g`-bodies agree
literally.  Hence the same original parent is `Row_L ∘_∅ T` for an actual span-`g` inner `T`.  The
chart is legal and proper, and its score `(0, g)` improves the original score."

`ZeroRemainderBodies` is that body equality, for both cases of the proposition: one of the two
original parents, in its own frame or antitransposed (`RowFactorAt`), is a translate of
`Row_L ∘_∅ T` with `T` connected of span `gcd (p, q)` and `L ≥ 2`.  Given it,
`false_of_row_factor` closes the comparison (`line_factor_cases`): for `|T| ≥ 2` the empty chart
has score `(0, g)`, below the score of either original chart since `g < q < p`; for `|T| = 1` the
parent is a line, so the original chart has a line inner, against the line-inner exclusion of the
comparison.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

theorem isLine_of_subset {D D' : Diagram} (h : IsLine D') (hs : D ⊆ D') : IsLine D := by
  rcases h with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact Or.inl ⟨r, fun x hx => hr x (hs hx)⟩
  · exact Or.inr ⟨r, fun x hx => hr x (hs hx)⟩

/-- **A line factor at a source-minimal chart forces a line inner.**  If a parent `G` with a
source-minimal chart `ψ` is a translate of `V ∘_∅ T` for a line `V` of at least two cells and
`span T < ψ.period`, then either the empty chart improves the score of `ψ`, which is impossible,
or `T` is one cell, `G` is a line, and so is the inner of `ψ`. -/
theorem line_factor_cases {G T V : Diagram} {ψ : Chart} (hψ : ψ.IsSourceMinimal G)
    (hT : IsConnectedSkew T) (hV : IsConnectedSkew V) (hVl : IsLine V) (hV2 : 2 ≤ V.card)
    (hTs : (span T : ℤ) < ψ.period) {t : ℤ × ℤ}
    (hG : G = SkewGluing.translate t ((emptyMarkH T).compose V)) : IsLine ψ.ω.E := by
  rcases Nat.lt_or_ge T.card 2 with h1 | h2
  · -- a single cell: `G` is a line
    obtain ⟨b, hb⟩ : ∃ b, T = {b} := by
      have : 0 < T.card := Finset.card_pos.mpr hT.2.1
      exact Finset.card_eq_one.mp (by omega)
    rw [hb, compose_emptyMarkH_singleton b hV.2.1, SkewGluing.translate_translate] at hG
    have hGl : IsLine G := by rw [hG]; exact isLine_translate _ hVl
    obtain ⟨s, hs⟩ := hψ.2.1
    have hPl : IsLine ψ.parent := by
      have : ψ.parent = SkewGluing.translate (-s) G := by
        rw [hs, SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
      rw [this]; exact isLine_translate _ hGl
    obtain ⟨u, hu⟩ := exists_translate_subset_compose (ω := ψ.ω) hψ.1.1.2.1
    have := isLine_translate (-u) (isLine_of_subset hPl hu)
    rwa [SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero] at this
  · -- the empty chart improves the score
    exfalso
    let ρ : Chart := ⟨V, emptyMarkH T⟩
    have hρ : ρ.IsProperLegal := ⟨hV, hV2, h2, emptyMarkH_isLegal hT⟩
    have cρ : ρ.IsChartOf G := ⟨t, hG⟩
    have hle := hψ.2.2 ρ hρ cρ
    have hρs : ρ.score = toLex (0, span T) := by
      change toLex ((emptyMarkH T).width, span T) = _
      rw [width_eq_zero_of_eq_empty rfl]
    have hψs : (span ψ.ω.E : ℤ) = ψ.period + ψ.ω.width := hψ.1.2.2.2.1.span_eq
    rw [hρs] at hle
    change toLex (ψ.ω.width, span ψ.ω.E) ≤ toLex (0, span T) at hle
    rcases Prod.Lex.toLex_le_toLex.mp hle with h | ⟨h, h'⟩
    · simp only at h; omega
    · simp only at h h'
      rw [h] at hψs
      have : (span ψ.ω.E : ℤ) ≤ span T := by exact_mod_cast h'
      push_cast at hψs
      omega

/-- An antitransposed row factor is a column factor. -/
theorem lineFactor_of_antitranspose {G T : Diagram} {L : ℕ} (hT : IsConnectedSkew T) (hL : 1 ≤ L)
    {t : ℤ × ℤ}
    (hG : antitranspose G = SkewGluing.translate t ((emptyMarkH T).compose (rowCells 0 (L : ℤ)))) :
    G = SkewGluing.translate (atVec t)
      ((emptyMarkH (antitranspose T)).compose (antitranspose (rowCells 0 (L : ℤ)))) := by
  have hR : IsConnectedSkew (rowCells 0 (L : ℤ)) := isConnectedSkew_rowCells (by omega)
  rw [← antitranspose_compose_emptyMarkH hT hR, ← antitranspose_translate, ← hG,
    antitranspose_antitranspose]

/-- One original parent, in its own frame or antitransposed, is a translate of `Row_L ∘_∅ T`. -/
def RowFactorAt (F H T : Diagram) (L : ℕ) : Prop :=
  ∃ t : ℤ × ℤ, ∃ G ∈ ({F, H, antitranspose F, antitranspose H} : Set Diagram),
    G = SkewGluing.translate t ((emptyMarkH T).compose (rowCells 0 (L : ℤ)))

/-- **The body equality of `prop:zero-remainder`** (statement).  In either case of the
proposition, one original parent, in its own frame or antitransposed, is a translate of
`Row_L ∘_∅ T` for a connected `T` of span `gcd (p, q)` and `L ≥ 2`. -/
def ZeroRemainderBodies : Prop :=
  ∀ {n F H χ χ'} (c : Comparison n F H χ χ'), ¬ c.q ∣ c.p →
    ((markKind χ.ω = .empty ∧ markKind χ'.ω ≠ .empty ∨
        markKind χ.ω ≠ .empty ∧ markKind χ'.ω = .empty) ∨
      (IsLine χ.D ∧ IsLine χ'.D ∧ Nat.gcd c.p c.q ∣ span F ∧
        (markKind χ.ω ≠ .empty ∨ markKind χ'.ω ≠ .empty))) →
    ∃ (T : Diagram) (L : ℕ), IsConnectedSkew T ∧ span T = Nat.gcd c.p c.q ∧ 2 ≤ L ∧
      RowFactorAt F H T L

/-- The body equality is impossible in an original comparison. -/
theorem false_of_row_factor {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (c : Comparison n F H χ χ') (hnd : ¬ c.q ∣ c.p) {T : Diagram} {L : ℕ}
    (hT : IsConnectedSkew T) (hTs : span T = Nat.gcd c.p c.q) (hL : 2 ≤ L)
    (hRF : RowFactorAt F H T L) : False := by
  have hq := c.q_pos
  have hqp := c.q_lt_p
  have hg : Nat.gcd c.p c.q < c.q := by
    refine lt_of_le_of_ne (Nat.le_of_dvd hq (Nat.gcd_dvd_right _ _)) fun h => hnd ?_
    rw [← h]; exact Nat.gcd_dvd_left _ _
  have ep : (c.p : ℤ) = χ.period := Int.toNat_of_nonneg (by
    have h1 := c.minH.1.2.2.2.period_pos
    have h2 := c.larger
    change 0 ≤ χ.period
    change 0 < χ'.ω.period at h1
    change χ'.ω.period < χ.ω.period at h2
    change 0 ≤ χ.ω.period
    omega)
  have eq : (c.q : ℤ) = χ'.period := Int.toNat_of_nonneg c.minH.1.2.2.2.period_pos.le
  have hR : IsConnectedSkew (rowCells 0 (L : ℤ)) := isConnectedSkew_rowCells (by omega)
  have hRL : (rowCells 0 (L : ℤ)).card = L := by have := card_rowCells L; simpa using this
  have hRl : IsLine (rowCells 0 (L : ℤ)) :=
    Or.inl ⟨0, fun x hx => (mem_rowCells.mp (show (x.1, x.2) ∈ rowCells 0 (L : ℤ) from hx)).1⟩
  have hTa := isConnectedSkew_antitranspose hT
  have hRa := isConnectedSkew_antitranspose hR
  have hRal := isLine_antitranspose hRl
  have hRaL : 2 ≤ (antitranspose (rowCells 0 (L : ℤ))).card := by
    rw [card_antitranspose, hRL]; exact hL
  have hsF : (span T : ℤ) < χ.period := by rw [hTs, ← ep]; exact_mod_cast hg.trans hqp
  have hsH : (span T : ℤ) < χ'.period := by rw [hTs, ← eq]; exact_mod_cast hg
  have hsTa : span (antitranspose T) = span T := span_antitranspose
  have hHcl : connectedClass (cellSchur F) H :=
    ⟨connected_of_isChartOf c.minH.1 c.minH.2.1, c.schur.symm⟩
  have exF : IsLine χ.ω.E → False := fun hl =>
    c.noLine F ⟨connected_of_isChartOf c.minF.1 c.minF.2.1, rfl⟩ ⟨χ, c.minF.1, c.minF.2.1, hl⟩
  have exH : IsLine χ'.ω.E → False := fun hl => c.noLine H hHcl ⟨χ', c.minH.1, c.minH.2.1, hl⟩
  obtain ⟨t, G, hG, hGe⟩ := hRF
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hG
  rcases hG with rfl | rfl | rfl | rfl
  · exact exF (line_factor_cases c.minF hT hR hRl (by rw [hRL]; exact hL) hsF hGe)
  · exact exH (line_factor_cases c.minH hT hR hRl (by rw [hRL]; exact hL) hsH hGe)
  · exact exF (line_factor_cases c.minF hTa hRa hRal hRaL (by rw [hsTa]; exact hsF)
      (lineFactor_of_antitranspose hT (by omega) hGe))
  · exact exH (line_factor_cases c.minH hTa hRa hRal hRaL (by rw [hsTa]; exact hsH)
      (lineFactor_of_antitranspose hT (by omega) hGe))

/-- **`prop:zero-remainder` (ii)**, from the body equality. -/
theorem zeroRemainderOneEmpty_of_bodies (hB : ZeroRemainderBodies) : ZeroRemainderOneEmpty := by
  intro n F H χ χ' c hnd hk
  obtain ⟨T, L, hT, hTs, hL, hRF⟩ := hB c hnd (Or.inl hk)
  exact false_of_row_factor c hnd hT hTs hL hRF

/-- **`prop:zero-remainder` (i)**, from the body equality. -/
theorem zeroRemainderLines_of_bodies (hB : ZeroRemainderBodies) : ZeroRemainderLines := by
  intro n F H χ χ' c hnd hD hC hg hk
  obtain ⟨T, L, hT, hTs, hL, hRF⟩ := hB c hnd (Or.inr ⟨hD, hC, hg, hk⟩)
  exact false_of_row_factor c hnd hT hTs hL hRF

end SkewRibbonPeriod
