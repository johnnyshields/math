/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.OrdinaryActualMarkBlocks
import SkewRibbonRecognition.Children.EmptyPSideProof
import SkewRibbonRecognition.Cofaces.OrdinaryPairMarked

/-!
# The complete ordinary coface pairs

Formalizes the signed children and complete private products in
`ph:coface-data` and `ph:ordinary-two-copy`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

/-- The two whole ordinary comparisons, with the literal coface flags and the complete private
products. The cuts and their ranks still remember unit blocks. -/
structure OrdinaryCompletePair (D : Diagram) (a k a' k' : ℤ) : Prop where
  column : ∃ S T : Diagram, IsConnectedSkew S ∧ IsConnectedSkew T ∧
    span S = span T ∧ span S < span D ∧ S.card < D.card ∧ T.card < D.card ∧
    cellSchur S = cellSchur T ∧
    (∀ x ≤ span S, closedX S x = closedX D x) ∧
    (∀ x ≤ span S, closedY S x = closedY D x - if (x : ℤ) = k then 1 else 0) ∧
    (∀ x ≤ span T, closedX T x = closedX (SkewGluing.rotate D) x) ∧
    (∀ x ≤ span T, closedY T x = closedY (SkewGluing.rotate D) x - if (x : ℤ) = k' then 1 else 0)
  numerator : ∃ S T : Diagram, IsConnectedSkew S ∧ IsConnectedSkew T ∧
    span S = span T ∧ span S < span D ∧ S.card < D.card ∧ T.card < D.card ∧
    cellSchur S = cellSchur T ∧
    (∀ x ≤ span S, closedX S x = closedX D x + if (x : ℤ) = a then 1 else 0) ∧
    (∀ x ≤ span S, closedY S x = closedY D x) ∧
    (∀ x ≤ span T, closedX T x = closedX (SkewGluing.rotate D) x + if (x : ℤ) = a' then 1 else 0) ∧
    (∀ x ≤ span T, closedY T x = closedY (SkewGluing.rotate D) x)

/-- The value-indexed coframe agrees with the indexed coframe on an actual proper column. -/
theorem mixedG_at_properCol {D : Diagram} {a : ℤ} (j : Fin (cellProfile D).1)
    (h : properCols (cellProfile D).2 j = a) : mixedG D a = cofaceG (cellProfile D).2 j := by
  classical
  have h₀ : ∃ l, properCols (cellProfile D).2 l = a := ⟨j, h⟩
  unfold mixedG
  rw [dite_eq_left h₀, (properCols_strictAnti _).injective (h₀.choose_spec.trans h.symm)]

/-- Clearing the two own returned normalizers retains their actual mark-factor ratio. -/
theorem normalized_ordinary_clear {x y G U mg mu : FractionRing Lambda} {q : ℚ}
    (hg : G ≠ 0) (hmu : mu ≠ 0)
    {Γ : FractionRing Lambda} (hl : G = Γ / mg) (hh : U = Γ / mu)
    (h : y / U = (q : FractionRing Lambda) * (x / G)) :
    y = (q : FractionRing Lambda) * (mg / mu) * x := by
  have hΓ : Γ ≠ 0 := by
    intro e
    exact hg (by rw [hl, e, zero_div])
  rw [hl, hh] at h
  field_simp at h ⊢
  linear_combination h

/-- At the zero column the physical denominator is normalized to one. -/
theorem ordinary_zero_normalizer (D : Diagram) : mixedGt D 0 = 1 := by
  classical
  unfold mixedGt
  rw [dite_eq_right]
  rintro ⟨j, h⟩
  exact (properCols_pos _ j).ne' h

/-- Read both comparisons on their actual profiles, with own mark factors. This yields the signed
constant, the strict coface flags, and both complete private products with retained ranks. -/
theorem ordinary_complete_pair_of_raw {D : Diagram} (hD : IsConnectedSkew D) {v : ℕ}
    {m₁ m₂ : Lambda} (M : OrdinaryMarkBlock (cellProfile D).2 v m₁)
    (M' : OrdinaryMarkBlock (cellProfile (SkewGluing.rotate D)).2 v m₂)
    (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (h₁ : m₁ ∈ lowLetters v) (h₂ : m₂ ∈ lowLetters v)
    (j : Fin (cellProfile D).1) (j' : Fin (cellProfile (SkewGluing.rotate D)).1)
    (hj : (v : ℤ) < properCols (cellProfile D).2 j)
    (hj' : (v : ℤ) < properCols (cellProfile (SkewGluing.rotate D)).2 j')
    {a a' : ℤ} (ha : (v : ℤ) < a) (ha' : (v : ℤ) < a')
    (hn : ∀ i, (cellProfile D).2.xi i ≠ a) (hn' : ∀ i, (cellProfile (SkewGluing.rotate D)).2.xi i ≠ a')
    (hN : a < (cellProfile D).2.xi 0) (hN' : a' < (cellProfile (SkewGluing.rotate D)).2.xi 0)
    {q : ℚ}
    (hG : cofaceG (cellProfile (SkewGluing.rotate D)).2 j' = (q : FractionRing Lambda) *
      (algebraMap Lambda (FractionRing Lambda) m₁ / algebraMap Lambda (FractionRing Lambda) m₂) *
        cofaceG (cellProfile D).2 j)
    (hP : cofaceP (cellProfile (SkewGluing.rotate D)).2 a' = (q : FractionRing Lambda) *
      (algebraMap Lambda (FractionRing Lambda) m₁ / algebraMap Lambda (FractionRing Lambda) m₂) *
        cofaceP (cellProfile D).2 a) :
    (q = 1 ∨ q = -1) ∧
    OrdinaryCompletePair D a (properCols (cellProfile D).2 j) a'
      (properCols (cellProfile (SkewGluing.rotate D)).2 j') ∧
    ∃ bG bG' bP bP' : ℕ,
      bG ≤ j.val ∧ bG' ≤ j'.val ∧
      IsCut (properRows (cellProfile D).2) (properCols (cellProfile D).2) bG ∧
      IsCut (properRows (cellProfile (SkewGluing.rotate D)).2) (properCols (cellProfile (SkewGluing.rotate D)).2) bG' ∧
      IsCut (properRows (cellProfile D).2) (properCols (cellProfile D).2) bP ∧
      IsCut (properRows (cellProfile (SkewGluing.rotate D)).2) (properCols (cellProfile (SkewGluing.rotate D)).2) bP' ∧
      (cellProfile D).1 - bG = (cellProfile (SkewGluing.rotate D)).1 - bG' ∧
      (cellProfile D).1 - bP = (cellProfile (SkewGluing.rotate D)).1 - bP' ∧
      cellSchur (ordinaryPrivateCells (cellProfile D).2 bG M.cut) =
        cellSchur (ordinaryPrivateCells (cellProfile (SkewGluing.rotate D)).2 bG' M'.cut) ∧
      cellSchur (ordinaryPrivateCells (cellProfile D).2 bP M.cut) =
        cellSchur (ordinaryPrivateCells (cellProfile (SkewGluing.rotate D)).2 bP' M'.cut) := by
  obtain ⟨bG, bG', hbG, hbG', hcg, hcg', hrg, hsign, hpg, -⟩ :=
    ordinary_G_products M M' hm₁ hm₂ h₁ h₂ j j' hj hj' hG
  obtain ⟨bP, bP', hcp, hcp', -, -, hrp, -, hpp, -⟩ :=
    ordinary_P_products M M' hm₁ hm₂ h₁ h₂ ha ha' hn hn' hN hN' hP
  have hD' := isConnectedSkew_rotate hD
  obtain ⟨S, A, e, hS, hjS, hSD, hSX, hSY, hSA, hA, hAs, hGS⟩ := coface_G_child hD j
  obtain ⟨T, B, e', hT, hjT, hTD, hTX, hTY, hTA, hB, hBs, hGT⟩ := coface_G_child hD' j'
  rw [hGS, hGT] at hG
  have heG := child_equality_ceiling_signed hT hS hB hA hBs hAs (by omega) (by omega)
    hm₁ hm₂ h₁ h₂ e' e hG
  have hGTspan := span_eq_of_cellSchur_eq hT hS heG
  obtain ⟨U, A', f, hU, hajU, hUD, hUX, hUY, hUA, hA', hA's, hPU⟩ := coface_P_child hD (by omega) hn hN
  obtain ⟨V, B', f', hV, hajV, hVD, hVX, hVY, hVA, hB', hB's, hPV⟩ := coface_P_child hD' (by omega) hn' hN'
  rw [hPU, hPV] at hP
  have heP := child_equality_ceiling_signed hV hU hB' hA' hB's hA's (by omega) (by omega)
    hm₁ hm₂ h₁ h₂ f' f hP
  have hPVspan := span_eq_of_cellSchur_eq hV hU heP
  rw [Chart.card_rotate] at hTA hVA
  refine ⟨hsign, ⟨?_, ?_⟩, bG, bG', bP, bP', hbG, hbG', hcg, hcg', hcp, hcp', hrg, hrp, hpg, hpp⟩
  · exact ⟨S, T, hS, hT, hGTspan.symm, hSD, hSA, hTA, heG.symm, hSX, hSY, hTX, hTY⟩
  · exact ⟨U, V, hU, hV, hPVspan.symm, hUD, hUA, hVA, heP.symm, hUX, hUY, hVX, hVY⟩

/-- Produce the ordinary original case-(a) coface conclusions from the actual signed-ratio
comparison. The two mark blocks are computed in the two own fields. -/
theorem ordinary_marked_complete_original {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a)
    {s t δ i : ℤ} (hp : μ.IsPhases s t) (hW : μ.W.Nonempty)
    {j : Fin (cellProfile μ.E).1} {j' : Fin (cellProfile μ.rotate.E).1}
    (h : OrdinaryPairMarked μ s t δ j j' i) :
    ∃ q : ℚ, (q = 1 ∨ q = -1) ∧
      OrdinaryCompletePair μ.E i (properCols (cellProfile μ.E).2 j)
        (i + ((μ.width : ℤ) - s - t)) (properCols (cellProfile μ.rotate.E).2 j') ∧
      ∃ (M : OrdinaryMarkBlock (cellProfile μ.E).2 μ.width (markCofactor μ.W s 0))
        (M' : OrdinaryMarkBlock (cellProfile μ.rotate.E).2 μ.width (markCofactor μ.W μ.width t))
        (bG bG' bP bP' : ℕ),
        (cellProfile μ.E).1 - bG = (cellProfile μ.rotate.E).1 - bG' ∧
        (cellProfile μ.E).1 - bP = (cellProfile μ.rotate.E).1 - bP' ∧
        cellSchur (ordinaryPrivateCells (cellProfile μ.E).2 bG M.cut) =
          cellSchur (ordinaryPrivateCells (cellProfile μ.rotate.E).2 bG' M'.cut) ∧
        cellSchur (ordinaryPrivateCells (cellProfile μ.E).2 bP M.cut) =
          cellSchur (ordinaryPrivateCells (cellProfile μ.rotate.E).2 bP' M'.cut) := by
  have hD : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨M⟩ := ordinary_low_mark_block hl hc hp hW
  obtain ⟨M'⟩ := ordinary_upper_mark_block hl hc hp hW
  obtain ⟨hm₁, hm₂, h₁, h₂⟩ := markCofactor_data hl hc hp hW
  unfold OrdinaryPairMarked OrdinaryPairMarkedQ at h
  obtain ⟨hcol, -, hn, hN, hn', hN', ⟨q, hG, hP⟩, ha', hj', ha, hj, -⟩ := h
  change Fin (cellProfile (SkewGluing.rotate μ.E)).1 at j'
  have hj₂ : (μ.width : ℤ) < properCols (cellProfile (SkewGluing.rotate μ.E)).2 j' := by
    change (μ.width : ℤ) < properCols (cellProfile μ.rotate.E).2 j'
    rw [hcol]; exact hj'
  obtain ⟨hs, hCh, bG, bG', bP, bP', -, -, -, -, -, -, hrG, hrP, hprodG, hprodP⟩ :=
    ordinary_complete_pair_of_raw hD M M' hm₁ hm₂ h₁ h₂ j j' hj hj₂ ha ha' hn hn' hN hN' hG hP
  exact ⟨q, hs, hCh, M, M', bG, bG', bP, bP', hrG, hrP, hprodG, hprodP⟩

end SkewRibbonRecognition
