/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Empty.SeamExit
import SkewRibbonPeriod.Empty.Defs
import SkewRibbonPeriod.Empty.CoincidentFrameLine

/-!
# `lem:empty-seams`, the full statement

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, `lem:empty-seams`).

`empty_seams` states the lemma at an original comparison with two empty marks: the outer `C` is a
ribbon, the integer parameters `μ, ℓ`, the ribbons `T, T'` of `μ` cells with `s_T = s_{T'}` and the
outers `D = T ∘_∅ Row_B`, `C = T' ∘_∅ Row_A` (after a simultaneous whole antitransposition if
needed), the near joins at every `g`-seam of the two inner natives and the agreement of the height
difference words of all `g`-bodies of each native.

The comparison carries the joint induction package (`JointBelow n`), the absence of line charts on
the class and source minimality, which the proof uses: the ribbon `C` and the factorization of the
outers come from the ribbon classification and lower-area period equality at the same area, and the
statement is not available for a bare pair of source-minimal charts.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- **The height difference word of a body.**  If `S` has `𝒫(g, 0)`, then the difference word
`a - b` of every `g`-body agrees with that of the first body. -/
theorem body_difference_periodic {S : Diagram} {g : ℕ} (hP : HasPHeights S g 0) {j r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r < g) (hj : j < span S / g) :
    wordA S ((j * g + r : ℕ) : ℤ) - wordB S ((j * g + r : ℕ) : ℤ) =
      wordA S (r : ℤ) - wordB S (r : ℤ) := by
  obtain ⟨hS, hg, hspan, hper, hsing⟩ := hP
  set L := span S / g with hL
  have hLg : span S = L * g := by simpa using hspan
  -- heights at the multiples of `g` are one
  have h0 : ∀ i : ℕ, i < L → SkewGluing.height S (minContent S + ((i * g : ℕ) : ℤ)) = 1 := by
    intro i hi
    have := (hsing i hi).1
    have e : ((0 + i * g : ℕ) : ℤ) = ((i * g : ℕ) : ℤ) := by simp
    rw [e] at this
    exact this.height_eq
  have hzero : SkewGluing.height S (minContent S + ((0 : ℕ) : ℤ)) = 1 := by
    simpa using Response.height_zero hS
  -- the heights inside a body repeat
  have key : ∀ i : ℕ, i < L → ∀ s : ℕ, s < g →
      SkewGluing.height S (minContent S + ((i * g + s : ℕ) : ℤ)) =
        SkewGluing.height S (minContent S + ((s : ℕ) : ℤ)) := by
    intro i
    induction i with
    | zero => intro _ s _; simp
    | succ i ih =>
      intro hi s hs
      rcases Nat.eq_zero_or_pos s with rfl | hs0
      · have h1 := h0 (i + 1) hi
        have h2 : SkewGluing.height S (minContent S + ((0 : ℕ) : ℤ)) = 1 := hzero
        simp only [Nat.add_zero]
        rw [h1]
        simpa using h2.symm
      · have hi' : i < L := by omega
        have := hper (i * g + s) (by have := Nat.zero_le (i * g); omega) (by
          have e : i * g + s + g = (i + 1) * g + s := by ring
          rw [e]
          have : (i + 1) * g + s < L * g := by nlinarith
          exact this)
        have e : ((i * g + s + g : ℕ) : ℤ) = (((i + 1) * g + s : ℕ) : ℤ) := by push_cast; ring
        rw [e] at this
        rw [this]
        exact ih hi' s hs
  have hstep1 := height_step_words S ((j * g + r : ℕ) : ℤ)
  have hstep2 := height_step_words S (r : ℤ)
  have e1 : (((j * g + r : ℕ) : ℤ) - 1) = ((j * g + (r - 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hr1]; ring
  have e2 : ((r : ℤ) - 1) = (((r - 1 : ℕ)) : ℤ) := by push_cast [Nat.cast_sub hr1]; ring
  rw [e1] at hstep1
  rw [e2] at hstep2
  rw [← hstep1, ← hstep2, key j hj r hr2, key j hj (r - 1) (by omega)]


/-! ### Rows over rows -/

theorem isRowDiagram_rowCells (k : ℕ) : IsRowDiagram (rowCells 0 (k : ℤ)) :=
  ⟨0, fun x hx => (mem_rowCells.mp (show (x.1, x.2) ∈ rowCells 0 (k : ℤ) from hx)).1⟩

theorem card_rowCells' (k : ℕ) : (rowCells 0 (k : ℤ)).card = k := by
  have := card_rowCells k; simpa using this

theorem interior_eq_empty_of_row {X : Diagram} (hX : IsConnectedSkew X) (hXr : IsRowDiagram X) :
    interior X = ∅ := by
  rw [interior_eq_empty_iff_card_eq_span hX.1]
  exact card_eq_span_of_line (Or.inl hXr)

/-- A row inner over a row outer of `k` cells is a row of `|X| k` cells. -/
theorem compose_row_row {X : Diagram} (hX : IsConnectedSkew X) (hXr : IsRowDiagram X)
    (ha : 2 ≤ X.card) {k : ℕ} (hk : 1 ≤ k) :
    IsConnectedSkew ((emptyMarkH X).compose (rowCells 0 (k : ℤ))) ∧
      IsRowDiagram ((emptyMarkH X).compose (rowCells 0 (k : ℤ))) ∧
      ((emptyMarkH X).compose (rowCells 0 (k : ℤ))).card = X.card * k := by
  have hT : IsConnectedSkew (rowCells 0 (k : ℤ)) := isConnectedSkew_rowCells (by omega)
  have hK := (emptyMarkH_isLegal hX).isConnectedSkew_compose hT
  refine ⟨hK, ?_, ?_⟩
  · have hp := cellProfile_compose_row hX hXr ha hT
    have h1 := (cellProfile_spec hK).1
    have h2 := (cellProfile_spec hT).1
    rw [hp] at h1
    rw [numRows_eq_one_of_isRow hT.2.1 (isRowDiagram_rowCells k)] at h2
    simp only at h1
    exact isRowDiagram_of_numRows_eq_one (by omega)
  · have := card_compose_empty_ribbon_inner (ω := emptyMarkH X)
      (isRibbon_of_interior hX (interior_eq_empty_of_row hX hXr)) ⟨rfl, rfl, rfl⟩ hT.2.1
    rw [this, card_rowCells']
    change k * X.card = X.card * k
    ring

/-- A row of `B μ` cells is `Row_μ ∘_∅ Row_B`, with `μ ≥ 1`. -/
theorem row_eq_rowSplit {D : Diagram} (hD : IsConnectedSkew D) (hDr : IsRowDiagram D) {B μ : ℕ}
    (hB : 2 ≤ B) (hμ : 1 ≤ μ) (hc : D.card = B * μ) :
    ∃ v : ℤ × ℤ,
      D = translate v ((emptyMarkH (rowCells 0 (B : ℤ))).compose (rowCells 0 (μ : ℤ))) := by
  have hV : IsConnectedSkew (rowCells 0 (B : ℤ)) := isConnectedSkew_rowCells (by omega)
  obtain ⟨hK, hKr, hKc⟩ :=
    compose_row_row hV (isRowDiagram_rowCells B) (by rw [card_rowCells']; exact hB) hμ
  rw [card_rowCells'] at hKc
  exact eq_translate_of_row hK hD hKr hDr (by rw [hc, hKc])


/-- A ribbon of `B μ` cells with every row divisible by `B ≥ 2` is `T ∘_∅ Row_B` for a ribbon `T`
of `μ` cells. -/
theorem ribbon_rowSplit {D : Diagram} (hD : IsConnectedSkew D) (hI : interior D = ∅) {B μ : ℕ}
    (hB : 2 ≤ B) (hμ : 1 ≤ μ) (hc : D.card = B * μ)
    (hd : ∀ i, B ∣ (cellProfile D).2.r i) :
    ∃ (T : Diagram) (v : ℤ × ℤ), GaugeExample.IsRibbon T ∧ T.card = μ ∧
      D = translate v ((emptyMarkH (rowCells 0 (B : ℤ))).compose T) := by
  have hV : IsConnectedSkew (rowCells 0 (B : ℤ)) := isConnectedSkew_rowCells (by omega)
  by_cases hn : 1 ≤ (cellProfile D).1
  · obtain ⟨T, v, hT, hTI, -, hv⟩ := ribbon_row_decomp hD hI hB (P := (cellProfile D).2) rfl hn hd
    refine ⟨T, v, isRibbon_of_interior hT hTI, ?_, hv⟩
    have hsp := span_of_split hT hTI hV isLine_rowCells hv
    rw [card_rowCells', ← IsRibbon.card_eq_span (isRibbon_of_interior hD hI), hc] at hsp
    have : B * μ = B * T.card := by rw [hsp]; ring
    exact (Nat.eq_of_mul_eq_mul_left (by omega) this).symm
  · have hn0 : (cellProfile D).1 = 0 := by omega
    have hrows : numRows D = 1 := by have := (cellProfile_spec hD).1; omega
    have hDr := isRowDiagram_of_numRows_eq_one hrows
    obtain ⟨v, hv⟩ := row_eq_rowSplit hD hDr hB hμ hc
    refine ⟨rowCells 0 (μ : ℤ), v, isRibbon_of_interior (isConnectedSkew_rowCells (by omega))
      (interior_eq_empty_of_row (isConnectedSkew_rowCells (by omega)) (isRowDiagram_rowCells μ)),
      card_rowCells' μ, hv⟩

/-- **`s_T = s_{T'}`.**  Two row inners of `A` and `B` cells over the two split outers, with equal
Schur functions of the composites, force equal functions of the split ribbons. -/
theorem schur_eq_of_row_splits {X Y D C T T' : Diagram} {tD tC : ℤ × ℤ} {A B : ℕ}
    (hX : IsConnectedSkew X) (hXr : IsRowDiagram X) (hXA : X.card = A)
    (hY : IsConnectedSkew Y) (hYr : IsRowDiagram Y) (hYB : Y.card = B)
    (hA : 2 ≤ A) (hB : 2 ≤ B) (hT : IsConnectedSkew T) (hT' : IsConnectedSkew T')
    (hD : D = translate tD ((emptyMarkH (rowCells 0 (B : ℤ))).compose T))
    (hC : C = translate tC ((emptyMarkH (rowCells 0 (A : ℤ))).compose T'))
    (hs : cellSchur ((emptyMarkH X).compose D) = cellSchur ((emptyMarkH Y).compose C)) :
    cellSchur T = cellSchur T' := by
  have hRB : IsConnectedSkew (rowCells 0 (B : ℤ)) := isConnectedSkew_rowCells (by omega)
  have hRA : IsConnectedSkew (rowCells 0 (A : ℤ)) := isConnectedSkew_rowCells (by omega)
  have hne : ((emptyMarkH (rowCells 0 (B : ℤ))).compose T).Nonempty :=
    ((emptyMarkH_isLegal hRB).isConnectedSkew_compose hT).2.1
  have hne' : ((emptyMarkH (rowCells 0 (A : ℤ))).compose T').Nonempty :=
    ((emptyMarkH_isLegal hRA).isConnectedSkew_compose hT').2.1
  rw [hD, hC, compose_translate_outer tD hne, compose_translate_outer tC hne', cellSchur_translate,
    cellSchur_translate, compose_emptyMarkH_assoc hX hRB hT.2.1,
    compose_emptyMarkH_assoc hY hRA hT'.2.1] at hs
  obtain ⟨hK1, hK1r, hK1c⟩ := compose_row_row hX hXr (by omega) (k := B) (by omega)
  obtain ⟨hK2, hK2r, hK2c⟩ := compose_row_row hY hYr (by omega) (k := A) (by omega)
  rw [hXA] at hK1c
  rw [hYB] at hK2c
  obtain ⟨t, ht⟩ := eq_translate_of_row hK1 hK2 hK1r hK2r (by rw [hK1c, hK2c]; ring)
  rw [ht, emptyMarkH_translate_compose t _ hT'.2.1, cellSchur_translate] at hs
  exact faithful (emptyMarkH_isLegal hK1) hT hT' hs


/-- The comparison data of the two sides in one orientation: from rows divisible by the opposite
period, both outers split over a common row, with equal functions of the split ribbons. -/
theorem split_outers_of_rows {X Y D' C' : Diagram} {A B : ℕ}
    (hX : IsConnectedSkew X) (hXr : IsRowDiagram X) (hXA : X.card = A)
    (hY : IsConnectedSkew Y) (hYr : IsRowDiagram Y) (hYB : Y.card = B)
    (hA : 2 ≤ A) (hB : 2 ≤ B)
    (hD' : IsConnectedSkew D') (hC' : IsConnectedSkew C') (hD'I : interior D' = ∅)
    (hC'I : interior C' = ∅) (hcard : D'.card * A = C'.card * B) (hmD : 1 ≤ D'.card)
    (hdD : ∀ i, B ∣ (cellProfile D').2.r i) (hdC : ∀ j, A ∣ (cellProfile C').2.r j)
    (hs : cellSchur ((emptyMarkH X).compose D') = cellSchur ((emptyMarkH Y).compose C')) :
    ∃ μ : ℕ, 1 ≤ μ ∧ D'.card = μ * B ∧ C'.card = μ * A ∧
      ∃ (T T' : Diagram) (tD tC : ℤ × ℤ), GaugeExample.IsRibbon T ∧ GaugeExample.IsRibbon T' ∧
        T.card = μ ∧ T'.card = μ ∧ cellSchur T = cellSchur T' ∧
        D' = translate tD ((emptyMarkH (rowCells 0 (B : ℤ))).compose T) ∧
        C' = translate tC ((emptyMarkH (rowCells 0 (A : ℤ))).compose T') := by
  obtain ⟨μ, hμ⟩ : B ∣ D'.card := by
    rw [card_eq_sum_rows hD']; exact Finset.dvd_sum fun i _ => hdD i
  have hμC : C'.card = μ * A := by
    have : C'.card * B = (μ * A) * B := by rw [← hcard, hμ]; ring
    exact Nat.eq_of_mul_eq_mul_right (by omega) this
  have hμ1 : 1 ≤ μ := by
    rcases Nat.eq_zero_or_pos μ with h | h
    · exfalso
      have : D'.card = 0 := by rw [hμ, h, Nat.mul_zero]
      omega
    · exact h
  have hD'c : D'.card = B * μ := hμ
  have hC'c : C'.card = A * μ := by rw [hμC]; ring
  obtain ⟨T, tD, hT, hTc, hTD⟩ := ribbon_rowSplit hD' hD'I hB hμ1 hD'c hdD
  obtain ⟨T', tC, hT', hT'c, hT'C⟩ := ribbon_rowSplit hC' hC'I hA hμ1 hC'c hdC
  exact ⟨μ, hμ1, by rw [hμ]; ring, hμC, T, T', tD, tC, hT, hT', hTc, hT'c,
    schur_eq_of_row_splits hX hXr hXA hY hYr hYB hA hB hT.1 hT'.1 hTD hT'C hs, hTD, hT'C⟩


/-- Every `g`-seam of `W` inside its first `m` bodies is a near join: both words vanish at the
multiples `j g`, `1 ≤ j < m`. -/
def NearSeams (W : Diagram) (g m : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j < m → wordA W ((j * g : ℕ) : ℤ) = 0 ∧ wordB W ((j * g : ℕ) : ℤ) = 0

/-- All `m` bodies of `W` of width `g` share the height difference word of the first body. -/
def SameBodyCore (W : Diagram) (g m : ℕ) : Prop :=
  ∀ j r : ℕ, j < m → 1 ≤ r → r < g →
    wordA W ((j * g + r : ℕ) : ℤ) - wordB W ((j * g + r : ℕ) : ℤ) =
      wordA W (r : ℤ) - wordB W (r : ℤ)

/-- **`lem:empty-seams`.**  At an original comparison with two empty marks, `p = A g`,
`q = B g`, `gcd (A, B) = 1`, `A > B ≥ 2`: the outer `C` is a ribbon; there are `μ, ℓ ≥ 1` with
`|D| = μ B`, `|C| = μ A`, `|E| = A ℓ`, `|U| = B ℓ`, `n = μ A B ℓ`; after a simultaneous whole
antitransposition if needed, `D = T ∘_∅ Row_B` and `C = T' ∘_∅ Row_A` for ribbons `T, T'` of `μ`
cells with `s_T = s_{T'}`, each up to translation; the `g`-seams of the two inner natives (in that
orientation) are near joins; and all bodies of each native share one height difference word. -/
theorem empty_seams (hRC : RibbonClassification) {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (c : Comparison n F H χ χ') (hnd : ¬ c.q ∣ c.p) (h1 : markKind χ.ω = .empty)
    (h2 : markKind χ'.ω = .empty) {A B g : ℕ} (hg : 0 < g) (hpA : c.p = A * g)
    (hqB : c.q = B * g) (hAB : Nat.Coprime A B) (hB : 2 ≤ B) (hBA : B < A) :
    GaugeExample.IsRibbon χ'.D ∧
      ∃ μ ℓ : ℕ, 1 ≤ μ ∧ 1 ≤ ℓ ∧ χ.D.card = μ * B ∧ χ'.D.card = μ * A ∧
        χ.ω.E.card = A * ℓ ∧ χ'.ω.E.card = B * ℓ ∧ F.card = μ * A * B * ℓ ∧
        ∃ (flip : Bool) (T T' : Diagram) (tD tC : ℤ × ℤ),
          GaugeExample.IsRibbon T ∧ GaugeExample.IsRibbon T' ∧ T.card = μ ∧ T'.card = μ ∧
          cellSchur T = cellSchur T' ∧
          (if flip then antitranspose χ.D else χ.D) =
            translate tD ((emptyMarkH (rowCells 0 (B : ℤ))).compose T) ∧
          (if flip then antitranspose χ'.D else χ'.D) =
            translate tC ((emptyMarkH (rowCells 0 (A : ℤ))).compose T') ∧
          NearSeams (if flip then antitranspose χ.ω.E else χ.ω.E) g A ∧
          NearSeams (if flip then antitranspose χ'.ω.E else χ'.ω.E) g B ∧
          SameBodyCore χ.ω.E g A ∧ SameBodyCore χ'.ω.E g B := by
  obtain ⟨hs, rA, sA, rB, sB⟩ := seam_schur_eq c hnd h1 h2 hg hpA hqB hAB
  obtain ⟨hPE, hPU⟩ := emptyNatives_hasPHeights c hnd h1 h2 hg hpA hqB hAB
  have hCI := competing_outer_ribbon c hnd h1 h2 hg hpA hqB hAB
  have hCrib : GaugeExample.IsRibbon χ'.D := isRibbon_of_interior c.minH.1.1 hCI
  refine ⟨hCrib, ?_⟩
  have hA : 2 ≤ A := by omega
  set A₀ := sampleOf χ.ω.E g
  set B₀ := sampleOf χ'.ω.E g
  have hAc : IsConnectedSkew A₀ := (samples_sampleOf hPE.1 (GridFlat.of_hasPHeights hPE hg)).conn
  have hBc : IsConnectedSkew B₀ := (samples_sampleOf hPU.1 (GridFlat.of_hasPHeights hPU hg)).conn
  have cA : A₀.card = A := by rw [(interior_eq_empty_iff_card_eq_span hAc.1).1 rA, sA]
  have cB : B₀.card = B := by rw [(interior_eq_empty_iff_card_eq_span hBc.1).1 rB, sB]
  have hD := c.minF.1.1
  have hC := c.minH.1.1
  have hDI := c.ribbon
  have hKF : IsConnectedSkew ((emptyMarkH A₀).compose χ.D) :=
    (isLegalEmpty_emptyMarkH hAc).1.isConnectedSkew_compose hD
  have hKH : IsConnectedSkew ((emptyMarkH B₀).compose χ'.D) :=
    (isLegalEmpty_emptyMarkH hBc).1.isConnectedSkew_compose hC
  have hKFI := (interior_compose_ribbon_inner_iff hAc rA hD).2 hDI
  have hcard : χ.D.card * A = χ'.D.card * B := by
    have e1 := card_compose_empty_ribbon_inner (ω := emptyMarkH A₀)
      (isRibbon_of_interior hAc rA) ⟨rfl, rfl, rfl⟩ hD.2.1
    have e2 := card_compose_empty_ribbon_inner (ω := emptyMarkH B₀)
      (isRibbon_of_interior hBc rB) ⟨rfl, rfl, rfl⟩ hC.2.1
    have := card_eq_of_cellSchur_eq hKF hKH.1 hs.symm
    change ((emptyMarkH A₀).compose χ.D).card = χ.D.card * A₀.card at e1
    change ((emptyMarkH B₀).compose χ'.D).card = χ'.D.card * B₀.card at e2
    rw [e1, e2, cA, cB] at this
    exact this.symm
  let ρ₁ : Chart := ⟨χ.D, emptyMarkH A₀⟩
  let ρ₂ : Chart := ⟨χ'.D, emptyMarkH B₀⟩
  have hρ₁ : ρ₁.IsProperLegal := ⟨hD, c.minF.1.2.1, by
    change 2 ≤ A₀.card; omega, emptyMarkH_isLegal hAc⟩
  have hρ₂ : ρ₂.IsProperLegal := ⟨hC, c.minH.1.2.1, by
    change 2 ≤ B₀.card; omega, emptyMarkH_isLegal hBc⟩
  have pA : ρ₁.period.toNat = A := by
    change (emptyMarkH A₀).period.toNat = A; rw [period_toNat_emptyMarkH hAc, sA]
  have pB : ρ₂.period.toNat = B := by
    change (emptyMarkH B₀).period.toNat = B; rw [period_toNat_emptyMarkH hBc, sB]
  have hax : SameAxis A₀ B₀ := coprime_charts_axis hRC hKF hKFI hKH hs hρ₁ hρ₂
    ⟨0, (SkewGluing.translate_zero).symm⟩ ⟨0, (SkewGluing.translate_zero).symm⟩
    (by rw [pA, pB]; exact hAB)
  have hmD : 1 ≤ χ.D.card := by have := c.minF.1.2.1; omega
  -- the integer parameters
  have hpe : χ.period = ((A * g : ℕ) : ℤ) := by
    rw [← hpA]; exact (Int.toNat_of_nonneg c.minF.1.2.2.2.period_pos.le).symm
  have hqe : χ'.period = ((B * g : ℕ) : ℤ) := by
    rw [← hqB]; exact (Int.toNat_of_nonneg c.minH.1.2.2.2.period_pos.le).symm
  let K : OriginalComparison :=
    ⟨F, H, χ, χ', c.schur, c.minF, c.minH, isRibbon_of_interior hD hDI⟩
  obtain ⟨μ₀, ℓ, hμ₀, hℓ, hDc, hCc, hEc, hUc, hFc⟩ :=
    empty_seams_integer_clause K (isLegalEmpty_of_markKind c.minF.1 h1).isEmptyMark
      (isLegalEmpty_of_markKind c.minH.1 h2).isEmptyMark hpe hqe hAB hg hCrib
  -- the split
  have hnear : ∀ {W : Diagram} {m : ℕ} (hP : HasPHeights W g 0) (hsp : span W = m * g),
      SameBodyCore W g m := by
    intro W m hP hsp j r hj hr1 hr2
    apply body_difference_periodic hP hr1 hr2
    have : span W / g = m := by rw [hsp, Nat.mul_div_cancel _ hg]
    rw [this]; exact hj
  have spE : span χ.ω.E = A * g := by
    rw [span_E_of_isLegalEmpty (isLegalEmpty_of_markKind c.minF.1 h1)]; exact hpA
  have spU : span χ'.ω.E = B * g := by
    rw [span_E_of_isLegalEmpty (isLegalEmpty_of_markKind c.minH.1 h2)]; exact hqB
  have bodyE : SameBodyCore χ.ω.E g A := hnear hPE spE
  have bodyU : SameBodyCore χ'.ω.E g B := hnear hPU spU
  rcases hax with ⟨hAr, hBr⟩ | ⟨hAcol, hBcol⟩
  · obtain ⟨-, dD, dC⟩ := rows_dvd_of_seam hAc hAr hBc hBr (by omega) (by omega)
      (by rw [cA, cB]; exact hAB) hD hC hs
    rw [cB] at dD
    rw [cA] at dC
    obtain ⟨μ, hμ, hDμ, hCμ, T, T', tD, tC, hT, hT', hTc, hT'c, hsT, hTD, hT'C⟩ :=
      split_outers_of_rows hAc hAr cA hBc hBr cB hA hB hD hC hDI hCI hcard hmD dD dC hs
    have hμμ : μ₀ = μ := Nat.eq_of_mul_eq_mul_right (by omega) (hDc.symm.trans hDμ)
    subst hμμ
    refine ⟨μ₀, ℓ, hμ₀, hℓ, hDc, hCc, hEc, hUc, hFc, false, T, T', tD, tC, hT, hT', hTc, hT'c,
      hsT, hTD, hT'C, ?_, ?_, bodyE, bodyU⟩
    · exact fun j hj1 hj2 => near_of_sample_row hPE.1 hg hPE (by rw [sA]) hAr j hj1 hj2
    · exact fun j hj1 hj2 => near_of_sample_row hPU.1 hg hPU (by rw [sB]) hBr j hj1 hj2
  · have hs' := seam_schur_anti hAc hBc hD hC hs
    have hAr := isRowDiagram_antitranspose hAcol
    have hBr := isRowDiagram_antitranspose hBcol
    have hDa := isConnectedSkew_antitranspose hD
    have hCa := isConnectedSkew_antitranspose hC
    obtain ⟨-, dD, dC⟩ := rows_dvd_of_seam (isConnectedSkew_antitranspose hAc) hAr
      (isConnectedSkew_antitranspose hBc) hBr (by rw [card_antitranspose]; omega)
      (by rw [card_antitranspose]; omega)
      (by rw [card_antitranspose, card_antitranspose, cA, cB]; exact hAB) hDa hCa hs'
    rw [card_antitranspose, cB] at dD
    rw [card_antitranspose, cA] at dC
    obtain ⟨μ, hμ, hDμ, hCμ, T, T', tD, tC, hT, hT', hTc, hT'c, hsT, hTD, hT'C⟩ :=
      split_outers_of_rows (isConnectedSkew_antitranspose hAc) hAr (by rw [card_antitranspose, cA])
        (isConnectedSkew_antitranspose hBc) hBr (by rw [card_antitranspose, cB]) hA hB hDa hCa
        ((interior_antitranspose_eq_empty hD.1).2 hDI)
        ((interior_antitranspose_eq_empty hC.1).2 hCI)
        (by rw [card_antitranspose, card_antitranspose]; exact hcard)
        (by rw [card_antitranspose]; exact hmD) dD dC hs'
    rw [card_antitranspose] at hDμ hCμ
    have hμμ : μ₀ = μ := Nat.eq_of_mul_eq_mul_right (by omega) (hDc.symm.trans hDμ)
    subst hμμ
    refine ⟨μ₀, ℓ, hμ₀, hℓ, hDc, hCc, hEc, hUc, hFc, true, T, T', tD, tC, hT, hT', hTc, hT'c,
      hsT, hTD, hT'C, ?_, ?_, bodyE, bodyU⟩
    · exact fun j hj1 hj2 => near_of_sample_column hPE.1 hg hPE spE (by rw [sA]) hAcol j hj1 hj2
    · exact fun j hj1 hj2 => near_of_sample_column hPU.1 hg hPU spU (by rw [sB]) hBcol j hj1 hj2

end SkewRibbonPeriod
