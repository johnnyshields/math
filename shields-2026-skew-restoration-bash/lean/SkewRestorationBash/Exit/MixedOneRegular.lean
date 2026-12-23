/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitPoleBoard
import SkewRestorationBash.Exit.MixedPinNative

/-!
# A window whose flag weight differs from the area of the mark is regular at the root of the mark

A window of an original read, between three square cuts, that is occupied at the root of the monic
of a connected diagram `W` has a connected board `E` of the window flags with the monic of `W`
(`tts_offset_head_read`).  Equal monics give equal Schur functions, so the board has the area of
`W`, and its flag weight is its area.  A window whose flags have another weight is therefore
not occupied at that root: its residue there vanishes.

Sorry-free.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (CohField)

section OneRegular

/-- **A window whose flag weight is not the area of `W` is regular at the root of `W`.** -/
theorem mixed_window_regular_of_weight {N a B : ℕ} (D : NoTailRead N)
    (hB : 0 < B) (ha : 0 < a) (h₀ : 0 + (B + 1) ≤ N + 1) (hh : a + (B + 1) ≤ N + 1)
    (hc : HasPhysicalSquareCutBefore D.diagram (B + 1))
    (hl : HasPhysicalSquareCutBefore D.diagram a)
    (hr : HasPhysicalSquareCutBefore D.diagram (a + (B + 1)))
    (cap : OneTailActualCap D.diagram B) {W : Diagram} (hW : IsConnectedSkew W)
    (α : markedCapLowerField B)
    (hα : noTailTopEval B (X - C α) = noTailPanelMonic (cellProfile W).2)
    (hweight : mixedFlagWeight
      ((Finset.univ.filter fun x : Fin (B + 1) => Xw D.diagram ((a + x.val : ℕ) : ℤ) = 1).image
        fun x => (x.val : ℤ))
      ((Finset.univ.filter fun x : Fin (B + 1) => Yw D.diagram ((a + x.val : ℕ) : ℤ) = 1).image
        fun x => (x.val : ℤ)) ≠ (W.card : ℤ))
    (hD : IsConnectedSkew D.diagram) :
    ∃ P : Matrix (Fin (B + 1)) (Fin (B + 1)) PhysicalCoframeField,
      P.map positiveRawEmbedding = D.Q.submatrix (strideWindow hh) (strideWindow hh) ∧
      HasClearedLiveMatrix (markedCapRawEval B) α P 0 := by
  classical
  obtain ⟨P, V, hP, hV, hdich⟩ := tts_offset_head_read D hB h₀ hh hc hl hr cap α
  rcases hdich with ⟨hV0, -⟩ | ⟨-, -, r, E, hE, ⟨Pole⟩, hmon, -⟩
  · exact ⟨P, hP, hV0 ▸ hV⟩
  exfalso
  have hn := Pole.normalized
  have hrb : ∀ i : Fin (r + 1), 1 ≤ E.row i ∧ E.row i ≤ B := fun i => by
    have h1 := SkewCoframeRigidity.Coframe.col_last_le E i
    have h2 := E.row_nonempty i
    have h3 : E.row i ≤ E.row 0 := E.row_strictAnti.antitone (Fin.zero_le i)
    have hrow0 := SkewCoframeRigidity.Coframe.row_zero_eq E hn
    rw [hn] at h1
    rw [Pole.width] at hrow0
    omega
  have hcb : ∀ i : Fin (r + 1), 0 ≤ E.col i ∧ E.col i < B := fun i => by
    have h1 := SkewCoframeRigidity.Coframe.col_last_le E i
    have h2 := E.row_nonempty i
    have h3 : E.row i ≤ E.row 0 := E.row_strictAnti.antitone (Fin.zero_le i)
    have hrow0 := SkewCoframeRigidity.Coframe.row_zero_eq E hn
    rw [hn] at h1
    rw [Pole.width] at hrow0
    omega
  have hwin : ∀ x : Fin (B + 1),
      (strideWindow hh x ∈ Set.range (wholeProperRows (cellProfile D.diagram).2 D.top) ↔
        Xw D.diagram ((a + x.val : ℕ) : ℤ) = 1) ∧
      (strideWindow hh x ∈ Set.range (wholeProperCols (cellProfile D.diagram).2 D.top) ↔
        Yw D.diagram ((a + x.val : ℕ) : ℤ) = 1) := fun x =>
    tts_window_word_iff D hD hh x (by omega)
  let Pr := connectedBetaProfile E hn Pole.connected
  have hVc : IsConnectedSkew Pr.cells := Pr.isConnectedSkew_cells
  have hPr := placed_profile_beta_eq E hn Pole.connected
  have hVspan : SkewGluing.span Pr.cells = B := by
    rw [← profileBetaDiagram_span, hPr]
    exact Pole.width
  have hmV : noTailPanelMonic (cellProfile Pr.cells).2 = noTailPanelMonic (cellProfile W).2 := by
    rw [SkewGluing.cellProfile_cells]
    exact (hmon Pole.normalized Pole.connected).trans hα
  have hsch := ordinary_no_tail_same_monic_schur hVc hW hmV
  have hcard : Pr.cells.card = W.card := card_eq_of_cellSchur_eq hVc hW hsch
  have hw2 := mixedFlagWeight_betaXY hVc
  have hPx : Pr.xi = E.row := congrArg BetaDiagram.row hPr
  have hPz : Pr.zeta = E.col := congrArg BetaDiagram.col hPr
  have hbX : SkewRibbonPeriod.betaX Pr.cells = Finset.univ.image E.row := by
    unfold SkewRibbonPeriod.betaX
    rw [SkewGluing.cellProfile_cells]
    exact congrArg (fun f => Finset.univ.image f) hPx
  have hbY : SkewRibbonPeriod.betaY Pr.cells = Finset.univ.image E.col := by
    unfold SkewRibbonPeriod.betaY
    rw [SkewGluing.cellProfile_cells]
    exact congrArg (fun f => Finset.univ.image f) hPz
  have hWx : ((Finset.univ.filter fun x : Fin (B + 1) =>
      Xw D.diagram ((a + x.val : ℕ) : ℤ) = 1).image fun x => (x.val : ℤ)) =
      Finset.univ.image E.row := by
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, hi⟩ := (hE x).1.mp ((hwin x).1.mpr hx)
      exact ⟨i, hi⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨h1, h2⟩ := hrb i
      have hxn : ((E.row i).toNat : ℤ) = E.row i := Int.toNat_of_nonneg (by omega)
      let x : Fin (B + 1) := ⟨(E.row i).toNat, by omega⟩
      have hx : (x.val : ℤ) = E.row i := hxn
      exact ⟨x, (hwin x).1.mp ((hE x).1.mpr ⟨i, hx.symm⟩), hx⟩
  have hWy : ((Finset.univ.filter fun x : Fin (B + 1) =>
      Yw D.diagram ((a + x.val : ℕ) : ℤ) = 1).image fun x => (x.val : ℤ)) =
      Finset.univ.image E.col := by
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, hi⟩ := (hE x).2.mp ((hwin x).2.mpr hx)
      exact ⟨i, hi⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨h1, h2⟩ := hcb i
      have hxn : ((E.col i).toNat : ℤ) = E.col i := Int.toNat_of_nonneg h1
      let x : Fin (B + 1) := ⟨(E.col i).toNat, by omega⟩
      have hx : (x.val : ℤ) = E.col i := hxn
      exact ⟨x, (hwin x).2.mp ((hE x).2.mpr ⟨i, hx.symm⟩), hx⟩
  apply hweight
  rw [hWx, hWy, ← hbX, ← hbY, hw2, hcard]

/-- **The flag lists of the zero board of the mark.**  Rows `(X_W \ {s}) ∪ {t}`, columns `Y_W`. -/
theorem mixed_zero_board_sets {W : Diagram} (hW : IsConnectedSkew W) {w : ℕ}
    (hwW : span W = w) {s t : ℤ} (hs : Xw W s = 1) (hs1 : 1 ≤ s) (hsw : s ≤ w) (ht : Xw W t = 0)
    (ht0 : 0 ≤ t) (htw : t ≤ w)
    (Wx Wy : Finset ℤ)
    (hx : ∀ z : ℤ, z ∈ Wx ↔ (0 ≤ z ∧ z ≤ w ∧ z ≠ s ∧ (z = t ∨ Xw W z = 1)))
    (hy : ∀ z : ℤ, z ∈ Wy ↔ (0 ≤ z ∧ z ≤ w ∧ Yw W z = 1)) :
    Wx = insert t ((SkewRibbonPeriod.betaX W).erase s) ∧ Wy = SkewRibbonPeriod.betaY W := by
  classical
  have hsb : s ∈ SkewRibbonPeriod.betaX W :=
    (SkewRibbonPeriod.mem_betaX_iff_Xw hW s).mpr ⟨hs1, by rw [hwW]; exact hsw, hs⟩
  have hts : t ≠ s := fun h => by rw [h] at ht; omega
  refine ⟨?_, ?_⟩
  · ext z
    rw [hx, Finset.mem_insert, Finset.mem_erase, SkewRibbonPeriod.mem_betaX_iff_Xw hW, hwW]
    constructor
    · rintro ⟨h0, hw0, hzs, hzt | hzx⟩
      · exact Or.inl hzt
      · exact Or.inr ⟨hzs, by
          refine ⟨?_, hw0, hzx⟩
          by_contra hlt
          have : z = 0 := by omega
          rw [this, Xw_zero] at hzx
          omega⟩
    · rintro (hzt | ⟨hzs, h1, h2, h3⟩)
      · exact ⟨hzt ▸ ht0, hzt ▸ htw, hzt ▸ hts, Or.inl hzt⟩
      · exact ⟨by omega, h2, hzs, Or.inr h3⟩
  · ext z
    rw [hy, SkewRibbonPeriod.mem_betaY_iff_Yw hW, hwW]
    constructor
    · rintro ⟨h0, hw0, hzy⟩
      refine ⟨h0, ?_, hzy⟩
      by_contra hge
      have hzw : z = w := by omega
      have hz := Yw_span (P := W) (span_pos hW)
      rw [hzw, ← hwW] at hzy
      rw [hz] at hzy
      omega
    · rintro ⟨h0, h1, h2⟩
      exact ⟨h0, by omega, h2⟩

/-- **The weight and the rank of the zero board of the mark.** -/
theorem mixed_zero_board_weight {W : Diagram} (hW : IsConnectedSkew W) {w : ℕ}
    (hwW : span W = w) {s t : ℤ} (hs : Xw W s = 1) (hs1 : 1 ≤ s) (hsw : s ≤ w) (ht : Xw W t = 0) :
    mixedFlagWeight (insert t ((SkewRibbonPeriod.betaX W).erase s)) (SkewRibbonPeriod.betaY W) =
        (W.card : ℤ) - s + t ∧
      (insert t ((SkewRibbonPeriod.betaX W).erase s)).card = (SkewRibbonPeriod.betaY W).card := by
  classical
  have hsb : s ∈ SkewRibbonPeriod.betaX W :=
    (SkewRibbonPeriod.mem_betaX_iff_Xw hW s).mpr ⟨hs1, by rw [hwW]; exact hsw, hs⟩
  have htb : t ∉ SkewRibbonPeriod.betaX W := fun h => by
    have := ((SkewRibbonPeriod.mem_betaX_iff_Xw hW t).mp h).2.2
    omega
  have hw2 := mixedFlagWeight_betaXY hW
  refine ⟨?_, ?_⟩
  · unfold mixedFlagWeight at hw2 ⊢
    rw [Finset.sum_insert (fun h => htb (Finset.mem_of_mem_erase h)),
      Finset.sum_erase_eq_sub hsb]
    linarith
  · have cardX : (SkewRibbonPeriod.betaX W).card = (cellProfile W).1 + 1 := by
      unfold SkewRibbonPeriod.betaX
      rw [Finset.card_image_of_injective _ ((cellProfile W).2.xi_strictAnti.injective)]
      simp
    have cardY : (SkewRibbonPeriod.betaY W).card = (cellProfile W).1 + 1 := by
      unfold SkewRibbonPeriod.betaY
      rw [Finset.card_image_of_injective _ ((cellProfile W).2.zeta_strictAnti.injective)]
      simp
    rw [Finset.card_insert_of_notMem (fun h => htb (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hsb, cardX, cardY]
    have : 0 < (cellProfile W).1 + 1 := by omega
    omega

/-- **The forward source window at a non-live pin is regular at the root of the mark.** -/
theorem mixed_source_nonlive_forward_regular {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hbit : ordinarySourceLiveBit χ.D (j : ℤ) = false)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (hJ : j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1) :
    ∃ P : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) PhysicalCoframeField,
      P.map positiveRawEmbedding =
        (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).Q.submatrix
          (strideWindow hJ) (strideWindow hJ) ∧
      HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α P 0 := by
  classical
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hw0 : 0 < χ.ω.width := hχ.1.2.2.2.width_pos_of_nonempty hW
  obtain ⟨hspF, hFcut, -⟩ := ordinary_ribbon_source_grid_cuts hχ.1.2.2.2 hp2 hD hI
  have hMpos : 0 < span χ.D := by omega
  have hcapF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using hFcut.2 0 hMpos
  have hl : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (j * χ.ω.period.toNat) :=
    hFcut.1 j hj hjM.le
  have hr : HasPhysicalSquareCutBefore (χ.ω.compose χ.D)
      (j * χ.ω.period.toNat + (χ.ω.width + 1)) := by
    simpa only [Nat.add_assoc] using hFcut.2 j hjM
  have hp0 : 0 < χ.ω.period.toNat := by
    have h := hχ.1.2.2.2.2.2.1.2
    have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := hω.1.period_toNat_cast
    change (χ.ω.width : ℤ) < χ.ω.period at h
    rw [← hpZ] at h
    omega
  have hsource : t < s := hω.phases_lt (Or.inl hc) hph
  obtain ⟨hXs, hXt⟩ := mixed_c_mark_contacts hω hc hph
  have hspW : span χ.ω.W = χ.ω.width := rfl
  have hwle : ∀ x : Fin (χ.ω.width + 1), x.val ≤ χ.ω.width := fun x => Nat.lt_succ_iff.mp x.isLt
  have ht1 : t < χ.ω.width := hph.2.2.2.1
  have hx : ∀ z : ℤ, z ∈ ((Finset.univ.filter fun x : Fin (χ.ω.width + 1) =>
      Xw (χ.ω.compose χ.D) ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1).image
        fun x => (x.val : ℤ)) ↔
      (0 ≤ z ∧ z ≤ χ.ω.width ∧ z ≠ s ∧ (z = t ∨ Xw χ.ω.W z = 1)) := by
    intro z
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hflag := (mixed_c_source_pin_flags hχ hW hc hI hph hj hjM hbit (k := x.val)
        (hwle x)).1.mp hx
      exact ⟨by positivity, by exact_mod_cast hwle x, hflag.1, hflag.2⟩
    · rintro ⟨h0, h1, h2, h3⟩
      lift z to ℕ using h0
      refine ⟨⟨z, by omega⟩, ?_, rfl⟩
      exact (mixed_c_source_pin_flags hχ hW hc hI hph hj hjM hbit (k := z)
        (by exact_mod_cast h1)).1.mpr ⟨h2, h3⟩
  have hy : ∀ z : ℤ, z ∈ ((Finset.univ.filter fun x : Fin (χ.ω.width + 1) =>
      Yw (χ.ω.compose χ.D) ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1).image
        fun x => (x.val : ℤ)) ↔ (0 ≤ z ∧ z ≤ χ.ω.width ∧ Yw χ.ω.W z = 1) := by
    intro z
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by positivity, by exact_mod_cast hwle x,
        (mixed_c_source_pin_flags hχ hW hc hI hph hj hjM hbit (k := x.val) (hwle x)).2.mp hx⟩
    · rintro ⟨h0, h1, h2⟩
      lift z to ℕ using h0
      refine ⟨⟨z, by omega⟩, ?_, rfl⟩
      exact (mixed_c_source_pin_flags hχ hW hc hI hph hj hjM hbit (k := z)
        (by exact_mod_cast h1)).2.mpr h2
  obtain ⟨hWx, hWy⟩ := mixed_zero_board_sets hWc hspW hXs hph.1 hph.2.1 hXt hph.2.2.1
    (by omega) _ _ hx hy
  obtain ⟨hwt, -⟩ := mixed_zero_board_weight hWc hspW hXs hph.1 hph.2.1 hXt
  have hweight : mixedFlagWeight
      ((Finset.univ.filter fun x : Fin (χ.ω.width + 1) =>
        Xw (χ.ω.compose χ.D) ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1).image
          fun x => (x.val : ℤ))
      ((Finset.univ.filter fun x : Fin (χ.ω.width + 1) =>
        Yw (χ.ω.compose χ.D) ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1).image
          fun x => (x.val : ℤ)) ≠ (χ.ω.W.card : ℤ) := by
    rw [hWx, hWy, hwt]
    omega
  exact mixed_window_regular_of_weight (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) hw0
    (Nat.mul_pos hj hp0) (by omega) hJ hcapF hl hr (OneTailActualCap.ofCut _ χ.ω.width hcapF)
    hWc α hα hweight hF

/-- **The turned source window at a pin whose reflection is non-live is regular at the root of the
mark.** -/
theorem mixed_source_nonlive_turned_regular {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hbit' : ordinarySourceLiveBit χ.D ((span χ.D - j : ℕ) : ℤ) = false)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (hJ : j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1) :
    ∃ P : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) PhysicalCoframeField,
      P.map positiveRawEmbedding =
        (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).Q.submatrix
          (strideWindow hJ) (strideWindow hJ) ∧
      HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α P 0 := by
  classical
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hw0 : 0 < χ.ω.width := hχ.1.2.2.2.width_pos_of_nonempty hW
  obtain ⟨hspF, -, hFrcut⟩ := ordinary_ribbon_source_grid_cuts hχ.1.2.2.2 hp2 hD hI
  have hMpos : 0 < span χ.D := by omega
  have hcapFr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using hFrcut.2 0 hMpos
  have hl : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (j * χ.ω.period.toNat) :=
    hFrcut.1 j hj hjM.le
  have hr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D))
      (j * χ.ω.period.toNat + (χ.ω.width + 1)) := by
    simpa only [Nat.add_assoc] using hFrcut.2 j hjM
  have hp0 : 0 < χ.ω.period.toNat := by
    have h := hχ.1.2.2.2.2.2.1.2
    have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := hω.1.period_toNat_cast
    change (χ.ω.width : ℤ) < χ.ω.period at h
    rw [← hpZ] at h
    omega
  have hsource : t < s := hω.phases_lt (Or.inl hc) hph
  obtain ⟨hXs, hXt⟩ := mixed_c_mark_contacts hω hc hph
  have hspW : span χ.ω.W = χ.ω.width := rfl
  have hwle : ∀ x : Fin (χ.ω.width + 1), x.val ≤ χ.ω.width := fun x => Nat.lt_succ_iff.mp x.isLt
  have hjj : (span χ.D - j) + j = span χ.D := by omega
  have hrefl := fun (x : ℕ) (hx : x ≤ χ.ω.width) =>
    reflect_pin_words hF hspF (j := span χ.D - j) (j' := j) (x := x) hjj hx
  have hflag := fun (k : ℕ) (hk : k ≤ χ.ω.width) =>
    mixed_c_source_pin_flags hχ hW hc hI hph (j := span χ.D - j) (by omega) (by omega) hbit'
      (k := k) hk
  have hwk : ∀ x : Fin (χ.ω.width + 1), ((χ.ω.width - x.val : ℕ) : ℤ) =
      (χ.ω.width : ℤ) - x.val := fun x => Nat.cast_sub (hwle x)
  let Wxt : Finset ℤ := (Finset.univ.filter fun x : Fin (χ.ω.width + 1) =>
      Xw (rotate (χ.ω.compose χ.D)) ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1).image
        fun x => (x.val : ℤ)
  let Wyt : Finset ℤ := (Finset.univ.filter fun x : Fin (χ.ω.width + 1) =>
      Yw (rotate (χ.ω.compose χ.D)) ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1).image
        fun x => (x.val : ℤ)
  have hxt : ∀ z : ℤ, z ∈ Wxt ↔
      (0 ≤ z ∧ z ≤ χ.ω.width ∧ Yw χ.ω.W ((χ.ω.width : ℤ) - z) = 1) := by
    intro z
    simp only [Wxt, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h1 := (hrefl x.val (hwle x)).1
      rw [h1] at hx
      have h2 := (hflag (χ.ω.width - x.val) (Nat.sub_le _ _)).2.mp hx
      rw [hwk x] at h2
      exact ⟨by positivity, by exact_mod_cast hwle x, h2⟩
    · rintro ⟨h0, h1, h2⟩
      lift z to ℕ using h0
      refine ⟨⟨z, by omega⟩, ?_, rfl⟩
      have hzw : z ≤ χ.ω.width := by exact_mod_cast h1
      rw [(hrefl z hzw).1]
      refine (hflag (χ.ω.width - z) (Nat.sub_le _ _)).2.mpr ?_
      rw [show (((χ.ω.width - z : ℕ)) : ℤ) = (χ.ω.width : ℤ) - z by omega]
      exact h2
  have hyt : ∀ z : ℤ, z ∈ Wyt ↔
      (0 ≤ z ∧ z ≤ χ.ω.width ∧ (χ.ω.width : ℤ) - z ≠ s ∧
        ((χ.ω.width : ℤ) - z = t ∨ Xw χ.ω.W ((χ.ω.width : ℤ) - z) = 1)) := by
    intro z
    simp only [Wyt, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h1 := (hrefl x.val (hwle x)).2
      rw [h1] at hx
      have h2 := (hflag (χ.ω.width - x.val) (Nat.sub_le _ _)).1.mp hx
      rw [hwk x] at h2
      exact ⟨by positivity, by exact_mod_cast hwle x, h2.1, h2.2⟩
    · rintro ⟨h0, h1, h2, h3⟩
      lift z to ℕ using h0
      refine ⟨⟨z, by omega⟩, ?_, rfl⟩
      have hzw : z ≤ χ.ω.width := by exact_mod_cast h1
      rw [(hrefl z hzw).2]
      refine (hflag (χ.ω.width - z) (Nat.sub_le _ _)).1.mpr ?_
      rw [show (((χ.ω.width - z : ℕ)) : ℤ) = (χ.ω.width : ℤ) - z by omega]
      exact ⟨h2, h3⟩
  have hX0 : ∀ z : ℤ, z ∈ mixedReflectFlags (χ.ω.width : ℤ) Wyt ↔
      (0 ≤ z ∧ z ≤ χ.ω.width ∧ z ≠ s ∧ (z = t ∨ Xw χ.ω.W z = 1)) := by
    intro z
    rw [mem_mixedReflectFlags, hyt]
    simp only [sub_sub_cancel]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      exact ⟨by omega, by omega, h2, h3⟩
    · rintro ⟨h0, h1, h2, h3⟩
      exact ⟨by omega, by omega, h2, h3⟩
  have hY0 : ∀ z : ℤ, z ∈ mixedReflectFlags (χ.ω.width : ℤ) Wxt ↔
      (0 ≤ z ∧ z ≤ χ.ω.width ∧ Yw χ.ω.W z = 1) := by
    intro z
    rw [mem_mixedReflectFlags, hxt]
    simp only [sub_sub_cancel]
    constructor
    · rintro ⟨h0, h1, h2⟩
      exact ⟨by omega, by omega, h2⟩
    · rintro ⟨h0, h1, h2⟩
      exact ⟨by omega, by omega, h2⟩
  obtain ⟨hWx, hWy⟩ := mixed_zero_board_sets hWc hspW hXs hph.1 hph.2.1 hXt hph.2.2.1
    (by have ht1 : t < (χ.ω.width : ℤ) := hph.2.2.2.1; omega) _ _ hX0 hY0
  obtain ⟨hwt, hcd⟩ := mixed_zero_board_weight hWc hspW hXs hph.1 hph.2.1 hXt
  have hrr : ∀ S : Finset ℤ, mixedReflectFlags (χ.ω.width : ℤ)
      (mixedReflectFlags (χ.ω.width : ℤ) S) = S := by
    intro S
    ext z
    simp only [mem_mixedReflectFlags, sub_sub_cancel]
  have hweight : mixedFlagWeight Wxt Wyt ≠ (χ.ω.W.card : ℤ) := by
    have h := mixedFlagWeight_reflect (X := mixedReflectFlags (χ.ω.width : ℤ) Wyt)
      (Y := mixedReflectFlags (χ.ω.width : ℤ) Wxt) (by rw [hWx, hWy]; exact hcd)
      (χ.ω.width : ℤ)
    rw [hrr, hrr] at h
    rw [h, hWx, hWy, hwt]
    omega
  exact mixed_window_regular_of_weight (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) hw0
    (Nat.mul_pos hj hp0) (by omega) hJ hcapFr hl hr
    (OneTailActualCap.ofCut _ χ.ω.width hcapFr) hWc α hα hweight (isConnectedSkew_rotate hF)

end OneRegular

end SkewRestorationBash
