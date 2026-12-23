/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymZeroBoard
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWordsAssemble
import SkewRestorationBash.Exit.MateXYMinorFacts

/-!
# The wiring of the zero window against the live board

The square cut of the calibrated overlap, in the height of the beta board of the live window, and
the other bookkeeping that connects the board-level statement to the chart.
-/

open scoped Matrix

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)
open SkewRibbonPeriod (betaX betaY)
open SkewCofactorIndependence (BetaDiagram)

/-- The full row list of a connected diagram is its upper beta list. -/
theorem ordinaryFullRows_eq_betaX {Z : Diagram} (hZ : IsConnectedSkew Z) :
    ordinaryFullRows Z = betaX Z := by
  ext i
  simp only [SkewRibbonPeriod.betaX, SkewRibbonPeriod.mem_xi_iff_word hZ, ordinaryFullRows,
    Finset.mem_insert, SkewRibbonPeriod.Response.mem_flagI]

/-- The full column list of a connected diagram is its lower beta list. -/
theorem ordinaryFullCols_eq_betaY {Z : Diagram} (hZ : IsConnectedSkew Z) :
    ordinaryFullCols Z = betaY Z := by
  ext i
  simp only [SkewRibbonPeriod.betaY, SkewRibbonPeriod.mem_zeta_iff_word hZ, ordinaryFullCols,
    Finset.mem_insert, SkewRibbonPeriod.Response.mem_flagC]

/-- **The square cut of the calibrated overlap, in the height of a board realizing it.** -/
theorem cut_of_calibrated {Us : Diagram} {w m : ℕ} (Uf : BetaDiagram (m + 1))
    (hUf : Uf.Connected) (hUs : IsConnectedSkew Us) (hspan : span Us = w) {x y : ℕ}
    (hxw : x < w) (hyw : y < w) (hy1 : 1 ≤ y) (hxy : y < x) (hxX : (x : ℤ) ∈ betaX Us) (hyY : (y : ℤ) ∈ betaY Us)
    (hnon : ¬ OrdinaryZeroSpans Us (x : ℤ) (y : ℤ))
    (hbx : betaX (betaRealize Uf hUf) = betaX Us) (hby : betaY (betaRealize Uf hUf) = betaY Us) :
    ∃ k : ℕ, y ≤ k ∧ k < x ∧ heightU Uf k = 1 := by
  have hX : Xw Us (x : ℤ) = 1 :=
    (native_beta_words hUs (k := (x : ℤ)) (by positivity)
      (by rw [hspan]; exact_mod_cast hxw.le)).1.mp hxX
  have hY : Yw Us (y : ℤ) = 1 :=
    (native_beta_words hUs (k := (y : ℤ)) (by positivity)
      (by rw [hspan]; exact_mod_cast hyw.le)).2.mp hyY
  have hs : (x : ℤ) ∈ SkewRibbonPeriod.Response.flagI Us := by
    rw [SkewRibbonPeriod.Response.mem_flagI]
    refine ⟨by exact_mod_cast (by omega : 1 ≤ x), by rw [hspan]; exact_mod_cast hxw, ?_⟩
    rw [← Xw_of_mem (by exact_mod_cast (by omega : 1 ≤ x)) (by rw [hspan]; exact_mod_cast hxw)]
    exact hX
  have ht : (y : ℤ) ∈ SkewRibbonPeriod.Response.flagC Us := by
    rw [SkewRibbonPeriod.Response.mem_flagC]
    refine ⟨by exact_mod_cast hy1, by rw [hspan]; exact_mod_cast hyw, ?_⟩
    rw [← Yw_of_mem (by exact_mod_cast hy1) (by rw [hspan]; exact_mod_cast hyw)]
    exact hY
  obtain ⟨k, hk0, hkw, hyk, hkx, -, hz⟩ := ordinary_nonspanning_zero_cut hUs hs ht hnon
  refine ⟨k.toNat, by omega, by omega, ?_⟩
  have hkk : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk0
  rw [heightU_eq, ← betaX_betaRealize_eq_Xpos Uf hUf, ← betaY_betaRealize_eq_Ypos Uf hUf, hbx, hby,
    ← ordinaryFullRows_eq_betaX hUs, ← ordinaryFullCols_eq_betaY hUs, hkk]
  have hsm : (x : ℤ) ∈ ordinaryFullRows Us := Finset.mem_insert_of_mem hs
  have htm : (y : ℤ) ∈ ordinaryFullCols Us := Finset.mem_insert_of_mem ht
  have := height_erase_erase (ordinaryFullRows Us) (ordinaryFullCols Us) hsm htm k
  rw [hz, if_neg (by omega), if_pos (by omega)] at this
  linarith

theorem normalizedInverse_inj {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (G : (Matrix ι ι K)ˣ) {X Y : Matrix ι ι K}
    (h : normalizedInverse G X = normalizedInverse G Y) : X = Y := by
  have := (normalizedInverse_lin G X Y Y 0).mp (by rw [zero_smul, add_zero]; exact h)
  simpa using this

/-- The row positions of the minor board are those of the live board without the deleted slot. -/
theorem mem_range_rowsWithout_iff {ι s : Type*} [DecidableEq s] (r : s ↪ ι) (t : s) (x : ι) :
    x ∈ Set.range (rowsWithout r t) ↔ x ∈ Set.range r ∧ x ≠ r t := by
  constructor
  · rintro ⟨⟨i, hi⟩, rfl⟩
    exact ⟨⟨i, rfl⟩, fun h => hi (r.injective h)⟩
  · rintro ⟨⟨i, rfl⟩, h⟩
    exact ⟨⟨i, fun e => h (by rw [e])⟩, rfl⟩

theorem mem_range_colsWithout_iff {ι s : Type*} [DecidableEq s] (c : s ↪ ι) (b : s) (x : ι) :
    x ∈ Set.range (colsWithout c b) ↔ x ∈ Set.range c ∧ x ≠ c b := by
  constructor
  · rintro ⟨⟨i, hi⟩, rfl⟩
    exact ⟨⟨i, rfl⟩, fun h => hi (c.injective h)⟩
  · rintro ⟨⟨i, rfl⟩, h⟩
    exact ⟨⟨i, fun e => h (by rw [e])⟩, rfl⟩

/-- Bit bookkeeping: the zero word is the live word with the slot deleted. -/
theorem zero_word_aux (a l u : ℤ) (c x : ℕ) (hbA : a = 0 ∨ a = 1) (hbL : l = 0 ∨ l = 1)
    (hi : a = 1 ↔ (l = 1 ∧ c ≠ x)) (hx : c = x → l = 1) (hl : l = u) :
    a = u - (if (c : ℤ) = (x : ℤ) then 1 else 0) := by
  subst hl
  by_cases hcx : c = x
  · have : (c : ℤ) = x := by exact_mod_cast hcx
    rw [if_pos this]
    have hl1 := hx hcx
    rcases hbA with h | h
    · rw [h, hl1]; norm_num
    · exact absurd hcx ((hi.mp h).2)
  · have : ¬ (c : ℤ) = x := by exact_mod_cast hcx
    rw [if_neg this]
    rcases hbA with h | h
    · rcases hbL with h2 | h2
      · simp [h, h2]
      · exact absurd (hi.mpr ⟨h2, hcx⟩) (by rw [h]; omega)
    · have := (hi.mp h).1; simp [h, this]

/-- The data of an `(a, cpos)` minor of the live board of a window: the board, the three slots, the
nonvanishing, the band equality, the e₀-line and the corner vanishing. -/
def XYMinorShape (H : Diagram) (N p w j a cpos : ℕ)
    (hfit : j * p + (w + 1) ≤ N + 1) (hTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ)) : Prop :=
  ∃ (hg : wholeCreationCoefficients (cellProfile H).2 hTop 0 = 1)
    (S : Finset (Fin (cellProfile H).1))
    (r c : ↥S ↪ Fin (w + 1)) (V : Matrix ↥S ↥S CohField) (t bot₀ bot : ↥S),
    (r t).val = a ∧ (c bot₀).val = 0 ∧ (c bot).val = cpos ∧ V bot₀ t ≠ 0 ∧ V bot t ≠ 0 ∧
    (physicalRawMatrix (w + 1)).submatrix r c * V = 1 ∧
    V * (physicalRawMatrix (w + 1)).submatrix r c = 1 ∧
    (emptyRibbonPhysicalQ H hTop).submatrix (strideWindow hfit) (strideWindow hfit) =
      normalizedInverse (toeplitzGaugeUnit (w + 1) hg) (embeddedNegativeInverse r c V) ∧
    normalizedInverse (toeplitzGaugeUnit (w + 1) hg)
        (embeddedNegativeInverse (rowsWithout r t) (colsWithout c bot) (minorInverse V t bot)) -
      normalizedInverse (toeplitzGaugeUnit (w + 1) hg) (embeddedNegativeInverse r c V) =
    Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
      ((V bot₀ t / V bot t) • Matrix.vecMul (fun b => ∑ i, if r i = b then V bot i else 0)
        (Shields.toeplitzLower (fun n => wholeCreationCoefficients (cellProfile H).2 hTop n)
          (w + 1))) ∧
    (∀ (top : {i // i ≠ t}) (bt : {i // i ≠ bot}),
      (rowsWithout r t) top = Fin.last w → (colsWithout c bot) bt = 0 →
        minorInverse V t bot bt top = 0)

set_option maxHeartbeats 1600000 in
/-- **The words of the zero pin.** -/
theorem zero_pin_words {χ : Chart} {s : ℤ} {N : ℕ} {H : Diagram}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s 0)
    (hshort : s < χ.ω.widthZ)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (r : Fin (χ.ω.width + 1) → Polynomial (markedCapLowerField χ.ω.width))
    (hr : noTailTopEval χ.ω.width (r (Fin.last χ.ω.width)) = 1)
    (ZF : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
    (hF : IsConnectedSkew (χ.ω.compose χ.D))
    (hdec : OrdinarySourceBandDecomposition hF hNF (span χ.D) χ.ω.period.toNat χ.ω.width
      (poleTensor α r) ZF (sourceBits χ.D))
    (Zm : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
    (hsum : ZeroBitPairSum ZF Zm)
    (hKB : ∀ σ k, 0 < k → k < span χ.D →
      readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width σ k = true →
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k =
        Zm σ - poleTensor α r)
    (U : Diagram) (x y : ℤ) (hU : IsConnectedSkew U) (hUw : span U = χ.ω.width)
    (hcal : OrdinaryCapCalibratedWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y)
    {kt : ℕ} (hkt : 0 < kt) (hktM : kt < span χ.D)
    (hb0 : readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width false kt =
      false)
    (hb1 : readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width true kt =
      true) (c : ℕ) (hc : c ≤ χ.ω.width) :
    Xw H ((kt * χ.ω.period.toNat + c : ℕ) : ℤ) = Xw U (c : ℤ) - (if (c : ℤ) = x then 1 else 0) ∧
    Yw H ((kt * χ.ω.period.toNat + c : ℕ) : ℤ) = Yw U (c : ℤ) - (if (c : ℤ) = y then 1 else 0) := by
  have hωL : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hωL.nonemptyMark.2.1
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hEq
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by rw [← hNF]; exact hSF
  have hSrc : SourceCornerBitsAreLive (χ.ω.compose χ.D) χ.D hF hNF χ.ω.period.toNat
      χ.ω.width (span χ.D) :=
    sourceCornerBitsAreLive_of_lower hχ hW hHH hI hph hF hNF hN cF cFr
  have hm := (ordinary_cornerBits_match hF hH hEq hNF hNH hN hw0 hpw cF cFr cH cHr).congr_source
    (fun σ k hk hkM => hSrc σ k hk hkM)
  have hreflM := cornerBits_reflect_of_cornerReflection
    (ordinaryCornerReflection_of_grid hH hNH hN hw0 hpw cH cHr)
  have hAs' : sourceBits χ.D false j ≠ sourceBits χ.D true j := by
    simpa [sourceBits] using hAs
  have hneM : readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width false j ≠
      readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width true j := by
    rcases hm j hj hjM with h | h
    · rw [h, h]; exact hAs'
    · rw [h, h]; simpa using hAs'.symm
  obtain ⟨⟨kf, hkf, hkfM, hbf, hbf'⟩, -⟩ := single_live_pins hreflM hj hjM hneM
  have hcapH : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa using cH.2 0 (by omega)
  have hcapHr : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa using cHr.2 0 (by omega)
  have hcorner : ∀ σ k, readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat
      χ.ω.width σ k = true ↔
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k 0
        (Fin.last χ.ω.width) ≠ 0 := by
    intro σ k
    unfold readingCornerBits cornerBit
    simp
  have hcornerF : ∀ σ k, readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat
      χ.ω.width σ k = false ↔
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k 0
        (Fin.last χ.ω.width) = 0 := by
    intro σ k
    unfold readingCornerBits cornerBit
    simp
  -- the calibrated overlap
  obtain ⟨A, B, Us, hUsc, hUsw, a, b, hOmA, hOmB, hsch, hxs, hx0, hxw', hy0, hyw', hnon, hfirst, hlast⟩ :=
    ordinary_one_tail_calibrated_original_caps hχ hW hHH hI hH hEq hph hshort hj hjM hAs
  obtain ⟨hUU, hxa, hyb⟩ := calibration_unique hcal hfirst hlast
  -- the live pin
  obtain ⟨hforward, -⟩ := mate_single_live_words hχ hW hHH hI hH hEq hph hshort hNF hNH hj hjM hAs
    α hα hcapH hcapHr hkf hkfM
  obtain ⟨m, Uf, hUf, hfl, hconn, hspanU, hschur, hwordsf⟩ :=
    hforward ⟨(hcorner false kf).mp hbf, (hcornerF true kf).mp hbf'⟩
  have hf := hfl false
  have ht := hfl true
  simp only [Bool.false_eq_true, ite_false, ite_true] at hf ht
  have hUfs : SkewCoframeRigidity.Coframe.span Uf = χ.ω.width :=
    (betaRealize_span Uf hUf).symm.trans hspanU
  -- the omitted rows of the live board and of the calibration agree
  obtain ⟨sf, hsf, -, hrowsE⟩ := hf.2
  obtain ⟨-, hsfw⟩ := bounds_of_mem_insert_rowSet Uf (by rw [hUfs]; exact hsf)
  rw [hUfs] at hsfw
  have hWm := betaRealize_connected Uf hUf
  have hOmf := omitsRow_of_cap_flags Uf hUf hUfs (OneTailActualCap.ofCut H χ.ω.width hcapH)
    hrowsE hf.1 hsf hsfw hspanU
  obtain ⟨hbx, hby, hasf⟩ := beta_eq_of_omits hUsc hWm hUsw hspanU
    (hsch.symm.trans hschur.symm) A (OneTailActualCap.ofCut H χ.ω.width hcapH) a ⟨sf, by omega⟩
    hOmA hOmf
  have hxsf : x = (sf : ℤ) := by rw [hxa, hasf]
  -- the memberships and the cut
  have hd : (0 : ℤ) < (span χ.D * χ.ω.period.toNat : ℕ) := by
    have := Nat.mul_pos (show 0 < span χ.D by omega) (show 0 < χ.ω.period.toNat by omega)
    exact_mod_cast this
  have hsize : (span H : ℤ) = ((span χ.D * χ.ω.period.toNat : ℕ) : ℤ) + χ.ω.width := by
    rw [hNH]; exact_mod_cast hN
  obtain ⟨-, -, -, -, hxX, hyY, -, -⟩ := ordinary_one_tail_end_words_of_calibrated_caps hH hUsc hNH hw0
    hUsw hd hsize hcapH hcapHr A B (OneTailClosedFlags.ofSpan Us hUsc hUsw)
    (OneTailClosedFlags.ofSpan (rotate Us) (isConnectedSkew_rotate hUsc) (span_rotate.trans hUsw))
    a b hOmA hOmB
  have hxs0 : (1 : ℤ) ≤ s := hph.1
  have hxy' : y < x := by omega
  lift x to ℕ using (by omega)
  lift y to ℕ using (by omega)
  have hxX' : (x : ℤ) ∈ betaX Us := by rw [hxa]; exact hxX
  have hyY' : (y : ℤ) ∈ betaY Us := by rw [hyb]; exact hyY
  have hnon' : ¬ OrdinaryZeroSpans Us (x : ℤ) (y : ℤ) := by rw [hxa, hyb]; exact hnon
  have hxwle : x ≤ χ.ω.width := by have := hxw'; omega
  have hywN : y < χ.ω.width := by omega
  have hxyN : y < x := by exact_mod_cast hxy'
  have hcutEx : x < χ.ω.width → 1 ≤ y → ∃ k : ℕ, y ≤ k ∧ k < x ∧ heightU Uf k = 1 :=
    fun h1 h2 => cut_of_calibrated Uf hUf hUsc hUsw h1 hywN h2 hxyN hxX' hyY' hnon' hbx.symm hby.symm
  have hw : (χ.ω.width : ℤ) = Uf.row 0 - Uf.col (Fin.last m) := by
    have hnn : 0 ≤ Uf.row 0 - Uf.col (Fin.last m) := by
      have := Uf.row_nonempty 0
      have := SkewCoframeRigidity.Coframe.col_last_le Uf 0
      omega
    rw [← hUfs]
    change ((Uf.row 0 - Uf.col (Fin.last m)).toNat : ℤ) = _
    exact Int.toNat_of_nonneg hnn
  have hTopH : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hH).symm.trans (by exact_mod_cast hNH)
  -- the forward live board with its minor
  have hpos : 0 < χ.ω.period.toNat := by omega
  have hfitf : kf * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show kf + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this; omega
  have hlf : HasPhysicalSquareCutBefore H (kf * χ.ω.period.toNat) := cH.1 kf hkf hkfM.le
  have hrf : HasPhysicalSquareCutBefore H (kf * χ.ω.period.toNat + (χ.ω.width + 1)) := by
    rw [← Nat.add_assoc]; exact cH.2 kf hkfM
  obtain ⟨hsf1, -⟩ := bounds_of_mem_insert_rowSet Uf (by rw [hUfs]; exact hsf)
  have hyYpos : (y : ℤ) ∈ Ypos Uf := by
    rw [← betaY_betaRealize_eq_Ypos Uf hUf, ← hby]; exact hyY'
  have hxsf' : x = sf := by exact_mod_cast hxsf
  have hfwdE : XYMinorShape H N χ.ω.period.toNat χ.ω.width kf sf y
      hfitf hTopH := by
    by_cases hxe : x = χ.ω.width
    · exact mate_xy_minor_facts_top hH hNH hUf hUfs hkf hpos hfitf hlf hrf hcapH hwordsf
        (OneTailActualCap.ofCut H χ.ω.width hcapH) hrowsE hf.1 hsf hsf1 (by omega) (by omega) hw
        y hyYpos
    · by_cases hy0' : y = 0
      · exact mate_xy_minor_facts_col0 hH hNH hUf hUfs hkf hpos hfitf hlf hrf hcapH hwordsf
          (OneTailActualCap.ofCut H χ.ω.width hcapH) hrowsE hf.1 hsf hsf1 hsfw (by omega) y hy0'
      · obtain ⟨k, hyk, hkx, hk⟩ := hcutEx (by omega) (by omega)
        exact mate_xy_minor_facts hH hNH hUf hUfs hkf hpos hfitf hlf hrf hcapH hwordsf
          (OneTailActualCap.ofCut H χ.ω.width hcapH) hrowsE hf.1 hsf hsf1 hsfw (by omega)
          y k hyYpos hyk (by omega) (by omega) hk
  obtain ⟨hg, S, rr, cc, V, tt, bot₀, bot, htv, hb0v, hbotv, hne0, hnebot, iAB, iBA, hQ, hfline,
    hzcorner⟩ := hfwdE
  -- the turned live pin and the turned board
  have hkf'pos : 0 < span χ.D - kf := by omega
  have hkf'M : span χ.D - kf < span χ.D := by omega
  have hbT : readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width true
      (span χ.D - kf) = true := by
    rw [hreflM (span χ.D - kf) hkf'pos hkf'M, show span χ.D - (span χ.D - kf) = kf by omega]
    exact hbf
  have hbF : readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width false
      (span χ.D - kf) = false := by
    rw [← hreflM kf hkf hkfM]; exact hbf'
  obtain ⟨-, hturned⟩ := mate_single_live_words hχ hW hHH hI hH hEq hph hshort hNF hNH hj hjM hAs
    α hα hcapH hcapHr hkf'pos hkf'M
  obtain ⟨mt, Ut, hUt, hflt, hconnt, hspant, hschurt, hwordsT⟩ :=
    hturned ⟨(hcornerF false _).mp hbF, (hcorner true _).mp hbT⟩
  have hft := hflt false
  have htt := hflt true
  simp only [Bool.false_eq_true, ite_false, ite_true] at hft htt
  have hUts : SkewCoframeRigidity.Coframe.span Ut = χ.ω.width :=
    (betaRealize_span Ut hUt).symm.trans hspant
  have hUr := hUf.rotation
  have hUfrs : SkewCoframeRigidity.Coframe.span Uf.rotation = χ.ω.width :=
    (SkewCoframeRigidity.Coframe.span_rotation Uf).trans hUfs
  have hWmr := betaRealize_connected Uf.rotation hUf.rotation
  have hspanr : span (betaRealize Uf.rotation hUf.rotation) = χ.ω.width :=
    betaRealize_span_eq _ _ hUfrs
  -- the turned cap relative to `Uf.rotation` and to `Ut`
  obtain ⟨st, hst, -, hrowsT⟩ := ht.2
  obtain ⟨-, hstw⟩ := bounds_of_mem_insert_rowSet Uf.rotation (by rw [hUfrs]; exact hst)
  rw [hUfrs] at hstw
  have hOmT := omitsRow_of_cap_flags Uf.rotation hUf.rotation hUfrs
    (OneTailActualCap.ofCut (rotate H) χ.ω.width hcapHr) hrowsT ht.1 hst hstw hspanr
  obtain ⟨st2, hst2, -, hrowsT2⟩ := htt.2
  obtain ⟨-, hst2w⟩ := bounds_of_mem_insert_rowSet Ut (by rw [hUts]; exact hst2)
  rw [hUts] at hst2w
  have hOmT2 := omitsRow_of_cap_flags Ut hUt hUts
    (OneTailActualCap.ofCut (rotate H) χ.ω.width hcapHr) hrowsT2 htt.1 hst2 hst2w hspant
  have hschT : cellSchur (betaRealize Ut hUt) = cellSchur (betaRealize Uf.rotation hUf.rotation) :=
    hschurt.trans ((betaRealize_rotation_schur Uf hUf).trans hschur).symm
  obtain ⟨hbxT, hbyT, -⟩ := beta_eq_of_omits (betaRealize_connected Ut hUt) hWmr hspant hspanr
    hschT (OneTailActualCap.ofCut (rotate H) χ.ω.width hcapHr)
    (OneTailActualCap.ofCut (rotate H) χ.ω.width hcapHr) ⟨st2, by omega⟩ ⟨st, by omega⟩ hOmT2 hOmT
  have hwT := words_eq_of_beta_eq (betaRealize_connected Ut hUt) hWmr hspant hspanr hbxT hbyT
  have hwordsTf : ∀ c : ℕ, c ≤ χ.ω.width →
      Xw (rotate H) ((((span χ.D - kf) * χ.ω.period.toNat + c : ℕ)) : ℤ) =
        Xw (betaRealize Uf.rotation hUf.rotation) (c : ℤ) ∧
      Yw (rotate H) ((((span χ.D - kf) * χ.ω.period.toNat + c : ℕ)) : ℤ) =
        Yw (betaRealize Uf.rotation hUf.rotation) (c : ℤ) := by
    intro c hc
    obtain ⟨e1, e2⟩ := hwordsT c hc
    obtain ⟨u1, u2⟩ := hwT (c : ℤ) (by positivity) (by exact_mod_cast hc)
    exact ⟨e1.trans u1, e2.trans u2⟩
  have hschB : cellSchur (rotate Us) =
      cellSchur (betaRealize Uf.rotation hUf.rotation) :=
    (cellSchur_rotate Us).trans (hsch.symm.trans
      ((betaRealize_rotation_schur Uf hUf).trans hschur).symm)
  obtain ⟨-, -, hbst⟩ := beta_eq_of_omits (isConnectedSkew_rotate hUsc) hWmr
    (span_rotate.trans hUsw) hspanr hschB B (OneTailActualCap.ofCut (rotate H) χ.ω.width hcapHr)
    b ⟨st, by omega⟩ hOmB hOmT
  have hbv : b.val = st := by rw [hbst]
  have hab : st = χ.ω.width - y := by omega
  have hxXpos : (x : ℤ) ∈ Xpos Uf := (Xpos_mem_iff Uf x).mpr (by rw [hUfs, hxsf']; exact hsf)
  have hfitT : (span χ.D - kf) * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show span χ.D - kf + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this; omega
  have hlT : HasPhysicalSquareCutBefore (rotate H) ((span χ.D - kf) * χ.ω.period.toNat) :=
    cHr.1 _ hkf'pos hkf'M.le
  have hrT : HasPhysicalSquareCutBefore (rotate H)
      ((span χ.D - kf) * χ.ω.period.toNat + (χ.ω.width + 1)) := by
    rw [← Nat.add_assoc]; exact cHr.2 _ hkf'M
  obtain ⟨hst1, -⟩ := bounds_of_mem_insert_rowSet Uf.rotation (by rw [hUfrs]; exact hst)
  have hspanrH : span (rotate H) = N + 1 := by rw [span_rotate]; exact hNH
  have hTopR : (cellProfile (rotate H)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero (isConnectedSkew_rotate hH)).symm.trans
      (by exact_mod_cast hspanrH)
  have hturnE : XYMinorShape (rotate H) N χ.ω.period.toNat χ.ω.width (span χ.D - kf) st
      (χ.ω.width - x) hfitT
      hTopR := by
    by_cases hy0' : y = 0
    · exact mate_xy_minor_facts_turned_top (isConnectedSkew_rotate hH)
        (by rw [span_rotate]; exact hNH) hUr hUfrs hkf'pos hpos hfitT hlT hrT hcapHr hwordsTf
        (OneTailActualCap.ofCut (rotate H) χ.ω.width hcapHr) hrowsT ht.1 hst hst1 hstw (by omega)
        hw x y hxXpos hxwle hab hy0'
    · by_cases hxe : x = χ.ω.width
      · exact mate_xy_minor_facts_turned_col0 (isConnectedSkew_rotate hH)
          (by rw [span_rotate]; exact hNH) hUr hUfrs hkf'pos hpos hfitT hlT hrT hcapHr hwordsTf
          (OneTailActualCap.ofCut (rotate H) χ.ω.width hcapHr) hrowsT ht.1 hst hst1 hstw (by omega)
          hw x y hxXpos hxwle hab hxe
      · obtain ⟨k, hyk, hkx, hk⟩ := hcutEx (by omega) (by omega)
        exact mate_xy_minor_facts_turned (isConnectedSkew_rotate hH)
          (by rw [span_rotate]; exact hNH) hUr hUfrs hkf'pos hpos hfitT hlT hrT hcapHr hwordsTf
          (OneTailActualCap.ofCut (rotate H) χ.ω.width hcapHr) hrowsT ht.1 hst hst1 hstw
          (by omega) hw x y k hxXpos hxwle hab (by omega) hyk hkx hk
  obtain ⟨hgT, ST, rT, cT, VT, tT, bot₀T, botT, htvT, hb0vT, hbotvT, hne0T, hneT, iABT, iBAT, hQT,
    hlineT, hzT⟩ := hturnE
  -- the duality of the live pin identifies the turned embedded inverse
  obtain ⟨hgd, hgd', E, hEf, hEt⟩ := source_pin_duality hH hNH hN hpw cH cHr hkf hkfM
  have eF : ∀ jj (hb : jj * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1),
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width jj =
        (emptyRibbonPhysicalQ H hTopH).submatrix (strideWindow hb) (strideWindow hb) :=
    fun jj hb => dite_eq_left hb
  have eT : ∀ jj (hb : jj * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1),
      oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width jj =
        (emptyRibbonPhysicalQ (rotate H) hTopR).submatrix (strideWindow hb) (strideWindow hb) :=
    fun jj hb => dite_eq_left hb
  set P := embeddedNegativeInverse rr cc V with hPdef
  have hEP : E = P := by
    apply normalizedInverse_inj (toeplitzGaugeUnit (χ.ω.width + 1) hgd)
    rw [← hEf, eF kf hfitf, hQ]
  have hEmbT : embeddedNegativeInverse rT cT VT = wturn P := by
    apply normalizedInverse_inj (toeplitzGaugeUnit (χ.ω.width + 1) hgd')
    rw [← hEP, ← hEt, eT (span χ.D - kf) hfitT, hQT]
  -- the turned gap, as the minor of the half-turn of the live embedded inverse
  have hmT := embedded_minor_eq_xyMinor rT cT VT tT botT hneT
  have hpos1 : cT botT = (rr tt).rev := by
    apply Fin.ext
    rw [hbotvT, Fin.val_rev, htv]
    omega
  have hpos2 : rT tT = (cc bot).rev := by
    apply Fin.ext
    rw [htvT, Fin.val_rev, hbotv]
    omega
  rw [hmT, hEmbT, hpos1, hpos2] at hlineT
  -- the minor laws
  have hmin := minorOf_mul_minorInverse ((physicalRawMatrix (χ.ω.width + 1)).submatrix rr cc) V
    iAB iBA tt bot hnebot
  -- the actual zero window
  have hfitK : kt * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show kt + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this; omega
  have hlK : HasPhysicalSquareCutBefore H (kt * χ.ω.period.toNat) := cH.1 kt hkt hktM.le
  have hrK : HasPhysicalSquareCutBefore H (kt * χ.ω.period.toNat + (χ.ω.width + 1)) := by
    rw [← Nat.add_assoc]; exact cH.2 kt hktM
  obtain ⟨hgD, SD, rD, cD, VD, hAVD, hVAD, hrRD, hcCD, hQD, -, -⟩ :=
    link_window_data' H hTopH hfitK hlK hrK
  have hP0 := (zm_pencil_at_pin hχ hW hHH hI hH hEq hph hNF hNH α r ZF Zm hF hdec hsum hKB hkt
    hktM).1 hb0 hb1
  have hχne : noTailTopEval χ.ω.width (Polynomial.X - Polynomial.C α) ≠ 0 := by
    have hinj : Function.Injective (noTailTopEval χ.ω.width) :=
      positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective (by omega))
    exact (map_ne_zero_iff _ hinj).mpr (Polynomial.X_sub_C_ne_zero α)
  have cFp : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) χ.ω.period.toNat := by
    simpa using cF.1 1 one_pos (by omega)
  have cFrp : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) χ.ω.period.toNat := by
    simpa using cFr.1 1 one_pos (by omega)
  have cHp : HasPhysicalSquareCutBefore H χ.ω.period.toNat := by
    simpa using cH.1 1 one_pos (by omega)
  have cHrp : HasPhysicalSquareCutBefore (rotate H) χ.ω.period.toNat := by
    simpa using cHr.1 1 one_pos (by omega)
  have hS2 := creation_product_eq (F := χ.ω.compose χ.D) (H := H) hωL.1 (by
      have h := hχ.1.two_le_period
      have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := hχ.1.2.2.2.period_toNat_cast
      rw [← hpZ]; exact_mod_cast h) hχ.1.1 (by omega) hF hH rfl hEq.symm hNF hNH hpw
    (by have := Nat.le_mul_of_pos_left χ.ω.period.toNat (show 0 < span χ.D by omega); omega)
    cFp cFrp cHp cHrp
  have hρ := source_rho_eq hχ hW hHH hI hph hF hNF hSrc hj hjM hAs α r hr ZF hdec
  set a₀ := wholeCreationCoefficients (cellProfile H).2 (oneTailOriginalRead H hH hNH false).top
    with ha₀
  set a₁ := wholeCreationCoefficients (cellProfile (rotate H)).2
    (oneTailOriginalRead H hH hNH true).top with ha₁
  have hρ' : ∀ k : Fin (χ.ω.width + 1), noTailTopEval χ.ω.width (r k) =
      Shields.convCoeff a₀ a₁ (χ.ω.width - k.val) := fun k =>
    (hρ k).trans (hS2 _ (Nat.sub_le _ _))
  have hD : normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hg)
        (embeddedNegativeInverse rD cD VD) -
      normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hg)
        (embeddedNegativeInverse rr cc V) =
      Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField))
        (fun k => (noTailTopEval χ.ω.width (Polynomial.X - Polynomial.C α))⁻¹ *
          Shields.convCoeff a₀ a₁ (χ.ω.width - k.val)) := by
    have e1 : normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hg)
        (embeddedNegativeInverse rD cD VD) = Zm false := by
      rw [← hQD, ← eF kt hfitK, hP0]
    have e2 : normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hg)
        (embeddedNegativeInverse rr cc V) = Zm false - poleTensor α r := by
      rw [← hQ, ← eF kf hfitf]; exact hKB false kf hkf hkfM hbf
    rw [e1, e2, sub_sub_cancel]
    ext i j
    simp only [poleTensor, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, hρ' j]
    ring
  have hz1 := (minorOf_mul_minorInverse ((physicalRawMatrix (χ.ω.width + 1)).submatrix rr cc) V
    iAB iBA tt bot hnebot).1
  have hz2 := (minorOf_mul_minorInverse ((physicalRawMatrix (χ.ω.width + 1)).submatrix rr cc) V
    iAB iBA tt bot hnebot).2
  obtain ⟨hrng, hcng⟩ := zero_window_flags (physicalRawMatrix (χ.ω.width + 1)) hg hgT rr cc V iAB
    iBA tt bot hnebot hz1 hz2 rD cD VD hAVD hVAD _ _ hfline hlineT
    (noTailTopEval χ.ω.width (Polynomial.X - Polynomial.C α))⁻¹ (inv_ne_zero hχne) hD
  -- the live board of the pin, with its own flag data
  obtain ⟨hgL, SL, rL, cL, VL, hAVL, hVAL, hrRL, hcCL, hQL, -, -⟩ :=
    link_window_data' H hTopH hfitf hlf hrf
  have hembL : embeddedNegativeInverse rL cL VL = P := by
    apply normalizedInverse_inj (toeplitzGaugeUnit (χ.ω.width + 1) hg)
    rw [← hQ, ← hQL]
  obtain ⟨hrL, hcL⟩ := ranges_eq_of_embedded_eq (physicalRawMatrix (χ.ω.width + 1)) rL cL VL hAVL
    hVAL rr cc V iAB iBA hembL
  -- the live words are those of the calibrated overlap
  have hlive := live_pin_words_eq (p := χ.ω.period.toNat) (k := kf) Uf hUf hUsc hUsw hsch hcapH
    hUfs hschur hf.1 hf.2 hwordsf A a hOmA
  -- from flags to words
  have hp0 : 0 < χ.ω.period.toNat := hpos
  have hktp : 1 ≤ kt * χ.ω.period.toNat := Nat.mul_pos hkt hp0
  have hkfp : 1 ≤ kf * χ.ω.period.toNat := Nat.mul_pos hkf hp0
  have hspanH : (span H : ℤ) = ((N + 1 : ℕ) : ℤ) := by exact_mod_cast hNH
  let xc : Fin (N + 1) := ⟨kt * χ.ω.period.toNat + c, by omega⟩
  let xf : Fin (N + 1) := ⟨kf * χ.ω.period.toNat + c, by omega⟩
  let xw : Fin (χ.ω.width + 1) := ⟨c, by omega⟩
  have hXD : Xw H ((kt * χ.ω.period.toNat + c : ℕ) : ℤ) = 1 ↔ xw ∈ Set.range rD := by
    rw [hrRD xw]
    exact (proper_row_mem_iff_Xw H hH hTopH (p := kt * χ.ω.period.toNat + c) (by omega)
      (by omega) (by omega)).symm
  have hYD : Yw H ((kt * χ.ω.period.toNat + c : ℕ) : ℤ) = 1 ↔ xw ∈ Set.range cD := by
    rw [hcCD xw]
    exact (proper_col_mem_iff_Yw H hH hTopH (p := kt * χ.ω.period.toNat + c) (by omega)
      (by omega) (by omega)).symm
  have hXL : Xw H ((kf * χ.ω.period.toNat + c : ℕ) : ℤ) = 1 ↔ xw ∈ Set.range rL := by
    rw [hrRL xw]
    exact (proper_row_mem_iff_Xw H hH hTopH (p := kf * χ.ω.period.toNat + c) (by omega)
      (by omega) (by omega)).symm
  have hYL : Yw H ((kf * χ.ω.period.toNat + c : ℕ) : ℤ) = 1 ↔ xw ∈ Set.range cL := by
    rw [hcCL xw]
    exact (proper_col_mem_iff_Yw H hH hTopH (p := kf * χ.ω.period.toNat + c) (by omega)
      (by omega) (by omega)).symm
  have hXiff : Xw H ((kt * χ.ω.period.toNat + c : ℕ) : ℤ) = 1 ↔
      (Xw H ((kf * χ.ω.period.toNat + c : ℕ) : ℤ) = 1 ∧ c ≠ x) := by
    rw [hXD, hrng, mem_range_rowsWithout_iff, hXL, hrL]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun hcx => h2 (Fin.ext (by
        show c = (rr tt).val
        rw [htv]; omega))⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun h => h2 (by
        have := congrArg Fin.val h
        change c = (rr tt).val at this
        rw [htv] at this; omega)⟩
  have hYiff : Yw H ((kt * χ.ω.period.toNat + c : ℕ) : ℤ) = 1 ↔
      (Yw H ((kf * χ.ω.period.toNat + c : ℕ) : ℤ) = 1 ∧ c ≠ y) := by
    rw [hYD, hcng, mem_range_colsWithout_iff, hYL, hcL]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun hcx => h2 (Fin.ext (by
        show c = (cc bot).val
        rw [hbotv]; omega))⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun h => h2 (by
        have := congrArg Fin.val h
        change c = (cc bot).val at this
        rw [hbotv] at this; omega)⟩
  obtain ⟨hlX, hlY⟩ := hlive c hc
  obtain ⟨uX, uY⟩ := hUU (c : ℤ) (by positivity) (by exact_mod_cast hc)
  have LX : Xw H ((kf * χ.ω.period.toNat + c : ℕ) : ℤ) = Xw U (c : ℤ) := hlX.trans uX.symm
  have LY : Yw H ((kf * χ.ω.period.toNat + c : ℕ) : ℤ) = Yw U (c : ℤ) := hlY.trans uY.symm
  have hbX := Xw_bit hH (k := ((kt * χ.ω.period.toNat + c : ℕ) : ℤ)) (by positivity)
    (by rw [hspanH]; push_cast; omega)
  have hbY := Yw_bit hH (k := ((kt * χ.ω.period.toNat + c : ℕ) : ℤ)) (by positivity)
    (by rw [hspanH]; push_cast; omega)
  have hbUX := Xw_bit hU (k := (c : ℤ)) (by positivity) (by rw [hUw]; exact_mod_cast hc)
  have hbUY := Yw_bit hU (k := (c : ℤ)) (by positivity) (by rw [hUw]; exact_mod_cast hc)
  have hbLX := Xw_bit hH (k := ((kf * χ.ω.period.toNat + c : ℕ) : ℤ)) (by positivity)
    (by rw [hspanH]; push_cast; omega)
  have hbLY := Yw_bit hH (k := ((kf * χ.ω.period.toNat + c : ℕ) : ℤ)) (by positivity)
    (by rw [hspanH]; push_cast; omega)
  have hxZ : (c : ℤ) = (x : ℤ) ↔ c = x := by exact_mod_cast Iff.rfl
  have hyZ : (c : ℤ) = (y : ℤ) ↔ c = y := by exact_mod_cast Iff.rfl
  have hxr : c = x → xw ∈ Set.range rr := fun hcx =>
    ⟨tt, Fin.ext (by show (rr tt).val = c; rw [htv]; omega)⟩
  have hyr : c = y → xw ∈ Set.range cc := fun hcy =>
    ⟨bot, Fin.ext (by show (cc bot).val = c; rw [hbotv]; omega)⟩
  exact ⟨zero_word_aux _ _ _ c x hbX hbLX hXiff (fun hcx => hXL.mpr (hrL ▸ hxr hcx)) LX,
    zero_word_aux _ _ _ c y hbY hbLY hYiff (fun hcy => hYL.mpr (hcL ▸ hyr hcy)) LY⟩

end SkewRestorationBash
