/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailTurnedWords
import SkewRestorationBash.Exit.OneTailWindowFlags
import SkewRestorationBash.Exit.OneTailNormalizedColumn
import SkewRestorationBash.Exit.OneTailEmbeddedEntry
import SkewRestorationBash.Exit.OneTailPin0Creation
import SkewRestorationBash.Exit.OneTailBoardTransport
import SkewRestorationBash.Exit.RibbonLiveWindowNative
import SkewRestorationBash.Exit.OneTailSourcePinZero
import SkewRestorationBash.Exit.OneTailEnteringEdge
import SkewRestorationBash.Exit.OneTailNonAsymmetricCases

/-!
# The initial block of the turned source differs from an interior zero block in the first row

For an all-east source in phases \((s,0)\), the turned initial window has the same row flags as
an interior turned zero window, and column flags that differ in one slot: position \(0\) is
replaced by \(w-s\).  The normalized blocks therefore differ by a rank-one matrix with left vector
\(e_0\).
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

theorem turned_initial_diff {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D))
    (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width)
    (cFr : OrdinaryRibbonGridCuts (rotate (χ.ω.compose χ.D)) (span χ.D) χ.ω.period.toNat
      χ.ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hbit : ordinarySourceLiveBit (rotate χ.D) j = false) :
    ∃ y : Fin (χ.ω.width + 1) → CohField,
      (oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
          χ.ω.width 0 -
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
          χ.ω.width j =
        Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) y) ∧
      ∀ b, oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
          χ.ω.width 0 0 b = 0 := by
  set F := χ.ω.compose χ.D with hFdef
  set p := χ.ω.period.toNat with hpdef
  set w := χ.ω.width with hwdef
  set Dt := oneTailOriginalRead F hF hNF true with hDtdef
  have hdt : Dt.diagram = rotate F := by simp [hDtdef, oneTailOriginalRead]
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hspanW : span χ.ω.W = w := rfl
  have hpz : (p : ℤ) = χ.ω.period := hω.1.period_toNat_cast
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hχ.1.two_le_period
  have hs1 : 1 ≤ s := hph.1
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hpz]; exact_mod_cast hχ.1.two_le_period
  have hXs : Xw χ.ω.W s = 1 :=
    (ordinary_source_hh_live_contacts hω hχ.1.1 hHH hp2 hph).1
  have hsw : s < (w : ℤ) := hshort
  have hw0 : 0 < w := by omega
  have hXw1 : Xw χ.ω.W (w : ℤ) = 1 := by
    have := Xw_span (span_pos hWc); rw [hspanW] at this; exact this
  have hYw0 : Yw χ.ω.W (w : ℤ) = 0 := by
    have := Yw_span (span_pos hWc); rw [hspanW] at this; exact this
  have hD' : IsConnectedSkew χ.D := hχ.1.1
  have hbitD : Xw χ.D ((span χ.D - j : ℕ) : ℤ) = 0 := by
    rw [turned_bit_eq_forward hD' hI hj hjM] at hbit
    have a := Xw_bit hD' (by positivity : (0 : ℤ) ≤ ((span χ.D - j : ℕ) : ℤ))
      (by exact_mod_cast Nat.sub_le (span χ.D) j)
    unfold ordinarySourceLiveBit at hbit
    rcases a with a | a
    · exact a
    · simp [a] at hbit
  have hwp' : w < p := by
    have h := hχ.1.2.2.2.2.2.1.2
    have hp' : (p : ℤ) = χ.ω.period := hω.1.period_toNat_cast
    change (w : ℤ) < χ.ω.period at h
    rw [← hp'] at h
    exact_mod_cast h
  have hfit : ∀ i, i < span χ.D → i * p + (w + 1) ≤ N + 1 := by
    intro i hi
    have := Nat.mul_le_mul_right p (show i + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hM0 : 0 < span χ.D := by omega
  have ht0 : 0 + (w + 1) ≤ N + 1 := by have := hfit 0 hM0; omega
  have htj := hfit j hjM
  have hDtop := Dt.top
  have hDF : IsConnectedSkew Dt.diagram := by rw [hdt]; exact isConnectedSkew_rotate hF
  have hcF : OrdinaryRibbonGridCuts Dt.diagram (span χ.D) p w := by rw [hdt]; exact cFr
  have hcut0 : HasPhysicalSquareCutBefore Dt.diagram 0 := by
    intro i
    exact ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  have hcut0' : HasPhysicalSquareCutBefore Dt.diagram (0 + (w + 1)) := by
    have := hcF.2 0 hM0
    simpa [Nat.add_assoc] using this
  have hcutj := hcF.1 j hj hjM.le
  have hcutj' : HasPhysicalSquareCutBefore Dt.diagram (j * p + (w + 1)) := by
    have := hcF.2 j hjM
    rwa [← Nat.add_assoc]
  obtain ⟨hg, s1, r1, c1, V1, hAV1, hVA1, hR1, hC1, hQ1, hrv1, -⟩ :=
    link_window_data' Dt.diagram Dt.top ht0 hcut0 hcut0'
  obtain ⟨hg', s0, r0, c0o, V0o, hAV0, hVA0, hR0, hC0, hQ0, -, -⟩ :=
    link_window_data' Dt.diagram Dt.top htj hcutj hcutj'
  -- relative flags of the two windows, as closed words
  have hwords0 : ∀ c : ℕ, c ≤ w →
      Xw (rotate F) (c : ℤ) = Yw χ.ω.W ((w : ℤ) - c) - (if c = w then 1 else 0) ∧
      Yw (rotate F) (c : ℤ) = Xw χ.ω.W ((w : ℤ) - c) := fun c hc =>
    turned_pin0_words hχ hW hHH hph hc
  have hwordsj : ∀ c : ℕ, c ≤ w →
      Xw (rotate F) ((j * p + c : ℕ) : ℤ) = Yw χ.ω.W ((w : ℤ) - c) - (if c = w then 1 else 0) ∧
      Yw (rotate F) ((j * p + c : ℕ) : ℤ) =
        Xw χ.ω.W ((w : ℤ) - c) - (if (w : ℤ) - c = s then 1 else 0) := fun c hc =>
    turned_interior_words hχ hW hHH hI hph hj hjM hbitD hc
  have hjp : 1 ≤ j * p := Nat.mul_pos hj hp0
  have hrow0 : ∀ x : Fin (w + 1), x ∈ Set.range r1 ↔
      (1 ≤ x.val ∧ Yw χ.ω.W ((w : ℤ) - x.val) - (if x.val = w then 1 else 0) = 1) := by
    intro x
    rw [hR1 x, window_row_mem_iff Dt.diagram hDF Dt.top ht0 x, hdt]
    have hx : x.val ≤ w := Nat.lt_succ_iff.mp x.isLt
    have := (hwords0 x.val hx).1
    simp only [Nat.zero_add]
    rw [this]
  have hrowj : ∀ x : Fin (w + 1), x ∈ Set.range r0 ↔
      (Yw χ.ω.W ((w : ℤ) - x.val) - (if x.val = w then 1 else 0) = 1) := by
    intro x
    rw [hR0 x, window_row_mem_iff Dt.diagram hDF Dt.top htj x, hdt]
    have hx : x.val ≤ w := Nat.lt_succ_iff.mp x.isLt
    rw [(hwordsj x.val hx).1]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  have hcol0 : ∀ x : Fin (w + 1), x ∈ Set.range c1 ↔
      (1 ≤ x.val ∧ Xw χ.ω.W ((w : ℤ) - x.val) = 1) := by
    intro x
    rw [hC1 x, window_col_mem_iff Dt.diagram hDF Dt.top ht0 x, hdt]
    have hx : x.val ≤ w := Nat.lt_succ_iff.mp x.isLt
    have := (hwords0 x.val hx).2
    simp only [Nat.zero_add]
    rw [this]
  have hcolj : ∀ x : Fin (w + 1), x ∈ Set.range c0o ↔
      (Xw χ.ω.W ((w : ℤ) - x.val) - (if (w : ℤ) - x.val = s then 1 else 0) = 1) := by
    intro x
    rw [hC0 x, window_col_mem_iff Dt.diagram hDF Dt.top htj x, hdt]
    have hx : x.val ≤ w := Nat.lt_succ_iff.mp x.isLt
    rw [(hwordsj x.val hx).2]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  -- the row ranges agree
  have hrr : Set.range r0 = Set.range r1 := by
    ext x
    rw [hrowj x, hrow0 x]
    by_cases hx0 : x.val = 0
    · have : (0 : ℤ) < w := by exact_mod_cast hw0
      rw [hx0]
      simp only [Nat.cast_zero, sub_zero, Nat.pos_iff_ne_zero.mp hw0, if_false] 
      constructor
      · intro h; rw [hYw0] at h; omega
      · intro h; omega
    · constructor
      · intro h; exact ⟨by omega, h⟩
      · intro h; exact h.2
  -- the slot of the extra column
  have hz1 : ∀ i, c1 i ≠ 0 := by
    intro i hi
    have hmem : c1 i ∈ Set.range c1 := ⟨i, rfl⟩
    rw [hcol0] at hmem
    rw [hi] at hmem
    have := hmem.1
    simp at this
  obtain ⟨sN, hsN⟩ : ∃ sN : ℕ, (sN : ℤ) = s := ⟨s.toNat, Int.toNat_of_nonneg (by omega)⟩
  have hsNw : sN < w := by omega
  let xstar : Fin (w + 1) := ⟨w - sN, by omega⟩
  have hxstar : xstar ∈ Set.range c1 := by
    rw [hcol0]
    refine ⟨by simp only [xstar]; omega, ?_⟩
    have : (w : ℤ) - ((w - sN : ℕ) : ℤ) = s := by omega
    simp only [xstar]
    rw [this]; exact hXs
  obtain ⟨js, hjs⟩ := hxstar
  let c0f : ↥s1 → Fin (w + 1) := fun i => if i = js then 0 else c1 i
  have hc0inj : Function.Injective c0f := by
    intro a b hab
    by_cases ha : a = js <;> by_cases hb : b = js
    · rw [ha, hb]
    · exfalso; simp only [c0f, ha, hb, if_true, if_false] at hab; exact hz1 b hab.symm
    · exfalso; simp only [c0f, ha, hb, if_true, if_false] at hab; exact hz1 a hab
    · simp only [c0f, ha, hb, if_false] at hab; exact c1.injective hab
  let c0 : ↥s1 ↪ Fin (w + 1) := ⟨c0f, hc0inj⟩
  have hc0js : c0 js = 0 := by simp [c0, c0f]
  have hrest : ∀ i, i ≠ js → c1 i = c0 i := by
    intro i hi; simp [c0, c0f, hi]
  have hxstar_val : xstar.val = w - sN := rfl
  have hmemc0 : ∀ x : Fin (w + 1), x ∈ Set.range c0 ↔ (x = 0 ∨ (x ∈ Set.range c1 ∧ x ≠ xstar)) := by
    intro x
    constructor
    · rintro ⟨i, hi⟩
      by_cases hij : i = js
      · left; rw [← hi, hij]; exact hc0js
      · right
        have hci : c0 i = c1 i := by simp [c0, c0f, hij]
        have hi' : c1 i = x := hci ▸ hi
        refine ⟨⟨i, hi'⟩, ?_⟩
        intro hx
        rw [← hjs] at hx
        exact hij (c1.injective (hi'.trans hx))
    · rintro (hx | ⟨⟨i, hi⟩, hne⟩)
      · exact ⟨js, by rw [hc0js, hx]⟩
      · have hij : i ≠ js := by
          intro h; apply hne; rw [← hi, ← hjs, h]
        exact ⟨i, by simp [c0, c0f, hij, hi]⟩
  have hcr : Set.range c0o = Set.range c0 := by
    ext x
    rw [hcolj x, hmemc0 x, hcol0 x]
    have hxN : (x : Fin (w + 1)) = 0 ↔ x.val = 0 := Fin.ext_iff.trans (by simp)
    by_cases hx0 : x.val = 0
    · have e : (w : ℤ) - x.val = w := by rw [hx0]; simp
      have hne : (w : ℤ) ≠ s := by omega
      simp only [e, hne, if_false, sub_zero]
      constructor
      · intro _; left; exact hxN.mpr hx0
      · intro _; exact hXw1
    · have hx1 : 1 ≤ x.val := by omega
      by_cases hxs : x = xstar
      · have hv : x.val = w - sN := by rw [hxs]
        have e : (w : ℤ) - x.val = s := by omega
        rw [e, hXs]
        simp only [if_true, sub_self, zero_ne_one, false_iff]
        rintro (h | ⟨-, h⟩)
        · exact hx0 (hxN.mp h)
        · exact h hxs
      · have hv : x.val ≠ w - sN := fun h => hxs (Fin.ext (by rw [hxstar_val]; exact h))
        have e : (w : ℤ) - x.val ≠ s := by omega
        simp only [e, if_false, sub_zero]
        constructor
        · intro h; right; exact ⟨⟨hx1, h⟩, hxs⟩
        · rintro (h | ⟨⟨-, h⟩, -⟩)
          · exact absurd (hxN.mp h) hx0
          · exact h
  obtain ⟨V0', hA0', hB0', hE0'⟩ := board_transport (physicalRawMatrix (w + 1)) r0 c0o V0o hAV0 hVA0
    r1 c0 hrr hcr
  have hG := pin0_creation_column (cellProfile Dt.diagram).2 Dt.top ht0 s1 r1 c1 V1 hVA1 hC1 hrv1
  have hdiff := normalized_column_replace_e0 (toeplitzGaugeUnit (w + 1) hg)
    (physicalRawMatrix (w + 1)) r1 c0 c1 js hrest hc0js hz1 V0' V1
    hA0' hVA1 hG
  have e0b : oneTailBand Dt p w 0 =
      Dt.Q.submatrix (strideWindow ht0) (strideWindow ht0) := by
    unfold oneTailBand noTailWindow
    have h0' : 0 * p + (w + 1) ≤ N + 1 := by rw [Nat.zero_mul]; exact ht0
    rw [dite_eq_left h0']
    congr 1 <;> (funext x; apply Fin.ext; simp [strideWindow])
  have ejb : oneTailBand Dt p w j =
      Dt.Q.submatrix (strideWindow htj) (strideWindow htj) := dite_eq_left htj
  refine ⟨(fun b => ∑ i, (if r1 i = b then 1 else 0) * V0' js i) ᵥ*
    (↑(toeplitzGaugeUnit (w + 1) hg) : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField), ?_, ?_⟩
  · rw [e0b, ejb]
    change (emptyRibbonPhysicalQ Dt.diagram Dt.top).submatrix (strideWindow ht0)
        (strideWindow ht0) -
      (emptyRibbonPhysicalQ Dt.diagram Dt.top).submatrix (strideWindow htj)
        (strideWindow htj) = _
    rw [hQ1, hQ0, ← hE0']
    exact hdiff
  · intro b
    rw [e0b]
    change (emptyRibbonPhysicalQ Dt.diagram Dt.top).submatrix (strideWindow ht0)
        (strideWindow ht0) 0 b = 0
    rw [hQ1]
    exact normalizedInverse_toeplitzGaugeUnit_first_row hg _
      (fun k => embeddedNegativeInverse_apply_of_notMem_cols _ _ _
        (fun ⟨i, hi⟩ => hz1 i hi) k) b


/-- **The source differences at an all-east interior pin sum to a first-row matrix.**  The forward
difference of the initial and interior blocks vanishes, and the turned one has left vector \(e_0\). -/
theorem all_east_source_diff_sum {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D))
    (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width)
    (cF : OrdinaryRibbonGridCuts (χ.ω.compose χ.D) (span χ.D) χ.ω.period.toNat χ.ω.width)
    (cFr : OrdinaryRibbonGridCuts (rotate (χ.ω.compose χ.D)) (span χ.D) χ.ω.period.toNat
      χ.ω.width)
    (hAE : OneTailAllEast χ) {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D) :
    ∃ y : Fin (χ.ω.width + 1) → CohField,
      (oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
          χ.ω.width j -
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
          χ.ω.width 0) +
      (oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
          χ.ω.width j -
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
          χ.ω.width 0) =
        Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) y := by
  have hbits := hAE j hj hjM
  have hfwd := source_band_zero_eq_interior hχ hW hHH hI hph hF hNF hN cF hj hjM hbits.1
  obtain ⟨y, hy, -⟩ := turned_initial_diff hχ hW hHH hI hph hshort hF hNF hN cFr hj hjM hbits.2
  refine ⟨-y, ?_⟩
  rw [hfwd, sub_self, zero_add, ← neg_sub, hy]
  ext a b
  simp [Matrix.vecMulVec_apply]

/-- **The entering defects of the mate sum to zero in the all-east case.**  The source side of
the entering identity vanishes, since each source difference of the marked and initial blocks has
first-row form (forward: zero; turned: \(e_0y\)). -/
theorem all_east_entering_zero {χ : Chart} {N : ℕ} {H : Diagram}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D))
    (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width)
    (cF : OrdinaryRibbonGridCuts (χ.ω.compose χ.D) (span χ.D) χ.ω.period.toNat χ.ω.width)
    (cFr : OrdinaryRibbonGridCuts (rotate (χ.ω.compose χ.D)) (span χ.D) χ.ω.period.toNat
      χ.ω.width)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (ch : OrdinaryRibbonGridCuts H (span χ.D) χ.ω.period.toNat χ.ω.width)
    (chr : OrdinaryRibbonGridCuts (rotate H) (span χ.D) χ.ω.period.toNat χ.ω.width)
    (hAE : OneTailAllEast χ) {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (q : Fin (χ.ω.width + 1)) (hq : 0 < q.val) :
    enteringDefect χ.ω.width q
        (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j)
        (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) +
      enteringDefect χ.ω.width q
        (oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width j)
        (oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 0) = 0 := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hwp : χ.ω.width < χ.ω.period.toNat := by
    have hp' : (χ.ω.period.toNat : ℤ) = χ.ω.period := hω.1.period_toNat_cast
    have h := hχ.1.2.2.2.2.2.1.2
    change (χ.ω.width : ℤ) < χ.ω.period at h
    rw [← hp'] at h
    exact_mod_cast h
  have e := ordinary_one_tail_entering_identity (M := span χ.D) hF hH hs hNF hNH hN hwp cF cFr
    ch chr hj hjM q hq
  rw [e]
  have hbits := hAE j hj hjM
  have hfwd := source_band_zero_eq_interior hχ hW hHH hI hph hF hNF hN cF hj hjM hbits.1
  obtain ⟨y, hy, -⟩ := turned_initial_diff hχ hW hHH hI hph hshort hF hNF hN cFr hj hjM hbits.2
  have h1 := enteringDefect_firstRow χ.ω.width q
    (oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
      χ.ω.width j)
    (oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
      χ.ω.width 0) 0 (by rw [hfwd, sub_self]; ext a b; simp [Matrix.vecMulVec_apply])
  have h2 := enteringDefect_firstRow χ.ω.width q
    (oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
      χ.ω.width j)
    (oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
      χ.ω.width 0) (-y) (by
      rw [← neg_sub, hy]; ext a b; simp [Matrix.vecMulVec_apply])
  rw [h1, h2, add_zero]

/-- **The first-row-free entering identity for the mate in the all-east case.**  With
\(B_\sigma\) the mate's marked block at an interior pin, \(C_\sigma\) its initial block,
\(B=B_--B_+\) and \(E\) the first-row-free part of \(B_--C_-\): \(\Phi(B,E)=0\) at every
input \(q\), \(0<q\le w\). -/
theorem all_east_mate_E_identity {χ : Chart} {N : ℕ} {H : Diagram}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D))
    (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width)
    (cF : OrdinaryRibbonGridCuts (χ.ω.compose χ.D) (span χ.D) χ.ω.period.toNat χ.ω.width)
    (cFr : OrdinaryRibbonGridCuts (rotate (χ.ω.compose χ.D)) (span χ.D) χ.ω.period.toNat
      χ.ω.width)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (ch : OrdinaryRibbonGridCuts H (span χ.D) χ.ω.period.toNat χ.ω.width)
    (chr : OrdinaryRibbonGridCuts (rotate H) (span χ.D) χ.ω.period.toNat χ.ω.width)
    (hAE : OneTailAllEast χ) {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (q : Fin (χ.ω.width + 1)) (hq : 0 < q.val) :
    let Bm := oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j
    let Bp := oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width j
    let Cm := oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0
    let Cp := oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 0
    enteringPhi χ.ω.width q (Bm - Bp)
      ((Bm - Cm) - Matrix.vecMulVec (Pi.single 0 1 : Fin (χ.ω.width + 1) → CohField)
        ((Pi.single 0 1 : Fin (χ.ω.width + 1) → CohField) ᵥ* (Bm - Cm))) = 0 := by
  intro Bm Bp Cm Cp
  have hdiff := ordinary_one_tail_original_diff_sum (p := χ.ω.period.toNat) (w := χ.ω.width)
    hF hH hs hNF hNH j
  obtain ⟨y, hy⟩ := all_east_source_diff_sum hχ hW hHH hI hph hshort hF hNF hN cF cFr hAE hj hjM
  have hsum : (Bm - Cm) + (Bp - Cp) =
      Matrix.vecMulVec (Pi.single 0 1 : Fin (χ.ω.width + 1) → CohField) y := by
    exact hdiff.trans hy
  exact entering_identity_E χ.ω.width q Bm Bp Cm Cp y hsum
    (all_east_entering_zero hχ hW hHH hI hph hshort hF hNF hN cF cFr hH hs hNH ch chr hAE hj hjM q
      hq)

end SkewRestorationBash
