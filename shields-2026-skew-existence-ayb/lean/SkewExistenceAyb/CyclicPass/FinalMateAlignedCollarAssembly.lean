/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMateAlignedCollarCore

/-! Transfer of fitted aligned post responses to the genuine neutral row. -/

namespace SkewExistenceAyb.CyclicPass

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewExistenceAyb.Induction SkewExistenceAyb.Layers SkewExistenceAyb.Grids
  SkewExistenceAyb.Coefficient SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Clocks.StripRows SkewExistenceAyb.Forces SkewExistenceAyb.ForceInputs
  SkewExistenceAyb.Shifted SkewExistenceAyb.History
open PowerSeries (coeff constantCoeff)

private theorem response_masks {w m j : ℕ} {M M' : WeakMask w} {B B' : WeakMask m}
    (first : M.inverse = M'.inverse) (post : B.inverse = B'.inverse)
    (U V : PowerSeries HField) (k : Fin (m + 1)) :
    alignedCutResponse M B U V j k = alignedCutResponse M' B' U V j k := by
  unfold alignedCutResponse alignedPostLoad postCutTape
  rw [first, post]

private theorem response_units {w m j : ℕ} (M : WeakMask w) (B : WeakMask m)
    (k : Fin (m + 1)) {U U' V V' : PowerSeries HField} (jw : j ≤ w + 1)
    (left : ∀ d ≤ w + 2 + k.val, coeff d U⁻¹ = coeff d U'⁻¹)
    (right : ∀ d ≤ m + j + 1, coeff d V⁻¹ = coeff d V'⁻¹) :
    alignedCutResponse M B U V j k = alignedCutResponse M B U' V' j k := by
  unfold alignedCutResponse alignedPostLoad
  rw [postCutTape_congr M jw (fun d hd => right d (by omega))]
  have past : (∑ x : Fin (w + 1), coeff (k.val + (w + 2 - x.val)) U⁻¹ * postCutTape M V' j x) =
      ∑ x : Fin (w + 1), coeff (k.val + (w + 2 - x.val)) U'⁻¹ * postCutTape M V' j x :=
    sum_congr rfl fun x _ => by rw [left _ (by omega)]
  have load : (fun x : Fin (m + 1) => coeff (x.val + j + 1) V⁻¹ -
        ∑ q : Fin (w + 1), coeff (x.val + (w + 2 - q.val)) hS * postCutTape M V' j q) =
      fun x : Fin (m + 1) => coeff (x.val + j + 1) V'⁻¹ -
        ∑ q : Fin (w + 1), coeff (x.val + (w + 2 - q.val)) hS * postCutTape M V' j q := by
    funext x
    rw [right _ (by have := x.isLt; omega)]
  rw [past, load]
  congr 1
  change (∑ x : Fin (m + 1), toep m U⁻¹ k x * _) = ∑ x : Fin (m + 1), toep m U'⁻¹ k x * _
  refine sum_congr rfl fun x _ => ?_
  simp only [toep, of_apply]
  split_ifs
  · rw [left _ (by omega)]
  · rfl

/-- In the same neutral word, extend the short post solve across a genuine
cut. This preserves every row in the short solved prefix, not just row zero. -/
theorem final_aligned_collar_extend_at_cut {A : Diagram} {N a m n w j : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N) (a0 : 0 < a)
    (before : IsCut A (a - 1)) (short : IsCut A (a + m)) (long : IsCut A (a + n))
    (mn : m ≤ n) (M : WeakMask w) (U V : PowerSeries HField) (k : Fin (m + 1)) :
    alignedCutResponse M (gapMask hA a0 before short) U V j k =
      alignedCutResponse M (gapMask hA a0 before long) U V j ⟨k.val, by have := k.isLt; omega⟩ := by
  let B := gapMask hA a0 before short
  let Q := gapMask hA a0 before long
  let e (x : Fin (m + 1)) : Fin (n + 1) := ⟨x.val, by have := x.isLt; omega⟩
  have einj : Function.Injective e := fun a b h => Fin.ext (congrArg (fun x : Fin (n + 1) => x.val) h)
  have sf : a + m < N := hN ▸ short.1
  have lf : a + n < N := hN ▸ long.1
  have inverseRead (x : Fin (m + 1)) :
      (B.inverse *ᵥ alignedPostLoad M V j) x = (Q.inverse *ᵥ alignedPostLoad M V j) (e x) := by
    change (∑ y : Fin (m + 1), B.inverse x y * alignedPostLoad M V j y) =
      ∑ y : Fin (n + 1), Q.inverse (e x) y * alignedPostLoad M V j y
    refine sum_of_injOn e einj.injOn (fun _ _ => mem_univ _) (fun y _ no => ?_) (fun y _ => ?_)
    · have off : m < y.val := by
        by_contra h
        exact no ⟨⟨y.val, by omega⟩, mem_univ _, Fin.ext rfl⟩
      have eq : Q.inverse (e x) y = 0 := by
        dsimp only [Q]
        rw [gapMask_inverse hA hN a0 before long lf]
        exact lM_eq_zero_of_cut hA hN short (by change a + x.val ≤ a + m; have := x.isLt; omega)
          (by change a + m < a + y.val; omega)
      rw [eq, zero_mul]
    · have eq : B.inverse x y = Q.inverse (e x) (e y) := by
        dsimp only [B, Q]
        rw [gapMask_inverse hA hN a0 before short sf, gapMask_inverse hA hN a0 before long lf]
      rw [eq]
      rfl
  have read : (toep m U⁻¹ *ᵥ (B.inverse *ᵥ alignedPostLoad M V j)) k =
      (toep n U⁻¹ *ᵥ (Q.inverse *ᵥ alignedPostLoad M V j)) (e k) := by
    change (∑ x : Fin (m + 1), toep m U⁻¹ k x * (B.inverse *ᵥ alignedPostLoad M V j) x) =
      ∑ x : Fin (n + 1), toep n U⁻¹ (e k) x * (Q.inverse *ᵥ alignedPostLoad M V j) x
    refine sum_of_injOn e einj.injOn (fun _ _ => mem_univ _) (fun y _ no => ?_) (fun x _ => ?_)
    · have off : m < y.val := by
        by_contra h
        exact no ⟨⟨y.val, by omega⟩, mem_univ _, Fin.ext rfl⟩
      have big : ¬ y ≤ e k := by
        rw [Fin.le_def]
        change ¬ y.val ≤ k.val
        have := k.isLt
        omega
      rw [toep, of_apply, ite_eq_right big, zero_mul]
    · rw [inverseRead]
      rfl
  unfold alignedCutResponse
  exact congrArg ((0 - ∑ q : Fin (w + 1), coeff (k.val + (w + 2 - q.val)) U⁻¹ * postCutTape M V j q) - ·) read

private theorem masks_of_words {A B : Diagram} {a b m : ℕ}
    (fa : a + m ≤ span A) (fb : b + m ≤ span B)
    (words : ∀ k ≤ m, wordX A (a + k) = wordX B (b + k) ∧ wordY A (a + k) = wordY B (b + k)) :
    gapS A a m = gapS B b m ∧ gapP A a m = gapP B b m := by
  constructor <;> ext k
  all_goals
    have km := Nat.le_of_lt_succ k.isLt
    obtain ⟨x, y⟩ := words _ km
    simp [gapS, gapP, boundaryY, boundaryX, x, y,
      show a + k.val ≤ span A by omega, show b + k.val ≤ span B by omega]

private theorem end_cut_from_mask {A : Diagram} {a m : ℕ}
    (hA : IsConnectedSkew A) (a0 : 0 < a) (before : IsCut A (a - 1))
    (fit : a + m < span A) (B : WeakMask m)
    (ss : B.S = gapS A a m) (pp : B.P = gapP A a m) : IsCut A (a + m) := by
  have e := gap_excess hA a0 before (Fin.last m) (by simpa using fit.le)
  simp only [Fin.val_last, ← ss, ← pp, filter_true_of_mem fun k _ => Fin.le_last k, B.card_eq, sub_self] at e
  exact ⟨fit, by omega⟩

/-- Load both readings of a physical heading on a common full private mask.
The short ambient solve runs through the item containing the requested
row; its copied prefix ends at a real cut in the neutral row. -/
theorem final_aligned_collar_loaded_heading {F G P Zs : Diagram} {N p n D f L i j : ℕ}
    (C : CapData F G P Zs N D 0) (pitch : PitchStatement)
    {χ : Chart} (chart : χ.IsProperLegal) (real : χ.IsChartOf P)
    (hf : χ.period = f) (aligned : span χ.D * f = D) (f3 : 3 < f)
    (i0 : 0 < i) (upper : i + j < f) (in' : i ≤ n)
    (L3 : 3 ≤ L) {R : Diagram} (hR : RowWords R L)
    {φ : PowerSeries HField} {W : ℕ → ℕ → HField}
    (pN : p ∣ N) (Dp : D ∣ p) (two : 2 * D ≤ p)
    (hD : D = periodLCM (fun v => listPeriod (W v)) n)
    (low : ∀ k < D, uA C.pair.left k = uA C.pair.right k)
    (φ0 : constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (periodP : ∀ v b, W v (b + p) = W v b)
    (strict : ∀ a b, a + b < N → substXY φ (ent C.pair.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (minimum : MinWeight (carrierList (substXY φ (ent C.pair.xM)) N) W n p)
    (forbid : ∀ k, 0 < k → k ≤ i → ¬ periodLCM (fun v => listPeriod (W v)) (n - k) ∣ k) :
    let A := χ.ω.compose R
    let hA : IsConnectedSkew A := chart.2.2.2.isConnectedSkew_compose hR.1
    let k : Fin (f - 2 + 1) := ⟨i - 1, by omega⟩
    ∃ M : WeakMask (f - 2), M.S = gapS P 1 (f - 2) ∧ M.P = gapP P 1 (f - 2) ∧
      kernelEntry C.pair.left C.pair.span_left (D + i) (D - j) =
        alignedCutResponse M M (uS C.left) (uS C.right) j k ∧
      kernelEntry hA rfl (f + i) (f - j) = alignedCutResponse M M (uS hA) (rightUnit hA) j k := by
  dsimp only
  let h := C.pair
  let A := χ.ω.compose R
  let hA : IsConnectedSkew A := chart.2.2.2.isConnectedSkew_compose hR.1
  let w := f - 2
  let k : Fin (w + 1) := ⟨i - 1, by dsimp [w]; omega⟩
  have kv : k.val = i - 1 := rfl
  have PD : span P = D := by simpa using C.capF.span_P
  obtain ⟨sp, J2, _, _⟩ := chart_numbers chart real hf
  have tw : 2 * f ≤ D := aligned ▸ Nat.mul_le_mul_right f J2
  have DN : D < N := by have := C.room; omega
  have pLe : p ≤ N := Nat.le_of_dvd (by omega) pN
  have width : χ.ω.width = 0 := by omega
  obtain ⟨pre, init⟩ := final_neutral_grade_three_cap_cuts PD chart real hf aligned
  have importCut (q : ℕ) (qd : q < D) (cut : IsCut P q) : IsCut F q := by
    refine ⟨by rw [h.span_left]; omega, ?_⟩
    have eq : heightB P q = heightB F q := by
      unfold heightB wordHeight
      apply sum_congr rfl
      intro x hx
      have xx := mem_range.mp hx
      rw [(C.capF.agree x (by omega)).1, (C.capF.agree x (by omega)).2]
    exact eq ▸ cut.2
  obtain ⟨m, im, mf, _, postStop, ss, pp⟩ := final_aligned_collar_post_window h pN Dp two (by omega)
    i0 (by omega) in' (by omega) hD low C.lag φ0 φ1 periodP strict minimum forbid
    (by omega) (importCut _ (by omega) init)
  have mn : m ≤ w := by dsimp [w]; omega
  let km : Fin (m + 1) := ⟨i - 1, by omega⟩
  have kmv : km.val = i - 1 := rfl
  have cut := (final_opposite_log_true_cuts h (by omega : 0 < D) (by omega) (by omega)
    low C.lag φ0 φ1 strict).2.2.1
  have bf : 0 < D - f + 1 := by omega
  have before : IsCut F (D - f + 1 - 1) := by simpa using importCut _ (by omega) pre
  have last : IsCut F (D - f + 1 + w) := by
    rw [show D - f + 1 + w = D - 1 by dsimp [w]; omega]
    exact ⟨by rw [h.span_left]; omega, C.capF.cut_before⟩
  let X := gapMask h.left bf before last
  let Y := gapMask h.left (show 0 < D + 1 by omega) (by simpa using cut) postStop
  have jw : j ≤ w + 1 := by dsimp [w]; omega
  have actual : kernelEntry h.left h.span_left (D + i) (D - j) =
      alignedCutResponse X Y (uS h.left) (rightUnit h.left) j km := by
    have eq := final_aligned_collar_cut_read h.left h.span_left bf (by dsimp [w]; omega)
      jw before last cut postStop (h.span_left ▸ postStop.1) ss pp km
    rwa [show D + 1 + km.val = D + i by rw [kmv]; omega] at eq
  obtain ⟨spA, a0, aLast, aCut, aStop⟩ :=
    final_neutral_grade_three_row_cuts chart.2.2.2 hf width f3 L3 hR
  have room : 3 * f ≤ span A := by rw [spA]; exact Nat.mul_le_mul_right f L3
  have init0 : IsCut A (1 - 1) := by simpa using a0
  have initLast : IsCut A (1 + w) := by rwa [show 1 + w = f - 1 by dsimp [w]; omega]
  have befPost : IsCut A (f + 1 - 1) := by simpa using aCut
  have endFull : IsCut A (f + 1 + w) := by rwa [show f + 1 + w = 2 * f - 1 by dsimp [w]; omega]
  let M := gapMask hA (by decide : 0 < 1) init0 initLast
  let Q := gapMask hA (show 0 < f + 1 by omega) befPost endFull
  obtain ⟨ts, tp, qs, qp⟩ := final_neutral_grade_three_tail_masks pitch C.left C.capF
    chart real hf width f3 L3 hR
  have xEq : X.inverse = M.inverse := inverse_congr ts tp
  have qEq : Q.inverse = M.inverse := inverse_congr qs qp
  have reference : kernelEntry hA rfl (f + i) (f - j) = alignedCutResponse M M (uS hA) (rightUnit hA) j k := by
    have e := final_aligned_collar_cut_read hA rfl (by decide : 0 < 1)
      (show 1 + w + 1 = f by dsimp [w]; omega) jw init0 initLast aCut endFull endFull.1 qs qp k
    rw [show f + 1 + k.val = f + i by rw [kv]; omega] at e
    exact e.trans (response_masks rfl qEq _ _ k)
  let χ₀ : Chart := ⟨R, χ.ω⟩
  have ch₀ : χ₀.IsProperLegal := ⟨hR.1, (show 2 ≤ span R by rw [hR.2.1]; omega).trans
    Finset.card_image_le, chart.2.2.1, chart.2.2.2⟩
  have real₀ : χ₀.IsChartOf A := ⟨0, translate_zero.symm⟩
  have initBits (q : ℕ) (qw : q ≤ w) :
      wordX P (1 + q) = wordX A (1 + q) ∧ wordY P (1 + q) = wordY A (1 + q) := by
    have qf : 1 + q < f := by dsimp [w] at *; omega
    exact ⟨word_eq_of_lt_period chart.2.2.2 chart.1 hR.1 real real₀ hf qf (by omega) (by omega) .X,
      word_eq_of_lt_period chart.2.2.2 chart.1 hR.1 real real₀ hf qf (by omega) (by omega) .Y⟩
  obtain ⟨ms, mp⟩ := masks_of_words (show 1 + w ≤ span P by dsimp [w]; omega)
    (show 1 + w ≤ span A by dsimp [w]; omega) initBits
  have postBits (q : ℕ) (qm : q ≤ m) :
      wordX F (1 + q) = wordX A (f + 1 + q) ∧ wordY F (1 + q) = wordY A (f + 1 + q) := by
    have qw := qm.trans mn
    have qf : 1 + q < f := by dsimp [w] at *; omega
    have bits := final_neutral_grade_three_private_bits (A := A) (j := 1) pitch hA ch₀ real₀ hf width
      (by omega : 0 < 1 + q) qf (by omega)
    have cp := C.capF.agree (1 + q) (by omega)
    have ix := initBits q qw
    simpa only [one_mul, Nat.add_assoc] using
      And.intro (cp.1.symm.trans (ix.1.trans bits.1.symm)) (cp.2.symm.trans (ix.2.trans bits.2.symm))
  obtain ⟨ps, pq⟩ := masks_of_words (show 1 + m ≤ span F by rw [h.span_left]; dsimp [w] at *; omega)
    (show f + 1 + m ≤ span A by dsimp [w] at *; omega) postBits
  have short : IsCut A (f + 1 + m) := end_cut_from_mask hA (by omega) befPost
    (by dsimp [w] at *; omega) Y (ss.trans ps) (pp.trans pq)
  let B := gapMask hA (show 0 < f + 1 by omega) befPost short
  have bEq : Y.inverse = B.inverse := inverse_congr (ss.trans ps) (pp.trans pq)
  have unitL : ∀ d ≤ w + 2 + km.val, coeff d (uS h.left)⁻¹ = coeff d (uS C.left)⁻¹ := by
    intro d hd
    have ag : Agree d (uS h.left) (uS C.left) := fun q hq => by
      rw [SkewExistenceAyb.coeff_uS, SkewExistenceAyb.coeff_uS]
      exact Caps.uA_agree h.left C.left C.capF (by dsimp [w, km] at *; omega)
    exact (ag.inv (constantCoeff_uS _) (constantCoeff_uS _)) d le_rfl
  have unitR : ∀ d ≤ m + j + 1, coeff d (rightUnit h.left)⁻¹ = coeff d (uS C.right)⁻¹ := by
    intro d hd
    have ag : Agree d (rightUnit h.left) (uS C.right) := fun q hq => by
      rw [rightUnit, SkewExistenceAyb.coeff_uS, SkewExistenceAyb.coeff_uS]
      exact Caps.uA_agree (isConnectedSkew_rotate h.left) C.right C.capFs (by dsimp [w] at *; omega)
    exact (ag.inv (constantCoeff_uS _) (constantCoeff_uS _)) d le_rfl
  refine ⟨M, ms.symm, mp.symm, ?_, reference⟩
  calc
    _ = alignedCutResponse X Y (uS h.left) (rightUnit h.left) j km := actual
    _ = alignedCutResponse X Y (uS C.left) (uS C.right) j km := response_units X Y km jw unitL unitR
    _ = alignedCutResponse M B (uS C.left) (uS C.right) j km := response_masks xEq bEq _ _ km
    _ = alignedCutResponse M Q (uS C.left) (uS C.right) j k :=
      final_aligned_collar_extend_at_cut hA rfl (by omega) befPost short endFull mn M _ _ km
    _ = alignedCutResponse M M (uS C.left) (uS C.right) j k := response_masks rfl qEq _ _ k

/-- A single genuine strip factor supplies both the inverse units through
the measured upper cutoff and the nongrid log row. The proof uses the
same row composite for both, also when the outgoing offset is two. -/
private theorem collar_strip_read {A : Diagram} {χ : Chart} {f L b I : ℕ}
    (hA : IsConnectedSkew A) (chart : χ.IsProperLegal) (real : χ.IsChartOf A)
    (hf : χ.period = f) (room : span χ.D < L) (bfit : b < 2 * f)
    (Ifit : I < 2 * f) (off : ¬ f ∣ I)
    {s t : ℕ} (phase : χ.ω.HasPhases s t) {R : Diagram} (hR : RowWords R L) :
    let hR₀ := chart.2.2.2.isConnectedSkew_compose hR.1
    (∃ η : HField, ∀ k ≤ b, coeff k (uS hA)⁻¹ =
      coeff k (uS hR₀)⁻¹ - if f ≤ k then η * coeff (k - f) (uS hR₀)⁻¹ else 0) ∧
    coeff I (zlog hA) = coeff I (zlog hR₀) := by
  dsimp only
  let legal := chart.2.2.2
  let hC := legal.isConnectedSkew_compose chart.1
  let hR₀ := legal.isConnectedSkew_compose hR.1
  obtain ⟨sp, J2, f2, _⟩ := chart_numbers chart real hf
  obtain ⟨l, strip⟩ := exists_outerStrip legal hf f2 phase hR chart.1 rfl room
  have jf : 2 * f ≤ span χ.D * f := Nat.mul_le_mul_right f J2
  have rf : 2 * f ≤ L * f := Nat.mul_le_mul_right f (by omega)
  have sc := span_compose_nat legal hf chart.1
  have sr : span (χ.ω.compose R) = L * f + χ.ω.width := by
    rw [span_compose_nat legal hf hR.1, hR.2.1]
  have named : uA hA = uA hC :=
    (uA_congr hC hA (sc.trans sp.symm) (fun _ hk => words_of_isTranslate hC real hk)).symm
  have uu : uS hA = uS hC := by unfold uS; rw [named]
  have ag : Agree b (uS hA) (uS hR₀ * gridExpand f l) := by
    intro k hk
    have e : Agree k (diagU (χ.ω.compose R)) (uS hR₀) := fun q hq =>
      (Clocks.StripRows.coeff_uS hR₀ (by omega)).symm
    have eq := e.mul (fun _ _ => rfl : Agree k (gridExpand f l) (gridExpand f l))
    rw [uu]
    exact (Clocks.StripRows.coeff_uS hC (by omega)).trans
      ((strip.agree k (by omega)).trans (eq k le_rfl))
  have first : constantCoeff l = 1 := by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, strip.l0]
  refine ⟨⟨coeff 1 l, final_aligned_collar_inverse_factor (by omega) bfit
    (constantCoeff_uS _) (constantCoeff_uS _) first ag⟩, ?_⟩
  have logs : zlog hA = zlog hC := by rw [zlog_eq_zl, zlog_eq_zl, uu]
  rw [logs, coeff_zlog_split legal hf (by omega) strip chart.1 rfl (Ifit.trans_le jf),
    ite_eq_right off, add_zero, coeff_zlog_diagU hR₀ (by omega)]

private theorem matched_uS {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (e : A = B) : uS hA = uS hB := by subst B; rfl

private theorem matched_span {A : Diagram} {N M : ℕ} (hA : IsConnectedSkew A)
    (hN : span A = N) (hM : span A = M) (i j : ℕ) :
    kernelEntry hA hN i j = kernelEntry hA hM i j := by subst N; subst M; rfl

private theorem forward_agreement {U V : PowerSeries HField} {m : ℕ}
    (hU : constantCoeff U ≠ 0) (hV : constantCoeff V ≠ 0) (eq : Agree m U⁻¹ V⁻¹) :
    Agree m U V := by
  have e := eq.mul (fun _ _ => rfl : Agree m (U * V) (U * V))
  have ul : U⁻¹ * (U * V) = V := by rw [← mul_assoc, PowerSeries.inv_mul_cancel _ hU, one_mul]
  have vl : V⁻¹ * (U * V) = U := by
    rw [mul_comm U V, ← mul_assoc, PowerSeries.inv_mul_cancel _ hV, one_mul]
  rw [ul, vl] at e
  exact fun k hk => (e k hk).symm

private theorem pair_const {A : Diagram} (hA : IsConnectedSkew A) : coeff 0 (wS hA) = 1 := by
  rw [coeff_wS]
  simp [pairedW, uA_zero]

private theorem array_from_kernel {A B : Diagram} {N a b : ℕ} (h : Coequal A B N)
    (aN : a < N) (bN : b < N) (b0 : 0 < b) :
    ent h.xM a (N - b) = kernelEntry h.right h.span_right a b - kernelEntry h.left h.span_left a b := by
  unfold kernelEntry Coequal.xM
  rw [ent_of_lt _ (by omega) (by omega), ent_of_lt _ (by omega) (by omega),
    ent_of_lt _ (by omega) (by omega), Matrix.sub_apply]

private theorem tape_on_masks {w j : ℕ} {M M' : WeakMask w} (eq : M.inverse = M'.inverse)
    (k : Fin (w + 1)) {U V U' V' : PowerSeries HField} (jw : j ≤ w + 1)
    (l : ∀ d ≤ k.val, coeff d U⁻¹ = coeff d U'⁻¹)
    (r : ∀ d < j, coeff d V⁻¹ = coeff d V'⁻¹) :
    alignedLeadingTape M U V j k = alignedLeadingTape M' U' V' j k := by
  unfold alignedLeadingTape
  rw [postCutTape_congr _ jw r]
  have t : postCutTape M V' j = postCutTape M' V' j := by unfold postCutTape; rw [eq]
  rw [t]
  change (∑ q : Fin (w + 1), toep w U⁻¹ k q * _) = ∑ q : Fin (w + 1), toep w U'⁻¹ k q * _
  refine sum_congr rfl fun q _ => ?_
  simp only [toep, of_apply]
  split_ifs
  · rw [l _ (by omega)]
  · rfl

/-- All genuinely fitted strict half-collar rows on one selected aligned cap.
On both opposed headings the same actual minimum supplies the forbidden
prefix; the only cutoff required is its length `i`. -/
theorem final_aligned_collar_ambient_crossing {F G P Zs : Diagram} {N p n D f s i j : ℕ}
    (C : CapData F G P Zs N D 0) (pitch : PitchStatement)
    {χ χ' : Chart} (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal)
    (mark : χ'.ω = χ.ω) (chP : χ.IsChartOf P) (chZ : χ'.IsChartOf (rotate Zs))
    (hf : χ.period = f) (aligned : span χ.D * f = D)
    (i0 : 0 < i) (ij : i < j) (zf : i + j < f) (zs : i + j < s) (sD : s < D) (in' : i ≤ n)
    {φ : PowerSeries HField} {W : ℕ → ℕ → HField}
    (pN : p ∣ N) (Dp : D ∣ p) (two : 2 * D ≤ p)
    (hD : D = periodLCM (fun v => listPeriod (W v)) n)
    (low : ∀ k < D, uA C.pair.left k = uA C.pair.right k)
    (φ0 : constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (periodP : ∀ v b, W v (b + p) = W v b)
    (strict : ∀ a b, a + b < N → substXY φ (ent C.pair.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (minimum : MinWeight (carrierList (substXY φ (ent C.pair.xM)) N) W n p)
    (forbid : ∀ k, 0 < k → k ≤ i → ¬ periodLCM (fun v => listPeriod (W v)) (n - k) ∣ k)
    (early : ∀ k, 0 < k → k < s → coeff k (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) = 0)
    (top : coeff s (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) ≠ 0)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (units : ∀ k < s, coeff k (wS C.left) = coeff k (wS C.pair.left)) :
    ent C.pair.turn.xM (D + i) (N - (D - j)) =
      ent C.pair.turn.xM (f + i) (N - (f - j)) := by
  let h := C.pair
  let Z : Coequal P Zs D := Induction.CapRead.capPair C
  let K : Coequal P (rotate Zs) D := (cap_input C).1
  have f3 : 3 < f := by omega
  have hf' : χ'.period = f := by rw [← hf]; exact congrArg MarkedInner.period mark
  obtain ⟨C', hp'⟩ := final_neutral_grade_three_opposite_caps C low
  obtain ⟨sp, J2, _, _⟩ := chart_numbers hχ chP hf
  have sp' := (chart_numbers hχ' chZ hf').1
  rw [K.span_left] at sp
  rw [K.span_right, mark] at sp'
  have sizes : span χ'.D = span χ.D :=
    Nat.eq_of_mul_eq_mul_right (by omega) (show span χ'.D * f = span χ.D * f by omega)
  let ψ := χ'.rotate
  have hψ : ψ.IsProperLegal := hχ'.rotate
  have ψreal : ψ.IsChartOf Zs := by
    simpa only [rotate_rotate] using TwoRoots.chart_rotate hχ' chZ
  have hψf : ψ.period = f := by
    change χ'.ω.rotate.period = (f : ℤ)
    rw [MarkedInner.period_rotate]
    exact hf'
  have szψ : span ψ.D = span χ.D := by change span (rotate χ'.D) = _; rw [span_rotate, sizes]
  have ψalign : span ψ.D * f = D := by rw [szψ, aligned]
  have turnW : ψ.ω = χ.ω.rotate := congrArg MarkedInner.rotate mark
  have width : χ.ω.width = 0 := by omega
  have Jf : 2 * f ≤ D := aligned ▸ Nat.mul_le_mul_right f J2
  have DN : D < N := by have := C.room; omega
  have pLe : p ≤ N := Nat.le_of_dvd (by omega) pN
  have Dfit : D + i < N := by omega
  have ce : substXY φ (ent C'.pair.xM) = substXY φ (ent h.xM) := by
    congr 1
    funext a b
    rw [hp', h.rot.ent_swap, h.ent_rot, neg_neg]
  have min' : MinWeight (carrierList (substXY φ (ent C'.pair.xM)) N) W n p := by rwa [ce]
  have strict' : ∀ a b, a + b < N → substXY φ (ent C'.pair.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b := by rwa [ce]
  have lag : IsLag h.left h.right D := ⟨by rw [h.span_left]; omega, fun k hk => (low k hk).symm, C.lag.symm⟩
  have rotLag := lag.rotate h.left h.right h.schur
  have low' : ∀ k < D, uA C'.pair.left k = uA C'.pair.right k := by
    intro k hk
    rw [hp']
    exact rotLag.agree k hk
  let L := span χ.D + 2
  obtain ⟨R, hR⟩ := exists_rowWords (n := L) (by dsimp [L]; omega)
  have hR' := final_neutral_grade_three_row_turn hR
  have L3 : 3 ≤ L := by dsimp [L]; omega
  let A := χ.ω.compose R
  let B := ψ.ω.compose (rotate R)
  let hA : IsConnectedSkew A := hχ.2.2.2.isConnectedSkew_compose hR.1
  let hB : IsConnectedSkew B := hψ.2.2.2.isConnectedSkew_compose hR'.1
  have turn : rotate A = B := by
    change rotate (χ.ω.compose R) = ψ.ω.compose (rotate R)
    rw [turnW]
    exact (MarkedInner.rotate_compose hR.1.2.1 χ.ω).symm
  have spA : span A = L * f := by rw [span_compose_nat hχ.2.2.2 hf hR.1, hR.2.1, width, add_zero]
  have spB : span B = L * f := by rw [← turn, span_rotate, spA]
  let H : Coequal A B (L * f) := ⟨hA, hB, by rw [← turn, cellSchur_rotate], spA⟩
  have unitA : rightUnit hA = uS hB := matched_uS _ _ turn
  have unitB : rightUnit hB = uS hA := matched_uS _ _ (by rw [← turn, rotate_rotate])
  obtain ⟨M, ms, mp, aF, refA⟩ := final_aligned_collar_loaded_heading C pitch hχ chP hf aligned f3
    i0 zf in' L3 hR pN Dp two hD low φ0 φ1 periodP strict minimum forbid
  obtain ⟨M', ms', mp', aG, refB⟩ := final_aligned_collar_loaded_heading C' pitch hψ ψreal hψf ψalign f3
    i0 zf in' L3 hR' pN Dp two hD low' φ0 φ1 periodP strict' min' forbid
  rw [unitA] at refA
  rw [unitB] at refB
  obtain ⟨_, _, phase, _, _, _, _, _⟩ :=
    exists_phases_of_charts pitch hχ hχ rfl chP chP hf C.left C.left rfl
  obtain ⟨_, _, phase', _, _, _, _, _⟩ :=
    exists_phases_of_charts pitch hψ hψ rfl ψreal ψreal hψf C.right C.right rfl
  have lr : span χ.D < L := by dsimp [L]; omega
  have rr : span ψ.D < L := by rw [szψ]; exact lr
  have off : ¬ f ∣ f + i := by
    intro d
    exact Nat.not_dvd_of_pos_of_lt i0 (by omega : i < f)
      (by simpa [show f + i - f = i by omega] using Nat.dvd_sub d (dvd_refl f))
  obtain ⟨⟨α, amin⟩, logA⟩ := collar_strip_read C.left hχ chP hf lr
    (b := f - 2 + j + 1) (I := f + i) (by omega) (by omega) off phase hR
  obtain ⟨⟨β, bmin⟩, logB⟩ := collar_strip_read C.right hψ ψreal hψf rr
    (b := f - 2 + j + 1) (I := f + i) (by omega) (by omega) off phase' hR'
  have ai : ∀ k < f, coeff k (uS C.left)⁻¹ = coeff k (uS hA)⁻¹ := fun k hk => by
    rw [amin k (by omega), ite_eq_right (not_le.mpr hk), sub_zero]
  have bi : ∀ k < f, coeff k (uS C.right)⁻¹ = coeff k (uS hB)⁻¹ := fun k hk => by
    rw [bmin k (by omega), ite_eq_right (not_le.mpr hk), sub_zero]
  have P0 : IsCut P 0 := ⟨by rw [Z.span_left]; omega, heightB_zero _⟩
  have Z0 : IsCut Zs 0 := ⟨by rw [Z.span_right]; omega, heightB_zero _⟩
  have Pc := (final_neutral_grade_three_cap_cuts Z.span_left hχ chP hf aligned).2
  have Zc := (final_neutral_grade_three_cap_cuts Z.span_right hψ ψreal hψf ψalign).2
  let k : Fin (f - 2 + 1) := ⟨i - 1, by omega⟩
  have kv : k.val = i - 1 := rfl
  have jw : j ≤ (f - 2) + 1 := by omega
  have t := final_aligned_collar_cap_tapes (j := j) C (by omega) (by omega) (by omega) k
    (by rw [kv]; omega) P0 Z0 Pc Zc (by omega) sD (by omega) below early top
  have ξ : (gapMask C.left (s := 1) (n := f - 2) (by decide)
      (by simpa using P0) (by rwa [show 1 + (f - 2) = f - 1 by omega])).inverse = M.inverse :=
    inverse_congr ms.symm mp.symm
  have ζ : (gapMask C.right (s := 1) (n := f - 2) (by decide)
      (by simpa using Z0) (by rwa [show 1 + (f - 2) = f - 1 by omega])).inverse = M'.inverse :=
    inverse_congr ms'.symm mp'.symm
  have lm := tape_on_masks ξ k jw (fun d hd => ai d (by omega)) (fun d hd => bi d (by omega))
  have rm := tape_on_masks ζ k jw (fun d hd => bi d (by omega)) (fun d hd => ai d (by omega))
  have tapes : alignedLeadingTape M (uS hA) (uS hB) j k = alignedLeadingTape M' (uS hB) (uS hA) j k :=
    lm.symm.trans (t.trans rm)
  have cancel := final_aligned_collar_paired_endpoint (α := α) (β := β) M M' k (by omega) jw
    (fun d hd => by rw [show f - 2 + 2 = f by omega]; exact amin d hd)
    (fun d hd => by rw [show f - 2 + 2 = f by omega]; exact bmin d hd) tapes
  have fl : 3 * f ≤ L * f := Nat.mul_le_mul_right f L3
  have hinge : ent h.turn.xM (D + i) (N - (D - j)) = ent H.xM (f + i) (L * f - (f - j)) := by
    have right : kernelEntry h.turn.right h.turn.span_right (D + i) (D - j) =
        alignedCutResponse M' M' (uS C.right) (uS C.left) j k := by rwa [hp'] at aG
    rw [array_from_kernel (a := D + i) (b := D - j) h.turn Dfit (by omega) (by omega),
      array_from_kernel (a := f + i) (b := f - j) H (by omega) (by omega) (by omega), right, aF]
    have reA : kernelEntry H.left H.span_left (f + i) (f - j) =
        alignedCutResponse M M (uS hA) (uS hB) j k := (matched_span hA spA rfl _ _).trans refA
    have reB : kernelEntry H.right H.span_right (f + i) (f - j) =
        alignedCutResponse M' M' (uS hB) (uS hA) j k := (matched_span hB spB rfl _ _).trans refB
    rw [reA, reB]
    exact cancel
  have log : logRow Z.left Z.right (f + i) = logRow H.left H.right (f + i) := by
    unfold logRow
    rw [logA, logB]
  have lagCap := (final_cap_input_lag_of_quotient K.left K.right K.span_left K.span_right
    (by omega : 0 < s) sD early top).1.rotate K.left K.right K.schur
  have agree : Agree (i + j) (wS Z.left) (wS H.left) := by
    have u : Agree (i + j) (uS C.left) (uS hA) :=
      forward_agreement (constantCoeff_uS _) (constantCoeff_uS _) (fun k hk => ai k (by omega))
    have v : Agree (i + j) (uS C.right) (uS hB) :=
      forward_agreement (constantCoeff_uS _) (constantCoeff_uS _) (fun k hk => bi k (by omega))
    have r : Agree (i + j) (rightUnit C.left) (uS C.right) := by
      intro k hk
      have a := lagCap.agree k (by omega)
      have ueq : uA (isConnectedSkew_rotate (isConnectedSkew_rotate C.right)) k = uA C.right k := by
        simpa only [SkewExistenceAyb.coeff_uS] using congrArg (coeff k) (rotate_rotate_uS C.right)
      rw [ueq] at a
      rw [rightUnit, SkewExistenceAyb.coeff_uS, SkewExistenceAyb.coeff_uS]
      exact a.symm
    have rv : Agree (i + j) (rightUnit C.left) (rightUnit hA) := fun k hk => by
      rw [unitA]
      exact (r k hk).trans (v k hk)
    exact u.mul rv
  have lowCap (q : ℕ) (fit : f + i + q < D) : ent Z.xM (f + i) q = 0 := by
    have one : ∀ k < 1, coeff k (wS C.left) = coeff k (wS C.pair.left) := by
      intro k hk
      rw [show k = 0 by omega, pair_const, pair_const]
    change ent (Induction.CapRead.capPair C).xM (f + i) q = 0
    rw [show q = D - (D - q) by omega,
      final_large_lag_opposite_entry C (s := 1) (by omega) (Nat.sub_le _ _) (by omega) below one]
    exact below _ _ (by omega)
  have capRoom : D ≤ L * f := aligned ▸ Nat.mul_le_mul_right f lr.le
  have fD : f + i ≤ D := by omega
  have raw : ent Z.xM (f + i) (D - (f + i) + (i + j)) =
      ent H.xM (f + i) (L * f - (f + i) + (i + j)) :=
    final_grade_four_raw_reference Z H (by omega) fD capRoom log agree lowCap
  have ref := final_large_lag_opposite_entry C (i := f + i) (v := f - j)
    (by omega) (by omega) (by omega) below units
  rw [show D - (f + i) + (i + j) = D - (f - j) by omega,
    show L * f - (f + i) + (i + j) = L * f - (f - j) by omega] at raw
  exact hinge.trans (raw.symm.trans ref)

/-- Derive the attached compensator on the original holder, without
selecting another cap or enlarging the measured box. -/
private theorem collar_attached_units {F G P Zs : Diagram} {N p D s : ℕ}
    (C : CapData F G P Zs N D 0) {φ : PowerSeries HField}
    (D0 : 0 < D) (Dp : D < p)
    (low : ∀ k < D, uA C.pair.left k = uA C.pair.right k)
    (φ0 : constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (strict : ∀ a b, a + b < N → substXY φ (ent C.pair.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (sD : s ≤ D)
    (early : ∀ k, 0 < k → k < s → coeff k (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) = 0) :
    ∀ k < s, coeff k (wS C.left) = coeff k (wS C.pair.left) := by
  let h := C.pair
  have DN : D ≤ N := by have := C.room; omega
  obtain ⟨_, last⟩ := small_regular_pivot h D0 DN Dp low C.lag φ0 φ1 strict
  have rect := LagMarker.rect_of_subst h (m := D) (r := D) D0 le_rfl le_rfl DN low φ0 φ1
    (fun i _ hi hiD _ _ => by omega) last
  have rawLast : ∀ b < N - (D + 0), ent h.xM D b = 0 := by
    intro b hb
    exact rect.1 D le_rfl b (by simpa using hb)
  obtain ⟨_, _, _, _, _, _, amp⟩ := cap_input C
  exact final_large_lag_units C sD (amp rawLast).1 early

/-- The small aligned pitches are impossible on the same selected cap
when `L_z` divides both the first positive cap cost and the cap length.
The room for the earlier profiles follows from the genuine strict half
bound, not from a period at the mover. -/
theorem final_aligned_collar_pitch_bounds {F G P Zs : Diagram} {N D f s z : ℕ}
    (C : CapData F G P Zs N D 0) (pitch : PitchStatement)
    {χ χ' : Chart} (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal)
    (mark : χ'.ω = χ.ω) (chP : χ.IsChartOf P) (chZ : χ'.IsChartOf (rotate Zs))
    (hf : χ.period = f) (aligned : span χ.D * f = D)
    (DN : D ∣ N) (s0 : 0 < s) (z0 : 0 < z)
    (early : ∀ k, 0 < k → k < s → coeff k (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) = 0)
    (top : coeff s (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) ≠ 0)
    (below : ∀ i j, i + j < N → ent C.pair.turn.xM i j = 0)
    (units : ∀ k < s, coeff k (wS C.left) = coeff k (wS C.pair.left))
    {W : ℕ → ℕ → HField}
    (read : ∀ v < z, ∀ b, 0 < b → b + v < D → ent C.pair.turn.xM (b + v) (N - b) = -W v b)
    (odd : ∀ v < z, ∀ b, b + v ≤ N → W v b = -W v (N - b - v))
    (positive : ∀ v < z, 0 < listPeriod (W v))
    (growth : ∀ v, 0 < v → v ≤ z → v < periodLCM (fun k => listPeriod (W k)) v)
    (base : listPeriod (W 0) ∣ f)
    (Ls : periodLCM (fun k => listPeriod (W k)) z ∣ s)
    (LD : periodLCM (fun k => listPeriod (W k)) z ∣ D) : z < s ∧ z < f := by
  let L := periodLCM (fun k => listPeriod (W k)) z
  let K : Coequal P (rotate Zs) D := (cap_input C).1
  have zL : z < L := growth z z0 le_rfl
  have LS : L ≤ s := Nat.le_of_dvd s0 Ls
  have half := final_tiny_coequal_first_half K.left K.right K.span_left K.span_right K.schur s0 early top
  have dist := Nat.le_of_dvd (show 0 < D - 2 * L by omega) (Nat.dvd_sub LD (dvd_mul_left L 2))
  refine ⟨by omega, ?_⟩
  by_contra small
  have hf' : χ'.period = f := by rw [← hf]; exact congrArg MarkedInner.period mark
  obtain ⟨sp, _, f2, _⟩ := chart_numbers hχ chP hf
  have sp' := (chart_numbers hχ' chZ hf').1
  rw [K.span_left] at sp
  rw [K.span_right, mark] at sp'
  have outer : span χ'.D = span χ.D :=
    Nat.eq_of_mul_eq_mul_right (by omega) (show span χ'.D * f = span χ.D * f by omega)
  have room : 2 * L + f ≤ D := by omega
  let V (v b : ℕ) := if v < z then W v b else 0
  have eq (v : ℕ) (hv : v < z) : V v = W v := by
    funext b
    simp [V, hv]
  have lc (t : ℕ) (ht : t ≤ z) :
      periodLCM (fun k => listPeriod (V k)) t = periodLCM (fun k => listPeriod (W k)) t := by
    apply Nat.dvd_antisymm
    · apply actual_periodLCM_dvd V
      intro k kt b
      rw [eq k (kt.trans_le ht)]
      exact periodic_of_dvd (listPeriod_periodic (W k)) (period_dvd_periodLCM _ kt) b
    · apply actual_periodLCM_dvd W
      intro k kt b
      rw [← eq k (kt.trans_le ht)]
      exact periodic_of_dvd (listPeriod_periodic (V k)) (period_dvd_periodLCM _ kt) b
  have ref : Reflect V N := by
    intro v b hb
    by_cases hv : v < z
    · rw [eq v hv]
      exact odd v hv b hb
    · simp [V, hv]
  have divides := final_large_lag_earlier_chart_lcm C pitch hχ hχ' mark chP chZ hf outer
    (by omega : z ≤ s) below units (W := V)
    (fun v hv b b0 fit => by rw [eq v hv]; exact read v hv b b0 fit)
    ref (fun v hv => by rw [eq v hv]; exact positive v hv)
    (fun v v0 vz => by rw [lc v vz.le]; exact growth v v0 vz.le)
    (by rw [eq 0 z0]; exact base) (by rw [lc z le_rfl]; exact LD.trans DN)
    (by rw [lc z le_rfl]; exact room) (by rw [lc z le_rfl, aligned]; exact room)
  rw [lc z le_rfl] at divides
  exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega : f < L)) divides

/-- Uniform attached exit for the aligned `K=D` branch. Every strict
half-collar row fits the forbidden-cost prefix: `f ∣ u`, `u>0`, and
`i<z<f` give `i≤u`, hence `z≤n-k` for each `k≤i`.
This uses the measured `z<L_z`, not a new period or a later owner. -/
theorem final_aligned_collar_attached_exit {F G P Zs : Diagram} {N D f p n s z u : ℕ}
    (C : CapData F G P Zs N D 0) (pitch : PitchStatement)
    {χ χ' : Chart} (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal)
    (mark : χ'.ω = χ.ω) (chP : χ.IsChartOf P) (chZ : χ'.IsChartOf (rotate Zs))
    (hf : χ.period = f) (aligned : span χ.D * f = D)
    {φ : PowerSeries HField} {W : ℕ → ℕ → HField}
    (pN : p ∣ N) (Dp : D ∣ p) (two : 2 * D ≤ p)
    (hD : D = periodLCM (fun v => listPeriod (W v)) n)
    (low : ∀ k < D, uA C.pair.left k = uA C.pair.right k)
    (φ0 : constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (periodP : ∀ v b, W v (b + p) = W v b)
    (strict : ∀ a b, a + b < N → substXY φ (ent C.pair.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (minimum : MinWeight (carrierList (substXY φ (ent C.pair.xM)) N) W n p)
    (z0 : 0 < z) (zf : z < f) (zs : z < s) (sD : s < D)
    (early : ∀ k, 0 < k → k < s → coeff k (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) = 0)
    (top : coeff s (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) ≠ 0)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (fu : f ∣ u) (u0 : 0 < u) (nu : n = u + z) (nD : n < D)
    (Lz : z < periodLCM (fun v => listPeriod (W v)) z)
    (current : listPeriod (W z) = D)
    (raw : ∀ b, 0 < b → b + z ≤ N → ent C.pair.turn.xM (b + z) (N - b) = -W z b)
    (odd : ∀ b, b + z ≤ N → W z b = -W z (N - b - z)) (zeroProbe : W z u = W z 0) : False := by
  have hf' : χ'.period = f := by rw [← hf]; exact congrArg MarkedInner.period mark
  obtain ⟨sp, J2, _, _⟩ := chart_numbers hχ chP hf
  have sp' := (chart_numbers hχ' chZ hf').1
  have PD : span P = D := by simpa using C.capF.span_P
  have ZD : span (rotate Zs) = D := by rw [span_rotate]; simpa using C.capGs.span_P
  rw [PD] at sp
  rw [ZD, mark] at sp'
  have outer : span χ'.D = span χ.D :=
    Nat.eq_of_mul_eq_mul_right (by omega) (show span χ'.D * f = span χ.D * f by omega)
  have gap : 2 * f ≤ D := aligned ▸ Nat.mul_le_mul_right f J2
  have DN := Dp.trans pN
  have pLe := Nat.le_of_dvd (by have := C.room; omega : 0 < N) pN
  have units := collar_attached_units C (by omega) (by omega) low φ0 φ1 strict sD.le early
  have uLarge := Nat.le_of_dvd u0 fu
  apply final_short_direct_physical_collar_exit (z := z) C pitch hχ hχ' mark chP chZ hf outer aligned DN
    (by omega) gap fu z0 zf zs u0 (by omega) below units current raw odd zeroProbe
  intro i i0 i2
  have forbid (k : ℕ) (k0 : 0 < k) (ki : k ≤ i) :
      ¬ periodLCM (fun v => listPeriod (W v)) (n - k) ∣ k := fun e =>
    (Nat.not_dvd_of_pos_of_lt k0 (by omega : k < periodLCM (fun v => listPeriod (W v)) z))
      ((periodLCM_mono _ (by omega : z ≤ n - k)).trans e)
  have cross := final_aligned_collar_ambient_crossing (i := i) (j := z - i)
    C pitch hχ hχ' mark chP chZ hf aligned i0 (by omega) (by omega) (by omega) sD (by omega)
    pN Dp two hD low φ0 φ1 periodP strict minimum forbid early top below units
  simpa only [show D - (z - i) = D - z + i by omega, show f - (z - i) = f - z + i by omega] using cross

/-- The measured-data version of the attached exit: the two cutoffs are
derived from the very same selected first cap cost. Only grades below
`z` are needed for its pitch check; the current raw read and zero probe
are those used by the physical collar. -/
theorem final_aligned_collar_attached_exit_of_measured_prefix {F G P Zs : Diagram} {N D f p n s z u : ℕ}
    (C : CapData F G P Zs N D 0) (pitch : PitchStatement)
    {χ χ' : Chart} (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal)
    (mark : χ'.ω = χ.ω) (chP : χ.IsChartOf P) (chZ : χ'.IsChartOf (rotate Zs))
    (hf : χ.period = f) (aligned : span χ.D * f = D)
    {φ : PowerSeries HField} {W : ℕ → ℕ → HField}
    (pN : p ∣ N) (Dp : D ∣ p) (two : 2 * D ≤ p)
    (hD : D = periodLCM (fun v => listPeriod (W v)) n)
    (low : ∀ k < D, uA C.pair.left k = uA C.pair.right k)
    (φ0 : constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (periodP : ∀ v b, W v (b + p) = W v b)
    (strict : ∀ a b, a + b < N → substXY φ (ent C.pair.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (minimum : MinWeight (carrierList (substXY φ (ent C.pair.xM)) N) W n p)
    (z0 : 0 < z) (s0 : 0 < s) (su : s ≤ u) (sD : s < D)
    (allowed : periodLCM (fun v => listPeriod (W v)) (n - s) ∣ s)
    (early : ∀ k, 0 < k → k < s → coeff k (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) = 0)
    (top : coeff s (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) ≠ 0)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (fu : f ∣ u) (u0 : 0 < u) (nu : n = u + z) (nD : n < D)
    (earlierRead : ∀ v < z, ∀ b, 0 < b → b + v < D → ent C.pair.turn.xM (b + v) (N - b) = -W v b)
    (earlierOdd : ∀ v < z, ∀ b, b + v ≤ N → W v b = -W v (N - b - v))
    (growth : ∀ v, 0 < v → v ≤ z → v < periodLCM (fun k => listPeriod (W k)) v)
    (base : listPeriod (W 0) ∣ f)
    (current : listPeriod (W z) = D)
    (raw : ∀ b, 0 < b → b + z ≤ N → ent C.pair.turn.xM (b + z) (N - b) = -W z b)
    (odd : ∀ b, b + z ≤ N → W z b = -W z (N - b - z)) (zeroProbe : W z u = W z 0) : False := by
  have units := collar_attached_units C (by omega) (by omega) low φ0 φ1 strict sD.le early
  have ls := (periodLCM_mono (fun v => listPeriod (W v)) (show z ≤ n - s by omega)).trans allowed
  have ld : periodLCM (fun v => listPeriod (W v)) z ∣ D := by
    rw [hD]
    exact periodLCM_mono _ (by omega)
  have positive (v : ℕ) (_ : v < z) : 0 < listPeriod (W v) :=
    listPeriod_pos _ (by omega) (periodP v)
  obtain ⟨zs, zf⟩ := final_aligned_collar_pitch_bounds C pitch hχ hχ' mark chP chZ hf aligned
    (Dp.trans pN) s0 z0 early top below units earlierRead earlierOdd positive growth base ls ld
  exact final_aligned_collar_attached_exit C pitch hχ hχ' mark chP chZ hf aligned
    pN Dp two hD low φ0 φ1 periodP strict minimum z0 zf zs sD early top below
    fu u0 nu nD (growth z z0 le_rfl) current raw odd zeroProbe

end SkewExistenceAyb.CyclicPass
