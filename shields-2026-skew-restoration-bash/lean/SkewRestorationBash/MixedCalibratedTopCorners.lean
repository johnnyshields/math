/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.MixedCalibratedPrivate
import SkewRestorationBash.OrdinaryNoTailsCorners
import SkewRestorationBash.OrdinaryNoTailsGauge
import SkewRestorationBash.OrdinaryNoTailsPanelAffine

/-!
# Actual mixed top corners at an asymmetric stride

The literal marked heads determine their physical full-width corners before
any cap normalizer is identified. A true intermediate square cut gives no
spanning corner; otherwise the corner contains the actual intrinsic monic.
The two reflected native bits determine the ordered pair of observations.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)
open SkewRibbonPeriod (betaX betaY)

/-- The full literal head read at the original driver. A nonspanning head
has a real square cut separating its two extreme matrix seats. The spanning
alternative carries all of its actual boundary flags, not an equal whole. -/
inductive MixedNativeHeadRead {n : ℕ} (D : NoTailRead n) (a w : ℕ) : Option Diagram → Prop
  | spanning {U : Diagram} (hU : IsConnectedSkew U) (hs : span U = w)
      (hWords : ∀ k : ℕ, k ≤ w → Xw D.diagram ((a + k : ℕ) : ℤ) = Xw U k ∧
        Yw D.diagram ((a + k : ℕ) : ℤ) = Yw U k) : MixedNativeHeadRead D a w (some U)
  | split {b : ℕ} (ha : a < b) (hb : b ≤ a + w)
      (hCut : HasPhysicalSquareCutBefore D.diagram b) : MixedNativeHeadRead D a w none

private theorem mixed_driver_eq_normalized_top {n a w : ℕ} (D : NoTailRead n)
    (h : a + (w + 1) ≤ n + 1) :
    noTailConnection D a w 0 = D.Q (strideWindow h 0) (strideWindow h (Fin.last w)) := by
  have ha : a < n + 1 := by omega
  have hw : a + w < n + 1 := by omega
  let u : Fin (n + 1) := ⟨a + w, hw⟩
  have he : noTailConnection D a w 0 =
      columnCoefficients (D.Q *ᵥ Pi.single u 1) (a + 0) := dite_eq_left hw
  have hfirst : strideWindow h (0 : Fin (w + 1)) = ⟨a, ha⟩ :=
    Fin.ext (Nat.add_zero a)
  have hlast : strideWindow h (Fin.last w) = u := Fin.ext rfl
  rw [he, add_zero, ordinary_stride_driver_constant D.Q u ha, hfirst, hlast]

/-- The corner of a true native head in the common physical field. A vacancy
here is absence of a spanning connection, not absence of marked flags. -/
noncomputable def mixedNativeCorner : Option Diagram → CohField
  | none => 0
  | some U => -(noTailPanelMonic (cellProfile U).2)⁻¹

/-- Evaluate the actual original normalized top seat from a complete native
head read. Neither direction of the assertion needs a native cap gauge. -/
theorem mixed_native_head_corner_of_actual {n a w : ℕ} (D : NoTailRead n)
    (hD : IsConnectedSkew D.diagram) (ha : 0 < a) (h : a + (w + 1) ≤ n + 1)
    (c₀ : HasPhysicalSquareCutBefore D.diagram a)
    (c₁ : HasPhysicalSquareCutBefore D.diagram (a + (w + 1)))
    {head : Option Diagram} (headRead : MixedNativeHeadRead D a w head) :
    noTailConnection D a w 0 = mixedNativeCorner head := by
  rw [mixed_driver_eq_normalized_top D h]
  cases headRead with
  | spanning hU hs hWords =>
    exact ordinary_no_tail_actual_panel_monic D hD ha h c₀ c₁ hU hs hWords
  | split hL hR cut =>
    exact no_tail_normalized_cut D.diagram D.top cut _ _
      (by change a + 0 < _; omega) (by change _ ≤ a + w; omega)

private theorem mixed_native_spanning_monic {w : ℕ} (hw : 0 < w) {U : Diagram}
    (hU : IsConnectedSkew U) (hspan : span U = w) :
    ∃ α : markedCapLowerField w,
      noTailTopEval w (Polynomial.X - Polynomial.C α) = noTailPanelMonic (cellProfile U).2 := by
  let P := (cellProfile U).2
  have hP : P.xi 0 = (w : ℤ) := by
    change (cellProfile U).2.xi 0 = _
    rw [← SkewRibbonPeriod.span_eq_xi_zero hU, hspan]
  exact ⟨_, (ordinary_no_tail_intrinsic_anchor P hP hw).2⟩

/-- The same observation in the common affine top coordinate. `none` is
preserved literally; a positive component provides its own affine root. -/
theorem mixed_native_head_observed_option {n a w : ℕ} (D : NoTailRead n)
    (hD : IsConnectedSkew D.diagram) (ha : 0 < a) (hw : 0 < w)
    (h : a + (w + 1) ≤ n + 1) (c₀ : HasPhysicalSquareCutBefore D.diagram a)
    (c₁ : HasPhysicalSquareCutBefore D.diagram (a + (w + 1)))
    {head : Option Diagram} (headRead : MixedNativeHeadRead D a w head) :
    ∃ pole : Option (markedCapLowerField w),
      noTailConnection D a w 0 = observedLiveCorner (noTailTopEval w) pole ∧
      (pole = none ↔ head = none) ∧
      (∀ U, head = some U → ∃ α, pole = some α ∧
        noTailTopEval w (Polynomial.X - Polynomial.C α) = noTailPanelMonic (cellProfile U).2) := by
  have hval := mixed_native_head_corner_of_actual D hD ha h c₀ c₁ headRead
  cases headRead with
  | @spanning U hU hspan _ =>
    obtain ⟨α, hα⟩ := mixed_native_spanning_monic hw hU hspan
    refine ⟨some α, ?_, by simp, ?_⟩
    · simpa only [observedLiveCorner, hα, mixedNativeCorner] using hval
    · intro V hV
      have he : U = V := Option.some.inj hV
      subst V
      exact ⟨α, rfl, hα⟩
  | split _ _ _ => exact ⟨none, hval, by simp, by simp⟩

/-- In the original pair of directed reads at one stride, exactly one live
bit gives distinct observed options. The `live` and `zero` data are given in
one physical reading; the other uses the actual turned diagrams. For a
spanning zero, smaller occupied weight, not a change of rank, separates the
connected monics. -/
theorem mixed_calibrated_asymmetric_actual_corners {n a w : ℕ} {H U : Diagram}
    (hH : IsConnectedSkew H) (hU : IsConnectedSkew U)
    (hH₀ : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hH₁ : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (ha : 0 < a) (hw : 0 < w) (h : a + (w + 1) ≤ n + 1)
    (c₀ : HasPhysicalSquareCutBefore H a) (c₁ : HasPhysicalSquareCutBefore H (a + (w + 1)))
    (c₀' : HasPhysicalSquareCutBefore (rotate H) a)
    (c₁' : HasPhysicalSquareCutBefore (rotate H) (a + (w + 1)))
    (z : Option Diagram) (hSmall : ∀ Z, z = some Z → Z.card < U.card)
    (b₀ b₁ : Bool) (hAs : b₀ ≠ b₁)
    (r₀ : MixedNativeHeadRead ⟨H, hH₀⟩ a w (if b₀ then some U else z))
    (r₁ : MixedNativeHeadRead ⟨rotate H, hH₁⟩ a w (if b₁ then some (rotate U) else z.map rotate)) :
    ∃ α β : Option (markedCapLowerField w), α ≠ β ∧
      noTailConnection ⟨H, hH₀⟩ a w 0 = observedLiveCorner (noTailTopEval w) α ∧
      noTailConnection ⟨rotate H, hH₁⟩ a w 0 = observedLiveCorner (noTailTopEval w) β := by
  obtain ⟨α, hα, hα₀, hαS⟩ := mixed_native_head_observed_option ⟨H, hH₀⟩ hH ha hw h c₀ c₁ r₀
  obtain ⟨β, hβ, hβ₀, hβS⟩ := mixed_native_head_observed_option ⟨rotate H, hH₁⟩
    (isConnectedSkew_rotate hH) ha hw h c₀' c₁' r₁
  refine ⟨α, β, ?_, hα, hβ⟩
  intro heq
  have monic_eq {V W : Diagram} {u v : markedCapLowerField w}
      (h₀ : α = some u) (h₁ : β = some v)
      (hV : noTailTopEval w (Polynomial.X - Polynomial.C u) = noTailPanelMonic (cellProfile V).2)
      (hW : noTailTopEval w (Polynomial.X - Polynomial.C v) = noTailPanelMonic (cellProfile W).2) :
      noTailPanelMonic (cellProfile V).2 = noTailPanelMonic (cellProfile W).2 := by
    have h' : u = v := Option.some.inj (h₀.symm.trans (heq.trans h₁))
    subst v
    exact hV.symm.trans hW
  cases b₀ <;> cases b₁
  · contradiction
  · cases z with
    | none =>
      have hn : α = none := hα₀.mpr rfl
      simpa using hβ₀.mp (heq.symm.trans hn)
    | some Z =>
      obtain ⟨u, hu, hZu⟩ := hαS Z rfl
      obtain ⟨v, hv, hUv⟩ := hβS (rotate U) rfl
      have hZ : IsConnectedSkew Z := by cases r₀ with | spanning hZ => exact hZ
      have hs := ordinary_no_tail_same_monic_schur hZ (isConnectedSkew_rotate hU)
        (monic_eq hu hv hZu hUv)
      have hc := card_eq_of_cellSchur_eq hZ (isConnectedSkew_rotate hU) hs
      rw [Chart.card_rotate] at hc
      exact (ne_of_lt (hSmall Z rfl)) hc
  · cases z with
    | none =>
      have hn : β = none := hβ₀.mpr rfl
      simpa using hα₀.mp (heq.trans hn)
    | some Z =>
      obtain ⟨u, hu, hUu⟩ := hαS U rfl
      obtain ⟨v, hv, hZv⟩ := hβS (rotate Z) rfl
      have hZ : IsConnectedSkew (rotate Z) := by cases r₁ with | spanning hZ => exact hZ
      have hs := ordinary_no_tail_same_monic_schur hU hZ (monic_eq hu hv hUu hZv)
      have hc := card_eq_of_cellSchur_eq hU hZ hs
      rw [Chart.card_rotate] at hc
      exact (ne_of_lt (hSmall Z rfl)) hc.symm
  · contradiction

private theorem mixed_top_area_of_flags {U : Diagram} (hU : IsConnectedSkew U) :
    (∑ i ∈ betaX U, i) - (∑ i ∈ betaY U, i) = (U.card : ℤ) := by
  let P := (cellProfile U).2
  change (∑ i ∈ Finset.univ.image P.xi, i) - (∑ i ∈ Finset.univ.image P.zeta, i) = _
  rw [Finset.sum_image (fun a _ b _ h => P.xi_strictAnti.injective h),
    Finset.sum_image (fun a _ b _ h => P.zeta_strictAnti.injective h),
    ← Finset.sum_sub_distrib, SkewRibbonPeriod.card_eq_sum_rows hU, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => P.xi_sub_zeta i

/-- In case (d) the one genuine column move loses exactly `s-t` occupied
cells when the native zero is connected and spanning. -/
theorem mixed_d_spanning_zero_smaller {U Z : Diagram} {s t : ℤ}
    (hU : IsConnectedSkew U) (hZ : IsConnectedSkew Z) (hts : t < s)
    (ht : t ∈ betaY U) (hs : s ∉ betaY U)
    (hRows : betaX Z = betaX U) (hCols : betaY Z = insert s ((betaY U).erase t)) :
    Z.card < U.card := by
  have hW := mixed_top_area_of_flags hU
  have hA := mixed_top_area_of_flags hZ
  have he := Finset.sum_erase_add (betaY U) (fun i : ℤ => i) ht
  rw [hRows, hCols, Finset.sum_insert (fun hm => hs (Finset.mem_of_mem_erase hm))] at hA
  omega

/-- The opposite case moves a genuine row downward by the same amount.
No difference in native ranks is needed for either case. -/
theorem mixed_c_spanning_zero_smaller {U Z : Diagram} {s t : ℤ}
    (hU : IsConnectedSkew U) (hZ : IsConnectedSkew Z) (hts : t < s)
    (hs : s ∈ betaX U) (ht : t ∉ betaX U)
    (hRows : betaX Z = insert t ((betaX U).erase s)) (hCols : betaY Z = betaY U) :
    Z.card < U.card := by
  have hW := mixed_top_area_of_flags hU
  have hA := mixed_top_area_of_flags hZ
  have he := Finset.sum_erase_add (betaX U) (fun i : ℤ => i) hs
  rw [hRows, hCols, Finset.sum_insert (fun hm => ht (Finset.mem_of_mem_erase hm))] at hA
  omega

/-- The asymmetric private return takes the literal calibrated native reads
at one genuine stride. Both marked cuts in each reading, the observed
options, their distinctness and the opposed endpoint scalar are produced,
before the private windows are compared. -/
theorem mixed_asymmetric_private_stationary_of_native_heads
    {ω : MarkedInner} {D H U : Diagram} {s t : ℤ} {n v : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hph : ω.IsPhases s t)
    (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hU : IsConnectedSkew U)
    (hwhole : cellSchur (ω.compose D) = cellSchur H)
    (hSize : n + 1 = span D * ω.period.toNat + ω.width)
    (hv : 0 < v) (hvM : v < span D)
    (hH₀ : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hH₁ : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (z : Option Diagram) (hSmall : ∀ Z, z = some Z → Z.card < U.card)
    (live : ℕ → Bool) (hAs : live v ≠ live (span D - v))
    (r₀ : MixedNativeHeadRead ⟨H, hH₀⟩ (v * ω.period.toNat) ω.width
      (if live v then some U else z))
    (r₁ : MixedNativeHeadRead ⟨rotate H, hH₁⟩ (v * ω.period.toNat) ω.width
      (if live (span D - v) then some (rotate U) else z.map rotate)) :
    MixedPrivateStationary H ω.period.toNat ω.width (span D) := by
  let a := v * ω.period.toNat
  have hF := hω.1.isConnectedSkew_compose hD
  have hw : 0 < ω.width := by
    have h : (1 : ℤ) ≤ (ω.width : ℤ) := hω.width_pos
    omega
  have hpw : ω.width < ω.period.toNat := by
    have h := hω.width_lt_period
    have := hω.1.period_toNat_cast
    change (ω.width : ℤ) < ω.period at h
    omega
  obtain ⟨hspan, cF, cFr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  obtain ⟨cH, cHr⟩ := ordinary_ribbon_mate_grid_cuts hF hH hwhole hspan hpw cF cFr
  have ha : 0 < a := Nat.mul_pos hv (by omega)
  have hB : a + (ω.width + 1) ≤ n + 1 := by
    have hle := Nat.mul_le_mul_right ω.period.toNat (show v + 1 ≤ span D by omega)
    rw [Nat.add_mul, one_mul] at hle
    dsimp [a]
    omega
  obtain ⟨α, β, hne, hα, hβ⟩ := mixed_calibrated_asymmetric_actual_corners hH hU hH₀ hH₁
    ha hw hB (cH.1 v hv hvM.le) (by simpa only [a, Nat.add_assoc] using cH.2 v hvM)
    (cHr.1 v hv hvM.le) (by simpa only [a, Nat.add_assoc] using cHr.2 v hvM)
    z hSmall _ _ hAs r₀ r₁
  have hinj : Function.Injective (noTailTopEval ω.width) :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)
  have hc := mixed_driver_contrast_of_observed_corners _ hinj ⟨H, hH₀⟩
    ⟨rotate H, hH₁⟩ hα hβ hne
  exact mixed_asymmetric_private_stationary_of_original hω hp hph hD hI hH hwhole
    hSize hv hvM hH₀ hH₁ hc

end SkewRestorationBash
