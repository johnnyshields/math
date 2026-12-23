/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCornerDescent.Matrix.OriginalResidueEndpointProfiles
import SkewCornerDescent.Matrix.OriginalHessenbergTops
import SkewGluing.Decoder.Native
import SkewGluing.Lines.Rows
import SkewAreaInduction.ChartDecoding
import SkewAreaInduction.RootTransport
import SkewRestorationBash.MaximalPacketProjection
import SkewRestorationBash.OrdinarySeatGeometry
import SkewRestorationBash.RepeatedPrimeLinks
import SkewRibbonPeriod.Aligned.LiftSection.ResidueCore
import SkewRestorationBash.SelfRotation

/-!
# Protected response readout and native row-probe support

A matched monic residue gives the actual two-ended coframe product throughout
its protected band, not equality of the individual original wholes. The
native row-probe cut comes from composing an actual row with the legal full
mark. The exact support of a shifted spectator then gives the later-column
vanishing required in `rs:regular-high-stencil`.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

section ProtectedReadout

open CornerGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

variable {Y : Diagram} {hY : IsConnectedSkew Y} (c : SelectedCoordinate Y hY)

private theorem laurent_coeff_at_nat {F : Type*} [CommRing F] (f : Polynomial F) (k : ℕ) :
    f.toLaurent.coeff (k : ℤ) = f.coeff k := by
  change (Finsupp.mapDomain (fun s : ℕ => (s : ℤ)) f.toFinsupp.coeff) (k : ℤ) = _
  exact Finsupp.mapDomain_apply_of_injective Nat.cast_injective _ k

/-- `rs:native-pockets`, protected first variation: one matched selected-prime
response supplies the full endpoint-product coefficient whenever the generating
raw is strictly above the selected top. No half-span condition is needed. -/
theorem matched_response_protected_product_coeff {n m : ℕ} (P : Profile n) (Q : Profile m)
    (b d : Option (OriginalSelectedBlocks (hD := hY) P))
    (b' d' : Option (OriginalSelectedBlocks (hD := hY) Q))
    (K : ℕ+)
    (hP : P.xi (originalRowSplitEquiv (hD := hY) P (.inl b)) -
      P.zeta (originalColSplitEquiv (hD := hY) P (.inl d)) = (K : ℤ))
    (hQ : Q.xi (originalRowSplitEquiv (hD := hY) Q (.inl b')) -
      Q.zeta (originalColSplitEquiv (hD := hY) Q (.inl d')) = (K : ℤ))
    (hmatch : c.regularResidue (c.originalLocalResponse P b d) =
      c.regularResidue (c.originalLocalResponse Q b' d')) (k : ℕ)
    (hk : k + (c.top : ℕ) < (K : ℕ)) :
    (c.originalResidueLeftEndpointPolynomial P b d *
        c.originalResidueRightEndpointPolynomial P b d).coeff k =
      (c.originalResidueLeftEndpointPolynomial Q b' d' *
        c.originalResidueRightEndpointPolynomial Q b' d').coeff k := by
  let j : ℕ+ := ⟨(K : ℕ) - k, by omega⟩
  have hj : c.top < j := by change (c.top : ℕ) < (K : ℕ) - k; omega
  have he : (K : ℤ) - (j : ℤ) = (k : ℤ) := by
    change ((K : ℕ) : ℤ) - (((K : ℕ) - k : ℕ) : ℤ) = (k : ℤ)
    omega
  have h := congrArg (residueGeneratorDeriv c.top ⟨j, ne_of_gt hj⟩) hmatch
  rw [c.originalLocalResponse_residue_profile_gradient P b d j hj,
    c.originalLocalResponse_residue_profile_gradient Q b' d' j hj, hP, hQ, he] at h
  simpa only [laurent_coeff_at_nat] using h

/-- The protected coframe product is read directly from actual diagonal packet
matches. The two original indices are not required to have the same response
kind or any common order. -/
theorem matched_diagonal_protected_product_coeff {n m : ℕ} (P : Profile n) (Q : Profile m)
    (i : Fin (originalSelectedCount (hD := hY) P + 1))
    (j : Fin (originalSelectedCount (hD := hY) Q + 1)) (K : ℕ+)
    (htop : originalHessenbergDistance (hD := hY) P i i = (K : ℤ))
    (hmatch : (originalHessenbergDistance (hD := hY) P i i,
        c.regularResidue (c.originalHessenbergResponse P i i)) =
      (originalHessenbergDistance (hD := hY) Q j j,
        c.regularResidue (c.originalHessenbergResponse Q j j))) (k : ℕ)
    (hk : k + (c.top : ℕ) < (K : ℕ)) :
    let b := originalHessenbergRows (hD := hY) P i
    let d := originalHessenbergCols (hD := hY) P i
    let b' := originalHessenbergRows (hD := hY) Q j
    let d' := originalHessenbergCols (hD := hY) Q j
    (c.originalResidueLeftEndpointPolynomial P b d *
        c.originalResidueRightEndpointPolynomial P b d).coeff k =
      (c.originalResidueLeftEndpointPolynomial Q b' d' *
        c.originalResidueRightEndpointPolynomial Q b' d').coeff k := by
  dsimp only
  exact matched_response_protected_product_coeff c P Q _ _ _ _ K htop
    ((congrArg Prod.fst hmatch).symm.trans htop) (congrArg Prod.snd hmatch) k hk

private noncomputable def diagonalTop {n : ℕ} (P : Profile n)
    (i : Fin (originalSelectedCount (hD := hY) P + 1)) : ℤ :=
  originalHessenbergDistance (hD := hY) P i i

private noncomputable def diagonalProduct {n : ℕ} (P : Profile n)
    (i : Fin (originalSelectedCount (hD := hY) P + 1)) : Polynomial (OtherField c.top) :=
  c.originalResidueLeftEndpointPolynomial P (originalHessenbergRows P i)
      (originalHessenbergCols P i) *
    c.originalResidueRightEndpointPolynomial P (originalHessenbergRows P i)
      (originalHessenbergCols P i)

/-- Pick the source index matched to a specified actual mate cap or link.
The selected source is a diagonal of the original complete packet, with the
same top and all protected product coefficients. No order or type is imposed. -/
theorem exists_original_source_protected_probe {n m : ℕ} (P : Profile n) (Q : Profile m)
    (hP : 0 < originalSelectedCount (hD := hY) P)
    (hQ : 0 < originalSelectedCount (hD := hY) Q)
    (hPmax : ∀ A ∈ edgeComponents (diagramInterior P.cells), span A ≤ (c.top : ℕ))
    (hQmax : ∀ A ∈ edgeComponents (diagramInterior Q.cells), span A ≤ (c.top : ℕ))
    (hwhole : P.schur = Q.schur)
    (j : Fin (originalSelectedCount (hD := hY) Q + 1)) (K : ℕ+)
    (htop : diagonalTop Q j = (K : ℤ)) :
    ∃ i : Fin (originalSelectedCount (hD := hY) P + 1),
      diagonalTop P i = (K : ℤ) ∧
      c.regularResidue (c.originalHessenbergResponse P i i) =
        c.regularResidue (c.originalHessenbergResponse Q j j) ∧
      ∀ k : ℕ, k + (c.top : ℕ) < (K : ℕ) →
        (diagonalProduct c P i).coeff k = (diagonalProduct c Q j).coeff k := by
  have hmatch := maximal_original_packet_matching c P Q hP hQ hPmax hQmax hwhole
  have hmem : j ∈ (Finset.univ : Finset (Fin (originalSelectedCount (hD := hY) Q + 1))).val :=
    Finset.mem_univ j
  obtain ⟨i, _, he⟩ := Multiset.exists_mem_of_rel_of_mem (Multiset.rel_flip.mpr hmatch) hmem
  have hp : diagonalTop P i = (K : ℤ) := (congrArg Prod.fst he).trans htop
  exact ⟨i, hp, congrArg Prod.snd he, fun k hk =>
    matched_diagonal_protected_product_coeff c P Q i j K hp he k hk⟩

end ProtectedReadout

section LegalCharts

open SkewGluing SkewAreaInduction

/-- The actual complete word receipt used to chart a strict cap or link. It
keeps the two true endpoints and all fixed slots; the variable slots retain
the original numerator's flags. -/
def NativeForwardWordReceipt (ω : MarkedInner) (D : Diagram) (m : ℕ) (s t : ℤ) : Prop :=
  (span D : ℤ) = m * ω.period + ω.widthZ ∧
    ∀ k : ℤ, 0 ≤ k → k ≤ (span D : ℤ) →
      (k % ω.period ∉ holesB ω.case s t → Xw D k = Xw ω.E (natPos ω.period m k)) ∧
      (k % ω.period ∉ holesA ω.case s t → Yw D k = Yw ω.E (natPos ω.period m k))

/-- A literal native source cap/link is charted at its exact protected span by
the original decoder. The diagram being charted is the physical numerator,
not a diagram with an equal specialized response. -/
theorem native_forward_chart_of_response_words {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : 2 ≤ ω.period) {s t : ℤ} (hph : ω.HasPhases s t) {D : Diagram}
    (hD : IsConnectedSkew D) {m : ℕ} (hm : 2 ≤ m)
    (hwords : NativeForwardWordReceipt ω D m s t) :
    ∃ χ : Chart, χ.ω = ω ∧ span χ.D = m ∧ χ.IsProperLegal ∧ χ.IsChartOf D ∧
      χ.D.card < D.card ∧ χ.ω.E.card < D.card :=
  proper_chart_of_native_words hω hp hph hD hm hwords.1 hwords.2

/-- A chart on the actual strict lower child also gives its complete native
fixed-position restrictions in that chart's own retained orientation. -/
theorem native_forward_words_of_chart {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : 2 ≤ ω.period) {s t : ℤ} (hph : ω.HasPhases s t)
    {A Z : Diagram} (hA : IsConnectedSkew A)
    (hz : ∃ u, Z = SkewGluing.translate u (ω.compose A)) :
    NativeForwardWordReceipt ω Z (span A) s t := by
  obtain ⟨u, rfl⟩ := hz
  have hC := hω.isConnectedSkew_compose hA
  have hspan : span (SkewGluing.translate u (ω.compose A)) = span (ω.compose A) := span_translate u
  refine ⟨?_, ?_⟩
  · rw [hspan]
    exact MarkedInner.span_compose_Z hω hA
  · intro k hk hN
    rw [hspan] at hN
    have hn := hω.compose_native hph hp hA k hk hN
    have hw : Xw (SkewGluing.translate u (ω.compose A)) k = Xw (ω.compose A) k ∧
        Yw (SkewGluing.translate u (ω.compose A)) k = Yw (ω.compose A) k := by
      by_cases hz : k = 0
      · subst k
        simp only [Xw_zero, Yw_zero, and_self]
      · by_cases ht : k = (span (ω.compose A) : ℤ)
        · subst k
          have hs := span_pos hC
          have hst : 1 ≤ (span (SkewGluing.translate u (ω.compose A)) : ℤ) := by rwa [hspan]
          have hx := Xw_span (P := SkewGluing.translate u (ω.compose A)) hst
          have hy := Yw_span (P := SkewGluing.translate u (ω.compose A)) hst
          rw [hspan] at hx hy
          exact ⟨hx.trans (Xw_span hs).symm, hy.trans (Yw_span hs).symm⟩
        · have hk₀ : 1 ≤ k := by omega
          have hk₁ : k < (span (ω.compose A) : ℤ) := by omega
          have ht₁ : k < (span (SkewGluing.translate u (ω.compose A)) : ℤ) := by rwa [hspan]
          rw [Xw_of_mem hk₀ ht₁, Xw_of_mem hk₀ hk₁, Yw_of_mem hk₀ ht₁, Yw_of_mem hk₀ hk₁]
          exact ⟨wordB_translate hC u hk₀ hk₁, wordA_translate hC u hk₀ hk₁⟩
    exact ⟨fun h => hw.1.trans (hn.1 h), fun h => hw.2.trans (hn.2 h)⟩

/-- Use the strict lower package only for an actual child with a genuinely equal
whole. It gives the prescribed oriented mark (or its whole turn) and the exact
coarse span of that orientation. A residue match is deliberately not an input. -/
theorem chart_of_strict_lower_actual_child {n : ℕ} (hJ : JointPackage n)
    {F H : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) (harea : F.card < n + 1) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧
      (ψ.ω = χ.ω ∨ ψ.ω = χ.ω.rotate) ∧ cellSchur ψ.D = cellSchur χ.D ∧
      span ψ.D = span χ.D ∧ ψ.D.card < H.card ∧ ψ.ω.E.card < H.card := by
  have hmem := mem_fiber_of_strict_lower_mate hJ (isConnectedSkew_of_isSourceMinimal hχ)
    hH hs harea hχ
  obtain ⟨H', ⟨A, hA, hA₂, hAs, hform⟩, u, hu⟩ := hmem
  have ht := span_eq_of_cellSchur_eq hA hχ.1.1 hAs
  rcases hform with h | h
  · let ψ : Chart := ⟨A, χ.ω⟩
    have hp : ψ.IsProperLegal := ⟨hA, hA₂, hχ.1.2.2.1, hχ.1.2.2.2⟩
    have hf : ψ.IsChartOf H := ⟨u, hu.trans (congrArg (SkewGluing.translate u) h)⟩
    exact ⟨ψ, hp, hf, Or.inl rfl, hAs, ht, hp.outer_card_lt_of_chartOf hf,
      hp.inner_card_lt_of_chartOf hf⟩
  · let ψ : Chart := ⟨A, χ.ω.rotate⟩
    have hinner : 2 ≤ ψ.ω.E.card := by
      change 2 ≤ (SkewGluing.rotate χ.ω.E).card
      unfold SkewGluing.rotate
      rw [Finset.card_image_of_injective _ neg_injective]
      exact hχ.1.2.2.1
    have hp : ψ.IsProperLegal := ⟨hA, hA₂, hinner, MarkedInner.isLegal_rotate hχ.1.2.2.2⟩
    have hf : ψ.IsChartOf H := ⟨u, hu.trans (congrArg (SkewGluing.translate u) h)⟩
    exact ⟨ψ, hp, hf, Or.inr rfl, hAs, ht, hp.outer_card_lt_of_chartOf hf,
      hp.inner_card_lt_of_chartOf hf⟩

/-- The physical effect of the ordinary/EMPTY surgery on a cap or link:
interior flags in fixed slots are read from the corresponding parent
positions. The phase of the closed endpoints is carried separately. -/
def NativeResponseWordRestriction (ω : MarkedInner) (F Z : Diagram)
    (start : ℤ) (s t : ℤ) : Prop :=
  ∀ k : ℤ, 0 < k → k < (span Z : ℤ) →
    (k % ω.period ∉ holesB ω.case s t → Xw Z k = Xw F (start + k)) ∧
    (k % ω.period ∉ holesA ω.case s t → Yw Z k = Yw F (start + k))

private theorem native_position_closed_top (f : ℤ) {m : ℕ} (hm : 0 < m) {a : ℤ}
    (hf : 0 < f) (ha : 0 ≤ a) : natPos f m ((m : ℤ) * f + a) = f + a := by
  have h : 0 < (m : ℤ) := by exact_mod_cast hm
  have htop : 0 < (m : ℤ) * f + a := by positivity
  have hbound : (m : ℤ) - 1 ≤ ((m : ℤ) * f + a - 1) / f := by
    rw [Int.le_ediv_iff_mul_le hf]
    have hf' : 1 ≤ f := by omega
    nlinarith
  unfold natPos
  rw [ite_eq_right htop.not_ge, min_eq_right hbound]
  ring

/-- Restrict a chart's native closed words to the actual cap or link. This
proves the native receipt at both extreme coordinates rather than imposing
a parent word there. The two possible replaced internal ports need not agree
with the parent; they are excluded by the fixed-slot restriction. -/
theorem native_response_words_of_restriction {ω : MarkedInner}
    {F Z : Diagram} {m n : ℕ} {start s t : ℤ} (hω : ω.IsLegal)
    (hm : 0 < m) (hZ : IsConnectedSkew Z)
    (hs : (span Z : ℤ) = m * ω.period + ω.widthZ)
    (hF : NativeForwardWordReceipt ω F n s t)
    (hstart : 0 ≤ start) (hend : start + span Z ≤ (span F : ℤ))
    (hphase : ∀ k : ℤ, (start + k) % ω.period = k % ω.period)
    (hposition : ∀ k : ℤ, 0 < k → k < (span Z : ℤ) →
      natPos ω.period n (start + k) = natPos ω.period m k)
    (hrestrict : NativeResponseWordRestriction ω F Z start s t) :
    NativeForwardWordReceipt ω Z m s t := by
  refine ⟨hs, ?_⟩
  intro k hk hbound
  by_cases hzero : k = 0
  · subst k
    simp [natPos, Xw_zero, Yw_zero]
  · by_cases htop : k = (span Z : ℤ)
    · subst k
      have hwidth : 0 ≤ ω.widthZ := by unfold MarkedInner.widthZ; positivity
      have hnat : natPos ω.period m (span Z : ℤ) = (span ω.E : ℤ) := by
        rw [hs, native_position_closed_top _ hm hω.period_pos hwidth]
        exact hω.1.span_eq.symm
      rw [hnat, Xw_span (span_pos hZ), Yw_span (span_pos hZ),
        Xw_span (span_pos hω.1.1), Yw_span (span_pos hω.1.1)]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    · have h0 : 0 < k := by omega
      have h1 : k < (span Z : ℤ) := by omega
      have he := hF.2 (start + k) (by omega) (by omega)
      have hr := hrestrict k h0 h1
      rw [hphase k, hposition k h0 h1] at he
      exact ⟨fun h => (hr.1 h).trans (he.1 h), fun h => (hr.2 h).trans (he.2 h)⟩

/-- Restrict a complete native word along a grid-aligned closed interval that
shares the terminal block of its parent. The truncation in `natPos` commutes
with simultaneously removing the same number of initial periods. -/
theorem native_response_words_of_terminal_grid_slice {ω : MarkedInner}
    {F Z : Diagram} {m n j : ℕ} {s t : ℤ} (hω : ω.IsLegal)
    (hm : 0 < m) (hZ : IsConnectedSkew Z) (hn : n = j + m)
    (hs : (span Z : ℤ) = m * ω.period + ω.widthZ)
    (hF : NativeForwardWordReceipt ω F n s t)
    (hrestrict : NativeResponseWordRestriction ω F Z ((j : ℤ) * ω.period) s t) :
    NativeForwardWordReceipt ω Z m s t := by
  let f := ω.period
  let a := (j : ℤ) * f
  have hf : 0 < f := hω.period_pos
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hn' : (n : ℤ) = (j : ℤ) + (m : ℤ) := by exact_mod_cast hn
  have hend : a + span Z = (span F : ℤ) := by
    rw [hs, hF.1, hn']
    dsimp [a, f]
    ring
  apply native_response_words_of_restriction hω hm hZ hs hF ha hend.le _ _ hrestrict
  · intro k
    change (a + k) % f = k % f
    rw [show a + k = k + (j : ℤ) * f by simp [a, add_comm]]
    exact Int.add_mul_emod_self_right k (j : ℤ) f
  · intro k hk _
    change natPos f n (a + k) = natPos f m k
    have hk' : 0 < a + k := by omega
    unfold natPos
    rw [ite_eq_right hk'.not_ge, ite_eq_right hk.not_ge, hn']
    have he : (a + k - 1) / f = (j : ℤ) + (k - 1) / f := by
      rw [show a + k - 1 = (j : ℤ) * f + (k - 1) by dsimp [a]; ring,
        Int.add_ediv_of_dvd_left (dvd_mul_left _ _), Int.mul_ediv_cancel _ hf.ne']
    have hmin (x y : ℤ) : min ((j : ℤ) + x) ((j : ℤ) + y) = (j : ℤ) + min x y := by
      by_cases h : x ≤ y
      · rw [min_eq_left h, min_eq_left (by omega)]
      · rw [min_eq_right (le_of_not_ge h), min_eq_right (by omega)]
    rw [he, show (j : ℤ) + (m : ℤ) - 1 = (j : ℤ) + ((m : ℤ) - 1) by ring, hmin]
    dsimp [a]
    ring

/-- On EMPTY or singleton width, truncation never changes the native position
at a strictly interior site of any grid-aligned cap or link. Thus one need
only verify the actually retained fixed-slot flags of the operated lists;
neither matched numerical response nor a guessed endpoint word is used. -/
theorem native_response_words_of_small_grid_slice {ω : MarkedInner}
    {F Z : Diagram} {m n j : ℕ} {s t : ℤ} (hω : ω.IsLegal)
    (hw : ω.widthZ ≤ 1) (hm : 0 < m) (hZ : IsConnectedSkew Z) (hn : j + m ≤ n)
    (hs : (span Z : ℤ) = m * ω.period + ω.widthZ)
    (hF : NativeForwardWordReceipt ω F n s t)
    (hrestrict : NativeResponseWordRestriction ω F Z ((j : ℤ) * ω.period) s t) :
    NativeForwardWordReceipt ω Z m s t := by
  let f := ω.period
  let a := (j : ℤ) * f
  have hf : 0 < f := hω.period_pos
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hn' : (j : ℤ) + (m : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hend : a + span Z ≤ (span F : ℤ) := by
    rw [hs, hF.1]
    change (j : ℤ) * f + ((m : ℤ) * f + ω.widthZ) ≤ (n : ℤ) * f + ω.widthZ
    nlinarith [mul_le_mul_of_nonneg_right hn' hf.le]
  apply native_response_words_of_restriction hω hm hZ hs hF ha hend _ _ hrestrict
  · intro k
    change (a + k) % f = k % f
    rw [show a + k = k + (j : ℤ) * f by simp [a, add_comm]]
    exact Int.add_mul_emod_self_right k (j : ℤ) f
  · intro k hk hkt
    change natPos f n (a + k) = natPos f m k
    have hk' : 0 < a + k := by omega
    have hdiv : (k - 1) / f ≤ (m : ℤ) - 1 := by
      have hsmall : k - 1 < (m : ℤ) * f := by
        rw [hs] at hkt
        change k < (m : ℤ) * f + ω.widthZ at hkt
        omega
      have hh : (k - 1) / f < (m : ℤ) := (Int.ediv_lt_iff_lt_mul hf).mpr hsmall
      omega
    have he : (a + k - 1) / f = (j : ℤ) + (k - 1) / f := by
      rw [show a + k - 1 = (j : ℤ) * f + (k - 1) by dsimp [a]; ring,
        Int.add_ediv_of_dvd_left (dvd_mul_left _ _), Int.mul_ediv_cancel _ hf.ne']
    unfold natPos
    rw [ite_eq_right hk'.not_ge, ite_eq_right hk.not_ge, he,
      min_eq_left (by omega : (j : ℤ) + (k - 1) / f ≤ (n : ℤ) - 1), min_eq_left hdiv]
    dsimp [a]
    ring

end LegalCharts

section ActualSourceSurgery

open SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

variable {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y} {n : ℕ}

private noncomputable abbrev sourceUpper (P : CornerGluing.Profile n)
    (b : Option (OriginalSelectedBlocks (hD := hY) P)) : ℤ :=
  P.xi (originalRowSplitEquiv (hD := hY) P (.inl b))

private noncomputable abbrev sourceLower (P : CornerGluing.Profile n)
    (d : Option (OriginalSelectedBlocks (hD := hY) P)) : ℤ :=
  P.zeta (originalColSplitEquiv (hD := hY) P (.inl d))

private def sourceAsGluing (P : CornerGluing.Profile n) : SkewGluing.Profile n :=
  ⟨P.r, P.g, P.r_pos, P.g_lt_castSucc, P.g_lt_succ⟩

private theorem source_row_word (P : CornerGluing.Profile n) (k : ℤ)
    (hk : 0 < k) (ht : k < (SkewGluing.span P.cells : ℤ)) :
    k ∈ Set.range P.xi ↔ SkewGluing.Xw P.cells k = 1 := by
  let Q := sourceAsGluing P
  have h := SkewRibbonPeriod.betaX_iff_word Q.isConnectedSkew_cells k
  unfold SkewRibbonPeriod.betaX at h
  rw [SkewGluing.cellProfile_cells Q] at h
  change k ∈ Finset.univ.image P.xi ↔ k = (SkewGluing.span P.cells : ℤ) ∨
    1 ≤ k ∧ k < (SkewGluing.span P.cells : ℤ) ∧ SkewGluing.wordB P.cells k = 1 at h
  rw [SkewGluing.Xw_of_mem (by omega) ht]
  simpa only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range,
    show k ≠ (SkewGluing.span P.cells : ℤ) by omega, false_or,
    show 1 ≤ k by omega, ht] using h

private theorem source_col_word (P : CornerGluing.Profile n) (k : ℤ)
    (hk : 0 < k) (ht : k < (SkewGluing.span P.cells : ℤ)) :
    k ∈ Set.range P.zeta ↔ SkewGluing.Yw P.cells k = 1 := by
  let Q := sourceAsGluing P
  have h := SkewRibbonPeriod.betaY_iff_word Q.isConnectedSkew_cells k
  unfold SkewRibbonPeriod.betaY at h
  rw [SkewGluing.cellProfile_cells Q] at h
  change k ∈ Finset.univ.image P.zeta ↔ k = (0 : ℤ) ∨
    1 ≤ k ∧ k < (SkewGluing.span P.cells : ℤ) ∧ SkewGluing.wordA P.cells k = 1 at h
  rw [SkewGluing.Yw_of_mem (by omega) ht]
  simpa only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range,
    show k ≠ (0 : ℤ) by omega, false_or, show 1 ≤ k by omega, ht] using h

private theorem interior_removed_mem (P : CornerGluing.Profile n)
    (b d : Option (OriginalSelectedBlocks (hD := hY) P))
    (j : OriginalRemainingIndices (hD := hY) P)
    (hlo : sourceLower P d < originalResponseRows P j)
    (hhi : originalResponseCols P j < sourceUpper P b) :
    ∃ l : OriginalResponseInterval (hD := hY) P b d, l.1.1 = j := by
  have hL : originalResponseLowerCut P b < (interiorBlock P j.1.val : ℤ) := by
    by_contra h
    have hh : sourceUpper P b < originalResponseCols P j :=
      originalResponse_incoming_cutoff P b j h
    omega
  have hU : (interiorBlock P j.1.val : ℤ) < originalResponseUpperCut P d := by
    by_contra h
    have hh : originalResponseRows P j < sourceLower P d :=
      originalResponse_outgoing_cutoff P d j h
    omega
  exact ⟨⟨⟨j, hU⟩, hL⟩, rfl⟩

private theorem word_eq_of_iff_one {x y : ℤ} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (h : x = 1 ↔ y = 1) : x = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all

/-- Literal fixed-slot words of an actual operated source cap/link follow from
the original selected flags' two variable phases. All other interior parent
flags are in the pruned inverse interval by the original endpoint zero cuts. -/
theorem actual_source_response_word_restriction (ω : SkewGluing.MarkedInner)
    (P : CornerGluing.Profile n) (b d : Option (OriginalSelectedBlocks (hD := hY) P))
    (hpos : sourceLower P d < sourceUpper P b) (s t : ℤ)
    (hrow : ∀ x : OriginalSelectedBlocks (hD := hY) P,
      (sourceUpper P (some x) - sourceLower P d) % ω.period ∈
        SkewGluing.holesB ω.case s t)
    (hcol : ∀ x : OriginalSelectedBlocks (hD := hY) P,
      (sourceLower P (some x) - sourceLower P d) % ω.period ∈
        SkewGluing.holesA ω.case s t) :
    NativeResponseWordRestriction ω P.cells (originalResponseProfile P b d hpos).cells
      (sourceLower P d) s t := by
  let Q := originalResponseProfile P b d hpos
  let a := sourceLower P d
  have hspan : (SkewGluing.span Q.cells : ℤ) = sourceUpper P b - a := by
    change (CornerGluing.span Q.cells : ℤ) = _
    rw [Q.span_cells_eq_topVar]
    exact original_response_profile_top P b d hpos
  have hlow : 0 ≤ a := P.zeta_nonneg _
  have hu : sourceUpper P b ≤ (SkewGluing.span P.cells : ℤ) := by
    change sourceUpper P b ≤ (CornerGluing.span P.cells : ℤ)
    rw [P.span_cells_eq_topVar, CornerGluing.Profile.topVar_coe]
    exact P.xi_strictAnti.antitone (Fin.zero_le _)
  intro k hk hkQ
  change k < (SkewGluing.span Q.cells : ℤ) at hkQ
  have hkl : a < a + k := by omega
  have hku : a + k < sourceUpper P b := by omega
  have hP₀ : 0 < a + k := by omega
  have hP₁ : a + k < (SkewGluing.span P.cells : ℤ) := hku.trans_le hu
  have hQR := original_response_profile_flag_ranges P b d hpos
  change
    (Set.range (fun i : Fin (Fintype.card (OriginalResponseInterval P b d)) =>
      Q.xi i.succ + a) = Set.range (fun j : OriginalResponseInterval P b d =>
        originalResponseRows P j.1.1)) ∧
    (Set.range (fun i : Fin (Fintype.card (OriginalResponseInterval P b d)) =>
      Q.zeta i.castSucc + a) = Set.range (fun j : OriginalResponseInterval P b d =>
        originalResponseCols P j.1.1)) at hQR
  have hx : k ∈ Set.range Q.xi ↔ k + a ∈
      Set.range (fun i : Fin (Fintype.card (OriginalResponseInterval P b d)) => Q.xi i.succ + a) := by
    constructor
    · rintro ⟨i, he⟩
      revert he
      refine Fin.cases ?_ (fun i he => ?_) i
      · intro he
        change Q.xi 0 = k at he
        have htop : (SkewGluing.span Q.cells : ℤ) = Q.xi 0 := by
          change (CornerGluing.span Q.cells : ℤ) = Q.xi 0
          rw [Q.span_cells_eq_topVar, CornerGluing.Profile.topVar_coe]
        rw [htop, he] at hkQ
        exact (lt_irrefl _ hkQ).elim
      · exact ⟨i, congrArg (· + a) he⟩
    · rintro ⟨i, he⟩
      exact ⟨i.succ, by change Q.xi i.succ + a = _ at he; omega⟩
  have hy : k ∈ Set.range Q.zeta ↔ k + a ∈
      Set.range (fun i : Fin (Fintype.card (OriginalResponseInterval P b d)) =>
        Q.zeta i.castSucc + a) := by
    constructor
    · rintro ⟨i, he⟩
      revert he
      refine Fin.lastCases ?_ (fun i he => ?_) i
      · intro he
        rw [Q.zeta_last] at he
        omega
      · exact ⟨i, congrArg (· + a) he⟩
    · rintro ⟨i, he⟩
      exact ⟨i.castSucc, by change Q.zeta i.castSucc + a = _ at he; omega⟩
  rw [hQR.1] at hx
  rw [hQR.2] at hy
  constructor
  · intro hf
    have hm : k ∈ Set.range Q.xi ↔ a + k ∈ Set.range P.xi := by
      constructor
      · intro hh
        obtain ⟨j, hj⟩ := hx.mp hh
        refine ⟨originalRowSplitEquiv (hD := hY) P (.inr j.1.1), ?_⟩
        rw [originalRowSplitEquiv_removed]
        exact hj.trans (add_comm _ _)
      · rintro ⟨i, hi⟩
        let e := originalRowSplitEquiv (hD := hY) P
        obtain ⟨j, rfl⟩ := e.surjective i
        rcases j with j | j
        · rcases j with _ | x
          · dsimp [e] at hi
            rw [originalRowSplitEquiv_corner] at hi
            have ht : (SkewGluing.span P.cells : ℤ) = P.xi 0 := by
              change (CornerGluing.span P.cells : ℤ) = P.xi 0
              rw [P.span_cells_eq_topVar, CornerGluing.Profile.topVar_coe]
            omega
          · exact (hf (by
              have hh := hrow x
              change (P.xi (e (.inl (some x))) - a) % ω.period ∈ _ at hh
              rw [hi, show a + k - a = k by omega] at hh
              exact hh)).elim
        · change P.xi (originalRowSplitEquiv (hD := hY) P (.inr j)) = a + k at hi
          rw [originalRowSplitEquiv_removed] at hi
          change originalResponseRows P j = a + k at hi
          have hw := original_removed_weak P j
          obtain ⟨l, hl⟩ := interior_removed_mem P b d j (by omega) (by omega)
          apply hx.mpr
          refine ⟨l, ?_⟩
          change originalResponseRows P l.1.1 = _
          exact (congrArg (originalResponseRows P) hl).trans (hi.trans (add_comm _ _))
    change SkewGluing.Xw Q.cells k = SkewGluing.Xw P.cells (a + k)
    have h := (source_row_word Q k hk hkQ).symm.trans
      (hm.trans (source_row_word P (a + k) hP₀ hP₁))
    have hx := SkewGluing.Xw_bit (sourceAsGluing Q).isConnectedSkew_cells hk.le hkQ.le
    have hy := SkewGluing.Xw_bit (sourceAsGluing P).isConnectedSkew_cells hP₀.le hP₁.le
    change SkewGluing.Xw Q.cells k = 0 ∨ SkewGluing.Xw Q.cells k = 1 at hx
    change SkewGluing.Xw P.cells (a + k) = 0 ∨ SkewGluing.Xw P.cells (a + k) = 1 at hy
    exact word_eq_of_iff_one hx hy h
  · intro hf
    have hm : k ∈ Set.range Q.zeta ↔ a + k ∈ Set.range P.zeta := by
      constructor
      · intro hh
        obtain ⟨j, hj⟩ := hy.mp hh
        refine ⟨originalColSplitEquiv (hD := hY) P (.inr j.1.1), ?_⟩
        rw [originalColSplitEquiv_removed]
        exact hj.trans (add_comm _ _)
      · rintro ⟨i, hi⟩
        let e := originalColSplitEquiv (hD := hY) P
        obtain ⟨j, rfl⟩ := e.surjective i
        rcases j with j | j
        · rcases j with _ | x
          · dsimp [e] at hi
            rw [originalColSplitEquiv_corner, P.zeta_last] at hi
            omega
          · exact (hf (by
              have hh := hcol x
              change (P.zeta (e (.inl (some x))) - a) % ω.period ∈ _ at hh
              rw [hi, show a + k - a = k by omega] at hh
              exact hh)).elim
        · change P.zeta (originalColSplitEquiv (hD := hY) P (.inr j)) = a + k at hi
          rw [originalColSplitEquiv_removed] at hi
          change originalResponseCols P j = a + k at hi
          have hw := original_removed_weak P j
          obtain ⟨l, hl⟩ := interior_removed_mem P b d j (by omega) (by omega)
          apply hy.mpr
          refine ⟨l, ?_⟩
          change originalResponseCols P l.1.1 = _
          exact (congrArg (originalResponseCols P) hl).trans (hi.trans (add_comm _ _))
    change SkewGluing.Yw Q.cells k = SkewGluing.Yw P.cells (a + k)
    have h := (source_col_word Q k hk hkQ).symm.trans
      (hm.trans (source_col_word P (a + k) hP₀ hP₁))
    have hx := SkewGluing.Yw_bit (sourceAsGluing Q).isConnectedSkew_cells hk.le hkQ.le
    have hy := SkewGluing.Yw_bit (sourceAsGluing P).isConnectedSkew_cells hP₀.le hP₁.le
    change SkewGluing.Yw Q.cells k = 0 ∨ SkewGluing.Yw Q.cells k = 1 at hx
    change SkewGluing.Yw P.cells (a + k) = 0 ∨ SkewGluing.Yw P.cells (a + k) = 1 at hy
    exact word_eq_of_iff_one hx hy h

open SkewGluing (Chart MarkedInner)

/-- If each actual selected start is on the original grid, the two deleted
flags are in the two variable slots in any grid-aligned response. The greatest
row is placed using the actual selected prime's endpoint distance. -/
theorem actual_source_response_port_phases
    (c : SelectedCoordinate Y hY) (ω : MarkedInner) (P : CornerGluing.Profile n)
    (d : Option (OriginalSelectedBlocks (hD := hY) P)) (s t : ℤ)
    (hwidth : 0 ≤ ω.widthZ) (hperiod : ω.widthZ < ω.period)
    (hB : ω.widthZ ∈ SkewGluing.holesB ω.case s t)
    (hA : (0 : ℤ) ∈ SkewGluing.holesA ω.case s t)
    {j m : ℕ} (hd : sourceLower P d = (j : ℤ) * ω.period)
    (htop : (c.top : ℤ) = (m : ℤ) * ω.period + ω.widthZ)
    (hgrid : ∀ x : OriginalSelectedBlocks (hD := hY) P,
      ∃ q : ℤ, sourceLower P (some x) = q * ω.period) :
    (∀ x : OriginalSelectedBlocks (hD := hY) P,
      (sourceUpper P (some x) - sourceLower P d) % ω.period ∈
        SkewGluing.holesB ω.case s t) ∧
    (∀ x : OriginalSelectedBlocks (hD := hY) P,
      (sourceLower P (some x) - sourceLower P d) % ω.period ∈
        SkewGluing.holesA ω.case s t) := by
  constructor
  · intro x
    obtain ⟨q, hq⟩ := hgrid x
    have hx : sourceUpper P (some x) - sourceLower P (some x) = (c.top : ℤ) := by
      unfold sourceUpper sourceLower
      rw [originalRowSplitEquiv_selected, originalColSplitEquiv_selected]
      exact c.originalSelected_endpoint_distance P x
    have he : sourceUpper P (some x) - sourceLower P d =
        ω.widthZ + (q + (m : ℤ) - j) * ω.period := by
      rw [hd]
      calc
        _ = (sourceUpper P (some x) - sourceLower P (some x)) +
            sourceLower P (some x) - (j : ℤ) * ω.period := by ring
        _ = _ := by rw [hx, hq, htop]; ring
    rw [he, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hwidth hperiod]
    exact hB
  · intro x
    obtain ⟨q, hq⟩ := hgrid x
    rw [hq, hd, ← sub_mul, ← zero_add ((q - (j : ℤ)) * ω.period),
      Int.add_mul_emod_self_right, Int.zero_emod]
    exact hA

/-- Decode the literal operated response at its exact grid span. The required
physical positions are those of the actual endpoint flags, not positions of a
diagram inferred to have the same residue. -/
theorem actual_source_response_native_chart (ω : MarkedInner)
    (hω : ω.IsLegal) (hp : 2 ≤ ω.period) (hw : ω.widthZ ≤ 1)
    {s t : ℤ} (hph : ω.HasPhases s t) (P : CornerGluing.Profile n)
    (b d : Option (OriginalSelectedBlocks (hD := hY) P))
    (hpos : sourceLower P d < sourceUpper P b) {m N j : ℕ}
    (hm : 2 ≤ m) (hn : j + m ≤ N) (hP : NativeForwardWordReceipt ω P.cells N s t)
    (hstart : sourceLower P d = (j : ℤ) * ω.period)
    (hspan : sourceUpper P b - sourceLower P d = (m : ℤ) * ω.period + ω.widthZ)
    (hrow : ∀ x : OriginalSelectedBlocks (hD := hY) P,
      (sourceUpper P (some x) - sourceLower P d) % ω.period ∈
        SkewGluing.holesB ω.case s t)
    (hcol : ∀ x : OriginalSelectedBlocks (hD := hY) P,
      (sourceLower P (some x) - sourceLower P d) % ω.period ∈
        SkewGluing.holesA ω.case s t) :
    let Z := (originalResponseProfile P b d hpos).cells
    ∃ χ : Chart, χ.ω = ω ∧ SkewGluing.span χ.D = m ∧ χ.IsProperLegal ∧ χ.IsChartOf Z ∧
      χ.D.card < Z.card ∧ χ.ω.E.card < Z.card := by
  let Q := originalResponseProfile P b d hpos
  have hZ : SkewGluing.IsConnectedSkew Q.cells := (sourceAsGluing Q).isConnectedSkew_cells
  have hs : (SkewGluing.span Q.cells : ℤ) = (m : ℤ) * ω.period + ω.widthZ := by
    change (CornerGluing.span Q.cells : ℤ) = _
    rw [Q.span_cells_eq_topVar]
    exact (original_response_profile_top P b d hpos).trans hspan
  have hwords := actual_source_response_word_restriction ω P b d hpos s t hrow hcol
  rw [hstart] at hwords
  exact native_forward_chart_of_response_words hω hp hph hZ hm
    (native_response_words_of_small_grid_slice hω hw (by omega) hZ hn hs hP hwords)

/-- The canonical strict-area numerator of any actual diagonal response has a
native forward chart once the selected components have their native start
grid. Its coarse length is greater than the selected prime's coarse length. -/
theorem repeated_source_native_chart
    (c : SelectedCoordinate Y hY) (ω : MarkedInner)
    (hω : ω.IsLegal) (hp : 2 ≤ ω.period) (hw : ω.widthZ ≤ 1)
    {s t : ℤ} (hph : ω.HasPhases s t)
    (hB : ω.widthZ ∈ SkewGluing.holesB ω.case s t)
    (hA : (0 : ℤ) ∈ SkewGluing.holesA ω.case s t)
    (P : CornerGluing.Profile n) (hsel : 0 < originalSelectedCount (hD := hY) P)
    (i : Fin (originalSelectedCount (hD := hY) P + 1))
    {N S : ℕ} (hS : 0 < S) (hP : NativeForwardWordReceipt ω P.cells N s t)
    (htop : (c.top : ℤ) = (S : ℤ) * ω.period + ω.widthZ)
    (hgrid : ∀ x : OriginalSelectedBlocks (hD := hY) P,
      ∃ j : ℕ, sourceLower P (some x) = (j : ℤ) * ω.period) :
    let Z := (repeatedResponseNumerator c P hsel i).cells
    ∃ χ : Chart, χ.ω = ω ∧ S < SkewGluing.span χ.D ∧ χ.IsProperLegal ∧ χ.IsChartOf Z ∧
      χ.D.card < Z.card ∧ χ.ω.E.card < Z.card ∧ Z.card < P.cells.card := by
  let b := originalHessenbergRows (hD := hY) P i
  let d := originalHessenbergCols (hD := hY) P i
  have hk : (c.top : ℤ) < sourceUpper P b - sourceLower P d :=
    c.originalHessenbergDistance_gt_top P hsel i i le_rfl
  have hpos : sourceLower P d < sourceUpper P b := by
    have hh : (0 : ℤ) < (c.top : ℤ) := by exact_mod_cast c.top.pos
    omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, sourceLower P d = (j : ℤ) * ω.period := by
    rcases d with _ | x
    · exact ⟨0, by
        simp only [sourceLower, originalColSplitEquiv_corner, P.zeta_last, Nat.cast_zero, zero_mul]⟩
    · exact hgrid x
  have hselected (x : OriginalSelectedBlocks (hD := hY) P) :
      sourceUpper P (some x) - sourceLower P (some x) = (c.top : ℤ) := by
    unfold sourceUpper sourceLower
    rw [originalRowSplitEquiv_selected, originalColSplitEquiv_selected]
    exact c.originalSelected_endpoint_distance P x
  obtain ⟨u, hu⟩ : ∃ u : ℕ, sourceUpper P b = (u : ℤ) * ω.period + ω.widthZ := by
    rcases b with _ | x
    · refine ⟨N, ?_⟩
      rw [sourceUpper, originalRowSplitEquiv_corner]
      have he : (SkewGluing.span P.cells : ℤ) = P.xi 0 := by
        change (CornerGluing.span P.cells : ℤ) = _
        rw [P.span_cells_eq_topVar, CornerGluing.Profile.topVar_coe]
      exact he.symm.trans hP.1
    · obtain ⟨q, hq⟩ := hgrid x
      refine ⟨q + S, ?_⟩
      rw [Nat.cast_add, add_mul]
      have he := hselected x
      rw [hq, htop] at he
      linarith
  have hfs := hω.period_pos
  have hju : j + S < u := by
    by_contra! h
    have h' : (u : ℤ) ≤ (j : ℤ) + (S : ℤ) := by exact_mod_cast h
    rw [htop, hu, hj] at hk
    nlinarith [mul_le_mul_of_nonneg_right h' hfs.le]
  have huN : u ≤ N := by
    have he : sourceUpper P b ≤ (SkewGluing.span P.cells : ℤ) := by
      change sourceUpper P b ≤ (CornerGluing.span P.cells : ℤ)
      rw [P.span_cells_eq_topVar, CornerGluing.Profile.topVar_coe]
      exact P.xi_strictAnti.antitone (Fin.zero_le _)
    rw [hu, hP.1] at he
    by_contra! hn
    have hn' : (N : ℤ) < (u : ℤ) := by exact_mod_cast hn
    have hmul := mul_lt_mul_of_pos_right hn' hfs
    omega
  let m := u - j
  have hm : S < m := by dsimp [m]; omega
  have hsum : j + m = u := by dsimp [m]; omega
  have hsum' : (j : ℤ) + (m : ℤ) = (u : ℤ) := by exact_mod_cast hsum
  have hs : sourceUpper P b - sourceLower P d = (m : ℤ) * ω.period + ω.widthZ := by
    rw [hu, hj, ← hsum']
    ring
  obtain ⟨hr, hc⟩ := actual_source_response_port_phases c ω P d s t
    hω.2.2.1.1 hω.2.2.1.2 hB hA hj htop (fun x => by
      obtain ⟨q, hq⟩ := hgrid x
      exact ⟨(q : ℤ), hq⟩)
  obtain ⟨χ, hχ, hspan, hlegal, hchart, hout, hin⟩ :=
    actual_source_response_native_chart ω hω hp hw hph P b d hpos (by omega)
      (hsum.le.trans huN) hP hj hs hr hc
  refine ⟨χ, hχ, by simpa only [hspan] using hm, hlegal, ?_, ?_, ?_,
    (repeated_response_numerator c P hsel i).1⟩
  · exact hchart
  · exact hout
  · exact hin

end ActualSourceSurgery

section ActualRowProbe

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField rowPos colPos rowPos_cast colPos_cast)

/-- The row probe with the actual legal marked inner, not a word with stipulated cuts. -/
def nativeRowProbe (ω : MarkedInner) (m : ℕ) : Diagram := ω.compose (rowCells 0 (m : ℤ))

private theorem native_row_probe_connected {ω : MarkedInner} (hω : ω.IsLegal)
    {m : ℕ} (hm : 0 < m) : IsConnectedSkew (nativeRowProbe ω m) :=
  hω.isConnectedSkew_compose (isConnectedSkew_rowCells (by exact_mod_cast hm))

/-- Both genuine cuts in each native period of the literal row-probe chart,
including the final cut. This holds for EMPTY and singleton HH and is uniform
in the width for any legal mark with these native cuts. -/
theorem native_row_probe_physical_cuts {ω : MarkedInner} (hω : ω.IsLegal) (hp : 2 ≤ ω.period)
    {m : ℕ} (hm : 0 < m) :
    let R := nativeRowProbe ω m
    span R = m * ω.period.toNat + ω.width ∧
      OrdinaryRibbonGridCuts R m ω.period.toNat ω.width := by
  let D := rowCells 0 (m : ℤ)
  have hD : IsConnectedSkew D := isConnectedSkew_rowCells (by exact_mod_cast hm)
  have hs : span D = m := SkewMarkedFactor.span_rowCells'
  have hI : SkewRibbonPeriod.interior D = ∅ := by
    apply (SkewRibbonPeriod.interior_eq_empty_iff_card_eq_span hD.1).mpr
    exact (SkewGluing.card_rowCells m).trans hs.symm
  have h := ordinary_ribbon_source_grid_cuts hω hp hD hI
  rw [hs] at h
  exact ⟨h.1, h.2.1⟩

private theorem probe_profile_top {D : Diagram} (hD : IsConnectedSkew D) :
    (cellProfile D).2.xi 0 = (span D : ℤ) := by
  obtain ⟨v, hv⟩ := hD.exists_translate_cells
  have hs : span D = span (cellProfile D).2.cells := (congrArg span hv).trans (span_translate v)
  exact (Profile.span_cells (cellProfile D).2).symm.trans (congrArg (fun k : ℕ => (k : ℤ)) hs.symm)

/-- The complete normalized inverse of a literal row probe, in its own physical
creation gauge. It does not cut, pad, or replace the retained weak submatrix. -/
noncomputable def nativeRowProbeQ {n : ℕ} (R : Diagram)
    (hR : (cellProfile R).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) CohField :=
  (wholePhysicalCoframeCap (cellProfile R).2 hR).normalized

private theorem whole_profile_inv_has_cut {n : ℕ} (R : Diagram)
    (hR : (cellProfile R).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (L : ℕ)
    (hcut : HasPhysicalSquareCutBefore R L) : HasPhysicalInverseCut (nativeRowProbeQ R hR) L := by
  let P := (cellProfile R).2
  let B := profileBetaDiagram P
  let rows := wholeProperRows P hR
  let cols := wholeProperCols P hR
  let C := wholePhysicalCoframeCap P hR
  have hrows (i : Fin (cellProfile R).1) : (rows i).val = rowPos B i := by
    have h := rowPos_cast B i
    change (rowPos B i : ℤ) = wholeProperRowFlags P i - P.zeta (Fin.last _) at h
    rw [P.zeta_last, sub_zero] at h
    exact_mod_cast (whole_proper_row_int P hR i).trans h.symm
  have hcols (i : Fin (cellProfile R).1) : (cols i).val = colPos B i := by
    have h := colPos_cast B i
    change (colPos B i : ℤ) = wholeProperColFlags P i - P.zeta (Fin.last _) at h
    rw [P.zeta_last, sub_zero] at h
    exact_mod_cast (whole_proper_col_int P hR i).trans h.symm
  have he : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) L := by
    intro i
    change (rows i).val < L ↔ (cols i).val < L
    rw [hrows, hcols]
    exact hcut i
  have hv := physical_embedded_inverse_has_cut rows cols (wholeProperInverse P) L he
    (whole_proper_inverse_laws P hR).1 (whole_proper_inverse_laws P hR).2
  change HasPhysicalInverseCut (normalizedInverse C.gauge C.negativeInverse) L
  apply normalized_physical_cut C.gauge
  · intro i j hij
    change Shields.toeplitzLower C.coefficients (n + 1) i j = 0
    rw [Shields.toeplitzLower_apply, ite_eq_right (not_le.mpr (show i.val < j.val from hij))]
  · change HasPhysicalInverseCut C.negativeInverse L
    have hC := physical_coframe_cap_of_embeddings_preserves rows cols (wholeProperInverse P)
      (fun ⟨i, hi⟩ => whole_proper_rows_ne_zero P hR i hi)
      (fun ⟨j, hj⟩ => whole_proper_cols_ne_zero P hR j hj)
      (whole_proper_inverse_laws P hR).1 (whole_proper_inverse_laws P hR).2
    have hemb := hC.2.2
    change C.negativeInverse = embeddedNegativeInverse rows cols (wholeProperInverse P) at hemb
    exact hemb.symm ▸ hv

/-- The physical grid cuts of the actual chart are the one-sided support zeros
of its entire own normalized inverse. -/
theorem native_row_probe_inverse_cuts {ω : MarkedInner} (hω : ω.IsLegal) (hp : 2 ≤ ω.period)
    {m n : ℕ} (hm : 0 < m) (hn : n + 1 = m * ω.period.toNat + ω.width) :
    let R := nativeRowProbe ω m
    let hR : (cellProfile R).2.xi 0 = ((n + 1 : ℕ) : ℤ) := by
      rw [probe_profile_top (native_row_probe_connected hω hm),
        (native_row_probe_physical_cuts hω hp hm).1, hn]
    let Q := nativeRowProbeQ R hR
    (∀ j, 0 < j → j ≤ m → HasPhysicalInverseCut Q (j * ω.period.toNat)) ∧
      (∀ j, j < m → HasPhysicalInverseCut Q (j * ω.period.toNat + ω.width + 1)) := by
  intro R hR Q
  have hcuts := (native_row_probe_physical_cuts hω hp hm).2
  exact ⟨fun j hj hM => whole_profile_inv_has_cut R hR _ (hcuts.1 j hj hM),
    fun j hj => whole_profile_inv_has_cut R hR _ (hcuts.2 j hj)⟩

end ActualRowProbe

section ShiftVanishing

variable {K : Type*} [CommRing K] {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) K
local notation "Vec" => Fin N → K

private theorem cut_action_vanish (Q : Mat) {cut : ℕ} (hQ : HasPhysicalInverseCut Q cut)
    (v : Vec) (hv : ∀ j, j.val < cut → v j = 0) (i : Fin N) (hi : i.val < cut) :
    (Q *ᵥ v) i = 0 := by
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j.val < cut
  · rw [hv j hj, mul_zero]
  · rw [hQ i j hi (le_of_not_gt hj), zero_mul]

private theorem shifted_input_support (v : Vec) {d q : ℕ}
    (hv : ∀ j, j.val < d → v j = 0) (i : Fin N) (hi : i.val < d + q) :
    (ordinaryStrideShift K N q *ᵥ v) i = 0 := by
  simp only [Matrix.mulVec, dotProduct, ordinaryStrideShift, Matrix.of_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h : i.val = j.val + q
  · rw [hv j (by omega), mul_zero]
  · rw [ite_eq_right h, zero_mul]

/-- The genuine `hlater` premise: the row-probe cut and the complete physical
spectator's initial zero segment force zero response at all earlier outputs
for every positive grid shift, even when the shift truncates all input. -/
theorem later_grid_shift_vanish_of_native_probe_cut (Q : Mat) {d p cut : ℕ}
    (hQ : HasPhysicalInverseCut Q cut) (hcut : cut ≤ d + p)
    (v : Vec) (hv : ∀ j, j.val < d → v j = 0) :
    ∀ q, 0 < q → p ∣ q → ∀ i : Fin N, i.val < cut →
      (Q *ᵥ (ordinaryStrideShift K N q *ᵥ v)) i = 0 := by
  intro q hq hp i hi
  have hle := Nat.le_of_dvd hq hp
  exact cut_action_vanish Q hQ _
    (fun j hj => shifted_input_support v hv j (by omega)) i hi

/-- Both exact support receipts for the current native band. The earlier cut
pays the unshifted zero prefix; the next cut pays all shifted spectator inputs.
No assumption is made on the coefficients of the later compensators. -/
theorem native_probe_stencil_support (Q : Mat) (v : Vec) {lo d cut p : ℕ}
    (hleft : HasPhysicalInverseCut Q lo) (hright : HasPhysicalInverseCut Q cut)
    (hlo : lo ≤ d) (hwidth : cut ≤ lo + p) (hv : ∀ j, j.val < d → v j = 0) :
    (∀ i : Fin N, i.val < lo → (Q *ᵥ v) i = 0) ∧
      (∀ q, 0 < q → p ∣ q → ∀ i : Fin N, i.val < cut →
        (Q *ᵥ (ordinaryStrideShift K N q *ᵥ v)) i = 0) :=
  ⟨cut_action_vanish Q hleft v (fun j hj => hv j (hj.trans_le hlo)),
    later_grid_shift_vanish_of_native_probe_cut Q hright (by omega) v hv⟩

/-- Read the cuts of the actual forward row probe in the finite closed child
window, then obtain both support receipts needed by the full-block stencil.
The ambient later columns and the inclusive last child coordinate are retained. -/
theorem native_row_probe_child_stencil_support {M start d lo driver cut p : ℕ}
    (hw : start + (d + 1) ≤ M) (Q : Matrix (Fin M) (Fin M) K)
    (hleft : HasPhysicalInverseCut Q (start + lo))
    (hright : HasPhysicalInverseCut Q (start + cut))
    (v : Fin M → K) (hlo : lo ≤ driver) (hwidth : cut ≤ lo + p)
    (hv : ∀ j, j.val < start + driver → v j = 0) :
    let Qchild := Q.submatrix (strideWindow hw) (strideWindow hw)
    let vc := v ∘ strideWindow hw
    (∀ i : Fin (d + 1), i.val < lo → (Qchild *ᵥ vc) i = 0) ∧
      (∀ q, 0 < q → p ∣ q → ∀ i : Fin (d + 1), i.val < cut →
        (Qchild *ᵥ (ordinaryStrideShift K (d + 1) q *ᵥ vc)) i = 0) := by
  intro Qchild vc
  have hlocal (L : ℕ) (hQ : HasPhysicalInverseCut Q (start + L)) :
      HasPhysicalInverseCut Qchild L := by
    intro i j hi hj
    exact hQ (strideWindow hw i) (strideWindow hw j)
      (by change start + i.val < start + L; omega)
      (by change start + L ≤ start + j.val; omega)
  exact native_probe_stencil_support Qchild vc (hlocal lo hleft) (hlocal cut hright) hlo hwidth
    (fun j hj => hv (strideWindow hw j) (by change start + j.val < start + driver; omega))

/-- Complete regular-high comparison after the exact native directional
normalization identifies the reference prefix with the row-probe prefix.
Only this tested prefix equality is needed; the reference is not assumed to
be cut inside the high child. -/
theorem regular_grid_stencil_of_native_prefix {d p lo driver cut : ℕ}
    (U : (Matrix (Fin (d + 1)) (Fin (d + 1)) K)ˣ) (a : ℕ → K)
    (Qref Qprobe : Matrix (Fin (d + 1)) (Fin (d + 1)) K)
    (v : Fin (d + 1) → K) (hwidth : cut ≤ lo + p) (hlo : lo ≤ driver)
    (hlo' : lo ≤ cut) (hleft : HasPhysicalInverseCut Qprobe lo)
    (hright : HasPhysicalInverseCut Qprobe cut)
    (hU : (U : Matrix (Fin (d + 1)) (Fin (d + 1)) K) = Shields.toeplitzLower a (d + 1))
    (ha : a 0 = 1) (hgrid : ∀ q, 0 < q → a q ≠ 0 → p ∣ q)
    (hv : ∀ j, j.val < driver → v j = 0)
    (hbase : ∀ i : Fin (d + 1), i.val < cut → (Qref *ᵥ v) i = (Qprobe *ᵥ v) i)
    (hshift : ∀ q, 0 < q → p ∣ q → ∀ i : Fin (d + 1), i.val < cut →
      (Qref *ᵥ (ordinaryStrideShift K (d + 1) q *ᵥ v)) i =
        (Qprobe *ᵥ (ordinaryStrideShift K (d + 1) q *ᵥ v)) i) :
    ∀ i : Fin (d + 1), i.val < cut →
      (normalizedInverse U Qref *ᵥ v) i = (Qprobe *ᵥ v) i := by
  obtain ⟨hzero, hlater⟩ := native_probe_stencil_support Qprobe v hleft hright hlo hwidth hv
  have hrefzero (i : Fin (d + 1)) (hi : i.val < lo) : (Qref *ᵥ v) i = 0 :=
    (hbase i (hi.trans_le hlo')).trans (hzero i hi)
  have hreflater q (hq : 0 < q) (hp : p ∣ q) (i : Fin (d + 1)) (hi : i.val < cut) :
      (Qref *ᵥ (ordinaryStrideShift K (d + 1) q *ᵥ v)) i = 0 :=
    (hshift q hq hp i hi).trans (hlater q hq hp i hi)
  intro i hi
  exact (regular_grid_stencil U a Qref v hwidth hU ha hgrid hrefzero hreflater i hi).trans
    (hbase i hi)

end ShiftVanishing

section DirectionalQuotient

open SkewCoframeRigidity.Coframe (CohField)

variable {R K : Type*} [CommSemiring R] [CommRing K] [Algebra R K] {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) K
local notation "Vec" => Fin N → K

/-- If the reference coframes have an exact unit quotient fixed by the
spectator derivation, their complete normalized responses agree on its
physical raw column. Both creation solves retain inverse motion. -/
theorem normalized_direction_eq_of_fixed_quotient (δ : Derivation R K K)
    (Gref Gprobe U : Matˣ) (Pref Pprobe H : Mat) (e : Vec)
    (hG : Gref = Gprobe * U) (hfix : matrixDerivative δ (U : Mat) = 0)
    (hcomm : Commute (Gprobe : Mat) (U : Mat))
    (he : columnDerivative δ e = 0)
    (hPref : matrixDerivative δ Pref = Pref * matrixDerivative δ H * Pref)
    (hPprobe : matrixDerivative δ Pprobe = Pprobe * matrixDerivative δ H * Pprobe)
    (hRref : (Gref : Mat) *ᵥ e = creationColumn Pref H e)
    (hRprobe : (Gprobe : Mat) *ᵥ e = creationColumn Pprobe H e)
    (hHcommref : Commute (Gref : Mat) (matrixDerivative δ H))
    (hHcommprobe : Commute (Gprobe : Mat) (matrixDerivative δ H)) :
    normalizedInverse Gref Pref *ᵥ (matrixDerivative δ H *ᵥ e) =
      normalizedInverse Gprobe Pprobe *ᵥ (matrixDerivative δ H *ᵥ e) := by
  have dref := normalized_creation_column_derivative δ Gref Pref H e
    he hPref hRref hHcommref
  have dprobe := normalized_creation_column_derivative δ Gprobe Pprobe H e
    he hPprobe hRprobe hHcommprobe
  rw [← hRref, column_derivative_mulVec, he, Matrix.mulVec_zero, add_zero,
    Matrix.mulVec_mulVec] at dref
  rw [← hRprobe, column_derivative_mulVec, he, Matrix.mulVec_zero, add_zero,
    Matrix.mulVec_mulVec] at dprobe
  rw [← dref, ← dprobe]
  have hu : Commute Gprobe U := by
    apply Units.ext
    exact hcomm.eq
  have hg : Gref = U * Gprobe := hG.trans hu.eq
  have hd : matrixDerivative δ (Gref : Mat) = (U : Mat) * matrixDerivative δ (Gprobe : Mat) := by
    rw [hg, Units.val_mul, matrix_derivative_mul, hfix, Matrix.zero_mul, zero_add]
  rw [hd, hg]
  have hcancel : (↑U⁻¹ : Mat) * ((U : Mat) * matrixDerivative δ (Gprobe : Mat)) =
      matrixDerivative δ (Gprobe : Mat) := by
    rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  simp only [mul_inv_rev, Units.val_mul, Matrix.mul_assoc, hcancel]

private theorem toeplitz_shifted_column_commute (a b : ℕ → K) (n : ℕ) :
    Commute (Shields.toeplitzLower a (n + 1)) (Shields.toeplitzLower b (n + 1)) := by
  have he (f : ℕ → K) : powerSeriesToeplitz n (PowerSeries.mk f) =
      Shields.toeplitzLower f (n + 1) := by
    change Shields.toeplitzLower (fun k => PowerSeries.coeff k (PowerSeries.mk f)) (n + 1) = _
    simp only [PowerSeries.coeff_mk]
  change Shields.toeplitzLower a (n + 1) * Shields.toeplitzLower b (n + 1) = _
  rw [← he a, ← he b, ← map_mul, ← map_mul, mul_comm]

-- Match the algebra module used by the generic matrix and column derivatives.
noncomputable local instance (priority := 1100) directionalIntModule
    {L : Type*} [CommRing L] [Algebra ℤ L] : Module ℤ L := Algebra.toModule

/-- The fixed quotient criterion for actual physical cap coframes. The
spectator derivative inserts the Toeplitz matrix of the actual raw derivatives,
including zero derivative at the fixed unit. -/
theorem physical_directional_quotient_eq {n : ℕ} (A B : PhysicalCoframeCap n)
    (δ : Derivation ℤ CohField CohField) (u : ℕ → CohField) (hu : u 0 = 1)
    (hquotient : A.gauge = B.gauge * toeplitzGaugeUnit (n + 1) hu)
    (hfix : ∀ k < n + 1, δ (u k) = 0) :
    A.normalized *ᵥ (fun k : Fin (n + 1) => δ (physicalLetters k.val)) =
      B.normalized *ᵥ (fun k : Fin (n + 1) => δ (physicalLetters k.val)) := by
  let U := toeplitzGaugeUnit (n + 1) hu
  let H := physicalRawMatrix (n + 1)
  let e : Fin (n + 1) → CohField := Pi.single 0 1
  let T := matrixDerivative δ H
  have hT : T = Shields.toeplitzLower (fun k => δ (physicalLetters k)) (n + 1) :=
    matrix_derivative_toeplitz_lower δ physicalLetters (n + 1)
  have hv : T *ᵥ e = fun k : Fin (n + 1) => δ (physicalLetters k.val) := by
    rw [hT]
    exact toeplitz_lower_mulVec_first _ n
  have hUfix : matrixDerivative δ (U : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField) = 0 := by
    change matrixDerivative δ (Shields.toeplitzLower u (n + 1)) = 0
    rw [matrix_derivative_toeplitz_lower]
    apply Matrix.ext
    intro i j
    by_cases hij : j.val ≤ i.val
    · rw [Shields.toeplitzLower_apply, ite_eq_left hij,
        hfix _ ((Nat.sub_le _ _).trans_lt i.isLt)]
      rfl
    · rw [Shields.toeplitzLower_apply, ite_eq_right hij]
      rfl
  have hga (C : PhysicalCoframeCap n) :
      (C.gauge : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField) *ᵥ e =
      creationColumn C.negativeInverse H e := by
    change Shields.toeplitzLower C.coefficients (n + 1) *ᵥ e = _
    rw [toeplitz_lower_mulVec_first]
    funext i
    exact dite_eq_left i.isLt
  have hd (C : PhysicalCoframeCap n) :
      matrixDerivative δ C.negativeInverse = C.negativeInverse * T * C.negativeInverse :=
    embedded_negative_inverse_derivative δ C.rowEmbedding C.colEmbedding H C.inverse
      C.raw_mul_inverse C.inverse_mul_raw
  rw [← hv]
  exact normalized_direction_eq_of_fixed_quotient δ A.gauge B.gauge U
    A.negativeInverse B.negativeInverse H e hquotient hUfix
    (toeplitz_shifted_column_commute _ _ n)
    (column_derivative_basis δ 0) (hd A) (hd B) (hga A) (hga B)
    (by change Commute (Shields.toeplitzLower A.coefficients (n + 1)) T
        rw [hT]
        exact toeplitz_shifted_column_commute _ _ _)
    (by change Commute (Shields.toeplitzLower B.coefficients (n + 1)) T
        rw [hT]
        exact toeplitz_shifted_column_commute _ _ _)

/-- The finite coarse equations force the quotient coefficients to be fixed
by a spectator. The row of equations is the actual retained square system;
its inverse is not differentiated with the coefficients frozen. -/
theorem fixed_coarse_solution {I : Type*} [Fintype I] [DecidableEq I]
    (δ : Derivation R K K) (A B : Matrix I I K) (x b : I → K)
    (hBA : B * A = 1) (hsolve : A *ᵥ x = b)
    (hA : ∀ i j, δ (A i j) = 0) (hb : ∀ i, δ (b i) = 0) :
    ∀ i, δ (x i) = 0 := by
  have hM : matrixDerivative δ A = 0 := Matrix.ext hA
  have hB : columnDerivative δ b = 0 := funext hb
  have hv := congrArg (columnDerivative δ) hsolve
  rw [column_derivative_mulVec, hM, Matrix.zero_mulVec, zero_add, hB] at hv
  have hz : columnDerivative δ x = 0 := by
    calc
      _ = B *ᵥ (A *ᵥ columnDerivative δ x) := by
        rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
      _ = 0 := by rw [hv, Matrix.mulVec_zero]
  exact congrFun hz

/-- Values of a physical coarse-grid quotient are constant along the spectator
once its exact retained pivot system is written down. Its constant coefficient
is the fixed unit, and absent variables are actual zeros. -/
theorem fixed_grid_quotient_of_coarse_system {I : Type*} [Fintype I] [DecidableEq I]
    (δ : Derivation R K K) (A B : Matrix I I K) (b : I → K)
    (u : ℕ → K) (grid : I ↪ ℕ) (hu : u 0 = 1)
    (hBA : B * A = 1) (hsolve : A *ᵥ (u ∘ grid) = b)
    (hA : ∀ i j, δ (A i j) = 0) (hb : ∀ i, δ (b i) = 0) {cut : ℕ}
    (hsupp : ∀ k < cut, k = 0 ∨ k ∈ Set.range grid ∨ u k = 0) :
    ∀ k < cut, δ (u k) = 0 := by
  have hfix := fixed_coarse_solution δ A B (u ∘ grid) b hBA hsolve hA hb
  intro k hk
  rcases hsupp k hk with h | ⟨i, rfl⟩ | h
  · rw [h, hu, Derivation.map_one_eq_zero]
  · exact hfix i
  · rw [h, map_zero]

end DirectionalQuotient

end SkewRestorationBash
