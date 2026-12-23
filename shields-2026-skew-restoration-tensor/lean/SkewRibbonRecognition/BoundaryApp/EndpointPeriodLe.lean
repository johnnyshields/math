-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/BoundaryApp/EndpointPeriodLe.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/BoundaryApp/EndpointPeriodLe.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/BoundaryApp/EndpointPeriodLe.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.BoundaryApp.EndpointDvd
import SkewRibbonRecognition.Boundary.CrossedCover

/-!
# The endpoint period is at most the shift

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Endpoint cap splices and the genuine
gcd-one exit" (`app:boundary`, `ge:endpoint-splice`): "We claim `g ≤ δ`.  If `g > δ`, every proper
return `k g + σ` or `k g + τ`, `1 ≤ k < m`, lies strictly between `δ` and `H - δ = N`.  [...] An
unmatched ordinary return string therefore has every proper bit equal to one fixed native bit, so
its actual outer is a row or column.  [...] For crossed ordinary roots the only alternative is
aligned holes [...].  Full marked reflection by `ge:ordinary-reflection` makes the chart carried
[...].  Hence `g ≤ δ`."

Let `χ = (D, ω)` be the nonline ordinary or EMPTY lower-FULL chart of `S`, with row phase `σ`, and
let the chart of `T` carry `ω` or `ω*`, with row phase `q`.

* `endpoint_line_of_unaligned`: at `g > δ`, if `σ + δ ≢ q (mod g)` then every source row port lies
  in `(0, N)`, where the shared comparison `ge:eq:splice-shared` reads it as one native bit of `T`; the
  outer is a line.
* `endpoint_shiftAgrees`: if `σ + δ ≡ q (mod g)`, the shared comparison, the seam `X_T(δ) = 0` and
  `X_S(0) = 0` make the one-filled native row words agree under the shift `δ`.  This holds at every
  `δ`.
* `endpoint_carried_of_crossed`: at a crossed pair with aligned holes, `carried_of_agree` makes the
  full mark self-rotational, so the chart of `T` carries `ω` itself.
* `endpointPeriodLe`: `EndpointPeriodLe`.  A carried chart is unaligned since `0 < δ < g`; a crossed
  chart is unaligned or, by the preceding step, carried.

**Differs from the paper's route.**  The aligned crossed case is sent to the carried case through
the self-rotation of the full mark rather than through the reflection `B(z) = C(σ + τ - z)` and a
divisibility; at `g > δ` the carried case is then a line by the same unaligned reading.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison
  SkewRibbonRecognition.Endpoints MarkedInner Finset

/-- **`ge:endpoint-splice`, an unmatched return string at `g > δ`.**  If the period exceeds the
shift and the shifted source row phase is not the row phase `q` of the chart of `T`, every source
row port reads one native bit of `T`, and the outer is a line. -/
theorem endpoint_line_of_unaligned {L : LandingData} {n : ℕ} {χ : Chart}
    (ctx : EndpointLowerChart L n χ) (hmix : ¬ χ.ω.case.IsMixed) (hgt : L.δ < χ.period)
    {pX pY qX : ℕ} (hrel : BridgePhases χ.ω pX pY) (hpa : pX ≤ χ.ω.width)
    (capT : PhaseCaps χ.ω.period.toNat (span χ.D) χ.ω.width qX (closedX (childT L)))
    (hal : (pX + L.δ.toNat) % χ.ω.period.toNat ≠ qX) : LineOuter χ.D := by
  obtain ⟨hy, hph, -, -, hχ, -⟩ := ctx
  obtain ⟨hSc, hspS, hSJ, -, -⟩ := childS_words L n hy hph
  obtain ⟨hTc, hspT, hTJ, -, -⟩ := childT_words L n hy hph
  obtain ⟨-, hδ0, -, -⟩ := hy.shiftNat_eq
  have hχp : χ.IsProperLegal := hχ.1
  have hχS : (Chart.mk χ.D χ.ω).IsChartOf (childS L) := hχ.2.1
  set N : ℕ := span L.μ.E with hNdef
  set δN : ℕ := L.δ.toNat with hδN
  have hδc : (δN : ℤ) = L.δ := Int.toNat_of_nonneg hδ0.le
  set g : ℕ := χ.ω.period.toNat with hgdef
  have hgc : ((g : ℕ) : ℤ) = χ.ω.period := hχp.2.2.2.period_toNat_cast
  have hgδ : δN < g := by
    have : (δN : ℤ) < g := by rw [hgc, hδc]; exact hgt
    exact_mod_cast this
  have hδpos : 0 < δN := by omega
  obtain ⟨hNS, -⟩ := chart_bridge_ordinary hχp hmix hχS
  set m := span χ.D with hm
  set a := χ.ω.width with ha
  have hm2 : 2 ≤ m := two_le_span_of_two_le_card hχp.1 hχp.2.1
  have hH : span (childS L) = δN + N := by have := hspS; omega
  have hHT : span (childT L) = δN + N := by have := hspT; omega
  have hHm : δN + N = m * g + a := by rw [← hH]; exact hNS
  have shared : ∀ x : ℕ, 0 < x → x < N → closedX (childS L) x = closedX (childT L) (x + δN) := by
    intro x h0 h1
    rw [closedX_interior h0 (by omega), closedX_interior (by omega) (by omega)]
    have e1 := (hSJ (x : ℤ) (by omega) (by omega)).2
    have e2 := (hTJ (x : ℤ) (by omega) (by omega)).2
    have e3 : ((x + δN : ℕ) : ℤ) = (x : ℤ) + L.δ := by push_cast; omega
    rw [e1, e3, ← e2]
  have hmod : ∀ j, (j * g + pX + δN) % g = (pX + δN) % g := fun j => by
    rw [show j * g + pX + δN = pX + δN + j * g by ring, Nat.add_mul_mod_self_right]
  -- every source port lies in `(0, N)`
  have hport : ∀ j ∈ Ico 1 m, 0 < j * g + pX ∧ j * g + pX < N := by
    intro j hj
    obtain ⟨hj1, hjm⟩ := mem_Ico.1 hj
    have h1 : 1 * g ≤ j * g := Nat.mul_le_mul_right g hj1
    have h2 : (j + 1) * g ≤ m * g := Nat.mul_le_mul_right g (by omega)
    rw [Nat.add_mul, one_mul] at h2
    omega
  set b := closedX (childS L) (1 * g + pX) with hbdef
  have hbin : b = 0 ∨ b = 1 := closedX_binary hSc _ (by
    have := hport 1 (mem_Ico.2 ⟨le_rfl, by omega⟩); omega)
  have hall : ∀ j ∈ Ico 1 m, closedX (childS L) (j * g + pX) = b := by
    intro j hj
    have p1 := hport j hj
    have p2 := hport 1 (mem_Ico.2 ⟨le_rfl, by omega⟩)
    rw [hbdef, shared _ p1.1 p1.2, shared _ p2.1 p2.2]
    exact capT.word.native_eq (by omega) (by omega) (by rw [hmod j, hmod 1])
      (by rw [hmod j]; exact hal)
  have hp := fun j (hj : j ∈ Ico 1 m) => port_closedX hχp hmix hχS hrel (j := j)
    (by have := mem_Ico.1 hj; omega)
  rcases (show χ.ω.case = .a ∨ χ.ω.case = .b by
      cases h : χ.ω.case with
      | a => exact Or.inl rfl
      | b => exact Or.inr rfl
      | c => exact absurd (by rw [h]; exact Or.inl rfl) hmix
      | d => exact absurd (by rw [h]; exact Or.inr rfl) hmix) with hca | hcb
  · exact line_of_const hχp.1 hm2 hbin
      (Or.inl fun j hj => by rw [← (hp j hj).1 hca]; exact hall j hj)
  · refine line_of_const hχp.1 hm2 (b := 1 - b) (by rcases hbin with h | h <;> simp [h])
      (Or.inr fun j hj => ?_)
    have := (hp j hj).2 hcb
    rw [hall j hj] at this; linarith

/-- **Aligned holes at the endpoint.**  If the shifted source row phase is the row phase `q` of the
chart of `T`, the one-filled native row words agree under the shift `δ`: on `(0, g)` by the shared
comparison, at `0` by `X_S(0) = 0` and the seam `X_T(δ) = 0`. -/
theorem endpoint_shiftAgrees {L : LandingData} {n : ℕ} {χ : Chart}
    (ctx : EndpointLowerChart L n χ) (hmix : ¬ χ.ω.case.IsMixed) {pX qX : ℕ}
    (hpa : pX ≤ χ.ω.width)
    (capT : PhaseCaps χ.ω.period.toNat (span χ.D) χ.ω.width qX (closedX (childT L)))
    (hal : (pX + L.δ.toNat) % χ.ω.period.toNat = qX) :
    ShiftAgrees χ.ω.period.toNat L.δ.toNat (filledNative (closedX (childS L)) pX 1)
      (filledNative (closedX (childT L)) qX 1) := by
  obtain ⟨hy, hph, -, -, hχ, -⟩ := ctx
  obtain ⟨hSc, hspS, hSJ, -, -⟩ := childS_words L n hy hph
  obtain ⟨hTc, hspT, hTJ, -, hB_δ⟩ := childT_words L n hy hph
  obtain ⟨-, hδ0, hδv, hvr⟩ := hy.shiftNat_eq
  have hχp : χ.IsProperLegal := hχ.1
  have hχS : (Chart.mk χ.D χ.ω).IsChartOf (childS L) := hχ.2.1
  have hNJ := span_E_nat (⟨L.legal, hy.nonempty⟩ : L.μ.IsLegalNonempty)
  have hrc := L.legal.period_toNat_cast
  set N : ℕ := span L.μ.E with hNdef
  set δN : ℕ := L.δ.toNat with hδN
  have hδc : (δN : ℤ) = L.δ := Int.toNat_of_nonneg hδ0.le
  set g : ℕ := χ.ω.period.toNat with hgdef
  have hgc : ((g : ℕ) : ℤ) = χ.ω.period := hχp.2.2.2.period_toNat_cast
  have hg0 : 0 < g := by have := hχp.2.2.2.period_pos; omega
  obtain ⟨hNS, -⟩ := chart_bridge_ordinary hχp hmix hχS
  set m := span χ.D with hm
  set a := χ.ω.width with ha
  have hm2 : 2 ≤ m := two_le_span_of_two_le_card hχp.1 hχp.2.1
  have hH : span (childS L) = δN + N := by have := hspS; omega
  have hHT : span (childT L) = δN + N := by have := hspT; omega
  have hHm : δN + N = m * g + a := by rw [← hH]; exact hNS
  have h2g : 2 * g ≤ m * g := Nat.mul_le_mul_right g hm2
  have hδN : δN < N := by omega
  have hgN : g < N + δN := by omega
  have shared : ∀ x : ℕ, 0 < x → x < N → closedX (childS L) x = closedX (childT L) (x + δN) := by
    intro x h0 h1
    rw [closedX_interior h0 (by omega), closedX_interior (by omega) (by omega)]
    have e1 := (hSJ (x : ℤ) (by omega) (by omega)).2
    have e2 := (hTJ (x : ℤ) (by omega) (by omega)).2
    have e3 : ((x + δN : ℕ) : ℤ) = (x : ℤ) + L.δ := by push_cast; omega
    rw [e1, e3, ← e2]
  have hag : a < g := by
    by_cases hW : χ.ω.W = ∅
    · rw [ha, MarkedInner.width_eq_zero_of_eq_empty hW]; exact hg0
    · have := (show χ.ω.IsLegalNonempty from
        ⟨hχp.2.2.2, Finset.nonempty_iff_ne_empty.mpr hW⟩).width_lt_period
      have h2 : ((a : ℕ) : ℤ) < (g : ℤ) := by rw [hgc]; exact this
      omega
  intro r hr
  unfold filledNative
  by_cases hrp : r = pX
  · subst hrp; simp only [hal, ↓reduceIte]
  simp only [hrp, ↓reduceIte]
  have hne : (r + δN) % g ≠ qX := by
    intro h
    apply hrp
    have h1 : r % g = pX % g := Nat.ModEq.add_right_cancel' δN (by unfold Nat.ModEq; rw [h, hal])
    rwa [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (by omega)] at h1
  simp only [hne, ↓reduceIte]
  have hres : ((r + δN) % g) % g = (r + δN) % g := Nat.mod_mod _ _
  have hrlt := Nat.mod_lt (r + δN) hg0
  have hle : r + δN ≤ m * g + a := by omega
  rw [capT.word.native_eq (by omega) hle hres (by rw [hres]; exact hne)]
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · rw [closedX_zero, zero_add, closedX_interior (by omega) (by omega)]
    have := hB_δ; rw [← hδc] at this; exact this
  · exact (shared r hr0 (by omega)).symm

/-- **Aligned crossed holes make the chart carried.**  At a crossed chart of `T` whose row holes are
aligned with those of `S` under the shift, the full mark is self-rotational
(`ge:ordinary-reflection`, `carried_of_agree`), so the chart of `T` carries `ω` itself. -/
theorem endpoint_carried_of_crossed {L : LandingData} {n : ℕ} {χ : Chart}
    (ctx : EndpointLowerChart L n χ) (hmix : ¬ χ.ω.case.IsMixed) {A' : Diagram}
    (hA' : IsConnectedSkew A') (hA'2 : 2 ≤ A'.card)
    (hT : (Chart.mk A' χ.ω.rotate).IsChartOf (childT L)) {pX pY : ℕ}
    (hrel : BridgePhases χ.ω pX pY) (hpa : pX ≤ χ.ω.width)
    (capT : PhaseCaps χ.ω.period.toNat (span χ.D) χ.ω.width (χ.ω.width - pY)
      (closedX (childT L)))
    (hal : (pX + L.δ.toNat) % χ.ω.period.toNat = χ.ω.width - pY) :
    (Chart.mk A' χ.ω).IsChartOf (childT L) := by
  have hχp : χ.IsProperLegal := ctx.2.2.2.2.1.1
  have hχS : (Chart.mk χ.D χ.ω).IsChartOf (childS L) := ctx.2.2.2.2.1.2.1
  have hχT : (Chart.mk A' χ.ω.rotate).IsProperLegal := by
    refine ⟨hA', hA'2, ?_, MarkedInner.isLegal_rotate hχp.2.2.2⟩
    change 2 ≤ (SkewGluing.rotate χ.ω.E).card
    rw [SkewGluing.rotate, Finset.card_image_of_injective _ neg_injective]
    exact hχp.2.2.1
  obtain ⟨t, ht⟩ := carried_of_agree hχp hχT hmix hχS hT hrel hal
    (endpoint_shiftAgrees ctx hmix hpa capT hal)
  obtain ⟨u, hu⟩ := hT
  refine ⟨u + -t, ?_⟩
  change childT L = SkewGluing.translate (u + -t) (χ.ω.compose A')
  change childT L = SkewGluing.translate u (χ.ω.rotate.compose A') at hu
  have e : χ.ω.compose A' = SkewGluing.translate t (χ.ω.rotate.compose A') := by
    conv_lhs => rw [ht]
    rw [← MarkedInner.translate_eq_translateBy, MarkedInner.compose_translate]
  rw [hu, e, SkewGluing.translate_translate]
  congr 1; abel

/-- At a carried chart of `T` and `g > δ` the outer is a line. -/
theorem endpoint_carried_line {L : LandingData} {n : ℕ} {χ : Chart}
    (ctx : EndpointLowerChart L n χ) (hmix : ¬ χ.ω.case.IsMixed) (hgt : L.δ < χ.period)
    {A' : Diagram} (hA' : IsConnectedSkew A') (hA'2 : 2 ≤ A'.card)
    (hT : (Chart.mk A' χ.ω).IsChartOf (childT L)) : LineOuter χ.D := by
  obtain ⟨hy, hph, -, -, hχ, -⟩ := id ctx
  obtain ⟨-, hspS, -, -, -⟩ := childS_words L n hy hph
  obtain ⟨-, hspT, -, -, -⟩ := childT_words L n hy hph
  obtain ⟨-, hδ0, -, -⟩ := hy.shiftNat_eq
  have hχp : χ.IsProperLegal := hχ.1
  have hχS : (Chart.mk χ.D χ.ω).IsChartOf (childS L) := hχ.2.1
  have hχT : (Chart.mk A' χ.ω).IsProperLegal := ⟨hA', hA'2, hχp.2.2.1, hχp.2.2.2⟩
  set g : ℕ := χ.ω.period.toNat with hgdef
  have hgc : ((g : ℕ) : ℤ) = χ.ω.period := hχp.2.2.2.period_toNat_cast
  have hg0 : 0 < g := by have := hχp.2.2.2.period_pos; omega
  have hδc : ((L.δ.toNat : ℕ) : ℤ) = L.δ := Int.toNat_of_nonneg hδ0.le
  have hgδ : L.δ.toNat < g := by
    have : ((L.δ.toNat : ℕ) : ℤ) < g := by rw [hgc, hδc]; exact hgt
    exact_mod_cast this
  obtain ⟨hNS, pX, pY, hrel, capS, -⟩ := chart_bridge_ordinary hχp hmix hχS
  obtain ⟨hNT, pX', pY', hrel', capT, -⟩ := chart_bridge_ordinary hχT hmix hT
  obtain ⟨rfl, -⟩ := bridgePhases_unique hmix hrel hrel'
  have hmT : span A' = span χ.D := by
    have h1 : span A' * g + χ.ω.width = span χ.D * g + χ.ω.width := by
      change span (childT L) = span A' * g + χ.ω.width at hNT
      change span (childS L) = span χ.D * g + χ.ω.width at hNS
      omega
    exact Nat.eq_of_mul_eq_mul_right hg0 (Nat.add_right_cancel h1)
  change PhaseCaps g (span A') χ.ω.width pX (closedX (childT L)) at capT
  rw [hmT] at capT
  have hpg : pX < g := by
    have := capS.le
    by_cases hW : χ.ω.W = ∅
    · rw [MarkedInner.width_eq_zero_of_eq_empty hW] at this; omega
    · have := (show χ.ω.IsLegalNonempty from
        ⟨hχp.2.2.2, Finset.nonempty_iff_ne_empty.mpr hW⟩).width_lt_period
      have h2 : ((χ.ω.width : ℕ) : ℤ) < (g : ℤ) := by rw [hgc]; exact this
      omega
  refine endpoint_line_of_unaligned ctx hmix hgt hrel capS.le capT ?_
  intro h
  have h1 : (pX + L.δ.toNat) % g = (pX + 0) % g := by rw [h, add_zero, Nat.mod_eq_of_lt hpg]
  have h2 := Nat.ModEq.add_left_cancel' pX h1
  unfold Nat.ModEq at h2
  rw [Nat.zero_mod, Nat.mod_eq_of_lt hgδ] at h2
  have : 0 < L.δ.toNat := by omega
  omega

/-- **`EndpointPeriodLe`**, `g ≤ δ` (`ge:endpoint-splice`). -/
theorem endpointPeriodLe (L : LandingData) (n : ℕ) : EndpointPeriodLe L n := by
  intro χ ctx hnl hmix
  by_contra hle
  have hgt : L.δ < χ.period := lt_of_not_ge hle
  obtain ⟨hy, hph, -, -, hχ, hT⟩ := id ctx
  have hχp : χ.IsProperLegal := hχ.1
  have hχS : (Chart.mk χ.D χ.ω).IsChartOf (childS L) := hχ.2.1
  obtain ⟨F', ⟨A', hA', hA'2, hQ, hF⟩, u, hu⟩ := hT
  rcases hF with rfl | rfl
  · exact hnl (endpoint_carried_line ctx hmix hgt hA' hA'2 ⟨u, hu⟩)
  · have hTc : (Chart.mk A' χ.ω.rotate).IsChartOf (childT L) := ⟨u, hu⟩
    have hχT : (Chart.mk A' χ.ω.rotate).IsProperLegal := by
      refine ⟨hA', hA'2, ?_, MarkedInner.isLegal_rotate hχp.2.2.2⟩
      change 2 ≤ (SkewGluing.rotate χ.ω.E).card
      rw [SkewGluing.rotate, Finset.card_image_of_injective _ neg_injective]
      exact hχp.2.2.1
    obtain ⟨-, hspS, -, -, -⟩ := childS_words L n hy hph
    obtain ⟨-, hspT, -, -, -⟩ := childT_words L n hy hph
    obtain ⟨-, -, pX, pY, hpX, -, hrel, -, -, -, capT, -⟩ :=
      crossed_words hχp hχT hmix hχS hTc (by omega)
    by_cases hal : (pX + L.δ.toNat) % χ.ω.period.toNat = χ.ω.width - pY
    · exact hnl (endpoint_carried_line ctx hmix hgt hA' hA'2
        (endpoint_carried_of_crossed ctx hmix hA' hA'2 hTc hrel hpX capT hal))
    · exact hnl (endpoint_line_of_unaligned ctx hmix hgt hrel hpX capT hal)

end SkewRibbonRecognition
