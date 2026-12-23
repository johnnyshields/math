/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.ChartReceipt
import SkewRestorationBash.RegularNativeStencil
import SkewAreaInduction.NativeFlagIntervals
import SkewAreaInduction.SingleAnchorRestoration

/-!
# Single-anchor closed-word handoff

The two exterior returns are strict at the true anchor ends. The actual positioned
anchor supplies both closed ends by the classification paper's inheritance lemma.
Native prefix and suffix transport compare actual compositions without equating
the local `natPos` at a partial final period with the parent's `natPos`.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- The fixed native slots on an exterior of the original parent. Slots at the
lower and upper cuts are excluded from the corresponding exterior receipts. -/
def SingleAnchorExteriorWords (ω : MarkedInner) (H : Diagram) (m : ℕ)
    (s t lower upper : ℤ) : Prop :=
  ∀ x : ℤ, 0 ≤ x → x ≤ (span H : ℤ) → (x < lower ∨ upper < x) →
    (x % ω.period ∉ holesB ω.case s t → Xw H x = Xw ω.E (natPos ω.period m x)) ∧
    (x % ω.period ∉ holesA ω.case s t → Yw H x = Yw ω.E (natPos ω.period m x))

private theorem singleAnchor_native_interval {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : 2 ≤ ω.period) {s t : ℤ} (hph : ω.HasPhases s t) {B : Diagram}
    (hB : IsConnectedSkew B) {j k : ℕ} {u : ℤ} (hu₀ : 0 ≤ u)
    (hu : u ≤ (span (ω.compose B) : ℤ)) :
    let x := (j : ℤ) * ω.period + u
    let m := j + span B + k
    (u % ω.period ∉ holesB ω.case s t →
      Xw (ω.compose B) u = Xw ω.E (natPos ω.period m x)) ∧
    (u % ω.period ∉ holesA ω.case s t →
      Yw (ω.compose B) u = Yw ω.E (natPos ω.period m x)) := by
  let m := j + span B + k
  let q := span B + k
  let D := SkewGluing.rowCells 0 (m : ℤ)
  let C := SkewGluing.rowCells 0 (q : ℤ)
  have hBpos := span_pos hB
  have hD : IsConnectedSkew D := SkewGluing.isConnectedSkew_rowCells (by dsimp [m]; omega)
  have hC : IsConnectedSkew C := SkewGluing.isConnectedSkew_rowCells (by dsimp [q]; omega)
  have hDspan : span D = m := SkewMarkedFactor.span_rowCells'
  have hCspan : span C = q := SkewMarkedFactor.span_rowCells'
  have hDj : (span D : ℤ) = (j : ℤ) + span C := by
    rw [hDspan, hCspan]
    dsimp only [m, q]
    push_cast
    ring
  have hCk : (span C : ℤ) = (k : ℤ) + span B := by
    rw [hCspan]
    dsimp only [q]
    push_cast
    ring
  have hsC := MarkedInner.span_compose_Z hω hC
  have hsD : (span (ω.compose D) : ℤ) =
      (j : ℤ) * ω.period + (span (ω.compose C) : ℤ) := by
    rw [MarkedInner.span_compose_Z hω hD, MarkedInner.span_compose_Z hω hC, hDj, add_mul]
    ring
  have hsB := MarkedInner.span_compose_Z hω hB
  have hjp : 0 ≤ (j : ℤ) * ω.period := mul_nonneg (by positivity) hω.period_pos.le
  have hkp : 0 ≤ (k : ℤ) * ω.period := mul_nonneg (by positivity) hω.period_pos.le
  rw [hCk, add_mul] at hsC
  have huC : u ≤ (span (ω.compose C) : ℤ) := by omega
  have huD : u + (j : ℤ) * ω.period ≤ (span (ω.compose D) : ℤ) := by omega
  have hsuf := native_words_suffix hω hph hp hD hC (by positivity : 0 ≤ (j : ℤ)) hDj hu₀ huC
  have hpre := native_words_prefix hω hph hp hC hB (by positivity : 0 ≤ (k : ℤ)) hCk hu₀ hu
  obtain ⟨hX, hY⟩ := hω.compose_native hph hp hD _ (add_nonneg hu₀ hjp) huD
  rw [Int.add_mul_emod_self_right, hDspan] at hX hY
  constructor
  · intro h
    calc
      _ = Xw (ω.compose D) (u + (j : ℤ) * ω.period) :=
        ((hsuf.1 h).trans (hpre.1 h)).symm
      _ = Xw ω.E (natPos ω.period m (u + (j : ℤ) * ω.period)) := hX h
      _ = _ := by rw [add_comm u ((j : ℤ) * ω.period)]
  · intro h
    calc
      _ = Yw (ω.compose D) (u + (j : ℤ) * ω.period) :=
        ((hsuf.2 h).trans (hpre.2 h)).symm
      _ = Yw ω.E (natPos ω.period m (u + (j : ℤ) * ω.period)) := hY h
      _ = _ := by rw [add_comm u ((j : ℤ) * ω.period)]

/-- Glue strict exterior words to the inclusive closed words of the specified
actual anchor. No inequality between either margin and the anchor span is used. -/
theorem single_anchor_words_of_returned_exteriors {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : 2 ≤ ω.period) {s t : ℤ} (hph : ω.HasPhases s t) {H Y B : Diagram}
    (hH : IsConnectedSkew H) (hY : Y ∈ edgeComponents (SkewRibbonPeriod.interior H))
    (hB : IsConnectedSkew B) (hchart : ∃ v, Y = SkewGluing.translate v (ω.compose B))
    {j k : ℕ} (hpos : minContent Y = minContent H + (j : ℤ) * ω.period)
    (hspan : (span H : ℤ) = (↑(j + span B + k) : ℤ) * ω.period + ω.widthZ)
    (hExt : SingleAnchorExteriorWords ω H (j + span B + k) s t
      ((j : ℤ) * ω.period) ((j : ℤ) * ω.period + span Y)) :
    NativeForwardWordReceipt ω H (j + span B + k) s t := by
  refine ⟨hspan, ?_⟩
  intro x hx₀ hx
  let a := (j : ℤ) * ω.period
  by_cases hl : x < a
  · exact hExt x hx₀ hx (Or.inl hl)
  by_cases hr : a + (span Y : ℤ) < x
  · exact hExt x hx₀ hx (Or.inr hr)
  let u := x - a
  have hu₀ : 0 ≤ u := by dsimp only [u]; omega
  have huY : u ≤ (span Y : ℤ) := by dsimp only [u]; omega
  have hxu : a + u = x := by dsimp only [u]; omega
  have huC : u ≤ (span (ω.compose B) : ℤ) := by
    obtain ⟨v, hv⟩ := hchart
    rw [hv, span_translate] at huY
    exact huY
  have hanchor := closed_words_of_positioned_anchor hH hY hpos hu₀ huY
  rw [hxu] at hanchor
  have hown := (native_forward_words_of_chart hω hp hph hB hchart).2 u hu₀ huY
  have hnative := hω.compose_native hph hp hB u hu₀ huC
  have hinterval := singleAnchor_native_interval hω hp hph hB (j := j) (k := k) hu₀ huC
  change (_ → _ = Xw ω.E (natPos ω.period (j + span B + k) (a + u))) ∧
    (_ → _ = Yw ω.E (natPos ω.period (j + span B + k) (a + u))) at hinterval
  rw [hxu] at hinterval
  have hres : x % ω.period = u % ω.period := by
    rw [← hxu, add_comm a u]
    exact Int.add_mul_emod_self_right ..
  rw [hres]
  exact ⟨fun h => hanchor.1.trans ((hown.1 h).trans ((hnative.1 h).symm.trans (hinterval.1 h))),
    fun h => hanchor.2.trans ((hown.2 h).trans ((hnative.2 h).symm.trans (hinterval.2 h)))⟩

/-- The consumer in `rs:single-result` after the literal exterior return. The
chart, its supplements, both occupied-factor bounds, and the prescribed fiber
are for the original specified mate. -/
theorem single_anchor_chart_of_returned_exteriors {n : ℕ} (hJ : JointPackage n)
    {F H Y B : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n + 1) (hH : IsConnectedSkew H)
    {ω : MarkedInner} (hω : ω.IsLegal) (hp : 2 ≤ ω.period) {s t : ℤ} (hph : ω.HasPhases s t)
    (hY : Y ∈ edgeComponents (SkewRibbonPeriod.interior H))
    (hB : IsConnectedSkew B) (hchart : ∃ v, Y = SkewGluing.translate v (ω.compose B))
    {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hpos : minContent Y = minContent H + (j : ℤ) * ω.period)
    (hspan : (span H : ℤ) = (↑(j + span B + k) : ℤ) * ω.period + ω.widthZ)
    (hExt : SingleAnchorExteriorWords ω H (j + span B + k) s t
      ((j : ℤ) * ω.period) ((j : ℤ) * ω.period + span Y)) :
    ∃ ψ : Chart, ψ.ω = ω ∧ span ψ.D = j + span B + k ∧ ψ.IsProperLegal ∧ ψ.IsChartOf H ∧
      (2 ≤ ψ.D.card ∧ ψ.D.card ≤ n) ∧ (2 ≤ ψ.ω.E.card ∧ ψ.ω.E.card ≤ n) ∧
      H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  have hm : 2 ≤ j + span B + k := by omega
  have hw := single_anchor_words_of_returned_exteriors hω hp hph hH hY hB hchart hpos hspan hExt
  exact prescribed_fiber_of_native_words hJ hχ hs hn hH hω hp hph hm hw.1 hw.2

end SkewRestorationBash
