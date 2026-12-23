-- TODO-COPIED: skew-area-induction/lean/SkewAreaInduction/SingleAnchorRestoration.lean (imported by the absorbed window-exit modules)
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewAreaInduction/SingleAnchorRestoration.lean (dependency closure of the cell admission)
import SkewAreaInduction.ChartDecoding
import SkewAreaInduction.CurrentRootTransport
import SkewAreaInduction.LowerAnchor
import SkewAreaInduction.ModularCaps
import SkewAreaInduction.NativeFlagIntervals
import SkewRibbonPeriod.Reduction.BandComponents
import SkewGluing.OlsonHarris.Plan.CornerCase.CSign.Northbound
import SkewGluing.OlsonHarris.Plan.EdgeCase.Pieces
import SkewAreaInduction.HalfBand
import SkewAreaInduction.MarkedFlagCalibration
import SkewAreaInduction.SingleAnchorRestorationCaps
import SkewAreaInduction.SingleAnchorRestorationUpper
import SkewRibbonPeriod.Reduction.HeightChain

/-!
# Restoration at a one-period single anchor

The closed anchor supplies the two genuine cut flags. A cut cap inserted only to complete an
exterior is not a flag of the original at either of its two cuts.
-/

namespace SkewAreaInduction

open SkewGluing


private theorem interior_mem_diagonal {H : Diagram} (hH : IsSkew H)
    {c i : ℤ} (hc : c ∈ contents H) :
    (i, i + c) ∈ SkewRibbonPeriod.interior H ↔
      diagLo H c ≤ i ∧ i < diagHi H c := by
  have hs : ((i, i + c) : ℤ × ℤ) + eCell = (i + 1, (i + 1) + c) := by
    ext <;> simp [eCell, add_assoc, add_comm]
  change ((i, i + c) ∈ H.filter fun x => x + eCell ∈ H) ↔ _
  rw [Finset.mem_filter, hs]
  simp only [hH.mem_diag_iff, hc, true_and]
  omega

private theorem anchor_diagonal_endpoints {H Y : Diagram} (hH : IsConnectedSkew H)
    (hY : Y ∈ edgeComponents (SkewRibbonPeriod.interior H))
    {c : ℤ} (hc : c ∈ contents Y) :
    diagLo Y c = diagLo H c ∧ diagHi Y c = diagHi H c - 1 := by
  let I := SkewRibbonPeriod.interior H
  have hI : IsSkew I := CornerGluing.IsSkew.interior hH.1
  obtain ⟨i, hi⟩ := mem_contents_iff.mp hc
  have hiI : (i, i + c) ∈ I := component_subset hY hi
  have hcH : c ∈ contents H := mem_contents_iff.mpr ⟨i, (Finset.mem_filter.mp hiI).1⟩
  obtain ⟨hl, hh⟩ := (interior_mem_diagonal hH.1 hcH).mp hiI
  have hlI : (diagLo H c, diagLo H c + c) ∈ I :=
    (interior_mem_diagonal hH.1 hcH).mpr ⟨le_rfl, by omega⟩
  have hhI : (diagHi H c - 1, diagHi H c - 1 + c) ∈ I :=
    (interior_mem_diagonal hH.1 hcH).mpr ⟨by omega, by omega⟩
  have cLo := Plan.Corner.CSign.diagLo_component hI hY hi
  have cHi := Plan.Corner.CSign.diagHi_component hI hY hi
  have e : content (i, i + c) = c := by simp [content]
  rw [e] at cLo cHi
  rw [cLo, cHi]
  exact ⟨diagLo_eq_of hlI (fun a ha => ((interior_mem_diagonal hH.1 hcH).mp ha).1),
    diagHi_eq_of hhI (fun a ha => by have := ((interior_mem_diagonal hH.1 hcH).mp ha).2; omega)⟩

private theorem anchor_adjacent_diagonal_height {H Y : Diagram} (hH : IsConnectedSkew H)
    (hY : Y ∈ edgeComponents (SkewRibbonPeriod.interior H)) {c d : ℤ}
    (hc : c ∈ contents H) (hcY : c ∉ contents Y) (hd : d ∈ contents Y)
    (hdc : d ≤ c + 1) (hcd : c ≤ d + 1) : height H c = 1 := by
  have hI : IsSkew (SkewRibbonPeriod.interior H) := CornerGluing.IsSkew.interior hH.1
  have hpos := diagLo_le_diagHi hc
  by_contra hne
  have htwo : 2 ≤ height H c := by unfold height at hne ⊢; omega
  obtain ⟨x, hx, hxc⟩ := SkewRibbonPeriod.exists_interior_of_height hH.1 hc htwo
  obtain ⟨y, hy, hyd⟩ := Finset.mem_image.mp hd
  have hr := Plan.diagReach_of_content_le_one hI (component_subset hY hy) hx
    (by omega : content x ≤ content y + 1) (by omega : content y ≤ content x + 1)
  exact hcY (hxc ▸ content_mem_contents (mem_component_of_reach hY hy hr))

private theorem span_lt_of_corner_between {F Y : Diagram}
    (hY : Y ∈ edgeComponents (SkewRibbonPeriod.interior F)) {x : ℤ × ℤ} (hx : x ∈ Y)
    {lo hi p : ℤ} (hl : lo < content x - minContent F) (hh : content x - minContent F < hi)
    (hwidth : hi - lo - 1 < p)
    (hlo : ∀ y ∈ Y, content y - minContent F ≠ lo)
    (hhi : ∀ y ∈ Y, content y - minContent F ≠ hi) : (span Y : ℤ) < p := by
  have hbound := SkewRibbonPeriod.component_contents_between (isEdgeConnected_component hY)
    hx (lo := minContent F + lo) (hi := minContent F + hi) (by omega) (by omega)
    (fun y hy => ⟨fun e => hlo y hy (by omega), fun e => hhi y hy (by omega)⟩)
  have hs : contents Y ⊆ Finset.Ioo (minContent F + lo) (minContent F + hi) := by
    intro c hc
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_Ioo.mpr (hbound y hy)
  have hc : (span Y : ℤ) ≤ ((Finset.Ioo (minContent F + lo) (minContent F + hi)).card : ℤ) :=
    by exact_mod_cast Finset.card_le_card hs
  rw [Int.card_Ioo] at hc
  omega

/-- Private diagonal samples pin the actual high source component to its coarse interior
interval. No literal identification of the composed child with the source component is
used to locate it. -/
theorem source_anchor_position {D Y : Diagram} {ω : MarkedInner}
    (hD : IsConnectedSkew D) (hω : ω.IsLegal) (hp : 2 ≤ ω.period)
    (hT : IsConnectedSkew (SkewRibbonPeriod.interior D))
    (hY : Y ∈ edgeComponents (SkewRibbonPeriod.interior (ω.compose D)))
    (hS : (span Y : ℤ) = (span (SkewRibbonPeriod.interior D) : ℤ) * ω.period + ω.widthZ) :
    minContent Y = minContent (ω.compose D) +
      (minContent (SkewRibbonPeriod.interior D) - minContent D) * ω.period := by
  let T := SkewRibbonPeriod.interior D
  let F := ω.compose D
  let p := ω.period
  let w := ω.widthZ
  let M : ℤ := span D
  let a := minContent T - minContent D
  let b := a + (span T : ℤ)
  have hF : IsConnectedSkew F := hω.isConnectedSkew_compose hD
  have hYc : IsConnectedSkew Y :=
    isConnectedSkew_component (CornerGluing.IsSkew.interior hF.1) hY
  have hp₀ : 0 < p := by dsimp [p]; omega
  obtain ⟨hw₀, hwp⟩ : 0 ≤ w ∧ w < p := hω.2.2.1
  have hDspan : M = maxContent D - minContent D + 1 := span_eq_of_isConnectedSkew hD
  have hTspan : (span T : ℤ) = maxContent T - minContent T + 1 :=
    span_eq_of_isConnectedSkew hT
  have hts : (1 : ℤ) ≤ span T := span_pos hT
  have hSbig : p ≤ (span Y : ℤ) := by
    have hm := mul_le_mul_of_nonneg_right hts hp₀.le
    change (span Y : ℤ) = (span T : ℤ) * p + w at hS
    rw [one_mul] at hm
    omega
  have ha : 0 < a := by
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (minContent_mem hT.2.1)
    have hc := (CornerGluing.interior_content_strict hD hx).1
    change minContent D < content x at hc
    change content x = minContent T at he
    dsimp [a]
    omega
  have hb : b < M := by
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (maxContent_mem hT.2.1)
    have hc := (CornerGluing.interior_content_strict hD hx).2
    change content x < maxContent D at hc
    change content x = maxContent T at he
    dsimp [b, a]
    omega
  have hab : a < b := by dsimp [b]; omega
  have hFspan : (span F : ℤ) = M * p + w := MarkedInner.span_compose_Z hω hD
  have hN := span_eq_of_isConnectedSkew hF
  have hYn := span_eq_of_isConnectedSkew hYc
  have bounds {x : ℤ × ℤ} (hx : x ∈ Y) :
      0 ≤ content x - minContent F ∧ content x - minContent F < M * p + w := by
    have hc := CornerGluing.interior_content_strict hF (component_subset hY hx)
    change minContent F < content x ∧ content x < maxContent F at hc
    omega
  have single {j : ℤ} (hj : 0 ≤ j) (hjM : j < M) (hout : j < a ∨ b ≤ j) :
      hwd D j = 1 := by
    rw [hwd_eq_height hD hj hjM]
    have hc : minContent D + j ∈ contents D :=
      (isConnectedSkew_iff_diagonal.mp hD).mem_contents_iff.mpr ⟨by omega, by omega⟩
    have hge := diagLo_le_diagHi hc
    by_contra hn
    have ht : 2 ≤ height D (minContent D + j) := by unfold height at hn ⊢; omega
    obtain ⟨x, hx, he⟩ := SkewRibbonPeriod.exists_interior_of_height hD.1 hc ht
    have hmem : minContent D + j ∈ contents T := he ▸ content_mem_contents hx
    have hl := minContent_le hmem
    have hr := le_maxContent hmem
    dsimp [a, b] at hout
    rcases hout with ho | ho <;> omega
  have cuts {j : ℤ} (hj : 0 ≤ j) (hjM : j < M) (hout : j < a ∨ b ≤ j) :
      (∀ x ∈ Y, content x - minContent F ≠ j * p + w) ∧
      (∀ x ∈ Y, content x - minContent F ≠ (j + 1) * p - 1) := by
    have hs := single hj hjM hout
    obtain ⟨hl, hh⟩ := hω.hwd_compose_private hp hD hj hjM
    rw [hs] at hl hh
    change hwd F (j * p + w) = 1 at hl
    change hwd F (j * p + p - 1) = 1 at hh
    constructor <;> intro x hx he
    · rw [← he, hwd_eq_height hF (bounds hx).1 (by have := (bounds hx).2; omega),
        add_sub_cancel] at hl
      have ht : 2 ≤ height F (content x) :=
        SkewRibbonPeriod.height_ge_two_of_interior (component_subset hY hx)
      omega
    · rw [show (j * p + p - 1) = (j + 1) * p - 1 by ring, ← he,
        hwd_eq_height hF (bounds hx).1 (by have := (bounds hx).2; omega), add_sub_cancel] at hh
      have ht : 2 ≤ height F (content x) :=
        SkewRibbonPeriod.height_ge_two_of_interior (component_subset hY hx)
      omega
  have hbetween : ∀ x ∈ Y, a * p ≤ content x - minContent F ∧
      content x - minContent F < b * p + w := by
    intro x hx
    have ⟨hx₀, hxN⟩ := bounds hx
    let k := content x - minContent F
    let j := k / p
    let r := k % p
    have hkr : k = j * p + r := by
      dsimp [j, r]
      have := Int.mul_ediv_add_emod k p
      linarith [mul_comm p (k / p)]
    have hr₀ : 0 ≤ r := Int.emod_nonneg k hp₀.ne'
    have hrp : r < p := Int.emod_lt_of_pos k hp₀
    have hj₀ : 0 ≤ j := Int.ediv_nonneg hx₀ hp₀.le
    have hjM : j ≤ M := by
      by_contra! h
      have := mul_le_mul_of_nonneg_right (show M + 1 ≤ j by omega) hp₀.le
      rw [add_mul, one_mul] at this
      change k < M * p + w at hxN
      omega
    change a * p ≤ k ∧ k < b * p + w
    by_contra! hout
    have hjout : j < a ∨ b ≤ j := by
      by_contra! h
      have h1 := mul_le_mul_of_nonneg_right h.1 hp₀.le
      have h2 := mul_le_mul_of_nonneg_right (show j + 1 ≤ b by omega) hp₀.le
      rw [add_mul, one_mul] at h2
      omega
    have contra_small {lo hi : ℤ} (hl : lo < k) (hh : k < hi) (hw : hi - lo - 1 < p)
        (hlo : ∀ y ∈ Y, content y - minContent F ≠ lo)
        (hhi : ∀ y ∈ Y, content y - minContent F ≠ hi) : False :=
      (not_lt_of_ge hSbig) (span_lt_of_corner_between hY hx hl hh hw hlo hhi)
    have prev_cut (hjp : 0 < j) (hjo : j - 1 < a ∨ b ≤ j - 1) :
        ∀ y ∈ Y, content y - minContent F ≠ j * p - 1 := by
      simpa only [sub_add_cancel] using
        (cuts (j := j - 1) (by omega) (by omega) hjo).2
    by_cases hlow : r < w
    · have hlo : ∀ y ∈ Y, content y - minContent F ≠ j * p - 1 := by
        rcases eq_or_lt_of_le hj₀ with hzero | hpos
        · rw [← hzero, zero_mul, zero_sub]
          exact fun y hy he => by have := (bounds hy).1; omega
        apply prev_cut hpos
        rcases hjout with hl | hr
        · exact Or.inl (by omega)
        · right
          by_contra! hn
          have hjb : j = b := by omega
          rw [hjb] at hkr
          have hmul := mul_le_mul_of_nonneg_right hab.le hp₀.le
          omega
      have hhi : ∀ y ∈ Y, content y - minContent F ≠ j * p + w := by
        rcases lt_or_eq_of_le hjM with hlt | he
        · exact (cuts hj₀ hlt hjout).1
        · rw [he]
          exact fun y hy he' => by have := (bounds hy).2; omega
      exact contra_small (lo := j * p - 1) (hi := j * p + w) (by omega)
        (by omega) (by omega) hlo hhi
    · have hjM' : j < M := by
        by_contra! hn
        have he : j = M := by omega
        rw [he] at hkr
        omega
      obtain ⟨hlo, hhi⟩ := cuts hj₀ hjM' hjout
      have h1 := hlo x hx
      have h2 := hhi x hx
      rw [add_mul, one_mul] at h2
      exact contra_small (lo := j * p + w) (hi := (j + 1) * p - 1) (by omega)
        (by rw [add_mul, one_mul]; omega) (by rw [add_mul, one_mul]; omega) hlo hhi
  obtain ⟨x₀, hx₀, he₀⟩ := Finset.mem_image.mp (minContent_mem hYc.2.1)
  obtain ⟨x₁, hx₁, he₁⟩ := Finset.mem_image.mp (maxContent_mem hYc.2.1)
  have hl := (hbetween x₀ hx₀).1
  have hh := (hbetween x₁ hx₁).2
  have he : b * p + w = a * p + (span Y : ℤ) := by
    change (span Y : ℤ) = (span T : ℤ) * p + w at hS
    rw [hS]
    dsimp only [b]
    ring
  rw [he] at hh
  change minContent Y = minContent F + a * p
  omega

/-- A component of the actual southeast corner inherits both closed words, including the
initial rising cut and the terminal falling cut. -/
theorem closed_words_of_positioned_anchor {H Y : Diagram} (hH : IsConnectedSkew H)
    (hY : Y ∈ edgeComponents (SkewRibbonPeriod.interior H)) {a : ℤ}
    (ha : minContent Y = minContent H + a) {j : ℤ} (hj : 0 ≤ j) (hjN : j ≤ (span Y : ℤ)) :
    Xw H (a + j) = Xw Y j ∧ Yw H (a + j) = Yw Y j := by
  have hYc : IsConnectedSkew Y :=
    isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hY
  have hNH := span_eq_of_isConnectedSkew hH
  have hNY := span_eq_of_isConnectedSkew hYc
  have hYpos := span_pos hYc
  have hsub : ∀ c ∈ contents Y, minContent H < c ∧ c < maxContent H := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    exact CornerGluing.interior_content_strict hH (component_subset hY hx)
  have ha₀ : 0 < a := by have := (hsub _ (minContent_mem hYc.2.1)).1; omega
  have haN : a + (span Y : ℤ) < (span H : ℤ) := by
    have := (hsub _ (maxContent_mem hYc.2.1)).2
    omega
  have memH {c : ℤ} (hl : minContent H ≤ c) (hr : c ≤ maxContent H) : c ∈ contents H :=
    (isConnectedSkew_iff_diagonal.mp hH).mem_contents_iff.mpr ⟨hl, hr⟩
  have memY {c : ℤ} (hl : minContent Y ≤ c) (hr : c ≤ maxContent Y) : c ∈ contents Y :=
    (isConnectedSkew_iff_diagonal.mp hYc).mem_contents_iff.mpr ⟨hl, hr⟩
  have delta {k : ℤ} (hk : 1 ≤ k) (hkn : k < (span H : ℤ)) :
      height H (minContent H + k) - height H (minContent H + k - 1) =
        Yw H k - Xw H k := by
    have hs := hwd_succ H (k := k - 1) (by omega)
    rw [sub_add_cancel, hwd_eq_height hH (by omega) hkn,
      hwd_eq_height hH (k := k - 1) (by omega) (by omega)] at hs
    rw [show minContent H + k - 1 = minContent H + (k - 1) by ring]
    omega
  rcases eq_or_lt_of_le hj with rfl | hj
  · rw [add_zero, Xw_zero, Yw_zero]
    have hprev : height H (minContent H + a - 1) = 1 := by
      rw [← ha]
      exact anchor_adjacent_diagonal_height hH hY (memH (by omega) (by omega))
        (fun h => by have := minContent_le h; omega) (minContent_mem hYc.2.1) (by omega) (by omega)
    have hcur : height H (minContent H + a) = 2 := by
      rw [← ha]
      obtain ⟨hl, hh⟩ := anchor_diagonal_endpoints hH hY (minContent_mem hYc.2.1)
      have hend := (isConnectedSkew_iff_diagonal.mp hYc).2.2.2.2 _
        (minContent_mem hYc.2.1) (Or.inl (fun h => by have := minContent_le h; omega))
      unfold height
      omega
    have hd := delta (k := a) (by omega) (by omega)
    rcases Xw_bit hH (k := a) (by omega) (by omega) with hx | hx <;>
      rcases Yw_bit hH (k := a) (by omega) (by omega) with hy | hy <;> omega
  rcases eq_or_lt_of_le hjN with rfl | hjN
  · rw [Xw_span hYpos, Yw_span hYpos]
    have hpos : minContent H + (a + (span Y : ℤ)) = maxContent Y + 1 := by omega
    have hnext : height H (maxContent Y + 1) = 1 :=
      anchor_adjacent_diagonal_height hH hY (memH (by omega) (by omega))
        (fun h => by have := le_maxContent h; omega) (maxContent_mem hYc.2.1) (by omega) (by omega)
    have hprev : height H (maxContent Y) = 2 := by
      obtain ⟨hl, hh⟩ := anchor_diagonal_endpoints hH hY (maxContent_mem hYc.2.1)
      have hend := (isConnectedSkew_iff_diagonal.mp hYc).2.2.2.2 _
        (maxContent_mem hYc.2.1) (Or.inr (fun h => by have := le_maxContent h; omega))
      unfold height
      omega
    have hd := delta (k := a + (span Y : ℤ)) (by omega) haN
    rw [hpos, add_sub_cancel_right, hnext, hprev] at hd
    rcases Xw_bit hH (k := a + (span Y : ℤ)) (by omega) (by omega) with hx | hx <;>
      rcases Yw_bit hH (k := a + (span Y : ℤ)) (by omega) (by omega) with hy | hy <;> omega
  obtain ⟨hlo, hhi⟩ := anchor_diagonal_endpoints hH hY
    (memY (c := minContent Y + j) (by omega) (by omega))
  obtain ⟨hlo', hhi'⟩ := anchor_diagonal_endpoints hH hY
    (memY (c := minContent Y + j - 1) (by omega) (by omega))
  rw [Xw_of_mem (by omega) (by omega), Xw_of_mem (by omega) hjN,
    Yw_of_mem (by omega) (by omega), Yw_of_mem (by omega) hjN]
  unfold wordA wordB bitA bitB
  rw [show minContent H + (a + j) = minContent Y + j by omega, hlo, hhi, hlo', hhi']
  constructor <;> ring

section CapPolynomials

open SkewCofactorIndependence MvPolynomial

private theorem dvd_pderiv_of_pderiv_eq_zero {f P : CompleteRing} {j : ℕ+}
    (hf : pderiv j f = 0) (h : f ∣ P) : f ∣ pderiv j P := by
  obtain ⟨q, rfl⟩ := h
  refine ⟨pderiv j q, ?_⟩
  rw [Derivation.leibniz, hf, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]

/-- At different cap spans the derivative at the longer cap's top raw identifies the
shorter cap after its residue is normalized. Every divisor and numerator is in the
original physical polynomial ring. -/
theorem short_cap_dvd_of_ordered_product {f l₀ l₁ q₀ q₁ d₀ d₁ : CompleteRing} {j : ℕ+}
    (hf : Prime f) (hd₀ : ¬ f ∣ d₀) (hd₁ : ¬ f ∣ d₁)
    (hfj : pderiv j f = 0) (hq₀ : pderiv j q₀ = 0) (hq₁ : pderiv j q₁ = 0)
    (hl₀ : pderiv j l₀ = d₀) (hl₁ : pderiv j l₁ = d₁)
    (hd₀j : pderiv j d₀ = 0) (hd₁j : pderiv j d₁ = 0)
    (hcap : f ∣ d₁ * (l₀ * q₀) - d₀ * (l₁ * q₁)) : f ∣ q₀ - q₁ := by
  have h := dvd_pderiv_of_pderiv_eq_zero hfj hcap
  have he : pderiv j (d₁ * (l₀ * q₀) - d₀ * (l₁ * q₁)) =
      (d₀ * d₁) * (q₀ - q₁) := by
    simp only [map_sub, Derivation.leibniz, smul_eq_mul, hd₀j, hd₁j, hq₀, hq₁, hl₀, hl₁,
      mul_zero, zero_add, add_zero]
    ring
  rw [he] at h
  exact (hf.dvd_or_dvd h).resolve_left (fun h' => (hf.dvd_or_dvd h').elim hd₀ hd₁)

/-- The actual shorter cap context is held fixed. Once its ordered cap divisibility has
been extracted, the common own whole is exactly the divisor required by fixed-cap rigidity. -/
theorem literal_anchor_of_ordered_short_cap {k n m : ℕ} (W : BetaDiagram (k + 1))
    (Y₀ : BetaDiagram (n + 1)) (Y₁ : BetaDiagram (m + 1))
    (hW : W.col (Fin.last k) = 0)
    (h₀ : Y₀.col (Fin.last n) = 0) (h₁ : Y₁.col (Fin.last m) = 0)
    (hWc : W.Connected) (h₀c : Y₀.Connected) (h₁c : Y₁.Connected)
    (hown : Y₀.schur = Y₁.schur)
    (hcap : Y₀.schur ∣ (SkewCoframeRigidity.splice W Y₀ hW h₀).schur -
      (SkewCoframeRigidity.splice W Y₁ hW h₁).schur) : n = m ∧ HEq Y₀ Y₁ :=
  fixed_cap_rigidity_of_dvd W Y₀ Y₁ hW h₀ h₁ hWc h₀c h₁c hown hcap

/-- Clear a regular paired difference before taking the selected-anchor residue. The
occurrence of the prime in the common context's corner is not canceled. The two DJ
identities are those of the actual context after attaching each event, with absence
represented by a zero numerator and the scalar event by its entire context. -/
theorem anchor_residue_of_regular_head_difference
    {f P κ s₀ s₁ Q₀ Q₁ Z₀ Z₁ b₀ b₁ u v : CompleteRing}
    (hf : Prime f) (hP : ¬ f ∣ P) (hv : ¬ f ∣ v)
    (hdj₀ : P * Q₀ = κ * s₀ + f * Z₀) (hdj₁ : P * Q₁ = κ * s₁ + f * Z₁)
    (hclear : v * (s₀ * b₁ - s₁ * b₀) = f * u) : f ∣ Q₀ * b₁ - Q₁ * b₀ := by
  have hd : f ∣ v * (s₀ * b₁ - s₁ * b₀) := ⟨u, hclear⟩
  obtain ⟨g, hg⟩ := (hf.dvd_or_dvd hd).resolve_left hv
  have hh : P * (Q₀ * b₁ - Q₁ * b₀) =
      f * (κ * g + (Z₀ * b₁ - Z₁ * b₀)) := by
    calc
      _ = (P * Q₀) * b₁ - (P * Q₁) * b₀ := by ring
      _ = κ * (s₀ * b₁ - s₁ * b₀) + f * (Z₀ * b₁ - Z₁ * b₀) := by
        rw [hdj₀, hdj₁]
        ring
      _ = _ := by rw [hg]; ring
  exact (hf.dvd_or_dvd (show f ∣ P * (Q₀ * b₁ - Q₁ * b₀) from ⟨_, hh⟩)).resolve_left hP

/-- The larger of two candidate head top raws cannot be missing on one side of a
cleared modular response. The unit and absent cases use respectively the entire
fixed context and zero in this identity. -/
theorem head_modular_top_cannot_be_unmatched {f P Q b₀ b₁ : CompleteRing} {j : ℕ+}
    (hf : Prime f) (hf' : pderiv j f = 0)
    (hP : ¬ f ∣ pderiv j P) (hQ : pderiv j Q = 0)
    (hb₀ : pderiv j b₀ = 0) (hb₁ : pderiv j b₁ = 0) (hb₁' : ¬ f ∣ b₁) :
    ¬ f ∣ P * b₁ - Q * b₀ := by
  intro h
  have he := dvd_pderiv_of_pderiv_eq_zero hf' h
  have hprod : f ∣ pderiv j P * b₁ := by
    simpa only [map_sub, Derivation.leibniz, smul_eq_mul, hb₀, hb₁, hQ,
      mul_zero, zero_add, sub_zero, mul_comm] using he
  exact (hf.dvd_or_dvd hprod).elim hP hb₁'

/-- At a common larger raw, the modular head comparison determines the connected
own whole. The derivative normalizer is the literal fixed-context factor, and
the smaller own-ratio cross difference is proved lower before it is lifted. -/
theorem head_own_eq_of_modular_top_ratio {Y : CornerGluing.Diagram}
    {hY : CornerGluing.IsConnectedSkew Y} (c : SkewCornerDescent.Matrix.SelectedCoordinate Y hY)
    {n m : ℕ} (B₀ : BetaDiagram (n + 1)) (B₁ : BetaDiagram (m + 1))
    (h₀ : B₀.Connected) (h₁ : B₁.Connected) {P Q d : CompleteRing} {j : ℕ+}
    (hprime : pderiv j (CornerGluing.cellSchur Y hY.1) = 0)
    (hd : ¬ CornerGluing.cellSchur Y hY.1 ∣ d)
    (hP : pderiv j P = d * B₀.cornerCoefficient)
    (hQ : pderiv j Q = d * B₁.cornerCoefficient)
    (hb₀ : pderiv j B₀.schur = 0) (hb₁ : pderiv j B₁.schur = 0)
    (hlo : B₀.cornerCoefficient * B₁.schur - B₁.cornerCoefficient * B₀.schur ∈
      supported ℚ {k : ℕ+ | k < c.top})
    (h : CornerGluing.cellSchur Y hY.1 ∣ P * B₁.schur - Q * B₀.schur) :
    B₀.schur = B₁.schur := by
  have hf := (CornerGluing.irreducible_cellSchur hY).prime
  have he := dvd_pderiv_of_pderiv_eq_zero hprime h
  have hm : pderiv j (P * B₁.schur - Q * B₀.schur) =
      d * (B₀.cornerCoefficient * B₁.schur - B₁.cornerCoefficient * B₀.schur) := by
    simp only [map_sub, Derivation.leibniz, smul_eq_mul, hP, hQ, hb₀, hb₁, mul_zero, zero_add]
    ring
  rw [hm] at he
  have hcross : B₀.cornerCoefficient * B₁.schur = B₁.cornerCoefficient * B₀.schur := by
    apply sub_eq_zero.mp
    by_contra hne
    exact c.not_dvd_lower hne hlo ((hf.dvd_or_dvd he).resolve_left hd)
  apply schur_eq_of_corner_ratio_eq B₀ B₁ h₀ h₁
  exact (mul_comm _ _).trans (hcross.symm.trans (mul_comm _ _))

end CapPolynomials

open Polynomial in
/-- The full first discrepancy is beyond the literal tail horizon. A local inverse may
therefore contradict it using an incoming head at that first degree, without bounding the
width of the unexplored exterior. -/
theorem coframe_discrepancy_beyond_anchor_tail {F H : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    {c : ℕ}
    (htail : ∀ j ≤ c, (cellPhysicalCoframe (rotate F)).coeff j =
      (cellPhysicalCoframe (rotate H)).coeff j)
    (hne : cellProfile F ≠ cellProfile H) :
    ∃ q : ℕ, c < q ∧ 2 * q < span F ∧
      (∀ j < q, (cellPhysicalCoframe F).coeff j = (cellPhysicalCoframe H).coeff j ∧
        (cellPhysicalCoframe (rotate F)).coeff j = (cellPhysicalCoframe (rotate H)).coeff j) ∧
      (cellPhysicalCoframe F).coeff q ≠ (cellPhysicalCoframe H).coeff q ∧
      (cellPhysicalCoframe F).coeff q - (cellPhysicalCoframe H).coeff q =
        -((cellPhysicalCoframe (rotate F)).coeff q -
          (cellPhysicalCoframe (rotate H)).coeff q) := by
  obtain ⟨q, _, hqN, hbefore, hdiff, hpairs⟩ := cell_strict_half_of_cellSchur_eq hF hH hs hne
  refine ⟨q, ?_, hqN, hbefore, hdiff, hpairs⟩
  by_contra! hq
  apply hdiff
  rw [htail q hq, sub_self, neg_zero, sub_eq_zero] at hpairs
  exact hpairs

section NativeEndCoframes

open SkewCofactorIndependence SkewCoframeRigidity.Coframe

/-- A singleton immediately before the cut keeps the two low native lists square, with
their actual scalar units still present. -/
theorem nativeCut_of_hwd_pred {D : Diagram} (hD : IsConnectedSkew D)
    {q : ℕ} (hq : 0 < q) (hqD : q ≤ span D) (hh : hwd D ((q : ℤ) - 1) = 1) :
    let P := (cellProfile D).2
    let B := profileBetaDiagram P
    ∀ i, rowPos B i < q ↔ colPos B i < q := by
  intro P B i
  have hx : (span D : ℤ) = P.xi 0 := SkewRibbonPeriod.span_eq_xi_zero hD
  have hq' : q - 1 < span D := by omega
  have he := SkewRibbonPeriod.height_eq_labels hD hq'
  have he' : (((q - 1 : ℕ)) : ℤ) = (q : ℤ) - 1 := by omega
  rw [he', ← hwd_eq_height hD (k := (q : ℤ) - 1) (by omega) (by omega), hh] at he
  have hcut := SkewRibbonPeriod.cut_of_height_one P (c := (q : ℤ) - 1)
    (by omega) (by omega) he.symm i
  have hr := rowPos_cast B i
  have hc := colPos_cast B i
  change (rowPos B i : ℤ) = P.xi i.succ - P.zeta (Fin.last _) at hr
  change (colPos B i : ℤ) = P.zeta i.castSucc - P.zeta (Fin.last _) at hc
  rw [P.zeta_last, sub_zero] at hr hc
  omega

/-- Literal first-window flags at a square cut give exactly the first coframe window.
The hypotheses refer only to flags strictly before the actual cut. -/
theorem cell_coframe_window_of_words {D E : Diagram}
    (hD : IsConnectedSkew D) (hE : IsConnectedSkew E)
    {q : ℕ} (hq : 0 < q) (hqD : q ≤ span D) (hqE : q ≤ span E)
    (hd : hwd D ((q : ℤ) - 1) = 1) (he : hwd E ((q : ℤ) - 1) = 1)
    (hw : ∀ k : ℕ, k < q → Xw D k = Xw E k ∧ Yw D k = Yw E k)
    {k : ℕ} (hk : k < q) :
    (cellPhysicalCoframe D).coeff k = (cellPhysicalCoframe E).coeff k := by
  let B := profileBetaDiagram (cellProfile D).2
  let C := profileBetaDiagram (cellProfile E).2
  have hrow {G : Diagram} (hG : IsConnectedSkew G) {i : ℕ} (hi : i < span G) :
      i ∈ rowSet (profileBetaDiagram (cellProfile G).2) ↔ Xw G i = 1 := by
    let P := (cellProfile G).2
    let U := profileBetaDiagram P
    have hn : U.col (Fin.last _) = 0 := P.zeta_last
    have hspan : SkewCoframeRigidity.Coframe.span U = span G := by
      obtain ⟨v, hv⟩ := hG.exists_translate_cells
      change SkewCoframeRigidity.Coframe.span (profileBetaDiagram P) = span G
      rw [profileBetaDiagram_span]
      exact ((congrArg SkewGluing.span hv).trans (span_translate v)).symm
    have hN : (i : ℤ) ≤ (span G : ℤ) := by exact_mod_cast hi.le
    have hword := (native_beta_words hG (Int.natCast_nonneg i) hN).1
    have hbet : (i : ℤ) ∈ SkewRibbonPeriod.betaX G ↔ (i : ℤ) ∈ Set.range U.row := by
      change (i : ℤ) ∈ Finset.univ.image P.xi ↔ (i : ℤ) ∈ Set.range P.xi
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
    rw [hbet, mem_range_row U hn, hspan] at hword
    exact (by simpa [show (i : ℤ) ≠ (span G : ℤ) by omega] using hword)
  have hcol {G : Diagram} (hG : IsConnectedSkew G) {i : ℕ} (hi₀ : 0 < i) (hi : i < span G) :
      i ∈ colSet (profileBetaDiagram (cellProfile G).2) ↔ Yw G i = 1 := by
    let P := (cellProfile G).2
    let U := profileBetaDiagram P
    have hn : U.col (Fin.last _) = 0 := P.zeta_last
    have hN : (i : ℤ) ≤ (span G : ℤ) := by exact_mod_cast hi.le
    have hword := (native_beta_words hG (Int.natCast_nonneg i) hN).2
    have hbet : (i : ℤ) ∈ SkewRibbonPeriod.betaY G ↔ (i : ℤ) ∈ Set.range U.col := by
      change (i : ℤ) ∈ Finset.univ.image P.zeta ↔ (i : ℤ) ∈ Set.range P.zeta
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
    rw [hbet, mem_range_col U hn] at hword
    exact (by simpa [hi₀.ne'] using hword)
  change (physicalCoframe B).coeff k = (physicalCoframe C).coeff k
  refine physical_coframe_eq_at_of_nativeCut
    (profileBetaDiagram_connected (cellProfile D).2)
    (profileBetaDiagram_connected (cellProfile E).2)
    (nativeCut_of_hwd_pred hD hq hqD hd) (nativeCut_of_hwd_pred hE hq hqE he) ?_ ?_ hk
  · intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj₀
    · have hn {r : ℕ} (A : BetaDiagram (r + 1)) : 0 ∉ colSet A := by
        intro hav
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hav
        exact (colPos_pos A i).ne' hi
      exact iff_of_false (hn B) (hn C)
    · exact (hcol hD hj₀ (hj.trans_le hqD)).trans
        (by rw [(hw j hj).2]; exact (hcol hE hj₀ (hj.trans_le hqE)).symm)
  · intro j hj
    exact (hrow hD (hj.trans_le hqD)).trans
      (by rw [(hw j hj).1]; exact (hrow hE (hj.trans_le hqE)).symm)

/-- The full first native period has one square cut and is independent of the outer
and of its attachment type. -/
theorem marked_compose_first_coframe_window {D E : Diagram} {ω : MarkedInner}
    (hω : ω.IsLegal) (hp : 2 ≤ ω.period)
    (hD : IsConnectedSkew D) (hE : IsConnectedSkew E) {k : ℕ} (hk : k < ω.period.toNat) :
    (cellPhysicalCoframe (ω.compose D)).coeff k =
      (cellPhysicalCoframe (ω.compose E)).coeff k := by
  have hpz := Int.toNat_of_nonneg hω.period_pos.le
  have hpos : 0 < ω.period.toNat := by omega
  have hspan {G : Diagram} (hG : IsConnectedSkew G) :
      ω.period.toNat ≤ span (ω.compose G) := by
    have hs := MarkedInner.span_compose_Z hω hG
    have hm := mul_le_mul_of_nonneg_right (span_pos hG) hω.period_pos.le
    have hw : 0 ≤ ω.widthZ := hω.2.2.1.1
    rw [one_mul] at hm
    omega
  have hcut {G : Diagram} (hG : IsConnectedSkew G) :
      hwd (ω.compose G) ((ω.period.toNat : ℤ) - 1) = 1 := by
    rw [hpz]
    have e := (hω.hwd_compose_private hp hG (j := 0) le_rfl (by have := span_pos hG; omega)).2
    simpa only [zero_mul, zero_add, hwd_zero] using e
  apply cell_coframe_window_of_words (hω.isConnectedSkew_compose hD)
    (hω.isConnectedSkew_compose hE) hpos (hspan hD) (hspan hE) (hcut hD) (hcut hE) _ hk
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj₀
  · simp only [Nat.cast_zero, Xw_zero, Yw_zero, and_self]
  have hjz : (1 : ℤ) ≤ j := by omega
  have hjp : (j : ℤ) ≤ ω.period - 1 := by omega
  have hDN := hspan hD
  have hEN := hspan hE
  rw [Xw_of_mem hjz (by omega), Xw_of_mem hjz (by omega),
    Yw_of_mem hjz (by omega), Yw_of_mem hjz (by omega)]
  exact ⟨(hω.wordB_compose_first hD hjz hjp).trans (hω.wordB_compose_first hE hjz hjp).symm,
    (hω.wordA_compose_first hD hjz hjp).trans (hω.wordA_compose_first hE hjz hjp).symm⟩

/-- The reflected first native period is the terminal period, with the final partial
overlap retained by carrying the whole marked inner through rotation. -/
theorem marked_compose_last_coframe_window {D E : Diagram} {ω : MarkedInner}
    (hω : ω.IsLegal) (hp : 2 ≤ ω.period)
    (hD : IsConnectedSkew D) (hE : IsConnectedSkew E) {k : ℕ} (hk : k < ω.period.toNat) :
    (cellPhysicalCoframe (rotate (ω.compose D))).coeff k =
      (cellPhysicalCoframe (rotate (ω.compose E))).coeff k := by
  rw [← MarkedInner.rotate_compose hD.2.1, ← MarkedInner.rotate_compose hE.2.1]
  apply marked_compose_first_coframe_window (MarkedInner.isLegal_rotate hω)
    (by rwa [MarkedInner.period_rotate]) (isConnectedSkew_rotate hD) (isConnectedSkew_rotate hE)
  rwa [MarkedInner.period_rotate]

end NativeEndCoframes

private theorem anchor_words_translate {Y : Diagram} (hY : IsConnectedSkew Y) (v : ℤ × ℤ)
    {k : ℤ} (hk : 0 ≤ k) (hN : k ≤ (span Y : ℤ)) :
    Xw (translate v Y) k = Xw Y k ∧ Yw (translate v Y) k = Yw Y k := by
  rcases eq_or_lt_of_le hk with rfl | hk
  · simp only [Xw_zero, Yw_zero, and_self]
  rcases eq_or_lt_of_le hN with e | hN
  · have hsp : (span (translate v Y) : ℤ) = (span Y : ℤ) := by rw [span_translate]
    have hpos := span_pos hY
    have hpos' : 1 ≤ (span (translate v Y) : ℤ) := by rwa [hsp]
    exact ⟨(congrArg (Xw (translate v Y)) (e.trans hsp.symm)).trans
        ((Xw_span hpos').trans ((Xw_span hpos).symm.trans (congrArg (Xw Y) e.symm))),
      (congrArg (Yw (translate v Y)) (e.trans hsp.symm)).trans
        ((Yw_span hpos').trans ((Yw_span hpos).symm.trans (congrArg (Yw Y) e.symm)))⟩
  · have ht : k < (span (translate v Y) : ℤ) := by rwa [span_translate]
    rw [Xw_of_mem (by omega) ht, Xw_of_mem (by omega) hN,
      Yw_of_mem (by omega) ht, Yw_of_mem (by omega) hN,
      wordB_translate hY v (by omega) hN, wordA_translate hY v (by omega) hN]
    exact ⟨rfl, rfl⟩

/-- The source anchor really has the same full marked inner as its parent. This follows
by decoding its inherited words at the two exact period-grid cuts, not by identifying
the lower outer literally with the source interior. -/
theorem source_anchor_chart {D Y : Diagram} {ω : MarkedInner}
    (hD : IsConnectedSkew D) (hω : ω.IsLegal) (hp : 2 ≤ ω.period)
    (hT : IsConnectedSkew (SkewRibbonPeriod.interior D))
    (hT₂ : 2 ≤ (SkewRibbonPeriod.interior D).card)
    (hY : Y ∈ edgeComponents (SkewRibbonPeriod.interior (ω.compose D)))
    (hS : (span Y : ℤ) = (span (SkewRibbonPeriod.interior D) : ℤ) * ω.period + ω.widthZ) :
    ∃ ψ : Chart, ψ.ω = ω ∧ span ψ.D = span (SkewRibbonPeriod.interior D) ∧
      ψ.IsProperLegal ∧ ψ.IsChartOf Y := by
  let T := SkewRibbonPeriod.interior D
  let G := ω.compose D
  let a := minContent T - minContent D
  let b := (span D : ℤ) - a - span T
  have hGc := hω.isConnectedSkew_compose hD
  have hYc := isConnectedSkew_component (CornerGluing.IsSkew.interior hGc.1) hY
  have hpos : minContent Y = minContent G + a * ω.period :=
    source_anchor_position hD hω hp hT hY hS
  have ha : 0 ≤ a := by
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (minContent_mem hT.2.1)
    have hb := (CornerGluing.interior_content_strict hD hx).1
    change minContent D < content x at hb
    change content x = minContent T at he
    dsimp only [a]
    omega
  have hb : 0 ≤ b := by
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (maxContent_mem hT.2.1)
    have hh := (CornerGluing.interior_content_strict hD hx).2
    have hDspan := span_eq_of_isConnectedSkew hD
    have hTspan : (span T : ℤ) = maxContent T - minContent T + 1 := span_eq_of_isConnectedSkew hT
    change content x < maxContent D at hh
    change content x = maxContent T at he
    dsimp only [b, a]
    omega
  let Q := rowCells 0 (a + span T)
  have ht : (1 : ℤ) ≤ span T := span_pos hT
  have hQ : IsConnectedSkew Q := isConnectedSkew_rowCells (by omega)
  have hQspan : (span Q : ℤ) = a + span T := by
    dsimp only [Q]
    rw [span_rowCells, sub_zero, Int.toNat_of_nonneg (by omega)]
  have hQs : (span D : ℤ) = b + span Q := by dsimp [b]; omega
  have hQNs := MarkedInner.span_compose_Z hω hQ
  have hTNs := MarkedInner.span_compose_Z hω hT
  rw [hQspan, add_mul] at hQNs
  have ht₂ : 2 ≤ span T := CornerGluing.two_le_span_of_two_le_card hT hT₂
  obtain ⟨s, t, hph⟩ := hω.exists_hasPhases
  obtain ⟨ψ, hm, hspan, hproper, hchart, _, _⟩ :=
    proper_chart_of_native_words hω hp hph hYc ht₂ hS (fun k hk hkN => by
      have hkT : k ≤ (span (ω.compose T) : ℤ) := by
        rw [hTNs, ← hS]
        exact hkN
      let z := k + a * ω.period
      have hz₀ : 0 ≤ z := by
        dsimp only [z]
        exact add_nonneg hk (mul_nonneg ha hω.period_pos.le)
      have hzN : z ≤ (span (ω.compose Q) : ℤ) := by
        dsimp only [z]
        rw [hQNs]
        linarith
      have hzmod : z % ω.period = k % ω.period := Int.add_mul_emod_self_right ..
      have ⟨hyX, hyY⟩ := closed_words_of_positioned_anchor hGc hY hpos hk hkN
      have ez : a * ω.period + k = z := add_comm _ _
      rw [ez] at hyX hyY
      obtain ⟨hpX, hpY⟩ := native_words_prefix hω hph hp hD hQ hb hQs hz₀ hzN
      obtain ⟨hsX, hsY⟩ := native_words_suffix hω hph hp hQ hT ha hQspan hk hkT
      obtain ⟨htX, htY⟩ := hω.compose_native hph hp hT k hk hkT
      exact ⟨fun e => hyX.symm.trans
          ((hpX (by rwa [hzmod])).trans ((hsX e).trans (htX e))),
        fun e => hyY.symm.trans
          ((hpY (by rwa [hzmod])).trans ((hsY e).trans (htY e)))⟩)
  exact ⟨ψ, hm, hspan, hproper, hchart⟩

set_option maxHeartbeats 800000 in
/-- Two known charts with one literal full mark have identical directed first-period
coframes. The coframes are of their actual translated parents. -/
theorem chart_end_coframes_eq {F H D E : Diagram} {ω : MarkedInner}
    (hω : ω.IsLegal) (hp : 2 ≤ ω.period)
    (hD : IsConnectedSkew D) (hE : IsConnectedSkew E)
    (hF : (⟨D, ω⟩ : Chart).IsChartOf F) (hH : (⟨E, ω⟩ : Chart).IsChartOf H)
    {k : ℕ} (hk : k < ω.period.toNat) :
    (cellPhysicalCoframe F).coeff k = (cellPhysicalCoframe H).coeff k ∧
      (cellPhysicalCoframe (rotate F)).coeff k = (cellPhysicalCoframe (rotate H)).coeff k := by
  obtain ⟨v, rfl⟩ := hF
  obtain ⟨w, rfl⟩ := hH
  have hd := hω.isConnectedSkew_compose hD
  have he := hω.isConnectedSkew_compose hE
  change (cellPhysicalCoframe (translate v (ω.compose D))).coeff k =
      (cellPhysicalCoframe (translate w (ω.compose E))).coeff k ∧
    (cellPhysicalCoframe (rotate (translate v (ω.compose D)))).coeff k =
      (cellPhysicalCoframe (rotate (translate w (ω.compose E)))).coeff k
  rw [cellPhysicalCoframe_translate hd, cellPhysicalCoframe_translate he,
    rotate_translate_eq, rotate_translate_eq,
    cellPhysicalCoframe_translate (isConnectedSkew_rotate hd),
    cellPhysicalCoframe_translate (isConnectedSkew_rotate he)]
  exact ⟨marked_compose_first_coframe_window hω hp hD hE hk,
    marked_compose_last_coframe_window hω hp hD hE hk⟩

/-- A period on each side and the actual closed anchor cover the original mate. The two
shorter composites used to compare native coordinates are not substituted for the mate. -/
theorem proper_chart_of_balanced_anchor_windows {H Y D B : Diagram} {ω : MarkedInner}
    (hH : IsConnectedSkew H) (hD : IsConnectedSkew D) (hB : IsConnectedSkew B)
    (hω : ω.IsLegal) (hp : 2 ≤ ω.period) (hBplot : (⟨B, ω⟩ : Chart).IsChartOf Y)
    (hM : span D = span B + 2) (hN : span H = span (ω.compose D))
    (hY : ∀ j : ℤ, 0 ≤ j → j ≤ (span Y : ℤ) →
      Xw H (ω.period + j) = Xw Y j ∧ Yw H (ω.period + j) = Yw Y j)
    (hleft : ∀ k : ℤ, 0 ≤ k → k < ω.period →
      Xw H k = Xw (ω.compose D) k ∧ Yw H k = Yw (ω.compose D) k)
    (hright : ∀ k : ℤ, (span H : ℤ) - ω.period < k → k ≤ (span H : ℤ) →
      Xw H k = Xw (ω.compose D) k ∧ Yw H k = Yw (ω.compose D) k) :
    ∃ ψ : Chart, ψ.ω = ω ∧ ψ.IsProperLegal ∧ ψ.IsChartOf H ∧
      ψ.D.card < H.card ∧ ψ.ω.E.card < H.card := by
  obtain ⟨v, rfl⟩ := hBplot
  obtain ⟨s, t, hph⟩ := hω.exists_hasPhases
  have hC := hω.isConnectedSkew_compose hB
  have hNs : (span H : ℤ) = (span D : ℤ) * ω.period + ω.widthZ := by
    rw [hN, MarkedInner.span_compose_Z hω hD]
  let Q : Diagram := rowCells 0 ((span B : ℤ) + 1)
  have hQ : IsConnectedSkew Q := isConnectedSkew_rowCells (by positivity)
  have hQsp : (span Q : ℤ) = (span B : ℤ) + 1 := by
    dsimp [Q]
    rw [span_rowCells, sub_zero, Int.toNat_of_nonneg (by positivity : 0 ≤ (span B : ℤ) + 1)]
  have hsQ : (span D : ℤ) = 1 + span Q := by omega
  have hsB : (span Q : ℤ) = 1 + span B := by omega
  have hspY : (span (translate v (ω.compose B)) : ℤ) = (span B : ℤ) * ω.period + ω.widthZ := by
    rw [span_translate, MarkedInner.span_compose_Z hω hB]
  have hspQ := MarkedInner.span_compose_Z hω hQ
  have hmul : (span D : ℤ) * ω.period = (span B : ℤ) * ω.period + 2 * ω.period := by
    have e : (span D : ℤ) = (span B : ℤ) + 2 := by exact_mod_cast hM
    rw [e, add_mul]
  have hmulQ : (span Q : ℤ) * ω.period = (span B : ℤ) * ω.period + ω.period := by
    rw [hQsp, add_mul, one_mul]
  have hm : 2 ≤ span D := by omega
  obtain ⟨ψ, hmark, _, hproper, hchart, hout, hinn⟩ :=
    proper_chart_of_native_words hω hp hph hH hm hNs (fun k hk hkN => by
      have hkn : k ≤ (span (ω.compose D) : ℤ) := by rwa [← hN]
      obtain ⟨hcX, hcY⟩ := hω.compose_native hph hp hD k hk hkn
      by_cases hl : k < ω.period
      · obtain ⟨hx, hy⟩ := hleft k hk hl
        exact ⟨fun h => hx.trans (hcX h), fun h => hy.trans (hcY h)⟩
      by_cases hr : (span H : ℤ) - ω.period < k
      · obtain ⟨hx, hy⟩ := hright k hr hkN
        exact ⟨fun h => hx.trans (hcX h), fun h => hy.trans (hcY h)⟩
      let j := k - ω.period
      have hj : 0 ≤ j := by dsimp [j]; omega
      have hjY : j ≤ (span (translate v (ω.compose B)) : ℤ) := by dsimp [j]; omega
      have hjB : j ≤ (span (ω.compose B) : ℤ) := by rwa [span_translate] at hjY
      have hjk : j + 1 * ω.period = k := by dsimp [j]; ring
      have hkQ : k ≤ (span (ω.compose Q) : ℤ) := by omega
      have hmod : j % ω.period = k % ω.period := by
        rw [← Int.add_mul_emod_self_right j 1 ω.period, hjk]
      obtain ⟨hyX, hyY⟩ := hY j hj hjY
      rw [add_comm ω.period j, ← one_mul ω.period, hjk] at hyX hyY
      obtain ⟨htX, htY⟩ := anchor_words_translate hC v hj hjB
      obtain ⟨hpreX, hpreY⟩ := native_words_prefix hω hph hp hD hQ
        (by norm_num : (0 : ℤ) ≤ 1) hsQ hk hkQ
      obtain ⟨hsufX, hsufY⟩ := native_words_suffix hω hph hp hQ hB
        (by norm_num : (0 : ℤ) ≤ 1) hsB hj hjB
      rw [hjk, hmod] at hsufX hsufY
      exact ⟨fun h => hyX.trans (htX.trans ((hsufX h).symm.trans ((hpreX h).symm.trans (hcX h)))),
        fun h => hyY.trans (htY.trans ((hsufY h).symm.trans ((hpreY h).symm.trans (hcY h))))⟩)
  exact ⟨ψ, hmark, hproper, hchart, hout, hinn⟩

/-- An arbitrary current mate has no competing proper component at or above the period.
The high-factor classification is transported through the complete corner polynomial; it
does not require the mate to admit any chart. -/
theorem other_anchor_components_span_lt_period {F H Y Z : Diagram} {χ : Chart}
    (hχ : χ.IsProperLegal) (hchart : χ.IsChartOf F)
    (hT : IsConnectedSkew (SkewRibbonPeriod.interior χ.D))
    (hT₂ : 2 ≤ (SkewRibbonPeriod.interior χ.D).card)
    (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hY : Y ∈ edgeComponents (SkewRibbonPeriod.interior H))
    (hYwhole : cellSchur Y = cellSchur (χ.ω.compose (SkewRibbonPeriod.interior χ.D)))
    (hZ : Z ∈ edgeComponents (SkewRibbonPeriod.interior H)) (hne : Z ≠ Y) :
    (span Z : ℤ) < χ.ω.period := by
  classical
  let T := SkewRibbonPeriod.interior χ.D
  let μ := SkewRibbonPeriod.toCornerMark χ.ω
  let I := SkewRibbonPeriod.interior H
  have hω := hχ.2.2.2
  have hμ : μ.IsLegal := SkewRibbonPeriod.toCornerMark_isLegal hω
  have hIc : IsSkew I := CornerGluing.IsSkew.interior hH.1
  have hZc := isConnectedSkew_component hIc hZ
  have hanchor := hω.isConnectedSkew_compose hT
  let g := CornerGluing.cellSchur Z hZc.1
  have hgdvd : g ∣ CornerGluing.cellSchur (CornerGluing.diagramInterior (μ.compose χ.D))
      (hμ.connected_compose hχ.1).1.interior := by
    have hsrc := hω.isConnectedSkew_compose hχ.1
    have hwhole := (cellSchur_parent_eq hchart).trans hs
    have ht := SkewRibbonPeriod.interiorSchur_eq_of_cellSchur_eq hsrc hH hwhole
    have hbridge := CornerGluing.cellSchur_congr
      (congrArg CornerGluing.diagramInterior (SkewRibbonPeriod.toCornerMark_compose χ.ω χ.D))
      (hμ.connected_compose hχ.1).1.interior (CornerGluing.IsSkew.interior hsrc.1)
    rw [hbridge, ht]
    exact CornerGluing.component_cellSchur_dvd hIc hZ
  by_contra! hZbig
  have hgspan : μ.period ≤ (SkewCornerDescent.Matrix.polynomialSpan g : ℤ) := by
    rw [CornerGluing.polynomialSpan_cellSchur hZc]
    exact hZbig
  obtain ⟨C, hC⟩ := hμ.highSpan_factor_is_child hχ.1 hχ.2.1
    (CornerGluing.irreducible_cellSchur hZc) hgspan hgdvd
  have hCT : C.1 = T := by
    have hm := C.2
    change C.1 ∈ CornerGluing.edgeComponents T at hm
    rwa [CornerGluing.edgeComponents_eq_singleton hT.2, Finset.mem_singleton] at hm
  have hZwhole : cellSchur Z = cellSchur (χ.ω.compose T) := by
    have he := CornerGluing.cellSchur_eq_of_associated hZc.1
      (hμ.connected_compose
        (CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hχ.1.1) C.2)).1 hC
    rw [SkewRibbonPeriod.cellSchur_eq_corner hZc, SkewRibbonPeriod.cellSchur_eq_corner hanchor]
    exact he.trans (CornerGluing.cellSchur_congr
      ((congrArg μ.compose hCT).trans (SkewRibbonPeriod.toCornerMark_compose χ.ω T)) _ _)
  obtain ⟨Z₀, _, huniq⟩ := exists_unique_lower_anchor hχ hchart hT hT₂ hH hs
  have hWin {W : Diagram} (hW : W ∈ edgeComponents I)
      (he : cellSchur W = cellSchur (χ.ω.compose T)) :
      W ∈ edgeComponents I ∧ cellSchur W = cellSchur (χ.ω.compose T) ∧
        W.card = (χ.ω.compose T).card ∧ W.card < F.card := by
    have hWc := isConnectedSkew_component hIc hW
    have hWarea := card_eq_of_cellSchur_eq hWc hanchor he
    have hTmem : T ∈ edgeComponents (SkewRibbonPeriod.interior χ.D) := by
      rw [edgeComponents_eq_singleton hT.2, Finset.mem_singleton]
    refine ⟨hW, he, hWarea, ?_⟩
    rw [hWarea]
    exact card_compose_component_lt hχ hchart hTmem
  exact hne ((huniq Z (hWin hZ hZwhole)).trans (huniq Y (hWin hY hYwhole)).symm)

/-- The specified lower component supplies its proper chart at the strict lower area. This
retains the actual component rather than replacing it with an independently translated mate. -/
theorem single_anchor_lower_chart {n : ℕ} (hJ : JointPackage n) {F H Y : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hnl : ¬ LineInner χ.ω) (hn : F.card = n + 1)
    (hT : IsConnectedSkew (SkewRibbonPeriod.interior χ.D))
    (hT₂ : 2 ≤ (SkewRibbonPeriod.interior χ.D).card) (hH : IsConnectedSkew H)
    (hY : Y ∈ edgeComponents (SkewRibbonPeriod.interior H))
    (hYwhole : cellSchur Y = cellSchur (χ.ω.compose (SkewRibbonPeriod.interior χ.D))) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf Y ∧
      (ψ.ω = χ.ω ∨ ψ.ω = χ.ω.rotate) ∧ span ψ.D = span (SkewRibbonPeriod.interior χ.D) := by
  obtain ⟨_, ψ, hproper, hchart, hmark, hwhole⟩ :=
    lower_anchor_mem_fiber_and_chart hJ hχ hnl hn hT hT₂ hH hY hYwhole
  exact ⟨ψ, hproper, hchart, hmark, span_eq_of_cellSchur_eq hproper.1 hT hwhole⟩

/-- Whole equality fixes the position of the actual high component up to whole rotation.
The only input concerning the mate is the original whole equality and connectedness. -/
theorem single_anchor_placement {F H : Diagram} {χ : Chart}
    (hχ : χ.IsProperLegal) (hF : χ.IsChartOf F)
    (hp : 2 ≤ χ.ω.period)
    (hT : IsConnectedSkew (SkewRibbonPeriod.interior χ.D))
    (hT₂ : 2 ≤ (SkewRibbonPeriod.interior χ.D).card)
    (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H) :
    let T := SkewRibbonPeriod.interior χ.D
    let a := (minContent T - minContent χ.D) * χ.ω.period
    let b := ((span χ.D : ℤ) - (minContent T - minContent χ.D) - span T) * χ.ω.period
    ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H),
      cellSchur Y = cellSchur (χ.ω.compose T) ∧
      (span Y : ℤ) = (span T : ℤ) * χ.ω.period + χ.ω.widthZ ∧
      (minContent Y - minContent H = a ∨ minContent Y - minContent H = b) := by
  dsimp only
  let T := SkewRibbonPeriod.interior χ.D
  let G := χ.ω.compose χ.D
  have hω := hχ.2.2.2
  have hG : IsConnectedSkew G := hω.isConnectedSkew_compose hχ.1
  have hX := hω.isConnectedSkew_compose hT
  have hcG : χ.IsChartOf G := ⟨0, (translate_zero).symm⟩
  have hGH : cellSchur G = cellSchur H := (cellSchur_parent_eq hF).trans hs
  obtain ⟨A, hA, _⟩ := exists_unique_lower_anchor hχ hcG hT hT₂ hG rfl
  obtain ⟨B, hB, _⟩ := exists_unique_lower_anchor hχ hF hT hT₂ hH hs
  have hAc := isConnectedSkew_component (CornerGluing.IsSkew.interior hG.1) hA.1
  have hBc := isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hB.1
  have hAS : (span A : ℤ) = (span T : ℤ) * χ.ω.period + χ.ω.widthZ := by
    rw [span_eq_of_cellSchur_eq hAc hX hA.2.1, MarkedInner.span_compose_Z hω hT]
  have hBS : (span B : ℤ) = (span T : ℤ) * χ.ω.period + χ.ω.widthZ := by
    rw [span_eq_of_cellSchur_eq hBc hX hB.2.1, MarkedInner.span_compose_Z hω hT]
  have hpS : χ.ω.period ≤ (span B : ℤ) := by
    have hn := mul_le_mul_of_nonneg_right (span_pos hT) hω.period_pos.le
    have hw : 0 ≤ χ.ω.widthZ := hω.2.2.1.1
    rw [one_mul] at hn
    change χ.ω.period ≤ (span T : ℤ) * χ.ω.period at hn
    omega
  have hlowA (C : Diagram) (hC : C ∈ edgeComponents (SkewRibbonPeriod.interior G))
      (hn : C ≠ A) : span C < span B := by
    have h := other_anchor_components_span_lt_period hχ hcG hT hT₂ hG rfl hA.1 hA.2.1 hC hn
    omega
  have hlowB (C : Diagram) (hC : C ∈ edgeComponents (SkewRibbonPeriod.interior H))
      (hn : C ≠ B) : span C < span B := by
    have h := other_anchor_components_span_lt_period hχ hF hT hT₂ hH hs hB.1 hB.2.1 hC hn
    omega
  have hAA : CornerGluing.cellSchur B hBc.1 = CornerGluing.cellSchur A hAc.1 := by
    rw [← SkewRibbonPeriod.cellSchur_eq_corner hBc, ← SkewRibbonPeriod.cellSchur_eq_corner hAc]
    exact hB.2.1.trans hA.2.1.symm
  have hGH' : CornerGluing.cellSchur G hG.1 = CornerGluing.cellSchur H hH.1 := by
    rw [← SkewRibbonPeriod.cellSchur_eq_corner hG, ← SkewRibbonPeriod.cellSchur_eq_corner hH]
    exact hGH
  have hplace := anchor_position_eq_or_reflected hG hH hBc hA.1 hB.1 hAA rfl hlowA hlowB hGH'
  change minContent B - minContent H = minContent A - minContent G ∨
    minContent B - minContent H = (span G : ℤ) - (minContent A - minContent G) - span B at hplace
  have hpos := source_anchor_position hχ.1 hω hp hT hA.1 hAS
  have hGs := MarkedInner.span_compose_Z hω hχ.1
  refine ⟨B, hB.1, hB.2.1, hBS, ?_⟩
  rcases hplace with he | he
  · exact Or.inl (by rw [he, hpos]; ring)
  · right
    rw [he, hpos, hBS, hGs]
    ring

/-- A genuine chart produced on the original returns that original in the source's
prescribed fiber by the current key comparison. -/
theorem single_anchor_fiber_of_original_chart {n : ℕ} (hJ : JointPackage n)
    {F H : Diagram} {χ ψ : Chart} (hχ : χ.IsSourceMinimal F)
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hn : F.card = n + 1) (hψ : ψ.IsProperLegal) (hψH : ψ.IsChartOf H) :
    HasProperChart H ∧ H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  let hroot : HasProperChart H := ⟨ψ, hψ, hψH⟩
  exact ⟨hroot, mem_fiber_of_current_rooted_mate hJ hF hH hwhole hn hχ hroot⟩

private theorem closed_words_of_reflect {D : Diagram} (hD : IsConnectedSkew D) {k : ℤ}
    (hk : 0 ≤ k) (hN : k ≤ (span D : ℤ)) :
    Xw (rotate D) ((span D : ℤ) - k) = Yw D k ∧
      Yw (rotate D) ((span D : ℤ) - k) = Xw D k := by
  rcases eq_or_lt_of_le hk with rfl | hk
  · have hp := span_pos (isConnectedSkew_rotate hD)
    rw [sub_zero, ← span_rotate (D := D), Xw_span hp, Yw_span hp, Yw_zero, Xw_zero]
    exact ⟨rfl, rfl⟩
  rcases eq_or_lt_of_le hN with rfl | hN
  · rw [sub_self, Xw_zero, Yw_zero, Yw_span (span_pos hD), Xw_span (span_pos hD)]
    exact ⟨rfl, rfl⟩
  have hp : (span (rotate D) : ℤ) = (span D : ℤ) := by rw [span_rotate]
  rw [Xw_of_mem (P := rotate D) (by omega) (by omega), Yw_of_mem (P := rotate D) (by omega) (by omega),
    Xw_of_mem (P := D) (by omega) hN, Yw_of_mem (P := D) (by omega) hN,
    wordB_rotate hD, wordA_rotate hD, sub_sub_cancel]
  exact ⟨rfl, rfl⟩

private theorem reflected_anchor_cut_height {H Y : Diagram} (hH : IsConnectedSkew H)
    (hY : Y ∈ edgeComponents (SkewRibbonPeriod.interior H))
    {a : ℤ} (hpos : minContent Y = minContent H + a) (ha : 0 < a)
    (haN : a < (span H : ℤ)) :
    hwd (rotate H) ((span H : ℤ) - a) = 1 := by
  have hHn := span_eq_of_isConnectedSkew hH
  have hYc := isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hY
  have hrspan : span (rotate H) = span H := span_rotate
  rw [hwd_eq_height (isConnectedSkew_rotate hH) (by omega) (by omega),
    SkewRibbonPeriod.height_rotate_at hH,
    show minContent H + ((span H : ℤ) - 1 - ((span H : ℤ) - a)) = minContent Y - 1 by omega]
  apply anchor_adjacent_diagonal_height hH hY
    (c := minContent Y - 1) (d := minContent Y)
  · exact (isConnectedSkew_iff_diagonal.mp hH).mem_contents_iff.mpr ⟨by omega, by omega⟩
  · intro h
    have := minContent_le h
    omega
  · exact minContent_mem hYc.2.1
  · omega
  · omega

/-- A literal positioned tail beginning at the selected block fixes the complete reflected
coframe through the horizon, including the coefficient at the cut itself. -/
theorem coframe_band_of_literal_anchor_tail {F H A B : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hN : span F = span H)
    (hA : A ∈ edgeComponents (SkewRibbonPeriod.interior F))
    (hB : B ∈ edgeComponents (SkewRibbonPeriod.interior H))
    {a : ℕ} (ha : 0 < a) (haN : a < span F)
    (hposA : minContent A = minContent F + a) (hposB : minContent B = minContent H + a)
    (hwords : ∀ k : ℤ, (a : ℤ) ≤ k → k ≤ (span F : ℤ) →
      Xw F k = Xw H k ∧ Yw F k = Yw H k) {j : ℕ} (hj : j ≤ span F - a) :
    (cellPhysicalCoframe (rotate F)).coeff j = (cellPhysicalCoframe (rotate H)).coeff j := by
  let c := span F - a
  have hc : (c : ℤ) = (span F : ℤ) - a := by dsimp [c]; omega
  have hd : ((c + 1 : ℕ) : ℤ) - 1 = (span F : ℤ) - a := by omega
  have hcF : c + 1 ≤ span (rotate F) := by rw [span_rotate]; omega
  have hcH : c + 1 ≤ span (rotate H) := by rw [span_rotate, ← hN]; omega
  apply cell_coframe_window_of_words (isConnectedSkew_rotate hF)
    (isConnectedSkew_rotate hH) (Nat.succ_pos c) hcF hcH _ _ _ (by omega : j < c + 1)
  · rw [hd]
    exact reflected_anchor_cut_height hF hA hposA (by omega) (by omega)
  · rw [hd, hN]
    exact reflected_anchor_cut_height hH hB hposB (by omega) (by omega)
  · intro k hk
    let z := (span F : ℤ) - k
    have hz : (a : ℤ) ≤ z := by dsimp [z]; omega
    have hzn : z ≤ (span F : ℤ) := by dsimp [z]; omega
    have hz₀ : 0 ≤ z := by omega
    have ⟨xF, yF⟩ := closed_words_of_reflect hF hz₀ hzn
    have ⟨xH, yH⟩ := closed_words_of_reflect hH hz₀ (by rwa [← hN])
    rw [← hN] at xH yH
    have he : (span F : ℤ) - z = k := by dsimp only [z]; ring
    rw [he] at xF yF xH yH
    have hw := hwords z hz hzn
    exact ⟨xF.trans (hw.2.trans xH.symm), yF.trans (hw.1.trans yH.symm)⟩

/-- A literal positioned anchor and equality of the lower coframe before its
initial cut identify the whole closed lower window, including the anchor's two cuts. -/
theorem lower_window_words_of_literal_anchor {F H A B : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hA : A ∈ edgeComponents (SkewRibbonPeriod.interior F))
    (hB : B ∈ edgeComponents (SkewRibbonPeriod.interior H))
    {p : ℕ} (hpF : p < span F) (hpH : p < span H)
    (ha : minContent A = minContent F + p) (hb : minContent B = minContent H + p)
    {v : ℤ × ℤ} (hAB : B = translate v A)
    (hband : ∀ i < p, (cellPhysicalCoframe F).coeff i = (cellPhysicalCoframe H).coeff i)
    {k : ℤ} (hk : 0 ≤ k) (hkA : k ≤ (p : ℤ) + span A) :
    Xw F k = Xw H k ∧ Yw F k = Yw H k := by
  by_cases h : k < (p : ℤ)
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    have hj : j < p := by exact_mod_cast h
    exact cell_words_eq_of_coframe_prefix hF hH (hj.trans hpF) (hj.trans hpH)
      (fun i hi => hband i (hi.trans_lt hj))
  · let j := k - (p : ℤ)
    have hj : 0 ≤ j := by dsimp only [j]; omega
    have hjA : j ≤ (span A : ℤ) := by dsimp only [j]; omega
    have hjB : j ≤ (span B : ℤ) := by rw [hAB, span_translate]; exact hjA
    have hAc := isConnectedSkew_component (CornerGluing.IsSkew.interior hF.1) hA
    obtain ⟨hAx, hAy⟩ := closed_words_of_positioned_anchor hF hA ha hj hjA
    obtain ⟨hBx, hBy⟩ := closed_words_of_positioned_anchor hH hB hb hj hjB
    obtain ⟨hx, hy⟩ := anchor_words_translate hAc v hj hjA
    change Xw (translate v A) j = Xw A j at hx
    change Yw (translate v A) j = Yw A j at hy
    rw [← hAB] at hx hy
    have hpos : (p : ℤ) + j = k := by dsimp only [j]; ring
    rw [hpos] at hAx hAy hBx hBy
    exact ⟨hAx.trans (hx.symm.trans hBx.symm), hAy.trans (hy.symm.trans hBy.symm)⟩

/-- An actual simple-pole receipt at a reflected first discrepancy contradicts regularity
of the outgoing discrepancy. The exponent is strictly inside the original longer
exterior, not bounded by the short context's span. -/
theorem literal_anchor_tail_of_first_head_pole {F H A B Y : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    {hY : IsConnectedSkew Y} (c : SkewCornerDescent.Matrix.SelectedCoordinate Y hY)
    (hA : A ∈ edgeComponents (SkewRibbonPeriod.interior F))
    (hB : B ∈ edgeComponents (SkewRibbonPeriod.interior H))
    {a : ℕ} (ha : 0 < a) (haN : a < span F)
    (hposA : minContent A = minContent F + a) (hposB : minContent B = minContent H + a)
    (hwords : ∀ k : ℤ, (a : ℤ) ≤ k → k ≤ (span F : ℤ) →
      Xw F k = Xw H k ∧ Yw F k = Yw H k)
    (hreg : ∀ k < a, ∃ d : c.RegularRing, c.regularEmbedding d =
      (cellPhysicalCoframe F).coeff k - (cellPhysicalCoframe H).coeff k)
    (hpole : ∀ k : ℕ, span F - a < k → k < a →
      (∀ j < k, (cellPhysicalCoframe (rotate F)).coeff j =
        (cellPhysicalCoframe (rotate H)).coeff j) →
      (cellPhysicalCoframe (rotate F)).coeff k ≠ (cellPhysicalCoframe (rotate H)).coeff k →
      ∃ d : c.RegularRing, c.regularResidue d ≠ 0 ∧ c.regularEmbedding d =
        SkewCornerDescent.Matrix.originalMap (CornerGluing.cellSchur Y hY.1) *
          ((cellPhysicalCoframe (rotate F)).coeff k -
            (cellPhysicalCoframe (rotate H)).coeff k)) :
    ∃ v : ℤ × ℤ, H = translate v F := by
  have hN := span_eq_of_cellSchur_eq hF hH hs
  have htail := fun j hj =>
    coframe_band_of_literal_anchor_tail hF hH hN hA hB ha haN hposA hposB hwords (j := j) hj
  have hliteral : cellProfile F = cellProfile H := by
    by_contra hne
    obtain ⟨k, htk, hkN, hbefore, hdiff, hopp⟩ :=
      coframe_discrepancy_beyond_anchor_tail hF hH hs htail hne
    have hka : k < a := by omega
    obtain ⟨u, hu⟩ := hreg k hka
    have hbefore' (j : ℕ) (hj : j < k) := (hbefore j hj).2
    have hd : (cellPhysicalCoframe (rotate F)).coeff k ≠
        (cellPhysicalCoframe (rotate H)).coeff k := by
      intro he
      apply hdiff
      simpa only [he, sub_self, neg_zero, sub_eq_zero] using hopp
    obtain ⟨v, hv, hve⟩ := hpole k htk hka hbefore' hd
    let f := CornerGluing.cellSchur Y hY.1
    have hco : v = -((algebraMap CornerGluing.Lambda c.RegularRing f) * u) := by
      apply c.regularEmbedding_injective
      rw [hve, map_neg, map_mul, c.regularEmbedding_polynomial, hu, hopp, mul_neg, neg_neg]
    have hz : c.residueMap f = 0 := (c.residueMap_eq_zero_iff f).2 dvd_rfl
    exact hv (by rw [hco, map_neg, map_mul, c.regularResidue_polynomial, hz, zero_mul, neg_zero])
  exact exists_translate_of_cellProfile_eq hF hH hliteral

/-- The balanced original has no unobserved exterior once both directed first-period
coframe observations have returned. Decode in the mark of the actual lower chart. -/
theorem single_anchor_balanced_return_of_bands {n : ℕ} (hJ : JointPackage n)
    {F H Y : Diagram} {χ ψ : Chart} (hχ : χ.IsSourceMinimal F)
    (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H) (hn : F.card = n + 1)
    (hψ : ψ.IsProperLegal) (hψY : ψ.IsChartOf Y)
    (hmark : ψ.ω = χ.ω ∨ ψ.ω = χ.ω.rotate) (hp : 2 ≤ χ.ω.period)
    (hY : Y ∈ edgeComponents (SkewRibbonPeriod.interior H))
    (hpos : minContent Y = minContent H + χ.ω.period)
    (hM : span χ.D = span ψ.D + 2)
    (hR : ∀ k < χ.ω.period.toNat,
      (cellPhysicalCoframe H).coeff k = (cellPhysicalCoframe (ψ.ω.compose χ.D)).coeff k)
    (hL : ∀ k < χ.ω.period.toNat, (cellPhysicalCoframe (rotate H)).coeff k =
      (cellPhysicalCoframe (rotate (ψ.ω.compose χ.D))).coeff k) :
    HasProperChart H ∧ H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  have hF := isConnectedSkew_of_isSourceMinimal hχ
  have hω := hχ.1.2.2.2
  have hη := hψ.2.2.2
  have hGc := hη.isConnectedSkew_compose hχ.1.1
  have hp' : ψ.ω.period = χ.ω.period := by
    rcases hmark with h | h
    · rw [h]
    · rw [h, MarkedInner.period_rotate]
  have hps : 2 ≤ ψ.ω.period := by rwa [hp']
  have hG : cellSchur (ψ.ω.compose χ.D) = cellSchur F := by
    refine Eq.trans ?_ (cellSchur_parent_eq hχ.2.1)
    rcases hmark with h | h
    · rw [h]
    · rw [h]
      exact (cellSchur_compose_eq_rotate_compose hω hχ.1.1 hχ.1.1 rfl).symm
  have hNG := span_eq_of_cellSchur_eq hH hGc (hS.symm.trans hG.symm)
  have hGNs := MarkedInner.span_compose_Z hη hχ.1.1
  have hGpos : ψ.ω.period ≤ (span (ψ.ω.compose χ.D) : ℤ) := by
    have h := mul_le_mul_of_nonneg_right (span_pos hχ.1.1) hη.period_pos.le
    have hw : 0 ≤ ψ.ω.widthZ := hη.2.2.1.1
    rw [one_mul] at h
    omega
  have hleft (k : ℤ) (hk : 0 ≤ k) (hkp : k < ψ.ω.period) :
      Xw H k = Xw (ψ.ω.compose χ.D) k ∧ Yw H k = Yw (ψ.ω.compose χ.D) k := by
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    have hpz := Int.toNat_of_nonneg hω.period_pos.le
    have hj : j < χ.ω.period.toNat := by omega
    exact cell_words_eq_of_coframe_prefix hH hGc (by omega) (by omega)
      (fun i hi => hR i (hi.trans_lt hj))
  have hright (k : ℤ) (hk : (span H : ℤ) - ψ.ω.period < k) (hkn : k ≤ (span H : ℤ)) :
      Xw H k = Xw (ψ.ω.compose χ.D) k ∧ Yw H k = Yw (ψ.ω.compose χ.D) k := by
    let j := ((span H : ℤ) - k).toNat
    have hcast : (j : ℤ) = (span H : ℤ) - k := Int.toNat_of_nonneg (by omega)
    have hpz := Int.toNat_of_nonneg hω.period_pos.le
    have hj : j < χ.ω.period.toNat := by omega
    have hcH := isConnectedSkew_rotate hH
    have hcG := isConnectedSkew_rotate hGc
    have hjH : j < span (rotate H) := by rw [span_rotate]; omega
    have hjG : j < span (rotate (ψ.ω.compose χ.D)) := by rw [span_rotate]; omega
    obtain ⟨hX, hY⟩ := cell_words_eq_of_coframe_prefix hcH hcG hjH hjG
      (fun i hi => hL i (hi.trans_lt hj))
    have hk₀ : 0 ≤ k := by omega
    obtain ⟨xH, yH⟩ := closed_words_of_reflect hH hk₀ hkn
    obtain ⟨xG, yG⟩ := closed_words_of_reflect hGc hk₀ (by rwa [← hNG])
    rw [← hNG, ← hcast] at xG yG
    rw [← hcast] at xH yH
    exact ⟨yH.symm.trans (hY.trans yG), xH.symm.trans (hX.trans xG)⟩
  obtain ⟨J, _, hJp, hJH, _, _⟩ :=
    proper_chart_of_balanced_anchor_windows hH hχ.1.1 hψ.1 hη hps
      (show (⟨ψ.D, ψ.ω⟩ : Chart).IsChartOf Y from hψY) hM hNG
      (fun j hj hjs => closed_words_of_positioned_anchor hH hY (by rwa [hp']) hj hjs) hleft hright
  exact single_anchor_fiber_of_original_chart hJ hχ hF hH hS hn hJp hJH

private theorem translated_end_coframes {D E : Diagram} (hE : IsConnectedSkew E)
    {v : ℤ × ℤ} (h : D = translate v E) :
    cellPhysicalCoframe D = cellPhysicalCoframe E ∧
      cellPhysicalCoframe (rotate D) = cellPhysicalCoframe (rotate E) := by
  rw [h, rotate_translate_eq]
  exact ⟨cellPhysicalCoframe_translate hE v,
    cellPhysicalCoframe_translate (isConnectedSkew_rotate hE) (-v)⟩

-- The source frames are already normalized here; the cap argument does not unfold
-- either of the two frame-producing existentials.
set_option maxHeartbeats 4500000 in
private theorem balanced_bands_of_normalized_frames {G H A Y : Diagram}
    {hYc : IsConnectedSkew Y} (c : SkewCornerDescent.Matrix.SelectedCoordinate Y hYc)
    {r s : ℕ} (P : CornerGluing.Profile r) (Q : CornerGluing.Profile s)
    (b : SkewCornerDescent.Matrix.SelectedCoordinate.OriginalSelectedBlocks (hD := hYc) P)
    (d : SkewCornerDescent.Matrix.SelectedCoordinate.OriginalSelectedBlocks (hD := hYc) Q)
    (hPC : SkewCornerDescent.Matrix.SelectedCoordinate.originalSelectedCount (hD := hYc) P = 1)
    (hQC : SkewCornerDescent.Matrix.SelectedCoordinate.originalSelectedCount (hD := hYc) Q = 1)
    (hPmax : ∀ C ∈ edgeComponents (CornerGluing.diagramInterior P.cells),
      CornerGluing.span C ≤ (c.top : ℕ))
    (hQmax : ∀ C ∈ edgeComponents (CornerGluing.diagramInterior Q.cells),
      CornerGluing.span C ≤ (c.top : ℕ))
    (hPQ : P.schur = Q.schur) {p : ℕ} (hp : p ≤ (c.top : ℕ))
    (hpa : P.zeta (SkewCornerDescent.Matrix.interiorBlockLast P b.val.val).castSucc = (p : ℤ))
    (hqa : Q.zeta (SkewCornerDescent.Matrix.interiorBlockLast Q d.val.val).castSucc = (p : ℤ))
    (hpb : P.xi 0 - P.xi b.val.val.succ = (p : ℤ))
    (hqb : Q.xi 0 - Q.xi d.val.val.succ = (p : ℤ))
    {v w u z : ℤ × ℤ} (hv : G = translate v P.cells) (hu : H = translate u Q.cells)
    (hw : A = translate w (SkewCornerDescent.Matrix.interiorBlockProfile P b.val.val
      (SkewCornerDescent.Matrix.SelectedCoordinate.originalBlockSelected_nonempty P b.val b.property)).cells)
    (hz : Y = translate z (SkewCornerDescent.Matrix.interiorBlockProfile Q d.val.val
      (SkewCornerDescent.Matrix.SelectedCoordinate.originalBlockSelected_nonempty Q d.val d.property)).cells)
    (hsource : ∀ k < p, (cellPhysicalCoframe G).coeff k = (cellPhysicalCoframe A).coeff k ∧
      (cellPhysicalCoframe (rotate G)).coeff k = (cellPhysicalCoframe (rotate A)).coeff k) :
    ∀ k < p, (cellPhysicalCoframe H).coeff k = (cellPhysicalCoframe Y).coeff k ∧
      (cellPhysicalCoframe (rotate H)).coeff k = (cellPhysicalCoframe (rotate Y)).coeff k := by
  have hg := translated_end_coframes P.isConnectedSkew_cells hv
  have ha := translated_end_coframes (CornerGluing.Profile.isConnectedSkew_cells _) hw
  have hh := translated_end_coframes Q.isConnectedSkew_cells hu
  have hy := translated_end_coframes (CornerGluing.Profile.isConnectedSkew_cells _) hz
  have hnat (k : ℕ) (hk : k < p) := hsource k hk
  simp only [hg.1, hg.2, ha.1, ha.2] at hnat
  have hband := one_anchor_two_bands_of_source_windows c P Q b d hPC hQC hPmax hQmax hPQ
    hp hpa hqa hpb hqb hnat
  intro k hk
  rw [hh.1, hh.2, hy.1, hy.2]
  exact hband k hk

-- The cap comparison reduces two different dependent original index types.
set_option maxHeartbeats 6500000 in
private theorem balanced_bands_of_positioned_anchors {G H A Y : Diagram}
    (hGc : IsConnectedSkew G) (hH : IsConnectedSkew H) (hYc : IsConnectedSkew Y)
    (hGH : cellSchur G = cellSchur H)
    (c : SkewCornerDescent.Matrix.SelectedCoordinate Y hYc)
    (hA : A ∈ edgeComponents (SkewRibbonPeriod.interior G))
    (hY : Y ∈ edgeComponents (SkewRibbonPeriod.interior H))
    (hAf : CornerGluing.cellSchur Y hYc.1 =
      CornerGluing.cellSchur A
        (isConnectedSkew_component (CornerGluing.IsSkew.interior hGc.1) hA).1)
    (hlowG : ∀ C ∈ edgeComponents (SkewRibbonPeriod.interior G), C ≠ A →
      CornerGluing.span C < (c.top : ℕ))
    (hlowH : ∀ C ∈ edgeComponents (SkewRibbonPeriod.interior H), C ≠ Y →
      CornerGluing.span C < (c.top : ℕ))
    {p : ℕ} (hp : p ≤ (c.top : ℕ))
    (ha : minContent A = minContent G + p) (hy : minContent Y = minContent H + p)
    (hN : (span G : ℤ) = 2 * p + (c.top : ℤ))
    (hsource : ∀ k < p,
      (cellPhysicalCoframe G).coeff k = (cellPhysicalCoframe A).coeff k ∧
      (cellPhysicalCoframe (rotate G)).coeff k = (cellPhysicalCoframe (rotate A)).coeff k) :
    ∀ k < p,
      (cellPhysicalCoframe H).coeff k = (cellPhysicalCoframe Y).coeff k ∧
      (cellPhysicalCoframe (rotate H)).coeff k = (cellPhysicalCoframe (rotate Y)).coeff k := by
  have hNs := span_eq_of_cellSchur_eq hGc hH hGH
  obtain ⟨r, P, b, v, w, hv, hw, hPC, hPmax, hpa, hpb⟩ :=
    normalized_single_anchor_frame hGc c hA hAf hlowG
  obtain ⟨s, Q, d, u, z, hu, hz, hQC, hQmax, hqa, hqb⟩ :=
    normalized_single_anchor_frame hH c hY rfl hlowH
  have hPQ : P.schur = Q.schur := by
    have he : CornerGluing.cellSchur G hGc.1 = CornerGluing.cellSchur H hH.1 := by
      rw [← SkewRibbonPeriod.cellSchur_eq_corner hGc, ← SkewRibbonPeriod.cellSchur_eq_corner hH]
      exact hGH
    exact (CornerGluing.cellSchur_eq_profile hGc P v hv).symm.trans
      (he.trans (CornerGluing.cellSchur_eq_profile hH Q u hu))
  change P.zeta _ = minContent A - minContent G at hpa
  change P.xi 0 - P.xi _ = (span G : ℤ) - (minContent A - minContent G) - (c.top : ℤ) at hpb
  change Q.zeta _ = minContent Y - minContent H at hqa
  change Q.xi 0 - Q.xi _ = (span H : ℤ) - (minContent Y - minContent H) - (c.top : ℤ) at hqb
  exact balanced_bands_of_normalized_frames c P Q b d hPC hQC hPmax hQmax hPQ
    hp (by omega) (by omega) (by omega) (by omega) hv hu hw hz hsource

-- The kernel reduces the two normalized original frames and their dependent cap transports.
set_option maxHeartbeats 4500000 in
/-- Two one-period exteriors restore the specified original in every legal mark.
The actual cap pair supplies the end bands; the balanced chart is not an input. -/
theorem restore_single_anchor_two_periods {n : ℕ} (hJ : JointPackage n)
    {F H : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F) (hnl : ¬ LineInner χ.ω)
    (hp : 2 ≤ χ.ω.period) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hn : F.card = n + 1)
    (hT : IsConnectedSkew (SkewRibbonPeriod.interior χ.D))
    (hT₂ : 2 ≤ (SkewRibbonPeriod.interior χ.D).card)
    (hM : span χ.D = span (SkewRibbonPeriod.interior χ.D) + 2) :
    HasProperChart H ∧ H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  let T := SkewRibbonPeriod.interior χ.D
  let G := χ.ω.compose χ.D
  let p := χ.ω.period
  have hω := hχ.1.2.2.2
  have hD := hχ.1.1
  have hGc := hω.isConnectedSkew_compose hD
  have hcG : χ.IsChartOf G := ⟨0, (translate_zero).symm⟩
  have hGH : cellSchur G = cellSchur H := (cellSchur_parent_eq hχ.2.1).trans hs
  have hNs := span_eq_of_cellSchur_eq hGc hH hGH
  have hGspan := MarkedInner.span_compose_Z hω hD
  have hM' : (span χ.D : ℤ) = (span T : ℤ) + 2 := by exact_mod_cast hM
  have hN : (span G : ℤ) = (span T : ℤ) * p + 2 * p + χ.ω.widthZ := by
    change (span G : ℤ) = (span T : ℤ) * χ.ω.period + 2 * χ.ω.period + χ.ω.widthZ
    rw [hGspan, hM', add_mul]
  have hcoarse : minContent T - minContent χ.D = 1 := by
    have ht : (span T : ℤ) = maxContent T - minContent T + 1 := span_eq_of_isConnectedSkew hT
    have hd := span_eq_of_isConnectedSkew hD
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (minContent_mem hT.2.1)
    obtain ⟨y, hy, hf⟩ := Finset.mem_image.mp (maxContent_mem hT.2.1)
    have hlo := (CornerGluing.interior_content_strict hD hx).1
    have hhi := (CornerGluing.interior_content_strict hD hy).2
    change minContent χ.D < content x at hlo
    change content y < maxContent χ.D at hhi
    change content x = minContent T at he
    change content y = maxContent T at hf
    omega
  obtain ⟨Y, hY, hYf, hYspan, hYpos⟩ := single_anchor_placement hχ.1 hχ.2.1 hp hT hT₂ hH hs
  have hYp : minContent Y = minContent H + p := by
    change minContent Y - minContent H = (minContent T - minContent χ.D) * p ∨
      minContent Y - minContent H =
        ((span χ.D : ℤ) - (minContent T - minContent χ.D) - span T) * p at hYpos
    rw [hcoarse, one_mul, hM', show (span T : ℤ) + 2 - 1 - span T = 1 by ring,
      one_mul] at hYpos
    omega
  obtain ⟨A, hA, _⟩ := exists_unique_lower_anchor hχ.1 hcG hT hT₂ hGc rfl
  have hAc := isConnectedSkew_component (CornerGluing.IsSkew.interior hGc.1) hA.1
  have hYc := isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hY
  have hAS : (span A : ℤ) = (span T : ℤ) * p + χ.ω.widthZ := by
    rw [span_eq_of_cellSchur_eq hAc (hω.isConnectedSkew_compose hT) hA.2.1,
      MarkedInner.span_compose_Z hω hT]
  have hAp : minContent A = minContent G + p := by
    have he := source_anchor_position hD hω hp hT hA.1 hAS
    change minContent A = minContent G + (minContent T - minContent χ.D) * p at he
    simpa only [hcoarse, one_mul] using he
  obtain ⟨ψ, hψp, hψY, hmark, hψspan⟩ := single_anchor_lower_chart hJ hχ hnl hn hT hT₂ hH hY hYf
  obtain ⟨φ, hφmark, _, hφp, hφA⟩ := source_anchor_chart hD hω hp hT hT₂ hA.1 hAS
  obtain ⟨c⟩ := SkewCornerDescent.Matrix.exists_selectedCoordinate hYc
  have htop : (c.top : ℤ) = (span Y : ℤ) := by exact_mod_cast c.span_eq
  have hpp : p ≤ (c.top : ℤ) := by
    have hm := mul_le_mul_of_nonneg_right (span_pos hT) hω.period_pos.le
    have hw : 0 ≤ χ.ω.widthZ := hω.2.2.1.1
    rw [one_mul] at hm
    change p ≤ (span T : ℤ) * p at hm
    change (span Y : ℤ) = (span T : ℤ) * p + χ.ω.widthZ at hYspan
    omega
  have hlowG (C : Diagram) (hC : C ∈ edgeComponents (SkewRibbonPeriod.interior G)) (he : C ≠ A) :
      CornerGluing.span C < (c.top : ℕ) := by
    have h := other_anchor_components_span_lt_period hχ.1 hcG hT hT₂ hGc rfl hA.1 hA.2.1 hC he
    change (CornerGluing.span C : ℤ) < p at h
    omega
  have hlowH (C : Diagram) (hC : C ∈ edgeComponents (SkewRibbonPeriod.interior H)) (he : C ≠ Y) :
      CornerGluing.span C < (c.top : ℕ) := by
    have h := other_anchor_components_span_lt_period hχ.1 hχ.2.1 hT hT₂ hH hs hY hYf hC he
    change (CornerGluing.span C : ℤ) < p at h
    omega
  have hAf : CornerGluing.cellSchur Y hYc.1 = CornerGluing.cellSchur A hAc.1 := by
    rw [← SkewRibbonPeriod.cellSchur_eq_corner hYc, ← SkewRibbonPeriod.cellSchur_eq_corner hAc]
    exact hYf.trans hA.2.1.symm
  have hsource (k : ℕ) (hk : k < p.toNat) :
      (cellPhysicalCoframe G).coeff k = (cellPhysicalCoframe A).coeff k ∧
      (cellPhysicalCoframe (rotate G)).coeff k = (cellPhysicalCoframe (rotate A)).coeff k := by
    have hφ : (⟨φ.D, χ.ω⟩ : Chart).IsChartOf A := by
      rcases φ with ⟨E, η⟩
      cases hφmark
      exact hφA
    exact chart_end_coframes_eq hω hp hD hφp.1 hcG hφ hk
  have hpz : (p.toNat : ℤ) = p := Int.toNat_of_nonneg hω.period_pos.le
  have hbCo := balanced_bands_of_positioned_anchors hGc hH hYc hGH c hA.1 hY hAf hlowG hlowH
    (p := p.toNat) (by omega) (by rw [hpz]; exact hAp) (by rw [hpz]; exact hYp)
    (by
      rw [hpz, htop]
      change (span Y : ℤ) = (span T : ℤ) * p + χ.ω.widthZ at hYspan
      linarith) hsource
  have hp' : ψ.ω.period = χ.ω.period := by
    rcases hmark with h | h
    · rw [h]
    · rw [h, MarkedInner.period_rotate]
  have hψper : 2 ≤ ψ.ω.period := by omega
  have hpCo (k : ℕ) (hk : k < p.toNat) :=
    chart_end_coframes_eq hψp.2.2.2 hψper hψp.1 hD
      (show (⟨ψ.D, ψ.ω⟩ : Chart).IsChartOf Y from hψY)
      (show (⟨χ.D, ψ.ω⟩ : Chart).IsChartOf (ψ.ω.compose χ.D) from
        ⟨0, SkewGluing.translate_zero.symm⟩)
      (show k < ψ.ω.period.toNat by rwa [hp'])
  exact single_anchor_balanced_return_of_bands hJ hχ hH hs hn hψp hψY hmark hp hY hYp
    (by omega) (fun k hk => (hbCo k hk).1.trans (hpCo k hk).1)
    (fun k hk => (hbCo k hk).2.trans (hpCo k hk).2)

end SkewAreaInduction
