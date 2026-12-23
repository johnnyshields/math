/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Boundary.TwoWindowMixed
import SkewGluing.MixedFold
import SkewRibbonRecognition.Comparison.ActualSupport

/-! The end windows and supplemental copies of `ge:two-window`. -/

namespace SkewRibbonRecognition

open SkewGluing

/-- The actual cells at both ends and the complete copy and supplement list in the chart's
placement in `F`. -/
def TwoWindowCells (F A : Diagram) (K : MarkedInner) : Prop :=
  ∃ u : ℤ × ℤ,
    F = translate u (K.compose A) ∧
    F.filter (fun x => content x ≤ minContent F + K.period - 1) =
      translate (u + K.origin A (sw A))
        (K.E.filter fun x => content x ≤ minContent K.E + K.period - 1) ∧
    F.filter (fun x => maxContent F - K.period + 1 ≤ content x) =
      translate (u + K.origin A (ne A))
        (K.E.filter fun x => minContent K.E + K.width ≤ content x) ∧
    (∀ x, x ∈ F ↔
      (∃ a ∈ A, x ∈ translate (u + K.origin A a) K.E) ∨
      ∃ a ∈ A, K.SameRibbon A a ∧
        x ∈ translate (u + (K.origin A a + K.supplementalShift)) K.upper) ∧
    ∀ a ∈ A, K.SameRibbon A a → ∀ x ∈ translate
      (u + (K.origin A a + K.supplementalShift)) K.upper,
      minContent F + K.period - 1 < content x ∧ content x < maxContent F - K.period + 1

/-- The placement recovered by a legal chart gives both genuine end windows and locates each
supplement in the same coordinates as its main copies. -/
theorem two_window_cells {F A : Diagram} {K : MarkedInner}
    (hA : IsConnectedSkew A) (hK : K.IsLegal) (hF : (Chart.mk A K).IsChartOf F) :
    TwoWindowCells F A K := by
  classical
  obtain ⟨u, hu⟩ := hF
  change F = translate u (K.compose A) at hu
  have hne : (K.compose A).Nonempty := (hK.isConnectedSkew_compose hA).2.1
  refine ⟨u, hu, ?_, ?_, ?_, ?_⟩
  · rw [← SkewGluing.translate_translate, ← hK.compose_first_window hA]
    ext x
    rw [hu, minContent_translate hne, hK.minContent_compose hA]
    simp only [Finset.mem_filter, mem_translate, MarkedInner.content_sub]
    constructor <;> rintro ⟨hx, hc⟩ <;> exact ⟨hx, by omega⟩
  · rw [← SkewGluing.translate_translate, ← hK.compose_last_window hA]
    ext x
    rw [hu, maxContent_translate hne, hK.maxContent_compose hA]
    simp only [Finset.mem_filter, mem_translate, MarkedInner.content_sub]
    constructor <;> rintro ⟨hx, hc⟩ <;> exact ⟨hx, by omega⟩
  · intro x
    rw [hu, mem_translate, MarkedInner.mem_compose hA.2.1]
    simp only [mem_translate, sub_add_eq_sub_sub]
  · intro a ha hr x hx
    rw [← SkewGluing.translate_translate u, mem_translate, mem_translate] at hx
    have hc := hK.upper_content hx
    rw [MarkedInner.content_sub, MarkedInner.content_sub, content_add, MarkedInner.content_origin,
      MarkedInner.content_supplementalShift, add_zero] at hc
    have hmin := minContent_le (content_mem_contents ha)
    have hnext := le_maxContent (content_mem_contents hr.1)
    have he : content (a.1 - 1, a.2) = content a + 1 := by simp [content]; ring
    rw [he] at hnext
    rw [hu, minContent_translate hne, maxContent_translate hne, hK.minContent_compose hA,
      hK.maxContent_compose hA]
    have hf := hK.period_pos
    have h1 := mul_le_mul_of_nonneg_right hmin hf.le
    have h2 := mul_le_mul_of_nonneg_right hnext hf.le
    constructor <;> nlinarith [hc.1, hc.2]

/-- The two edits are at genuine column-port residues, including edits at the closed caps. -/
theorem two_window_edit_ports {P S T : Diagram} {H L α β : ℕ}
    (hNS : span S = H) (hNT : span T = H)
    (hα : L ≤ α ∧ α ≤ H) (hβ : L ≤ β ∧ β ≤ H) (hαβ : α ≠ β)
    (cutYS : ∀ x ≤ H, closedY S x = closedY P x - if x = β then 1 else 0)
    (cutYT : ∀ x ≤ H, closedY T x = closedY P (x + L) + if x + L = α then 1 else 0)
    {K : MarkedInner} {A B : Diagram}
    (hA : (Chart.mk A K).IsProperLegal) (hS : (Chart.mk A K).IsChartOf S)
    (hB : (Chart.mk B K).IsProperLegal) (hT : (Chart.mk B K).IsChartOf T)
    (hcase : ¬ K.case.IsMixed ∨ K.case = .d) (hf : 2 ≤ K.period) (hdvd : K.period.toNat ∣ L)
    {s t : ℤ} (hph : K.HasPhases s t) :
    ((α : ℤ) % K.period ∈ holesA K.case s t) ∧
      ((β : ℤ) % K.period ∈ holesA K.case s t) := by
  have hp := hA.2.2.2.period_pos
  obtain ⟨l, hl⟩ := hdvd
  have hLz : (L : ℤ) = K.period * l := by
    rw [hl, Nat.cast_mul, hA.2.2.2.period_toNat_cast]
  have edit : ∀ e : ℕ, L ≤ e → e ≤ H → (e = α ∨ e = β) →
      (e : ℤ) % K.period ∈ holesA K.case s t := by
    intro e heL heH he
    by_contra hnot
    set z := (e : ℤ) % K.period
    have hcast : ((e - L : ℕ) : ℤ) + L = e := by
      exact_mod_cast Nat.sub_add_cancel heL
    have hr : ((e - L : ℕ) : ℤ) % K.period = z := by
      change _ = (e : ℤ) % K.period
      rw [← hcast, hLz, Int.add_mul_emod_self_left]
    have hz0 : 0 ≤ z := Int.emod_nonneg _ (ne_of_gt hp)
    have hz1 : z < K.period := Int.emod_lt_of_pos _ hp
    have hq : z ≤ K.period + K.width := by
      have : (0 : ℤ) ≤ K.width := by positivity
      omega
    have hzz : z % K.period = z := Int.emod_eq_of_lt hz0 hz1
    have a := (chart_native_at hA hS hcase hf hph (n := e) (by rw [hNS]; exact heH)
      hz0 hq hzz).2 hnot
    have b := (chart_native_at hB hT hcase hf hph (n := e - L) (by rw [hNT]; omega)
      hz0 hq (hzz.trans hr.symm)).2 (by rwa [hr])
    have a' := cutYS e heH
    have b' := cutYT (e - L) (by omega)
    rw [Nat.sub_add_cancel heL] at b'
    rw [a] at a'
    rw [b] at b'
    rcases he with rfl | rfl
    · simp [hαβ] at a' b'; linarith
    · simp [Ne.symm hαβ] at a' b'; linarith
  exact ⟨edit α hα.1 hα.2 (Or.inl rfl), edit β hβ.1 hβ.2 (Or.inr rfl)⟩

/-- Evaluate the actual port position in its own block, including an end block. -/
private theorem two_window_port_coordinate {K : MarkedInner} {s t : ℤ} (hK : K.IsLegal)
    (hph : K.HasPhases s t) {e : ℕ} (he : (e : ℤ) % K.period ∈ holesA K.case s t) :
    ∃ j p : ℤ, 0 ≤ j ∧ 0 ≤ p ∧ p ≤ K.width ∧ p ∈ holesA K.case s t ∧
      (e : ℤ) = j * K.period + p := by
  obtain ⟨hs0, hs, ht0, ht⟩ := Comparison.hasPhases_bounds hph
  have hb : ∀ q ∈ holesA K.case s t, 0 ≤ q ∧ q ≤ K.width := by
    intro q hq
    cases hcase : K.case <;> simp [holesA, hcase] at hq
    · subst q; exact ⟨ht0, ht⟩
    · subst q; exact ⟨hs0, hs⟩
    · rcases hq with rfl | rfl
      · exact ⟨ht0, ht⟩
      · exact ⟨hs0, hs⟩
  obtain ⟨hp0, hpw⟩ := hb _ he
  refine ⟨(e : ℤ) / K.period, (e : ℤ) % K.period,
    Int.ediv_nonneg (by positivity) hK.period_pos.le, hp0, hpw, he, ?_⟩
  linarith [Int.emod_add_ediv_mul (e : ℤ) K.period]

/-- A common decoded inner with the physical copies in all three supplied diagrams. -/
structure TwoWindowRecovery (P S T : Diagram) (α β : ℕ) (K : MarkedInner)
    (A BS BT : Diagram) : Prop where
  parentChart : (Chart.mk A K).IsProperLegal
  leftChart : (Chart.mk BS K).IsProperLegal
  rightChart : (Chart.mk BT K).IsProperLegal
  parentCells : TwoWindowCells P A K
  leftCells : TwoWindowCells S BS K
  rightCells : TwoWindowCells T BT K
  parentStrict : A.card < P.card ∧ K.E.card < P.card
  leftStrict : BS.card < S.card ∧ K.E.card < S.card
  rightStrict : BT.card < T.card ∧ K.E.card < T.card
  widthParent : K.width = span P % K.period.toNat
  widthChild : K.width = span S % K.period.toNat
  ports : ∃ s t, K.HasPhases s t ∧
    ∀ e : ℕ, e = α ∨ e = β → ∃ j p : ℤ, 0 ≤ j ∧ 0 ≤ p ∧ p ≤ K.width ∧
      p ∈ holesA K.case s t ∧ (e : ℤ) = j * K.period + p
  equalOuter : cellSchur S = cellSchur T → cellSchur BS = cellSchur BT

private theorem two_window_recovery {P S T : Diagram} {H L α β : ℕ}
    (hNS : span S = H) (hNT : span T = H)
    (hα : L ≤ α ∧ α ≤ H) (hβ : L ≤ β ∧ β ≤ H) (hαβ : α ≠ β)
    (cutYS : ∀ x ≤ H, closedY S x = closedY P x - if x = β then 1 else 0)
    (cutYT : ∀ x ≤ H, closedY T x = closedY P (x + L) + if x + L = α then 1 else 0)
    {K : MarkedInner} {A BS BT : Diagram}
    (hA : (Chart.mk A K).IsProperLegal) (hP : (Chart.mk A K).IsChartOf P)
    (hBS : (Chart.mk BS K).IsProperLegal) (hS : (Chart.mk BS K).IsChartOf S)
    (hBT : (Chart.mk BT K).IsProperLegal) (hT : (Chart.mk BT K).IsChartOf T)
    (hcase : ¬ K.case.IsMixed ∨ K.case = .d) (hf : 2 ≤ K.period) (hdvd : K.period.toNat ∣ L)
    (hp : A.card < P.card ∧ K.E.card < P.card)
    (hs : BS.card < S.card ∧ K.E.card < S.card)
    (ht : BT.card < T.card ∧ K.E.card < T.card)
    (heq : cellSchur S = cellSchur T → cellSchur BS = cellSchur BT) :
    TwoWindowRecovery P S T α β K A BS BT := by
  have hK := hA.2.2.2
  obtain ⟨s, t, hph⟩ := hK.exists_hasPhases
  obtain ⟨hα', hβ'⟩ :=
    two_window_edit_ports hNS hNT hα hβ hαβ cutYS cutYT hBS hS hBT hT hcase hf hdvd hph
  refine ⟨hA, hBS, hBT, two_window_cells hA.1 hK hP, two_window_cells hBS.1 hK hS,
    two_window_cells hBT.1 hK hT, hp, hs, ht, hA.width_eq_span_mod hP,
    hBS.width_eq_span_mod hS, ⟨s, t, hph, ?_⟩, heq⟩
  rintro e (rfl | rfl)
  · exact two_window_port_coordinate hK hph hα'
  · exact two_window_port_coordinate hK hph hβ'

/-- Ordinary and EMPTY windows retain the original full mark. -/
theorem two_window_ordinary_cells {P S T : Diagram} {H L D α β : ℕ} (hP : IsConnectedSkew P)
    (hNP : span P = H + L) (hNS : span S = H) (hNT : span T = H) (hL : 0 < L) (hDH : D < H)
    (hα : L ≤ α ∧ α ≤ H) (hβ : L ≤ β ∧ β ≤ H) (hαβ : α ≠ β)
    (cutXS : ∀ x ≤ H, closedX S x = closedX P x)
    (cutYS : ∀ x ≤ H, closedY S x = closedY P x - if x = β then 1 else 0)
    (cutXT : ∀ x ≤ H, closedX T x = closedX P (x + L))
    (cutYT : ∀ x ≤ H, closedY T x = closedY P (x + L) + if x + L = α then 1 else 0)
    (hneg : ∀ x ≤ H - D, closedX T (x + D) = closedX S x)
    {K : MarkedInner} {DS DT : Diagram}
    (hχS : (Chart.mk DS K).IsProperLegal) (hSc : (Chart.mk DS K).IsChartOf S)
    (hTch : ((Chart.mk DT K).IsProperLegal ∧ (Chart.mk DT K).IsChartOf T) ∨
      ((Chart.mk DT K.rotate).IsProperLegal ∧ (Chart.mk DT K.rotate).IsChartOf T))
    (hmix : ¬ K.case.IsMixed) (hf : 2 ≤ K.period)
    (hcov1 : K.period.toNat - 1 ≤ H - min L D)
    (hcov2 : Nat.gcd K.period.toNat (min L D) - 1 ≤ H - max L D) :
    K.period.toNat ∣ L ∧ K.period.toNat ∣ D ∧
      ∃ A, TwoWindowRecovery P S T α β K A DS DT := by
  obtain ⟨hdL, hdD, hχT, hTc, ⟨A, hA, hAc, hAp, hKp⟩, hSs, hKs, hTt, hKt, heq⟩ :=
    two_window_ordinary hP hNP hNS hNT hL hDH hα hβ hαβ cutXS cutYS cutXT cutYT hneg
      hχS hSc hTch hmix hf hcov1 hcov2
  exact ⟨hdL, hdD, A, two_window_recovery hNS hNT hα hβ hαβ cutYS cutYT hA hAc hχS hSc
    hχT hTc (Or.inl hmix) hf hdL ⟨hAp, hKp⟩ ⟨hSs, hKs⟩ ⟨hTt, hKt⟩ heq⟩

/-- Mixed windows recover the cells of the common type-(d) chart after the gcd fold. -/
theorem two_window_mixed_cells {P S T : Diagram} {H L D α β : ℕ} (hP : IsConnectedSkew P)
    (hNP : span P = H + L) (hNS : span S = H) (hNT : span T = H) (hL : 0 < L) (hD : 0 < D)
    (hDH : D < H) (hα : L ≤ α ∧ α ≤ H) (hβ : L ≤ β ∧ β ≤ H) (hαβ : α ≠ β)
    (cutXS : ∀ x ≤ H, closedX S x = closedX P x)
    (cutYS : ∀ x ≤ H, closedY S x = closedY P x - if x = β then 1 else 0)
    (cutXT : ∀ x ≤ H, closedX T x = closedX P (x + L))
    (cutYT : ∀ x ≤ H, closedY T x = closedY P (x + L) + if x + L = α then 1 else 0)
    (hneg : ∀ x ≤ H - D, closedX T (x + D) = closedX S x)
    (hcol : ∀ x ≤ H - D, closedY T (x + D) ≤ closedY S x)
    {K : MarkedInner} {DS DT : Diagram}
    (hχS : (Chart.mk DS K).IsProperLegal) (hSc : (Chart.mk DS K).IsChartOf S)
    (hTch : ((Chart.mk DT K).IsProperLegal ∧ (Chart.mk DT K).IsChartOf T) ∨
      ((Chart.mk DT K.rotate).IsProperLegal ∧ (Chart.mk DT K.rotate).IsChartOf T))
    (hmix : K.case.IsMixed) (hf : 2 ≤ K.period)
    (hcov1 : K.period.toNat - 1 ≤ H - min L D)
    (hcov2 : Nat.gcd K.period.toNat (min L D) - 1 ≤ H - max L D) :
    let d := Nat.gcd (Nat.gcd K.period.toNat L) D
    K.case = .d ∧ (Chart.mk DT K).IsProperLegal ∧ (Chart.mk DT K).IsChartOf T ∧
      2 ≤ d ∧ d ≤ L ∧ d ∣ K.period.toNat ∧
      ∃ K' : MarkedInner, K'.case = .d ∧ K'.period = (d : ℤ) ∧
        K'.width = K.width % d ∧ 0 < K'.width ∧
        ∃ A BS BT, TwoWindowRecovery P S T α β K' A BS BT := by
  dsimp only
  obtain ⟨hKd, hχT, hTc, K', -, hK'd, hK'p, hd2, hdf, hw, hw0, ⟨A, hA, hAc, hAp, hKp⟩,
    BS, BT, hBS, hBSc, hBT, hBTc, hSs, hKs, hTt, hKt, heq⟩ :=
    two_window_mixed hP hNP hNS hNT hL hD hDH hα hβ hαβ cutXS cutYS cutXT cutYT hneg hcol
      hχS hSc hTch hmix hf hcov1 hcov2
  have hdL : Nat.gcd (Nat.gcd K.period.toNat L) D ∣ L :=
    (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have hf' : 2 ≤ K'.period := by rw [hK'p]; exact_mod_cast hd2
  have hK'L : K'.period.toNat ∣ L := by rwa [hK'p, Int.toNat_natCast]
  exact ⟨hKd, hχT, hTc, hd2, Nat.le_of_dvd hL hdL, hdf, K', hK'd, hK'p, hw, hw0, A, BS, BT,
    two_window_recovery hNS hNT hα hβ hαβ cutYS cutYT hA hAc hBS hBSc hBT hBTc
      (Or.inr hK'd) hf' hK'L ⟨hAp, hKp⟩ ⟨hSs, hKs⟩ ⟨hTt, hKt⟩ heq⟩

end SkewRibbonRecognition
