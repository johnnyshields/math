-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/InnerFold.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/InnerFold.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/InnerFold.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.CarriedSigned
import SkewRibbonRecognition.BoundaryApp.EndpointNative

/-!
# Residue folds of a single chart

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Signed cap routing" and "The signed
terminal comparison" (`app:boundary`, `ge:carried-signed`, `ge:terminal-signed`), the folds behind
`cite[Ordinary residue fold]{Shields2026Gluing}` and `cite[Empty residue fold]{Shields2026Gluing}`
as they are applied to one chart whose completed native words are periodic.

* `fold_inner`: the ordinary or empty residue fold of the inner of a type-(a) or EMPTY chart,
  from `ρ`-periodic filled words.
* `fold_chart_any`: the fold lifted to the parent; a type-(b) chart is read through the
  antitransposed parent.
* `fold_inner_any`: the fold of the inner itself, for type (a), type (b) and EMPTY marks.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied MarkedInner Finset

/-! ### Folds of a single chart -/

/-- **The fold of the inner.**  If `F` carries a proper legal chart through a type-(a) inner `K`
(ordinary or EMPTY), with bridge phases `pX`, `pY`, and the closed words of `F` filled by `c` at
these phases are `ρ`-periodic on `ℤ/gℤ`, then for `d = gcd(ρ, g)`, `2 ≤ d < g`, the inner `K.E`
has a proper legal ordinary or EMPTY chart of period `d`. -/
theorem fold_inner {K : MarkedInner} {A F : Diagram}
    (hχ : (Chart.mk A K).IsProperLegal) (hF : (Chart.mk A K).IsChartOf F)
    (hca : K.case = .a) {pX pY : ℕ} (hrel : BridgePhases K pX pY) {ρ : ℕ} {c : ℤ}
    (hc01 : c = 0 ∨ c = 1)
    (hX : ∀ r < K.period.toNat, filledNative (closedX F) pX c ((r + ρ) % K.period.toNat) =
      filledNative (closedX F) pX c r)
    (hY : ∀ r < K.period.toNat, filledNative (closedY F) pY c ((r + ρ) % K.period.toNat) =
      filledNative (closedY F) pY c r)
    (hd2 : 2 ≤ Nat.gcd ρ K.period.toNat) (hdg : Nat.gcd ρ K.period.toNat < K.period.toNat) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf K.E ∧ ψ.period = Nat.gcd ρ K.period.toNat ∧
      ¬ ψ.ω.case.IsMixed := by
  have hω : K.IsLegal := hχ.2.2.2
  set g := K.period.toNat with hgdef
  set d := Nat.gcd ρ g with hddef
  have hg0 : 0 < g := by omega
  have hd0 : 0 < d := by omega
  have hdvd : d ∣ g := Nat.gcd_dvd_right _ _
  have hmix : ¬ K.case.IsMixed := by simp [AttachCase.IsMixed, hca]
  obtain ⟨hN, -⟩ := chart_bridge_ordinary hχ hmix hF
  change span F = span A * g + K.width at hN
  have hm2 := two_le_span_of_two_le_card hχ.1 hχ.2.1
  have hgN : g ≤ span F := by rw [hN]; nlinarith
  have firstS : ∀ z, 1 ≤ z → z < g → closedX F z = wordB K.E z ∧ closedY F z = wordA K.E z :=
    fun z h1 h2 => chart_first_closed hχ hF hgN h1 h2
  have cX := classConst_of_shift hg0 hX
  have cY := classConst_of_shift hg0 hY
  by_cases hW : K.W = ∅
  · have he : K.IsLegalEmpty := ⟨hω, hW⟩
    have hp : pX = 0 ∧ pY = 0 := by
      rcases hrel with ⟨-, h1, h2⟩ | ⟨s, t, hph, -⟩
      · exact ⟨h1, h2⟩
      · have := width_pos_of_phases hph; rw [width_zero_of_empty hW] at this; omega
    obtain ⟨rfl, rfl⟩ := hp
    have hspan : span K.E = g := by
      have := he.span_eq; have := hω.period_toNat_cast; omega
    have eB : ∀ k, k < g → completedB K.E c k = filledNative (closedX F) 0 c k := by
      intro k hk
      unfold completedB filledNative
      split_ifs with h0
      · rfl
      · exact ((firstS k (by omega) hk).1).symm
    have eA : ∀ k, k < g → completedA K.E c k = filledNative (closedY F) 0 c k := by
      intro k hk
      unfold completedA filledNative
      split_ifs with h0
      · rfl
      · exact ((firstS k (by omega) hk).2).symm
    have hmod : ∀ k, d ≤ k → (k - d) % d = k % d := fun k hk => by
      conv_rhs => rw [show k = k - d + d by omega]
      rw [Nat.add_mod_right]
    obtain ⟨ψ, h1, h2, h3, -, hψW, -⟩ := empty_fold hω.1.1 hd2 hdg hdvd hspan hc01
      (fun k hk1 hk2 => by
        rw [eA k hk2, eA (k - d) (by omega)]
        exact cY k (k - d) hk2 (by omega) (hmod k hk1).symm)
      (fun k hk1 hk2 => by
        rw [eB k hk2, eB (k - d) (by omega)]
        exact cX k (k - d) hk2 (by omega) (hmod k hk1).symm)
    refine ⟨ψ, h1, h2, h3, ?_⟩
    have := (show ψ.ω.IsLegalEmpty from ⟨h1.2.2.2, hψW⟩).case_a
    simp [AttachCase.IsMixed, this]
  · have hWn : K.W.Nonempty := Finset.nonempty_iff_ne_empty.2 hW
    obtain ⟨s, t, hph, hps⟩ : ∃ s t : ℤ, K.IsPhases s t ∧ (pX : ℤ) = s ∧ (pY : ℤ) = t := by
      rcases hrel with ⟨h, -, -⟩ | ⟨s, t, hph, ha, -⟩
      · exact absurd h hW
      · exact ⟨s, t, hph, ha hca⟩
    have hs0 := hph.1; have ht0 := hph.2.2.1
    have hsX : s.toNat = pX := by omega
    have htY : t.toNat = pY := by omega
    have hB : FullOrEmptyOff (nativeRowSet K.E g s.toNat) d g s.toNat := by
      rw [hsX]
      refine fullOrEmptyOff_of_classConst hdvd hd0 (fun z hz hne => ?_) cX
      have hzp : z ≠ pX := fun h => hne (by rw [h])
      unfold filledNative nativeRowSet
      rw [ite_eq_right hzp]
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
      rcases Nat.eq_zero_or_pos z with rfl | hz0
      · rw [closedX_zero]; constructor
        · intro h; norm_num at h
        · rintro (h | ⟨-, h, -⟩) <;> omega
      · rw [(firstS z hz0 hz).1]
        constructor
        · intro h; exact Or.inr ⟨hz, hz0, h⟩
        · rintro (h | ⟨-, -, h⟩)
          · exact absurd h hzp
          · exact h
    have hC : FullOrEmptyOff (nativeColSet K.E g) d g t.toNat := by
      rw [htY]
      refine fullOrEmptyOff_of_classConst hdvd hd0 (fun z hz hne => ?_) cY
      have hzp : z ≠ pY := fun h => hne (by rw [h])
      unfold filledNative nativeColSet
      rw [ite_eq_right hzp]
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
      rcases Nat.eq_zero_or_pos z with rfl | hz0
      · rw [closedY_zero]; simp
      · rw [(firstS z hz0 hz).2]
        constructor
        · intro h; exact Or.inr ⟨hz, hz0, h⟩
        · rintro (h | ⟨-, -, h⟩)
          · omega
          · exact h
    obtain ⟨ψ, h1, h2, h3, hemp, hpos⟩ := ordinary_fold hω hWn hca hph hd2 hdvd hdg hB hC
    refine ⟨ψ, h1, h2, h3, ?_⟩
    rcases Nat.eq_zero_or_pos (K.width % d) with h0 | h0
    · have hψW := (hemp h0).2
      have := (show ψ.ω.IsLegalEmpty from ⟨h1.2.2.2, hψW⟩).case_a
      simp [AttachCase.IsMixed, this]
    · obtain ⟨-, -, hA, hB'⟩ := hpos h0
      by_cases hc1 : K.width < d ∨ t.toNat % d ≤ s.toNat % d
      · simp [AttachCase.IsMixed, hA hc1]
      · push Not at hc1
        simp [AttachCase.IsMixed, hB' hc1.1 hc1.2]

theorem closedX_antitranspose {F : Diagram} (hF : IsConnectedSkew F) {k : ℕ} (hk : k ≤ span F) :
    closedX (antitranspose F) k = 1 - closedY F k := by
  unfold closedX closedY
  rw [span_antitranspose]
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · simp
  rcases Nat.eq_or_lt_of_le hk with rfl | hlt
  · simp [show span F ≠ 0 by omega]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ordFold_wordB_antitranspose hF (by exact_mod_cast h0)
      (by exact_mod_cast hlt)]

theorem closedY_antitranspose {F : Diagram} (hF : IsConnectedSkew F) {k : ℕ} (hk : k ≤ span F) :
    closedY (antitranspose F) k = 1 - closedX F k := by
  unfold closedX closedY
  rw [span_antitranspose]
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · simp
  rcases Nat.eq_or_lt_of_le hk with rfl | hlt
  · simp [show span F ≠ 0 by omega]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ordFold_wordA_antitranspose hF (by exact_mod_cast h0)
      (by exact_mod_cast hlt)]

theorem filledNative_congr {U V : ℕ → ℤ} {p : ℕ} {c : ℤ} {r : ℕ} (h : r ≠ p → U r = V r) :
    filledNative U p c r = filledNative V p c r := by
  unfold filledNative; split_ifs with hr
  · rfl
  · exact h hr

theorem filledNative_compl {Y : ℕ → ℤ} {p : ℕ} {c : ℤ} (r : ℕ) :
    filledNative (fun k => 1 - Y k) p (1 - c) r = 1 - filledNative Y p c r := by
  unfold filledNative; split_ifs <;> ring

/-- **The fold of any ordinary or EMPTY chart, lifted to its parent.**  A type-(b) chart is read
through the antitransposed parent, whose chart has type (a), and the folded root is
antitransposed back. -/
theorem fold_chart_any {K : MarkedInner} {A F : Diagram}
    (hχ : (Chart.mk A K).IsProperLegal) (hF : (Chart.mk A K).IsChartOf F)
    (hmix : ¬ K.case.IsMixed) {pX pY : ℕ} (hrel : BridgePhases K pX pY) {ρ : ℕ} {c : ℤ}
    (hc01 : c = 0 ∨ c = 1)
    (hX : ∀ r < K.period.toNat, filledNative (closedX F) pX c ((r + ρ) % K.period.toNat) =
      filledNative (closedX F) pX c r)
    (hY : ∀ r < K.period.toNat, filledNative (closedY F) pY c ((r + ρ) % K.period.toNat) =
      filledNative (closedY F) pY c r)
    (hd2 : 2 ≤ Nat.gcd ρ K.period.toNat) (hdg : Nat.gcd ρ K.period.toNat < K.period.toNat) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = Nat.gcd ρ K.period.toNat := by
  have hω : K.IsLegal := hχ.2.2.2
  by_cases hca : K.case = .a
  · obtain ⟨ψ, hψ, hψE, hψper, hψmix⟩ := fold_inner hχ hF hca hrel hc01 hX hY hd2 hdg
    have hdvdZ : ψ.period ∣ (Chart.mk A K).period := by
      rw [hψper]
      change ((Nat.gcd ρ K.period.toNat : ℕ) : ℤ) ∣ K.period
      rw [← hω.period_toNat_cast]
      exact_mod_cast Nat.gcd_dvd_right _ _
    obtain ⟨χ', -, -, u, h1, h2, -, h3, -⟩ := exists_lifted_chart hχ hψ hF hψE hdvdZ
    exact ⟨χ', h1, h2, by rw [h3, hψper]⟩
  -- type (b)
  have hcb : K.case = .b := by
    rcases hc : K.case with _ | _ | _ | _ <;> simp_all [AttachCase.IsMixed]
  have hW : K.W.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hW
    exact hca (show K.IsLegalEmpty from ⟨hω, hW⟩).case_a
  have hl : K.IsLegalNonempty := ⟨hω, hW⟩
  obtain ⟨s, t, hph, -, hb⟩ : ∃ s t : ℤ, K.IsPhases s t ∧ True ∧ ((pX : ℤ) = t ∧ (pY : ℤ) = s) := by
    rcases hrel with ⟨h, -, -⟩ | ⟨s, t, hph, -, hb⟩
    · exact absurd h (Finset.nonempty_iff_ne_empty.1 hW)
    · exact ⟨s, t, hph, trivial, hb hcb⟩
  have hFc : IsConnectedSkew F := by
    obtain ⟨v, hv⟩ := hF
    rw [hv]; exact isConnectedSkew_translate v (hω.isConnectedSkew_compose hχ.1)
  have hχA : (Chart.mk A K).at.IsProperLegal := hχ.at hW
  have hFA : (Chart.mk A K).at.IsChartOf (antitranspose F) := Chart.IsChartOf.at hχ hmix hF
  have hcaA : K.anti.case = .a := by simp [hcb, AttachCase.anti]
  have hphA := hl.isPhases_anti hph
  have hrelA : BridgePhases K.anti pY pX := by
    refine Or.inr ⟨s, t, hphA, fun _ => ⟨by omega, by omega⟩, fun h => ?_⟩
    rw [hcaA] at h; exact absurd h (by decide)
  have hN : span F = span A * K.period.toNat + K.width :=
    (chart_bridge_ordinary hχ hmix hF).1
  have hgF : ∀ r < K.period.toNat, r ≤ span F := fun r hr => by
    have := two_le_span_of_two_le_card hχ.1 hχ.2.1
    rw [hN]; nlinarith
  have hXA : ∀ r < K.anti.period.toNat,
      filledNative (closedX (antitranspose F)) pY (1 - c) ((r + ρ) % K.anti.period.toNat) =
        filledNative (closedX (antitranspose F)) pY (1 - c) r := by
    rw [period_anti]
    intro r hr
    have hm := Nat.mod_lt (r + ρ) (show 0 < K.period.toNat by omega)
    rw [filledNative_congr (V := fun k => 1 - closedY F k)
        (fun _ => closedX_antitranspose hFc (hgF _ hm)),
      filledNative_congr (V := fun k => 1 - closedY F k)
        (fun _ => closedX_antitranspose hFc (hgF _ hr)),
      filledNative_compl, filledNative_compl, hY r hr]
  have hYA : ∀ r < K.anti.period.toNat,
      filledNative (closedY (antitranspose F)) pX (1 - c) ((r + ρ) % K.anti.period.toNat) =
        filledNative (closedY (antitranspose F)) pX (1 - c) r := by
    rw [period_anti]
    intro r hr
    have hm := Nat.mod_lt (r + ρ) (show 0 < K.period.toNat by omega)
    rw [filledNative_congr (V := fun k => 1 - closedX F k)
        (fun _ => closedY_antitranspose hFc (hgF _ hm)),
      filledNative_congr (V := fun k => 1 - closedX F k)
        (fun _ => closedY_antitranspose hFc (hgF _ hr)),
      filledNative_compl, filledNative_compl, hX r hr]
  have hc01' : 1 - c = 0 ∨ 1 - c = 1 := by rcases hc01 with rfl | rfl <;> norm_num
  obtain ⟨ψ, hψ, hψE, hψper, hψmix⟩ := fold_inner (A := A) (K := K.anti) hχA hFA hcaA hrelA hc01'
    hXA hYA (by rw [period_anti]; exact hd2) (by rw [period_anti]; exact hdg)
  have hdvdZ : ψ.period ∣ (Chart.mk A K).at.period := by
    rw [hψper, Chart.at_period]
    change ((Nat.gcd ρ K.anti.period.toNat : ℕ) : ℤ) ∣ K.period
    rw [period_anti, ← hω.period_toNat_cast]
    exact_mod_cast Nat.gcd_dvd_right _ _
  obtain ⟨χ', -, -, u, h1, h2, h4, h3, -⟩ := exists_lifted_chart hχA hψ hFA hψE hdvdZ
  have hχ'mix : ¬ χ'.ω.case.IsMixed := by rw [h4]; exact hψmix
  have hW' : χ'.ω.W.Nonempty ∨ χ'.ω.W = ∅ := by
    rcases Finset.eq_empty_or_nonempty χ'.ω.W with h | h
    · exact Or.inr h
    · exact Or.inl h
  obtain ⟨χ, hχ1, hχ2, hχ3, -⟩ := Chart.exists_root_of_at h1 h2 hχ'mix hW'
  exact ⟨χ, hχ1, hχ2, by rw [hχ3, h3, hψper, period_anti]⟩

/-- **The fold of the inner of any ordinary or EMPTY chart.**  A type-(b) inner is read through the
antitransposed parent, whose chart has type (a), and the folded root of `K*`-antitranspose is
antitransposed back to a root of `K.E`. -/
theorem fold_inner_any {K : MarkedInner} {A F : Diagram}
    (hχ : (Chart.mk A K).IsProperLegal) (hF : (Chart.mk A K).IsChartOf F)
    (hmix : ¬ K.case.IsMixed) {pX pY : ℕ} (hrel : BridgePhases K pX pY) {ρ : ℕ} {c : ℤ}
    (hc01 : c = 0 ∨ c = 1)
    (hX : ∀ r < K.period.toNat, filledNative (closedX F) pX c ((r + ρ) % K.period.toNat) =
      filledNative (closedX F) pX c r)
    (hY : ∀ r < K.period.toNat, filledNative (closedY F) pY c ((r + ρ) % K.period.toNat) =
      filledNative (closedY F) pY c r)
    (hd2 : 2 ≤ Nat.gcd ρ K.period.toNat) (hdg : Nat.gcd ρ K.period.toNat < K.period.toNat) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf K.E ∧ ψ.period = Nat.gcd ρ K.period.toNat ∧
      ¬ ψ.ω.case.IsMixed := by
  have hω : K.IsLegal := hχ.2.2.2
  by_cases hca : K.case = .a
  · exact fold_inner hχ hF hca hrel hc01 hX hY hd2 hdg
  -- type (b)
  have hcb : K.case = .b := by
    rcases hc : K.case with _ | _ | _ | _ <;> simp_all [AttachCase.IsMixed]
  have hW : K.W.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hW
    exact hca (show K.IsLegalEmpty from ⟨hω, hW⟩).case_a
  have hl : K.IsLegalNonempty := ⟨hω, hW⟩
  obtain ⟨s, t, hph, -, hb⟩ : ∃ s t : ℤ, K.IsPhases s t ∧ True ∧ ((pX : ℤ) = t ∧ (pY : ℤ) = s) := by
    rcases hrel with ⟨h, -, -⟩ | ⟨s, t, hph, -, hb⟩
    · exact absurd h (Finset.nonempty_iff_ne_empty.1 hW)
    · exact ⟨s, t, hph, trivial, hb hcb⟩
  have hFc : IsConnectedSkew F := by
    obtain ⟨v, hv⟩ := hF
    rw [hv]; exact isConnectedSkew_translate v (hω.isConnectedSkew_compose hχ.1)
  have hχA : (Chart.mk A K).at.IsProperLegal := hχ.at hW
  have hFA : (Chart.mk A K).at.IsChartOf (antitranspose F) := Chart.IsChartOf.at hχ hmix hF
  have hcaA : K.anti.case = .a := by simp [hcb, AttachCase.anti]
  have hphA := hl.isPhases_anti hph
  have hrelA : BridgePhases K.anti pY pX := by
    refine Or.inr ⟨s, t, hphA, fun _ => ⟨by omega, by omega⟩, fun h => ?_⟩
    rw [hcaA] at h; exact absurd h (by decide)
  have hN : span F = span A * K.period.toNat + K.width :=
    (chart_bridge_ordinary hχ hmix hF).1
  have hgF : ∀ r < K.period.toNat, r ≤ span F := fun r hr => by
    have := two_le_span_of_two_le_card hχ.1 hχ.2.1
    rw [hN]; nlinarith
  have hXA : ∀ r < K.anti.period.toNat,
      filledNative (closedX (antitranspose F)) pY (1 - c) ((r + ρ) % K.anti.period.toNat) =
        filledNative (closedX (antitranspose F)) pY (1 - c) r := by
    rw [period_anti]
    intro r hr
    have hm := Nat.mod_lt (r + ρ) (show 0 < K.period.toNat by omega)
    rw [filledNative_congr (V := fun k => 1 - closedY F k)
        (fun _ => closedX_antitranspose hFc (hgF _ hm)),
      filledNative_congr (V := fun k => 1 - closedY F k)
        (fun _ => closedX_antitranspose hFc (hgF _ hr)),
      filledNative_compl, filledNative_compl, hY r hr]
  have hYA : ∀ r < K.anti.period.toNat,
      filledNative (closedY (antitranspose F)) pX (1 - c) ((r + ρ) % K.anti.period.toNat) =
        filledNative (closedY (antitranspose F)) pX (1 - c) r := by
    rw [period_anti]
    intro r hr
    have hm := Nat.mod_lt (r + ρ) (show 0 < K.period.toNat by omega)
    rw [filledNative_congr (V := fun k => 1 - closedX F k)
        (fun _ => closedY_antitranspose hFc (hgF _ hm)),
      filledNative_congr (V := fun k => 1 - closedX F k)
        (fun _ => closedY_antitranspose hFc (hgF _ hr)),
      filledNative_compl, filledNative_compl, hX r hr]
  have hc01' : 1 - c = 0 ∨ 1 - c = 1 := by rcases hc01 with rfl | rfl <;> norm_num
  obtain ⟨ψ, hψ, hψE, hψper, hψmix⟩ := fold_inner (A := A) (K := K.anti) hχA hFA hcaA hrelA hc01'
    hXA hYA (by rw [period_anti]; exact hd2) (by rw [period_anti]; exact hdg)
  have hψE' : ψ.IsChartOf (antitranspose K.E) := hψE
  rcases Finset.eq_empty_or_nonempty ψ.ω.W with hW0 | hW0
  · obtain ⟨χ, h1, h2, h3, h4⟩ := Chart.exists_root_of_at hψ hψE' hψmix (Or.inr hW0)
    refine ⟨χ, h1, h2, by rw [h3, hψper, period_anti], ?_⟩
    have hχW : χ.ω.W = ∅ := by
      by_contra hne
      have hl' : χ.ω.IsLegalNonempty := ⟨h1.2.2.2, Finset.nonempty_iff_ne_empty.2 hne⟩
      have := hl'.width_pos
      rw [MarkedInner.widthZ, h4, width_zero_of_empty hW0] at this
      norm_num at this
    have := (show χ.ω.IsLegalEmpty from ⟨h1.2.2.2, hχW⟩).case_a
    simp [AttachCase.IsMixed, this]
  · refine ⟨ψ.at, hψ.at hW0, ?_, by rw [Chart.at_period, hψper, period_anti], ?_⟩
    · have := Chart.IsChartOf.at hψ hψmix hψE'
      rwa [antitranspose_antitranspose] at this
    · change ¬ ψ.ω.anti.case.IsMixed
      rw [MarkedInner.anti_case, AttachCase.isMixed_anti]; exact hψmix


end SkewRibbonRecognition
