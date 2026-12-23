/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.ZeroResponseClosures
import SkewRibbonRecognition.Completion.CaseBSlots

/-!
# Native type-(b) row and column incidences

Formalizes the ordinary type-(b) transport of `ph:ordinary-zero` after the
whole current and first matrix have been rebuilt on the image chart.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied Comparison Endpoints

private theorem shiftClosedOn_of_complement {S T : Finset ℕ} {r e : ℕ} {δ : ℤ}
    (hT : ∀ x ∈ T, x < r) (hmem : ∀ x < r, x ∈ T ↔ x = e ∨ x ∉ S)
    (h : ShiftClosedOn S r δ (fun x => x ≠ e)) :
    ShiftClosedOn T r (-δ) (fun x => x ≠ e) := by
  intro x hx hxe y hyr hm
  rw [hmem y hyr]
  by_cases hye : y = e
  · exact Or.inl hye
  · right
    intro hy
    have hxS : x ∈ S := h y hy hye x (hT x hx) (by
      have he := hm.add (Int.ModEq.refl δ)
      rw [add_assoc, neg_add_cancel, add_zero] at he
      exact he.symm)
    exact ((hmem x (hT x hx)).1 hx).elim hxe (fun hnx => hnx hxS)

private theorem native_sets_case_b {L : LandingData} (hW : L.μ.W.Nonempty)
    (hc : L.μ.case = .b) {s t : ℤ} (hph : L.μ.IsPhases s t) :
    let r := L.μ.period.toNat
    let J := L.μ.E
    let K := (L.anti hW).μ.E
    (∀ x < r, x ∈ nativeRowSet J r t.toNat ↔ x = t.toNat ∨ x ∉ nativeColSet K r) ∧
    (∀ x < r, x ∈ nativeColSet J r ↔ x = s.toNat ∨ x ∉ nativeRowSet K r s.toNat) := by
  classical
  intro r J K
  obtain ⟨hs0, hsv, ht0, htv⟩ := ordinaryB_phases L.legal hc hph hW
  obtain ⟨hr0, hsp⟩ := period_span L.legal
  have hJ : IsConnectedSkew J := L.legal.1.1
  have hK : IsConnectedSkew K := isConnectedSkew_antitranspose hJ
  have hsN : (s.toNat : ℤ) = s := Int.toNat_of_nonneg (by omega)
  have hKY : ∀ x : ℕ, 0 < x → x < r → (wordA K x = 1 ↔ wordB J x ≠ 1) := by
    intro x hx hxr
    have hxN : (x : ℤ) < span J := by dsimp [J, r] at *; omega
    have hxK : (x : ℤ) < span K := by
      change (x : ℤ) < span (antitranspose J)
      rwa [span_antitranspose]
    rw [wordA_eq_betaY hK (by omega) hxK, wordB_eq_betaX hJ (by omega) hxN]
    have h := betaY_antitranspose_iff hJ (k := (x : ℤ)) (by omega) hxN
    change ((x : ℤ) ∈ betaY K ↔ (x : ℤ) ∉ betaX J) at h
    simp [h]
  have hKX : ∀ x : ℕ, 0 < x → x < r → (wordB K x = 1 ↔ wordA J x ≠ 1) := by
    intro x hx hxr
    have hxN : (x : ℤ) < span J := by dsimp [J, r] at *; omega
    have hxK : (x : ℤ) < span K := by
      change (x : ℤ) < span (antitranspose J)
      rwa [span_antitranspose]
    rw [wordB_eq_betaX hK (by omega) hxK, wordA_eq_betaY hJ (by omega) hxN]
    have h := betaX_antitranspose_iff hJ (k := (x : ℤ)) (by omega) hxN
    change ((x : ℤ) ∈ betaX K ↔ (x : ℤ) ∉ betaY J) at h
    simp [h]
  have hsJ : wordA J s.toNat = 1 := by
    rw [hsN]
    have hsSpan : s < (span J : ℤ) := by dsimp [J]; omega
    rw [wordA_eq_betaY hJ hs0 hsSpan, ite_eq_left]
    exact (mem_betaY_iff_Yw hJ _).2 ⟨by omega, hsSpan, (ordinaryB_slots L.legal hc hph hW).1⟩
  constructor
  · intro x hx
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · simp [nativeRowSet, nativeColSet, eq_comm]
    · simp only [nativeRowSet, nativeColSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_range,
        hx, show 1 ≤ x by omega, true_and, hx0.ne', false_or, hKY x hx0 hx, not_not]
  · intro x hx
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · have hs : s.toNat ≠ 0 := by omega
      simp [nativeRowSet, nativeColSet, hs, eq_comm]
    · simp only [nativeRowSet, nativeColSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_range,
        hx, show 1 ≤ x by omega, true_and, hx0.ne', false_or, hKX x hx0 hx, not_or, not_not]
      by_cases he : x = s.toNat
      · subst x
        simpa only [true_or] using (iff_true_intro hsJ)
      · simp [he]

/-- At a type-(b) ordinary zero comparison, read the zero first matrix in the rebuilt field of
 the whole antitransposed landing. Return both incidences on the original native words, with
 the missing row phase `t` adjoined and the genuine column phase `s` retained. -/
theorem ordinary_zero_closures_case_b {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hb : BranchCtx n F H χ ψ L) (hW : L.μ.W.Nonempty) (hc : L.μ.case = .b)
    {s t : ℤ} (hph : L.μ.IsPhases s t) (hcur : CurrentEq (L.anti hW))
    (hz : ¬ landingAct (L.anti hW)) :
    ShiftClosedOn (nativeRowSet L.μ.E L.μ.period.toNat t.toNat) L.μ.period.toNat L.δ
        (fun x => x ≠ t.toNat) ∧
      ShiftClosedOn (nativeColSet L.μ.E L.μ.period.toNat) L.μ.period.toNat (-L.δ)
        (fun x => x ≠ s.toNat) := by
  obtain ⟨-, hc', hph', hW', -, hp, hw⟩ := caseB_anti_data L.legal hc hph hW
  have hp' : (L.anti hW).μ.period = L.μ.period := hp
  have hδ : (L.anti hW).δ = L.δ := by
    change (L.μ.anti.width : ℤ) - L.w = _
    rw [hw]; rfl
  obtain ⟨hR, hC⟩ := ordinary_zero_closures_of_current (branchCtx_at hb hW) hcur hW' hc' hph' hz
  rw [hp', hδ] at hR hC
  obtain ⟨hrow, hcol⟩ := native_sets_case_b hW hc hph
  have hrp := L.legal.period_pos
  have ht := (ordinaryB_phases L.legal hc hph hW).2.2.2
  have hn := (show L.μ.IsLegalNonempty from ⟨L.legal, hW⟩).width_lt_period
  have hwz : L.μ.widthZ = (L.μ.width : ℤ) := rfl
  have hrT : ∀ x ∈ nativeRowSet L.μ.E L.μ.period.toNat t.toNat, x < L.μ.period.toNat := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · omega
    · exact Finset.mem_range.mp (Finset.mem_filter.mp hx).1
  have hcT : ∀ x ∈ nativeColSet L.μ.E L.μ.period.toNat, x < L.μ.period.toNat := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · omega
    · exact Finset.mem_range.mp (Finset.mem_filter.mp hx).1
  exact ⟨by simpa only [neg_neg] using shiftClosedOn_of_complement hrT hrow hC,
    shiftClosedOn_of_complement hcT hcol hR⟩

end SkewRibbonRecognition
