/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/RowVariation.lean (cited tensor)
import SkewRestorationTensor.RestorationExit
import SkewRestorationTensor.RowFiber

/-!
# Closed boundary words of lifted row profiles

Formalizes the row-inner case of `thm:restoration` in `sec:transfer`. The left and right beta
endpoints in the lifted profile lie in fixed pitch residues. The only possible varying slots of
its closed words occur at those residues, also at the caps.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words

private theorem min_content_profile_cells {n : ℕ} (P : Profile n) : minContent P.cells = 0 := by
  apply minContent_eq_of
  · simpa only [content, sub_self] using content_mem_contents P.mem_cells_diag
  · intro k hk
    obtain ⟨a, ha⟩ := mem_contents_iff.mp hk
    obtain ⟨j, hj, hjlo, _⟩ := Profile.mem_cells.mp ha
    have h0 := P.zeta_nonneg j
    omega

private theorem content_in_profile_cells {n : ℕ} (P : Profile n) {k : ℤ}
    (h0 : 0 ≤ k) (hk : k < span P.cells) : k ∈ contents P.cells := by
  have hmin := min_content_profile_cells P
  have hspan := span_eq_of_isConnectedSkew P.isConnectedSkew_cells
  have hd := isConnectedSkew_iff_diagonal.mp P.isConnectedSkew_cells
  exact hd.mem_contents_iff.mpr ⟨by omega, by omega⟩

/-- A nonzero first-row step starts a row; its content is a lower beta endpoint. -/
private theorem wordY_eq_one_endpoint {n k : ℕ} (P : Profile n) (hk : 0 < k)
    (hspan : k < span P.cells) (hY : wordY P.cells k = 1) :
    ∃ i, P.zeta i = (k : ℤ) := by
  have hsp : (k : ℤ) < (span P.cells : ℤ) := by exact_mod_cast hspan
  have hkZ : 1 ≤ (k : ℤ) := by exact_mod_cast hk
  have q := content_in_profile_cells P (k := (k : ℤ)) (by omega) hsp
  have q' := content_in_profile_cells P (k := (k : ℤ) - 1) (by omega) (by omega)
  rw [wordY_internal hk hspan, min_content_profile_cells, zero_add, bitA] at hY
  obtain ⟨i, hi, hlo, hhi⟩ := Profile.mem_cells.mp (diagLo_mem q)
  refine ⟨i, ?_⟩
  by_contra hn
  have hm : ((i : ℤ), (i : ℤ) + ((k : ℤ) - 1)) ∈ P.cells :=
    (Profile.mem_cells_fin P i _).mpr ⟨by omega, by omega⟩
  have hbound := diagLo_le (k := (k : ℤ) - 1) hm (by simp)
  omega

/-- A nonzero last-row step ends a row; its content is an upper beta endpoint. -/
private theorem wordX_eq_one_endpoint {n k : ℕ} (P : Profile n) (hk : 0 < k)
    (hspan : k < span P.cells) (hX : wordX P.cells k = 1) :
    ∃ i, P.xi i = (k : ℤ) := by
  have hsp : (k : ℤ) < (span P.cells : ℤ) := by exact_mod_cast hspan
  have hkZ : 1 ≤ (k : ℤ) := by exact_mod_cast hk
  have q := content_in_profile_cells P (k := (k : ℤ)) (by omega) hsp
  have q' := content_in_profile_cells P (k := (k : ℤ) - 1) (by omega) (by omega)
  rw [wordX_internal hk hspan, min_content_profile_cells, zero_add, bitB] at hX
  obtain ⟨i, hi, hlo, hhi⟩ := Profile.mem_cells.mp (diagHi_mem q')
  refine ⟨i, ?_⟩
  by_contra hn
  have hm : ((i : ℤ), (i : ℤ) + (k : ℤ)) ∈ P.cells :=
    (Profile.mem_cells_fin P i _).mpr ⟨by omega, by omega⟩
  have hbound := le_diagHi (k := (k : ℤ)) hm (by simp)
  omega

private theorem lift_cells_Y_phase {n k : ℕ} (s : RowShift) (P : Profile n)
    (hk : k ≤ span (P.lift s).cells) (hY : wordY (P.lift s).cells k = 1) : k % s.q = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact Nat.zero_mod _
  rcases hk.lt_or_eq with hk' | rfl
  · obtain ⟨i, hi⟩ := wordY_eq_one_endpoint (P.lift s) hk0 hk' hY
    rw [Profile.zeta_lift] at hi
    have hmod : (k : ℤ) % s.q = 0 := by rw [← hi]; simp
    exact_mod_cast hmod
  · rw [wordY_span (P.lift s).isConnectedSkew_cells] at hY
    omega

private theorem lift_cells_X_phase {n k : ℕ} (s : RowShift) (P : Profile n)
    (hk : k ≤ span (P.lift s).cells) (hX : wordX (P.lift s).cells k = 1) : k % s.q = s.w := by
  have hk0 : 0 < k := by
    by_contra h
    have h0 : k = 0 := by omega
    rw [h0, wordX_zero] at hX
    omega
  have hξ : ∃ i, (P.lift s).xi i = (k : ℤ) := by
    rcases hk.lt_or_eq with hk' | rfl
    · exact wordX_eq_one_endpoint (P.lift s) hk0 hk' hX
    · exact ⟨0, (Profile.span_cells (P.lift s)).symm⟩
  obtain ⟨i, hi⟩ := hξ
  rw [Profile.xi_lift] at hi
  have hmod : (k : ℤ) % (s.q : ℤ) = (s.w : ℤ) := by
    rw [← hi, add_comm, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast s.w_lt_q)
  exact_mod_cast hmod

/-- The actual closed words of any chart with a row mark have at most two varying labeled slots. -/
theorem chart_at_most_two_slots_of_row {B : Diagram} {χ : Chart} {s : RowShift} {u : ℤ × ℤ}
    (hχ : χ.IsProperLegal) (hB : χ.IsChartOf B) (hmark : χ.ω.IsRowMark s u) :
    (diagramVariesSet B s.q).card ≤ 2 := by
  classical
  obtain ⟨t, ht⟩ := hB
  obtain ⟨v, hv⟩ := rowMark_compose_eq_liftCells s hχ.1
  have he : B = translate (t + (u + v)) (liftCells s χ.D) := by
    rw [ht, Chart.parent, hmark.compose hχ.1.2.1, hv, translate_translate, translate_translate,
      add_assoc]
  let L := liftCells s χ.D
  have hc : IsConnectedSkew L := isConnectedSkew_liftCells s _
  have hBc : IsConnectedSkew B := by rw [he]; exact isConnectedSkew_translate _ hc
  have hspan : span B = span L := by rw [he, span_translate]
  have phase (l : Label) (k : ℕ) (hk : k ≤ span B)
      (hOne : word (wordX B) (wordY B) l k = 1) :
      k % s.q = (if l = .X then s.w else 0) := by
    have hl : k ≤ span L := hspan ▸ hk
    rw [he] at hOne
    cases l
    · change wordX (translate _ L) k = 1 at hOne
      rw [wordX_translate hc _ hl] at hOne
      exact lift_cells_X_phase s (cellProfile χ.D).2 hl hOne
    · change wordY (translate _ L) k = 1 at hOne
      rw [wordY_translate hc _ hl] at hOne
      exact lift_cells_Y_phase s (cellProfile χ.D).2 hl hOne
  have hsub : diagramVariesSet B s.q ⊆ {(.X, s.w), (.Y, 0)} := by
    rintro ⟨l, r⟩ hm
    obtain ⟨i, hi, j, hj, hir, hjr, hne⟩ := (mem_variesSet.mp hm).2
    have hi' : i ≤ span B := by have := Finset.mem_range.mp hi; omega
    have hj' : j ≤ span B := by have := Finset.mem_range.mp hj; omega
    have hob (a : ℕ) (ha : a ≤ span B) :
        word (wordX B) (wordY B) l a = 0 ∨ word (wordX B) (wordY B) l a = 1 := by
      cases l
      · exact ((closedWord_wordX_wordY hBc).binary_le ha).1
      · exact ((closedWord_wordX_wordY hBc).binary_le ha).2
    have hr : r = (if l = .X then s.w else 0) := by
      rcases hob i hi' with hi0 | hi1
      · rcases hob j hj' with hj0 | hj1
        · exact (hne (hi0.trans hj0.symm)).elim
        · exact hjr.symm.trans (phase l j hj' hj1)
      · exact hir.symm.trans (phase l i hi' hi1)
    cases l <;> simp_all
  simpa using Finset.card_le_card hsub

/-- A chart with any row inner restores its pitch and width on every specified connected mate. -/
theorem restore_of_row_inner {F H : Diagram} {χ : Chart} {p : ℕ}
    (hχ : χ.IsProperLegal) (hp : χ.period = p) (hF : χ.IsChartOf F)
    (hrow : ∃ i : ℤ, ∀ x ∈ χ.ω.E, x.1 = i)
    (hH : IsConnectedSkew H) (hHF : cellSchur H = cellSchur F) :
    (diagramVariesSet H p).card = 2 ∧
      ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.period = p ∧
        ψ.ω.width = χ.ω.width ∧ span ψ.D = span χ.D ∧ span ψ.ω.E = p + χ.ω.width ∧
        2 ≤ ψ.D.card ∧ ψ.D.card < F.card ∧ 2 ≤ ψ.ω.E.card ∧ ψ.ω.E.card < F.card := by
  obtain ⟨s, u, hr⟩ := exists_row_mark_of_row_inner hχ.2.2.2 hχ.2.2.1 hrow
  obtain ⟨ψ, hψ, hψH, hω, -⟩ := exists_row_chart_of_schur_eq hχ hr hF hH hHF
  have hq : p = s.q := by exact_mod_cast hp.symm.trans hr.period
  apply restore_of_at_most_two_slots hχ hp hF hH hHF
  rw [hq]
  exact chart_at_most_two_slots_of_row hψ hψH (hω.symm ▸ hr)

end SkewRestorationTensor
