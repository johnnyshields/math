/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Endpoints.MixedUpperEndpoint
import SkewRibbonRecognition.Endpoints.MixedUpperStrictSign
import SkewRibbonRecognition.Completion.SourceReductionPivotFlags

/-!
# The actual mixed upper windows

Formalizes the closed-window recurrences and the strict signs in
`ph:mixed-upper-sign` of `shields-2026-skew-ribbon-recognition.tex`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewGluing.MarkedInner SkewRibbonRecognition.Comparison Finset

private theorem actual_ordinary_windows {L : LandingData} {s t : ℤ}
    (hW : L.μ.W.Nonempty) (hc : L.μ.case = .a) (hph : L.μ.IsPhases s t)
    (hδ : 0 < L.δ) (hp : Pinches L s t) {x : ℤ} (hx : 0 ≤ x) (hxw : x ≤ L.w) :
    (Xw L.E x = Xw L.μ.W x ∧ Yw L.E x = Yw L.μ.W x) ∧
      (Xw L.E ((span L.E : ℤ) - L.w + x) = Xw L.μ.W (L.δ + x) ∧
       Yw L.E ((span L.E : ℤ) - L.w + x) = Yw L.μ.W (L.δ + x)) := by
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, hW⟩
  have hWc := pivot_connected_W L.legal hc hph hW
  have hEc := L.legal.isConnectedSkew_compose L.connV
  obtain ⟨hs, hsv, ht, htv, hv, hvr, hJ, -, hX, -, -, -, hY, -, -, -⟩ :=
    ordWords L.legal hW hc hph
  have hN : (span L.E : ℤ) = (span L.V : ℤ) * L.μ.period + L.μ.width :=
    MarkedInner.span_compose L.connV L.legal
  have hm := span_pos L.connV
  have hD : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hSW : (span L.μ.W : ℤ) = L.μ.width := rfl
  have hpr := hp.1
  have hpc := hp.2.1
  constructor
  · rcases hx.eq_or_lt with h0 | h0
    · rw [← h0, Xw_zero, Xw_zero, Yw_zero, Yw_zero]
      exact ⟨rfl, rfl⟩
    have hxJ : x < (span L.μ.E : ℤ) := by omega
    have hxE : x < (span L.E : ℤ) := by rw [hN]; nlinarith
    have hxb : Xw L.E x = Xw L.μ.E x := by
      rw [Xw_of_mem (by omega) hxE, Xw_of_mem (by omega) hxJ]
      exact L.legal.wordB_compose_first L.connV (by omega) (by omega)
    have hxa : Yw L.E x = Yw L.μ.E x := by
      rw [Yw_of_mem (by omega) hxE, Yw_of_mem (by omega) hxJ]
      exact L.legal.wordA_compose_first L.connV (by omega) (by omega)
    have hXW := pivot_Xw L.legal hc hph hW (k := x) (by omega) (by change x ≤ (L.μ.width : ℤ); omega)
    have hYW := pivot_Yw L.legal hc hph hW (k := x) hx (by change x ≤ (L.μ.width : ℤ); omega)
    rw [ite_eq_right (by omega : x ≠ s), add_zero] at hXW
    exact ⟨hxb.trans hXW.symm, hxa.trans hYW.symm⟩
  · rcases hxw.lt_or_eq with hlt | he
    · let y := L.δ + x
      have hy1 : 1 ≤ y := by dsimp [y]; omega
      have hyv : y < L.μ.width := by dsimp [y]; omega
      have hyt : y ≠ t := by dsimp [y]; omega
      have shift : (span L.E : ℤ) - L.w + x =
          ((span L.V : ℤ) - 1) * L.μ.period + (L.μ.period + y) := by
        rw [hN]; dsimp [y]; rw [hD]; ring
      have hx1 : 1 ≤ (span L.E : ℤ) - L.w + x := by rw [hN]; nlinarith
      have hx2 : (span L.E : ℤ) - L.w + x < span L.E := by omega
      have hxb : Xw L.E ((span L.E : ℤ) - L.w + x) = Xw L.μ.E (L.μ.period + y) := by
        rw [Xw_of_mem hx1 hx2, Xw_of_mem (by omega) (by omega), shift]
        exact SkewRibbonPeriod.wordB_compose_last L.legal L.connV (by omega) (by omega)
      have hxa : Yw L.E ((span L.E : ℤ) - L.w + x) = Yw L.μ.E (L.μ.period + y) := by
        rw [Yw_of_mem hx1 hx2, Yw_of_mem (by omega) (by omega), shift]
        exact SkewRibbonPeriod.wordA_compose_last L.legal L.connV (by omega) (by omega)
      rw [hxb, hxa, hX y hy1 hyv, hY y hy1 hyv,
        pivot_Xw L.legal hc hph hW hy1 (by exact hyv.le),
        pivot_Yw L.legal hc hph hW (by omega : 0 ≤ y) (by exact hyv.le), ite_eq_right hyt, sub_zero]
      exact ⟨rfl, rfl⟩
    · have hEc' : IsConnectedSkew L.E := hEc
      rw [he, show (span L.E : ℤ) - L.w + L.w = span L.E by ring,
        show L.δ + L.w = (span L.μ.W : ℤ) by omega,
        Xw_span (span_pos hEc'), Yw_span (span_pos hEc'), Xw_span (span_pos hWc), Yw_span (span_pos hWc)]
      exact ⟨rfl, rfl⟩

private theorem actual_singleton_count {L : LandingData} {s t : ℤ}
    (hW : L.μ.W.Nonempty) (hc : L.μ.case = .a) (hph : L.μ.IsPhases s t)
    (hδ : 0 < L.δ) (hp : Pinches L s t) :
    let P := (cellProfile L.μ.W).2
    win (colsN P) 0 L.δ.toNat = win (rowsN P) 0 L.δ.toNat + 1 := by
  intro P
  have hWc := pivot_connected_W L.legal hc hph hW
  have hspW : (span L.μ.W : ℤ) = L.μ.width := rfl
  have hdl : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hδZ : (L.δ.toNat : ℤ) = L.δ := Int.toNat_of_nonneg hδ.le
  have hδ0 : 0 < L.δ.toNat := by omega
  have hs := sum_range_hwd hWc (m := L.δ.toNat) hδ0 (by omega)
  have hh := hwd_eq_height hWc (k := L.δ - 1) (by omega) (by omega)
  have hh' := heightAt_eq hWc (k := L.δ - 1) (by omega) (by omega)
  rw [hδZ, hh, ← hh', hp.2.2.2] at hs
  unfold win
  simp only [zero_add, Nat.Ico_zero_eq_range]
  have e : ∀ x ∈ range L.δ.toNat, ind (colsN P) x - ind (rowsN P) x =
      Yw L.μ.W x - Xw L.μ.W x := fun x hx => by
    have := mem_range.mp hx
    rw [ind_colsN hWc (by omega), ind_rowsN hWc (by omega)]
  have h := Finset.sum_congr rfl e
  rw [Finset.sum_sub_distrib, hs] at h
  linarith

/-- The actual upper compiler, including both closed caps, in `ph:mixed-upper-sign`. -/
theorem mixed_upper_actual_windows {L : LandingData} {s t a b : ℤ}
    (hW : L.μ.W.Nonempty) (hc : L.μ.case = .a) (hph : L.μ.IsPhases s t) (hδ : 0 < L.δ)
    (O : OriginalMark L) (hpO : O.ω.HasPhases b a) (hmix : O.ω.case.IsMixed) :
    let P := (cellProfile L.μ.W).2
    let d := L.δ.toNat
    (a.toNat < b.toNat ∧ b.toNat ≤ L.w) ∧
    win (colsN P) 0 d = win (rowsN P) 0 d + 1 ∧
    (O.ω.case = .d →
      (∀ x ≤ L.w, x + d ∈ rowsN P ↔ x ∈ rowsN P) ∧
      (∀ x ≤ L.w, ind (colsN P) (x + d) = ind (colsN P) x - contacts a.toNat b.toNat x)) ∧
    (O.ω.case = .c →
      (∀ x ≤ L.w, ind (rowsN P) (x + d) = ind (rowsN P) x + contacts a.toNat b.toNat x) ∧
      (∀ x ≤ L.w, x + d ∈ colsN P ↔ x ∈ colsN P)) := by
  intro P d
  have hl := O.legal
  have hw : O.ω.width = L.w := O.width_eq
  have hv : (span L.μ.W : ℤ) = L.μ.width := rfl
  have hD : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hd : (d : ℤ) = L.δ := Int.toNat_of_nonneg hδ.le
  have hWc := pivot_connected_W L.legal hc hph hW
  have hp := pinches_of_original L hW hph (by change (L.w : ℤ) < L.μ.width; omega) O
  have hr := hl.period_pos
  have hspan := hl.1.span_eq
  have hQ : O.ω.period = (span L.E : ℤ) - L.w := by
    rw [O.inner] at hspan
    change (span L.E : ℤ) = O.ω.period + O.ω.width at hspan
    rw [hw] at hspan
    omega
  have bounds (x : ℕ) (hx : x ≤ L.w) : (x : ℤ) ≤ span L.μ.W ∧ ((x + d : ℕ) : ℤ) ≤ span L.μ.W := by
    push_cast; omega
  have lowR (x : ℕ) (hx : x ≤ L.w) : ind (rowsN P) x = Xw L.E x :=
    (ind_rowsN hWc (bounds x hx).1).trans
      ((actual_ordinary_windows hW hc hph hδ hp (by omega) (by exact_mod_cast hx)).1.1.symm)
  have lowC (x : ℕ) (hx : x ≤ L.w) : ind (colsN P) x = Yw L.E x :=
    (ind_colsN hWc (bounds x hx).1).trans
      ((actual_ordinary_windows hW hc hph hδ hp (by omega) (by exact_mod_cast hx)).1.2.symm)
  have highR (x : ℕ) (hx : x ≤ L.w) : ind (rowsN P) (x + d) = Xw L.E (O.ω.period + x) := by
    rw [ind_rowsN hWc (bounds x hx).2, Nat.cast_add, hd, add_comm (x : ℤ), hQ]
    exact (actual_ordinary_windows hW hc hph hδ hp (by omega) (by exact_mod_cast hx)).2.1.symm
  have highC (x : ℕ) (hx : x ≤ L.w) : ind (colsN P) (x + d) = Yw L.E (O.ω.period + x) := by
    rw [ind_colsN hWc (bounds x hx).2, Nat.cast_add, hd, add_comm (x : ℤ), hQ]
    exact (actual_ordinary_windows hW hc hph hδ hp (by omega) (by exact_mod_cast hx)).2.2.symm
  have ind_mem (S : Finset ℕ) (x : ℕ) : x ∈ S ↔ ind S x = 1 := by
    unfold ind; split_ifs with h <;> simp [h]
  have hc' : O.ω.case = .c → O.ω.anti.case = .d := fun h => by rw [anti_case, h]; rfl
  have hanti : O.ω.anti.IsLegal ∧ O.ω.anti.HasPhases b a := by
    rcases O.legal.1.2 with he | hwne
    · have ho := he.2.2
      unfold AttachCase.IsMixed at hmix
      rw [ho] at hmix
      simp at hmix
    · have hn : O.ω.IsLegalNonempty := ⟨hl, hwne.1⟩
      rcases hpO with ⟨he, -, -⟩ | ⟨-, hf⟩
      · exact absurd he (Finset.nonempty_iff_ne_empty.mp hwne.1)
      · exact ⟨hn.anti.1, Or.inr ⟨hn.anti.2, hn.isPhases_anti hf⟩⟩
  obtain ⟨hlA, hpA⟩ := hanti
  have hcase : O.ω.case = .c ∨ O.ω.case = .d := by
    unfold AttachCase.IsMixed at hmix
    cases h : O.ω.case <;> simp_all
  have hbounds : 0 ≤ a ∧ a < b ∧ b ≤ (L.w : ℤ) := by
    rcases hcase with h | h
    · obtain ⟨h0,h1,h2,-⟩ := mixed_phases hlA (hc' h) hpA
      rw [width_anti, hw] at h2
      exact ⟨h0,h1,h2⟩
    · obtain ⟨h0,h1,h2,-⟩ := mixed_phases hl h hpO
      rw [hw] at h2
      exact ⟨h0,h1,h2⟩
  obtain ⟨ha, hab, hb⟩ := hbounds
  refine ⟨⟨by omega, by omega⟩, actual_singleton_count hW hc hph hδ hp, ?_, ?_⟩
  · intro hcd
    obtain ⟨hb1, ha1, -, -⟩ := mixed_slots hl hcd hpO
    rw [O.inner] at hb1 ha1
    constructor
    · intro x hx
      have hi := mixed_Xw_high hl hcd hpO (x := (x : ℤ)) (by omega) (by rw [hw]; exact_mod_cast hx)
      rw [O.inner] at hi
      rw [ind_mem (rowsN P), ind_mem (rowsN P), highR x hx, lowR x hx, hi]
    · intro x hx
      have hi := mixed_Yw_high hl hcd hpO (x := (x : ℤ)) (by omega) (by rw [hw]; exact_mod_cast hx)
      rw [O.inner] at hi
      rw [highC x hx, lowC x hx, hi]
      unfold contacts
      by_cases hxb : (x : ℤ) = b
      · rw [ite_eq_left (Or.inl hxb), hxb, hb1, ite_eq_right (by omega), ite_eq_left (by omega)]; norm_num
      · by_cases hxa : (x : ℤ) = a
        · rw [ite_eq_left (Or.inr hxa), hxa, ha1, ite_eq_left (by omega), ite_eq_right (by omega)]; norm_num
        · rw [ite_eq_right (by tauto), ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  · intro hcc
    have hcd := hc' hcc
    have hEc : IsConnectedSkew L.E := by rw [← O.inner]; exact hl.1.1
    have Xa (k : ℤ) (h1 : 0 ≤ k) (h2 : k ≤ span L.E) := Xw_antitranspose hEc h1 h2
    have Ya (k : ℤ) (h1 : 0 ≤ k) (h2 : k ≤ span L.E) := Yw_antitranspose hEc h1 h2
    obtain ⟨hb1, ha1, -, -⟩ := mixed_slots hlA hcd hpA
    rw [anti_E, O.inner, Ya _ (by omega) (by omega)] at hb1 ha1
    have hb0 : Xw L.E b = 0 := by omega
    have ha0 : Xw L.E a = 0 := by omega
    constructor
    · intro x hx
      have hx' : (x : ℤ) ≤ L.w := by exact_mod_cast hx
      have hi := mixed_Yw_high hlA hcd hpA (x := (x : ℤ)) (by omega)
        (by rw [width_anti, hw]; exact hx')
      rw [anti_E, period_anti, O.inner, Ya _ (by omega) (by omega), Ya _ (by omega) (by omega)] at hi
      rw [highR x hx, lowR x hx]
      unfold contacts
      by_cases hxb : (x : ℤ) = b
      · rw [ite_eq_left (Or.inl hxb)] at hi
        have hi' : 1 - Xw L.E (O.ω.period + b) = 0 := by simpa only [hxb] using hi
        rw [ite_eq_right (by omega), ite_eq_left (by omega), hxb, hb0]
        omega
      · by_cases hxa : (x : ℤ) = a
        · rw [ite_eq_left (Or.inr hxa)] at hi
          have hi' : 1 - Xw L.E (O.ω.period + a) = 0 := by simpa only [hxa] using hi
          rw [ite_eq_left (by omega), ite_eq_right (by omega), hxa, ha0]
          omega
        · rw [ite_eq_right (by tauto)] at hi
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    · intro x hx
      have hx' : (x : ℤ) ≤ L.w := by exact_mod_cast hx
      have hi := mixed_Xw_high hlA hcd hpA (x := (x : ℤ)) (by omega)
        (by rw [width_anti, hw]; exact hx')
      rw [anti_E, period_anti, O.inner, Xa _ (by omega) (by omega), Xa _ (by omega) (by omega)] at hi
      rw [ind_mem (colsN P), ind_mem (colsN P), highC x hx, lowC x hx]
      have he : Yw L.E (O.ω.period + x) = Yw L.E x := by omega
      rw [he]

/-- The strict-between conclusion in either mixed type, from the keyed order-zero readout.
The width-zero and `s=v,t=0` endpoint exclusions keep their separate proofs. -/
theorem mixed_upper_strict_of_keyed {L : LandingData} {s t : ℕ} {a b : ℤ}
    (hW : L.μ.W.Nonempty) (hc : L.μ.case = .a) (hph : L.μ.IsPhases (s : ℤ) (t : ℤ))
    (hδ : 0 < L.δ) (hs : L.δ ≤ s) (ht : t ≤ L.w)
    (O : OriginalMark L) (hpO : O.ω.HasPhases b a) (hmix : O.ω.case.IsMixed)
    (heq : keyAdj (betaDiagramOf (cellProfile L.μ.W).2) ((s : ℤ) - L.δ) t =
      keyAdj (betaDiagramOf (cellProfile L.μ.W).2) s (L.δ + t)) :
    (O.ω.case = .d → a < t ∧ (t : ℤ) < b) ∧
    (O.ω.case = .c → a < (s : ℤ) - L.δ ∧ (s : ℤ) - L.δ < b) := by
  let P := (cellProfile L.μ.W).2
  let d := L.δ.toNat
  let β := ((s : ℤ) - L.δ).toNat
  have hd : (d : ℤ) = L.δ := Int.toNat_of_nonneg hδ.le
  have hβ : (β : ℤ) = (s : ℤ) - L.δ := Int.toNat_of_nonneg (by omega)
  have hbd : β + d = s := by omega
  obtain ⟨-, hsv, ht0, htv⟩ := ordinary_phases L.legal hc hph hW
  have hD : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hβw : β ≤ L.w := by omega
  have hWc := pivot_connected_W L.legal hc hph hW
  obtain ⟨hab, hCR, hcd, hcc⟩ := mixed_upper_actual_windows hW hc hph hδ O hpO hmix
  have hrow : β + d ∈ rowsN P := by
    rw [hbd, mem_rowsN, ← mem_betaX_iff, pivot_betaX_W L.legal hc hph hW]
    exact Finset.mem_insert_self _ _
  have hcol : t ∈ colsN P := by
    rw [mem_colsN, ← mem_betaY_iff, pivot_betaY_W L.legal hc hph hW]
    exact Finset.mem_insert_self _ _
  have he : keyAdj (betaDiagramOf P) β t = keyAdj (betaDiagramOf P) (β + d : ℕ) (t + d : ℕ) := by
    rw [hbd, Nat.cast_add, hβ, hd, add_comm (t : ℤ), heq]
  have hcmp : 0 ≤ a ∧ 0 ≤ b := by
    rcases O.legal.1.2 with h | h
    · have ho := h.2.2
      unfold AttachCase.IsMixed at hmix
      rw [ho] at hmix
      simp at hmix
    · rcases hpO with ⟨he, -, -⟩ | ⟨-, hf⟩
      · exact absurd he (Finset.nonempty_iff_ne_empty.mp h.1)
      · exact ⟨hf.2.2.1, by have := hf.1; omega⟩
  constructor
  · intro h
    obtain ⟨hX,hY⟩ := hcd h
    have hk := mixed_upper_strict_d P hab.1 hβw ht hX hY hCR hrow hcol he
    omega
  · intro h
    obtain ⟨hX,hY⟩ := hcc h
    have hk := mixed_upper_strict_c P hab.1 hβw ht hX hY hCR hrow hcol he
    omega

end SkewRibbonRecognition.Endpoints
