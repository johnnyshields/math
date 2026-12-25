/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/LargeIntervalGrid.lean (cited tensor)
import SkewRestorationClock.Grid.ProfileOccFlags
import SkewRestorationTensor.IncidentWindows
import SkewRestorationTensor.LargeIntervalMatches

/-!
# The pitch grid of the specified mate

The positive proper components are located by the actual selected flags. A large factor of the
mate is a prime of the source proper determinant; enumerate its occurrences separately on the two
boards. The chart supplies the source openings and the border comparison supplies the mate grid
(`sec:transfer`).
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Grid SkewRestorationClock.Ribbon SkewRestorationClock.Words
  MvPolynomial
open SkewCornerDescent.Matrix (polynomialSpan polynomialSpan_le_of_dvd)

private theorem component_flags_iff {n a b : ℕ} (P : Profile n)
    (ha : 0 < a) (hab : a < b) (hb : b < Prof.span P) :
    PositiveInterval P.cells a b ↔ IsPosComp (profRows P, profCols P) a b := by
  have cut (k : ℕ) : hAt (profRows P, profCols P) (k + 1) = 0 ↔
      ((Finset.univ.image (Prof.properRow P)).filter
        (fun i : Fin (Prof.span P + 1) => i.val ≤ k)).card =
      ((Finset.univ.image (Prof.properCol P)).filter
        (fun i : Fin (Prof.span P + 1) => i.val ≤ k)).card := by
    rw [hAt_profile]
    simp only [Nat.lt_succ_iff]
    omega
  have hp := proper_positive_interval_iff P ha hab hb
  dsimp only at hp
  rw [hp]
  have left : a - 1 + 1 = a := by omega
  simp only [← cut, left]
  constructor
  · rintro ⟨hl, hr, hi⟩
    exact ⟨hab, hl, fun j hj hj' =>
      lt_of_le_of_ne (hAt_profile_nonneg P _) (Ne.symm (hi j hj hj')), hr⟩
  · rintro ⟨_, hl, hi, hr⟩
    exact ⟨hl, hr, fun j hj hj' => ne_of_gt (hi j hj hj')⟩

private theorem interval_of_component_flags {n a b : ℕ} (P : Profile n)
    (h : IsPosComp (profRows P, profCols P) a b) : PositiveInterval P.cells a b :=
  (component_flags_iff P (cols_pos P (posComp_a h).1) h.1 (rows_lt_span P (posComp_b h).1)).mpr h

private theorem component_dvd_proper_det {n a b : ℕ} (P : Profile n)
    (h : IsPosComp (profRows P, profCols P) a b) :
    (compProfile h).schur ∣ (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det := by
  have bal (k : ℕ) (hz : hAt (profRows P, profCols P) k = 0) : Bal (profRows P) (profCols P) k := by
    rw [hAt_eq_card] at hz
    unfold Bal below
    dsimp only at hz
    omega
  rw [← bd_profile_proper P, compProfile_schur h,
    bd_cut3 toep toep_lower _ _ (show a ≤ b + 1 by have := h.1; omega)
      ((profRows_card P).trans (profCols_card P).symm) (bal a h.2.1) (bal (b + 1) h.2.2.2)]
  exact ⟨bd toep (below (profRows P) a) (below (profCols P) a) *
    bd toep (above (profRows P) (b + 1)) (above (profCols P) (b + 1)), by ring⟩

private theorem profile_schur_polynomialSpan {n : ℕ} (P : Profile n) :
    polynomialSpan P.schur = Prof.span P := by
  have h := CornerGluing.polynomialSpan_cellSchur (isConnectedSkew_iff.mpr P.isConnectedSkew_cells)
  rw [cellSchur_bridge P.isConnectedSkew_cells, cellSchur_cells] at h
  exact h.trans (Prof.span_cells (P := P))

private theorem top_partial_not_dvd {n : ℕ} (P : Profile n) {s : ℕ}
    (hs : Prof.span P = s) (hpos : 0 < s) :
    pderiv s.toPNat' P.schur ∉ Ideal.span {P.schur} := by
  have htop : (s.toPNat' : ℕ) = Prof.span P := by
    rw [hs]
    simp [Nat.toPNat']
    omega
  have hspan : ((s.toPNat' : ℕ) : ℤ) = P.xi 0 - P.zeta (Fin.last n) := by
    rw [htop, Prof.span, Int.toNat_of_nonneg (P.xi_pos 0).le, P.zeta_last, sub_zero]
  let A := (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det
  let B := (-1 : Lambda) ^ n * A
  have hB : B ∈ supported ℚ {k : ℕ+ | k ≠ s.toPNat'} := by
    refine Subalgebra.mul_mem _
      (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _) ?_
    exact det_mem_subalgebra _ _ fun i j =>
      jtMatrix_entry_mem P.xi_strictAnti P.zeta_strictAnti s.toPNat' hspan i.succ j.castSucc
        (Or.inl (Fin.succ_ne_zero i))
  have hA0 : A ≠ 0 := by
    intro hz
    apply Prof.det_properSquare_ne_zero P
    change (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det = 0 at hz
    rw [Prof.det_properSquare, hz, map_zero]
  have hB0 : B ≠ 0 := mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hA0
  have hfree : s.toPNat' ∉ B.vars := notMem_vars_of_mem_supported hB
  have hvar : s.toPNat' ∈ P.schur.vars := by
    by_contra h
    have hD := pderiv_eq_zero_of_notMem_vars h
    rw [top_derivative_of_schur P htop] at hD
    exact hB0 hD
  rw [top_derivative_of_schur P htop, Ideal.mem_span_singleton]
  rintro ⟨g, hg⟩
  have hg0 : g ≠ 0 := fun h => hB0 (by change B = P.schur * g at hg; rw [hg, h, mul_zero])
  apply hfree
  rw [show B = P.schur * g from hg, mem_vars_iff_degreeOf_ne_zero,
    degreeOf_mul_eq (irreducible_schur _ P).ne_zero hg0]
  have hdegree := mem_vars_iff_degreeOf_ne_zero.mp hvar
  omega

private theorem source_occurrence_grid {n s p : ℕ} {P : Profile n} {f : Lambda} {χ : Chart}
    (hχ : χ.IsProperLegal) (hP : χ.IsChartOf P.cells) (hp : χ.period = p) (hlarge : p ≤ s)
    (O : ProfileOcc P f s) : ∀ i ≤ O.r, (p : ℤ) ∣ (O.a i : ℤ) := by
  intro i hi
  rcases i with _ | i
  · simp [O.flags.a_zero]
  have hlt : i < O.r := by omega
  obtain ⟨C, ⟨hC, ha, he⟩, _⟩ := (positive_interval_iff_component P.isConnectedSkew_cells).mp
    (interval_of_component_flags P (O.flags.comp i hlt))
  have hs := O.e_eq i hlt
  have hsize : span C = s := by omega
  obtain ⟨D, _, _, _, ha', _, _, _, _, _⟩ := chart_large_component hχ hP hp
    (show C ∈ largeComponents p P.cells from Finset.mem_filter.mpr ⟨hC, by omega⟩)
  exact ⟨componentStart χ.D D, by rw [← ha, ha', Nat.cast_mul, mul_comm]⟩

private theorem large_component_phase {n a b p : ℕ} (P : Profile n) {χ : Chart}
    (hχ : χ.IsProperLegal) (hP : χ.IsChartOf P.cells) (hp : χ.period = p)
    (h : IsPosComp (profRows P, profCols P) a b) (hl : p ≤ b - a) :
    (p : ℤ) ∣ (((b - a : ℕ) : ℤ) - χ.ω.width) := by
  obtain ⟨C, ⟨hC, ha, he⟩, _⟩ := (positive_interval_iff_component P.isConnectedSkew_cells).mp
    (interval_of_component_flags P h)
  have hsize : span C = b - a := by omega
  obtain ⟨D, _, _, _, _, hs, _, _, _, _⟩ := chart_large_component hχ hP hp
    (show C ∈ largeComponents p P.cells from Finset.mem_filter.mpr ⟨hC, by omega⟩)
  exact ⟨span D, by rw [← hsize, hs, Nat.cast_add, Nat.cast_mul]; ring⟩

private theorem source_border_phase {n s p : ℕ} {P : Profile n} {f : Lambda} {χ : Chart}
    (hχ : χ.IsProperLegal) (hP : χ.IsChartOf P.cells) (hp : χ.period = p) (hlarge : p ≤ s)
    (O : ProfileOcc P f s) (hsw : (p : ℤ) ∣ ((s : ℤ) - χ.ω.width)) :
    ∀ j ≤ O.r, (p : ℤ) ∣ ((O.e j : ℤ) - O.a j - χ.ω.width) := by
  have ha := source_occurrence_grid hχ hP hp hlarge O
  intro j hj
  rcases lt_or_eq_of_le hj with hj' | rfl
  · rw [O.e_eq j hj', Nat.cast_add]
    convert dvd_add (dvd_sub (ha (j + 1) (by omega)) (ha j hj)) hsw using 1
    ring
  · rw [O.flags.e_last, show Prof.span P = span P.cells from (Prof.span_cells (P := P)).symm,
      (chart_numerics_of_isChartOf hp.symm hχ hP).1,
      Nat.cast_add, Nat.cast_mul]
    have hm : (p : ℤ) ∣ (span χ.D : ℤ) * p := ⟨span χ.D, by ring⟩
    convert dvd_sub hm (ha O.r le_rfl) using 1
    ring

private theorem chart_mate_large_occurrences {n₁ n₂ a b p : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂}
    {χ : Chart} (hχ : χ.IsProperLegal) (hP : χ.IsChartOf P₁.cells) (hp : χ.period = p)
    (hM : P₁.schur = P₂.schur) (h : IsPosComp (profRows P₂, profCols P₂) a b)
    (hlarge : p ≤ b - a) :
    let f := (compProfile h).schur
    let s := b - a
    Prime f ∧ (∀ u ∈ f.vars, (u : ℕ) ≤ s) ∧ 0 < s ∧
      pderiv s.toPNat' f ∉ Ideal.span {f} ∧ P₁.schur ∉ Ideal.span {f} ∧
      (p : ℤ) ∣ ((s : ℤ) - χ.ω.width) ∧
      ∃ (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s),
        (∀ j ≤ O₁.r, (p : ℤ) ∣ ((O₁.e j : ℤ) - O₁.a j - χ.ω.width)) ∧
        ∃ i < O₂.r, O₂.a (i + 1) = a ∧ O₂.e i = b := by
  intro f s
  have hsp : polynomialSpan f = s := compSchur_span h
  have hs : 0 < s := by have := h.1; dsimp [s]; omega
  have hf : Irreducible f := compSchur_irreducible h
  have hdvd := component_dvd_proper_det P₂ h
  rw [← proper_det_eq_of_profile_schur_eq P₁ P₂ hM, ← bd_profile_proper P₁] at hdvd
  obtain ⟨A, B, h₁, hdv⟩ := exists_comp_of_dvd hf.prime _ _ _ rfl (validFlags_profile P₁) hdvd
  rw [← compProfile_schur h₁] at hdv
  have assoc := hf.associated_of_dvd (compSchur_irreducible h₁) hdv
  have hfun : f = (compProfile h₁).schur := compSchur_eq_of_associated h h₁ assoc
  have hlen : s = B - A := by rw [← hsp, hfun, compSchur_span h₁]
  obtain ⟨O₁, -, -⟩ := profileOcc_of_flags P₁ h₁
  obtain ⟨O₂, ⟨i, hi, hai⟩, -⟩ := profileOcc_of_flags P₂ h
  rw [← hfun, ← hlen] at O₁
  have hsw : (p : ℤ) ∣ ((s : ℤ) - χ.ω.width) := by
    rw [hlen]
    exact large_component_phase P₁ hχ hP hp h₁ (hlen ▸ hlarge)
  have hMne : P₁.schur ∉ Ideal.span {f} := by
    intro hh
    have ass := hf.associated_of_dvd (irreducible_schur _ P₁) (Ideal.mem_span_singleton.mp hh)
    have hle := polynomialSpan_le_of_dvd hf.ne_zero ass.symm.dvd
    rw [profile_schur_polynomialSpan, hsp] at hle
    have hN : b < Prof.span P₁ :=
      (rows_lt_span P₂ (posComp_b h).1).trans_eq (operator_span_eq_of_schur_eq P₁ P₂ hM).symm
    dsimp [s] at hle
    omega
  have hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s := by
    intro u hu
    rw [← hsp]
    exact Finset.le_sup hu
  have hder : pderiv s.toPNat' f ∉ Ideal.span {f} :=
    top_partial_not_dvd (compProfile h) (span_compProfile h) hs
  have hb : O₂.e i = b := by
    rw [O₂.e_eq i hi, hai]
    have := h.1
    omega
  exact ⟨hf.prime, hfs, hs, hder, hMne, hsw, O₁, O₂,
    source_border_phase hχ hP hp hlarge O₁ hsw, i, hi, hai, hb⟩

/-- Every actual large proper component of a Schur mate opens on the source pitch grid and
closes at the source overlap phase. The prime occurrences are constructed on both profiles. -/
theorem chart_mate_large_component_grid {n₁ n₂ a b p : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂}
    {χ : Chart} (hχ : χ.IsProperLegal) (hP : χ.IsChartOf P₁.cells) (hp : χ.period = p)
    (hM : P₁.schur = P₂.schur) (h : IsPosComp (profRows P₂, profCols P₂) a b)
    (hlarge : p ≤ b - a) : (p : ℤ) ∣ (a : ℤ) ∧ (p : ℤ) ∣ ((b : ℤ) - χ.ω.width) := by
  obtain ⟨hf, hfs, hs, hd, hn, hsw, O₁, O₂, hsrc, i, hi, ha, he⟩ :=
    chart_mate_large_occurrences hχ hP hp hM h hlarge
  have hg := (profile_border_pitch_grid hf hfs hs hd O₁ O₂ hM hn hsrc hsw).2
  exact ⟨ha ▸ (hg (i + 1) (by omega)).1, he ▸ (hg i hi.le).2⟩

/-- Both borders of a selected large occurrence have actual source incident products agreeing
modulo its prime throughout the available gap windows, each of length at least the pitch.
Neither match prescribes an order on equal primes. -/
theorem chart_mate_large_incident_products {n₁ n₂ a b p : ℕ}
    {P₁ : Profile n₁} {P₂ : Profile n₂} {χ : Chart}
    (hχ : χ.IsProperLegal) (hP : χ.IsChartOf P₁.cells) (hp : χ.period = p)
    (hM : P₁.schur = P₂.schur) (h : IsPosComp (profRows P₂, profCols P₂) a b)
    (hlarge : p ≤ b - a) :
    let f := (compProfile h).schur
    let s := b - a
    ∃ (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s) (i : ℕ), i < O₂.r ∧
      O₂.a (i + 1) = a ∧ O₂.e i = b ∧
      ∀ j, j = i ∨ j = i + 1 →
        let k := min (O₂.e j - O₂.a j - s) (s + 1)
        p ≤ k ∧ IncidentProductsMatch k O₁ O₂ j := by
  obtain ⟨hf, hfs, hs, hd, hn, hsw, O₁, O₂, hsrc, i, hi, ha, he⟩ :=
    chart_mate_large_occurrences hχ hP hp hM h hlarge
  refine ⟨O₁, O₂, i, hi, ha, he, fun j hj => ?_⟩
  have hj' : j ≤ O₂.r := by rcases hj with rfl | rfl <;> omega
  obtain ⟨hopen, hclose⟩ := (profile_border_pitch_grid hf hfs hs hd O₁ O₂ hM hn hsrc hsw).2 j hj'
  have hdiff : (p : ℤ) ∣ ((O₂.e j : ℤ) - O₂.a j - (b - a : ℕ)) := by
    convert dvd_sub (dvd_sub hclose hopen) hsw using 1
    ring
  have hgap : O₂.a j + (b - a) < O₂.e j := O₂.mate.s_lt j hj'
  have hle := Int.le_of_dvd (show 0 < (O₂.e j : ℤ) - O₂.a j - (b - a : ℕ) by omega) hdiff
  exact ⟨le_min (by omega) (hlarge.trans (Nat.le_succ _)),
    matched_incident_products_small hf hfs hs hd O₁ O₂ hM hn hj'⟩

/-- The pitch alignment holds on the specified diagram, independently of its translation. -/
theorem chart_mate_large_diagram_grid {χ : Chart} {H C : Diagram} {p : ℕ}
    (hχ : χ.IsProperLegal) (hp : χ.period = p) (hH : IsConnectedSkew H)
    (hS : cellSchur χ.parent = cellSchur H) (hC : C ∈ largeComponents p H) :
    (p : ℤ) ∣ (componentStart H C : ℤ) ∧
      (p : ℤ) ∣ ((componentStart H C + span C : ℕ) - (χ.ω.width : ℤ)) := by
  classical
  let P := (cellProfile χ.parent).2
  let Q := (cellProfile H).2
  have hF := hχ.2.2.2.isConnectedSkew_compose hχ.1
  obtain ⟨u, hu⟩ := hF.exists_translate_cells
  obtain ⟨v, hv⟩ := hH.exists_translate_cells
  have hu' : χ.parent = translate u P.cells := hu
  have hv' : H = translate v Q.cells := hv
  have hP : χ.IsChartOf P.cells := by
    refine ⟨-u, ?_⟩
    have ht := congrArg (SkewGluing.translate (-u)) hu'
    rw [SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero] at ht
    exact ht.symm
  have hM : P.schur = Q.schur := by
    rw [hu', hv', cellSchur_translate, cellSchur_translate, cellSchur_cells, cellSchur_cells] at hS
    exact hS
  rw [hv', largeComponents_translate] at hC
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
  obtain ⟨hB, hpB⟩ := Finset.mem_filter.mp hB
  have hi := component_positive_interval Q.isConnectedSkew_cells hB
  have hspanQ : span Q.cells = Prof.span Q := Prof.span_cells
  have hf := (component_flags_iff Q hi.start_pos hi.start_lt_end
    (hspanQ ▸ hi.end_lt_span)).mp hi
  have hlarge : p ≤ componentStart Q.cells B + span B - componentStart Q.cells B := by omega
  have hg := chart_mate_large_component_grid hχ hP hp hM hf hlarge
  rw [hv', componentStart_translate Q.isConnectedSkew_cells.2.1
    (CornerGluing.isEdgeConnected_component hB).1, SkewGluing.span_translate]
  exact hg

end SkewRestorationTensor
