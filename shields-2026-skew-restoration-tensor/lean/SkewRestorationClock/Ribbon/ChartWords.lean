/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/ChartWords.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.ChartStationary
import SkewRestorationClock.Domino.WordCut

/-!
# The private words of the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`lem:private-count`, second assertion): "its private words are stationary".

The lists of the padded inverse of the mate board `hm ▸ properPaddedInverse PH` are the lists of the
profile `PH` (`isPaddedInverse_cast_lists`: the padded inverse of a fixed matrix has one pair of
lists, for any transport along `span PH = span PF`).  Hence the equal windows of
`chart_private_flags` are equal windows of the closed words `X`, `Y` of the mate
(`chart_private_words`), and no private labeled residue varies (`mate_private_not_varies`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words PowerSeries

/-- **The padded inverse of a fixed matrix has one pair of lists.** -/
theorem paddedInverse_lists_unique {n : ℕ} {M L : Matrix (Fin n) (Fin n) LambdaField}
    {C₁ I₁ C₂ I₂ : Finset (Fin n)} (h1 : IsPaddedInverse M L C₁ I₁)
    (h2 : IsPaddedInverse M L C₂ I₂) : C₁ = C₂ ∧ I₁ = I₂ := by
  classical
  have keyC : ∀ {C₁ I₁ C₂ I₂ : Finset (Fin n)}, IsPaddedInverse M L C₁ I₁ →
      IsPaddedInverse M L C₂ I₂ → C₁ ⊆ C₂ := by
    intro C₁ I₁ C₂ I₂ h1 h2 c hc
    by_contra hc2
    have := h1.left c hc c hc
    rw [if_pos rfl] at this
    have h0 : ∑ i ∈ I₁, L c i * M i c = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [h2.row_eq_zero c hc2 i, zero_mul]
    rw [h0] at this
    exact zero_ne_one this
  have keyI : ∀ {C₁ I₁ C₂ I₂ : Finset (Fin n)}, IsPaddedInverse M L C₁ I₁ →
      IsPaddedInverse M L C₂ I₂ → I₁ ⊆ I₂ := by
    intro C₁ I₁ C₂ I₂ h1 h2 i hi
    by_contra hi2
    have := h1.right i hi i hi
    rw [if_pos rfl] at this
    have h0 : ∑ c ∈ C₁, M i c * L c i = 0 :=
      Finset.sum_eq_zero fun c _ => by rw [h2.col_eq_zero c i hi2, mul_zero]
    rw [h0] at this
    exact zero_ne_one this
  exact ⟨Finset.Subset.antisymm (keyC h1 h2) (keyC h2 h1),
    Finset.Subset.antisymm (keyI h1 h2) (keyI h2 h1)⟩

/-- The lists of the transported padded inverse are the lists of the original, position by
position. -/
theorem isPaddedInverse_cast_lists {n n' : ℕ} (hm : n = n')
    {L : Matrix (Fin (n + 1)) (Fin (n + 1)) LambdaField} {C I : Finset (Fin (n + 1))}
    (hL : IsPaddedInverse (mulMat n jtSeries) L C I) {C' I' : Finset (Fin (n' + 1))}
    (hL' : IsPaddedInverse (mulMat n' jtSeries) (hm ▸ L) C' I') (k : ℕ) (hk : k < n + 1)
    (hk' : k < n' + 1) :
    ((⟨k, hk⟩ : Fin (n + 1)) ∈ C ↔ (⟨k, hk'⟩ : Fin (n' + 1)) ∈ C') ∧
      ((⟨k, hk⟩ : Fin (n + 1)) ∈ I ↔ (⟨k, hk'⟩ : Fin (n' + 1)) ∈ I') := by
  subst hm
  obtain ⟨h1, h2⟩ := paddedInverse_lists_unique hL hL'
  subst h1 h2
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- **The private words of the mate are stationary** (`lem:private-count`, second assertion), from
the end ranks: for a proper legal chart with ribbon outer, `p = w + 1 + L + 1`, `span D = M' + 1`, and a
Schur-equal connected mate `H`, the closed words `X`, `Y` of `H` at the private positions
`i p + w + 1 + x`, `0 ≤ x ≤ L`, do not depend on `i < M'` (consecutive windows agree), provided the
number of positions with `Y = 1` in the last private window equals the number in the first
(`hrank`: the rank of the plus reading). -/
theorem chart_private_words {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hw2 : χ.ω.width + 2 ≤ p) {L M' : ℕ}
    (hL : p = χ.ω.width + 1 + L + 1) (hM' : span χ.D = M' + 1)
    (e : (Finset.univ.image (Prof.properCol PF)) ≃ (Finset.univ.image (Prof.properRow PF)))
    (he : ∀ c d : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
          ((e c : Fin (Prof.span PF + 1)) : ℕ) < ((e d : Fin (Prof.span PF + 1)) : ℕ))
    (hweak : ∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((e c : Fin (Prof.span PF + 1)) : ℕ))
    (hrank : ((Finset.range (L + 1)).filter fun x =>
        wordY PH.cells (χ.ω.width + 1 + M' * p + x) = 1).card =
      ((Finset.range (L + 1)).filter fun x => wordY PH.cells (χ.ω.width + 1 + x) = 1).card) :
    ∀ i < M', ∀ x ≤ L,
      wordX PH.cells (χ.ω.width + 1 + (i + 1) * p + x) = wordX PH.cells (χ.ω.width + 1 + i * p + x) ∧
      wordY PH.cells (χ.ω.width + 1 + (i + 1) * p + x) = wordY PH.cells (χ.ω.width + 1 + i * p + x) := by
  obtain ⟨hm, CH, IH, hH, hflags⟩ := chart_private_flags hχ hF hD PF PH v hFeq hS hw2 hL hM' e he hweak
  have hspanPF : Prof.span PF = (M' + 1) * p + χ.ω.width := by
    obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF
    have : Prof.span PF = span χ.D * p + χ.ω.width := by
      rw [← hspanF, hFeq, SkewGluing.span_translate]
      unfold Prof.span
      exact (Prof.span_cells (P := PF)).symm
    rw [this, hM']
  have hpos : 0 < p := by omega
  have hMp : p ≤ M' * p + p := by omega
  have hword01 : ∀ k : ℕ, (wordX PH.cells k = 0 ∨ wordX PH.cells k = 1) ∧
      (wordY PH.cells k = 0 ∨ wordY PH.cells k = 1) := fun k => by
    constructor
    · rw [Prof.wordX_cells]; split_ifs <;> simp
    · rw [Prof.wordY_cells]; split_ifs <;> simp
  -- the columns and rows of the windows are the bits of the words
  have hcols : ∀ (a : ℕ) (hw : a + (L + 1) ≤ Prof.span PF + 1), 1 ≤ a → ∀ x : Fin (L + 1),
      x ∈ winSel a L hw CH ↔ wordY PH.cells (a + x) = 1 := by
    intro a hw ha x
    rw [mem_winSel_iff]
    have hk : a + (x : ℕ) < Prof.span PH + 1 := by rw [hm]; have := x.2; omega
    have := (isPaddedInverse_cast_lists hm (Prof.isPaddedInverse_properPaddedInverse PH) hH
      (a + x) hk (by have := x.2; omega)).1
    have e1 : winEmb a L hw x = ⟨a + x, by have := x.2; omega⟩ := rfl
    rw [e1, ← this, Domino.mem_properCol_iff]
    simp only [ne_eq, Fin.ext_iff, Fin.val_zero]
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, by omega⟩
  have hrows : ∀ (a : ℕ) (hw : a + (L + 1) ≤ Prof.span PF + 1), a + L < Prof.span PF → ∀ x : Fin (L + 1),
      x ∈ winSel a L hw IH ↔ wordX PH.cells (a + x) = 1 := by
    intro a hw hlt x
    rw [mem_winSel_iff]
    have hk : a + (x : ℕ) < Prof.span PH + 1 := by rw [hm]; have := x.2; omega
    have := (isPaddedInverse_cast_lists hm (Prof.isPaddedInverse_properPaddedInverse PH) hH
      (a + x) hk (by have := x.2; omega)).2
    have e1 : winEmb a L hw x = ⟨a + x, by have := x.2; omega⟩ := rfl
    rw [e1, ← this, Domino.mem_properRow_iff]
    simp only [ne_eq, Fin.ext_iff, Fin.val_last]
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, by rw [hm]; have := x.2; omega⟩
  have hcard : ∀ (a : ℕ) (hw : a + (L + 1) ≤ Prof.span PF + 1), 1 ≤ a →
      (winSel a L hw CH).card =
        ((Finset.range (L + 1)).filter fun x => wordY PH.cells (a + x) = 1).card := by
    intro a hw ha
    rw [← Finset.card_map Fin.valEmbedding]
    congr 1
    ext y
    simp only [Finset.mem_map, Fin.valEmbedding_apply, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, (hcols a hw ha x).mp hx⟩
    · rintro ⟨hy, h⟩
      exact ⟨⟨y, hy⟩, (hcols a hw ha ⟨y, hy⟩).mpr h, rfl⟩
  have hwin : ∀ i ≤ M', χ.ω.width + 1 + i * p + (L + 1) ≤ Prof.span PF + 1 := fun i hi => by
    have := Nat.mul_le_mul_right p hi
    rw [hspanPF, Nat.add_mul, one_mul]
    omega
  intro i hi x hx
  have hrankc : ∀ (hwM : χ.ω.width + 1 + M' * p + (L + 1) ≤ Prof.span PF + 1)
      (hw0 : χ.ω.width + 1 + (L + 1) ≤ Prof.span PF + 1),
      (winSel (χ.ω.width + 1 + M' * p) L hwM CH).card =
        (winSel (χ.ω.width + 1) L hw0 CH).card := fun hwM hw0 => by
    rw [hcard _ hwM (by omega), hcard _ hw0 (by omega)]
    exact hrank
  obtain ⟨eH, heH⟩ := exists_sorted_pairing (padded_card_eq hH)
  obtain ⟨⟨hC, hI⟩, -⟩ := hflags eH heH (padded_col_le_row hH eH heH) hrankc i hi (hwin i hi.le)
    (hwin (i + 1) hi)
  have hxF : x < L + 1 := by omega
  have hlt : ∀ j ≤ M', χ.ω.width + 1 + j * p + L < Prof.span PF := fun j hj => by
    have := Nat.mul_le_mul_right p hj
    rw [hspanPF, Nat.add_mul, one_mul]
    omega
  have c1 := (hcols (χ.ω.width + 1 + (i + 1) * p) (hwin (i + 1) hi) (by omega) ⟨x, hxF⟩)
  have c2 := (hcols (χ.ω.width + 1 + i * p) (hwin i hi.le) (by omega) ⟨x, hxF⟩)
  have r1 := (hrows (χ.ω.width + 1 + (i + 1) * p) (hwin (i + 1) hi) (hlt (i + 1) hi) ⟨x, hxF⟩)
  have r2 := (hrows (χ.ω.width + 1 + i * p) (hwin i hi.le) (hlt i hi.le) ⟨x, hxF⟩)
  have hCx := Finset.ext_iff.mp hC ⟨x, hxF⟩
  have hIx := Finset.ext_iff.mp hI ⟨x, hxF⟩
  simp only [Fin.val_mk] at c1 c2 r1 r2
  have y1 := (hword01 (χ.ω.width + 1 + (i + 1) * p + x)).2
  have y2 := (hword01 (χ.ω.width + 1 + i * p + x)).2
  have x1 := (hword01 (χ.ω.width + 1 + (i + 1) * p + x)).1
  have x2 := (hword01 (χ.ω.width + 1 + i * p + x)).1
  refine ⟨?_, ?_⟩
  · have := hIx
    rw [r1, r2] at this
    omega
  · have := hCx
    rw [c1, c2] at this
    omega

/-- **No private labeled residue of the mate varies.**  Under the hypotheses of
`chart_private_words`, for every residue `w + 1 ≤ r < p` and both labels, the closed words of the mate
are constant on the positions `≡ r (mod p)` in `[0, span H]`. -/
theorem mate_private_not_varies {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hw2 : χ.ω.width + 2 ≤ p) {L M' : ℕ}
    (hL : p = χ.ω.width + 1 + L + 1) (hM' : span χ.D = M' + 1)
    (e : (Finset.univ.image (Prof.properCol PF)) ≃ (Finset.univ.image (Prof.properRow PF)))
    (he : ∀ c d : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
          ((e c : Fin (Prof.span PF + 1)) : ℕ) < ((e d : Fin (Prof.span PF + 1)) : ℕ))
    (hweak : ∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((e c : Fin (Prof.span PF + 1)) : ℕ))
    (hrank : ((Finset.range (L + 1)).filter fun x =>
        wordY PH.cells (χ.ω.width + 1 + M' * p + x) = 1).card =
      ((Finset.range (L + 1)).filter fun x => wordY PH.cells (χ.ω.width + 1 + x) = 1).card)
    (ℓ : Label) {r0 : ℕ} (hr1 : χ.ω.width + 1 ≤ r0) (hr2 : r0 < p) :
    ¬ DiagramVaries PH.cells p ℓ r0 := by
  have hW := chart_private_words hχ hF hD PF PH v hFeq hS hw2 hL hM' e he hweak hrank
  have hspanPF : Prof.span PF = (M' + 1) * p + χ.ω.width := by
    obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF
    have : Prof.span PF = span χ.D * p + χ.ω.width := by
      rw [← hspanF, hFeq, SkewGluing.span_translate]
      unfold Prof.span
      exact (Prof.span_cells (P := PF)).symm
    rw [this, hM']
  have hsp : SkewGluing.span PF.cells = SkewGluing.span PH.cells :=
    span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
  have hN : SkewGluing.span PH.cells = (M' + 1) * p + χ.ω.width := by
    rw [← hsp, Prof.span_cells]; exact hspanPF
  have hpos : 0 < p := by omega
  -- the words at the positions of the residue are those of the first window
  have hchain : ∀ k ≤ M', wordX PH.cells (k * p + r0) = wordX PH.cells r0 ∧
      wordY PH.cells (k * p + r0) = wordY PH.cells r0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      obtain ⟨ihx, ihy⟩ := ih (by omega)
      obtain ⟨hx, hy⟩ := hW k (by omega) (r0 - (χ.ω.width + 1)) (by omega)
      have e1 : χ.ω.width + 1 + (k + 1) * p + (r0 - (χ.ω.width + 1)) = (k + 1) * p + r0 := by omega
      have e2 : χ.ω.width + 1 + k * p + (r0 - (χ.ω.width + 1)) = k * p + r0 := by omega
      rw [e1, e2] at hx hy
      exact ⟨hx.trans ihx, hy.trans ihy⟩
  intro hv
  unfold DiagramVaries at hv
  refine (not_varies_iff.mpr ?_) hv
  intro i j hi hj hir hjr
  have key : ∀ i, i ≤ span PH.cells → i % p = r0 →
      wordX PH.cells i = wordX PH.cells r0 ∧ wordY PH.cells i = wordY PH.cells r0 := by
    intro i hi hir
    have hdiv := Nat.div_add_mod i p
    rw [hir] at hdiv
    have hk : i / p ≤ M' := by
      by_contra hcon
      have : (M' + 1) * p ≤ i / p * p := Nat.mul_le_mul_right p (by omega)
      rw [hN] at hi
      nlinarith
    have := hchain (i / p) hk
    rw [mul_comm] at hdiv
    rw [← hdiv]
    exact this
  obtain ⟨hix, hiy⟩ := key i hi hir
  obtain ⟨hjx, hjy⟩ := key j hj hjr
  cases ℓ
  · exact hix.trans hjx.symm
  · exact hiy.trans hjy.symm

end SkewRestorationClock.Ribbon
