-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/TwoCopyActual.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/TwoCopyActual.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/TwoCopyActual.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.TwoCopyOrdinary

/-!
# The actual two-copy diagram in block order

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:ordinary-two-copy`): the complete actual flags of
`Z = Row₂ ∘_μ J` for an ordinary case-(a) finer of period `r`, width `v` and phases `(s, t)`,

`X_Z = B₀ ⊔ (r + B₀) ⊔ (2r + B₊) ⊔ {2r + s}`, `Y_Z = C₀ ⊔ (r + C₀) ⊔ (2r + C₊) ⊔ {t}`

(`mem_betaX_twoCopy`, `mem_betaY_twoCopy`), and the consequence that the full Jacobi–Trudi matrix
of `Z` over the fraction field of `Λ`, with rows and columns sorted into native-plus-returned
order, is the bordered two-copy matrix of `ph:ordinary-two-copy`:
`D₂ = [[D₀, 0, 0], [D₁, D₀, 0], [E₂, E₁, K₀]]` with `D₀ = [[JT(B₊, C₊), 0], [X, JT(B₋, C₋)]]` and
`K₀ = JT(2r + B₊, 2r + C₊)`, all three diagonal pieces invertible
(`ordinary_twoCopy_coframes`).  The whole adjugate of that bordered matrix then gives the actual
coframes of `Z`: on the first two periods the right coframe is the normalized right null vector
`v₀ = (-D₂⁻¹ b, 1)`, and at every row off the initial mark rows the left coframe is the
normalized left null vector `w₀ = (-c D₂⁻¹, 1)`; both normalizers are nonzero, both
compensators are retained, and no phase condition beyond the ordinary case is used.  At `t = 0`
the zero column is the returned one, at `s = v` the top row is.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewCofactorIndependence
  SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap Matrix

variable {μ : MarkedInner} {s t : ℤ}

/-! ### Closed words of `Z` and the flags -/

section Flags

variable (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) (hph : μ.IsPhases s t)
include hμ hW hca hph

theorem ordXw_width : Xw μ.E μ.width = if s < μ.width then 1 else 0 := by
  have h : μ.IsLegalNonempty := ⟨hμ, hW⟩
  have OW := SkewGluing.FoldSupplied.IsLegalNonempty.ordWords h hca hph
  obtain ⟨hr, hsp⟩ := period_span hμ
  obtain ⟨hs1, hsv, -, -, -, -⟩ := hph
  have hv1 := OW.v_pos
  have hvr := OW.v_lt
  unfold Xw
  rw [ite_eq_right (by omega), ite_eq_right (by omega), OW.B_v]
  have hsN : ((s.toNat : ℕ) : ℤ) = s := by omega
  by_cases hs : s < μ.width
  · rw [ite_eq_left (by omega), ite_eq_left hs]
  · rw [ite_eq_right (by omega), ite_eq_right hs]

omit hW hca hph in
theorem span_twoCopy : (span (twoCopy μ) : ℤ) = 2 * μ.period + μ.width := by
  unfold twoCopy; rw [MarkedInner.span_compose row2_connected hμ, span_row2]

omit hW hca hph in
theorem isConnectedSkew_twoCopy : IsConnectedSkew (twoCopy μ) :=
  hμ.isConnectedSkew_compose row2_connected

/-- **The row flags of `Z`.** -/
theorem mem_betaX_twoCopy (k : ℤ) :
    k ∈ betaX (twoCopy μ) ↔ k ∈ ordBp μ ∨ k ∈ ordBm μ ∨ k - μ.period ∈ ordBp μ ∨
      k - μ.period ∈ ordBm μ ∨ k - 2 * μ.period ∈ ordBp μ ∨ k = 2 * μ.period + s := by
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, hXr, hcopy, hXs, hXN, -⟩ := ordWords hμ hW hca hph
  have hXv := ordXw_width hμ hW hca hph
  have hr : 1 ≤ μ.period := by omega
  have hXZ : ∀ k, 0 ≤ k → k ≤ 2 * μ.period + μ.width →
      Xw (twoCopy μ) k = Xw μ.E (if k ≤ μ.period then k else k - μ.period) := fun k h0 h1 => by
    rw [(ordinary_twoCopy_words hμ hW hca hph h0 h1).1, natPos_two hr h0]
  rw [mem_betaX_iff_Xw (isConnectedSkew_twoCopy hμ), span_twoCopy hμ]
  simp only [ordBp, ordBm, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo]
  constructor
  · rintro ⟨h1, h2, hx⟩
    rw [hXZ k (by omega) h2] at hx
    by_cases hkr : k ≤ μ.period
    · rw [ite_eq_left hkr] at hx
      by_cases hkv : k ≤ μ.width
      · exact Or.inl ⟨⟨h1, hkv⟩, hx⟩
      · by_cases hk : k = μ.period
        · subst hk; rw [hXr] at hx; omega
        · exact Or.inr (Or.inl ⟨⟨by omega, by omega⟩, hx⟩)
    · rw [ite_eq_right hkr] at hx
      by_cases hkv : k - μ.period ≤ μ.width
      · exact Or.inr (Or.inr (Or.inl ⟨⟨by omega, hkv⟩, hx⟩))
      by_cases hkp : k - μ.period < μ.period
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨by omega, hkp⟩, hx⟩)))
      by_cases hk : k = 2 * μ.period
      · rw [show k - μ.period = μ.period by omega, hXr] at hx; omega
      by_cases hkN : k = 2 * μ.period + μ.width
      · by_cases hs : s = μ.width
        · right; right; right; right; right; omega
        · right; right; right; right; left
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          rw [show k - 2 * μ.period = μ.width by omega, hXv, ite_eq_left (by omega)]
      · have e : k - μ.period = μ.period + (k - 2 * μ.period) := by ring
        rw [e, hcopy _ (by omega) (by omega)] at hx
        by_cases hb : k - 2 * μ.period = s
        · right; right; right; right; right; omega
        · rw [ite_eq_right hb, add_zero] at hx
          right; right; right; right; left
          exact ⟨⟨by omega, by omega⟩, hx⟩
  · rintro (⟨⟨h1, h2⟩, hx⟩ | ⟨⟨h1, h2⟩, hx⟩ | ⟨⟨h1, h2⟩, hx⟩ | ⟨⟨h1, h2⟩, hx⟩ | ⟨⟨h1, h2⟩, hx⟩ | hk)
    · refine ⟨h1, by omega, ?_⟩
      rw [hXZ k (by omega) (by omega), ite_eq_left (by omega)]; exact hx
    · refine ⟨by omega, by omega, ?_⟩
      rw [hXZ k (by omega) (by omega), ite_eq_left (by omega)]; exact hx
    · refine ⟨by omega, by omega, ?_⟩
      rw [hXZ k (by omega) (by omega), ite_eq_right (by omega)]; exact hx
    · refine ⟨by omega, by omega, ?_⟩
      rw [hXZ k (by omega) (by omega), ite_eq_right (by omega)]; exact hx
    · refine ⟨by omega, by omega, ?_⟩
      rw [hXZ k (by omega) (by omega), ite_eq_right (by omega)]
      by_cases hbv : k - 2 * μ.period = μ.width
      · rw [show k - μ.period = μ.period + μ.width by omega, hXN]
      · rw [show k - μ.period = μ.period + (k - 2 * μ.period) by ring,
          hcopy _ (by omega) (by omega), hx]
        have : k - 2 * μ.period ≠ s := fun he => by rw [he, hXs] at hx; omega
        rw [ite_eq_right this, add_zero]
    · subst hk
      refine ⟨by omega, by omega, ?_⟩
      rw [hXZ _ (by omega) (by omega), ite_eq_right (by omega)]
      by_cases hsv' : s = μ.width
      · rw [show 2 * μ.period + s - μ.period = μ.period + μ.width by omega, hXN]
      · rw [show 2 * μ.period + s - μ.period = μ.period + s by ring, hcopy _ (by omega) (by omega),
          hXs, ite_eq_left rfl]; rfl

/-- **The column flags of `Z`.** -/
theorem mem_betaY_twoCopy (k : ℤ) :
    k ∈ betaY (twoCopy μ) ↔ k ∈ ordCp μ t ∨ k ∈ ordCm μ ∨ k - μ.period ∈ ordCp μ t ∨
      k - μ.period ∈ ordCm μ ∨ k - 2 * μ.period ∈ ordCp μ t ∨ k = t := by
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -, -, -, -, hYr, hcopy, hYt, hYv, -⟩ :=
    ordWords hμ hW hca hph
  have hr : 1 ≤ μ.period := by omega
  have hYZ : ∀ k, 0 ≤ k → k ≤ 2 * μ.period + μ.width →
      Yw (twoCopy μ) k = if k = μ.period + t ∧ 0 < t then 0 else
        Yw μ.E (if k ≤ μ.period then k else k - μ.period) := fun k h0 h1 => by
    rw [(ordinary_twoCopy_words hμ hW hca hph h0 h1).2, natPos_two hr h0]
  rw [mem_betaY_iff_Yw (isConnectedSkew_twoCopy hμ), span_twoCopy hμ]
  simp only [ordCp, ordCm, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo]
  constructor
  · rintro ⟨h1, h2, hx⟩
    rw [hYZ k h1 h2.le] at hx
    by_cases hex : k = μ.period + t ∧ 0 < t
    · rw [ite_eq_left hex] at hx; omega
    rw [ite_eq_right hex] at hx
    by_cases hkr : k ≤ μ.period
    · rw [ite_eq_left hkr] at hx
      by_cases hkv : k ≤ μ.width
      · by_cases hkt : k = t
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hkt))))
        · exact Or.inl ⟨⟨h1, hkv⟩, hx, hkt⟩
      · by_cases hk : k = μ.period
        · subst hk
          rw [hYr] at hx
          have ht : 0 < t := by by_contra h; rw [ite_eq_right h] at hx; omega
          right; right; left
          refine ⟨⟨by omega, by omega⟩, ?_, by omega⟩
          rw [sub_self, Yw_zero]
        · exact Or.inr (Or.inl ⟨⟨by omega, by omega⟩, hx⟩)
    · rw [ite_eq_right hkr] at hx
      by_cases hkv : k - μ.period ≤ μ.width
      · right; right; left
        refine ⟨⟨by omega, hkv⟩, hx, fun he => hex ⟨by omega, by omega⟩⟩
      by_cases hkp : k - μ.period < μ.period
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨by omega, hkp⟩, hx⟩)))
      by_cases hk : k = 2 * μ.period
      · rw [show k - μ.period = μ.period by omega, hYr] at hx
        have ht : 0 < t := by by_contra h; rw [ite_eq_right h] at hx; omega
        right; right; right; right; left
        refine ⟨⟨by omega, by omega⟩, ?_, by omega⟩
        rw [show k - 2 * μ.period = 0 by omega, Yw_zero]
      · have e : k - μ.period = μ.period + (k - 2 * μ.period) := by ring
        rw [e, hcopy _ (by omega) (by omega)] at hx
        have hbt : k - 2 * μ.period ≠ t := fun he => by rw [ite_eq_left he, he, hYt] at hx; omega
        rw [ite_eq_right hbt, sub_zero] at hx
        right; right; right; right; left
        exact ⟨⟨by omega, by omega⟩, hx, hbt⟩
  · rintro (⟨⟨h1, h2⟩, hx, hkt⟩ | ⟨⟨h1, h2⟩, hx⟩ | ⟨⟨h1, h2⟩, hx, hkt⟩ | ⟨⟨h1, h2⟩, hx⟩ |
      ⟨⟨h1, h2⟩, hx, hkt⟩ | hk)
    · refine ⟨h1, by omega, ?_⟩
      rw [hYZ k (by omega) (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; exact hx
    · refine ⟨by omega, by omega, ?_⟩
      rw [hYZ k (by omega) (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; exact hx
    · refine ⟨by omega, by omega, ?_⟩
      rcases eq_or_lt_of_le h1 with h0 | h0
      · have hk : k = μ.period := by omega
        subst hk
        have ht : 0 < t := by omega
        rw [hYZ _ (by omega) (by omega), ite_eq_right (by omega), ite_eq_left le_rfl, hYr,
          ite_eq_left ht]
      · rw [hYZ k (by omega) (by omega), ite_eq_right (fun he => hkt (by omega)),
          ite_eq_right (by omega)]; exact hx
    · refine ⟨by omega, by omega, ?_⟩
      rw [hYZ k (by omega) (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact hx
    · have hbv : k - 2 * μ.period < μ.width := by
        rcases eq_or_lt_of_le h2 with h | h
        · rw [h, hYv] at hx; omega
        · exact h
      refine ⟨by omega, by omega, ?_⟩
      rw [hYZ k (by omega) (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      rcases eq_or_lt_of_le h1 with h0 | h0
      · have ht : 0 < t := by omega
        rw [show k - μ.period = μ.period by omega, hYr, ite_eq_left ht]
      · rw [show k - μ.period = μ.period + (k - 2 * μ.period) by ring,
          hcopy _ (by omega) (by omega), hx, ite_eq_right hkt, sub_zero]
    · subst hk
      refine ⟨ht0, by omega, ?_⟩
      rw [hYZ _ ht0 (by omega), ite_eq_right (by omega), ite_eq_left (by omega), hYt]

end Flags

/-! ### The row and column values in block order -/

/-- The decreasing listing of a finite set, by `Fin m`, when it has `m` elements. -/
noncomputable def decList (S : Finset ℤ) (m : ℕ) : Fin m → ℤ :=
  if h : S.card = m then decEnum S h else fun _ => 0

theorem decList_eq (S : Finset ℤ) {m : ℕ} (h : S.card = m) : decList S m = decEnum S h := by
  unfold decList; simp only [h, dite_true]

theorem decList_mem (S : Finset ℤ) {m : ℕ} (h : S.card = m) (i : Fin m) : decList S m i ∈ S := by
  rw [decList_eq S h]; exact decEnum_mem S h i

theorem decList_strictAnti (S : Finset ℤ) {m : ℕ} (h : S.card = m) : StrictAnti (decList S m) := by
  rw [decList_eq S h]; exact decEnum_strictAnti S h

theorem exists_decList (S : Finset ℤ) {m : ℕ} (h : S.card = m) {x : ℤ} (hx : x ∈ S) :
    ∃ i, decList S m i = x := by
  rw [decList_eq S h]; exact exists_decEnum S h hx

/-- The index type of the ordinary two-copy order. -/
abbrev OrdIdx (μ : MarkedInner) : Type :=
  TwoIdx (Fin (ordBp μ).card) (Fin (ordBm μ).card) (Fin (ordBp μ).card)

/-- The row values of `Z` in two-copy order: `B₊`, `B₋`, `r + B₊`, `r + B₋`, `2r + B₊`, `2r + s`. -/
noncomputable def tcRow (μ : MarkedInner) (s : ℤ) : OrdIdx μ → ℤ :=
  Sum.elim (Sum.elim (Sum.elim (Sum.elim (decList (ordBp μ) _) (decList (ordBm μ) _))
      (Sum.elim (fun i => μ.period + decList (ordBp μ) _ i)
        (fun i => μ.period + decList (ordBm μ) _ i)))
      (fun e => 2 * μ.period + decList (ordBp μ) _ e))
    (fun _ => 2 * μ.period + s)

/-- The column values of `Z` in two-copy order: `C₊`, `C₋`, `r + C₊`, `r + C₋`, `2r + C₊`, `t`. -/
noncomputable def tcCol (μ : MarkedInner) (t : ℤ) : OrdIdx μ → ℤ :=
  Sum.elim (Sum.elim (Sum.elim (Sum.elim (decList (ordCp μ t) _) (decList (ordCm μ) _))
      (Sum.elim (fun i => μ.period + decList (ordCp μ t) _ i)
        (fun i => μ.period + decList (ordCm μ) _ i)))
      (fun e => 2 * μ.period + decList (ordCp μ t) _ e))
    (fun _ => t)

section Values

variable (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) (hph : μ.IsPhases s t)
include hμ hW hca hph

omit hμ hW hca hph in
theorem mem_ordBp {x : ℤ} : x ∈ ordBp μ ↔ (1 ≤ x ∧ x ≤ μ.width) ∧ Xw μ.E x = 1 := by
  unfold ordBp; rw [Finset.mem_filter, Finset.mem_Icc]

omit hμ hW hca hph in
theorem mem_ordBm {x : ℤ} : x ∈ ordBm μ ↔ ((μ.width : ℤ) < x ∧ x < μ.period) ∧ Xw μ.E x = 1 := by
  unfold ordBm; rw [Finset.mem_filter, Finset.mem_Ioo]

omit hμ hW hca hph in
theorem mem_ordCp {x : ℤ} :
    x ∈ ordCp μ t ↔ (0 ≤ x ∧ x ≤ μ.width) ∧ Yw μ.E x = 1 ∧ x ≠ t := by
  unfold ordCp; rw [Finset.mem_filter, Finset.mem_Icc]

omit hμ hW hca hph in
theorem mem_ordCm {x : ℤ} : x ∈ ordCm μ ↔ ((μ.width : ℤ) < x ∧ x < μ.period) ∧ Yw μ.E x = 1 := by
  unfold ordCm; rw [Finset.mem_filter, Finset.mem_Ioo]

theorem tcRow_range (k : ℤ) : (∃ x, tcRow μ s x = k) ↔ k ∈ betaX (twoCopy μ) := by
  rw [mem_betaX_twoCopy hμ hW hca hph]
  constructor
  · rintro ⟨(((((i | i) | (i | i)) | i)) | u), rfl⟩
    · exact Or.inl (decList_mem _ rfl i)
    · exact Or.inr (Or.inl (decList_mem _ rfl i))
    · refine Or.inr (Or.inr (Or.inl ?_))
      change μ.period + _ - μ.period ∈ _
      rw [add_sub_cancel_left]; exact decList_mem _ rfl i
    · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
      change μ.period + _ - μ.period ∈ _
      rw [add_sub_cancel_left]; exact decList_mem _ rfl i
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
      change 2 * μ.period + _ - 2 * μ.period ∈ _
      rw [add_sub_cancel_left]; exact decList_mem _ rfl i
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · rintro (h | h | h | h | h | h)
    · obtain ⟨i, hi⟩ := exists_decList _ rfl h
      exact ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl i))), hi⟩
    · obtain ⟨i, hi⟩ := exists_decList _ rfl h
      exact ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inr i))), hi⟩
    · obtain ⟨i, hi⟩ := exists_decList _ rfl h
      refine ⟨Sum.inl (Sum.inl (Sum.inr (Sum.inl i))), ?_⟩
      change μ.period + _ = k
      omega
    · obtain ⟨i, hi⟩ := exists_decList _ rfl h
      refine ⟨Sum.inl (Sum.inl (Sum.inr (Sum.inr i))), ?_⟩
      change μ.period + _ = k
      omega
    · obtain ⟨i, hi⟩ := exists_decList _ rfl h
      refine ⟨Sum.inl (Sum.inr i), ?_⟩
      change 2 * μ.period + _ = k
      omega
    · exact ⟨Sum.inr (), h.symm⟩

theorem tcCol_range (k : ℤ) : (∃ x, tcCol μ t x = k) ↔ k ∈ betaY (twoCopy μ) := by
  have hCp := card_ordCp hμ hW hca hph
  have hCm := card_ordCm hμ hW hca hph
  rw [mem_betaY_twoCopy hμ hW hca hph]
  constructor
  · rintro ⟨(((((i | i) | (i | i)) | i)) | u), rfl⟩
    · exact Or.inl (decList_mem _ hCp i)
    · exact Or.inr (Or.inl (decList_mem _ hCm i))
    · refine Or.inr (Or.inr (Or.inl ?_))
      change μ.period + _ - μ.period ∈ _
      rw [add_sub_cancel_left]; exact decList_mem _ hCp i
    · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
      change μ.period + _ - μ.period ∈ _
      rw [add_sub_cancel_left]; exact decList_mem _ hCm i
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
      change 2 * μ.period + _ - 2 * μ.period ∈ _
      rw [add_sub_cancel_left]; exact decList_mem _ hCp i
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · rintro (h | h | h | h | h | h)
    · obtain ⟨i, hi⟩ := exists_decList _ hCp h
      exact ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl i))), hi⟩
    · obtain ⟨i, hi⟩ := exists_decList _ hCm h
      exact ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inr i))), hi⟩
    · obtain ⟨i, hi⟩ := exists_decList _ hCp h
      refine ⟨Sum.inl (Sum.inl (Sum.inr (Sum.inl i))), ?_⟩
      change μ.period + _ = k
      omega
    · obtain ⟨i, hi⟩ := exists_decList _ hCm h
      refine ⟨Sum.inl (Sum.inl (Sum.inr (Sum.inr i))), ?_⟩
      change μ.period + _ = k
      omega
    · obtain ⟨i, hi⟩ := exists_decList _ hCp h
      refine ⟨Sum.inl (Sum.inr i), ?_⟩
      change 2 * μ.period + _ = k
      omega
    · exact ⟨Sum.inr (), h.symm⟩

/-- The ranges of the four lists. -/
theorem ordLists_bounds :
    (∀ i, 1 ≤ decList (ordBp μ) (ordBp μ).card i ∧ decList (ordBp μ) (ordBp μ).card i ≤ μ.width ∧
      decList (ordBp μ) (ordBp μ).card i ≠ s) ∧
    (∀ i, (μ.width : ℤ) < decList (ordBm μ) (ordBm μ).card i ∧
      decList (ordBm μ) (ordBm μ).card i < μ.period) ∧
    (∀ i, 0 ≤ decList (ordCp μ t) (ordBp μ).card i ∧
      decList (ordCp μ t) (ordBp μ).card i ≤ μ.width ∧ decList (ordCp μ t) (ordBp μ).card i ≠ t) ∧
    (∀ i, (μ.width : ℤ) < decList (ordCm μ) (ordBm μ).card i ∧
      decList (ordCm μ) (ordBm μ).card i < μ.period) := by
  have hCp := card_ordCp hμ hW hca hph
  have hCm := card_ordCm hμ hW hca hph
  obtain ⟨-, -, -, -, -, -, -, -, -, hXs, -⟩ := ordWords hμ hW hca hph
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · have := decList_mem _ rfl i
    rw [mem_ordBp] at this
    exact ⟨this.1.1, this.1.2, fun he => by rw [he, hXs] at this; omega⟩
  · have := decList_mem _ rfl i
    rw [mem_ordBm] at this
    exact this.1
  · have := decList_mem _ hCp i
    rw [mem_ordCp] at this
    exact ⟨this.1.1, this.1.2, this.2.2⟩
  · have := decList_mem _ hCm i
    rw [mem_ordCm] at this
    exact this.1

theorem tcRow_injective : Function.Injective (tcRow μ s) := by
  obtain ⟨hp, hm, -, -⟩ := ordLists_bounds hμ hW hca hph
  obtain ⟨hs1, hsv, -, -, -, hvr, -⟩ := ordWords hμ hW hca hph
  have ip := (decList_strictAnti (ordBp μ) rfl).injective
  have im := (decList_strictAnti (ordBm μ) rfl).injective
  have ip' : Function.Injective fun i => μ.period + decList (ordBp μ) (ordBp μ).card i :=
    fun i j h => ip (by simpa using h)
  have im' : Function.Injective fun i => μ.period + decList (ordBm μ) (ordBm μ).card i :=
    fun i j h => im (by simpa using h)
  have ip'' : Function.Injective fun i => 2 * μ.period + decList (ordBp μ) (ordBp μ).card i :=
    fun i j h => ip (by simpa using h)
  unfold tcRow
  refine Function.Injective.sumElim (Function.Injective.sumElim (Function.Injective.sumElim
    (Function.Injective.sumElim ip im fun a b => ?_) (Function.Injective.sumElim ip' im'
      fun a b => ?_) fun a b => ?_) ip'' fun a b => ?_) (fun _ _ _ => rfl) fun a b => ?_
  · have := hp a; have := hm b; omega
  · have := hp a; have := hm b; omega
  · rcases a with a | a <;> rcases b with b | b <;>
      simp only [Sum.elim_inl, Sum.elim_inr]
    · have := hp a; have := hp b; omega
    · have := hp a; have := hm b; omega
    · have := hm a; have := hp b; omega
    · have := hm a; have := hm b; omega
  · rcases a with (a | a) | (a | a) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · have := hp a; have := hp b; omega
    · have := hm a; have := hp b; omega
    · have := hp a; have := hp b; omega
    · have := hm a; have := hp b; omega
  · rcases a with ((a | a) | (a | a)) | a <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · have := hp a; omega
    · have := hm a; omega
    · have := hp a; omega
    · have := hm a; omega
    · have := hp a; omega

theorem tcCol_injective : Function.Injective (tcCol μ t) := by
  have hCp := card_ordCp hμ hW hca hph
  have hCm := card_ordCm hμ hW hca hph
  obtain ⟨-, -, hp, hm⟩ := ordLists_bounds hμ hW hca hph
  obtain ⟨-, -, ht0, htv, -, hvr, -⟩ := ordWords hμ hW hca hph
  have ip := (decList_strictAnti (ordCp μ t) hCp).injective
  have im := (decList_strictAnti (ordCm μ) hCm).injective
  have ip' : Function.Injective fun i => μ.period + decList (ordCp μ t) (ordBp μ).card i :=
    fun i j h => ip (by simpa using h)
  have im' : Function.Injective fun i => μ.period + decList (ordCm μ) (ordBm μ).card i :=
    fun i j h => im (by simpa using h)
  have ip'' : Function.Injective fun i => 2 * μ.period + decList (ordCp μ t) (ordBp μ).card i :=
    fun i j h => ip (by simpa using h)
  unfold tcCol
  refine Function.Injective.sumElim (Function.Injective.sumElim (Function.Injective.sumElim
    (Function.Injective.sumElim ip im fun a b => ?_) (Function.Injective.sumElim ip' im'
      fun a b => ?_) fun a b => ?_) ip'' fun a b => ?_) (fun _ _ _ => rfl) fun a b => ?_
  · have := hp a; have := hm b; omega
  · have := hp a; have := hm b; omega
  · rcases a with a | a <;> rcases b with b | b <;>
      simp only [Sum.elim_inl, Sum.elim_inr]
    · have := hp a; have := hp b; omega
    · have := hp a; have := hm b; omega
    · have := hm a; have := hp b; omega
    · have := hm a; have := hm b; omega
  · rcases a with (a | a) | (a | a) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · have := hp a; have := hp b; omega
    · have := hm a; have := hp b; omega
    · have := hp a; have := hp b; omega
    · have := hm a; have := hp b; omega
  · rcases a with ((a | a) | (a | a)) | a <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · have := hp a; omega
    · have := hm a; omega
    · have := hp a; omega
    · have := hm a; omega
    · have := hp a; omega

end Values

/-! ### The full matrix of `Z` in block order, and its coframes -/

section Assembly

open Endpoints

variable (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) (hph : μ.IsPhases s t)
include hμ hW hca hph

/-- The mark block `JT(B₊, C₊)` and the private block `JT(B₋, C₋)` are invertible. -/
theorem ordBlocks_isUnit :
    IsUnit (valA fracLetters (tcRow μ s) (tcCol μ t)).det ∧
      IsUnit (valB fracLetters (tcRow μ s) (tcCol μ t)).det ∧
      IsUnit (valK₀ fracLetters (tcRow μ s) (tcCol μ t)).det := by
  have hCp := card_ordCp hμ hW hca hph
  have hCm := card_ordCm hμ hW hca hph
  have iA := decEnum_le_of_count rfl hCp (count_ordCp_le hμ hW hca hph)
  have iB := decEnum_le_of_count rfl hCm (count_ordCm_le hμ hW hca hph)
  have hA : (valA fracLetters (tcRow μ s) (tcCol μ t)) = Matrix.of fun i j =>
      letterOf fracLetters (decList (ordBp μ) _ i - decList (ordCp μ t) _ j) := rfl
  have hB : (valB fracLetters (tcRow μ s) (tcCol μ t)) = Matrix.of fun i j =>
      letterOf fracLetters (decList (ordBm μ) _ i - decList (ordCm μ) _ j) := rfl
  have hK : (valK₀ fracLetters (tcRow μ s) (tcCol μ t)) = Matrix.of fun i j =>
      letterOf fracLetters (decList (ordBp μ) _ i - decList (ordCp μ t) _ j) := by
    ext i j
    simp only [valK₀, tcRow, tcCol, finalIdx, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    congr 1; ring
  have dA : (Matrix.of fun i j : Fin (ordBp μ).card =>
      letterOf fracLetters (decList (ordBp μ) _ i - decList (ordCp μ t) _ j)).det ≠ 0 := by
    refine det_letterMatrix_ne_zero (decList_strictAnti _ rfl) (decList_strictAnti _ hCp)
      fun i => ?_
    rw [decList_eq _ rfl, decList_eq _ hCp]; exact iA i
  have dB : (Matrix.of fun i j : Fin (ordBm μ).card =>
      letterOf fracLetters (decList (ordBm μ) _ i - decList (ordCm μ) _ j)).det ≠ 0 := by
    refine det_letterMatrix_ne_zero (decList_strictAnti _ rfl) (decList_strictAnti _ hCm)
      fun i => ?_
    rw [decList_eq _ rfl, decList_eq _ hCm]; exact iB i
  rw [hA, hB, hK]
  exact ⟨isUnit_iff_ne_zero.mpr dA, isUnit_iff_ne_zero.mpr dB, isUnit_iff_ne_zero.mpr dA⟩

/-- **`ph:ordinary-two-copy`, the actual coframes of `Z`.**  Let `P` be the profile of
`Z = Row₂ ∘_μ J` and `D` its beta diagram.  Its rows and columns, sorted into two-copy order by
`er`, `ec`, carry the values `tcRow`, `tcCol`, and the full Jacobi–Trudi matrix of `Z` over the
fraction field of `Λ` is the bordered two-copy matrix with `D₀ = [[JT(B₊, C₊), 0], [X, JT(B₋, C₋)]]`
and invertible diagonal pieces.  The zero column `o` is the returned port (`t = 0`) or an
initial mark column, the top row `τ` the returned port (`s = v`) or a final mark row; the
normalizers `(v₀)_o`, `(w₀)_τ` are nonzero; on the first two periods the right coframe of `Z` is
`(v₀)_x / (v₀)_o`; and at every row of `Z` off the initial mark rows the left coframe is
`(w₀)_y / (w₀)_τ`.  Both compensators are retained and vanish at these entries. -/
theorem ordinary_twoCopy_coframes :
    ∃ (er ec : OrdIdx μ ≃ Fin ((cellProfile (twoCopy μ)).1 + 1)),
      (∀ x, (cellProfile (twoCopy μ)).2.xi (er x) = tcRow μ s x) ∧
      (∀ x, (cellProfile (twoCopy μ)).2.zeta (ec x) = tcCol μ t x) ∧
      (fullMatrixOf fracLetters (betaDiagramOf (cellProfile (twoCopy μ)).2)).submatrix er ec =
        bordered (twoCopyBlocks (fromBlocks (valA fracLetters (tcRow μ s) (tcCol μ t)) 0
            (valX fracLetters (tcRow μ s) (tcCol μ t)) (valB fracLetters (tcRow μ s) (tcCol μ t)))
          (valD₁ fracLetters (tcRow μ s) (tcCol μ t)) (valE₂ fracLetters (tcRow μ s) (tcCol μ t))
          (valE₁ fracLetters (tcRow μ s) (tcCol μ t)) (valK₀ fracLetters (tcRow μ s) (tcCol μ t)))
          (valb fracLetters (tcRow μ s) (tcCol μ t)) (valc fracLetters (tcRow μ s) (tcCol μ t))
          (vald fracLetters (tcRow μ s) (tcCol μ t)) ∧
      IsUnit (valA fracLetters (tcRow μ s) (tcCol μ t)).det ∧
      IsUnit (valB fracLetters (tcRow μ s) (tcCol μ t)).det ∧
      IsUnit (valK₀ fracLetters (tcRow μ s) (tcCol μ t)).det ∧
      ∃ o τ : OrdIdx μ, tcCol μ t o = 0 ∧ tcRow μ s τ = 2 * μ.period + μ.width ∧
        (o = portIdx ∨ ∃ a, o = firstIdx (Sum.inl a)) ∧ (τ = portIdx ∨ ∃ e, τ = finalIdx e) ∧
        borderRight (twoCopyBlocks (fromBlocks (valA fracLetters (tcRow μ s) (tcCol μ t)) 0
            (valX fracLetters (tcRow μ s) (tcCol μ t)) (valB fracLetters (tcRow μ s) (tcCol μ t)))
          (valD₁ fracLetters (tcRow μ s) (tcCol μ t)) (valE₂ fracLetters (tcRow μ s) (tcCol μ t))
          (valE₁ fracLetters (tcRow μ s) (tcCol μ t)) (valK₀ fracLetters (tcRow μ s) (tcCol μ t)))
          (valb fracLetters (tcRow μ s) (tcCol μ t)) o ≠ 0 ∧
        borderLeft (twoCopyBlocks (fromBlocks (valA fracLetters (tcRow μ s) (tcCol μ t)) 0
            (valX fracLetters (tcRow μ s) (tcCol μ t)) (valB fracLetters (tcRow μ s) (tcCol μ t)))
          (valD₁ fracLetters (tcRow μ s) (tcCol μ t)) (valE₂ fracLetters (tcRow μ s) (tcCol μ t))
          (valE₁ fracLetters (tcRow μ s) (tcCol μ t)) (valK₀ fracLetters (tcRow μ s) (tcCol μ t)))
          (valc fracLetters (tcRow μ s) (tcCol μ t)) τ ≠ 0 ∧
        (∀ (j : Fin (cellProfile (twoCopy μ)).1) x, ec (Sum.inl (Sum.inl x)) = j.castSucc →
          coframeVecOf fracLetters (betaDiagramOf (cellProfile (twoCopy μ)).2) j =
            borderRight (twoCopyBlocks (fromBlocks (valA fracLetters (tcRow μ s) (tcCol μ t)) 0
                (valX fracLetters (tcRow μ s) (tcCol μ t))
                (valB fracLetters (tcRow μ s) (tcCol μ t)))
              (valD₁ fracLetters (tcRow μ s) (tcCol μ t))
              (valE₂ fracLetters (tcRow μ s) (tcCol μ t))
              (valE₁ fracLetters (tcRow μ s) (tcCol μ t))
              (valK₀ fracLetters (tcRow μ s) (tcCol μ t)))
              (valb fracLetters (tcRow μ s) (tcCol μ t)) (Sum.inl (Sum.inl x)) /
            borderRight (twoCopyBlocks (fromBlocks (valA fracLetters (tcRow μ s) (tcCol μ t)) 0
                (valX fracLetters (tcRow μ s) (tcCol μ t))
                (valB fracLetters (tcRow μ s) (tcCol μ t)))
              (valD₁ fracLetters (tcRow μ s) (tcCol μ t))
              (valE₂ fracLetters (tcRow μ s) (tcCol μ t))
              (valE₁ fracLetters (tcRow μ s) (tcCol μ t))
              (valK₀ fracLetters (tcRow μ s) (tcCol μ t)))
              (valb fracLetters (tcRow μ s) (tcCol μ t)) o) ∧
        ∀ (i : Fin (cellProfile (twoCopy μ)).1) (y : OrdIdx μ), er y = i.succ →
          (∀ a, y ≠ firstIdx (Sum.inl a)) →
          leftVecOf fracLetters (betaDiagramOf (cellProfile (twoCopy μ)).2) i =
            borderLeft (twoCopyBlocks (fromBlocks (valA fracLetters (tcRow μ s) (tcCol μ t)) 0
                (valX fracLetters (tcRow μ s) (tcCol μ t))
                (valB fracLetters (tcRow μ s) (tcCol μ t)))
              (valD₁ fracLetters (tcRow μ s) (tcCol μ t))
              (valE₂ fracLetters (tcRow μ s) (tcCol μ t))
              (valE₁ fracLetters (tcRow μ s) (tcCol μ t))
              (valK₀ fracLetters (tcRow μ s) (tcCol μ t)))
              (valc fracLetters (tcRow μ s) (tcCol μ t)) y /
            borderLeft (twoCopyBlocks (fromBlocks (valA fracLetters (tcRow μ s) (tcCol μ t)) 0
                (valX fracLetters (tcRow μ s) (tcCol μ t))
                (valB fracLetters (tcRow μ s) (tcCol μ t)))
              (valD₁ fracLetters (tcRow μ s) (tcCol μ t))
              (valE₂ fracLetters (tcRow μ s) (tcCol μ t))
              (valE₁ fracLetters (tcRow μ s) (tcCol μ t))
              (valK₀ fracLetters (tcRow μ s) (tcCol μ t)))
              (valc fracLetters (tcRow μ s) (tcCol μ t)) τ := by
  set P := (cellProfile (twoCopy μ)).2 with hPdef
  set D := betaDiagramOf P with hDdef
  set ρ := tcRow μ s
  set κ := tcCol μ t
  have hZ := isConnectedSkew_twoCopy hμ
  have hNZ := span_twoCopy hμ
  have hN : (span (twoCopy μ) : ℤ) = P.xi 0 := span_eq_xi_zero hZ
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, -, -, -, -, -, -, -, hYt, -⟩ := ordWords hμ hW hca hph
  obtain ⟨hp, hm, hcp, hcm⟩ := ordLists_bounds hμ hW hca hph
  have hCp := card_ordCp hμ hW hca hph
  -- the reindexings
  obtain ⟨er, her⟩ := exists_equiv_of_values ρ P.xi (tcRow_injective hμ hW hca hph)
    P.xi_strictAnti.injective fun v => by
      rw [tcRow_range hμ hW hca hph, Endpoints.mem_betaX_iff]
  obtain ⟨ec, hec⟩ := exists_equiv_of_values κ P.zeta (tcCol_injective hμ hW hca hph)
    P.zeta_strictAnti.injective fun v => by
      rw [tcCol_range hμ hW hca hph, Endpoints.mem_betaY_iff]
  have hsub : (fullMatrixOf fracLetters D).submatrix er ec = valMatrix fracLetters ρ κ := by
    ext x y
    simp only [Matrix.submatrix_apply, fullMatrixOf, valMatrix, Matrix.of_apply, hDdef,
      betaDiagramOf, her, hec]
  have h0 : ∀ i j, ρ (firstIdx (Sum.inl i)) < κ (firstIdx (Sum.inr j)) := fun i j => by
    have := (hp i).2.1; have := (hcm j).1
    simp only [ρ, κ, tcRow, tcCol, firstIdx, Sum.elim_inl, Sum.elim_inr]; omega
  have hbord := valMatrix_eq_bordered fracLetters ρ κ μ.period
    (fun i => by rcases i with i | i <;> rfl) (fun i => by rcases i with i | i <;> rfl)
    (fun i j => by
      rcases i with i | i <;> rcases j with j | j <;>
        simp only [ρ, κ, tcRow, tcCol, firstIdx, secondIdx, Sum.elim_inl, Sum.elim_inr]
      · have := (hp i).2.1; have := (hcp j).1; omega
      · have := (hp i).2.1; have := (hcm j).1; omega
      · have := (hm i).2; have := (hcp j).1; omega
      · have := (hm i).2; have := (hcm j).1; omega)
    (fun x e => by
      have := (hcp e).1
      rcases x with (x | x) | (x | x) <;>
        simp only [ρ, κ, tcRow, tcCol, finalIdx, Sum.elim_inl, Sum.elim_inr]
      · have := (hp x).2.1; omega
      · have := (hm x).2; omega
      · have := (hp x).2.1; omega
      · have := (hm x).2; omega)
  rw [valD₀_eq_fromBlocks fracLetters ρ κ h0] at hbord
  rw [hbord] at hsub
  obtain ⟨uA, uB, uK⟩ := ordBlocks_isUnit hμ hW hca hph
  have u₀ : IsUnit (fromBlocks (valA fracLetters ρ κ) 0 (valX fracLetters ρ κ)
      (valB fracLetters ρ κ)).det := by
    rw [det_fromBlocks_zero₁₂]; exact uA.mul uB
  have hF : IsUnit (fullMatrixOf fracLetters D).det := by
    refine isUnit_iff_ne_zero.mpr ?_
    change schurOf fracLetters D ≠ 0
    rw [schurOf_frac]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (schurOf_lambda_ne_zero D)
  have hT := properDet_frac_isUnit (betaDiagramOf_connected P)
  -- the zero column and the top row
  obtain ⟨o, ho0, ho'⟩ :
      ∃ o : OrdIdx μ, κ o = 0 ∧ (o = portIdx ∨ ∃ a, o = firstIdx (Sum.inl a)) := by
    rcases eq_or_lt_of_le ht0 with h | h
    · exact ⟨portIdx, by simp only [κ, tcCol, Sum.elim_inr]; omega, Or.inl rfl⟩
    · have hmem : (0 : ℤ) ∈ ordCp μ t := by
        rw [mem_ordCp]; exact ⟨⟨le_rfl, by omega⟩, Yw_zero _, by omega⟩
      obtain ⟨a, ha⟩ := exists_decList _ hCp hmem
      exact ⟨firstIdx (Sum.inl a), ha, Or.inr ⟨a, rfl⟩⟩
  obtain ⟨τ, hτN, hτ'⟩ : ∃ τ : OrdIdx μ, ρ τ = 2 * μ.period + μ.width ∧
      (τ = portIdx ∨ ∃ e, τ = finalIdx e) := by
    rcases eq_or_lt_of_le hsv with h | h
    · exact ⟨portIdx, by simp only [ρ, tcRow, Sum.elim_inr]; omega, Or.inl rfl⟩
    · have hmem : (μ.width : ℤ) ∈ ordBp μ := by
        rw [mem_ordBp, ordXw_width hμ hW hca hph, ite_eq_left h]
        exact ⟨⟨hv1, le_rfl⟩, rfl⟩
      obtain ⟨e, he⟩ := exists_decList _ rfl hmem
      exact ⟨finalIdx e, by simp only [ρ, tcRow, finalIdx, Sum.elim_inl, Sum.elim_inr]; omega,
        Or.inr ⟨e, rfl⟩⟩
  have hoL : ec o = Fin.last _ := P.zeta_strictAnti.injective (by rw [hec, ho0, P.zeta_last])
  have hτ0 : er τ = 0 := P.xi_strictAnti.injective (by rw [her, hτN, ← hN, hNZ])
  obtain ⟨hvo, hwτ, hR, hL⟩ := coframe_twoCopy_records fracLetters D hF hT _ _ _ _ _ u₀ uK _ _ _
    er ec hsub o τ hoL hτ0 (by
      rcases ho' with h | ⟨a, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨Sum.inl a, h⟩) (by
      rcases hτ' with h | ⟨e, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨e, h⟩)
  refine ⟨er, ec, her, hec, hsub, uA, uB, uK, o, τ, ho0, hτN, ho', hτ', hvo, hwτ, hR,
    fun i y hy hy' => hL i y hy ?_⟩
  rcases ho' with rfl | ⟨a, rfl⟩
  · exact borderInv_inr _ _ _
  · exact borderInv_twoCopy_mark _ _ _ _ _ _ _ uA uB uK a y hy'

end Assembly

end SkewRibbonRecognition
