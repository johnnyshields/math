-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/MixedSourceListing.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/MixedSourceListing.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/MixedSourceListing.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.MixedKeyedCurrent
import SkewRibbonRecognition.Comparison.LandingMixed4Lists
import SkewRibbonRecognition.Boundary.MixedEmptyProofsElimCols
import SkewRibbonRecognition.Cofaces.LandingCurrent

/-!
# The listings of an actual mixed source

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:source-chart` and
`ph:mixed-baseline-det` (mixed case): the rows of the actual source `E = V₀ ∘_μ J` of a mixed
finer are the rows `j r + B₀ b` of the square baseline, `(j, b)` over `FixIdx M v B₀`, and its
columns are the baseline columns `j r + C₀ b` off the positions `(x_i, σ)` (`C₀ σ = s`, `x_i` a
row flag of `V₀`) together with the coarse columns `y_l r + t`.

* `MixedRest`: the baseline positions that are not replaced.
* `mixedFlagEquiv`: `Fin (n + 1) ⊕ MixedRest ≃ FixIdx M v B₀`, with `inl i ↦ (x_i, σ)`.
* `mixed_source_listing`: the injectivity of the columns and the listings `eR`, `eC` of the rows
  and columns of `E` by `Fin (n + 1) ⊕ MixedRest`, in the form consumed by
  `mixed_keyed_field_current_clip`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints

section Rest

variable {k' n : ℕ}

/-- The baseline positions other than the replaced ones `(x_i, σ)`. -/
abbrev MixedRest (M v : ℕ) (B₀ : Fin k' → ℕ) (xN : Fin (n + 1) → ℕ) (σ : Fin k') :=
  {q : FixIdx M v B₀ // ¬ ∃ i, q.1.1.val = xN i ∧ q.1.2 = σ}

noncomputable instance (M v : ℕ) (B₀ : Fin k' → ℕ) (xN : Fin (n + 1) → ℕ) (σ : Fin k') :
    Fintype (MixedRest M v B₀ xN σ) := by classical exact Subtype.fintype _

noncomputable instance (M v : ℕ) (B₀ : Fin k' → ℕ) (xN : Fin (n + 1) → ℕ) (σ : Fin k') :
    DecidableEq (MixedRest M v B₀ xN σ) := Classical.decEq _

/-- **The flag equivalence.**  The baseline positions are the replaced positions `(x_i, σ)` and the
rest. -/
theorem exists_mixedFlagEquiv (M v : ℕ) (B₀ : Fin k' → ℕ) (xN : Fin (n + 1) → ℕ)
    (hxinj : Function.Injective xN) (hxM : ∀ i, xN i ≤ M) (σ : Fin k') (hσ : B₀ σ ≤ v) :
    ∃ e : Fin (n + 1) ⊕ MixedRest M v B₀ xN σ ≃ FixIdx M v B₀,
      (∀ i, (e (Sum.inl i)).1.1.val = xN i ∧ (e (Sum.inl i)).1.2 = σ) ∧
        ∀ q, e (Sum.inr q) = q.1 := by
  classical
  let π : Fin (n + 1) → FixIdx M v B₀ := fun i =>
    ⟨(⟨xN i, Nat.lt_succ_of_le (hxM i)⟩, σ), Or.inr hσ⟩
  let p : FixIdx M v B₀ → Prop := fun q => ∃ i, q.1.1.val = xN i ∧ q.1.2 = σ
  have hπp : ∀ i, p (π i) := fun i => ⟨i, rfl, rfl⟩
  let eA : Fin (n + 1) ≃ {q // p q} := Equiv.ofBijective (fun i => ⟨π i, hπp i⟩) ⟨fun a b h => by
      have := congrArg (fun x : {q // p q} => x.1.1.1.val) h
      exact hxinj this, fun ⟨q, i, h1, h2⟩ => ⟨i, Subtype.ext (Subtype.ext (Prod.ext
        (Fin.ext h1.symm) h2.symm))⟩⟩
  refine ⟨(eA.sumCongr (Equiv.refl _)).trans (Equiv.sumCompl p), fun i => ?_, fun q => ?_⟩
  · simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
    exact ⟨rfl, rfl⟩
  · simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply,
      Equiv.sumCompl_apply_inr]

end Rest


section Listing

variable {L : LandingData}

/-- **The listings of an actual mixed source.**  The rows of `E = V₀ ∘_μ J` are listed by the
baseline rows `j r + B₀ b`, and its columns by the coarse columns `y_l r + t` and the baseline
columns `j r + C₀ b` off the replaced positions `(x_i, σ)`, `C₀ σ = s`. -/
theorem mixed_source_listing (hc : L.μ.case = .d) {s t : ℕ}
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) {r v : ℕ} (hr : (r : ℤ) = L.μ.period)
    (hv : (v : ℤ) = L.μ.width) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (σ : Fin k') (hσ : C₀ σ = s)
    (hBinj : Function.Injective B₀) (hCinj : Function.Injective C₀)
    (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ b, (B₀ b : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (t : ℤ) ↔ ∃ c, (C₀ c : ℤ) = y)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) {V₀ : Diagram} (hV₀ : IsConnectedSkew V₀)
    (hM : span V₀ = L.M) :
    Function.Injective (colVal (fun l => natZeta (cellProfile V₀).2 l * r + t)
      (fun q : FixIdx L.M v B₀ => q.1.1.val * r + C₀ q.1.2)) ∧
    ∃ e : Fin ((cellProfile V₀).1 + 1) ⊕
        MixedRest L.M v B₀ (natXi (cellProfile V₀).2) σ ≃ FixIdx L.M v B₀,
      (∀ i, (e (Sum.inl i)).1.1.val = natXi (cellProfile V₀).2 i ∧ (e (Sum.inl i)).1.2 = σ) ∧
      ∃ eR eC : Fin ((cellProfile (L.μ.compose V₀)).1 + 1) ≃
          Fin ((cellProfile V₀).1 + 1) ⊕ MixedRest L.M v B₀ (natXi (cellProfile V₀).2) σ,
        (∀ i, (((e (eR i)).1.1.val * r + B₀ (e (eR i)).1.2 : ℕ) : ℤ)
          = (cellProfile (L.μ.compose V₀)).2.xi i) ∧
        (∀ j, ((Sum.elim (fun l => natZeta (cellProfile V₀).2 l * r + t)
          (fun q : MixedRest L.M v B₀ (natXi (cellProfile V₀).2) σ =>
            (e (Sum.inr q)).1.1.val * r + C₀ (e (Sum.inr q)).1.2) (eC j) : ℕ) : ℤ)
          = (cellProfile (L.μ.compose V₀)).2.zeta j) := by
  classical
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  have hnar := L.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hE : IsConnectedSkew L.μ.E := L.legal.1.1
  obtain ⟨hr1, hspJ⟩ := period_span L.legal
  have hsr : s < r := by omega
  have htr : t < r := by omega
  have hvr : v < r := by omega
  set P := (cellProfile V₀).2 with hPdef
  set PF := (cellProfile (L.μ.compose V₀)).2 with hPFdef
  have hBr : ∀ b, 1 ≤ B₀ b ∧ B₀ b < r := by
    intro b
    have h := (hρ _).mpr ⟨b, rfl⟩
    simp only [nativeRows, Finset.mem_filter] at h
    have h2 := (mem_betaX_iff_Xw hE _).mp h.1
    exact ⟨by omega, by omega⟩
  have hCr : ∀ c, C₀ c ≠ t ∧ C₀ c < r := by
    intro c
    have h := (hκ _).mpr ⟨c, rfl⟩
    simp only [nativeCols, Finset.mem_erase, Finset.mem_filter] at h
    exact ⟨fun h' => h.1 (by exact_mod_cast h'), by omega⟩
  have hmarkX : ∀ x : ℤ, (x ∈ markRows L.μ ∨ x ∈ privRows L.μ) ↔ x ∈ nativeRows L.μ := by
    intro x
    simp only [markRows, privRows, nativeRows, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo,
      mem_betaX_iff_Xw hE]
    constructor
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · have : x ≠ 0 := by rintro rfl; rw [Xw_zero] at h3; omega
        exact ⟨⟨by omega, by omega, h3⟩, by omega⟩
      · exact ⟨⟨by omega, by omega, h3⟩, h2⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      by_cases hxv : x ≤ v
      · exact Or.inl ⟨⟨by omega, by omega⟩, h3⟩
      · exact Or.inr ⟨⟨by omega, h4⟩, h3⟩
  have hmarkY : ∀ y : ℤ, (y ∈ markCols L.μ t ∨ y ∈ privCols L.μ) ↔ y ∈ nativeCols L.μ t := by
    intro y
    simp only [markCols, privCols, nativeCols, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_Icc, Finset.mem_Ioo, mem_betaY_iff_Yw hE]
    constructor
    · rintro (⟨hne, ⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨hne, ⟨by omega, by omega, h3⟩, by omega⟩
      · exact ⟨by omega, ⟨by omega, by omega, h3⟩, h2⟩
    · rintro ⟨hne, ⟨h1, h2, h3⟩, h4⟩
      by_cases hyv : y ≤ v
      · exact Or.inl ⟨hne, ⟨h1, by omega⟩, h3⟩
      · exact Or.inr ⟨⟨by omega, h4⟩, h3⟩
  have hsB : B₀ σ ≤ v := (hlo σ).mpr (by omega)
  have hrows : ∀ k : ℤ, k ∈ betaX (L.μ.compose V₀) ↔
      ∃ q : FixIdx L.M v B₀, ((q.1.1.val * r + B₀ q.1.2 : ℕ) : ℤ) = k := by
    intro k
    rw [mixed_rows_iff L.legal hc hph hV₀ k, hM]
    constructor
    · rintro (⟨j, hj, x, hx, rfl⟩ | ⟨j, hj, x, hx, rfl⟩)
      · obtain ⟨b, hb⟩ := (hρ x).mp ((hmarkX x).mp (Or.inl hx))
        have hxv : x ≤ v := by
          simp only [markRows, Finset.mem_filter, Finset.mem_Icc] at hx; omega
        refine ⟨⟨(⟨j, by omega⟩, b), Or.inr (by show B₀ b ≤ v; omega)⟩, ?_⟩
        simp only; push_cast; rw [hb, hr]
      · obtain ⟨b, hb⟩ := (hρ x).mp ((hmarkX x).mp (Or.inr hx))
        refine ⟨⟨(⟨j, by omega⟩, b), Or.inl hj⟩, ?_⟩
        simp only; push_cast; rw [hb, hr]
    · rintro ⟨⟨⟨j, b⟩, hq⟩, rfl⟩
      have hbn : (B₀ b : ℤ) ∈ nativeRows L.μ := (hρ _).mpr ⟨b, rfl⟩
      have hj : (j : ℕ) ≤ L.M := by omega
      rcases (hmarkX _).mpr hbn with hm | hp
      · exact Or.inl ⟨j, hj, B₀ b, hm, by push_cast; rw [hr]⟩
      · refine Or.inr ⟨j, ?_, B₀ b, hp, by push_cast; rw [hr]⟩
        rcases hq with h | h
        · exact h
        · exfalso
          simp only [privRows, Finset.mem_filter, Finset.mem_Ioo] at hp
          change B₀ b ≤ v at h
          omega
  have hmem0 : ∀ j : ℕ, j ≤ L.M → (¬ ∃ i, natXi P i = j) → Xw V₀ (j : ℤ) = 0 := by
    intro j hj hn
    rcases Xw_bit hV₀ (by omega : (0 : ℤ) ≤ j) (by rw [hM]; omega) with h | h
    · exact h
    · exfalso
      have hj0 : (j : ℤ) ≠ 0 := fun h0 => by rw [h0, Xw_zero] at h; omega
      have := (mem_betaX_iff_Xw hV₀ (j : ℤ)).mpr ⟨by omega, by rw [hM]; exact_mod_cast hj, h⟩
      obtain ⟨i, hi⟩ := Endpoints.mem_betaX_iff.mp this
      exact hn ⟨i, by have := natXi_eq P i; rw [hi] at this; exact_mod_cast this⟩
  have hcols : ∀ k : ℤ, k ∈ betaY (L.μ.compose V₀) ↔
      (∃ l, ((natZeta P l * r + t : ℕ) : ℤ) = k) ∨
      ∃ q : MixedRest L.M v B₀ (natXi P) σ, ((q.1.1.1.val * r + C₀ q.1.1.2 : ℕ) : ℤ) = k := by
    intro k
    rw [mixed_cols_iff L.legal hc hph hV₀ k, hM]
    constructor
    · rintro (⟨j, hj, y, hy, hys, rfl⟩ | ⟨j, hj, y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨j, hj, hX, rfl⟩)
      · obtain ⟨c, hc'⟩ := (hκ y).mp ((hmarkY y).mp (Or.inl hy))
        have hyv : y ≤ v := by
          simp only [markCols, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hy; omega
        have hcσ : c ≠ σ := fun h => hys (by rw [← hc', h, hσ])
        refine Or.inr ⟨⟨⟨(⟨j, by omega⟩, c), Or.inr ((hlo c).mpr (by omega))⟩, ?_⟩, ?_⟩
        · rintro ⟨i, -, h2⟩
          exact hcσ h2
        · simp only; push_cast; rw [hc', hr]
      · obtain ⟨c, hc'⟩ := (hκ y).mp ((hmarkY y).mp (Or.inr hy))
        refine Or.inr ⟨⟨⟨(⟨j, by omega⟩, c), Or.inl hj⟩, ?_⟩, ?_⟩
        · rintro ⟨i, -, h2⟩
          simp only [privCols, Finset.mem_filter, Finset.mem_Ioo] at hy
          change c = σ at h2
          have : C₀ σ = C₀ c := by rw [h2]
          omega
        · simp only; push_cast; rw [hc', hr]
      · obtain ⟨l, hl⟩ := Endpoints.mem_betaY_iff.mp hy
        exact Or.inl ⟨l, by push_cast; rw [natZeta_eq, hl, hr]⟩
      · refine Or.inr ⟨⟨⟨(⟨j, by omega⟩, σ), Or.inr hsB⟩, ?_⟩, ?_⟩
        · rintro ⟨i, h1, -⟩
          change j = natXi P i at h1
          have h := ((mem_betaX_iff_Xw hV₀ _).mp
            (Endpoints.mem_betaX_iff.mpr ⟨i, rfl⟩ : P.xi i ∈ betaX V₀)).2.2
          rw [← natXi_eq P i, ← h1] at h
          omega
        · simp only; push_cast; rw [hσ, hr]
    · rintro (⟨l, rfl⟩ | ⟨⟨⟨⟨j, b⟩, hq⟩, hnot⟩, rfl⟩)
      · refine Or.inr (Or.inr (Or.inl ⟨natZeta P l, ?_, ?_⟩))
        · exact Endpoints.mem_betaY_iff.mpr ⟨l, (natZeta_eq P l).symm⟩
        · push_cast; rw [hr]
      · have hj : (j : ℕ) ≤ L.M := by omega
        by_cases hbσ : b = σ
        · subst hbσ
          have hX : Xw V₀ (j : ℤ) = 0 := hmem0 j hj fun ⟨i, hi⟩ => hnot ⟨i, hi.symm, rfl⟩
          exact Or.inr (Or.inr (Or.inr ⟨j, hj, hX, by push_cast; rw [hσ, hr]⟩))
        · have hCb : C₀ b ≠ s := fun h => hbσ (hCinj (h.trans hσ.symm))
          have hn : (C₀ b : ℤ) ∈ nativeCols L.μ t := (hκ _).mpr ⟨b, rfl⟩
          by_cases hbv : C₀ b ≤ v
          · rcases (hmarkY _).mpr hn with hm | hp
            · exact Or.inl ⟨j, hj, C₀ b, hm, by exact_mod_cast hCb, by push_cast; rw [hr]⟩
            · exfalso
              simp only [privCols, Finset.mem_filter, Finset.mem_Ioo] at hp
              omega
          · rcases (hmarkY _).mpr hn with hm | hp
            · exfalso
              simp only [markCols, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hm
              omega
            · refine Or.inr (Or.inl ⟨j, ?_, C₀ b, hp, by push_cast; rw [hr]⟩)
              rcases hq with h | h
              · exact h
              · exfalso
                have := (hlo b).mp h
                exact hbv this

  obtain ⟨e, he, heR⟩ := exists_mixedFlagEquiv L.M v B₀ (natXi P) (natXi_injective P)
    (fun i => by have := natXi_le hV₀ i; rwa [hM] at this) σ hsB
  have hrowinj : ∀ q q' : FixIdx L.M v B₀, q.1.1.val * r + B₀ q.1.2 = q'.1.1.val * r + B₀ q'.1.2 →
      q = q' := fun q q' h => by
    obtain ⟨h1, h2⟩ := block_eq (hBr _).2 (hBr _).2 h
    exact Subtype.ext (Prod.ext (Fin.ext h1) (hBinj h2))
  have hcolinj : ∀ q q' : FixIdx L.M v B₀, q.1.1.val * r + C₀ q.1.2 = q'.1.1.val * r + C₀ q'.1.2 →
      q = q' := fun q q' h => by
    obtain ⟨h1, h2⟩ := block_eq (hCr _).2 (hCr _).2 h
    exact Subtype.ext (Prod.ext (Fin.ext h1) (hCinj h2))
  have hinj : Function.Injective (colVal (fun l => natZeta P l * r + t)
      (fun q : FixIdx L.M v B₀ => q.1.1.val * r + C₀ q.1.2)) := by
    rintro (l | q) (l' | q') h <;> simp only [colVal, Sum.elim_inl, Sum.elim_inr] at h
    · rw [natZeta_injective P (block_eq htr htr h).1]
    · exact absurd (block_eq htr (hCr _).2 h).2.symm (hCr q'.1.2).1
    · exact absurd (block_eq (hCr _).2 htr h).2 (hCr q.1.2).1
    · rw [hcolinj q q' h]
  refine ⟨hinj, e, he, ?_⟩
  obtain ⟨eR, hER⟩ := exists_equiv_of_image PF.xi
    (fun a => (e a).1.1.val * r + B₀ (e a).1.2) PF.xi_strictAnti.injective
    (fun a b h => e.injective (hrowinj _ _ h)) fun k => by
      rw [← Endpoints.mem_betaX_iff, hrows k]
      constructor
      · rintro ⟨q, hq⟩
        exact ⟨e.symm q, by simpa using hq⟩
      · rintro ⟨b, hb⟩
        exact ⟨e b, hb⟩
  obtain ⟨eC, hEC⟩ := exists_equiv_of_image PF.zeta
    (Sum.elim (fun l => natZeta P l * r + t)
      (fun q : MixedRest L.M v B₀ (natXi P) σ =>
        (e (Sum.inr q)).1.1.val * r + C₀ (e (Sum.inr q)).1.2))
    PF.zeta_strictAnti.injective
    (by
      rintro (l | q) (l' | q') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
      · rw [natZeta_injective P (block_eq htr htr h).1]
      · exact absurd (block_eq htr (hCr _).2 h).2.symm (hCr _).1
      · exact absurd (block_eq (hCr _).2 htr h).2 (hCr _).1
      · exact e.injective (hcolinj _ _ h)) fun k => by
      rw [← Endpoints.mem_betaY_iff, hcols k]
      constructor
      · rintro (⟨l, hl⟩ | ⟨q, hq⟩)
        · exact ⟨Sum.inl l, hl⟩
        · exact ⟨Sum.inr q, by simpa [heR q] using hq⟩
      · rintro ⟨l | q, hb⟩
        · exact Or.inl ⟨l, hb⟩
        · exact Or.inr ⟨q, by simpa [heR q] using hb⟩
  exact ⟨eR, eC, hER, hEC⟩

end Listing

end SkewRibbonRecognition.Comparison
