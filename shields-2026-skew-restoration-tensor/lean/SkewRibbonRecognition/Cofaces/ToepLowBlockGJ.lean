-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepLowBlockGJ.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepLowBlockGJ.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepLowBlockGJ.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepLowBlockG
import SkewRibbonRecognition.Cofaces.ToepMixedLink
import SkewRibbonRecognition.Cofaces.ToepMixedActive
import SkewRibbonRecognition.Cofaces.MixedNormalizationActual
import SkewRibbonRecognition.Comparison.TwoCopyWords
import SkewRibbonRecognition.Cofaces.OrdinaryNormalizer
import SkewRibbonRecognition.Cofaces.NativeResponse
import SkewRibbonRecognition.Cofaces.CofaceAlgebra

/-!
# The low rows and columns of a profile

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-native`: the proper rows of a
profile that lie at most `v` below its top row are the rows of the diagram at most `v`, and the
proper columns at most `v` are its nonzero columns at most `v`.

* `mem_lowVals_properRows`, `mem_lowVals_properCols`.
* `lo_iff_of_card`: two strictly decreasing lists with equally many entries `≤ v` are paired by
  index.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing Comparison

section Profile

variable {D : Diagram} {n : ℕ} {P : Profile n}

theorem mem_lowVals_properRows (hP : cellProfile D = ⟨n, P⟩) (v : ℤ) (hv : v < P.xi 0) (x : ℤ) :
    x ∈ lowVals (properRows P) v ↔ x ∈ betaX D ∧ x ≤ v := by
  rw [mem_lowVals, mem_betaX_profile hP]
  constructor
  · rintro ⟨b, hb, hbv⟩
    exact ⟨⟨b.succ, hb⟩, by rw [← hb]; exact hbv⟩
  · rintro ⟨⟨i, hi⟩, hxv⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨b, rfl⟩
    · omega
    · exact ⟨b, hi, by show P.xi b.succ ≤ v; rw [hi]; exact hxv⟩

theorem mem_lowVals_properCols (hP : cellProfile D = ⟨n, P⟩) (v : ℤ) (x : ℤ) :
    x ∈ lowVals (properCols P) v ↔ x ∈ betaY D ∧ x ≤ v ∧ x ≠ 0 := by
  rw [mem_lowVals, mem_betaY_profile hP]
  constructor
  · rintro ⟨b, hb, hbv⟩
    refine ⟨⟨b.castSucc, hb⟩, by rw [← hb]; exact hbv, ?_⟩
    rw [← hb]; exact (zeta_castSucc_ne_zero P b)
  · rintro ⟨⟨i, hi⟩, hxv, hx0⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨b, rfl⟩ | rfl
    · exact ⟨b, hi, by show P.zeta b.castSucc ≤ v; rw [hi]; exact hxv⟩
    · rw [Profile.zeta_last] at hi; exact absurd hi.symm hx0

end Profile

theorem lo_iff_of_card {m : ℕ} (R C : Fin m → ℤ) (hR : StrictAnti R) (hC : StrictAnti C) (v : ℤ)
    (hcard : (Finset.univ.filter fun b => R b ≤ v).card =
      (Finset.univ.filter fun b => C b ≤ v).card) (b : Fin m) : R b ≤ v ↔ C b ≤ v := by
  classical
  have key : ∀ (R C : Fin m → ℤ), StrictAnti R → StrictAnti C →
      (Finset.univ.filter fun b => R b ≤ v).card ≤ (Finset.univ.filter fun b => C b ≤ v).card →
      ∀ b, R b ≤ v → C b ≤ v := by
    intro R C hR hC hle b hb
    by_contra hcb
    -- every `c` with `C c ≤ v` is strictly above `b`, and every such index also has `R c ≤ v`
    have hsub : (Finset.univ.filter fun c => C c ≤ v) ⊆
        (Finset.univ.filter fun c => R c ≤ v).erase b := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      have hbc : b < c := by
        by_contra hcb'
        push_neg at hcb'
        have := hC.antitone hcb'
        omega
      refine Finset.mem_erase.mpr ⟨ne_of_gt hbc, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := hR.antitone hbc.le
      omega
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (by simpa using hb)] at h1
    have h2 : 0 < (Finset.univ.filter fun c => R c ≤ v).card :=
      Finset.card_pos.mpr ⟨b, by simpa using hb⟩
    omega
  exact ⟨key R C hR hC hcard.le b, key C R hC hR hcard.ge b⟩

end SkewRibbonRecognition

namespace SkewRibbonRecognition

open Matrix SkewGluing Comparison

section GJZ

variable {ω : MarkedInner} (hl : ω.IsLegal) (hc : ω.case = .d) {s t : ℤ} (hph : ω.HasPhases s t)
include hl hc hph

theorem mixRows_low {x : ℤ} (hx : x ≤ (ω.period : ℤ) - 1) :
    x ∈ mixRows ω ↔ x ∈ nativeRows ω := by
  obtain ⟨hr1, -⟩ := period_span hl
  rw [nativeRows_eq_ord hl]
  unfold mixRows
  simp only [Finset.mem_union, mem_image_add]
  have hb1 : ∀ y, y ∈ ordBp ω ∨ y ∈ ordBm ω → 1 ≤ y := fun y hy => by
    rcases hy with hy | hy
    · exact (mem_ordBp.mp hy).1.1
    · have := (mem_ordBm.mp hy).1.1; omega
  constructor
  · rintro (h | h | h | h)
    · have := hb1 _ (Or.inl h); omega
    · rcases h with h | h
      · have := hb1 _ (Or.inr h); omega
      · have := hb1 _ (Or.inl h); omega
    · exact Or.inr h
    · exact Or.inl h
  · rintro (h | h)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))

theorem mixCols_low {x : ℤ} (hx : x ≤ (ω.period : ℤ) - 1) :
    x ∈ mixCols ω s t ↔ x ∈ ordCm ω ∨ x = s ∨ x ∈ mixCp ω s t := by
  obtain ⟨hr1, -⟩ := period_span hl
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  rw [mem_mixCols hl hc hph]
  have hCm : ∀ y, y ∈ ordCm ω → (ω.width : ℤ) < y := fun y hy => (mem_ordCm.mp hy).1.1
  have hCp : ∀ y, y ∈ mixCp ω s t → 0 ≤ y := fun y hy => (mem_mixCp.mp hy).1.1
  constructor
  · rintro ((h | h) | (h | h | h) | h)
    · omega
    · have := hCp _ h; omega
    · have := hCm _ h; omega
    · omega
    · have := hCp _ h; omega
    · exact h
  · intro h
    exact Or.inr (Or.inr h)

/-- **J's coframe at the column `t` is the coframe of `Z` at `t`.**  Both proper matrices have the
same low block, and the right coframe at a low column is read from it alone. -/
theorem mixedGt_eq_cofaceG_Z {n : ℕ} {P : Profile n} (hP : cellProfile (twoCopy ω) = ⟨n, P⟩)
    (jt : Fin n) (hjt : properCols P jt = t) : mixedGt ω.E t = cofaceG P jt := by
  classical
  obtain ⟨hr1, hsp⟩ := period_span hl
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hYs, hYt, -, -⟩ := mixed_slots hl hc hph
  have hJ : IsConnectedSkew ω.E := hl.1.1
  have hZ : IsConnectedSkew (twoCopy ω) := hl.isConnectedSkew_compose row2_connected
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hvr : (ω.width : ℤ) < ω.period := by omega
  set PJ := (cellProfile ω.E).2 with hPJdef
  have hPJ : cellProfile ω.E = ⟨(cellProfile ω.E).1, PJ⟩ := rfl
  have ht0' : t ≠ 0 := by
    rw [← hjt]; exact zeta_castSucc_ne_zero P jt
  have htY : t ∈ betaY ω.E := (mem_betaY_iff_Yw hJ t).mpr ⟨ht0, by omega, hYt⟩
  obtain ⟨iJ, hiJ⟩ := (mem_betaY_profile hPJ t).mp htY
  rcases Fin.eq_castSucc_or_eq_last iJ with ⟨jtJ, rfl⟩ | rfl
  swap
  · rw [Profile.zeta_last] at hiJ; exact absurd hiJ.symm ht0'
  have hjtJ : properCols PJ jtJ = t := hiJ
  have hG1 : mixedGt ω.E t = cofaceG PJ jtJ := by
    rw [mixedGt_eq_P, ← hjtJ, mixedGtP_castSucc]
  have hGK : ∀ {m : ℕ} (Q : Profile m) (j : Fin m), cofaceG Q j = cofaceGK hΛ Q j :=
    fun Q j => by unfold cofaceG cofaceGK; rw [jtK_hΛ_eq_jtF]; rfl
  rw [hG1, hGK, hGK]
  have hNJ : PJ.xi 0 = ω.period + ω.width := by
    rw [← span_eq_xi_zero hJ]; exact hsp
  have hNZ : P.xi 0 = 2 * ω.period + ω.width := by
    have key : ∀ Q : AnyProfile, Q = ⟨n, P⟩ → (span (twoCopy ω) : ℤ) = Q.2.xi 0 →
        (span (twoCopy ω) : ℤ) = P.xi 0 := by
      rintro Q rfl h; exact h
    rw [← key _ hP (span_eq_xi_zero hZ)]
    exact span_twoCopy hl
  set v : ℤ := (ω.period : ℤ) - 1 with hv
  have hrowsJ : ∀ x, x ∈ lowVals (properRows PJ) v ↔ x ∈ nativeRows ω := by
    intro x
    rw [mem_lowVals_properRows hPJ v (by omega)]
    unfold nativeRows; rw [Finset.mem_filter]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  have hrowsZ : ∀ x, x ∈ lowVals (properRows P) v ↔ x ∈ nativeRows ω := by
    intro x
    rw [mem_lowVals_properRows hP v (by omega), betaX_twoCopy_d_eq hl hc hph]
    constructor
    · rintro ⟨h1, h2⟩; exact (mixRows_low hl hc hph (by omega)).mp h1
    · intro h
      have : x ∈ nativeRows ω := h
      unfold nativeRows at this
      rw [Finset.mem_filter] at this
      exact ⟨(mixRows_low hl hc hph (by omega)).mpr h, by omega⟩
  have hrows : lowVals (properRows PJ) v = lowVals (properRows P) v := by
    ext x; rw [hrowsJ, hrowsZ]
  have hYiff : ∀ x : ℤ, x ≤ v → x ≠ 0 →
      ((x = t ∨ x ∈ ordCm ω ∨ x = s ∨ x ∈ mixCp ω s t) ↔ x ∈ betaY ω.E) := by
    intro x hxv hx0
    rw [mem_betaY_iff_Yw hJ]
    have hx1 : 1 ≤ x ∨ x < 0 := by omega
    constructor
    · rintro (h | h | h | h)
      · subst h; exact ⟨ht0, by omega, hYt⟩
      · have := mem_ordCm.mp h; exact ⟨by omega, by omega, this.2⟩
      · subst h; exact ⟨by omega, by omega, hYs⟩
      · have := mem_mixCp.mp h; exact ⟨this.1.1, by omega, this.2.1⟩
    · rintro ⟨h0, h1, h2⟩
      by_cases hxw : x ≤ ω.width
      · by_cases hxs : x = s
        · exact Or.inr (Or.inr (Or.inl hxs))
        · by_cases hxt : x = t
          · exact Or.inl hxt
          · exact Or.inr (Or.inr (Or.inr (mem_mixCp.mpr ⟨⟨h0, hxw⟩, h2, hxs, hxt⟩)))
      · exact Or.inr (Or.inl (mem_ordCm.mpr ⟨⟨by omega, by omega⟩, h2⟩))
  have hcolsJ : ∀ x, x ∈ lowVals (properCols PJ) v ↔ x ∈ betaY ω.E ∧ x ≤ v ∧ x ≠ 0 := fun x =>
    mem_lowVals_properCols hPJ v x
  have hcolsZ : ∀ x, x ∈ lowVals (properCols P) v ↔ x ∈ betaY ω.E ∧ x ≤ v ∧ x ≠ 0 := by
    intro x
    rw [mem_lowVals_properCols hP v, betaY_twoCopy_d_eq hl hc hph]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨(hYiff x h2 h3).mp ?_, h2, h3⟩
      rcases Finset.mem_insert.mp h1 with h | h
      · exact Or.inl h
      · exact Or.inr ((mixCols_low hl hc hph (by omega)).mp (Finset.mem_erase.mp h).2)
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, h2, h3⟩
      rcases (hYiff x h2 h3).mpr h1 with h | h
      · exact Finset.mem_insert.mpr (Or.inl h)
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by omega,
          (mixCols_low hl hc hph (by omega)).mpr h⟩)
  have hcols : lowVals (properCols PJ) v = lowVals (properCols P) v := by
    ext x; rw [hcolsJ, hcolsZ]
  -- the counts
  have hcardJ : (lowVals (properRows PJ) v).card = (lowVals (properCols PJ) v).card := by
    have e1 : lowVals (properRows PJ) v = nativeRows ω := Finset.ext hrowsJ
    have e2 : lowVals (properCols PJ) v = ((betaY ω.E).filter (· < ω.period)).erase 0 := by
      ext x
      rw [hcolsJ]
      simp only [Finset.mem_erase, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h3, h1, by omega⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2, by omega, h1⟩
    rw [e1, e2]
    have h1 := (native_counts hl hc hph).1
    unfold nativeCols at h1
    have h0 : (0 : ℤ) ∈ (betaY ω.E).filter (· < ω.period) := by
      rw [Finset.mem_filter, mem_betaY_iff_Yw hJ]
      exact ⟨⟨le_rfl, by omega, Yw_zero _⟩, by omega⟩
    have htm : t ∈ (betaY ω.E).filter (· < ω.period) := by
      rw [Finset.mem_filter]; exact ⟨htY, by omega⟩
    rw [Finset.card_erase_of_mem htm] at h1
    rw [Finset.card_erase_of_mem h0]
    omega
  have hBJ : Function.Injective (properRows PJ) := (properRows_strictAnti PJ).injective
  have hCJ : Function.Injective (properCols PJ) := (properCols_strictAnti PJ).injective
  have hBZ : Function.Injective (properRows P) := (properRows_strictAnti P).injective
  have hCZ : Function.Injective (properCols P) := (properCols_strictAnti P).injective
  have hfilt : ∀ {m : ℕ} (R : Fin m → ℤ), Function.Injective R →
      (Finset.univ.filter fun b => R b ≤ v).card = (lowVals R v).card := fun R hR => by
    rw [lowVals_card R hR, Fintype.card_subtype]
  have hloJ := lo_iff_of_card (properRows PJ) (properCols PJ) (properRows_strictAnti PJ)
    (properCols_strictAnti PJ) v (by rw [hfilt _ hBJ, hfilt _ hCJ]; exact hcardJ)
  have hloZ := lo_iff_of_card (properRows P) (properCols P) (properRows_strictAnti P)
    (properCols_strictAnti P) v (by
      rw [hfilt _ hBZ, hfilt _ hCZ, ← hrows, ← hcols]; exact hcardJ)
  refine cofaceGK_low_eq hΛ (fun m hm => hΛ_of_neg hm) PJ P v ?_ ?_ hloJ hloZ hrows hcols jtJ jt
    (hjtJ.trans hjt.symm) (by rw [hjtJ]; omega)
  · rw [jtK_hΛ_eq_jtF]
    exact det_jtF_ne_zero (properRows_strictAnti _) (properCols_strictAnti _)
      (fun i => PJ.zeta_le_xi_succ i)
  · rw [jtK_hΛ_eq_jtF]
    exact det_jtF_ne_zero (properRows_strictAnti _) (properCols_strictAnti _)
      (fun i => P.zeta_le_xi_succ i)

end GJZ

end SkewRibbonRecognition
