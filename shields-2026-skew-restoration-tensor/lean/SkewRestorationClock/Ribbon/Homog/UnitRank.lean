/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/Homog/UnitRank.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.Homog.UnitStarts
import SkewRestorationClock.Ribbon.WindowLink
import SkewRestorationClock.Ribbon.WindowPaired
import SkewRestorationClock.Ribbon.WindowStarts
import SkewRestorationClock.Ribbon.DetTrace

/-!
# The rank of a board is the degree of its determinant plus the number of units

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`lem:private-count`: "The first and last private squares ... both end determinants and
ranks agree"; `sec:clock`: "the sum of their ranks [is] determined").

For an increasingly paired weak square `e` the determinant `det e` over `Λ` is the product of the
block determinants.  A positive block of `k` columns has a determinant of total degree `k` in the
letters (`PosBlock.totalDegree_bdet`: the diagonal monomial `∏ h_{r_i - c_i}` survives, and no term
has more than `k` letters), a unit block has determinant `1`.  Hence the number of columns is
`totalDegree (detΛ e)` plus the number of units (`card_eq_totalDegree_add_units`): the rank of a
board is `deg + #units`, and the sum over the two readings of the units of a window is common to
source and mate (`window_unit_count_common`) once the sum of the ranks and the paired product of the
determinants are (`window_rank_common`, `window_paired_scalar`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon.Homog

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon MvPolynomial

theorem totalDegree_hh_le (j : ℤ) : (hh j).totalDegree ≤ 1 := by
  by_cases hj : j < 0
  · simp [hh, hj]
  · simp only [hh, hj, ite_false]
    unfold hPos
    split_ifs with h
    · exact (totalDegree_X _).le
    · simp

theorem totalDegree_det_hh_le {n : ℕ} (r c : Fin n → ℤ) :
    (Matrix.of fun i j => hh (r i - c j)).det.totalDegree ≤ n := by
  rw [Matrix.det_apply]
  refine totalDegree_finsetSum_le fun σ _ => ?_
  rw [Units.smul_def]
  refine (totalDegree_smul_le _ _).trans ?_
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i, (hh (r (σ i) - c i)).totalDegree ≤ ∑ _i : Fin n, 1 :=
        Finset.sum_le_sum fun i _ => totalDegree_hh_le _
    _ = n := by simp

theorem le_totalDegree_det_hh {n : ℕ} (r c : Fin n → ℤ) (hr : StrictMono r) (hc : StrictMono c)
    (hrc : ∀ i, c i < r i) :
    n ≤ (Matrix.of fun i j => hh (r i - c j)).det.totalDegree := by
  set ξ : Fin n → ℤ := fun i => r (Fin.rev i) with hξdef
  set ζ : Fin n → ℤ := fun i => c (Fin.rev i) with hζdef
  have hξ : StrictAnti ξ := fun i j hij => hr (Fin.rev_lt_rev.mpr hij)
  have hζ : StrictAnti ζ := fun i j hij => hc (Fin.rev_lt_rev.mpr hij)
  have hle : ∀ i, ζ i ≤ ξ i := fun i => (hrc _).le
  have hdet : betaDet ξ ζ = (Matrix.of fun i j => hh (r i - c j)).det := by
    unfold betaDet
    rw [← Matrix.det_submatrix_equiv_self Fin.revPerm (Matrix.of fun i j => hh (r i - c j))]
    rfl
  obtain ⟨h1, -⟩ := betaDet_extremal hξ hζ hle
  have hmem : betaMon ξ ζ ∈ (betaDet ξ ζ).support := by
    rw [MvPolynomial.mem_support_iff, h1]; exact one_ne_zero
  have h2 := le_totalDegree hmem
  rw [hdet] at h2
  have hsum : (betaMon ξ ζ).sum (fun _ e => e) = n := by
    change (betaMon ξ ζ).degree = n
    unfold betaMon
    rw [map_sum]
    have hone : ∀ i : Fin n, (hExp (ξ i - ζ i).toNat).degree = 1 := by
      intro i
      have hpos : 0 < (ξ i - ζ i).toNat := by
        have := hrc (Fin.rev i)
        simp only [hξdef, hζdef]
        omega
      simp [hExp, hpos]
    simp [hone]
  omega

theorem totalDegree_prod_eq {ι : Type*} (s : Finset ι) (f : ι → Lambda)
    (hf : ∀ i ∈ s, f i ≠ 0) : (∏ i ∈ s, f i).totalDegree = ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      totalDegree_mul_of_isDomain (hf a (Finset.mem_insert_self _ _))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

section Board

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}

theorem posBlock_cols_lt_rows {k : ℕ} (P : PosBlock e k)
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ)) :
    ∀ i, P.cols i < P.rows i := by
  intro i
  refine Fin.cases P.hpos' (fun t => ?_) i
  have h1 := P.hint' t
  have h2 := P.rows_strictMono he (Fin.castSucc_lt_succ (i := t))
  omega

/-- **The total degree of a positive block is its number of columns.** -/
theorem posBlock_totalDegree_bdet {k : ℕ} (P : PosBlock e k)
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ)) :
    (bdet e k).totalDegree = P.n + 1 := by
  rw [P.bdet_eq]
  exact le_antisymm (totalDegree_det_hh_le _ _)
    (le_totalDegree_det_hh _ _ (P.rows_strictMono he) P.cols_strictMono (posBlock_cols_lt_rows P he))

/-- Every column of a positive block is strictly before its row. -/
theorem posBlock_col_lt_row {k : ℕ} (P : PosBlock e k)
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ)) (c : C) (hc : compIdx e c = k) :
    ((c : Fin (m + 1)) : ℕ) < ((e c : Fin (m + 1)) : ℕ) := by
  obtain ⟨j, hj⟩ := P.φ.surjective ⟨c, hc⟩
  have := posBlock_cols_lt_rows P he j
  have e1 : P.cols j = (((c : Fin (m + 1)) : ℕ) : ℤ) := by simp [PosBlock.cols, hj]
  have e2 : P.rows j = (((e c : Fin (m + 1)) : ℕ) : ℤ) := by simp [PosBlock.rows, hj]
  omega

/-- **The determinant of a weak square is the product of its block determinants.** -/
theorem detΛ_eq_prod_bdet (e : C ≃ I) :
    detΛ e = ∏ k ∈ Finset.univ.image (compIdx e), bdet e k := by
  classical
  have hz : ∀ c c' : C, compIdx e c < compIdx e c' → matΛ e c c' = 0 :=
    matΛ_lower e (compIdx e) (fun c c' h => sorted_cut c c' h)
  exact det_lower_blocks (matΛ e) (compIdx e) hz

theorem bdet_ne_zero
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {k : ℕ}
    (hk : ∃ c : C, compIdx e c = k) : bdet e k ≠ 0 := by
  classical
  rcases block_cases e he hweak k hk with ⟨c₀, hc₀, hone, hee⟩ | ⟨⟨P⟩⟩
  · rw [show bdet e k = 1 from block_det_unit e (compIdx e) k c₀ hc₀ hone hee]
    exact one_ne_zero
  · exact (P.irreducible he).ne_zero

/-- **A block: degree plus units is the number of columns.** -/
theorem block_totalDegree_add
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {k : ℕ}
    (hk : ∃ c : C, compIdx e c = k) :
    (bdet e k).totalDegree + (Finset.univ.filter fun c : C =>
        compIdx e c = k ∧ ((e c : Fin (m + 1)) : ℕ) = ((c : Fin (m + 1)) : ℕ)).card =
      (Finset.univ.filter fun c : C => compIdx e c = k).card := by
  classical
  rcases block_cases e he hweak k hk with ⟨c₀, hc₀, hone, hee⟩ | ⟨⟨P⟩⟩
  · have h1 : bdet e k = 1 := block_det_unit e (compIdx e) k c₀ hc₀ hone hee
    have hf1 : (Finset.univ.filter fun c : C => compIdx e c = k) = {c₀} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => hone c h, fun h => h ▸ hc₀⟩
    have hf2 : (Finset.univ.filter fun c : C => compIdx e c = k ∧
        ((e c : Fin (m + 1)) : ℕ) = ((c : Fin (m + 1)) : ℕ)) = {c₀} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => hone c h.1, fun h => by subst h; exact ⟨hc₀, hee⟩⟩
    rw [h1, totalDegree_one, hf1, hf2]
    simp
  · rw [posBlock_totalDegree_bdet P he]
    have hf2 : (Finset.univ.filter fun c : C => compIdx e c = k ∧
        ((e c : Fin (m + 1)) : ℕ) = ((c : Fin (m + 1)) : ℕ)) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun c _ h => ?_
      have := posBlock_col_lt_row P he c h.1
      omega
    have hf1 : (Finset.univ.filter fun c : C => compIdx e c = k).card = P.n + 1 := by
      rw [← Fintype.card_subtype, Fintype.card_congr P.φ.toEquiv.symm]
      simp
    rw [hf2, hf1]
    simp

/-- **The rank of a board is the degree of its determinant plus its number of units.** -/
theorem card_eq_totalDegree_add_units
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) :
    Fintype.card C = (detΛ e).totalDegree + (startsColor e 1).card := by
  classical
  set img := Finset.univ.image (compIdx e) with himg
  have hmem : ∀ c : C, compIdx e c ∈ img := fun c => Finset.mem_image_of_mem _ (Finset.mem_univ c)
  have hex : ∀ k ∈ img, ∃ c : C, compIdx e c = k := fun k hk => by
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hk
    exact ⟨c, rfl⟩
  have hdeg : (detΛ e).totalDegree = ∑ k ∈ img, (bdet e k).totalDegree := by
    rw [detΛ_eq_prod_bdet e, totalDegree_prod_eq img _ fun k hk => bdet_ne_zero he hweak (hex k hk)]
  have hcard : Fintype.card C = ∑ k ∈ img, (Finset.univ.filter fun c : C => compIdx e c = k).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun c _ => hmem c)
  have hu : (Finset.univ.filter fun c : C =>
      ((e c : Fin (m + 1)) : ℕ) = ((c : Fin (m + 1)) : ℕ)).card =
      ∑ k ∈ img, (Finset.univ.filter fun c : C => compIdx e c = k ∧
        ((e c : Fin (m + 1)) : ℕ) = ((c : Fin (m + 1)) : ℕ)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := compIdx e) (t := img) (fun c _ => hmem c)]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hstarts : (startsColor e 1).card = (Finset.univ.filter fun c : C =>
      ((e c : Fin (m + 1)) : ℕ) = ((c : Fin (m + 1)) : ℕ)).card := by
    have : startsColor e 1 = (Finset.univ.filter fun c : C =>
        ((e c : Fin (m + 1)) : ℕ) = ((c : Fin (m + 1)) : ℕ)).image
          (fun c : C => ((c : Fin (m + 1)) : ℕ)) := by
      ext x
      rw [mem_startsUnit he hweak, Finset.mem_image]
      constructor
      · rintro ⟨c, hc, hec⟩
        exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hc⟩
      · rintro ⟨c, hc, rfl⟩
        exact ⟨c, rfl, (Finset.mem_filter.mp hc).2⟩
    rw [this, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (Fin.ext h))]
  rw [hdeg, hstarts, hu, hcard, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  exact (block_totalDegree_add he hweak (hex k hk)).symm

theorem detΛ_ne_zero
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) : detΛ e ≠ 0 := by
  classical
  rw [detΛ_eq_prod_bdet e]
  refine Finset.prod_ne_zero_iff.mpr fun k hk => bdet_ne_zero he hweak ?_
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hk
  exact ⟨c, rfl⟩

end Board

section Window

variable {m : ℕ}

open Classical in
/-- **The total number of units in a cut window is common to source and mate.**  The sum over the
two readings of the number of units (blocks of the color `1`) meeting the window `[a, a + w + 1)` is
the same for source and mate: the rank of a window is the degree of its determinant plus the number
of its units (`card_eq_totalDegree_add_units`); the sums of the ranks (`window_rank_common`) and of
the degrees (`window_paired_scalar`) are common. -/
theorem window_unit_count_common
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : PowerSeries.coeff m (valueV m LF jtSeries) = PowerSeries.coeff m (valueV m LH jtSeries))
    {a w : ℕ} (hw : a + (w + 1) ≤ m + 1)
    (hF1 : IsCut LF a) (hF2 : IsCut LF (a + (w + 1)))
    (hF3 : IsCut (antiT LF) a) (hF4 : IsCut (antiT LF) (a + (w + 1)))
    (hH1 : IsCut LH a) (hH2 : IsCut LH (a + (w + 1)))
    (hH3 : IsCut (antiT LH) a) (hH4 : IsCut (antiT LH) (a + (w + 1)))
    (eF : CF ≃ IF)
    (heF : ∀ c d : CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ))
    (eF' : IF.map Fin.revPerm.toEmbedding ≃ CF.map Fin.revPerm.toEmbedding)
    (heF' : ∀ c d : IF.map Fin.revPerm.toEmbedding, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF' c : Fin (m + 1)) : ℕ) < ((eF' d : Fin (m + 1)) : ℕ))
    (hwF' : ∀ c : IF.map Fin.revPerm.toEmbedding, ((c : Fin (m + 1)) : ℕ) ≤
      ((eF' c : Fin (m + 1)) : ℕ))
    (eH : CH ≃ IH)
    (heH : ∀ c d : CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eH c : Fin (m + 1)) : ℕ) < ((eH d : Fin (m + 1)) : ℕ))
    (hwH : ∀ c : CH, ((c : Fin (m + 1)) : ℕ) ≤ ((eH c : Fin (m + 1)) : ℕ))
    (eH' : IH.map Fin.revPerm.toEmbedding ≃ CH.map Fin.revPerm.toEmbedding)
    (heH' : ∀ c d : IH.map Fin.revPerm.toEmbedding, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eH' c : Fin (m + 1)) : ℕ) < ((eH' d : Fin (m + 1)) : ℕ))
    (hwH' : ∀ c : IH.map Fin.revPerm.toEmbedding, ((c : Fin (m + 1)) : ℕ) ≤
      ((eH' c : Fin (m + 1)) : ℕ)) :
    (winColorBlocks eF 1 a (w + 1)).card + (winColorBlocks eF' 1 a (w + 1)).card =
      (winColorBlocks eH 1 a (w + 1)).card + (winColorBlocks eH' 1 a (w + 1)).card := by
  have hH0 : PowerSeries.constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  obtain ⟨hF', -, -⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', -, -⟩ := board_antiT hH h0H hlastH
  have bF1 := balanced_of_isCut heF hwF hF hF1
  have bF2 := balanced_of_isCut heF hwF hF hF2
  have bF3 := balanced_of_isCut heF' hwF' hF' hF3
  have bF4 := balanced_of_isCut heF' hwF' hF' hF4
  have bH1 := balanced_of_isCut heH hwH hH hH1
  have bH2 := balanced_of_isCut heH hwH hH hH2
  have bH3 := balanced_of_isCut heH' hwH' hH' hH3
  have bH4 := balanced_of_isCut heH' hwH' hH' hH4
  have wF := hwin_of_balanced hwF bF1 bF2
  have wF' := hwin_of_balanced hwF' bF3 bF4
  have wH := hwin_of_balanced hwH bH1 bH2
  have wH' := hwin_of_balanced hwH' bH3 bH4
  obtain ⟨κ, hκ, hdet⟩ := window_paired_scalar hF hH h0F h0H hlastF hlastH hχ hw hF1 hF2 hF3 hF4
    hH1 hH2 hH3 hH4 (winPair hw eF wF) (winPair hw eF' wF') (winPair hw eH wH) (winPair hw eH' wH')
  have rk := window_rank_common (K := LambdaField) hF hH h0F h0H hlastF hlastH hH0 hχ
    (exists_letter_derivation m) (exists_variation m) hw hF1 hF2 hF3 hF4 hH1 hH2 hH3 hH4
  -- the window boards
  have mono : ∀ {C' I' : Finset (Fin (m + 1))} {e' : C' ≃ I'}
      (he' : ∀ c d : C', ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
        ((e' c : Fin (m + 1)) : ℕ) < ((e' d : Fin (m + 1)) : ℕ))
      (hw' : ∀ c : C', ((c : Fin (m + 1)) : ℕ) ≤ ((e' c : Fin (m + 1)) : ℕ))
      (hwin : ∀ c : C', (a ≤ ((c : Fin (m + 1)) : ℕ) ∧ ((c : Fin (m + 1)) : ℕ) < a + (w + 1)) ↔
        (a ≤ ((e' c : Fin (m + 1)) : ℕ) ∧ ((e' c : Fin (m + 1)) : ℕ) < a + (w + 1))),
      Fintype.card (Finset.univ.filter fun j => winEmb a w hw j ∈ C') =
        (detΛ (winPair hw e' hwin)).totalDegree + (startsColor (winPair hw e' hwin) 1).card :=
    fun he' hw' hwin => by
      have := card_eq_totalDegree_add_units (e := winPair hw _ hwin)
        (fun c d h => winPair_mono hw he' hwin c d h) (fun c => winPair_weak hw' hw hwin c)
      exact this
  have rF := mono heF hwF wF
  have rF' := mono heF' hwF' wF'
  have rH := mono heH hwH wH
  have rH' := mono heH' hwH' wH'
  simp only [Fintype.card_coe] at rF rF' rH rH'
  have nF := detΛ_ne_zero (e := winPair hw eF wF) (fun c d h => winPair_mono hw heF wF c d h)
    (fun c => winPair_weak hwF hw wF c)
  have nF' := detΛ_ne_zero (e := winPair hw eF' wF') (fun c d h => winPair_mono hw heF' wF' c d h)
    (fun c => winPair_weak hwF' hw wF' c)
  have nH := detΛ_ne_zero (e := winPair hw eH wH) (fun c d h => winPair_mono hw heH wH c d h)
    (fun c => winPair_weak hwH hw wH c)
  have nH' := detΛ_ne_zero (e := winPair hw eH' wH') (fun c d h => winPair_mono hw heH' wH' c d h)
    (fun c => winPair_weak hwH' hw wH' c)
  have hdeg := congrArg MvPolynomial.totalDegree hdet
  rw [totalDegree_mul_of_isDomain nF nF', totalDegree_mul_of_isDomain (C_ne_zero.mpr hκ)
    (mul_ne_zero nH nH'), totalDegree_mul_of_isDomain nH nH', totalDegree_C, zero_add] at hdeg
  rw [card_winColorBlocks_eq eF bF1 1, card_winColorBlocks_eq eF' bF3 1,
    card_winColorBlocks_eq eH bH1 1, card_winColorBlocks_eq eH' bH3 1,
    card_starts_window hw wF bF1 bF2 1, card_starts_window hw wF' bF3 bF4 1,
    card_starts_window hw wH bH1 bH2 1, card_starts_window hw wH' bH3 bH4 1]
  omega

end Window

end SkewRestorationClock.Ribbon.Homog
