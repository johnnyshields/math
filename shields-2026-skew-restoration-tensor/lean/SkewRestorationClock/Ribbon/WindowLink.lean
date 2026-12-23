/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/WindowLink.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.WindowPaired
import SkewRestorationClock.Ribbon.BoardColor
import SkewRestorationClock.Ribbon.WeakSquare
import SkewRestorationClock.Ribbon.BoardSeat

/-!
# Cuts of a board, and the blocks of a window

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, `lem:paired`): "A cut before `i` balances the two counts below `i`" and
"the determinant factors over the diagonal blocks".

* `balanced_of_isCut`: if the padded inverse `L` has a cut at `d`, the increasing pairing `e`
  respects it: `e c < d` for every selected column `c < d`.  (A column `c < d` with `e c ≥ d` lies in a
  positive block whose extreme entry `L[φ_0, e φ_n]` is nonzero, but it goes from an input `≥ d` to an
  output `< d`.)

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators PowerSeries

section Link

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}

theorem balanced_of_isCut
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {d : ℕ} (hc : IsCut L d) (c : C)
    (hcd : ((c : Fin (m + 1)) : ℕ) < d) : ((e c : Fin (m + 1)) : ℕ) < d := by
  classical
  by_contra hge
  push Not at hge
  have hlt : ((c : Fin (m + 1)) : ℕ) < ((e c : Fin (m + 1)) : ℕ) := by omega
  rcases block_cases e he hweak (compIdx e c) ⟨c, rfl⟩ with ⟨c₀, hc₀, hone, hee⟩ | ⟨⟨P⟩⟩
  · have := hone c rfl
    subst this
    omega
  · have h1 : P.openC ≤ c := P.openC_le rfl
    have h2 : c ≤ P.closeC := P.le_closeC rfl
    have h3 : ((e c : Fin (m + 1)) : ℕ) ≤ ((e P.closeC : Fin (m + 1)) : ℕ) := by
      rcases h2.lt_or_eq with h | h
      · exact (he _ _ h).le
      · exact (congrArg (fun x => ((e x : Fin (m + 1)) : ℕ)) h).le
    have hcut : ∀ c c' : C, compIdx e c < compIdx e c' →
        ((e c : Fin (m + 1)) : ℕ) < (c' : Fin (m + 1)) := sorted_cut
    obtain ⟨hform, hne⟩ := extreme_entry_formula hL e (compIdx e) hcut (compIdx e c) P.n
      P.φ.toEquiv
    have hmin := jtInc_minor_det_ne_zero P.rows P.cols (P.rows_strictMono he) P.cols_strictMono
      P.hint'
    have hval : L ((P.φ.toEquiv 0).1 : Fin (m + 1)) (e (P.φ.toEquiv (Fin.last P.n)).1) ≠ 0 := by
      rw [hform]
      refine div_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_) hne
      exact (map_ne_zero_iff _ (IsFractionRing.injective Lambda LambdaField)).mpr hmin
    have h0 := hc ((P.openC : Fin (m + 1)) : ℕ) ((e P.closeC : Fin (m + 1)) : ℕ)
      (by have : ((P.openC : Fin (m + 1)) : ℕ) ≤ (c : Fin (m + 1)) := h1; omega)
      (by omega)
    rw [Operators.ext_fin] at h0
    exact hval h0

/-- A cut (in the balanced form) separates the blocks: a column before the cut and a column after it
are in different blocks. -/
theorem compIdx_lt_of_cut {d : ℕ} (hd : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < d →
    ((e c : Fin (m + 1)) : ℕ) < d) {c c₀ : C} (hc : ((c : Fin (m + 1)) : ℕ) < d)
    (hc₀ : d ≤ ((c₀ : Fin (m + 1)) : ℕ)) : compIdx e c < compIdx e c₀ := by
  classical
  -- the least column at or after the cut is a start
  set T : Finset C := Finset.univ.filter fun x : C => d ≤ ((x : Fin (m + 1)) : ℕ) with hT
  have hne : T.Nonempty := ⟨c₀, by simp [hT, hc₀]⟩
  obtain ⟨c1, hc1, hmin⟩ := T.exists_min_image (fun x : C => ((x : Fin (m + 1)) : ℕ)) hne
  have hc1d : d ≤ ((c1 : Fin (m + 1)) : ℕ) := by simpa [hT] using hc1
  have hstart : IsStart e c1 := by
    intro x hx
    have : ((x : Fin (m + 1)) : ℕ) < d := by
      by_contra hn
      have := hmin x (by simp [hT]; omega)
      omega
    have := hd x this
    omega
  have hc0c1 : ((c1 : Fin (m + 1)) : ℕ) ≤ ((c₀ : Fin (m + 1)) : ℕ) := hmin c₀ (by simp [hT, hc₀])
  unfold compIdx
  refine lt_of_lt_of_le ?_ (Finset.card_le_card (s := Finset.univ.filter fun x : C =>
    ((x : Fin (m + 1)) : ℕ) ≤ (c1 : Fin (m + 1)) ∧ IsStart e x) fun x hx => ?_)
  · refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨by omega, hx.2⟩
    · have := hsub (show c1 ∈ Finset.univ.filter fun x : C =>
        ((x : Fin (m + 1)) : ℕ) ≤ (c1 : Fin (m + 1)) ∧ IsStart e x by simp [hstart])
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨by omega, hx.2⟩

section Window

variable {a w : ℕ} (hw : a + (w + 1) ≤ m + 1)

/-- The selected columns of the window, as columns of the board. -/
noncomputable def colWinEquiv (S : Finset (Fin (m + 1))) :
    (Finset.univ.filter fun j => winEmb a w hw j ∈ S) ≃
      {x : S // a ≤ ((x : Fin (m + 1)) : ℕ) ∧ ((x : Fin (m + 1)) : ℕ) < a + (w + 1)} :=
  Equiv.ofBijective (fun j => ⟨⟨winEmb a w hw j.1, (Finset.mem_filter.mp j.2).2⟩, by
      simp only [winEmb]; have := j.1.2; omega, by simp only [winEmb]; have := j.1.2; omega⟩)
    ⟨fun j j' h => by
      have := congrArg (fun x => ((x.1 : Fin (m + 1)) : ℕ)) h
      simp only [winEmb] at this
      exact Subtype.ext (Fin.ext (by omega)), fun x => by
      obtain ⟨⟨x, hx⟩, h1, h2⟩ := x
      have h1' : a ≤ (x : ℕ) := h1
      have h2' : (x : ℕ) < a + (w + 1) := h2
      refine ⟨⟨⟨(x : ℕ) - a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, ?_⟩
      · have : winEmb a w hw ⟨(x : ℕ) - a, by omega⟩ = x := Fin.ext (by simp [winEmb]; omega)
        rw [this]; exact hx
      · exact Subtype.ext (Subtype.ext (Fin.ext (by simp [winEmb]; omega)))⟩

/-- The increasing pairing of the window: the restriction of `e`. -/
noncomputable def winPair (e : C ≃ I)
    (hwin : ∀ c : C, (a ≤ ((c : Fin (m + 1)) : ℕ) ∧ ((c : Fin (m + 1)) : ℕ) < a + (w + 1)) ↔
      (a ≤ ((e c : Fin (m + 1)) : ℕ) ∧ ((e c : Fin (m + 1)) : ℕ) < a + (w + 1))) :
    (Finset.univ.filter fun j => winEmb a w hw j ∈ C) ≃
      (Finset.univ.filter fun j => winEmb a w hw j ∈ I) :=
  (colWinEquiv hw C).trans ((Equiv.subtypeEquiv (q := fun r : I => a ≤ ((r : Fin (m + 1)) : ℕ) ∧ ((r : Fin (m + 1)) : ℕ) < a + (w + 1)) e hwin).trans (colWinEquiv hw I).symm)

theorem colWinEquiv_val (S : Finset (Fin (m + 1)))
    (j : Finset.univ.filter fun j => winEmb a w hw j ∈ S) :
    (((colWinEquiv hw S j).1 : S) : Fin (m + 1)).val = a + ((j.1 : Fin (w + 1)) : ℕ) := rfl

theorem winPair_spec (e : C ≃ I)
    (hwin : ∀ c : C, (a ≤ ((c : Fin (m + 1)) : ℕ) ∧ ((c : Fin (m + 1)) : ℕ) < a + (w + 1)) ↔
      (a ≤ ((e c : Fin (m + 1)) : ℕ) ∧ ((e c : Fin (m + 1)) : ℕ) < a + (w + 1)))
    (j : Finset.univ.filter fun j => winEmb a w hw j ∈ C) :
    a + (((winPair hw e hwin j).1 : Fin (w + 1)) : ℕ) =
      ((e ((colWinEquiv hw C j).1) : Fin (m + 1)) : ℕ) := by
  set x := (Equiv.subtypeEquiv (q := fun r : I => a ≤ ((r : Fin (m + 1)) : ℕ) ∧ ((r : Fin (m + 1)) : ℕ) < a + (w + 1)) e hwin) (colWinEquiv hw C j) with hx
  have h1 := (colWinEquiv hw I).apply_symm_apply x
  have h2 := congrArg (fun y => ((y.1 : I) : Fin (m + 1)).val) h1
  simp only [colWinEquiv_val] at h2
  have h3 : (x.1 : I) = e (colWinEquiv hw C j).1 := rfl
  change a + (((colWinEquiv hw I).symm x).1 : Fin (w + 1)).val = _
  rw [h2, h3]

end Window

theorem emult_finset_prod {R : Type*} [CommRing R] [IsDomain R] {p : R} (hp : Prime p) {ι : Type*}
    (S : Finset ι) (f : ι → R) :
    emultiplicity p (∏ i ∈ S, f i) = ∑ i ∈ S, emultiplicity p (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, emultiplicity_eq_zero]
    exact fun h => hp.not_unit (isUnit_of_dvd_one h)
  | insert i S hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, emultiplicity_mul hp, ih]

open Classical in
/-- The blocks of the color `s` meeting the window `[a, a + ℓ)`. -/
noncomputable def winColorBlocks (e : C ≃ I) (s : Lambda) (a ℓ : ℕ) : Finset ℕ :=
  ((Finset.univ.filter fun c : C => a ≤ ((c : Fin (m + 1)) : ℕ) ∧
      ((c : Fin (m + 1)) : ℕ) < a + ℓ).image (compIdx e)).filter fun k => Associated s (bdet e k)

open Classical in
/-- The multiplicity of a prime in a block determinant. -/
theorem emult_bdet
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s : Lambda}
    (hs : Prime s) (k : ℕ) (hk : ∃ c : C, compIdx e c = k) :
    emultiplicity s (bdet e k) = if Associated s (bdet e k) then 1 else 0 := by
  rcases block_cases e he hweak k hk with ⟨c₀, hc₀, hone, hee⟩ | ⟨⟨P⟩⟩
  · have h1 : bdet e k = 1 := block_det_unit e (compIdx e) k c₀ hc₀ hone hee
    have hna : ¬ Associated s (bdet e k) := by
      rw [h1]; intro h; exact hs.not_isUnit (associated_one_iff_isUnit.mp h)
    rw [if_neg hna, h1, emultiplicity_eq_zero]
    exact fun h => hs.not_isUnit (isUnit_of_dvd_one h)
  · have hirr := P.irreducible he
    by_cases hass : Associated s (bdet e k)
    · have h1 := emultiplicity_pow_self_of_prime hs 1
      rw [pow_one] at h1
      rw [if_pos hass, emultiplicity_eq_of_associated_right hass.symm, h1]; rfl
    · rw [if_neg hass, emultiplicity_eq_zero]
      exact fun h => hass (hs.irreducible.associated_of_dvd hirr h)

theorem hwin_of_balanced
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {a ℓ : ℕ}
    (hb1 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < a → ((e c : Fin (m + 1)) : ℕ) < a)
    (hb2 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < a + ℓ → ((e c : Fin (m + 1)) : ℕ) < a + ℓ) (c : C) :
    (a ≤ ((c : Fin (m + 1)) : ℕ) ∧ ((c : Fin (m + 1)) : ℕ) < a + ℓ) ↔
      (a ≤ ((e c : Fin (m + 1)) : ℕ) ∧ ((e c : Fin (m + 1)) : ℕ) < a + ℓ) := by
  have h1 := hweak c
  have h2 := hb1 c
  have h3 := hb2 c
  constructor
  · rintro ⟨x, y⟩; exact ⟨by omega, h3 y⟩
  · rintro ⟨x, y⟩
    refine ⟨?_, by omega⟩
    by_contra hn
    have := h2 (by omega)
    omega

section Mult

variable {a w : ℕ} (hw : a + (w + 1) ≤ m + 1)

open Classical in
theorem winPair_mult
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hb1 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < a → ((e c : Fin (m + 1)) : ℕ) < a)
    (hb2 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < a + (w + 1) →
      ((e c : Fin (m + 1)) : ℕ) < a + (w + 1)) {s : Lambda} (hs : Prime s) :
    emultiplicity s (detΛ (winPair hw e (hwin_of_balanced hweak hb1 hb2))) =
      ((winColorBlocks e s a (w + 1)).card : ℕ∞) := by
  set hwin := hwin_of_balanced hweak hb1 hb2 with hhwin
  set P := winPair hw e hwin with hP
  let bl : (Finset.univ.filter fun j => winEmb a w hw j ∈ C) → ℕ :=
    fun j => compIdx e (colWinEquiv hw C j).1
  set M := squareOf (mulMat w (PowerSeries.mk fun i => hh (i : ℤ))) P with hM
  have hent : ∀ j j', M j j' = matΛ e (colWinEquiv hw C j).1 (colWinEquiv hw C j').1 := by
    intro j j'
    simp only [hM, squareOf, Matrix.of_apply, jtΛ_apply, matΛ_apply]
    have h1 : a + (((P j).1 : Fin (w + 1)) : ℕ) =
        ((e ((colWinEquiv hw C j).1) : Fin (m + 1)) : ℕ) := winPair_spec hw e hwin j
    have h2 := colWinEquiv_val hw C j'
    congr 1
    omega
  have hz : ∀ j j', bl j < bl j' → M j j' = 0 := by
    intro j j' h
    rw [hent, matΛ_apply]
    have := sorted_cut (e := e) _ _ h
    exact hh_of_neg (by omega)
  have hdet : detΛ P = ∏ k ∈ Finset.univ.image bl, bdet e k := by
    unfold detΛ
    change M.det = _
    rw [det_lower_blocks M bl hz]
    refine Finset.prod_congr rfl fun k hk => ?_
    obtain ⟨j0, -, rfl⟩ := Finset.mem_image.mp hk
    -- the fiber of the block is the block
    have hwinc : ∀ c : C, compIdx e c = bl j0 →
        (a ≤ ((c : Fin (m + 1)) : ℕ) ∧ ((c : Fin (m + 1)) : ℕ) < a + (w + 1)) := by
      intro c hc
      have hc0 := ((colWinEquiv hw C j0).2)
      set c0 := (colWinEquiv hw C j0).1 with hc0def
      constructor
      · by_contra hn
        push Not at hn
        have := compIdx_lt_of_cut (e := e) hb1 hn hc0.1
        change compIdx e c = compIdx e c0 at hc
        omega
      · by_contra hn
        push Not at hn
        have := compIdx_lt_of_cut (e := e) hb2 hc0.2 hn
        change compIdx e c = compIdx e c0 at hc
        omega
    let F : {j // bl j = bl j0} ≃ {c : C // compIdx e c = bl j0} :=
      Equiv.ofBijective (fun j => ⟨(colWinEquiv hw C j.1).1, j.2⟩)
        ⟨fun j j' h => Subtype.ext ((colWinEquiv hw C).injective (Subtype.ext
          (congrArg Subtype.val h : _))), fun c => by
          obtain ⟨c, hc⟩ := c
          refine ⟨⟨(colWinEquiv hw C).symm ⟨c, hwinc c hc⟩, ?_⟩, ?_⟩
          · simp only [bl, Equiv.apply_symm_apply]; exact hc
          · exact Subtype.ext (by simp)⟩
    unfold bdet
    rw [← Matrix.det_submatrix_equiv_self F]
    congr 1
    refine Matrix.ext fun j j' => ?_
    simp only [Matrix.toSquareBlock_def, Matrix.submatrix_apply]
    exact hent j.1 j'.1
  have himg : Finset.univ.image bl = (Finset.univ.filter fun c : C =>
      a ≤ ((c : Fin (m + 1)) : ℕ) ∧ ((c : Fin (m + 1)) : ℕ) < a + (w + 1)).image (compIdx e) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨(colWinEquiv hw C j).1, (colWinEquiv hw C j).2, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨(colWinEquiv hw C).symm ⟨c, hc⟩, by simp [bl]⟩
  rw [hdet, emult_finset_prod hs, himg]
  have hsum : ∑ k ∈ (Finset.univ.filter fun c : C => a ≤ ((c : Fin (m + 1)) : ℕ) ∧
      ((c : Fin (m + 1)) : ℕ) < a + (w + 1)).image (compIdx e), emultiplicity s (bdet e k) =
      ∑ k ∈ (Finset.univ.filter fun c : C => a ≤ ((c : Fin (m + 1)) : ℕ) ∧
      ((c : Fin (m + 1)) : ℕ) < a + (w + 1)).image (compIdx e),
        (if Associated s (bdet e k) then (1 : ℕ∞) else 0) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hk
    exact emult_bdet he hweak hs _ ⟨c, rfl⟩
  rw [hsum, Finset.sum_boole]
  unfold winColorBlocks
  rfl

end Mult

end Link

section Common

variable {m : ℕ}

open Classical in
/-- **The total number of blocks of a color in a cut window is common to source and mate.**  With the
increasing pairings of the four boards (the two readings of the source and of the mate), the number
of blocks of the color `s` meeting the window `[a, a + w + 1)` of the two readings of the source equals
that of the mate.  (`window_mult_common` and `winPair_mult`.) -/
theorem window_color_count_common
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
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
      ((eH' c : Fin (m + 1)) : ℕ))
    {s : Lambda} (hs : Prime s) :
    (winColorBlocks eF s a (w + 1)).card + (winColorBlocks eF' s a (w + 1)).card =
      (winColorBlocks eH s a (w + 1)).card + (winColorBlocks eH' s a (w + 1)).card := by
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
  have key := window_mult_common hF hH h0F h0H hlastF hlastH hχ hw hF1 hF2 hF3 hF4 hH1 hH2 hH3 hH4
    (winPair hw eF (hwin_of_balanced hwF bF1 bF2)) (winPair hw eF' (hwin_of_balanced hwF' bF3 bF4))
    (winPair hw eH (hwin_of_balanced hwH bH1 bH2)) (winPair hw eH' (hwin_of_balanced hwH' bH3 bH4))
    hs
  rw [winPair_mult hw heF hwF bF1 bF2 hs, winPair_mult hw heF' hwF' bF3 bF4 hs,
    winPair_mult hw heH hwH bH1 bH2 hs, winPair_mult hw heH' hwH' bH3 bH4 hs] at key
  exact_mod_cast key

end Common

end SkewRestorationClock.Ribbon
