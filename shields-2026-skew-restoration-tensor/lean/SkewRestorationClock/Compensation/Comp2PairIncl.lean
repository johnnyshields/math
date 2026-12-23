/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairIncl.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairColumns

/-!
# `lem:native-pair`: the upper inclusions of a spanning head from the evaluated coframes

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, proof): "Compare the full labeled supports \((Y,1-X)\), before deleting either
extreme seat in \eqref{eq:cap-table}.  The evaluated coframe puts the spanning head inside the
initial support of \(K\) in that read.  Turning the opposite inclusion back exchanges and
complements the labels, so the head contains the terminal support."

* `exists_gauge_lift`: the exterior gauge `U = unitU m L jtSeries` of a board with the cut after its
  first window has a unit lift `g` over the polynomial ring agreeing with `U` through degree `w`.
* `pair_head_upper`: for a spanning head whose matrix `-K` has the native residue, every column seat
  `cols (inl i)` with nonzero creation coefficient is a column flag of the board of its own reading
  (the head's columns lie in the initial column flags), and every row seat `rows (inl j)` with
  nonzero terminal coefficient has its reflection `w - rows (inl j)` among the column flags of the
  board of the other reading (the head's rows lie in the terminal rows).  The creation and terminal
  coefficients are the coframe coordinates at the seats, and are inputs `hnzC`, `hnzT` (nonzero
  coordinates at the allowed seats of a connected head).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction

/-- **A unit lift of the exterior gauge.** -/
theorem exists_gauge_lift {w m : ℕ} (hw : 0 < w)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) PhysicalCoframeField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hwm : w + 1 ≤ m + 1) (hcut : IsCut L (w + 1)) :
    ∃ g : (PowerSeries (markedCapLowerField w)[X])ˣ,
      PowerSeries.constantCoeff (g : PowerSeries (markedCapLowerField w)[X]) = 1 ∧
      ∀ n ≤ w, markedCapRawEval w (PowerSeries.coeff n (g : PowerSeries _)) =
        PowerSeries.coeff n (unitU m L jtSeries) := by
  classical
  let e := markedCapRawEval w
  have he : Function.Injective e := marked_cap_raw_eval_injective hw
  have hgp : ∀ n, n ≤ w → ∃ p : Polynomial (markedCapLowerField w),
      e p = PowerSeries.coeff n (unitU m L jtSeries) := fun n hn => by
    obtain ⟨p, -, hp⟩ := gauge_coeff_polynomial hL h0 hwm hcut hn
    exact ⟨p, hp⟩
  choose! pn hpn using hgp
  have hU0 : PowerSeries.constantCoeff (unitU m L jtSeries) = 1 := unitU_const hL h0
  let g0 : PowerSeries (Polynomial (markedCapLowerField w)) :=
    PowerSeries.mk fun n => if n ≤ w then pn n else 0
  have hg00 : PowerSeries.constantCoeff g0 = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [g0, PowerSeries.coeff_mk, Nat.zero_le, ite_true]
    apply he
    rw [hpn 0 (Nat.zero_le _), PowerSeries.coeff_zero_eq_constantCoeff_apply, hU0, map_one]
  have hunit : IsUnit g0 :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hg00]; exact isUnit_one)
  refine ⟨hunit.unit, hg00, fun n hn => ?_⟩
  change e (PowerSeries.coeff n g0) = _
  simp only [g0, PowerSeries.coeff_mk, hn, ↓reduceIte]
  exact hpn n hn

/-- **The upper inclusions of a spanning head.**  The hypotheses are those of
`pair_residue_series_eq`, with `U` and `U'` the exterior gauges of the boards `Lb`, `Lb'` of the two
readings (each with the cut after its first window).  `hnzC`, `hnzT`: the creation and terminal
coefficients at the seats of the head are nonzero. -/
theorem pair_head_upper {w : ℕ} (hw : 0 < w) {J : Type*} [Fintype J] [DecidableEq J]
    (rows cols : (J ⊕ Unit) ↪ Fin (w + 1)) (hr : rows (Sum.inr ()) = Fin.last w)
    (hc : cols (Sum.inr ()) = 0)
    {Lwin : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    {Cset Iset : Finset (Fin (w + 1))}
    (hL : IsPaddedInverse (mulMat w jtSeries) Lwin Cset Iset)
    (hrows : Iset = Finset.univ.map rows) (hcols : Cset = Finset.univ.map cols)
    (hproper : ((mulMat w jtSeries).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl)).det ≠ 0)
    {m : ℕ} {Lb : Matrix (Fin (m + 1)) (Fin (m + 1)) PhysicalCoframeField}
    {C I : Finset (Fin (m + 1))} (hLb : IsPaddedInverse (mulMat m jtSeries) Lb C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) (hwm : w + 1 ≤ m + 1) (hcut : IsCut Lb (w + 1))
    {m' : ℕ} {Lb' : Matrix (Fin (m' + 1)) (Fin (m' + 1)) PhysicalCoframeField}
    {C' I' : Finset (Fin (m' + 1))} (hLb' : IsPaddedInverse (mulMat m' jtSeries) Lb' C' I')
    (h0' : (0 : Fin (m' + 1)) ∉ C') (hwm' : w + 1 ≤ m' + 1) (hcut' : IsCut Lb' (w + 1))
    (hK : HeadResidueNative w
      (-(twoSided w (unitU m Lb jtSeries) Lwin *
        (mulMat w (unitU m Lb jtSeries)⁻¹ * mulMat w (unitU m' Lb' jtSeries)⁻¹))))
    (hnzC : ∀ B : Matrix J J (markedCapLowerField w),
      (Shields.toeplitzLower (lowerLetters w) (w + 1)).submatrix (rows ∘ Sum.inl)
        (cols ∘ Sum.inl) * B = 1 → ∀ i, creationCoeff (lowerLetters w) rows B i ≠ 0)
    (hnzT : ∀ B : Matrix J J (markedCapLowerField w),
      (Shields.toeplitzLower (lowerLetters w) (w + 1)).submatrix (rows ∘ Sum.inl)
        (cols ∘ Sum.inl) * B = 1 → ∀ j, terminalCoeff (lowerLetters w) cols B j ≠ 0) :
    (∀ (i : J) (hk : (cols (Sum.inl i) : ℕ) < m + 1),
      (⟨(cols (Sum.inl i) : ℕ), hk⟩ : Fin (m + 1)) ∈ C) ∧
    (∀ (j : J) (hk : w - (rows (Sum.inl j) : ℕ) < m' + 1),
      (⟨w - (rows (Sum.inl j) : ℕ), hk⟩ : Fin (m' + 1)) ∈ C') := by
  classical
  obtain ⟨g', hg'1, hg'⟩ := exists_gauge_lift hw hLb' h0' hwm' hcut'
  have hU' : PowerSeries.constantCoeff (unitU m' Lb' jtSeries) ≠ 0 := by
    rw [unitU_const hLb' h0']; exact one_ne_zero
  obtain ⟨α, B, g, hgag, hAB, hα, hcr, hct⟩ :=
    pair_residue_series_eq hw rows cols hr hc hL hrows hcols hproper hLb h0 hwm hcut hU' g' hg'1
      hg' hK
  constructor
  · intro i hk
    by_contra hkC
    have hk0 : (cols (Sum.inl i) : ℕ) ≠ 0 := by
      intro h
      have : cols (Sum.inl i) = cols (Sum.inr ()) := by rw [hc]; exact Fin.ext h
      exact Sum.inl_ne_inr (cols.injective this)
    have hkw : (cols (Sum.inl i) : ℕ) ≤ w := Nat.lt_succ_iff.mp (cols (Sum.inl i)).isLt
    have hz := evaluated_gauge_zero hw hLb g hgag α hk0 hkw hk hkC
    have hcoef := congrArg (fun p : Polynomial _ => p.coeff (cols (Sum.inl i) : ℕ)) hcr
    simp only [PowerSeries.coeff_trunc, ite_eq_left (Nat.lt_succ_iff.mpr hkw),
      PowerSeries.coeff_map] at hcoef
    have h1 := eval_coeff_headCreation_inl α (lowerLetters w) rows cols hr hc B i
    change (evalRingHom α) _ = _ at hcoef
    have h2 : (evalRingHom α) (PowerSeries.coeff (cols (Sum.inl i) : ℕ) (g : PowerSeries _)) = 0 :=
      hz
    rw [h2] at hcoef
    exact hnzC B hAB i (h1 ▸ hcoef)
  · intro j hk
    by_contra hkC
    have hs : (rows (Sum.inl j) : ℕ) ≠ w := by
      intro h
      have : rows (Sum.inl j) = rows (Sum.inr ()) := by rw [hr]; exact Fin.ext h
      exact Sum.inl_ne_inr (rows.injective this)
    have hsw : (rows (Sum.inl j) : ℕ) ≤ w := Nat.lt_succ_iff.mp (rows (Sum.inl j)).isLt
    have hk0 : w - (rows (Sum.inl j) : ℕ) ≠ 0 := by omega
    have hkw : w - (rows (Sum.inl j) : ℕ) ≤ w := Nat.sub_le _ _
    have hz := evaluated_gauge_zero hw hLb' g' hg' α hk0 hkw hk hkC
    have hcoef := congrArg (fun p : Polynomial _ => p.coeff (w - (rows (Sum.inl j) : ℕ))) hct
    simp only [PowerSeries.coeff_trunc, ite_eq_left (Nat.lt_succ_iff.mpr hkw),
      PowerSeries.coeff_map] at hcoef
    have hrev : ((rows (Sum.inl j)).rev : ℕ) = w - (rows (Sum.inl j) : ℕ) := by
      rw [Fin.val_rev]; omega
    have h1 := eval_coeff_headTerminal_inl α (lowerLetters w) rows cols hr hc B j
    rw [hrev] at h1
    change (evalRingHom α) _ = _ at hcoef
    have h2 : (evalRingHom α) (PowerSeries.coeff (w - (rows (Sum.inl j) : ℕ))
        (g' : PowerSeries _)) = 0 := hz
    rw [h2] at hcoef
    exact hnzT B hAB j (h1 ▸ hcoef)

end SkewRestorationClock.Compensation
