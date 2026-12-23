/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairLower.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairIncl

/-!
# `lem:native-pair`: the lower inclusions of a spanning head from the evaluated coframes

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, proof): "Compare the full labeled supports \((Y,1-X)\), [...].  The evaluated
coframe puts the spanning head inside the initial support of \(K\) in that read."

The labeled support carries the rows through the second series `V = H U` of the coframe: `V`
vanishes at the proper rows of a board (`coeff_valueV_of_mem`) and, for the connected head, is
nonzero at every other seat strictly between `0` and `w`.  If the head's creation column at the pole
equals the evaluated exterior gauge of the board, the product of the evaluated heat series
`Hpole α` with it equals `V` of the board at the pole, so it vanishes at the initial rows; a head
with a row missing there would have a nonzero `V`.

* `Hpole α`: the heat series with its degree-`w` letter replaced by the pole `α`.
* `evaluated_V_zero`: for a unit lift `g` of the gauge `U` of a board, `Hpole α * ρ(g)` vanishes in
  degree `k ≤ w` at every input flag `k` of the board.
* `pair_head_lower`: with the coefficients of `Hpole α * ρ(headCreation)` nonzero at the seats of
  `(0, w)` that are not row seats (`hnzV`) every input flag `k` of the board with `0 < k < w` is a
  row seat of the head; with the coefficients of `Hpole α * ρ(headTerminal)` nonzero in the degrees
  `d` whose reflection `w - d` is not a column seat (`hnzW`), every input flag `d` of the other
  reading's board with `0 < d < w` has `w - d` a column seat of the head.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction

/-- **The heat series with its degree-`w` letter set to the pole.** -/
noncomputable def Hpole (w : ℕ) (α : markedCapLowerField w) : PowerSeries (markedCapLowerField w) :=
  PowerSeries.mk fun j => if j = w then α else lowerLetters w j

/-- **`V = H U` of a board at the pole**: `Hpole α * ρ(g)` vanishes in degree `k ≤ w` at an input
flag `k` of the board. -/
theorem evaluated_V_zero {w m : ℕ} (hw : 0 < w)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) PhysicalCoframeField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (g : (PowerSeries (markedCapLowerField w)[X])ˣ)
    (hg : ∀ n ≤ w, markedCapRawEval w (PowerSeries.coeff n (g : PowerSeries _)) =
      PowerSeries.coeff n (unitU m L jtSeries))
    (α : markedCapLowerField w) {k : ℕ} (hkw : k ≤ w) (hkm : k < m + 1)
    (hkI : (⟨k, hkm⟩ : Fin (m + 1)) ∈ I) :
    PowerSeries.coeff k (Hpole w α * PowerSeries.map (evalRingHom α) (g : PowerSeries _)) = 0 := by
  classical
  let e := markedCapRawEval w
  have he : Function.Injective e := marked_cap_raw_eval_injective hw
  let Hl : PowerSeries (markedCapLowerField w)[X] :=
    PowerSeries.mk fun j => if j = w then Polynomial.X else Polynomial.C (lowerLetters w j)
  have hHl : ∀ n ≤ w, e (PowerSeries.coeff n Hl) = PowerSeries.coeff n jtSeries := by
    intro n hn
    simp only [Hl, PowerSeries.coeff_mk]
    by_cases hnw : n = w
    · subst hnw
      simp [e, markedCapRawEval, coeff_jtSeries_eq_letter]
    · have hlt : n < w := lt_of_le_of_ne hn hnw
      simp only [hnw, ↓reduceIte]
      have hCe : e (Polynomial.C (lowerLetters w n)) = ((lowerLetters w n :
          markedCapLowerField w) : PhysicalCoframeField) := by simp [e, markedCapRawEval]
      rw [hCe]
      exact coe_lowerLetters hlt
  have hprod : e (PowerSeries.coeff k (Hl * (g : PowerSeries _))) =
      PowerSeries.coeff k (jtSeries * unitU m L jtSeries) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hp1 : p.1 ≤ k := by omega
    have hp2 : p.2 ≤ k := by omega
    rw [map_mul, hHl _ (hp1.trans hkw), hg _ (hp2.trans hkw)]
  have hV : PowerSeries.coeff k (jtSeries * unitU m L jtSeries) = 0 := by
    have := coeff_valueV_of_mem hL hkI
    simpa [valueV, coeffVec] using this
  have h0 : PowerSeries.coeff k (Hl * (g : PowerSeries _)) = 0 :=
    he (by rw [hprod, hV, map_zero])
  have hmap : PowerSeries.map (evalRingHom α) Hl = Hpole w α := by
    ext n
    simp only [PowerSeries.coeff_map, Hl, Hpole, PowerSeries.coeff_mk]
    split_ifs <;> simp
  have := congrArg (fun p : (markedCapLowerField w)[X] => (evalRingHom α) p) h0
  rw [← hmap, ← map_mul, PowerSeries.coeff_map] at *
  simpa using this

/-- Equal truncations through degree `w` of two series give equal coefficients of their products
with a fixed series, through degree `w`. -/
theorem coeff_mul_eq_of_trunc_eq {R : Type*} [CommRing R] {w k : ℕ} (hk : k ≤ w)
    (F : PowerSeries R) {a b : PowerSeries R}
    (h : PowerSeries.trunc (w + 1) a = PowerSeries.trunc (w + 1) b) :
    PowerSeries.coeff k (F * a) = PowerSeries.coeff k (F * b) := by
  have h1 : PowerSeries.trunc (w + 1) (F * a) = PowerSeries.trunc (w + 1) (F * b) := by
    rw [← PowerSeries.trunc_mul_trunc, h, PowerSeries.trunc_mul_trunc]
  have h2 := congrArg (fun p : Polynomial R => p.coeff k) h1
  simpa only [PowerSeries.coeff_trunc, ite_eq_left (Nat.lt_succ_iff.mpr hk)] using h2

/-- **The lower inclusions of a spanning head.**  The hypotheses are those of `pair_head_upper`
(the second board `Lb'` with the cut after its first window), and the coefficients of the
product of `Hpole α` with the evaluated creation column (resp. terminal row) are nonzero at the
seats that are not seats of the head:

* `hnzV`: in degree `k`, `0 < k < w`, `k` not a row seat;
* `hnzW`: in degree `d`, `0 < d < w`, `w - d` not a column seat.

Then every input flag `k`, `0 < k < w`, of the board `Lb` is a row seat of the head, and for every
input flag `d`, `0 < d < w`, of the board `Lb'` the seat `w - d` is a column seat of the head. -/
theorem pair_head_lower {w : ℕ} (hw : 0 < w) {J : Type*} [Fintype J] [DecidableEq J]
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
    (hnzV : ∀ B : Matrix J J (markedCapLowerField w),
      (Shields.toeplitzLower (lowerLetters w) (w + 1)).submatrix (rows ∘ Sum.inl)
        (cols ∘ Sum.inl) * B = 1 →
      ∀ k : Fin (w + 1), 0 < (k : ℕ) → (k : ℕ) < w → k ∉ Set.range rows →
        PowerSeries.coeff (k : ℕ) (Hpole w (liveSchurRoot (lowerLetters w) rows cols B) *
          PowerSeries.map (evalRingHom (liveSchurRoot (lowerLetters w) rows cols B))
            (headCreation (lowerLetters w) rows cols B)) ≠ 0)
    (hnzW : ∀ B : Matrix J J (markedCapLowerField w),
      (Shields.toeplitzLower (lowerLetters w) (w + 1)).submatrix (rows ∘ Sum.inl)
        (cols ∘ Sum.inl) * B = 1 →
      ∀ d : ℕ, 0 < d → d < w → (⟨w - d, by omega⟩ : Fin (w + 1)) ∉ Set.range cols →
        PowerSeries.coeff d (Hpole w (liveSchurRoot (lowerLetters w) rows cols B) *
          PowerSeries.map (evalRingHom (liveSchurRoot (lowerLetters w) rows cols B))
            (headTerminal (lowerLetters w) rows cols B)) ≠ 0) :
    (∀ (k : ℕ) (hk0 : 0 < k) (hkw : k < w) (hkm : k < m + 1),
      (⟨k, hkm⟩ : Fin (m + 1)) ∈ I → (⟨k, by omega⟩ : Fin (w + 1)) ∈ Set.range rows) ∧
    (∀ (d : ℕ) (hd0 : 0 < d) (hdw : d < w) (hdm : d < m' + 1),
      (⟨d, hdm⟩ : Fin (m' + 1)) ∈ I' → (⟨w - d, by omega⟩ : Fin (w + 1)) ∈ Set.range cols) := by
  classical
  obtain ⟨g', hg'1, hg'⟩ := exists_gauge_lift hw hLb' h0' hwm' hcut'
  have hU' : PowerSeries.constantCoeff (unitU m' Lb' jtSeries) ≠ 0 := by
    rw [unitU_const hLb' h0']; exact one_ne_zero
  obtain ⟨α, B, g, hgag, hAB, hα, hcr, hct⟩ :=
    pair_residue_series_eq hw rows cols hr hc hL hrows hcols hproper hLb h0 hwm hcut hU' g' hg'1
      hg' hK
  constructor
  · intro k hk0 hkw hkm hkI
    by_contra hnot
    have hV := evaluated_V_zero hw hLb g hgag α hkw.le hkm hkI
    rw [← coeff_mul_eq_of_trunc_eq hkw.le (Hpole w α) hcr] at hV
    exact hnzV B hAB ⟨k, by omega⟩ hk0 hkw hnot (hα ▸ hV)
  · intro d hd0 hdw hdm hdI
    by_contra hnot
    have hV := evaluated_V_zero hw hLb' g' hg' α hdw.le hdm hdI
    rw [← coeff_mul_eq_of_trunc_eq hdw.le (Hpole w α) hct] at hV
    exact hnzW B hAB d hd0 hdw hnot (hα ▸ hV)

end SkewRestorationClock.Compensation
