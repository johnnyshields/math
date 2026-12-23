-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/HorizonTransfer.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/HorizonTransfer.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/HorizonTransfer.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.HorizonLists

/-!
# Window vectors of the source as projections of the return setups

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `eq:cap-high`, `lem:sum-horizon`): the weighted return solutions at the
two horizons `q` and `p + q` are one vector.

A vector indexed by the source rows of a return window solves the window system exactly when its
relative reading `xiRel` (indexed by the position in the window) is a projection of the
corresponding `ProjSetup` (`xi_isProj`, `eta_isProj`), the converse of `xiU_system`,
`etaU_system`.  The projection is unique (`proj_unique`), so two window vectors with the same
relative system have the same relative reading, and the constant coefficient of the polynomial
`x_R`, `y_L` is that reading at the top position (`capXNu_coeff_zero`, `capYNu_coeff_zero`).  The
heads of the first-window coframes of degree `< a` do not depend on `a`
(`leftBase_coeff_congr`, `rightBase_coeff_congr`), so the weighted right-hand sides at two horizons
agree (`obsReadNu_congr`).

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing Finset HahnSeries

/-! ### Heads of the first-window coframes -/

section Heads

variable {n : ℕ} (I C : Fin n → ℤ) (N : ℤ)

theorem leftBase_coeff_congr (hI : ∀ i, I i ≤ N) {a1 a2 : ℤ} {e : ℕ} (h1 : (e : ℤ) < a1)
    (h2 : (e : ℤ) < a2) :
    (leftBase I C N a1).coeff e = (leftBase I C N a2).coeff e := by
  have key : ∀ a : ℤ, (e : ℤ) < a →
      (∑ i ∈ univ.filter (fun i => N - a < I i),
        (Polynomial.C (srcV I C N i) * Polynomial.X ^ (N - I i).toNat).coeff e) =
      ∑ i, if (N - I i).toNat = e then srcV I C N i else 0 := by
    intro a ha
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    have := hI i
    by_cases h : (N - I i).toNat = e
    · have hlt : N - a < I i := by omega
      rw [if_pos hlt, if_pos h.symm, if_pos h]
    · rw [if_neg h]
      by_cases hlt : N - a < I i
      · rw [if_pos hlt, if_neg (fun h' => h h'.symm)]
      · rw [if_neg hlt]
  unfold leftBase
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.finsetSum_coeff,
    Polynomial.finsetSum_coeff, key a1 h1, key a2 h2]

theorem rightBase_coeff_congr (hC : ∀ j, 0 ≤ C j) {a1 a2 : ℤ} {e : ℕ} (h1 : (e : ℤ) < a1)
    (h2 : (e : ℤ) < a2) :
    (rightBase I C a1).coeff e = (rightBase I C a2).coeff e := by
  have key : ∀ a : ℤ, (e : ℤ) < a →
      (∑ j ∈ univ.filter (fun j => C j < a),
        (Polynomial.C (srcU I C j) * Polynomial.X ^ (C j).toNat).coeff e) =
      ∑ j, if (C j).toNat = e then srcU I C j else 0 := by
    intro a ha
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    have := hC j
    by_cases h : (C j).toNat = e
    · have hlt : C j < a := by omega
      rw [if_pos hlt, if_pos h.symm, if_pos h]
    · rw [if_neg h]
      by_cases hlt : C j < a
      · rw [if_pos hlt, if_neg (fun h' => h h'.symm)]
      · rw [if_neg hlt]
  unfold rightBase
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.finsetSum_coeff,
    Polynomial.finsetSum_coeff, key a1 h1, key a2 h2]

/-- The constant coefficient of the first-window left coframe is one. -/
theorem leftBase_coeff_zero (hI : ∀ i, I i < N) (a : ℤ) : (leftBase I C N a).coeff 0 = 1 := by
  unfold leftBase
  rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_one_zero,
    Finset.sum_eq_zero, sub_zero]
  intro i _
  rw [Polynomial.coeff_C_mul_X_pow, if_neg]
  have := hI i
  omega

/-- The constant coefficient of the first-window right coframe is one. -/
theorem rightBase_coeff_zero (hC : ∀ j, 1 ≤ C j) (a : ℤ) : (rightBase I C a).coeff 0 = 1 := by
  unfold rightBase
  rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_one_zero,
    Finset.sum_eq_zero, sub_zero]
  intro j _
  rw [Polynomial.coeff_C_mul_X_pow, if_neg]
  have := hC j
  omega

end Heads

theorem readNu_congr (P Q : Polynomial (HahnSeries ℤ LamK)) {k : ℤ} (hk : 0 ≤ k)
    (h : ∀ e : ℕ, (e : ℤ) ≤ k → P.coeff e = Q.coeff e) : readNu P k = readNu Q k := by
  unfold readNu readGen
  refine Finset.sum_congr rfl fun e he => ?_
  have : (e : ℤ) ≤ k := by
    have := Finset.mem_range.mp he
    omega
  rw [h e this]

theorem leftBase_map_coeff_congr {n : ℕ} (I C : Fin n → ℤ) (N : ℤ) (hI : ∀ i, I i ≤ N) {a1 a2 : ℤ}
    {e : ℕ} (h1 : (e : ℤ) < a1) (h2 : (e : ℤ) < a2) :
    ((leftBase I C N a1).map nuScaleK).coeff e = ((leftBase I C N a2).map nuScaleK).coeff e := by
  rw [Polynomial.coeff_map, Polynomial.coeff_map, leftBase_coeff_congr I C N hI h1 h2]

theorem rightBase_map_coeff_congr {n : ℕ} (I C : Fin n → ℤ) (hC : ∀ j, 0 ≤ C j) {a1 a2 : ℤ}
    {e : ℕ} (h1 : (e : ℤ) < a1) (h2 : (e : ℤ) < a2) :
    ((rightBase I C a1).map nuScaleK).coeff e = ((rightBase I C a2).map nuScaleK).coeff e := by
  rw [Polynomial.coeff_map, Polynomial.coeff_map, rightBase_coeff_congr I C hC h1 h2]

theorem obsReadNu_congr (lam : ℚ) (P Q : Polynomial (HahnSeries ℤ LamK)) {k : ℤ} (hk : 0 ≤ k)
    (h : ∀ e : ℕ, (e : ℤ) ≤ k → P.coeff e = Q.coeff e) : obsReadNu lam P k = obsReadNu lam Q k := by
  unfold obsReadNu
  refine Finset.sum_congr rfl fun e he => ?_
  have : (e : ℤ) ≤ k := by
    have := Finset.mem_range.mp he
    omega
  rw [h e this]

/-! ### Window vectors as projections -/

section Transfer

variable {S : Diagram} (hS : IsConnectedSkew S)

/-- The relative reading of a vector indexed by the source rows of the window `[a, m]`. -/
noncomputable def xiRel (S : Diagram) (a m : ℤ) (ξ : Fin (cellProfile S).1 → HahnSeries ℤ LamK) :
    ℤ → HahnSeries ℤ LamK := fun x =>
  ∑ i ∈ Finset.univ.filter (fun i => srcRows S i ≤ m ∧ ¬ srcRows S i < a),
    if srcRows S i - a = x then ξ i else 0

/-- The relative reading of a vector indexed by the source columns of the window `[q, q + c]`,
reflected: the column at `q + t` sits at the position `c - t`. -/
noncomputable def etaRel (S : Diagram) (c q : ℤ) (η : Fin (cellProfile S).1 → HahnSeries ℤ LamK) :
    ℤ → HahnSeries ℤ LamK := fun x =>
  ∑ j ∈ Finset.univ.filter (fun j => q ≤ srcCols S j ∧ srcCols S j ≤ q + c),
    if c - (srcCols S j - q) = x then η j else 0

include hS

/-- **A solution of the right window system is a projection of the return setup.** -/
theorem xi_isProj (R : ProjSetup) (a m : ℤ) (v : ℤ → HahnSeries ℤ LamK)
    (ξ : Fin (cellProfile S).1 → HahnSeries ℤ LamK)
    (hrows : R.I₀ ∪ R.Z = window (flagI S) a m a) (hcols : R.C₀ ∪ R.Z = window (flagC S) a m a)
    (hsys : ∀ j, (srcCols S j ≤ m ∧ ¬ srcCols S j < a) →
      ∑ i ∈ Finset.univ.filter (fun i => srcRows S i ≤ m ∧ ¬ srcRows S i < a),
        hnu (srcRows S i - srcCols S j) * ξ i = v (srcCols S j - a)) :
    R.IsProj v (xiRel S a m ξ) := by
  refine ⟨fun x hx => ?_, fun j hj => ?_⟩
  · unfold xiRel
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := (Finset.mem_filter.mp hi).2
    rw [if_neg]
    intro h
    apply hx
    rw [hrows, ← h]
    exact srcRows_sub_mem_window hS a m i (by omega) hi'.1
  · rw [hcols, mem_window, flagC_eq_image hS, Finset.mem_image] at hj
    obtain ⟨⟨j', -, hj'⟩, h1, h2⟩ := hj
    have hv := hsys j' ⟨by omega, by omega⟩
    have e1 : v j = v (srcCols S j' - a) := by congr 1; omega
    rw [e1, ← hv]
    unfold xiRel
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := (Finset.mem_filter.mp hi).2
    rw [Finset.sum_eq_single (srcRows S i - a)]
    · rw [if_pos rfl, show srcRows S i - a - j = srcRows S i - srcCols S j' by omega]
      ring
    · intro x _ hx
      rw [if_neg (fun h => hx h.symm), zero_mul]
    · intro hn
      exfalso
      apply hn
      rw [hrows]
      exact srcRows_sub_mem_window hS a m i (by omega) hi'.1

/-- **A solution of the left window system is a projection of the reflected return setup.** -/
theorem eta_isProj (R : ProjSetup) (c q : ℤ) (v : ℤ → HahnSeries ℤ LamK)
    (η : Fin (cellProfile S).1 → HahnSeries ℤ LamK)
    (hrows : R.I₀ ∪ R.Z = (window (flagC S) q (q + c) q).map (ProjSetup.refl c))
    (hcols : R.C₀ ∪ R.Z = (window (flagI S) q (q + c) q).map (ProjSetup.refl c))
    (hsys : ∀ i, (q ≤ srcRows S i ∧ srcRows S i ≤ q + c) →
      ∑ j ∈ Finset.univ.filter (fun j => q ≤ srcCols S j ∧ srcCols S j ≤ q + c),
        hnu (srcRows S i - srcCols S j) * η j = v (c - (srcRows S i - q))) :
    R.IsProj v (etaRel S c q η) := by
  have memC : ∀ j : Fin (cellProfile S).1, q ≤ srcCols S j → srcCols S j ≤ q + c →
      c - (srcCols S j - q) ∈ R.I₀ ∪ R.Z := by
    intro j h1 h2
    rw [hrows, ProjSetup.mem_map_refl, sub_sub_cancel]
    exact srcCols_sub_mem_window hS q (q + c) j h1 h2
  refine ⟨fun x hx => ?_, fun j hj => ?_⟩
  · unfold etaRel
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := (Finset.mem_filter.mp hi).2
    rw [if_neg]
    intro h
    exact hx (h ▸ memC i hi'.1 hi'.2)
  · rw [hcols, ProjSetup.mem_map_refl, mem_window, flagI_eq_image hS, Finset.mem_image] at hj
    obtain ⟨⟨i', -, hi'⟩, h1, h2⟩ := hj
    have hv := hsys i' ⟨by omega, by omega⟩
    have e1 : v j = v (c - (srcRows S i' - q)) := by congr 1; omega
    rw [e1, ← hv]
    unfold etaRel
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := (Finset.mem_filter.mp hk).2
    rw [Finset.sum_eq_single (c - (srcCols S k - q))]
    · rw [if_pos rfl, show c - (srcCols S k - q) - j = srcRows S i' - srcCols S k by omega]
      ring
    · intro x _ hx
      rw [if_neg (fun h => hx h.symm), zero_mul]
    · intro hn
      exact absurd (memC k hk'.1 hk'.2) hn

omit hS in
/-- The constant coefficient of `x_R` is the relative reading at the top position. -/
theorem capXNu_coeff_zero (a m : ℤ) (ξ : Fin (cellProfile S).1 → HahnSeries ℤ LamK) :
    (capXNu (srcRows S) ξ a m).coeff 0 = xiRel S a m ξ (m - a) := by
  unfold capXNu xiRel
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := (Finset.mem_filter.mp hi).2
  rw [Polynomial.coeff_C_mul_X_pow]
  by_cases h : srcRows S i = m
  · rw [if_pos (by omega), if_pos (by omega)]
  · rw [if_neg (by omega), if_neg (by omega)]

omit hS in
/-- The constant coefficient of `y_L` is the relative reading at the top position. -/
theorem capYNu_coeff_zero (c q a m : ℤ) (hq : q = (span S : ℤ) - m) (hc : q + c = (span S : ℤ) - a)
    (η : Fin (cellProfile S).1 → HahnSeries ℤ LamK) :
    (capYNu (srcCols S) (span S : ℤ) η a m).coeff 0 = etaRel S c q η c := by
  unfold capYNu etaRel
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_congr (Finset.filter_congr fun j _ => (by omega :
    ((span S : ℤ) - m ≤ srcCols S j ∧ ¬ (span S : ℤ) - a < srcCols S j) ↔
      (q ≤ srcCols S j ∧ srcCols S j ≤ q + c))) fun _ _ => rfl]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := (Finset.mem_filter.mp hj).2
  rw [Polynomial.coeff_C_mul_X_pow]
  by_cases h : srcCols S j = q
  · rw [if_pos (by omega), if_pos (by omega)]
  · rw [if_neg (by omega), if_neg (by omega)]

omit hS in
/-- The projection of a residual is unique. -/
theorem proj_unique (R : ProjSetup) (hdet : R.A.det ≠ 0) {v y y' : ℤ → HahnSeries ℤ LamK}
    (h : R.IsProj v y) (h' : R.IsProj v y') : y' = y := by
  obtain ⟨y0, -, hp, hu, -⟩ := R.proj_exists hdet v
  rw [hu y' h', hu y h]

end Transfer

end SkewRibbonPeriod.Response
