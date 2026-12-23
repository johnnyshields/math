-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/CoreBridge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/CoreBridge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/CoreBridge.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.CapHighNu
import SkewRibbonPeriod.Main.Filter.TemplateBridge
import SkewRibbonPeriod.Response.WeightedLimit

/-!
# The cap residuals are the observer readings of the first-window coframes

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `eq:base-residuals`, `eq:cap-high`).

For the connected source `S`, the cap vector `leftCapVec S c` (the head of the left source solution)
has residual on the relative column `j ∈ [0, c)` equal to the unweighted reading
`readNu L⁰ (c - j) = ∑_{e ≤ c - j} h^ν_{c-j-e} L⁰_e` of the scaled first-window coframe `L⁰`
(`capResidual_leftCap`), and its weighted residual is the clocked reading at `λ = 0`
(`weightedResidual_leftCap`).  Hence a solution of the weighted return system
`obsReadNu λ L⁰` is the difference of the weighted and unweighted projections over the actual
return window, whatever solution the template supplies (`xi_eq_of_returnSystem`), and the
polynomial `x_R` of `cap_high_nu` is the corresponding difference of numerators
(`capXNu_eq_numer`).

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing Finset HahnSeries

/-! ### Readings -/

/-- The generalized reading `∑_{e ≤ k} wt(k - e) h^ν_{k-e} L_e`. -/
noncomputable def readGen (wt : ℤ → HahnSeries ℤ LamK) (L : Polynomial (HahnSeries ℤ LamK))
    (k : ℤ) : HahnSeries ℤ LamK :=
  ∑ e ∈ range (k.toNat + 1), (wt (k - e) * hnu (k - e)) * L.coeff e

/-- The unweighted reading `∑_{e ≤ k} h^ν_{k-e} L_e`. -/
noncomputable def readNu (L : Polynomial (HahnSeries ℤ LamK)) (k : ℤ) : HahnSeries ℤ LamK :=
  readGen (fun _ => 1) L k

theorem obsReadNu_zero_eq (L : Polynomial (HahnSeries ℤ LamK)) (k : ℤ) :
    obsReadNu 0 L k = readGen (fun z => ((z : ℤ) : HahnSeries ℤ LamK)) L k := by
  unfold obsReadNu readGen
  refine Finset.sum_congr rfl fun e _ => ?_
  push_cast
  ring

theorem obsReadNu_split (lam : ℚ) (L : Polynomial (HahnSeries ℤ LamK)) (k : ℤ) :
    obsReadNu lam L k = obsReadNu 0 L k - (lam : HahnSeries ℤ LamK) * readNu L k := by
  unfold obsReadNu readNu readGen
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  push_cast
  ring

section Left

variable {n : ℕ} (I C : Fin n → ℤ) (N : ℤ)

/-- **The reading of the scaled first-window left coframe at a nonnegative slot.** -/
theorem readGen_leftBase (wt : ℤ → HahnSeries ℤ LamK) (hI : ∀ i, I i ≤ N) (a : ℤ) {k : ℤ}
    (hk : 0 ≤ k) :
    readGen wt ((leftBase I C N a).map nuScaleK) k = wt k * hnu k -
      ∑ i ∈ univ.filter (fun i => N - a < I i ∧ N - I i ≤ k),
        (wt (k - (N - I i)) * hnu (k - (N - I i))) * nuScaleK (srcV I C N i) := by
  unfold readGen leftBase
  simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_sum,
    Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_monomial,
    Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial]
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro e _ he
      simp [he]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [Finset.sum_comm]
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : N - a < I i
    · have hd : (((N - I i).toNat : ℕ) : ℤ) = N - I i := by have := hI i; omega
      rw [if_pos h1]
      by_cases h2 : N - I i ≤ k
      · rw [if_pos ⟨h1, h2⟩, Finset.sum_eq_single ((N - I i).toNat)]
        · rw [if_pos rfl, hd]
        · intro e _ he
          simp [Ne.symm he]
        · intro h
          exact absurd (Finset.mem_range.mpr (by omega)) h
      · rw [if_neg (fun h => h2 h.2)]
        refine Finset.sum_eq_zero fun e he => ?_
        have : (N - I i).toNat ≠ e := by
          have := Finset.mem_range.mp he
          omega
        simp [this]
    · rw [if_neg h1, if_neg (fun h => h1 h.1)]

end Left

section Right

variable {n : ℕ} (I C : Fin n → ℤ) (N : ℤ)

/-- **The reading of the scaled first-window right coframe at a nonnegative slot.** -/
theorem readGen_rightBase (wt : ℤ → HahnSeries ℤ LamK) (hC : ∀ j, 0 ≤ C j) (a : ℤ) {k : ℤ}
    (hk : 0 ≤ k) :
    readGen wt ((rightBase I C a).map nuScaleK) k = wt k * hnu k -
      ∑ j ∈ univ.filter (fun j => C j < a ∧ C j ≤ k),
        (wt (k - C j) * hnu (k - C j)) * nuScaleK (srcU I C j) := by
  unfold readGen rightBase
  simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_sum,
    Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_monomial,
    Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial]
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro e _ he
      simp [he]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [Finset.sum_comm]
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : C j < a
    · have hd : (((C j).toNat : ℕ) : ℤ) = C j := by have := hC j; omega
      rw [if_pos h1]
      by_cases h2 : C j ≤ k
      · rw [if_pos ⟨h1, h2⟩, Finset.sum_eq_single ((C j).toNat)]
        · rw [if_pos rfl, hd]
        · intro e _ he
          simp [Ne.symm he]
        · intro h
          exact absurd (Finset.mem_range.mpr (by omega)) h
      · rw [if_neg (fun h => h2 h.2)]
        refine Finset.sum_eq_zero fun e he => ?_
        have : (C j).toNat ≠ e := by
          have := Finset.mem_range.mp he
          omega
        simp [this]
    · rw [if_neg h1, if_neg (fun h => h1 h.1)]

end Right

/-! ### The return windows -/

section Window

variable {S : Diagram} (hS : IsConnectedSkew S)

include hS

/-- Reindexing a sum over a row window by the source rows. -/
theorem sum_window_rows (a m : ℤ) {M : Type*} [AddCommMonoid M] (G : ℤ → M) :
    ∑ x ∈ window (flagI S) a m a, G x =
      ∑ i ∈ Finset.univ.filter (fun i => a ≤ srcRows S i ∧ srcRows S i ≤ m),
        G (srcRows S i - a) := by
  have e : window (flagI S) a m a = (Finset.univ.filter
      (fun i => a ≤ srcRows S i ∧ srcRows S i ≤ m)).image (fun i => srcRows S i - a) := by
    ext x
    rw [Finset.mem_image, mem_window]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [flagI_eq_image hS, Finset.mem_image] at h1
      obtain ⟨i, -, hi⟩ := h1
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      have hi := (Finset.mem_filter.mp hi).2
      refine ⟨?_, by omega, by omega⟩
      rw [flagI_eq_image hS, Finset.mem_image]
      exact ⟨i, Finset.mem_univ _, by ring⟩
  rw [e, Finset.sum_image]
  intro i _ j _ h
  exact srcRows_injective hS (by simpa using h)

/-- Reindexing a sum over a column window by the source columns. -/
theorem sum_window_cols (a m : ℤ) {M : Type*} [AddCommMonoid M] (G : ℤ → M) :
    ∑ x ∈ window (flagC S) a m a, G x =
      ∑ i ∈ Finset.univ.filter (fun i => a ≤ srcCols S i ∧ srcCols S i ≤ m),
        G (srcCols S i - a) := by
  have e : window (flagC S) a m a = (Finset.univ.filter
      (fun i => a ≤ srcCols S i ∧ srcCols S i ≤ m)).image (fun i => srcCols S i - a) := by
    ext x
    rw [Finset.mem_image, mem_window]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [flagC_eq_image hS, Finset.mem_image] at h1
      obtain ⟨i, -, hi⟩ := h1
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      have hi := (Finset.mem_filter.mp hi).2
      refine ⟨?_, by omega, by omega⟩
      rw [flagC_eq_image hS, Finset.mem_image]
      exact ⟨i, Finset.mem_univ _, by ring⟩
  rw [e, Finset.sum_image]
  intro i _ j _ h
  exact srcCols_injective hS (by simpa using h)

theorem srcCols_sub_mem_window (a m : ℤ) (j : Fin (cellProfile S).1) (h1 : a ≤ srcCols S j)
    (h2 : srcCols S j ≤ m) : srcCols S j - a ∈ window (flagC S) a m a := by
  rw [mem_window]
  refine ⟨?_, by omega, by omega⟩
  rw [flagC_eq_image hS, Finset.mem_image]
  exact ⟨j, Finset.mem_univ _, by ring⟩

theorem srcRows_sub_mem_window (a m : ℤ) (i : Fin (cellProfile S).1) (h1 : a ≤ srcRows S i)
    (h2 : srcRows S i ≤ m) : srcRows S i - a ∈ window (flagI S) a m a := by
  rw [mem_window]
  refine ⟨?_, by omega, by omega⟩
  rw [flagI_eq_image hS, Finset.mem_image]
  exact ⟨i, Finset.mem_univ _, by ring⟩

end Window

/-! ### The unweighted return solutions -/

section Unweighted

variable {S : Diagram} (hS : IsConnectedSkew S)

include hS

/-- The vector `ξ^u` of the unweighted right return solution: the projection `yR` read at the
source rows of the window `[a, m]`. -/
noncomputable def xiU (S : Diagram) (a m : ℤ) (yR : ℤ → HahnSeries ℤ LamK) :
    Fin (cellProfile S).1 → HahnSeries ℤ LamK :=
  fun i => if a ≤ srcRows S i ∧ srcRows S i ≤ m then yR (srcRows S i - a) else 0

/-- The vector `η^u` of the unweighted left return solution: the projection `yLR` of the
reflected template read at the reflected columns of the window `[q, q + c]`. -/
noncomputable def etaU (S : Diagram) (c q : ℤ) (yLR : ℤ → HahnSeries ℤ LamK) :
    Fin (cellProfile S).1 → HahnSeries ℤ LamK :=
  fun j => if q ≤ srcCols S j ∧ srcCols S j ≤ q + c then yLR (c - (srcCols S j - q)) else 0

/-- **The projection against a window system solves the unweighted return system of the
source.**  If `yR` projects `v` over the row window and column window `[a, m]`, then `xiU yR`
solves `∑_i h^ν_{I_i - C_j} ξ_i = v(C_j - a)` on the source columns of the window. -/
theorem xiU_system (R : ProjSetup) (a m : ℤ) (v yR : ℤ → HahnSeries ℤ LamK)
    (hR : R.IsProj v yR) (hrows : R.I₀ ∪ R.Z = window (flagI S) a m a)
    (hcols : R.C₀ ∪ R.Z = window (flagC S) a m a) (j : Fin (cellProfile S).1)
    (hj : srcCols S j ≤ m ∧ ¬ srcCols S j < a) :
    ∑ i ∈ Finset.univ.filter (fun i => srcRows S i ≤ m ∧ ¬ srcRows S i < a),
        hnu (srcRows S i - srcCols S j) * xiU S a m yR i = v (srcCols S j - a) := by
  have hmem : srcCols S j - a ∈ R.C₀ ∪ R.Z := by
    rw [hcols]; exact srcCols_sub_mem_window hS a m j (by omega) hj.1
  have h := hR.2 _ hmem
  rw [hrows, sum_window_rows hS a m] at h
  rw [← h]
  refine Finset.sum_congr (Finset.filter_congr fun i _ => by omega) fun i hi => ?_
  have hi' := (Finset.mem_filter.mp hi).2
  unfold xiU
  rw [if_pos ⟨by omega, by omega⟩, show srcRows S i - a - (srcCols S j - a) =
    srcRows S i - srcCols S j by ring]
  ring

/-- **The projection against a reflected window system solves the unweighted left return system of
the source.**  If `yLR` projects `v` over the reflected column window and row window `[q, q + c]`,
then `etaU yLR` solves `∑_j h^ν_{I_i - C_j} η_j = v(c - (I_i - q))` on the source rows of the
window. -/
theorem etaU_system (R : ProjSetup) (c q : ℤ) (v yLR : ℤ → HahnSeries ℤ LamK)
    (hR : R.IsProj v yLR)
    (hrows : R.I₀ ∪ R.Z = (window (flagC S) q (q + c) q).map (ProjSetup.refl c))
    (hcols : R.C₀ ∪ R.Z = (window (flagI S) q (q + c) q).map (ProjSetup.refl c))
    (i : Fin (cellProfile S).1) (hi : q ≤ srcRows S i ∧ srcRows S i ≤ q + c) :
    ∑ j ∈ Finset.univ.filter (fun j => q ≤ srcCols S j ∧ srcCols S j ≤ q + c),
        hnu (srcRows S i - srcCols S j) * etaU S c q yLR j = v (c - (srcRows S i - q)) := by
  have hmem : c - (srcRows S i - q) ∈ R.C₀ ∪ R.Z := by
    rw [hcols, ProjSetup.mem_map_refl, sub_sub_cancel]
    exact srcRows_sub_mem_window hS q (q + c) i hi.1 hi.2
  have h := hR.2 _ hmem
  rw [hrows, Finset.sum_map, sum_window_cols hS q (q + c)] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := (Finset.mem_filter.mp hj).2
  unfold etaU
  rw [if_pos hj']
  simp only [ProjSetup.refl_apply]
  rw [show c - (srcCols S j - q) - (c - (srcRows S i - q)) = srcRows S i - srcCols S j by ring]
  ring

end Unweighted

/-! ### The numerators -/

section Numerators

variable {S : Diagram} (hS : IsConnectedSkew S)

include hS

omit hS in
theorem numer_eq_sum (R : ProjSetup) (c : ℤ) (y : ℤ → HahnSeries ℤ LamK) :
    R.numer c y = ∑ x ∈ R.I₀ ∪ R.Z, PowerSeries.monomial (c - x).toNat (y x) := by
  unfold ProjSetup.numer
  rw [Finset.sum_union R.hIZ,
    Finset.sum_coe_sort R.I₀ (fun x => PowerSeries.monomial (c - x).toNat (y x)),
    Finset.sum_coe_sort R.Z (fun x => PowerSeries.monomial (c - x).toNat (y x))]

/-- **The numerator of the right return projection is the polynomial `x_R^u`.** -/
theorem numer_coeff_xiU (R : ProjSetup) (c a m : ℤ) (hm : m = a + c) (yR : ℤ → HahnSeries ℤ LamK)
    (hrows : R.I₀ ∪ R.Z = window (flagI S) a m a) (s : ℕ) :
    PowerSeries.coeff s (R.numer c yR) =
      (capXNu (srcRows S) (xiU S a m yR) a m).coeff s := by
  rw [numer_eq_sum R c yR, hrows, sum_window_rows hS a m, map_sum]
  unfold capXNu
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_congr (Finset.filter_congr fun i _ => (by omega :
    (a ≤ srcRows S i ∧ srcRows S i ≤ m) ↔ (srcRows S i ≤ m ∧ ¬ srcRows S i < a))) fun _ _ => rfl]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := (Finset.mem_filter.mp hi).2
  have hx : xiU S a m yR i = yR (srcRows S i - a) := by
    unfold xiU; rw [if_pos ⟨by omega, by omega⟩]
  rw [PowerSeries.coeff_monomial, Polynomial.coeff_C_mul_X_pow, hx, show c - (srcRows S i - a) =
    m - srcRows S i by omega]

/-- **The numerator of the reflected return projection is the polynomial `y_L^u`.** -/
theorem numer_coeff_etaU (R : ProjSetup) (c q m : ℤ) (hm : m = (span S : ℤ) - q)
    (yLR : ℤ → HahnSeries ℤ LamK)
    (hrows : R.I₀ ∪ R.Z = (window (flagC S) q (q + c) q).map (ProjSetup.refl c)) (s : ℕ) :
    PowerSeries.coeff s (R.numer c yLR) =
      (capYNu (srcCols S) (span S : ℤ) (etaU S c q yLR) (m - c) m).coeff s := by
  rw [numer_eq_sum R c yLR, hrows, Finset.sum_map, sum_window_cols hS q (q + c), map_sum]
  unfold capYNu
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_congr (Finset.filter_congr fun i _ => (by omega :
    (q ≤ srcCols S i ∧ srcCols S i ≤ q + c) ↔
      ((span S : ℤ) - m ≤ srcCols S i ∧ ¬ (span S : ℤ) - (m - c) < srcCols S i))) fun _ _ => rfl]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := (Finset.mem_filter.mp hj).2
  simp only [ProjSetup.refl_apply]
  have hx : etaU S c q yLR j = yLR (c - (srcCols S j - q)) := by
    unfold etaU; rw [if_pos ⟨by omega, by omega⟩]
  rw [PowerSeries.coeff_monomial, Polynomial.coeff_C_mul_X_pow, hx, show c - (c - (srcCols S j - q)) =
    m - (span S : ℤ) + srcCols S j by omega]

end Numerators


/-! ### The upper cap residual -/

section UpperCap

open CapTemplate

variable {S : Diagram} (hS : IsConnectedSkew S)

include hS

omit hS in
/-- The rows of the anchored upper cap setup are the upper window `I_+` of the source. -/
theorem capSetup_rows_eq (T : CapTemplate) (hA : T.ActiveUp) (hc : T.c ∈ T.I₀)
    (hrows : T.capRows = Ucap S T.c) (hcS : T.c ≤ span S) :
    (capSetup T hA hc).I₀ ∪ (capSetup T hA hc).Z = Iplus S T.c := by
  have hcI : T.c ∉ Iplus S T.c := fun h => absurd (Iplus_range hcS h).2 (lt_irrefl _)
  have h1 := capRows_eq hc
  rw [hrows, Ucap] at h1
  have h2 := top_not_mem hc
  change T.capCoreRows ∪ T.unitSet = Iplus S T.c
  ext x
  by_cases hx : x = T.c
  · subst hx; simp only [h2, hcI]
  · have := congrArg (fun A => x ∈ A) h1
    simp only [Finset.mem_insert, hx, false_or, eq_iff_iff] at this
    exact this.symm

/-- **The cap residual of the left source solution is the reading of the first-window left
coframe.**  At a relative column `j ∈ [0, c)`, with `a > c`, the residual of the cap vector
`leftCapVec S c` is `∑_{e ≤ c - j} h^ν_{c-j-e} L⁰_e`. -/
theorem capResidual_leftCap (T : CapTemplate) (hA : T.ActiveUp) (hc : T.c ∈ T.I₀)
    (hrows : T.capRows = Ucap S T.c) (hcS : T.c ≤ span S) (a : ℤ) (hca : T.c < a) {j : ℤ}
    (hj0 : 0 ≤ j) (hjc : j < T.c) :
    (capSetup T hA hc).capResidual T.c (leftCapVec S T.c) j =
      readNu ((leftBase (srcRows S) (srcCols S) (span S : ℤ) a).map nuScaleK) (T.c - j) := by
  unfold ProjSetup.capResidual
  rw [capSetup_rows_eq T hA hc hrows hcS, sum_Iplus_eq hS T.c]
  unfold readNu
  rw [readGen_leftBase (srcRows S) (srcCols S) (span S : ℤ) (fun _ => 1)
    (fun i => (srcRows_lt_span hS i).le) a (by omega : 0 ≤ T.c - j)]
  rw [hnu_of_ne (by omega : T.c - j ≠ 0)]
  simp only [one_mul]
  have key : ∑ i ∈ Finset.univ.filter (fun i => (span S : ℤ) - T.c ≤ srcRows S i),
        leftCapVec S T.c (srcRows S i - ((span S : ℤ) - T.c)) *
          hnu (srcRows S i - ((span S : ℤ) - T.c) - j) =
      -∑ i ∈ Finset.univ.filter
        (fun i => (span S : ℤ) - a < srcRows S i ∧ (span S : ℤ) - srcRows S i ≤ T.c - j),
        hnu (T.c - j - ((span S : ℤ) - srcRows S i)) *
          nuScaleK (srcV (srcRows S) (srcCols S) (span S : ℤ) i) := by
    rw [← Finset.sum_neg_distrib]
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter
        (fun i => (span S : ℤ) - a < srcRows S i ∧ (span S : ℤ) - srcRows S i ≤ T.c - j))]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := (Finset.mem_filter.mp hi).2
      rw [leftCapVec_of_row hS T.c i (by omega), show srcRows S i - ((span S : ℤ) - T.c) - j =
        T.c - j - ((span S : ℤ) - srcRows S i) by ring]
      ring
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
    · intro i hi hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at hi hn
      rw [leftCapVec_of_row hS T.c i hi, hnu_of_neg (by have := hn (by omega); omega)]
      ring
  rw [key]
  ring


omit hS in
/-- The rows of the reflected anchored cap setup are the reflected lower window `C_-`. -/
theorem capSetup_rows_eq_reflect (T : CapTemplate) (hA : T.reflectT.ActiveUp)
    (hc : T.reflectT.c ∈ T.reflectT.I₀) (hcols : T.lowCapCols = Vcap S T.c) :
    (capSetup T.reflectT hA hc).I₀ ∪ (capSetup T.reflectT hA hc).Z =
      (Cminus S T.c).map (ProjSetup.refl T.c) := by
  have hcc : T.reflectT.c = T.c := rfl
  have hcI : T.c ∉ (Cminus S T.c).map (ProjSetup.refl T.c) := by
    rw [ProjSetup.mem_map_refl]
    intro h
    have := (mem_flagC.mp (mem_window.mp h).1).1
    simp at this
  have h1 := capRows_eq hc
  rw [reflectT_capRows, hcols, Vcap, Finset.map_insert, ProjSetup.refl_apply, sub_zero] at h1
  have h2 := top_not_mem hc
  rw [hcc] at h2 h1
  change T.reflectT.capCoreRows ∪ T.reflectT.unitSet = _
  ext x
  by_cases hx : x = T.c
  · subst hx; simp only [h2, hcI]
  · have := congrArg (fun A => x ∈ A) h1
    simp only [Finset.mem_insert, hx, false_or, eq_iff_iff] at this
    exact this.symm

/-- **The cap residual of the right source solution is the reading of the first-window right
coframe.**  At a relative column `j ∈ [0, c)` of the reflected template, with `a > c`, the residual
of the cap vector `rightCapVec S c` is `∑_{e ≤ c - j} h^ν_{c-j-e} R⁰_e`. -/
theorem capResidual_rightCap (T : CapTemplate) (hA : T.reflectT.ActiveUp)
    (hc : T.reflectT.c ∈ T.reflectT.I₀) (hcols : T.lowCapCols = Vcap S T.c) (a : ℤ)
    (hca : T.c < a) {j : ℤ} (hj0 : 0 ≤ j) (hjc : j < T.c) :
    (capSetup T.reflectT hA hc).capResidual T.c (rightCapVec S T.c) j =
      readNu ((rightBase (srcRows S) (srcCols S) a).map nuScaleK) (T.c - j) := by
  unfold ProjSetup.capResidual
  have hcc : T.reflectT.c = T.c := rfl
  rw [capSetup_rows_eq_reflect T hA hc hcols, sum_Cminus_eq hS T.c]
  unfold readNu
  rw [readGen_rightBase (srcRows S) (srcCols S) (fun _ => 1)
    (fun j => (srcCols_pos hS j).trans' (by norm_num)) a (by omega : 0 ≤ T.c - j)]
  rw [hnu_of_ne (by omega : T.c - j ≠ 0)]
  simp only [one_mul]
  have key : ∑ i ∈ Finset.univ.filter (fun i => srcCols S i ≤ T.c),
        rightCapVec S T.c (T.c - srcCols S i) * hnu (T.c - srcCols S i - j) =
      -∑ i ∈ Finset.univ.filter (fun i => srcCols S i < a ∧ srcCols S i ≤ T.c - j),
        hnu (T.c - j - srcCols S i) * nuScaleK (srcU (srcRows S) (srcCols S) i) := by
    rw [← Finset.sum_neg_distrib]
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter
        (fun i => srcCols S i < a ∧ srcCols S i ≤ T.c - j))]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := (Finset.mem_filter.mp hi).2
      rw [rightCapVec_of_col hS T.c i (by omega), show T.c - srcCols S i - j =
        T.c - j - srcCols S i by ring]
      ring
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
    · intro i hi hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at hi hn
      rw [rightCapVec_of_col hS T.c i hi, hnu_of_neg (by have := hn (by omega); omega)]
      ring
  rw [key]
  ring

/-- **The unweighted right return solution of the template is `x_R^u`** (`eq:cap-high`).  For the
projection `yR` of the cap residual over the return window `[a, m]`, `m = a + c`, the vector
`xiU yR` solves the return system of the source against the readings of the first-window left
coframe `L⁰`. -/
theorem upper_core_bridge (T : CapTemplate) (hA : T.ActiveUp) (hc : T.c ∈ T.I₀)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u) (hrows : T.capRows = Ucap S T.c)
    (hcols : T.capCols = Cplus S T.c) (hcS : T.c ≤ span S) (a m : ℤ) (hm : m = a + T.c)
    (hca : T.c < a) (ZR : Finset ℤ) (hIZ : Disjoint T.I₀ ZR) (hCZ : Disjoint T.C₀ ZR)
    (hI : T.I₀ ∪ ZR = window (flagI S) a m a) (hC : T.C₀ ∪ ZR = window (flagC S) a m a)
    (hmC : T.c ∉ T.C₀ ∪ ZR) (y yR : ℤ → HahnSeries ℤ LamK)
    (hy : (capSetup T hA hc).IsProj (ProjSetup.capRhs T.c) y)
    (hyR : (coreSetup T ZR hIZ hCZ).IsProj ((capSetup T hA hc).capResidual T.c y) yR)
    (j : Fin (cellProfile S).1) (hj : srcCols S j ≤ m ∧ ¬ srcCols S j < a) :
    ∑ i ∈ Finset.univ.filter (fun i => srcRows S i ≤ m ∧ ¬ srcRows S i < a),
        hnu (srcRows S i - srcCols S j) * xiU S a m yR i =
      readNu ((leftBase (srcRows S) (srcCols S) (span S : ℤ) a).map nuScaleK)
        (m - srcCols S j) := by
  have hdet := capSetup_det_ne_zero T hA hc hU
  obtain ⟨y0, -, hu, -⟩ := (capSetup T hA hc).capVector_limit hdet T.c
  have hy0 : y = leftCapVec S T.c :=
    (hu y hy).trans (hu _ (leftCapVec_isProj hS T hA hc hrows hcols hcS a hca)).symm
  subst hy0
  rw [xiU_system hS (coreSetup T ZR hIZ hCZ) a m _ yR hyR hI hC j hj]
  have hmem : srcCols S j - a ∈ T.C₀ ∪ ZR := by
    rw [hC]; exact srcCols_sub_mem_window hS a m j (by omega) hj.1
  have hne : srcCols S j - a ≠ T.c := fun h => hmC (h ▸ hmem)
  rw [capResidual_leftCap hS T hA hc hrows hcS a hca (by omega) (by omega)]
  congr 1
  omega


/-- **The unweighted left return solution of the template is `y_L^u`** (`eq:cap-high`).  For the
projection `yLR` of the reflected cap residual over the reflected return window `[q, q + c]`, the
vector `etaU yLR` solves the return system of the source against the readings of the first-window
right coframe `R⁰`. -/
theorem lower_core_bridge (T : CapTemplate) (hA : T.reflectT.ActiveUp)
    (hc : T.reflectT.c ∈ T.reflectT.I₀)
    (hU : ∀ u, 0 ≤ u → u < T.reflectT.c → 1 ≤ T.reflectT.upperHeight u)
    (hcols : T.lowCapCols = Vcap S T.c) (hrows : T.lowCapRows = Iminus S T.c) (a q : ℤ)
    (hca : T.c < a) (ZL : Finset ℤ) (hIZ : Disjoint T.reflectT.I₀ ZL)
    (hCZ : Disjoint T.reflectT.C₀ ZL)
    (hI : T.reflectT.I₀ ∪ ZL = (window (flagC S) q (q + T.c) q).map (ProjSetup.refl T.c))
    (hC : T.reflectT.C₀ ∪ ZL = (window (flagI S) q (q + T.c) q).map (ProjSetup.refl T.c))
    (hmC : T.c ∉ T.reflectT.C₀ ∪ ZL) (y yLR : ℤ → HahnSeries ℤ LamK)
    (hy : (capSetup T.reflectT hA hc).IsProj (ProjSetup.capRhs T.c) y)
    (hyR : (coreSetup T.reflectT ZL hIZ hCZ).IsProj
      ((capSetup T.reflectT hA hc).capResidual T.c y) yLR)
    (i : Fin (cellProfile S).1) (hi : q ≤ srcRows S i ∧ srcRows S i ≤ q + T.c) :
    ∑ j ∈ Finset.univ.filter (fun j => q ≤ srcCols S j ∧ srcCols S j ≤ q + T.c),
        hnu (srcRows S i - srcCols S j) * etaU S T.c q yLR j =
      readNu ((rightBase (srcRows S) (srcCols S) a).map nuScaleK) (srcRows S i - q) := by
  have hdet := capSetup_det_ne_zero T.reflectT hA hc hU
  obtain ⟨y0, -, hu, -⟩ := (capSetup T.reflectT hA hc).capVector_limit hdet T.reflectT.c
  have hy0 : y = rightCapVec S T.c :=
    (hu y hy).trans (hu _ (rightCapVec_isProj hS T hA hc hcols hrows a hca)).symm
  subst hy0
  rw [etaU_system hS (coreSetup T.reflectT ZL hIZ hCZ) T.c q _ yLR hyR hI hC i hi]
  have hmem : T.c - (srcRows S i - q) ∈ T.reflectT.C₀ ∪ ZL := by
    rw [hC, ProjSetup.mem_map_refl, sub_sub_cancel]
    exact srcRows_sub_mem_window hS q (q + T.c) i hi.1 hi.2
  have hne : T.c - (srcRows S i - q) ≠ T.c := fun h => hmC (h ▸ hmem)
  have := capResidual_rightCap hS T hA hc hcols a hca (j := T.c - (srcRows S i - q))
    (by omega) (by omega)
  rw [this]
  congr 1
  omega


end UpperCap

/-! ### The split of the weighted solutions -/

section Split

variable {n : ℕ} (I C : Fin n → ℤ) (N : ℤ)

theorem capXNu_add_smul (ξ ξu : Fin n → HahnSeries ℤ LamK) (t : HahnSeries ℤ LamK) (a m : ℤ) :
    capXNu I (fun i => ξ i + t * ξu i) a m =
      capXNu I ξ a m + Polynomial.C t * capXNu I ξu a m := by
  unfold capXNu
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.C_add, Polynomial.C_mul]
  ring

theorem capYNu_add_smul (η ηu : Fin n → HahnSeries ℤ LamK) (t : HahnSeries ℤ LamK) (a m : ℤ) :
    capYNu C N (fun j => η j + t * ηu j) a m =
      capYNu C N η a m + Polynomial.C t * capYNu C N ηu a m := by
  unfold capYNu
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.C_add, Polynomial.C_mul]
  ring

/-- **The weighted solutions split as `ξ = ξ⁰ - λ ξ^u`** (`eq:cap-high`).  If `ξ`, `η` solve the
return systems against the clocked readings and `ξ^u`, `η^u` solve them against the unweighted
readings, then `ξ⁰ = ξ + λ ξ^u`, `η⁰ = η + λ η^u` solve them against the readings at `λ = 0`, and
the cap-high equations read `(m - s - λ)[z^s](R⁰L⁰) = [z^s](R⁰(x_R⁰ - λ x_R^u) +
L⁰(y_L⁰ - λ y_L^u))`. -/
theorem cap_high_split (a m : ℤ) (lam : ℚ) (ξ η ξu ηu : Fin n → HahnSeries ℤ LamK)
    (hξ : ∀ j, (C j ≤ m ∧ ¬ C j < a) →
      ∑ i ∈ univ.filter (fun i => I i ≤ m ∧ ¬ I i < a), hnu (I i - C j) * ξ i =
        obsReadNu lam ((leftBase I C N a).map nuScaleK) (m - C j))
    (hη : ∀ i, (N - m ≤ I i ∧ ¬ N - a < I i) →
      ∑ j ∈ univ.filter (fun j => N - m ≤ C j ∧ ¬ N - a < C j), hnu (I i - C j) * η j =
        obsReadNu lam ((rightBase I C a).map nuScaleK) (m - (N - I i)))
    (hs : ∀ s : ℕ, (s : ℤ) ≤ m - a →
      (((m - s : ℤ) : HahnSeries ℤ LamK) - (lam : HahnSeries ℤ LamK)) *
          ((rightBase I C a).map nuScaleK * (leftBase I C N a).map nuScaleK).coeff s =
        ((rightBase I C a).map nuScaleK * capXNu I ξ a m).coeff s +
          ((leftBase I C N a).map nuScaleK * capYNu C N η a m).coeff s)
    (hξu : ∀ j, (C j ≤ m ∧ ¬ C j < a) →
      ∑ i ∈ univ.filter (fun i => I i ≤ m ∧ ¬ I i < a), hnu (I i - C j) * ξu i =
        readNu ((leftBase I C N a).map nuScaleK) (m - C j))
    (hηu : ∀ i, (N - m ≤ I i ∧ ¬ N - a < I i) →
      ∑ j ∈ univ.filter (fun j => N - m ≤ C j ∧ ¬ N - a < C j), hnu (I i - C j) * ηu j =
        readNu ((rightBase I C a).map nuScaleK) (m - (N - I i))) :
    ∃ ξ0 η0 : Fin n → HahnSeries ℤ LamK,
      (∀ j, (C j ≤ m ∧ ¬ C j < a) →
        ∑ i ∈ univ.filter (fun i => I i ≤ m ∧ ¬ I i < a), hnu (I i - C j) * ξ0 i =
          obsReadNu 0 ((leftBase I C N a).map nuScaleK) (m - C j)) ∧
      (∀ i, (N - m ≤ I i ∧ ¬ N - a < I i) →
        ∑ j ∈ univ.filter (fun j => N - m ≤ C j ∧ ¬ N - a < C j), hnu (I i - C j) * η0 j =
          obsReadNu 0 ((rightBase I C a).map nuScaleK) (m - (N - I i))) ∧
      ∀ s : ℕ, (s : ℤ) ≤ m - a →
        (((m - s : ℤ) : HahnSeries ℤ LamK) - (lam : HahnSeries ℤ LamK)) *
            ((rightBase I C a).map nuScaleK * (leftBase I C N a).map nuScaleK).coeff s =
          ((rightBase I C a).map nuScaleK *
              (capXNu I ξ0 a m - Polynomial.C (lam : HahnSeries ℤ LamK) * capXNu I ξu a m)).coeff s +
            ((leftBase I C N a).map nuScaleK *
              (capYNu C N η0 a m - Polynomial.C (lam : HahnSeries ℤ LamK) * capYNu C N ηu a m)).coeff s := by
  refine ⟨fun i => ξ i + (lam : HahnSeries ℤ LamK) * ξu i,
    fun j => η j + (lam : HahnSeries ℤ LamK) * ηu j, fun j hj => ?_, fun i hi => ?_, fun s hsm => ?_⟩
  · have h1 := hξ j hj
    have h2 := hξu j hj
    rw [obsReadNu_split] at h1
    simp only [mul_add, Finset.sum_add_distrib]
    have e : ∑ i ∈ univ.filter (fun i => I i ≤ m ∧ ¬ I i < a),
        hnu (I i - C j) * ((lam : HahnSeries ℤ LamK) * ξu i) =
        (lam : HahnSeries ℤ LamK) * ∑ i ∈ univ.filter (fun i => I i ≤ m ∧ ¬ I i < a),
          hnu (I i - C j) * ξu i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, h1, h2]; ring
  · have h1 := hη i hi
    have h2 := hηu i hi
    rw [obsReadNu_split] at h1
    simp only [mul_add, Finset.sum_add_distrib]
    have e : ∑ j ∈ univ.filter (fun j => N - m ≤ C j ∧ ¬ N - a < C j),
        hnu (I i - C j) * ((lam : HahnSeries ℤ LamK) * ηu j) =
        (lam : HahnSeries ℤ LamK) * ∑ j ∈ univ.filter (fun j => N - m ≤ C j ∧ ¬ N - a < C j),
          hnu (I i - C j) * ηu j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, h1, h2]; ring
  · have e : ∀ X Y : Polynomial (HahnSeries ℤ LamK), X + Y - Y = X := fun X Y => by ring
    rw [capXNu_add_smul, capYNu_add_smul, e, e]
    exact hs s hsm

end Split

end SkewRibbonPeriod.Response
