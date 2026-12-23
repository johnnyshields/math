/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleGridPlaced
import SkewRestorationBash.Exit.SingleContext
import SkewRestorationBash.Exit.RibbonOrdinaryAsymFlagWords
import SkewRestorationBash.Exit.CellsSourceStarts
import SkewRestorationBash.Exit.MultiplePacked

/-!
# The context board of a grid

The board of a flag profile has the flag values as its increasing proper row and column lists, and
the flags of the preceding bands are the positions where the closed words equal one.
-/

namespace SkewRestorationBash

namespace HeadCoeff

open SkewGluing SkewAreaInduction Bridge PeriodBand BandUnion

theorem rowSeq_flag (R C : Finset ℕ) (n : ℕ) (hR : R.card = n) (hC : C.card = n)
    (N : ℕ) (hN : ∀ x ∈ R, x < N) (hNpos : 0 < N) (hRpos : ∀ x ∈ R, 0 < x)
    (hCpos : ∀ y ∈ C, 0 < y) (hh : ∀ x, (R.filter (· ≤ x)).card ≤ (C.filter (· ≤ x)).card)
    (i : Fin n) :
    rowSeq (profileBetaDiagram (flagProfile R C n hR hC N hN hNpos hRpos hCpos hh)) i =
      (R.orderEmbOfFin hR i : ℤ) := by
  rw [rowSeq_apply _ _ (by omega)]
  change (flagProfile R C n hR hC N hN hNpos hRpos hCpos hh).xi _ = _
  rw [(flagProfile_lists R C n hR hC N hN hNpos hRpos hCpos hh).1]
  have h0 : ¬ (n - (i : ℕ) = 0) := by have := i.isLt; omega
  simp only [flagBetaPair, h0, dite_false]
  congr 2
  apply Fin.ext
  simp
  omega

theorem colSeq_flag (R C : Finset ℕ) (n : ℕ) (hR : R.card = n) (hC : C.card = n)
    (N : ℕ) (hN : ∀ x ∈ R, x < N) (hNpos : 0 < N) (hRpos : ∀ x ∈ R, 0 < x)
    (hCpos : ∀ y ∈ C, 0 < y) (hh : ∀ x, (R.filter (· ≤ x)).card ≤ (C.filter (· ≤ x)).card)
    (i : Fin n) :
    colSeq (profileBetaDiagram (flagProfile R C n hR hC N hN hNpos hRpos hCpos hh)) (i + 1) =
      (C.orderEmbOfFin hC i : ℤ) := by
  rw [colSeq_apply _ _ (by omega)]
  change (flagProfile R C n hR hC N hN hNpos hRpos hCpos hh).zeta _ = _
  rw [(flagProfile_lists R C n hR hC N hN hNpos hRpos hCpos hh).2]
  have h0 : ¬ (n - ((i : ℕ) + 1) = n) := by have := i.isLt; omega
  simp only [flagBetaPair, h0, dite_false]
  congr 2
  apply Fin.ext
  simp
  omega

theorem flag_row_values (R C : Finset ℕ) (n : ℕ) (hR : R.card = n) (hC : C.card = n)
    (N : ℕ) (hN : ∀ x ∈ R, x < N) (hNpos : 0 < N) (hRpos : ∀ x ∈ R, 0 < x)
    (hCpos : ∀ y ∈ C, 0 < y) (hh : ∀ x, (R.filter (· ≤ x)).card ≤ (C.filter (· ≤ x)).card)
    (x : ℤ) :
    (∃ i : Fin n,
      x = rowSeq (profileBetaDiagram (flagProfile R C n hR hC N hN hNpos hRpos hCpos hh)) i) ↔
      ∃ y ∈ R, x = (y : ℤ) := by
  simp only [rowSeq_flag]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, R.orderEmbOfFin_mem hR i, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have : y ∈ Set.range (R.orderEmbOfFin hR) := by rw [Finset.range_orderEmbOfFin]; exact hy
    obtain ⟨i, hi⟩ := this
    exact ⟨i, by rw [hi]⟩

theorem flag_col_values (R C : Finset ℕ) (n : ℕ) (hR : R.card = n) (hC : C.card = n)
    (N : ℕ) (hN : ∀ x ∈ R, x < N) (hNpos : 0 < N) (hRpos : ∀ x ∈ R, 0 < x)
    (hCpos : ∀ y ∈ C, 0 < y) (hh : ∀ x, (R.filter (· ≤ x)).card ≤ (C.filter (· ≤ x)).card)
    (x : ℤ) :
    (∃ i : Fin n,
      x = colSeq (profileBetaDiagram (flagProfile R C n hR hC N hN hNpos hRpos hCpos hh)) (i + 1)) ↔
      ∃ y ∈ C, x = (y : ℤ) := by
  simp only [colSeq_flag]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, C.orderEmbOfFin_mem hC i, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have : y ∈ Set.range (C.orderEmbOfFin hC) := by rw [Finset.range_orderEmbOfFin]; exact hy
    obtain ⟨i, hi⟩ := this
    exact ⟨i, by rw [hi]⟩

open SkewRibbonPeriod in
theorem proper_row_value_iff (H : Diagram) (hD : IsConnectedSkew H) {n : ℕ}
    (hN : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ n) :
    (∃ i : Fin (cellProfile H).1, (cellProfile H).2.xi i.succ = (x : ℤ)) ↔ Xw H (x : ℤ) = 1 := by
  rw [← proper_row_mem_iff_Xw H hD hN h1 h2 (by omega)]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, Fin.ext ?_⟩
    have := whole_proper_row_int (cellProfile H).2 hN i
    simp only [wholeProperRowFlags, Function.comp_apply] at this
    simp only
    omega
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have := whole_proper_row_int (cellProfile H).2 hN i
    simp only [wholeProperRowFlags, Function.comp_apply] at this
    have h3 := congrArg Fin.val hi
    simp only at h3
    omega

open SkewRibbonPeriod in
theorem proper_col_value_iff (H : Diagram) (hD : IsConnectedSkew H) {n : ℕ}
    (hN : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ n) :
    (∃ i : Fin (cellProfile H).1, (cellProfile H).2.zeta i.castSucc = (x : ℤ)) ↔
      Yw H (x : ℤ) = 1 := by
  rw [← proper_col_mem_iff_Yw H hD hN h1 h2 (by omega)]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, Fin.ext ?_⟩
    have := whole_proper_col_int (cellProfile H).2 hN i
    simp only [wholeProperColFlags, Function.comp_apply] at this
    simp only
    omega
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have := whole_proper_col_int (cellProfile H).2 hN i
    simp only [wholeProperColFlags, Function.comp_apply] at this
    have h3 := congrArg Fin.val hi
    simp only at h3
    omega

open Classical in
theorem mem_unionAt_rows {p : ℕ} (hp : 0 < p) (H : Diagram) (j x : ℕ) :
    x ∈ unionAt p j (rowsBlock p H j) ↔ 1 ≤ x ∧ x < j * p ∧ Xw H (x : ℤ) = 1 := by
  rw [mem_unionAt_iff]
  constructor
  · rintro ⟨m, hm, z, hz, rfl⟩
    unfold rowsBlock at hz
    rw [if_pos hm] at hz
    have hj : 1 ≤ j := by omega
    have hmp : (m + 1) * p ≤ j * p := Nat.mul_le_mul_right p hm
    by_cases hm0 : m = 0
    · rw [if_pos hm0] at hz
      subst hm0
      unfold baselineBoard at hz
      simp only [Finset.mem_erase, bandFlags, Finset.mem_filter, Finset.mem_range] at hz
      obtain ⟨hz0, hzp, hX⟩ := hz
      refine ⟨by omega, by nlinarith, ?_⟩
      simpa using hX
    · rw [if_neg hm0] at hz
      simp only [bandFlags, Finset.mem_filter, Finset.mem_range] at hz
      obtain ⟨hzp, hX⟩ := hz
      have h1 : p ≤ m * p := Nat.le_mul_of_pos_left p (by omega)
      refine ⟨by omega, by nlinarith, ?_⟩
      have : (((z + m * p : ℕ)) : ℤ) = (m : ℤ) * p + z := by push_cast; ring
      rw [this]; exact hX
  · rintro ⟨hx1, hxj, hX⟩
    have hdiv : x / p < j := (Nat.div_lt_iff_lt_mul hp).mpr hxj
    refine ⟨x / p, hdiv, x % p, ?_, by
      have := Nat.mod_add_div x p; linarith⟩
    unfold rowsBlock
    rw [if_pos hdiv]
    have hxm : x = x % p + x / p * p := by have := Nat.mod_add_div x p; linarith
    by_cases hm0 : x / p = 0
    · rw [if_pos hm0]
      unfold baselineBoard
      simp only [Finset.mem_erase, bandFlags, Finset.mem_filter, Finset.mem_range]
      have hxx : x % p = x := by
        rw [hm0] at hxm; omega
      refine ⟨by omega, Nat.mod_lt _ hp, ?_⟩
      rw [hxx]; simpa using hX
    · rw [if_neg hm0]
      simp only [bandFlags, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ hp, ?_⟩
      have : ((x / p : ℕ) : ℤ) * p + ((x % p : ℕ) : ℤ) = (x : ℤ) := by
        have := Nat.mod_add_div x p; exact_mod_cast (by linarith : x / p * p + x % p = x)
      rw [this]; exact hX

open Classical in
theorem mem_unionAt_cols {p : ℕ} (hp : 0 < p) (H : Diagram) (j x : ℕ) :
    x ∈ unionAt p j (colsBlock p H j) ↔ 1 ≤ x ∧ x < j * p ∧ Yw H (x : ℤ) = 1 := by
  rw [mem_unionAt_iff]
  constructor
  · rintro ⟨m, hm, z, hz, rfl⟩
    unfold colsBlock at hz
    rw [if_pos hm] at hz
    have hj : 1 ≤ j := by omega
    have hmp : (m + 1) * p ≤ j * p := Nat.mul_le_mul_right p hm
    by_cases hm0 : m = 0
    · rw [if_pos hm0] at hz
      subst hm0
      unfold baselineBoard at hz
      simp only [Finset.mem_erase, bandFlags, Finset.mem_filter, Finset.mem_range] at hz
      obtain ⟨hz0, hzp, hX⟩ := hz
      refine ⟨by omega, by nlinarith, ?_⟩
      simpa using hX
    · rw [if_neg hm0] at hz
      simp only [bandFlags, Finset.mem_filter, Finset.mem_range] at hz
      obtain ⟨hzp, hX⟩ := hz
      have h1 : p ≤ m * p := Nat.le_mul_of_pos_left p (by omega)
      refine ⟨by omega, by nlinarith, ?_⟩
      have : (((z + m * p : ℕ)) : ℤ) = (m : ℤ) * p + z := by push_cast; ring
      rw [this]; exact hX
  · rintro ⟨hx1, hxj, hX⟩
    have hdiv : x / p < j := (Nat.div_lt_iff_lt_mul hp).mpr hxj
    refine ⟨x / p, hdiv, x % p, ?_, by
      have := Nat.mod_add_div x p; linarith⟩
    unfold colsBlock
    rw [if_pos hdiv]
    have hxm : x = x % p + x / p * p := by have := Nat.mod_add_div x p; linarith
    by_cases hm0 : x / p = 0
    · rw [if_pos hm0]
      unfold baselineBoard
      simp only [Finset.mem_erase, bandFlags, Finset.mem_filter, Finset.mem_range]
      have hxx : x % p = x := by
        rw [hm0] at hxm; omega
      refine ⟨by omega, Nat.mod_lt _ hp, ?_⟩
      rw [hxx]; simpa using hX
    · rw [if_neg hm0]
      simp only [bandFlags, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ hp, ?_⟩
      have : ((x / p : ℕ) : ℤ) * p + ((x % p : ℕ) : ℤ) = (x : ℤ) := by
        have := Nat.mod_add_div x p; exact_mod_cast (by linarith : x / p * p + x % p = x)
      rw [this]; exact hX

open SkewRibbonPeriod in
theorem context_rows_values {p : ℕ} (hp : 0 < p) {H : Diagram} (hD : IsConnectedSkew H) {j : ℕ}
    (hj : 0 < j) (hadm : BandsFeasible p H j) {n : ℕ}
    (hN : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hjn : j * p ≤ n) (x : ℤ)
    (hx : x < ((j * p : ℕ) : ℤ)) :
    (∃ i : Fin (cellProfile H).1, (cellProfile H).2.xi i.succ = x) ↔
      ∃ i : Fin (unionAt p j (rowsBlock p H j)).card,
        x = rowSeq (profileBetaDiagram (contextProfile hp hj hadm)) i := by
  have hflag : (∃ i : Fin (unionAt p j (rowsBlock p H j)).card,
      x = rowSeq (profileBetaDiagram (contextProfile hp hj hadm)) i) ↔
      ∃ y ∈ unionAt p j (rowsBlock p H j), x = (y : ℤ) := by
    unfold contextProfile
    exact flag_row_values _ _ _ _ _ _ _ _ _ _ _ x
  rw [hflag]
  by_cases hx0 : x ≤ 0
  · constructor
    · rintro ⟨i, hi⟩
      have := (cellProfile H).2.xi_pos i.succ
      omega
    · rintro ⟨y, hy, rfl⟩
      have := (mem_unionAt_rows hp H j y).mp hy
      omega
  · obtain ⟨x', rfl⟩ : ∃ x' : ℕ, x = (x' : ℤ) := ⟨x.toNat, by omega⟩
    have hx1 : 1 ≤ x' := by omega
    have hxn : x' ≤ n := by omega
    rw [proper_row_value_iff H hD hN hx1 hxn]
    constructor
    · intro hX
      exact ⟨x', (mem_unionAt_rows hp H j x').mpr ⟨hx1, by omega, hX⟩, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      have hyx' : y = x' := by exact_mod_cast hyx.symm
      subst hyx'
      exact ((mem_unionAt_rows hp H j y).mp hy).2.2

open SkewRibbonPeriod in
theorem context_cols_values {p : ℕ} (hp : 0 < p) {H : Diagram} (hD : IsConnectedSkew H) {j : ℕ}
    (hj : 0 < j) (hadm : BandsFeasible p H j) {n : ℕ}
    (hN : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hjn : j * p ≤ n) (x : ℤ)
    (hx : x < ((j * p : ℕ) : ℤ)) :
    (∃ i : Fin (cellProfile H).1, (cellProfile H).2.zeta i.castSucc = x) ↔
      ∃ i : Fin (unionAt p j (rowsBlock p H j)).card,
        x = colSeq (profileBetaDiagram (contextProfile hp hj hadm)) (i + 1) := by
  have hflag : (∃ i : Fin (unionAt p j (rowsBlock p H j)).card,
      x = colSeq (profileBetaDiagram (contextProfile hp hj hadm)) (i + 1)) ↔
      ∃ y ∈ unionAt p j (colsBlock p H j), x = (y : ℤ) := by
    unfold contextProfile
    exact flag_col_values _ _ _ _ _ _ _ _ _ _ _ x
  rw [hflag]
  by_cases hx0 : x ≤ 0
  · constructor
    · rintro ⟨i, hi⟩
      have := (cellProfile H).2.zeta_strictAnti (Fin.castSucc_lt_last i)
      have := (cellProfile H).2.zeta_last
      omega
    · rintro ⟨y, hy, rfl⟩
      have := (mem_unionAt_cols hp H j y).mp hy
      omega
  · obtain ⟨x', rfl⟩ : ∃ x' : ℕ, x = (x' : ℤ) := ⟨x.toNat, by omega⟩
    have hx1 : 1 ≤ x' := by omega
    have hxn : x' ≤ n := by omega
    rw [proper_col_value_iff H hD hN hx1 hxn]
    constructor
    · intro hX
      exact ⟨x', (mem_unionAt_cols hp H j x').mpr ⟨hx1, by omega, hX⟩, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      have hyx' : y = x' := by exact_mod_cast hyx.symm
      subst hyx'
      exact ((mem_unionAt_cols hp H j y).mp hy).2.2

open Matrix SkewRibbonPeriod SkewCoframeRigidity SkewCofactorIndependence in
theorem kappa_context_ne_zero {k : ℕ} (K : BetaDiagram (k + 1)) (PQ : Profile k)
    (hx : PQ.xi = K.row) (hz : PQ.zeta = K.col) :
    (jtMatrix (fun i : Fin k => rowSeq K (Fin.rev i : Fin k))
      fun i : Fin k => colSeq K ((Fin.rev i : Fin k) + 1)).det ≠ 0 := by
  have e : jtMatrix (fun i : Fin k => rowSeq K (Fin.rev i : Fin k))
      (fun i : Fin k => colSeq K ((Fin.rev i : Fin k) + 1)) =
      jtMatrix (wholeProperRowFlags PQ) (wholeProperColFlags PQ) := by
    refine Matrix.ext fun i j => ?_
    simp only [jtMatrix, Matrix.of_apply, wholeProperRowFlags, wholeProperColFlags,
      Function.comp_apply, hx, hz]
    rw [rowSeq_apply K _ (by omega), colSeq_apply K _ (by omega)]
    congr 2
    · congr 1; apply Fin.ext; simp [Fin.val_rev]; omega
    · congr 1; apply Fin.ext; simp [Fin.val_rev]; omega
  rw [e]
  exact kappa_ne_zero_profile PQ

open SkewCoframeRigidity SkewCofactorIndependence in
theorem placed_lt {n : ℕ} (D : BetaDiagram (n + 1)) (hDn : IsNorm D) (q t : ℕ)
    (h : PlacedPositiveComponent D q t) (M : ℤ) (hM : ∀ i : Fin n, D.row i.succ ≤ M) :
    (q : ℤ) < M := by
  obtain ⟨m, E, hc, hn, ht, hq, ht1, e, he1, he2⟩ := h
  have h1 := he1 0
  have h2 := Coframe.row_succ_eq D hDn (e 0).val
  have h3 := hM (e 0).val
  have h4 := Coframe.row_zero_eq E hn
  have h5 := Coframe.span_pos E
  omega

open SkewRibbonPeriod SkewCoframeRigidity SkewCofactorIndependence in
/-- **The grid end of a current head.**  A current head of a connected parent at an admitted grid
places a `GridEnd` on the proper lists of the parent, with the board of `contextProfile` as context. -/
theorem current_head_gridEnd {p : ℕ} (hp : 0 < p) {H : Diagram} (hD : IsConnectedSkew H) {j : ℕ}
    (hj : 0 < j) (hadm : BandsFeasible p H j) {Y : Diagram}
    (hY : Y ∈ edgeComponents (interior H))
    (hq : minContent Y - minContent H = ((j * p : ℕ) : ℤ)) {N0 : ℕ}
    (hN : (cellProfile H).2.xi 0 = ((N0 + 1 : ℕ) : ℤ)) :
    ∃ (m : ℕ) (E : BetaDiagram (m + 1)) (P : ℕ)
      (h : P + ((unionAt p j (rowsBlock p H j)).card + (m + 1)) = (cellProfile H).1),
      E.Connected ∧ IsNorm E ∧ Coframe.span E = span Y ∧ cellSchur Y = E.schur ∧
      GridEnd (fun i : Fin (P + ((unionAt p j (rowsBlock p H j)).card + (m + 1))) =>
          (cellProfile H).2.xi (Fin.cast h i).succ)
        (fun i : Fin (P + ((unionAt p j (rowsBlock p H j)).card + (m + 1))) =>
          (cellProfile H).2.zeta (Fin.cast h i).castSucc)
        (fun i : Fin (unionAt p j (rowsBlock p H j)).card =>
          rowSeq (profileBetaDiagram (contextProfile hp hj hadm)) i)
        (fun i : Fin (unionAt p j (rowsBlock p H j)).card =>
          colSeq (profileBetaDiagram (contextProfile hp hj hadm)) (i + 1))
        (fun i : Fin (m + 1) => rowSeq E i) (fun j : Fin (m + 1) => colSeq E j)
        ((profileBetaDiagram (contextProfile hp hj hadm)).row 0) := by
  have hpl := cells_component_placed hD hY
  rw [hq, Int.toNat_natCast] at hpl
  obtain ⟨m, E, hpw⟩ := (placedPositiveComponent_iff _ _ _).mp hpl
  have hI : IsSkew (interior H) := CornerGluing.IsSkew.interior hD.1
  have hschur : cellSchur Y = E.schur := by
    obtain ⟨Y', hY', -, -, hs, hm⟩ := central_actual_component_of_full_placement hD E hpw.1
      hpw.2.1 rfl hpw.2.2.2.1 (by
        have h1 := hpw.2.2.2.2.1
        rw [hpw.2.2.1] at h1
        exact h1) (hpw.2.2.2.2.2.choose) hpw.2.2.2.2.2.choose_spec.1 hpw.2.2.2.2.2.choose_spec.2
    have hYY : Y' = Y := component_eq_of_minContent_eq hI hY' hY (by omega)
    rw [← hYY]; exact hs
  have hDn : IsNorm (profileBetaDiagram (cellProfile H).2) := (cellProfile H).2.zeta_last
  set K := profileBetaDiagram (contextProfile hp hj hadm) with hKdef
  have hK0 : K.row 0 = ((j * p : ℕ) : ℤ) := by
    change (contextProfile hp hj hadm).xi 0 = _
    unfold contextProfile
    rw [flagProfile_xi_zero]
  have hKn : IsNorm K := (contextProfile hp hj hadm).zeta_last
  have hjn : j * p ≤ N0 := by
    have := placed_lt (profileBetaDiagram (cellProfile H).2) hDn (j * p) _ hpl ((N0 : ℤ))
      (fun i => by
        have := (cellProfile H).2.xi_strictAnti (Fin.succ_pos i)
        change (cellProfile H).2.xi i.succ ≤ _
        omega)
    omega
  have hKr : K.row 0 = (j * p : ℕ) := hK0
  obtain ⟨P, h, hGE⟩ := GridEnd.of_placed
    (profileBetaDiagram (cellProfile H).2) hDn (j * p) _ E hpw K hKn hK0
    (fun x hx => context_rows_values hp hD hj hadm hN hjn x hx)
    (fun x hx => context_cols_values hp hD hj hadm hN hjn x hx)
    (fun i => by
      have := (cellProfile H).2.zeta_strictAnti (Fin.castSucc_lt_last i)
      have := (cellProfile H).2.zeta_last
      change 0 < (cellProfile H).2.zeta i.castSucc
      omega)
    (by
      have := kappa_ne_zero_profile (cellProfile H).2
      exact this)
    (kappa_context_ne_zero K (contextProfile hp hj hadm) rfl rfl)
  refine ⟨m, E, P, h, hpw.1, hpw.2.1, ?_, hschur, hGE⟩
  have := span_eq_of_isConnectedSkew (isConnectedSkew_component hI hY)
  have := hpw.2.2.1
  omega

end HeadCoeff

end SkewRestorationBash
