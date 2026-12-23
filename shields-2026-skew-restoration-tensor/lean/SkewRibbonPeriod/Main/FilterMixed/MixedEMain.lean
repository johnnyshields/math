-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterMixed/MixedEMain.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterMixed/MixedEMain.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterMixed/MixedEMain.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterMixed.MixedEQuot
import SkewRibbonPeriod.Main.FilterMixed.MixedResponseK
import SkewRibbonPeriod.Main.ScalarPrivate

/-!
# The Boolean values `e = 1` of the mixed states

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `lem:boolean`: "A Hall zero would instead require `e_R + e_L = 1`") and
section "Type and clock compatibility" (`prop:clocks`).

`hallPair_row`, `hallPair_col` read the two mixed states as pairs of ends: in state `10` the
template itself and its reflection; in state `01` the frame pair `(T.rowTop σ, T.reflectT.colTop
(c - τ))`, the lower end being the reflection of `lowTop T τ`.  The Hall zero of the mixed
competing chart gives `e_R + e_L = 1` (`HallPairData.dich`).  With `MixedBoolean`, which says the
absent end of each state has `e = 0`, this is `MixedBooleanE` (`mixedBooleanE_of_boolean`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response CapTemplate

/-- The same core and reference units, read with the lower active index `τ` in the column kind. -/
def lowTop (T : CapTemplate) (τ : ℤ) : CapTemplate := { T with kind := .ordinaryColumn, τ := τ }

theorem lowTop_reflect (T : CapTemplate) (τ : ℤ) :
    (lowTop T τ).reflectT = T.reflectT.colTop (T.c - τ) := rfl

namespace HallPairData

variable {S : Diagram} {g r B : ℕ} {T Tu T2 : CapTemplate}

/-- The upper end has the value `1` exactly when `σ` is a column of the returns at `q` that is not
a cap column. -/
theorem Eu_iff (P : HallPairData S g r B T Tu T2) :
    (Tu.σ ∈ Tu.C₀ ∪ retUp S B g r ∧ Tu.σ ∉ Tu.capCols) ↔
      (Tu.σ ∈ refColsOf S ((B * g : ℕ) : ℤ) r ∧ Tu.σ ∉ Cplus S r) := by
  have e2 := (return_eq_core_union ⟨P.a1, P.a2⟩).2
  rw [P.hCu, P.h2u, ← e2]

/-- The lower end has the value `1` exactly when `τ` is a row of the returns at `q` that is not a
cap row. -/
theorem Ev_iff (P : HallPairData S g r B T Tu T2) :
    (T2.reflectT.σ ∈ T2.reflectT.C₀ ∪ (retLow S B g r).map (ProjSetup.refl T2.c) ∧
        T2.reflectT.σ ∉ T2.reflectT.capCols) ↔
      (T2.τ ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r ∧ T2.τ ∉ Iminus S r) := by
  have e3 := (return_eq_core_union ⟨P.a3, P.a4⟩).1
  have e : T2.c - T2.reflectT.σ = T2.τ := by
    change T2.c - (T2.c - T2.τ) = T2.τ
    ring
  have h1 : T2.reflectT.σ ∈ T2.reflectT.C₀ ∪ (retLow S B g r).map (ProjSetup.refl T2.c) ↔
      T2.τ ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r := by
    change T2.reflectT.σ ∈ T2.I₀.map (ProjSetup.refl T2.c) ∪ _ ↔ _
    rw [← Finset.map_union, ProjSetup.mem_map_refl, e, P.hIv]
    exact (Iff.of_eq (congrArg (fun A => T2.τ ∈ A) e3)).symm
  have h2 : T2.reflectT.σ ∈ T2.reflectT.capCols ↔ T2.τ ∈ Iminus S r := by
    rw [reflectT_capCols, ProjSetup.mem_map_refl, e, P.h3v]
  rw [h1, h2]

/-- **`e_R + e_L = 1`** for the pair of ends of a source with the Hall zero at `q = B g`. -/
theorem dich (P : HallPairData S g r B T Tu T2) {L : ℕ} (hSc : IsConnectedSkew S)
    (hPS : HasPHeights S g r) (hspS : span S = L * g + r) (hr0 : 0 < r) (hrg : r < g)
    (hB1 : 1 ≤ B) (hBL : B < L) (hast : (r : ℤ) < ((L * g : ℕ) : ℤ) - (B * g : ℕ))
    (hW : Response.hallDer (B * g) (cellProfile S).2.schur = 0) :
    ((Tu.σ ∈ refColsOf S ((B * g : ℕ) : ℤ) r ∧ Tu.σ ∉ Cplus S r) ∧
        ¬ (T2.τ ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r ∧ T2.τ ∉ Iminus S r)) ∨
      (¬ (Tu.σ ∈ refColsOf S ((B * g : ℕ) : ℤ) r ∧ Tu.σ ∉ Cplus S r) ∧
        (T2.τ ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r ∧ T2.τ ∉ Iminus S r)) := by
  have h := mixed_pair_dichotomy hSc hPS hspS hr0 hrg hB1 hBL hast hW T P.hc P.a1 P.a2 P.a3 P.a4
    Tu P.hAu P.hcu P.h1u P.h2u P.hUu P.hσu P.hIu P.hCu T2 P.hAv P.hcv P.hUv P.h3v P.h4v P.hτ0
    P.hIv P.hCv
  rw [P.Eu_iff, P.Ev_iff] at h
  exact h

end HallPairData

section Ctx

variable {n : ℕ} {F H : Diagram} {χ χ' : Chart} {c : Comparison n F H χ χ'} {A B g L r : ℕ}
  {σ τ : ℤ}

/-- The numerical facts of a context. -/
theorem ctx_numbers (x : CapCtx c A B g L r σ τ) :
    1 ≤ B ∧ B < L ∧ (r : ℤ) < ((L * g : ℕ) : ℤ) - (B * g : ℕ) := by
  have hAL := hAL_source x
  have hB1 : 1 ≤ B := by have := x.hB2; omega
  have hg : 0 < g := by have := x.hr0; have := x.hrg; omega
  have hLB : B + 1 ≤ L := by have := x.hBA; omega
  refine ⟨hB1, by omega, ?_⟩
  have h1 : (B + 1) * g ≤ L * g := Nat.mul_le_mul_right _ hLB
  have h2 : (r : ℤ) < g := by exact_mod_cast x.hrg
  have h3 : (((B + 1) * g : ℕ) : ℤ) ≤ ((L * g : ℕ) : ℤ) := by exact_mod_cast h1
  push_cast at h3 ⊢
  nlinarith

/-- The Hall zero of the mixed competing chart at `q = B g`. -/
theorem ctx_hall (x : CapCtx c A B g L r σ τ) (hm : χ'.ω.case.IsMixed) :
    Response.hallDer (B * g) (cellProfile F).2.schur = 0 := by
  have h := hall_zero_of_mixed c hm
  rwa [x.hqB] at h

/-- **State `10` as a pair of ends**: the template and its reflection. -/
theorem hallPair_row (x : CapCtx c A B g L r σ τ) {T : CapTemplate} (d : RowBase F g r A σ τ T) :
    HallPairData F g r B T T T := by
  have hFc := connected_source x
  have hPF := hasPHeights_source x
  have hAL := hAL_source x
  have hB1 : 1 ≤ B := by have := x.hB2; omega
  obtain ⟨a1, a2, a3, a4⟩ := qReturn_strict hFc hPF x.hspan x.hr0 x.hrg x.hBA hAL hB1 d.hc d.e1
    d.e2 d.e3 d.e4
  exact
    { hc := d.hc, a1 := a1, a2 := a2, a3 := a3, a4 := a4, hAu := d.hA.up, hcu := d.hc
      h1u := d.h1, h2u := d.h2, hUu := d.hU, hσu := by rw [d.hσ]; exact d.hσc
      hIu := rfl, hCu := rfl, hAv := T.reflectT_activeUp d.hA, hcv := d.hc
      hUv := reflectT_upperHeight_pos T d.hL, h3v := d.h3, h4v := d.h4
      hτ0 := by rw [d.hτ]; exact d.hτ0, hIv := rfl, hCv := rfl }

/-- **State `01` as a pair of ends**: the frame pair `(T.rowTop σ, T.reflectT.colTop (c - τ))`. -/
theorem hallPair_col (x : CapCtx c A B g L r σ τ) {T : CapTemplate} (d : ColBase F g r A σ τ T) :
    HallPairData F g r B T (T.rowTop σ) (lowTop T τ) := by
  have hFc := connected_source x
  have hPF := hasPHeights_source x
  have hAL := hAL_source x
  have hB1 : 1 ≤ B := by have := x.hB2; omega
  obtain ⟨a1, a2, a3, a4⟩ := qReturn_strict hFc hPF x.hspan x.hr0 x.hrg x.hBA hAL hB1 d.hc d.e1
    d.e2 d.e3 d.e4
  have hF := colFrame_of_lists d.hr0 d.hc d.e1 d.e2 d.e3 d.e4 d.h1 d.h2 d.h3 d.h4 d.hσrow d.hσ0
    d.hσc d.hτrow d.hτ0 d.hU d.hL
  refine
    { hc := d.hc, a1 := a1, a2 := a2, a3 := a3, a4 := a4, hAu := hF.hu, hcu := d.hc
      h1u := ?_, h2u := ?_, hUu := hF.hUu, hσu := ?_, hIu := rfl, hCu := rfl
      hAv := ?_, hcv := d.hc, hUv := ?_, h3v := ?_, h4v := ?_, hτ0 := d.hτ0, hIv := rfl,
      hCv := rfl }
  · rw [rowTop_capRows, d.e1, d.h1]
  · rw [rowTop_capCols, d.e2, ← d.h2]
  · have := hF.hσu
    change σ ≤ T.c at this
    rw [d.hc] at this
    exact this
  · rw [lowTop_reflect]; exact hF.hv
  · rw [lowTop_reflect]; exact hF.hUv
  · change T.lowRefRows.erase τ = _
    rw [d.e3, d.h3]
  · change T.lowRefCols = _
    rw [d.e4, d.h4]

end Ctx

/-- **The value `e = 1` of the present end** (`lem:boolean`) from the Hall zero of the mixed
competing chart and the Boolean state of the absent end. -/
theorem mixedBooleanE_of_boolean (hMB : MixedBoolean) : MixedBooleanE := by
  intro n F H χ χ' c A B g L r σ τ x hm
  have hFc := connected_source x
  have hPF := hasPHeights_source x
  obtain ⟨hB1, hBL, hast⟩ := ctx_numbers x
  have hW := ctx_hall x hm
  obtain ⟨hbd, hbc⟩ := hMB c x hm
  refine ⟨fun hd T d hk hz => ?_, fun hc T d hz => ?_⟩
  · have P := hallPair_row x d
    have h := P.dich hFc hPF x.hspan x.hr0 x.hrg hB1 hBL hast hW
    have hnv : ¬ (T.τ ∈ lowRowsOf F ((B * g : ℕ) : ℤ) r ∧ T.τ ∉ Iminus F r) := by
      rintro ⟨h1, h2⟩
      rw [d.hτ] at h1 h2
      exact h2 (hbd hd h1)
    rcases h with ⟨hu, -⟩ | ⟨-, hv⟩
    · have e2 := (return_eq_core_union ⟨P.a1, P.a2⟩).2
      have hmem : T.σ ∈ T.C₀ ∪ retUp F B g r := by
        rw [← e2]; exact hu.1
      rcases Finset.mem_union.mp hmem with h1 | h1
      · exact absurd h1 (T.zref_vacant _ hz).2.2.2
      · exact h1
    · exact absurd hv hnv
  · have P := hallPair_col x d
    have h := P.dich hFc hPF x.hspan x.hr0 x.hrg hB1 hBL hast hW
    have hnu : ¬ (σ ∈ refColsOf F ((B * g : ℕ) : ℤ) r ∧ σ ∉ Cplus F r) := by
      rintro ⟨h1, h2⟩
      exact h2 (hbc hc h1)
    rcases h with ⟨hu, -⟩ | ⟨-, hv⟩
    · exact absurd hu hnu
    · have e3 := (return_eq_core_union ⟨P.a3, P.a4⟩).1
      change τ ∈ lowRowsOf F ((B * g : ℕ) : ℤ) r ∧ τ ∉ Iminus F r at hv
      have hmem : τ ∈ T.I₀ ∪ retLow F B g r := by
        rw [← e3]; exact hv.1
      rcases Finset.mem_union.mp hmem with h1 | h1
      · exact absurd h1 (T.zrefL_vacant _ hz).2.2.1
      · exact h1

end SkewRibbonPeriod
