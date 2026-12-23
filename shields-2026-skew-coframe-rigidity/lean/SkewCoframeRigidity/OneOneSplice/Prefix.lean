/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.OneOneSplice.Transfer

/-!
# The combined prefix cap and the derivative of the second observation

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Two caps at a literal `11`-splice»
(`sc:11-derivative`, `sc:11-numerator-flags`), in the proof of `sc:11-two-cap`.  The cap `K`
together with the first `q` proper rows of `B` form the prefix of the actual diagram `K ⋆ B`; its
translate by the next row `t` is the connected normalized cap `K̃` (`prefixCap`) of the numerator
flags `X_{K_2} ∪ X_P ∪ (X_E ∖ {t})`.  The first `k` entries of the left coframe vector of `K̃`
are those of `W_K` (`leftVec_cap_of_matches`), and for every diagram `D` with the same prefix

`[z^e] H W_K ∂_t G_D = β̃(D) + ∑_{i<q} v_i · [t ≤ x_i] G_{D, x_i - t}`,

where `β̃` (`betaCap`) is the part of `∂_t G_D` beyond the prefix read through `K̃`, and
`x_i` are the prefix rows (`coeff_W_dCoframe`).  Sorry-free.
-/

namespace SkewCoframeRigidity.OneOneSplice

open SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap Polynomial
open scoped Polynomial Matrix

variable {a k n : ℕ} (K : RightCap a k)

/-- The cap `K` is the prefix of `K ⋆ B` translated by `a - 1`. -/
theorem capMatches_diagram {B : BetaDiagram (n + 1)} (hB : B.row 0 = a) :
    CapMatches (splice K B hB) (by omega : k ≤ k + n) ((a : ℤ) - 1) K.diagram := by
  constructor
  · intro i
    have h1 : (splice K B hB).row (Fin.castLE (by omega : k + 1 ≤ k + n + 1) i) = K.row i := by
      rw [splice_row_cap K hB _ (by simp only [Fin.val_castLE]; omega)]
      rfl
    rw [h1]
    rfl
  · intro j
    have h1 : (splice K B hB).col (Fin.castLE (by omega : k + 1 ≤ k + n + 1) j.castSucc) =
        K.col j := by
      rw [splice_col_cap K hB _ (by simp only [Fin.val_castLE, Fin.val_castSucc]; omega)]
      rfl
    rw [h1, K.diagram_col_of_lt j]

/-- The `W_K`-expansion of a series: `[z^e] H W_K U = [z^e] H U + ∑ w_x [z^x] H U`. -/
theorem coeff_W_expand {B : BetaDiagram (n + 1)} (hB : B.row 0 = a) (hBn : IsNorm B)
    (U : PowerSeries CohField) :
    PowerSeries.coeff K.terminal.toNat (letterSeries * (K.W : PowerSeries CohField) * U) =
      PowerSeries.coeff K.terminal.toNat (letterSeries * U) +
        ∑ i : Fin k, leftVecOf cohLetters K.diagram i *
          PowerSeries.coeff (K.row i.succ).toNat (letterSeries * U) := by
  have h := coeff_cap_expand (splice_norm K hB hBn) (capMatches_diagram K hB) U
  rw [span_splice K hB hBn] at h
  simp only [rowPos_splice_cap K hB hBn] at h
  exact h

variable {K}

section Prefix

variable {B : BetaDiagram (n + 1)} (hB : B.row 0 = a)

/-- **The combined cap `K̃`** of `sc:11-numerator-flags`: the first `k + q` proper rows and columns
of `K ⋆ B` (the cap and the first `q` proper rows of `B`), translated down by the next row
`t`, together with the top row `e - t`.

**Differs from the paper's route.**  The paper lists the numerator flags
`X_U = X_{K_2} ∪ X_P ∪ (X_E ∖ {t})`, `Y_U = Y_{K_2} ∪ Y_P ∪ Y_E` and computes the cofactor of
`(t, 0)` by a determinant factorization (`sc:11-normalized-cofactor`).  Here the cap is the
prefix of the actual diagram `K ⋆ B` (`capOf`), the numerator is the existing `00`-splice
`K̃ ◁ E`, and the value of the block quantity is the existing identity of
`FixedCap.betaOf_block` / `betaOf_unit`; the flag identity holds by construction. -/
noncomputable def prefixCap {q t : ℕ} (hqn : q < n) (hcut : CutAt B q)
    (ht : B.row ⟨q + 1, by omega⟩ = t) : BetaDiagram (k + q + 1) :=
  capOf (splice K B hB) (k + q) (by omega) (t : ℤ) (splice_cap_hyp K hB hqn hcut ht).1
    (splice_cap_hyp K hB hqn hcut ht).2

theorem prefixCap_isNorm {q t : ℕ} (hqn : q < n) (hcut : CutAt B q)
    (ht : B.row ⟨q + 1, by omega⟩ = t) : IsNorm (prefixCap hB (K := K) hqn hcut ht) :=
  capOf_isNorm _ _ _ _ _ _

theorem prefixCap_connected {q t : ℕ} (hqn : q < n) (hcut : CutAt B q)
    (ht : B.row ⟨q + 1, by omega⟩ = t) (hBc : B.Connected) :
    (prefixCap hB (K := K) hqn hcut ht).Connected :=
  capOf_connected _ _ _ _ _ _ (splice_connected K hB hBc)

theorem prefixCap_matches {q t : ℕ} (hqn : q < n) (hcut : CutAt B q)
    (ht : B.row ⟨q + 1, by omega⟩ = t) :
    CapMatches (splice K B hB) (by omega : k + q ≤ k + n) (t : ℤ)
      (prefixCap hB (K := K) hqn hcut ht) :=
  ⟨fun i => (capOf_row _ _ _ _ _ _ i).symm, fun j =>
    (capOf_col_of_lt _ _ _ _ _ _ j.castSucc (by simp)).symm⟩

/-- The same prefix cap is the prefix of `K ⋆ B'` for every `B'` agreeing with `B` on the first
`q` proper rows and columns. -/
theorem prefixCap_matches' {B' : BetaDiagram (n + 1)} (hB' : B'.row 0 = a) {q t : ℕ}
    (hqn : q < n) (hcut : CutAt B q) (ht : B.row ⟨q + 1, by omega⟩ = t) (hpre : PrefEq B B' q) :
    CapMatches (splice K B' hB') (by omega : k + q ≤ k + n) (t : ℤ)
      (prefixCap hB (K := K) hqn hcut ht) := by
  have hm := prefixCap_matches hB (K := K) hqn hcut ht
  have hpre' := (prefEq_splice_iff (K := K) hB hB' q).2 hpre
  constructor
  · intro i
    rw [← (hm.1 i)]
    by_cases hi0 : i.val = 0
    · have e : Fin.castLE (by omega : k + q + 1 ≤ k + n + 1) i = 0 := Fin.ext hi0
      rw [e]
      have h1 := splice_row_zero K hB
      have h2 := splice_row_zero K hB'
      omega
    · rw [← hpre'.1 (Fin.castLE (by omega : k + q + 1 ≤ k + n + 1) i) (by simp; omega)
        (by simp; omega)]
  · intro j
    rw [← (hm.2 j), ← hpre'.2 (Fin.castLE (by omega : k + q + 1 ≤ k + n + 1) j.castSucc)
      (by simp)]

end Prefix

section LeftVec

variable {B : BetaDiagram (n + 1)} (hB : B.row 0 = a) (hBn : IsNorm B)
include hB hBn

/-- **The first `k` entries of the left coframe vector of the combined cap are those of `W_K`.**
The proper matrix of the combined cap vanishes below the cap in the cap columns, so the cap
entries solve the left system of `T_K`. -/
theorem leftVec_cap_of_matches {q t : ℕ} (hq : q ≤ n) {Kt : BetaDiagram (k + q + 1)}
    (hKc : Kt.Connected)
    (hm : CapMatches (splice K B hB) (by omega : k + q ≤ k + n) (t : ℤ) Kt) (i : Fin k) :
    leftVecOf cohLetters Kt ⟨i.val, by omega⟩ = leftVecOf cohLetters K.diagram i := by
  classical
  set M := properMatrixOf cohLetters Kt with hM
  set lv := leftVecOf cohLetters Kt with hlv
  set T := properMatrixOf cohLetters K.diagram with hT
  have hKu : IsUnit M.det := isUnit_iff_ne_zero.2 (properDet_cohLetters_ne_zero hKc)
  have hTu : IsUnit T.det := isUnit_iff_ne_zero.2 K.properDet_diagram_ne_zero
  have hL := leftVecOf_vecMul cohLetters Kt hKu
  have hW := leftVecOf_vecMul cohLetters K.diagram hTu
  have hDn := splice_norm K hB hBn
  -- the entries of `M` in the cap columns
  have hMtl : ∀ (i j : Fin k), M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = T i j := by
    intro i j
    rw [hM, capMatches_properMatrix hDn hm, hT, K.properMatrixOf_diagram]
    simp only [properMatrixOf, Matrix.of_apply]
    rw [splice_row_cap K hB _ (by simp only [Fin.val_succ]; omega),
      splice_col_cap K hB _ (by simp only [Fin.val_castSucc]; omega)]
    rfl
  have hMbl : ∀ (i : Fin q) (j : Fin k),
      M ⟨k + i.val, by omega⟩ ⟨j.val, by omega⟩ = 0 := by
    intro i j
    rw [hM, capMatches_properMatrix hDn hm]
    simp only [properMatrixOf, Matrix.of_apply]
    rw [splice_row_B K hB _ (by simp only [Fin.val_succ]; omega),
      splice_col_cap K hB _ (by simp only [Fin.val_castSucc]; omega)]
    apply letterOf_neg_eq
    have h1 := row_lt_of_pos hB (i := ⟨(⟨k + i.val, by omega⟩ : Fin (k + n)).succ.val - k,
      by simp only [Fin.val_succ]; omega⟩) (by simp only [Fin.val_succ]; omega)
    have h2 := K.col_ge ⟨(⟨j.val, by omega⟩ : Fin (k + n)).castSucc.val, by
      simp only [Fin.val_castSucc]; omega⟩
    omega
  have hTop : ∀ j : Fin k, topRowOf cohLetters Kt ⟨j.val, by omega⟩ =
      topRowOf cohLetters K.diagram j := by
    intro j
    rw [capMatches_topRow hDn hm, K.topRowOf_diagram, span_splice K hB hBn,
      colPos_splice_cap K hB hBn]
    congr 1
    have h1 := K.col_ge j
    have h2 : (a : ℤ) < K.terminal := K.terminal_gt
    have h3 : ((K.terminal.toNat : ℕ) : ℤ) = K.terminal := Int.toNat_of_nonneg (by omega)
    have h4 : (((K.col j).toNat : ℕ) : ℤ) = K.col j := Int.toNat_of_nonneg (by omega)
    rw [h3, h4]
    rfl
  -- the cap entries of the left vector solve the left system of `T`
  let w' : Fin k → CohField := fun i => lv ⟨i.val, by omega⟩
  have hw' : w' ᵥ* T = -topRowOf cohLetters K.diagram := by
    funext j
    have h1 := congrFun hL ⟨j.val, by omega⟩
    simp only [Matrix.vecMul, dotProduct, Pi.neg_apply] at h1 ⊢
    rw [hTop j] at h1
    have hsplit := Fin.sum_univ_add (a := k) (b := q)
      (fun i : Fin (k + q) => lv i * M i ⟨j.val, by omega⟩)
    rw [hsplit] at h1
    have hz : ∑ i : Fin q, lv (Fin.natAdd k i) * M (Fin.natAdd k i) ⟨j.val, by omega⟩ = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have := hMbl i j
      rw [show M (Fin.natAdd k i) ⟨j.val, by omega⟩ = M ⟨k + i.val, by omega⟩ ⟨j.val, by omega⟩
        from rfl, this, mul_zero]
    rw [hz, add_zero] at h1
    have h2 : ∑ i : Fin k, lv (Fin.castAdd q i) * M (Fin.castAdd q i) ⟨j.val, by omega⟩ =
        ∑ i : Fin k, w' i * T i j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have := hMtl i j
      rw [show M (Fin.castAdd q i) ⟨j.val, by omega⟩ = M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
        from rfl, this]
      rfl
    rw [h2] at h1
    exact h1
  have hTinv : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv _ hTu
  have key : ∀ v : Fin k → CohField, v ᵥ* T ᵥ* T⁻¹ = v := fun v => by
    rw [Matrix.vecMul_vecMul, hTinv, Matrix.vecMul_one]
  have : w' = leftVecOf cohLetters K.diagram := by
    rw [← key w', hw', ← key (leftVecOf cohLetters K.diagram), hW]
  exact congrFun this i

end LeftVec

section Decomposition

/-- **The block quantity `β̃`**: the part of `∂_t G_D` beyond the first `q` proper columns, read
through the cap polynomial `C` at degree `N`. -/
noncomputable def betaCap (C : CohField[X]) (N t q : ℕ) (D : BetaDiagram (n + 1)) : CohField :=
  PowerSeries.coeff N (letterSeries * (C : PowerSeries CohField) *
    (dCoframe t D - maskCols D (fun j => j.val < q) (dCoframe t D)))

variable {D : BetaDiagram (n + 1)} (hD : D.row 0 = a) (hDn : IsNorm D)
include hD hDn

/-- **Reading `W_K` through the combined cap**: for every series `V`,
`[z^e] H W_K V = [z^e] H C_{K̃} (V - V_{<q}) - ∑_{i<q} v_i [z^{x_i}] H V`, where `V_{<q}` is the
part of `V` on the first `q` proper columns of `D`, `x_i` are the prefix rows, and `v` is the
left vector of `K̃` at them. -/
theorem coeff_W_series {q : ℕ} (hq : q ≤ n) {t : ℕ}
    {Kt : BetaDiagram (k + q + 1)} (hKc : Kt.Connected)
    (hm : CapMatches (splice K D hD) (by omega : k + q ≤ k + n) (t : ℤ) Kt)
    (V : PowerSeries CohField) :
    PowerSeries.coeff K.terminal.toNat (letterSeries * (K.W : PowerSeries CohField) * V) =
      PowerSeries.coeff K.terminal.toNat (letterSeries *
        ((leftCoframe Kt : CohField[X]) : PowerSeries CohField) *
          (V - maskCols D (fun j => j.val < q) V)) -
        ∑ i : Fin q, leftVecOf cohLetters Kt ⟨k + i.val, by omega⟩ *
          PowerSeries.coeff (rowPos D ⟨i.val, by omega⟩) (letterSeries * V) := by
  have hDn' := splice_norm K hD hDn
  set pre := maskCols D (fun j => j.val < q) V with hpre
  have hsupp : SuppCols (splice K D hD) (fun j => j.val < k + q) pre :=
    suppCols_splice K hD hDn (suppCols_maskCols D _ V)
  have e3 := coeff_cap_prefix hKc hDn' hm hsupp
  have e2 := coeff_cap_expand hDn' hm V
  have e1 := coeff_W_expand K hD hDn V
  rw [span_splice K hD hDn] at e3 e2
  have hsplit : letterSeries * ((leftCoframe Kt : CohField[X]) : PowerSeries CohField) * V =
      letterSeries * ((leftCoframe Kt : CohField[X]) : PowerSeries CohField) * pre +
      letterSeries * ((leftCoframe Kt : CohField[X]) : PowerSeries CohField) * (V - pre) := by
    ring
  rw [hsplit, map_add, e3, zero_add] at e2
  rw [Fin.sum_univ_add] at e2
  have hlead : ∀ i : Fin k, leftVecOf cohLetters Kt (Fin.castAdd q i) =
      leftVecOf cohLetters K.diagram i := fun i =>
    leftVec_cap_of_matches hD hDn hq hKc hm i
  have hrows : ∀ i : Fin k, rowPos (splice K D hD) ⟨(Fin.castAdd q i).val, by omega⟩ =
      (K.row i.succ).toNat := fun i => rowPos_splice_cap K hD hDn i
  have hrowsB : ∀ i : Fin q, rowPos (splice K D hD) ⟨(Fin.natAdd k i).val, by omega⟩ =
      rowPos D ⟨i.val, by omega⟩ := fun i => rowPos_splice_B K hD hDn ⟨i.val, by omega⟩
  simp only [hlead, hrows, hrowsB] at e2
  have hN : ∀ i : Fin q, leftVecOf cohLetters Kt (Fin.natAdd k i) =
      leftVecOf cohLetters Kt ⟨k + i.val, by omega⟩ := fun i => rfl
  simp only [hN] at e2
  rw [e1]
  linear_combination -e2

/-- **The derivative of the second observation, decomposed** (`sc:11-derivative`): with the
combined cap `K̃` the prefix of `K ⋆ D`,
`[z^e] H W_K ∂_t G_D = β̃(D) + ∑_{i<q} v_i [t ≤ x_i] G_{D, x_i - t}`.

**Differs from the paper's route.**  The paper perturbs only the entry `(t, 0)` of the splice
determinant, so the response is `U_{B,t}`, and reads its cofactor in closed form
(`sc:11-normalized-cofactor`, sign `(-1)^{p+k+1}`).  Here the whole derivative `∂_t G_D` is used
and the prefix is removed by the left coframe of `K̃`; the block quantity `β̃` is then evaluated
by the block identity `β̃ · (κ_{K̃} s_E) = -s_{K̃ ◁ E}` of `FixedCap.betaOf_block` (and
`betaOf_unit` for a unit block), which does not carry the sign or the factor
`det T_{K_2} det P`. -/
theorem coeff_W_dCoframe (hDc : D.Connected) {q t : ℕ} (hq : q ≤ n)
    {Kt : BetaDiagram (k + q + 1)} (hKc : Kt.Connected)
    (hm : CapMatches (splice K D hD) (by omega : k + q ≤ k + n) (t : ℤ) Kt) :
    PowerSeries.coeff K.terminal.toNat (letterSeries * (K.W : PowerSeries CohField) *
        dCoframe t D) =
      betaCap (leftCoframe Kt) K.terminal.toNat t q D +
        ∑ i : Fin q, leftVecOf cohLetters Kt ⟨k + i.val, by omega⟩ *
          (if t ≤ rowPos D ⟨i.val, by omega⟩ then
            (coframe D).coeff (rowPos D ⟨i.val, by omega⟩ - t) else 0) := by
  rw [coeff_W_series hD hDn hq hKc hm]
  have hrp : ∀ i : Fin q, PowerSeries.coeff (rowPos D ⟨i.val, by omega⟩)
      (letterSeries * dCoframe t D) =
      -(if t ≤ rowPos D ⟨i.val, by omega⟩ then
        (coframe D).coeff (rowPos D ⟨i.val, by omega⟩ - t) else 0) := fun i =>
    coeff_rowPos_dCoframe hDc t ⟨i.val, by omega⟩
  simp only [hrp, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
  rfl

end Decomposition

end SkewCoframeRigidity.OneOneSplice
