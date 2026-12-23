/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.FaithfulValuation
import SkewRestorationBash.Exit.UnitPositive

/-!
# The response of a genuine unit is `-χ_K`

Every connected normalized board `K` is the connected completion of the weak forest of its proper
rows and columns, at its top label.  Hence the response of a genuine unit in the context `K`,
`(-1)^{r(K)} s_K / κ_K`, is `-χ_K`, where `χ_K = h_N - w A⁻¹ b` is the bordered Schur complement of
the proper matrix of `K` (`Ψ_K(𝟙) = -χ_K`).
-/

namespace SkewRestorationBash

namespace Bridge

open SkewGluing SkewAreaInduction SkewCofactorIndependence SkewCoframeRigidity Hprod PeriodBand
  SkewRibbonPeriod SkewRibbonPeriod.Response

/-- A connected normalized board is the completion of the forest of its proper lists. -/
theorem board_eq_forestBoard {n : ℕ} (K : BetaDiagram (n + 1)) (hK : IsNorm K)
    (hKc : K.Connected) :
    ∃ (hI : StrictAnti fun i : Fin n => K.row i.succ) (hC : StrictAnti fun i : Fin n => K.col i.castSucc)
      (hle : ∀ i : Fin n, K.col i.castSucc ≤ K.row i.succ) (hpos : ∀ j : Fin n, 0 < K.col j.castSucc)
      (hc : ∀ i : Fin n, K.row i.succ < K.row 0) (hc0 : 0 < K.row 0),
      forestBoard (fun i : Fin n => K.row i.succ) (fun i : Fin n => K.col i.castSucc) hI hC hle hpos
        hc hc0 = K := by
  have hI : StrictAnti fun i : Fin n => K.row i.succ := fun a b h =>
    K.row_strictAnti (Fin.succ_lt_succ_iff.mpr h)
  have hC : StrictAnti fun i : Fin n => K.col i.castSucc := fun a b h =>
    K.col_strictAnti (Fin.castSucc_lt_castSucc_iff.mpr h)
  have hle : ∀ i : Fin n, K.col i.castSucc ≤ K.row i.succ := fun i => hKc.2 ⟨i, by omega⟩ (by simp)
  have hpos := col_pos_of_norm K hK
  have hc : ∀ i : Fin n, K.row i.succ < K.row 0 := fun i => K.row_strictAnti (Fin.succ_pos i)
  have hc0 := top_pos K hK
  refine ⟨hI, hC, hle, hpos, hc, hc0, SamePrefix.beta_ext _ _ ?_ ?_⟩
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact forestBoard_row_zero _ _ _ _ _ _
    · exact forestBoard_row_succ _ _ _ _ _ _ j
  · funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact (forestBoard_col_last _ _ _ _ _ _).trans hK.symm
    · exact forestBoard_col_castSucc _ _ _ _ _ _ j

/-- **`Ψ_K(𝟙) = -χ_K`** for every connected normalized context `K`: the response of a genuine unit
in `contextResponse` is minus the bordered Schur complement of the proper matrix of `K` at its top
label. -/
theorem contextResponse_unit_eq_neg_chi {n : ℕ} (K : BetaDiagram (n + 1)) (hK : IsNorm K)
    (hKc : K.Connected) :
    contextResponse K hK (DD hh (rowSeq K) (colSeq K) (fun k => k) (fun k => k + 1) n)
        Faithful.Head.unit =
      -srcF (fun i : Fin n => K.row i.succ) (fun i : Fin n => K.col i.castSucc) (K.row 0) := by
  obtain ⟨hI, hC, hle, hpos, hc, hc0, hKK⟩ := board_eq_forestBoard K hK hKc
  have hχ := forestBoard_chi hI hC hle hpos hc hc0
  rw [hKK] at hχ
  obtain ⟨PK, hx, hz⟩ := exists_profile_of_beta K hKc hK
  have hdet : DD hh (rowSeq K) (colSeq K) (fun k => k) (fun k => k + 1) n =
      (jtMatrix (fun i : Fin n => K.row i.succ) (fun i : Fin n => K.col i.castSucc)).det := by
    have := kappa_eq_profile K PK hx hz
    rw [profile_proper_rows K PK hx, profile_proper_cols K PK hz] at this
    exact this
  have hκ : (jtMatrix (fun i : Fin n => K.row i.succ) (fun i : Fin n => K.col i.castSucc)).det ≠ 0 :=
    jt_det_ne_zero hI hC hle
  have hι : Function.Injective (iota : Lambda → LamK) := IsFractionRing.injective Lambda LamK
  have hk0 : iota (jtMatrix (fun i : Fin n => K.row i.succ)
      (fun i : Fin n => K.col i.castSucc)).det ≠ 0 := (map_ne_zero_iff _ hι).mpr hκ
  simp only [contextResponse, hdet]
  rw [map_mul, map_pow, map_neg, map_one] at hχ
  have hsg : ((-1 : LamK) ^ n) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hsq : ((-1 : LamK) ^ n) * ((-1) ^ n) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  have hχ' : srcF (fun i : Fin n => K.row i.succ) (fun i : Fin n => K.col i.castSucc) (K.row 0) =
      iota K.schur * (-1) ^ n /
        iota (jtMatrix (fun i : Fin n => K.row i.succ) fun i : Fin n => K.col i.castSucc).det := by
    rw [eq_div_iff hk0]
    linear_combination ((-1 : LamK) ^ n) * hχ -
      srcF (fun i : Fin n => K.row i.succ) (fun i : Fin n => K.col i.castSucc) (K.row 0) *
        iota (jtMatrix (fun i : Fin n => K.row i.succ) fun i : Fin n => K.col i.castSucc).det * hsq
  rw [hχ', pow_succ]
  ring

end Bridge

end SkewRestorationBash
