/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/TwoMarkRunOut.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.TwoMarkRunFrames
import SkewRestorationClock.Compensation.Comp2PairRunCovered
import SkewRestorationClock.Operators.HeadsEdgePair

/-!
# The two-mark outgoing identity (`eq:outgoing`) without `SourceMateIni`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Transport of the last column»
(`eq:outgoing`): "On every input column of the sender, with receiver output modulo constants,
`π (X_{i+1} U_u + V_u X_i + 2 X_{i+1} M_u X_i) = 0`, where the target deviation is set to zero
on the tested rows if the pair is native or a covered stop."

The key observation is that `EdgePairMod` modulo `E_0` is NOT needed for `eq:outgoing` (which
is only needed in rows `1, …, w`, i.e., modulo constants): if the paired edge expression of the
mate agrees in rows `1, …, w` (`Cell.RowEq`) with the paired edge expression of the reference
`(A, B)` (shifted by the actual corners `λ^±`), then:

* For an unreturned sender (`δ_j = 0`) and a driver `d` whose deviation vanishes on `R_0`
  (`eq:connection`), the output `(X_k U_u + V_u X_j + 2 X_k M_u X_j) *ᵥ v` is a constant
  (`ModConst w`), for every vector `v` (in particular `v = lastVec w`).
* For a covered stop (`k = i + m`) where the actual mate heads at `k` agree with `A + λ_k^+ E_0`,
  `B + λ_k^- E_0` on rows `1, …, w` (i.e. `Cell.RowEq`), the receiver deviation drops out on
  rows `1, …, w`, giving `ModConst w ((S.V u * S.X j) *ᵥ lastVec w)` (`CoveredStopLast`).

Moreover, `twoMark_edge_rowEq_of_boards`: on the actual boards, the paired edge expression of the
mate agrees in rows `1, …, w` with that of any references `(A, B)` satisfying `InitialCap`
against the mate's initial blocks, via `Cell.edge_sum_all_row` (using only before-cuts and
no-later-input positive rows!) and `ref_triple_sum_rowEq_twoMark` (`eq:two-frames` / initial
triple sum).  Neither `P_0^F = P_0^H` nor `gram F = gram H` nor source cuts at internal heads
are used.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Grid SkewRestorationClock.Cell SkewGluing SkewRestorationClock.Words

section Algebraic

variable {K : Type*} [Field K] {w : ℕ}

/-- **Algebraic `eq:outgoing` from row agreement (`Cell.RowEq`) of the paired edge block.**
Does not assume `EdgePairMod` modulo `E_0`: row agreement on rows `1, …, w` suffices to kill
`π` on every column `v` (`ModConst w`). -/
theorem twoMark_outgoing_of_rowEq {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M) (u : K⟦X⟧)
    (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) (j d k : ℕ)
    (hPairRow : Cell.RowEq
      (Cell.edgeGen (S.Bp k) (S.Bp j) (S.Bp d) u + Cell.edgeGen (S.Bm k) (S.Bm j) (S.Bm d) u)
      (Cell.edgeGen (S.A + S.lamP k • E0 w W) (S.A + S.lamP j • E0 w W) S.A u +
        Cell.edgeGen (S.B + S.lamM k • E0 w W) (S.B + S.lamM j • E0 w W) S.B u))
    (hXd : ∀ v : Fin (w + 1) → K, rhoRow w W ⬝ᵥ v = 0 → S.X d *ᵥ v = 0)
    (hδj : S.delta j = 0) (v : Fin (w + 1) → K) :
    ModConst w ((S.X k * S.U u + S.V u * S.X j + (2 : K) • (S.X k * mulMat w u * S.X j)) *ᵥ v) := by
  set D := Cell.edgeGen (S.Bp k) (S.Bp j) (S.Bp d) u +
    Cell.edgeGen (S.Bm k) (S.Bm j) (S.Bm d) u -
    (Cell.edgeGen (S.A + S.lamP k • E0 w W) (S.A + S.lamP j • E0 w W) S.A u +
      Cell.edgeGen (S.B + S.lamM k • E0 w W) (S.B + S.lamM j • E0 w W) S.B u)
  have hD_rows : ∀ i : Fin (w + 1), (i : ℕ) ≠ 0 → ∀ c, D i c = 0 := fun i hi c => by
    simp only [D, Matrix.sub_apply, hPairRow i hi c, sub_self]
  have hactP : act (S.Bp d) u = act S.A u := by
    rw [S.plus, act_add, act_add, act_E0_smul_zero _ u hu, act_eq_zero_of_vanish (S.X d) hXd u hu,
      add_zero, add_zero]
  have hactM : act (S.Bm d) u = act S.B u := by
    rw [S.minus, act_sub, act_add, act_E0_smul_zero _ u hu, act_eq_zero_of_vanish (S.X d) hXd u hu,
      add_zero, sub_zero]
    rfl
  have hexp : D = -(S.X k * S.U u + S.V u * S.X j + (2 : K) • (S.X k * mulMat w u * S.X j)) -
      S.delta k • (E0 w W * (mulMat w u * S.X j)) := by
    dsimp only [D]
    unfold Cell.edgeGen
    rw [hactP, hactM, S.plus k, S.plus j, S.minus k, S.minus j]
    have hδ : S.lamM j = S.lamP j := by
      have := hδj; rw [HeadSplit.delta] at this; exact (sub_eq_zero.mp this).symm
    have hδk : S.lamM k = S.lamP k - S.delta k := by
      rw [HeadSplit.delta]; ring
    simp only [HeadSplit.U, HeadSplit.V, HeadSplit.D, HeadSplit.B, hδ, hδk]
    simp only [act_sub, mulMat_sub]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc, sub_smul, smul_sub,
      smul_add, neg_smul]
    module
  have hDv : ∃ c : K, D *ᵥ v = c • e0 w := by
    refine ⟨(D *ᵥ v) 0, ?_⟩
    ext i
    by_cases hi : i = 0
    · subst hi; simp [e0]
    · have hi' : (i : ℕ) ≠ 0 := fun e => hi (Fin.ext e)
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, e0, Pi.single_apply,
        hi, ↓reduceIte, mul_zero]
      exact Finset.sum_eq_zero fun c _ => by rw [hD_rows i hi' c, zero_mul]
  obtain ⟨cD, hcD⟩ := hDv
  have hE0v : (S.delta k • (E0 w W * (mulMat w u * S.X j))) *ᵥ v =
      (S.delta k * (rhoRow w W ⬝ᵥ (mulMat w u *ᵥ (S.X j *ᵥ v)))) • e0 w := by
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, E0_mulVec,
      rhoLin_apply, smul_smul]
  refine ⟨-(cD + S.delta k * (rhoRow w W ⬝ᵥ (mulMat w u *ᵥ (S.X j *ᵥ v)))), ?_⟩
  have h1 := congrArg (· *ᵥ v) hexp
  rw [hcD, Matrix.sub_mulVec, Matrix.neg_mulVec, hE0v] at h1
  have h2 : (S.X k * S.U u + S.V u * S.X j + (2 : K) • (S.X k * mulMat w u * S.X j)) *ᵥ v =
      -(cD • e0 w + (S.delta k * (rhoRow w W ⬝ᵥ (mulMat w u *ᵥ (S.X j *ᵥ v)))) • e0 w) := by
    rw [eq_neg_iff_add_eq_zero]
    ext a
    have ha := congrFun h1 a
    simp only [Pi.zero_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul] at ha ⊢
    rw [ha]; ring
  rw [h2, ← add_smul, ← neg_smul]

/-- **Algebraic `eq:outgoing` at a covered stop** (`k` replaced by `0` on rows `1, …, w`).
Suppose `B_k^+` and `B_k^-` agree on rows `1, …, w` (`Cell.RowEq`) with `A + λ_k^+ E_0` and
`B + λ_k^- E_0` (i.e., the positive rows of the covered stop are native), and `hPairRow` holds for
actual blocks `Bp_k, Bm_k` at `k`.  Then `(S.V u * S.X j) *ᵥ v` is a constant (`ModConst w`). -/
theorem twoMark_outgoing_covered_of_rowEq {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M) (u : K⟦X⟧)
    (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) (j d : ℕ)
    (Bp_k Bm_k : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (lamPk lamMk : K)
    (hcovP : Cell.RowEq Bp_k (S.A + lamPk • E0 w W))
    (hcovM : Cell.RowEq Bm_k (S.B + lamMk • E0 w W))
    (hPairRow : Cell.RowEq
      (Cell.edgeGen Bp_k (S.Bp j) (S.Bp d) u + Cell.edgeGen Bm_k (S.Bm j) (S.Bm d) u)
      (Cell.edgeGen (S.A + lamPk • E0 w W) (S.A + S.lamP j • E0 w W) S.A u +
        Cell.edgeGen (S.B + lamMk • E0 w W) (S.B + S.lamM j • E0 w W) S.B u))
    (hXd : ∀ v : Fin (w + 1) → K, rhoRow w W ⬝ᵥ v = 0 → S.X d *ᵥ v = 0)
    (hδj : S.delta j = 0) (v : Fin (w + 1) → K) :
    ModConst w ((S.V u * S.X j) *ᵥ v) := by
  have hBp_eq : Cell.RowEq (Cell.edgeGen Bp_k (S.Bp j) (S.Bp d) u)
      (Cell.edgeGen (S.A + lamPk • E0 w W) (S.Bp j) (S.Bp d) u) := by
    unfold Cell.edgeGen
    have h1 := ((hcovP.mul_right' (mulMat w u)).mul_right' (1 - S.Bp j))
    have h2 := hcovP.mul_right' (mulMat w (act (S.Bp d) u))
    intro i hi c
    simp only [Matrix.sub_apply, Matrix.add_apply, h1 i hi c, h2 i hi c]
  have hBm_eq : Cell.RowEq (Cell.edgeGen Bm_k (S.Bm j) (S.Bm d) u)
      (Cell.edgeGen (S.B + lamMk • E0 w W) (S.Bm j) (S.Bm d) u) := by
    unfold Cell.edgeGen
    have h1 := ((hcovM.mul_right' (mulMat w u)).mul_right' (1 - S.Bm j))
    have h2 := hcovM.mul_right' (mulMat w (act (S.Bm d) u))
    intro i hi c
    simp only [Matrix.sub_apply, Matrix.add_apply, h1 i hi c, h2 i hi c]
  have hPairRow' : Cell.RowEq
      (Cell.edgeGen (S.A + lamPk • E0 w W) (S.Bp j) (S.Bp d) u +
        Cell.edgeGen (S.B + lamMk • E0 w W) (S.Bm j) (S.Bm d) u)
      (Cell.edgeGen (S.A + lamPk • E0 w W) (S.A + S.lamP j • E0 w W) S.A u +
        Cell.edgeGen (S.B + lamMk • E0 w W) (S.B + S.lamM j • E0 w W) S.B u) :=
    ((hBp_eq.add'' hBm_eq).symm'.trans' hPairRow)
  set D := (Cell.edgeGen (S.A + lamPk • E0 w W) (S.Bp j) (S.Bp d) u +
      Cell.edgeGen (S.B + lamMk • E0 w W) (S.Bm j) (S.Bm d) u) -
    (Cell.edgeGen (S.A + lamPk • E0 w W) (S.A + S.lamP j • E0 w W) S.A u +
      Cell.edgeGen (S.B + lamMk • E0 w W) (S.B + S.lamM j • E0 w W) S.B u)
  have hD_rows : ∀ i : Fin (w + 1), (i : ℕ) ≠ 0 → ∀ c, D i c = 0 := fun i hi c => by
    simp only [D, Matrix.sub_apply, hPairRow' i hi c, sub_self]
  have hactP : act (S.Bp d) u = act S.A u := by
    rw [S.plus, act_add, act_add, act_E0_smul_zero _ u hu, act_eq_zero_of_vanish (S.X d) hXd u hu,
      add_zero, add_zero]
  have hactM : act (S.Bm d) u = act S.B u := by
    rw [S.minus, act_sub, act_add, act_E0_smul_zero _ u hu, act_eq_zero_of_vanish (S.X d) hXd u hu,
      add_zero, sub_zero]
    rfl
  have hexp : D = -(S.V u * S.X j) - (lamPk - lamMk) • (E0 w W * (mulMat w u * S.X j)) := by
    dsimp only [D]
    unfold Cell.edgeGen
    rw [hactP, hactM, S.plus j, S.minus j]
    have hδ : S.lamM j = S.lamP j := by
      have := hδj; rw [HeadSplit.delta] at this; exact (sub_eq_zero.mp this).symm
    simp only [HeadSplit.V, HeadSplit.D, HeadSplit.B, hδ]
    simp only [act_sub, mulMat_sub]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc, sub_smul, smul_sub,
      smul_add, neg_smul]
    module
  have hDv : ∃ c : K, D *ᵥ v = c • e0 w := by
    refine ⟨(D *ᵥ v) 0, ?_⟩
    ext i
    by_cases hi : i = 0
    · subst hi; simp [e0]
    · have hi' : (i : ℕ) ≠ 0 := fun e => hi (Fin.ext e)
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, e0, Pi.single_apply,
        hi, ↓reduceIte, mul_zero]
      exact Finset.sum_eq_zero fun c _ => by rw [hD_rows i hi' c, zero_mul]
  obtain ⟨cD, hcD⟩ := hDv
  have hE0v : ((lamPk - lamMk) • (E0 w W * (mulMat w u * S.X j))) *ᵥ v =
      ((lamPk - lamMk) * (rhoRow w W ⬝ᵥ (mulMat w u *ᵥ (S.X j *ᵥ v)))) • e0 w := by
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, E0_mulVec,
      rhoLin_apply, smul_smul]
  refine ⟨-(cD + (lamPk - lamMk) * (rhoRow w W ⬝ᵥ (mulMat w u *ᵥ (S.X j *ᵥ v)))), ?_⟩
  have h1 := congrArg (· *ᵥ v) hexp
  rw [hcD, Matrix.sub_mulVec, Matrix.neg_mulVec, hE0v] at h1
  have h2 : (S.V u * S.X j) *ᵥ v =
      -(cD • e0 w + ((lamPk - lamMk) * (rhoRow w W ⬝ᵥ (mulMat w u *ᵥ (S.X j *ᵥ v)))) • e0 w) := by
    rw [eq_neg_iff_add_eq_zero]
    ext a
    have ha := congrFun h1 a
    simp only [Pi.zero_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul] at ha ⊢
    rw [ha]; ring
  rw [h2, ← add_smul, ← neg_smul]

end Algebraic

section Boards

/-- **Two-mark paired edge comparison in rows `1, …, w` on the actual boards**, without
`SourceMateIni` (`P_0^F = P_0^H`, `gram F = gram H`).  Uses:
* `Cell.edge_sum_all_row` (paired edge sum common to mate and source in rows `1, …, w`, requiring
  only before-cuts at `p` and `l p` and no-later-input positive rows at `(l + 1) p`);
* `source_headDev_zero` on the chart source `PF` (and `edgeGen_firstRow_congr`);
* `ref_triple_sum_rowEq_twoMark` (the two-mark paired initial-triple comparison);
* `edgeGen_initialCap_congr` with `lam * E_0` absorbed into the first row!
-/
theorem twoMark_edge_rowEq_of_boards {r : ℕ} {PF PH : Profile (r + 1)} {χ : Chart} {p w M l : ℕ}
    (hχ : χ.IsProperLegal) (hper : χ.period = p) (hch : χ.IsChartOf PF.cells)
    (hS : PF.schur = PH.schur) (hspan : Prof.span PH = Prof.span PF)
    (hmM : Prof.span PF = M * p + w) (hp : 1 ≤ p) (hwp : w < p)
    (hwid : χ.ω.width = w) (hspD : span χ.D = M) (hl1 : 1 ≤ l) (hl2 : l + 1 < M)
    (hcut0 : IsCut (Prof.properPaddedInverse PF) (w + 1) ∧
      IsCut (antiT (Prof.properPaddedInverse PF)) (w + 1) ∧
      IsCut (castBoard PH hspan) (w + 1) ∧ IsCut (antiT (castBoard PH hspan)) (w + 1))
    (cF : Cell.EdgeCutSet3W (Prof.properPaddedInverse PF) w (1 * p) (l * p))
    (cG : Cell.EdgeCutSet3W (antiT (Prof.properPaddedInverse PF)) w (1 * p) (l * p))
    (cH : Cell.EdgeCutSet3W (castBoard PH hspan) w (1 * p) (l * p))
    (cK : Cell.EdgeCutSet3W (antiT (castBoard PH hspan)) w (1 * p) (l * p))
    {A B : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    (hAp : InitialCap (pB (Prof.span PF) (castBoard PH hspan) 0 w) A)
    (hAm : InitialCap (pB (Prof.span PF) (antiT (castBoard PH hspan)) 0 w) B)
    (lamP1 lamM1 lamP2 lamM2 : LambdaField) (W : LambdaField⟦X⟧) (u : LambdaField⟦X⟧) :
    Cell.RowEq
      (Cell.edgeGen (pB (Prof.span PF) (castBoard PH hspan) ((l + 1) * p) w)
          (pB (Prof.span PF) (castBoard PH hspan) (l * p) w)
          (pB (Prof.span PF) (castBoard PH hspan) (1 * p) w) u +
        Cell.edgeGen (pB (Prof.span PF) (antiT (castBoard PH hspan)) ((l + 1) * p) w)
          (pB (Prof.span PF) (antiT (castBoard PH hspan)) (l * p) w)
          (pB (Prof.span PF) (antiT (castBoard PH hspan)) (1 * p) w) u)
      (Cell.edgeGen (A + lamP2 • E0 w W) (A + lamP1 • E0 w W) A u +
        Cell.edgeGen (B + lamM2 • E0 w W) (B + lamM1 • E0 w W) B u) := by
  set m := Prof.span PF
  set LF := Prof.properPaddedInverse PF
  set LH := castBoard PH hspan
  let pairF := properBoardPair PF
  have hF := pairF.hL
  have h0F := pairF.h0
  have hlF := pairF.hlast
  obtain ⟨CH, IH, -, hH, h0H, hlH, -, -⟩ := castBoardPair PH hspan
  have hχeq : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries) :=
    chi_of_profiles PF PH hS hspan
  have hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k) :=
    fun k hk _ => Domino.exists_variation_series m _ (by
      rw [map_pow, constantCoeff_X, zero_pow (by omega)])
  have hbound : (l + 2) * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
  have hbound' : l * p + 1 * p + p ≤ M * p := by
    have : (l + 2) * p = l * p + 1 * p + p := by ring
    omega
  have hws : 1 * p + (w + 1) ≤ m + 1 := by
    have : 1 * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
    omega
  have hwa : l * p + 1 * p + (w + 1) ≤ m + 1 := by omega
  have hm_eq := Cell.edge_sum_all_row hF hH h0F h0H hlF hlH hχeq hws hwa cF cG cH cK
    (by simpa using hp) hvar u
  have e_lp : l * p + 1 * p = (l + 1) * p := by ring
  rw [e_lp] at hm_eq
  -- On the source, every head at `1`, `l`, `l + 1` satisfies `InitialCap` against `Ip_F`, `Im_F`
  have hsd1 := source_headDev_zero hχ hper hch le_rfl (by rw [hspD]; omega)
  have hsdl := source_headDev_zero hχ hper hch hl1 (by rw [hspD]; omega)
  have hsdl1 := source_headDev_zero hχ hper hch (show 1 ≤ l + 1 by omega) (by rw [hspD]; omega)
  rw [hwid] at hsd1 hsdl hsdl1
  have hIC_F : ∀ j, Cell.headDev LF p w j = 0 →
      InitialCap (pB m LF 0 w) (pB m LF (j * p) w) := by
    intro j hj
    obtain ⟨r, hr⟩ := firstRow_of_headDev LF p w j hj
    exact initialCap_of_firstRow_diff hr
  have hIC_FT : ∀ j, Cell.headDev (antiT LF) p w j = 0 →
      InitialCap (pB m (antiT LF) 0 w) (pB m (antiT LF) (j * p) w) := by
    intro j hj
    obtain ⟨r, hr⟩ := firstRow_of_headDev (antiT LF) p w j hj
    exact initialCap_of_firstRow_diff hr
  have hF_p := edgeGen_initialCap_congr (hIC_F (l + 1) hsdl1.1) (hIC_F l hsdl.1)
    (hIC_F 1 hsd1.1) u
  have hF_m := edgeGen_initialCap_congr (hIC_FT (l + 1) hsdl1.2) (hIC_FT l hsdl.2)
    (hIC_FT 1 hsd1.2) u
  have hF_sum := hF_p.add'' hF_m
  -- Compare initial triples of source and mate, and then mate initial triple to `(A, B)`
  have hw0 : w + 1 ≤ m + 1 := by
    have : 1 * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
    omega
  have hI_tri := twoMark_initial_triple_sum_rowEq hF hH h0F h0H hlF hlH hχeq hw0 hcut0.1 hcut0.2.1 hcut0.2.2.1
    hcut0.2.2.2 u
  -- On the mate, `A + lam * E_0` has `InitialCap` against `Ip_H` (and same for `B + lam * E_0`)
  have hIC_shift : ∀ {I Q : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} (lam : LambdaField),
      InitialCap I Q → InitialCap I (Q + lam • E0 w W) := by
    intro I Q lam hIQ i j hi
    have hE : (lam • E0 w W) i j = 0 := by
      simp [E0, Matrix.vecMulVec_apply, e0, Pi.single_apply, hi]
    simp [Matrix.add_apply, hIQ i j hi, hE]
  have hH_p := edgeGen_initialCap_congr (hIC_shift lamP2 hAp) (hIC_shift lamP1 hAp) hAp u
  have hH_m := edgeGen_initialCap_congr (hIC_shift lamM2 hAm) (hIC_shift lamM1 hAm) hAm u
  have hH_sum := hH_p.add'' hH_m
  exact ((hm_eq.trans' hF_sum).trans' hI_tri.symm').trans' hH_sum.symm'

end Boards

end SkewRestorationClock.Compensation
