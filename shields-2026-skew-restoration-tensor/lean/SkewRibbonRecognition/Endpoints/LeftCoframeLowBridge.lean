-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/LeftCoframeLowBridge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/LeftCoframeLowBridge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/LeftCoframeLowBridge.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.CoframeLowBridge
import SkewRibbonRecognition.Endpoints.LeftCoframeBridge
import SkewRibbonRecognition.Cofaces.RowRecordFlags
import SkewRibbonRecognition.Cofaces.RowRecordOrdinary

/-!
# The low left coframe of an ordinary finer is that of its lower copy

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`): "the small coframes are the actual `G_W`,
`C_W`", the left half.

The left coframe of `J` at the mark rows `r + x` and the left coframe of `W` at `x` are both null
vectors of the Jacobi--Trudi matrix of `W` off its column `0`, normalized to `1` at the top row;
that null vector is unique because the cofactor `A_{v,0}(W)` is nonzero.

* `null_vec_unique`: uniqueness of such a null vector.
* `cfF_mark_relation`: the left coframe of `J` at `r + w`, `w` a mark row, satisfies the mark
  relations.
* `cfF_high_eq`: `cf^J_{r+x} = cf^W_x` for every `0 ≤ x ≤ v`.
* `coeff_leftCoframe_eq_cfF`: the coefficient of the left coframe in degree `k` is `cf_{ξ₀ - k}`.
* `leftCoframe_low_eq`: `[z^k] C_J = [z^k] C_W` for `0 < k ≤ v`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing SkewRibbonRecognition.Comparison SkewRibbonRecognition.Endpoints

/-- **A null vector off one column is unique** once it is normalized at a row whose entry of the
inverse in that column is nonzero. -/
theorem null_vec_unique {K : Type*} [Field K] {m : ℕ} (M : Matrix (Fin m) (Fin m) K)
    (hM : M.det ≠ 0) (j0 i0 : Fin m) (hinv : M⁻¹ j0 i0 ≠ 0) (u u' : Fin m → K)
    (hu : ∀ j, j ≠ j0 → (u ᵥ* M) j = 0) (hu' : ∀ j, j ≠ j0 → (u' ᵥ* M) j = 0)
    (h1 : u i0 = u' i0) : u = u' := by
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  set d : Fin m → K := u - u' with hd
  have hdM : ∀ j, j ≠ j0 → (d ᵥ* M) j = 0 := fun j hj => by
    rw [hd, Matrix.sub_vecMul]; simp [hu j hj, hu' j hj]
  have e : d = (d ᵥ* M) ᵥ* M⁻¹ := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hunit, Matrix.vecMul_one]
  have key : ∀ i, d i = (d ᵥ* M) j0 * M⁻¹ j0 i := fun i => by
    conv_lhs => rw [e]
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_eq_single j0]
    · intro j _ hj
      have := hdM j hj
      simp only [Matrix.vecMul, dotProduct] at this
      rw [this, zero_mul]
    · simp
  have h0 : d i0 = 0 := by rw [hd]; simp [h1]
  have hc : (d ᵥ* M) j0 = 0 := by
    have := key i0
    rw [h0] at this
    exact (mul_eq_zero.mp this.symm).resolve_right hinv
  funext i
  have := key i
  rw [hc, zero_mul] at this
  have : u i - u' i = 0 := this
  exact sub_eq_zero.mp this


section Self

variable {n : ℕ} (P : Profile n)

/-- **The coefficient of the left coframe in degree `k` is `cf_{ξ₀ - k}`.** -/
theorem coeff_leftCoframe_eq_cfF {k : ℕ} (hk : 0 < k) :
    (leftCoframe fracLetters P).coeff k = cfF P (P.xi 0 - k) := by
  classical
  change (rightCoframe fracLetters P.rotate).coeff k = _
  by_cases hj : ∃ j : Fin n, (properCols P.rotate j).toNat = k
  · obtain ⟨j, hj⟩ := hj
    have hpc := properCols_pos P.rotate j
    have hjk : properCols P.rotate j = k := by omega
    rw [← hj, coeff_rightCoframe_properCol]
    have hx : P.xi 0 - (properCols P.rotate j).toNat = P.xi j.rev.succ := by
      rw [Int.toNat_of_nonneg hpc.le, properCols_rotate]
      simp only [properRows]; ring
    rw [hx, cfF_xi_succ, Fin.rev_rev]
  · rw [coeff_rightCoframe_of_not_col _ hk (fun j h => hj ⟨j, h⟩)]
    symm
    unfold cfF
    have hne : P.xi 0 - (k : ℤ) ≠ P.xi 0 := by omega
    rw [if_neg hne, dite_eq_right]
    rintro ⟨i, hi⟩
    apply hj
    refine ⟨i.rev, ?_⟩
    rw [properCols_rotate]
    simp only [properRows, Fin.rev_rev]
    omega

end Self

section Ordinary

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a)
  (hph : μ.IsPhases (μ.width : ℤ) 0) (hW : μ.W.Nonempty)
include hl hc hph hW

/-- **The mark relations of the left coframe of `J`** at the rows `r + w`, `w` a mark row. -/
theorem cfF_mark_relation {y : ℤ} (hy : y ∈ betaY μ.E) (hy0 : 0 < y) (hyv : y ≤ μ.width) :
    ∑ w ∈ ordMarkRows μ (μ.width : ℤ), cfF (cellProfile μ.E).2 ((μ.period : ℤ) + w) *
      hF (w - y) = 0 := by
  classical
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hl hW hc hph
  obtain ⟨hXlow, hXr, hsX, hXhigh, hWX⟩ := ordinary_row_flag hl hW hc hph
  have hcol := ordinary_col_flag hl hW hc hph
  have hyr : y < μ.period := by omega
  have hy' : (μ.period : ℤ) + y ∈ betaY μ.E := hcol y hy hy0.le hyr hyv (by omega)
  obtain ⟨k0, hk0⟩ := Endpoints.mem_betaY_iff.mp hy'
  have hk0' : k0 ≠ Fin.last _ := fun h => by
    rw [h, Profile.zeta_last] at hk0; omega
  obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hk0'
  have hrel := cfF_relation (cellProfile μ.E).2 k
  rw [hk0] at hrel
  have hW0 : ∀ w ∈ ordMarkRows μ (μ.width : ℤ), 0 < w := fun w hw => by
    rcases mem_ordMarkRows.mp hw with rfl | ⟨hx, -⟩
    · omega
    · exact hXlow w hx
  have hsplit := sum_flag_split (K := FractionRing Lambda) (betaX μ.E)
    (ordMarkRows μ (μ.width : ℤ)) μ.period hXlow hXr hXhigh hWX hW0
    (fun x => cfF (cellProfile μ.E).2 x * hF (x - ((μ.period : ℤ) + y)))
  have hbX : ∑ x ∈ Finset.univ.image (cellProfile μ.E).2.xi,
      cfF (cellProfile μ.E).2 x * hF (x - ((μ.period : ℤ) + y)) = _ := hsplit
  rw [show Finset.univ.image (cellProfile μ.E).2.xi = betaX μ.E from rfl, hsplit] at hrel
  have hz : ∑ x ∈ (betaX μ.E).filter (fun x => x < μ.period),
      cfF (cellProfile μ.E).2 x * hF (x - ((μ.period : ℤ) + y)) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have := (Finset.mem_filter.mp hx).2
    rw [hF_neg (by omega), mul_zero]
  rw [hz, zero_add] at hrel
  rw [← hrel]
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 2; ring


/-- The mark rows of `J` are the row set of `W`. -/
theorem ordMarkRows_eq_betaX : ordMarkRows μ (μ.width : ℤ) = betaX μ.W := by
  rw [pivot_betaX_W hl hc hph hW]; rfl

set_option maxHeartbeats 800000 in
/-- **`cf^J_{r+x} = cf^W_x`** for `0 ≤ x ≤ v`. -/
theorem cfF_high_eq {x : ℤ} (hx0 : 0 ≤ x) (hxv : x ≤ μ.width) :
    cfF (cellProfile μ.E).2 ((μ.period : ℤ) + x) = cfF (cellProfile μ.W).2 x := by
  classical
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hl hW hc hph
  obtain ⟨hXlow, hXr, hsX, hXhigh, hWX⟩ := ordinary_row_flag hl hW hc hph
  have hWc := pivot_connected_W hl hc hph hW
  have hxiW : (cellProfile μ.W).2.xi 0 = (μ.width : ℤ) := by
    rw [← span_eq_xi_zero hWc]; rfl
  have hxiE : (cellProfile μ.E).2.xi 0 = μ.period + μ.width := by
    rw [← span_eq_xi_zero hl.1.1]; exact hsp
  have hBX := pivot_betaY_W hl hc hph hW
  have hmarks := ordMarkRows_eq_betaX hl hc hph hW
  set PW := (cellProfile μ.W).2 with hPW
  by_cases hx : ∃ i, PW.xi i = x
  · obtain ⟨i, rfl⟩ := hx
    let M : Matrix (Fin ((cellProfile μ.W).1 + 1)) (Fin ((cellProfile μ.W).1 + 1))
        (FractionRing Lambda) := jtF PW.xi PW.zeta
    have hdet : M.det ≠ 0 := by
      have h1 := SkewGluing.det_jtMatrix_ne_zero PW.xi_strictAnti PW.zeta_strictAnti
        (fun i => by have := PW.xi_sub_zeta i; have := PW.r_pos i; omega)
      have h2 : M.det = algebraMap Lambda (FractionRing Lambda) (SkewGluing.jtMatrix PW.xi PW.zeta).det :=
        (RingHom.map_det _ _).symm
      rw [h2]
      exact (map_ne_zero_iff _ (IsFractionRing.injective Lambda _)).mpr h1
    have hinv : M⁻¹ (Fin.last _) 0 ≠ 0 := by
      rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
      refine mul_ne_zero (inv_ne_zero hdet) ?_
      have := algebraMap_keyedAdj PW (x := PW.xi 0) (y := 0) 0 (Fin.last _) rfl PW.zeta_last
      change adjugate M (Fin.last _) 0 ≠ 0
      rw [← this]
      exact (map_ne_zero_iff _ (IsFractionRing.injective Lambda _)).mpr
        (keyedAdj_ne_zero PW ⟨0, rfl⟩ ⟨Fin.last _, PW.zeta_last⟩)
    have hent : ∀ a b, M a b = hF (PW.xi a - PW.zeta b) := fun a b => by
      simp [M, jtF, SkewGluing.jtMatrix, hF]
    have key := null_vec_unique M hdet (Fin.last _) 0 hinv
      (fun i => cfF PW (PW.xi i)) (fun i => cfF (cellProfile μ.E).2 ((μ.period : ℤ) + PW.xi i))
      ?_ ?_ ?_
    · exact (congrFun key i).symm
    · intro j hj
      obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
      simp only [Matrix.vecMul, dotProduct, hent]
      rw [← Finset.sum_image (f := fun x => cfF PW x * hF (x - PW.zeta k.castSucc))
        (fun a _ b _ h => PW.xi_strictAnti.injective h)]
      exact cfF_relation PW k
    · intro j hj
      obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
      simp only [Matrix.vecMul, dotProduct, hent]
      have hyW : PW.zeta k.castSucc ∈ betaY μ.W := Endpoints.mem_betaY_iff.mpr ⟨_, rfl⟩
      have hypos : 0 < PW.zeta k.castSucc := by
        have := PW.zeta_strictAnti (Fin.castSucc_lt_last k)
        rw [PW.zeta_last] at this; exact this
      rw [hBX, Finset.mem_insert, cutCp, Finset.mem_filter] at hyW
      rcases hyW with h | ⟨hyE, hyv, -⟩
      · omega
      have hm := cfF_mark_relation hl hc hph hW hyE hypos hyv
      rw [hmarks, hPW] at hm
      rw [← Finset.sum_image (f := fun w => cfF (cellProfile μ.E).2 ((μ.period : ℤ) + w) *
        hF (w - PW.zeta k.castSucc)) (fun a _ b _ h => PW.xi_strictAnti.injective h)]
      exact hm
    · show cfF PW (PW.xi 0) = cfF (cellProfile μ.E).2 ((μ.period : ℤ) + PW.xi 0)
      rw [cfF_xi_zero, hxiW, ← hxiE, cfF_xi_zero]
  · have hz1 : cfF PW x = 0 := by
      unfold cfF
      have hne : x ≠ PW.xi 0 := fun h => hx ⟨0, h.symm⟩
      rw [if_neg hne, dite_eq_right]
      rintro ⟨j, hj⟩
      exact hx ⟨j.succ, hj⟩
    rw [hz1]
    unfold cfF
    have hne : (μ.period : ℤ) + x ≠ (cellProfile μ.E).2.xi 0 := by
      rw [hxiE]; intro h
      exact hx ⟨0, by rw [hxiW]; omega⟩
    rw [if_neg hne, dite_eq_right]
    rintro ⟨j, hj⟩
    have hmem : (μ.period : ℤ) + x ∈ betaX μ.E := Endpoints.mem_betaX_iff.mpr ⟨j.succ, hj⟩
    rcases hx0.lt_or_eq with hlt | h0
    · obtain ⟨w, hw, hwx⟩ := hXhigh _ hmem (by omega)
      apply hx
      have hw' : w ∈ betaX μ.W := hmarks ▸ hw
      obtain ⟨i, hi⟩ := Endpoints.mem_betaX_iff.mp hw'
      exact ⟨i, by show (cellProfile μ.W).2.xi i = x; omega⟩
    · subst h0
      exact hXr (by simpa using hmem)


/-- **The left coframes of `J` and `W` agree in degrees `1, …, v`.** -/
theorem leftCoframe_low_eq {k : ℕ} (hk0 : 0 < k) (hkv : k ≤ μ.width) :
    (leftCoframe fracLetters (cellProfile μ.E).2).coeff k =
      (leftCoframe fracLetters (cellProfile μ.W).2).coeff k := by
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hl hW hc hph
  have hWc := pivot_connected_W hl hc hph hW
  have hxiW : (cellProfile μ.W).2.xi 0 = (μ.width : ℤ) := by
    rw [← span_eq_xi_zero hWc]; rfl
  have hxiE : (cellProfile μ.E).2.xi 0 = μ.period + μ.width := by
    rw [← span_eq_xi_zero hl.1.1]; exact hsp
  rw [coeff_leftCoframe_eq_cfF _ hk0, coeff_leftCoframe_eq_cfF _ hk0, hxiE, hxiW,
    show (μ.period : ℤ) + μ.width - k = μ.period + ((μ.width : ℤ) - k) by ring]
  exact cfF_high_eq hl hc hph hW (by omega) (by omega)

end Ordinary

end SkewRibbonRecognition
