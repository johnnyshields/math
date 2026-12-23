-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/MixedKeyedCurrent.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/MixedKeyedCurrent.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/MixedKeyedCurrent.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.MixedKeyedTrace
import SkewRibbonRecognition.Comparison.LandingMixed3Row
import SkewRibbonRecognition.Comparison.LandingMixed3Cross
import SkewRibbonRecognition.Cofaces.KeyedChart

/-!
# The keyed effective current of a mixed source

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:effective-current` at a mixed finer
(`ph:source-chart`, `ph:mixed-baseline-det`): the actual source is the square baseline `D`
(`actualFixed`, over `FixIdx M v B₀`, with the columns `j r + s` at the phase `σ`, `C₀ σ = s`) with
the columns `(x_i, σ)` replaced by the coarse columns `y_l r + t`.  The clipped null record of the
denominator makes the coarse matrix `(D⁻¹ T)_{(x_i, σ), l}` the image `ψ(A_V)` of the coherent
matrix (`mixed_coarse_eq`), so the normalized trace splits as in the ordinary case.

* `mixedActualCompress`: the keyed compression `(e_{(j,σ)} D⁻¹ (T_Q - D_Q D⁻¹ T))_{k}`.
* `mixedActualCompress_apply_unit`: an entry depends on its row and column through their values.
* `mixed_coarse_sum_keyed`: the coarse sum over the flags is the keyed sum over any candidate list.
* `mixed_keyed_field_current_clip`: for two sources of equal whole function and equal raised
  currents, `∑_{j,k} ψ(𝒜_V - 𝒜_{V'})(x_j, y_k) mixedActualCompress_{j k} = 0`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Matrix SkewGluing PowerSeries Endpoints

section Compress

variable {K : Type*} [CommRing K] {k' : ℕ} {m : Type*} [Fintype m] [DecidableEq m]

/-- The raised fixed block `(H_{Q + x_p, y_q})`. -/
noncomputable def raisedFixed (H : K⟦X⟧) (M r v Q : ℕ) (B₀ C₀ : Fin k' → ℕ) :
    Matrix (FixIdx M v B₀) (FixIdx M v B₀) K :=
  Matrix.of fun p q => hEntry H (Q + (p.1.1.val * r + B₀ p.1.2)) (q.1.1.val * r + C₀ q.1.2)

/-- The coarse columns `(H_{Q + x_p, y_k r + t})` against the fixed rows. -/
noncomputable def coarseColsFix (H : K⟦X⟧) (M r v t Q : ℕ) (B₀ : Fin k' → ℕ) (ky : m → ℕ) :
    Matrix (FixIdx M v B₀) m K :=
  Matrix.of fun p k => hEntry H (Q + (p.1.1.val * r + B₀ p.1.2)) (ky k * r + t)

/-- **The keyed compression of a mixed source.**  Row `j` is the baseline row `(jx j, σ)` of
`D⁻¹`, read against the compression of the coarse columns `ky k r + t`. -/
noncomputable def mixedActualCompress (H : K⟦X⟧) (M r v t : ℕ) (B₀ C₀ : Fin k' → ℕ) (σ : Fin k')
    (jx ky : m → ℕ) (Q : ℕ) : Matrix m m K :=
  Matrix.of fun j k => if hj : jx j < M + 1 then
    (mixedCoarseRow (K := K) M v B₀ σ *
      mixedCompress (actualFixed H M r v B₀ C₀)⁻¹ (raisedFixed H M r v Q B₀ C₀)
        (coarseColsFix H M r v t 0 B₀ ky) (coarseColsFix H M r v t Q B₀ ky)) ⟨jx j, hj⟩ k
  else 0

omit [DecidableEq m] in
/-- An entry of the keyed compression depends on its row and column only through their values. -/
theorem mixedActualCompress_apply_unit (H : K⟦X⟧) (M r v t : ℕ) (B₀ C₀ : Fin k' → ℕ) (σ : Fin k')
    (jx ky : m → ℕ) (Q : ℕ) (j k : m) :
    mixedActualCompress H M r v t B₀ C₀ σ jx ky Q j k
      = mixedActualCompress H M r v t B₀ C₀ σ (fun _ : Unit => jx j) (fun _ : Unit => ky k) Q
          () () := by
  simp only [mixedActualCompress, mixedCompress, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.of_apply, coarseColsFix]

end Compress

section Sum

variable {R : Type*} [CommRing R] [Algebra ℚ R] {k' : ℕ}

/-- **The keyed coarse sum of a mixed source.**  The sum over the flags of `V` of the adjugate
against the keyed compression is the sum over any injective candidate listing of the flags. -/
theorem mixed_coarse_sum_keyed {n : ℕ} (ψ : GradedRing →+* R) (V : Profile n) (H : R⟦X⟧)
    (M r v t Q : ℕ) (B₀ C₀ : Fin k' → ℕ) (σ : Fin k') (xN yN : Fin (n + 1) → ℕ)
    (hxN : ∀ i, (xN i : ℤ) = V.xi i) (hyN : ∀ l, (yN l : ℤ) = V.zeta l)
    {m : Type*} [Fintype m] (jx ky : m → ℕ) (hjx : Function.Injective jx)
    (hky : Function.Injective ky) (hjxV : ∀ i, ∃ j, jx j = xN i) (hkyV : ∀ l, ∃ k, ky k = yN l)
    :
    ∑ i, ∑ l, ψ (adjugate (coherentMatrix V) l i) *
        mixedActualCompress H M r v t B₀ C₀ σ xN yN Q i l
      = ∑ j, ∑ k, ψ (absAdj V (jx j) (ky k)) *
        mixedActualCompress H M r v t B₀ C₀ σ jx ky Q j k := by
  classical
  have hxi : Function.Injective xN := fun a b h => V.xi_strictAnti.injective (by
    rw [← hxN, ← hxN, h])
  have hyi : Function.Injective yN := fun a b h => V.zeta_strictAnti.injective (by
    rw [← hyN, ← hyN, h])
  let F : ℕ → ℕ → R := fun x y => ψ (absAdj V x y) *
    mixedActualCompress H M r v t B₀ C₀ σ (fun _ : Unit => x) (fun _ : Unit => y) Q () ()
  have hl : ∀ i l, ψ (adjugate (coherentMatrix V) l i) *
      mixedActualCompress H M r v t B₀ C₀ σ xN yN Q i l = F (xN i) (yN l) := fun i l => by
    simp only [F, hxN, hyN, absAdj_flags]
    rw [mixedActualCompress_apply_unit]
  have hr : ∀ j k, ψ (absAdj V (jx j) (ky k)) *
      mixedActualCompress H M r v t B₀ C₀ σ jx ky Q j k = F (jx j) (ky k) := fun j k => by
    simp only [F]; rw [mixedActualCompress_apply_unit]
  simp only [hl, hr]
  rw [sum_listing_eq xN jx hxi hjx hjxV (fun x => ∑ l, F x (yN l)) fun j hj => ?_]
  · refine Finset.sum_congr rfl fun j _ => ?_
    refine sum_listing_eq yN ky hyi hky hkyV (F (jx j)) fun k hk => ?_
    simp only [F]
    unfold absAdj
    split_ifs with h1 h2
    · exfalso
      obtain ⟨l, hl⟩ := h2
      exact hk l (by exact_mod_cast (hyN l).trans hl)
    all_goals simp
  · refine Finset.sum_eq_zero fun l _ => ?_
    have h1 : ¬ ∃ i, V.xi i = (jx j : ℤ) := fun ⟨i, hi⟩ =>
      hj i (by exact_mod_cast (hxN i).trans hi)
    simp only [F, absAdj, dite_eq_right_iff.mpr (fun h => absurd h h1), map_zero, zero_mul]

end Sum

section Field

variable {K : Type*} [Field K] [CharZero K] {k' : ℕ}

/-- **The normalized trace of one mixed source, keyed.**  The source is the square baseline `D`
with the columns `e (inl i)` (the phase `σ` of block `x_i`) replaced by the coarse columns
`y_l r + t`, listed by `eR`, `eC`.  With the clipped null record of `G` giving the coherent
matrix as the coarse matrix, `tr (E⁻¹ K_Q) = det(ψ A_V)⁻¹ ∑ ψ(adj A_V)_{l i} 𝒞_{i l} + tr (D⁻¹ D_Q)`.
-/
theorem mixed_source_trace_clip {n nE : ℕ} (H G P : K⟦X⟧) (hP : G * H = P) (ψ : GradedRing →+* K)
    (V : Profile n) (PE : Profile nE) (M r v s t Q : ℕ) (B₀ C₀ : Fin k' → ℕ) (σ : Fin k')
    (hσ : C₀ σ = s) (hst : s < r) (xN yN : Fin (n + 1) → ℕ) (hxN : ∀ i, (xN i : ℤ) = V.xi i)
    (hyN : ∀ l, (yN l : ℤ) = V.zeta l) (hxM : ∀ i, xN i ≤ M) {N : Type*} [Fintype N]
    [DecidableEq N] (e : Fin (n + 1) ⊕ N ≃ FixIdx M v B₀)
    (he : ∀ i, (e (Sum.inl i)).1.1.val = xN i ∧ (e (Sum.inl i)).1.2 = σ)
    (eR eC : Fin (nE + 1) ≃ Fin (n + 1) ⊕ N)
    (hER : ∀ i, (((e (eR i)).1.1.val * r + B₀ (e (eR i)).1.2 : ℕ) : ℤ) = PE.xi i)
    (hEC : ∀ j, ((Sum.elim (fun l => yN l * r + t) (fun q : N =>
      (e (Sum.inr q)).1.1.val * r + C₀ (e (Sum.inr q)).1.2) (eC j) : ℕ) : ℤ) = PE.zeta j)
    (hinj : Function.Injective (colVal (fun l => yN l * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)))
    (hcoarse : ∀ k₀ k, shiftCoeff G (yN k₀ * r) (yN k * r + t) = if k = k₀ then 1 else 0)
    (R : ℕ) (hR : ∀ q : FixIdx M v B₀, q.1.1.val * r + B₀ q.1.2 ≤ R)
    (hY : ∀ k₀ m', coeff m' G ≠ 0 → yN k₀ * r + m' ≤ R → ∃ z, colVal (fun l => yN l * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = yN k₀ * r + m')
    (hfix : ∀ k₀ (p : FixIdx M v B₀), yN k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - yN k₀ * r) P = 0)
    (hlet : ∀ x y : ℕ, y ≤ x → x ≤ M →
      coeff ((x - y) * r + s) G = -ψ (coherentLetter ((x : ℤ) - y)))
    (hD : IsUnit (actualFixed H M r v B₀ C₀).det) (hS : ψ (coherentMatrix V).det ≠ 0) :
    trace ((Matrix.of fun i j => alphabet H (0 + PE.xi i - PE.zeta j))⁻¹ *
        Matrix.of fun i j => alphabet H ((Q : ℤ) + PE.xi i - PE.zeta j))
      = (ψ (coherentMatrix V).det)⁻¹ * ∑ i, ∑ l, ψ (adjugate (coherentMatrix V) l i) *
          mixedActualCompress H M r v t B₀ C₀ σ xN yN Q i l
        + trace ((actualFixed H M r v B₀ C₀)⁻¹ * raisedFixed H M r v Q B₀ C₀) := by
  classical
  set D := actualFixed H M r v B₀ C₀ with hDdef
  have hDD : D * D⁻¹ = 1 := mul_nonsing_inv D hD
  have hDD' : D⁻¹ * D = 1 := nonsing_inv_mul D hD
  set tv : Fin (n + 1) → ℕ := fun l => yN l * r + t with htv
  set rowv : FixIdx M v B₀ → ℕ := fun q => q.1.1.val * r + B₀ q.1.2 with hrowv
  set colv : FixIdx M v B₀ → ℕ := fun q => q.1.1.val * r + C₀ q.1.2 with hcolv
  have hT0 : coarseColsFix H M r v t 0 B₀ yN = mixedCols H rowv tv := by
    ext p l; simp [coarseColsFix, mixedCols, rowv, tv]
  have hbase : mixedBase H rowv colv = D := rfl
  rw [letter_trace_reindex H PE Q (fun a => rowv (e a))
    (Sum.elim tv (fun q : N => colv (e (Sum.inr q)))) eR eC hER hEC]
  have hE0 : (Matrix.of fun a b => hEntry H (0 + rowv (e a))
      (Sum.elim tv (fun q : N => colv (e (Sum.inr q))) b)) =
      replaceInl (D.submatrix e e) ((mixedCols H rowv tv).submatrix e id) := by
    ext a b
    rcases b with l | q <;> simp [replaceInl, mixedCols, D, actualFixed, rowv, colv, tv]
  have hEQ : (Matrix.of fun a b => hEntry H (Q + rowv (e a))
      (Sum.elim tv (fun q : N => colv (e (Sum.inr q))) b)) =
      replaceInl ((raisedFixed H M r v Q B₀ C₀).submatrix e e)
        ((coarseColsFix H M r v t Q B₀ yN).submatrix e id) := by
    ext a b
    rcases b with l | q <;> simp [replaceInl, coarseColsFix, raisedFixed, rowv, colv, tv]
  have hπ : ∀ i, colv (e (Sum.inl i)) = xN i * r + s := fun i => by
    simp only [colv, (he i).1, (he i).2, hσ]
  have hC : ((D⁻¹ * mixedCols H rowv tv).submatrix (e ∘ Sum.inl) id) =
      (coherentMatrix V).map ψ := by
    ext i l
    simp only [submatrix_apply, Function.comp, map_apply, id]
    exact mixed_coarse_eq G H P hP rowv colv ψ V M r s t hst xN yN hxN hyN hxM
      (fun i => e (Sum.inl i)) hπ hinj hcoarse R hR hY hfix hlet D⁻¹ hDD' i l
  have hSu : IsUnit (((D⁻¹ * mixedCols H rowv tv).submatrix (e ∘ Sum.inl) id).det) := by
    rw [hC, show ((coherentMatrix V).map ψ).det = ψ (coherentMatrix V).det from
      (RingHom.map_det ψ _).symm]; exact hS.isUnit
  rw [hE0, hEQ, trace_inv_replaceInl_reindexed e hDD (raisedFixed H M r v Q B₀ C₀)
    (mixedCols H rowv tv) (coarseColsFix H M r v t Q B₀ yN) hSu, hC]
  congr 1
  rw [inv_def, show ((coherentMatrix V).map ψ).det = ψ (coherentMatrix V).det from
      (RingHom.map_det ψ _).symm, show adjugate ((coherentMatrix V).map ψ) =
        (adjugate (coherentMatrix V)).map ψ from (RingHom.map_adjugate ψ _).symm,
    Ring.inverse_eq_inv', smul_mul_assoc, trace_smul, smul_eq_mul]
  congr 1
  have htop : ∀ i l, (D⁻¹ * (coarseColsFix H M r v t Q B₀ yN -
      raisedFixed H M r v Q B₀ C₀ * D⁻¹ * mixedCols H rowv tv)) (e (Sum.inl i)) l =
      mixedActualCompress H M r v t B₀ C₀ σ xN yN Q i l := fun i l => by
    have hlt : xN i < M + 1 := Nat.lt_succ_of_le (hxM i)
    simp only [mixedActualCompress, of_apply, dif_pos hlt]
    rw [← hT0]
    have hrow : ∀ q : FixIdx M v B₀, (mixedCoarseRow (K := K) M v B₀ σ) ⟨xN i, hlt⟩ q =
        if q = e (Sum.inl i) then 1 else 0 := fun q => by
      simp only [mixedCoarseRow, of_apply]
      congr 1
      apply propext
      constructor
      · intro h
        have h1 : q.1.1.val = xN i := by simpa [Prod.ext_iff] using congrArg (fun x => x.1.val) h
        have h2 : q.1.2 = σ := congrArg Prod.snd h
        exact Subtype.ext (Prod.ext (Fin.ext (by rw [h1, (he i).1])) (by rw [h2, (he i).2]))
      · rintro rfl
        exact Prod.ext (Fin.ext (by simp [(he i).1])) (he i).2
    have hsel : ∀ X : Matrix (FixIdx M v B₀) (Fin (n + 1)) K,
        (mixedCoarseRow (K := K) M v B₀ σ * X) ⟨xN i, hlt⟩ l = X (e (Sum.inl i)) l := fun X => by
      rw [Matrix.mul_apply]
      simp only [hrow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact (hsel _).symm
  simp only [trace, diag, mul_apply, map_apply, submatrix_apply, Function.comp, id]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  rw [← htop i l, Matrix.mul_apply]

/-- **The keyed effective current of a mixed chart.**  Two mixed sources of equal whole function
and equal raised currents, read at a point `H = P / G`, whose coarse matrices are the images
`ψ(A_V)`, `ψ(A_{V'})` of the coherent matrices (through the clipped null record of `G`, with
`[z^{d r + s}] G = -ψ(letter d)`) and whose fixed columns are the same square baseline `D`, give
`∑_{j,k} ψ(𝒜_V - 𝒜_{V'})(x_j, y_k) 𝒞_{j k} = 0` over any injective candidate lists covering the
flags of both. -/
theorem mixed_keyed_field_current_clip {n nE nU : ℕ} (H G P : K⟦X⟧) (hP : G * H = P)
    (h0 : coeff 0 H ≠ 0) (ψ : GradedRing →+* K) (V V' : Profile n) (hs : V.schur = V'.schur)
    (PE : Profile nE) (PU : Profile nU) (Q : ℕ) (hT : raisedTrace PE Q = raisedTrace PU Q)
    (hsEU : PE.schur = PU.schur) (M r v s t : ℕ) (B₀ C₀ : Fin k' → ℕ) (σ : Fin k')
    (hσ : C₀ σ = s) (hst : s < r) (xN yN xN' yN' : Fin (n + 1) → ℕ)
    (hxN : ∀ i, (xN i : ℤ) = V.xi i) (hyN : ∀ l, (yN l : ℤ) = V.zeta l)
    (hxN' : ∀ i, (xN' i : ℤ) = V'.xi i) (hyN' : ∀ l, (yN' l : ℤ) = V'.zeta l)
    (hxM : ∀ i, xN i ≤ M) (hxM' : ∀ i, xN' i ≤ M) {N N' : Type*} [Fintype N] [DecidableEq N]
    [Fintype N'] [DecidableEq N'] (e : Fin (n + 1) ⊕ N ≃ FixIdx M v B₀)
    (he : ∀ i, (e (Sum.inl i)).1.1.val = xN i ∧ (e (Sum.inl i)).1.2 = σ)
    (eR eC : Fin (nE + 1) ≃ Fin (n + 1) ⊕ N)
    (hER : ∀ i, (((e (eR i)).1.1.val * r + B₀ (e (eR i)).1.2 : ℕ) : ℤ) = PE.xi i)
    (hEC : ∀ j, ((Sum.elim (fun l => yN l * r + t) (fun q : N =>
      (e (Sum.inr q)).1.1.val * r + C₀ (e (Sum.inr q)).1.2) (eC j) : ℕ) : ℤ) = PE.zeta j)
    (e' : Fin (n + 1) ⊕ N' ≃ FixIdx M v B₀)
    (he' : ∀ i, (e' (Sum.inl i)).1.1.val = xN' i ∧ (e' (Sum.inl i)).1.2 = σ)
    (eR' eC' : Fin (nU + 1) ≃ Fin (n + 1) ⊕ N')
    (hER' : ∀ i, (((e' (eR' i)).1.1.val * r + B₀ (e' (eR' i)).1.2 : ℕ) : ℤ) = PU.xi i)
    (hEC' : ∀ j, ((Sum.elim (fun l => yN' l * r + t) (fun q : N' =>
      (e' (Sum.inr q)).1.1.val * r + C₀ (e' (Sum.inr q)).1.2) (eC' j) : ℕ) : ℤ) = PU.zeta j)
    (hinj : Function.Injective (colVal (fun l => yN l * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)))
    (hinj' : Function.Injective (colVal (fun l => yN' l * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)))
    (hcoarse : ∀ k₀ k, shiftCoeff G (yN k₀ * r) (yN k * r + t) = if k = k₀ then 1 else 0)
    (hcoarse' : ∀ k₀ k, shiftCoeff G (yN' k₀ * r) (yN' k * r + t) = if k = k₀ then 1 else 0)
    (R : ℕ) (hR : ∀ q : FixIdx M v B₀, q.1.1.val * r + B₀ q.1.2 ≤ R)
    (hY : ∀ k₀ m', coeff m' G ≠ 0 → yN k₀ * r + m' ≤ R → ∃ z, colVal (fun l => yN l * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = yN k₀ * r + m')
    (hY' : ∀ k₀ m', coeff m' G ≠ 0 → yN' k₀ * r + m' ≤ R → ∃ z, colVal (fun l => yN' l * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = yN' k₀ * r + m')
    (hfix : ∀ k₀ (p : FixIdx M v B₀), yN k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - yN k₀ * r) P = 0)
    (hfix' : ∀ k₀ (p : FixIdx M v B₀), yN' k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - yN' k₀ * r) P = 0)
    (hlet : ∀ x y : ℕ, y ≤ x → x ≤ M →
      coeff ((x - y) * r + s) G = -ψ (coherentLetter ((x : ℤ) - y)))
    (hD : IsUnit (actualFixed H M r v B₀ C₀).det) (hS : ψ (coherentMatrix V).det ≠ 0)
    {m : Type*} [Fintype m] (jx ky : m → ℕ) (hjx : Function.Injective jx)
    (hky : Function.Injective ky) (hjxV : ∀ i, ∃ j, jx j = xN i)
    (hkyV : ∀ l, ∃ k, ky k = yN l) (hjxV' : ∀ i, ∃ j, jx j = xN' i)
    (hkyV' : ∀ l, ∃ k, ky k = yN' l) :
    ∑ j, ∑ k, ψ (absAdj V (jx j) (ky k) - absAdj V' (jx j) (ky k)) *
      mixedActualCompress H M r v t B₀ C₀ σ jx ky Q j k = 0 := by
  have hdet : ψ (coherentMatrix V).det = ψ (coherentMatrix V').det := by
    rw [det_coherent_eq hs]
  have hS' : ψ (coherentMatrix V').det ≠ 0 := hdet ▸ hS
  have h := letter_trace_eq H h0 PE PU Q hT hsEU
  rw [mixed_source_trace_clip H G P hP ψ V PE M r v s t Q B₀ C₀ σ hσ hst xN yN hxN hyN hxM e he
      eR eC hER hEC hinj hcoarse R hR hY hfix hlet hD hS,
    mixed_source_trace_clip H G P hP ψ V' PU M r v s t Q B₀ C₀ σ hσ hst xN' yN' hxN' hyN' hxM' e'
      he' eR' eC' hER' hEC' hinj' hcoarse' R hR hY' hfix' hlet hD hS', ← hdet] at h
  have h2 := mul_left_cancel₀ (inv_ne_zero hS) (add_right_cancel h)
  rw [mixed_coarse_sum_keyed ψ V H M r v t Q B₀ C₀ σ xN yN hxN hyN jx ky hjx hky hjxV hkyV,
    mixed_coarse_sum_keyed ψ V' H M r v t Q B₀ C₀ σ xN' yN' hxN' hyN' jx ky hjx hky hjxV'
      hkyV'] at h2
  simp only [map_sub, sub_mul, Finset.sum_sub_distrib, h2, sub_self]

end Field

end SkewRibbonRecognition.Comparison
