/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PaddedEval.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.EvalMatrix
import SkewRestorationClock.Domino.PaddedTwist
import SkewRestorationClock.Domino.SquareFeasible
import SkewRestorationClock.Domino.SquareExp

/-!
# The padded inverse of the heat matrix is evaluable at `exp z`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): "All feasible sorted minors are nonzero there."

If `L` is a padded inverse on `(C, I)` of the lower triangular Toeplitz matrix of the generic heat,
every entry of `L` evaluates at `exp z` (`paddedInverse_evaluable`): the selected square is
invertible, so the sorted columns of `C` lie weakly below those of `I`
(`sorted_le_of_paddedInverse`), the evaluated square is a positive Jacobi–Trudi determinant
(`det_expEntry_pos`), and the entries of its inverse are cofactors over that determinant.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators PowerSeries Finset Shields

theorem nthElem_eq_orderEmbOfFin (T : Finset ℕ) {k : ℕ} (hk : T.card = k) (a : Fin k) :
    nthElem T a = T.orderEmbOfFin hk a := by
  have hf : (Set.ofPred (· ∈ T)).Finite := Set.finite_mem_finset T
  have hn : (a : ℕ) < hf.toFinset.card := by
    rw [toFinset_setOf_mem hf, hk]; exact a.2
  have h := Nat.nth_eq_orderEmbOfFin hf hn
  have e : ∀ (T' T : Finset ℕ) (h : T' = T) (hk' : T'.card = k) (hk : T.card = k) (a : Fin k),
      T'.orderEmbOfFin hk' a = T.orderEmbOfFin hk a := by
    intro T' T h; subst h; intros; rfl
  rw [nthElem]
  exact h.trans (e _ _ (toFinset_setOf_mem hf) (by rw [toFinset_setOf_mem hf]; exact hk) hk _)

theorem nthElem_map_val {n : ℕ} (S : Finset (Fin n)) {k : ℕ} (hk : S.card = k) (a : Fin k) :
    nthElem (S.map Fin.valEmbedding) a = ((S.orderEmbOfFin hk a : Fin n) : ℕ) := by
  have hk' : (S.map Fin.valEmbedding).card = k := by rw [card_map, hk]
  rw [nthElem_eq_orderEmbOfFin _ hk']
  have := Finset.orderEmbOfFin_unique (s := S.map Fin.valEmbedding) hk'
    (f := fun a => ((S.orderEmbOfFin hk a : Fin n) : ℕ))
    (fun x => mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem S hk x, rfl⟩)
    (fun x y hxy => (S.orderEmbOfFin hk).strictMono hxy)
  exact (congrFun this a).symm

theorem det_expEntry_pos' (I C : Finset ℕ) {k : ℕ} (hI : I.card = k) (hC : C.card = k)
    (hle : ∀ a, a < C.card → nthElem C a ≤ nthElem I a) :
    0 < (Matrix.of fun u v : Fin k => expEntry (nthElem I u) (nthElem C v)).det := by
  subst hI
  exact det_expEntry_pos I C hC.symm hle

/-- **Every entry of a padded inverse of the heat matrix evaluates at `exp z`.** -/
theorem paddedInverse_evaluable {n : ℕ} {M L : Matrix (Fin n) (Fin n) LambdaField}
    {C I : Finset (Fin n)} (hL : IsPaddedInverse M L C I)
    (hM : ∀ i c : Fin n, M i c = if (c : ℕ) ≤ i then coeff ((i : ℕ) - c) jtSeries else 0)
    (c i : Fin n) : ∃ r, Evaluates (L c i) r := by
  classical
  by_cases hc : c ∈ C
  swap
  · rw [hL.row_eq_zero c hc i]; exact ⟨0, Evaluates.zero⟩
  by_cases hi : i ∈ I
  swap
  · rw [hL.col_eq_zero c i hi]; exact ⟨0, Evaluates.zero⟩
  have hcard : I.card = C.card := SkewRestorationClock.Domino.IsPaddedInverse.card_eq hL
  set k := C.card with hk
  let iEmb := I.orderEmbOfFin hcard
  let cEmb := C.orderEmbOfFin (rfl : C.card = k)
  let N : Matrix (Fin k) (Fin k) LambdaField := Matrix.of fun u v => M (iEmb u) (cEmb v)
  let Lm : Matrix (Fin k) (Fin k) LambdaField := Matrix.of fun v u => L (cEmb v) (iEmb u)
  have himg : C = Finset.univ.image cEmb := by
    ext x
    simp only [mem_image, mem_univ, true_and]
    constructor
    · intro hx
      have : x ∈ Set.range cEmb := by rw [Finset.range_orderEmbOfFin]; exact hx
      exact this
    · rintro ⟨v, rfl⟩; exact Finset.orderEmbOfFin_mem C rfl v
  have hNL : N * Lm = 1 := by
    ext u u'
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hi : iEmb u ∈ I := Finset.orderEmbOfFin_mem I hcard u
    have hi' : iEmb u' ∈ I := Finset.orderEmbOfFin_mem I hcard u'
    have := hL.right (iEmb u) hi (iEmb u') hi'
    rw [himg, Finset.sum_image (fun a _ b _ h => cEmb.injective h)] at this
    simp only [N, Lm, Matrix.of_apply]
    rw [this]
    simp [iEmb.injective.eq_iff]
  let Nq : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun u v =>
    if (cEmb v : ℕ) ≤ (iEmb u : ℕ) then ((((iEmb u : ℕ) - cEmb v).factorial : ℕ) : ℚ)⁻¹ else 0
  have hNe : ∀ u v, Evaluates (N u v) (Nq u v) := by
    intro u v
    simp only [N, Nq, Matrix.of_apply]
    rw [hM]
    split_ifs
    · simpa using evaluates_jtSeries_coeff _
    · exact Evaluates.zero
  have hlow : ∀ i c : Fin n, i < c → M i c = 0 := by
    intro i c h
    rw [hM, if_neg (by have := Fin.lt_def.mp h; omega)]
  have hle := sorted_le_of_paddedInverse hL hlow hcard
  have hI' : (I.map Fin.valEmbedding).card = k := by rw [card_map, hcard]
  have hC' : (C.map Fin.valEmbedding).card = k := by rw [card_map]
  have hle' : ∀ a, a < (C.map Fin.valEmbedding).card →
      nthElem (C.map Fin.valEmbedding) a ≤ nthElem (I.map Fin.valEmbedding) a := by
    intro a ha
    rw [hC'] at ha
    have e1 := nthElem_map_val C (rfl : C.card = k) ⟨a, ha⟩
    have e2 := nthElem_map_val I hcard ⟨a, ha⟩
    simp only at e1 e2
    rw [e1, e2]
    exact Fin.le_def.mp (hle ⟨a, ha⟩)
  have hpos := det_expEntry_pos' _ _ hI' hC' hle'
  have hcast : (Nq.map (Rat.cast : ℚ → ℝ)) =
      Matrix.of fun u v : Fin k => expEntry (nthElem (I.map Fin.valEmbedding) u)
        (nthElem (C.map Fin.valEmbedding) v) := by
    ext u v
    simp only [Matrix.map_apply, Nq, Matrix.of_apply]
    rw [nthElem_map_val I hcard u, nthElem_map_val C (rfl : C.card = k) v]
    simp only [expEntry]
    split_ifs <;> simp <;> rfl
  have hdet : Nq.det ≠ 0 := by
    intro h0
    have := RingHom.map_det (Rat.castHom ℝ) Nq
    rw [h0, map_zero] at this
    have h2 : (Rat.castHom ℝ).mapMatrix Nq = Nq.map (Rat.cast : ℚ → ℝ) := rfl
    rw [h2, hcast] at this
    exact absurd this.symm (ne_of_gt hpos)
  obtain ⟨u, hu⟩ : ∃ u, cEmb u = c := by
    have : c ∈ Set.range cEmb := by rw [Finset.range_orderEmbOfFin]; exact hc
    exact this
  obtain ⟨v, hv⟩ : ∃ v, iEmb v = i := by
    have : i ∈ Set.range iEmb := by rw [Finset.range_orderEmbOfFin]; exact hi
    exact this
  have := Evaluates.inverse_entry hNe hdet hNL u v
  have e : Lm u v = L c i := by simp only [Lm, Matrix.of_apply, hu, hv]
  rw [e] at this
  exact ⟨_, this⟩

end SkewRestorationClock.Domino
