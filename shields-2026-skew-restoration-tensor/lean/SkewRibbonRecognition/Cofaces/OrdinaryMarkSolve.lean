-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryMarkSolve.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryMarkSolve.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryMarkSolve.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryMarkSolveCore
import SkewRibbonRecognition.Cofaces.CofaceBordered
import SkewRibbonRecognition.Cofaces.CofaceNumerator
import SkewRibbonRecognition.Comparison.Sources

/-!
# The returned coordinates of a finer from its lower copy

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:coface-data`), the full one-period mark solve
`g_t = Γ / A_{s,0}(W)`, `R_0 = s_W / Γ`, `Γ = A_{s,t}(W)`.

Let `J` be a connected diagram and `W` a mark whose rows are `X_W = (X_J ∩ [1, v]) ∪ {s}` and
whose columns are `Y_W = Y_J ∩ [0, v]`, with `s` not a row of `J`.  The proper rows and columns of
`J` at most `v` are then the rows of `W` without `s` and the columns of `W` without `0`, and the
proper matrix of `J` is block upper triangular across them.

* `mark_solve_lists`: `A_{s,0}(W) ≠ 0`; the coframe coordinate `G_t` of `J` at every proper column
  `t ≤ v` is `A_{s,t}(W) / A_{s,0}(W)`; and the numerator coefficient is `P_s = s_W / A_{s,0}(W)`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing SkewRibbonRecognition.Comparison

/-- The cofactor of a profile's Jacobi-Trudi matrix at beta values, over the fraction field. -/
theorem algebraMap_keyedAdj {n : ℕ} (P : Profile n) {x y : ℤ} (i0 j0 : Fin (n + 1))
    (hi : P.xi i0 = x) (hj : P.zeta j0 = y) :
    algebraMap Lambda (FractionRing Lambda) (keyedAdj P x y) =
      adjugate (jtF P.xi P.zeta) j0 i0 := by
  classical
  have hx : ∃ i, P.xi i = x := ⟨i0, hi⟩
  have hy : ∃ j, P.zeta j = y := ⟨j0, hj⟩
  unfold keyedAdj
  rw [dite_eq_left hx, dite_eq_left hy]
  have e1 : hx.choose = i0 := P.xi_strictAnti.injective (hx.choose_spec.trans hi.symm)
  have e2 : hy.choose = j0 := P.zeta_strictAnti.injective (hy.choose_spec.trans hj.symm)
  rw [e1, e2]
  have hmap : (jtMatrix P 0).map (algebraMap Lambda (FractionRing Lambda)) = jtF P.xi P.zeta := by
    ext i j
    simp [jtF, Comparison.jtMatrix, SkewGluing.jtMatrix]
  rw [← hmap]
  exact (RingHom.map_adjugate (algebraMap Lambda (FractionRing Lambda)) (jtMatrix P 0)).symm ▸ rfl

/-- **The cut of the proper lists at `v`.**  If the rows of `W` are the rows of `J` at most `v`
and `s`, and its columns are the columns of `J` at most `v` and `0`, then the lists of `J` at most
`v` have `nW` entries each, and sit last. -/
theorem exists_mark_cut {N nW : ℕ} (PJ : Profile N) (PW : Profile nW) {v s : ℤ}
    (hX : ∀ y, (∃ i, PW.xi i = y) ↔ y = s ∨ ((∃ i, properRows PJ i = y) ∧ y ≤ v))
    (hY : ∀ y, (∃ j, PW.zeta j = y) ↔ y = 0 ∨ ((∃ j, properCols PJ j = y) ∧ y ≤ v))
    (hs : ∀ i, properRows PJ i ≠ s) :
    ∃ c, N = c + nW ∧ (∀ i : Fin N, properRows PJ i ≤ v ↔ c ≤ i.val) ∧
      (∀ j : Fin N, properCols PJ j ≤ v ↔ c ≤ j.val) := by
  classical
  set PR : Finset ℤ := Finset.univ.image (properRows PJ) with hPRdef
  set PC : Finset ℤ := Finset.univ.image (properCols PJ) with hPCdef
  have hPR : ∀ y, y ∈ PR ↔ ∃ i, properRows PJ i = y := fun y => by simp [hPRdef]
  have hPC : ∀ y, y ∈ PC ↔ ∃ j, properCols PJ j = y := fun y => by simp [hPCdef]
  have hRa := properRows_strictAnti PJ
  have hCa := properCols_strictAnti PJ
  have hPRc : PR.card = N := by
    rw [hPRdef, Finset.card_image_of_injective _ hRa.injective]; simp
  have hPCc : PC.card = N := by
    rw [hPCdef, Finset.card_image_of_injective _ hCa.injective]; simp
  have hA : Finset.univ.image PW.xi = insert s (PR.filter (· ≤ v)) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_filter]
    rw [hX y, hPR y]
  have hB : Finset.univ.image PW.zeta = insert 0 (PC.filter (· ≤ v)) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_filter]
    rw [hY y, hPC y]
  have hAc : (Finset.univ.image PW.xi).card = nW + 1 := by
    rw [Finset.card_image_of_injective _ PW.xi_strictAnti.injective]; simp
  have hBc : (Finset.univ.image PW.zeta).card = nW + 1 := by
    rw [Finset.card_image_of_injective _ PW.zeta_strictAnti.injective]; simp
  have hsn : s ∉ PR.filter (· ≤ v) := fun h => by
    obtain ⟨i, hi⟩ := (hPR s).mp (Finset.mem_filter.mp h).1
    exact hs i hi
  have h0n : 0 ∉ PC.filter (· ≤ v) := fun h => by
    obtain ⟨j, hj⟩ := (hPC 0).mp (Finset.mem_filter.mp h).1
    have := properCols_pos PJ j
    omega
  rw [hA, Finset.card_insert_of_notMem hsn] at hAc
  rw [hB, Finset.card_insert_of_notMem h0n] at hBc
  have hsplit : ∀ (S : Finset ℤ), (S.filter (v < ·)).card + (S.filter (· ≤ v)).card = S.card :=
    fun S => by
      have h := Finset.card_filter_add_card_filter_not (s := S) (fun y => v < y)
      rwa [Finset.filter_congr fun y _ => (not_lt : ¬ v < y ↔ y ≤ v)] at h
  have h1 := hsplit PR
  have h2 := hsplit PC
  refine ⟨(PR.filter (v < ·)).card, by omega, fun i => ?_, fun j => ?_⟩
  · exact le_iff_rank hRa hPR i v
  · rw [le_iff_rank hCa hPC j v]
    have : (PC.filter (v < ·)).card = (PR.filter (v < ·)).card := by omega
    rw [this]

/-- **The one-period mark solve.**  Let the rows of `W` be the rows of `J` at most `v` together
with `s`, a value that is not a row of `J`, and let its columns be the columns of `J` at most `v`
together with `0`.  Then `A_{s,0}(W) ≠ 0`; the coframe coordinate of `J` at every proper column
`t ≤ v` is `A_{s,t}(W) / A_{s,0}(W)`; and the numerator coefficient at `s` is
`P_s = s_W / A_{s,0}(W)`. -/
theorem mark_solve_lists {N nW : ℕ} (PJ : Profile N) (PW : Profile nW) {v s : ℤ}
    (hX : ∀ y, (∃ i, PW.xi i = y) ↔ y = s ∨ ((∃ i, properRows PJ i = y) ∧ y ≤ v))
    (hY : ∀ y, (∃ j, PW.zeta j = y) ↔ y = 0 ∨ ((∃ j, properCols PJ j = y) ∧ y ≤ v))
    (hs : ∀ i, properRows PJ i ≠ s) (hsv : s ≤ v) :
    keyedAdj PW s 0 ≠ 0 ∧
      (∀ (jt : Fin N) (t : ℤ), properCols PJ jt = t → t ≤ v →
        cofaceG PJ jt = algebraMap Lambda (FractionRing Lambda) (keyedAdj PW s t) /
          algebraMap Lambda (FractionRing Lambda) (keyedAdj PW s 0)) ∧
      cofaceP PJ s = algebraMap Lambda (FractionRing Lambda) PW.schur /
        algebraMap Lambda (FractionRing Lambda) (keyedAdj PW s 0) := by
  classical
  obtain ⟨c, rfl, hrow, hcol⟩ := exists_mark_cut PJ PW hX hY hs
  have hnat : ∀ i : Fin (c + nW), c ≤ i.val → ∃ j : Fin nW, Fin.natAdd c j = i :=
    fun i hi => ⟨⟨i.val - c, by omega⟩, Fin.ext (by simp; omega)⟩
  have hcut : ∀ (i : Fin nW) (j : Fin c),
      properRows PJ (Fin.natAdd c i) < properCols PJ (Fin.castAdd nW j) := by
    intro i j
    have h1 := (hrow (Fin.natAdd c i)).mpr (by simp)
    have h2 : ¬ properCols PJ (Fin.castAdd nW j) ≤ v := by
      rw [hcol]; simp
    omega
  have hlowR : ∀ y, ((∃ i, properRows PJ i = y) ∧ y ≤ v) ↔ ∃ i, lowRows PJ i = y := by
    intro y
    constructor
    · rintro ⟨⟨i, rfl⟩, hle⟩
      obtain ⟨j, rfl⟩ := hnat i ((hrow i).mp hle)
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨⟨_, rfl⟩, (hrow _).mpr (by simp)⟩
  have hlowC : ∀ y, ((∃ j, properCols PJ j = y) ∧ y ≤ v) ↔ ∃ j, lowCols PJ j = y := by
    intro y
    constructor
    · rintro ⟨⟨i, rfl⟩, hle⟩
      obtain ⟨j, rfl⟩ := hnat i ((hcol i).mp hle)
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨⟨_, rfl⟩, (hcol _).mpr (by simp)⟩
  obtain ⟨p, hp⟩ := (hX s).mpr (Or.inl rfl)
  have hρ : (fun i : Fin nW => PW.xi (p.succAbove i)) = lowRows PJ := by
    refine strictAnti_eq_of_range (S := Finset.univ.image fun i : Fin nW => PW.xi (p.succAbove i))
      (PW.xi_strictAnti.comp_strictMono (Fin.strictMono_succAbove p)) (lowRows_strictAnti PJ)
      (fun y => by simp) (fun y => ?_)
    rw [← hlowR]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rw [succAbove_range]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases (hX _).mp ⟨x, rfl⟩ with h | h
      · exact absurd (PW.xi_strictAnti.injective (h.trans hp.symm)) hx
      · exact h
    · intro h
      obtain ⟨x, hx⟩ := (hX y).mpr (Or.inr h)
      refine ⟨x, fun hxp => ?_, hx⟩
      obtain ⟨i, hi⟩ := h.1
      rw [hxp, hp] at hx
      exact hs i (hi.trans hx.symm)
  have hκ : (fun j : Fin nW => PW.zeta j.castSucc) = lowCols PJ := by
    refine strictAnti_eq_of_range (S := Finset.univ.image fun j : Fin nW => PW.zeta j.castSucc)
      (PW.zeta_strictAnti.comp_strictMono Fin.strictMono_castSucc) (lowCols_strictAnti PJ)
      (fun y => by simp) (fun y => ?_)
    rw [← hlowC]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      rcases (hY _).mp ⟨x.castSucc, rfl⟩ with h | h
      · exact absurd (PW.zeta_strictAnti.injective (h.trans PW.zeta_last.symm))
          (Fin.castSucc_lt_last x).ne
      · exact h
    · intro h
      obtain ⟨x, hx⟩ := (hY y).mpr (Or.inr h)
      have hxl : x ≠ Fin.last nW := by
        rintro rfl
        obtain ⟨j, hj⟩ := h.1
        have := properCols_pos PJ j
        rw [PW.zeta_last] at hx
        omega
      obtain ⟨x', rfl⟩ := Fin.exists_castSucc_eq.mpr hxl
      exact ⟨x', hx⟩
  have hD : (jtF (lowRows PJ) (lowCols PJ)).det ≠ 0 :=
    det_jtF_ne_zero (lowRows_strictAnti PJ) (lowCols_strictAnti PJ)
      fun _ => properCols_le_rows PJ _
  have hA0 : algebraMap Lambda (FractionRing Lambda) (keyedAdj PW s 0) =
      adjugate (jtF PW.xi PW.zeta) (Fin.last nW) p :=
    algebraMap_keyedAdj PW p (Fin.last nW) hp PW.zeta_last
  have hlastE : adjugate (jtF PW.xi PW.zeta) (Fin.last nW) p =
      (-1) ^ (p.val + nW) * (jtF (lowRows PJ) (lowCols PJ)).det := by
    rw [adjugate_jtF_entry, Fin.val_last]
    have : (fun j : Fin nW => PW.zeta ((Fin.last nW).succAbove j)) = lowCols PJ := by
      rw [← hκ]; funext j; simp [Fin.succAbove_last]
    rw [this, hρ]
  have hAne : keyedAdj PW s 0 ≠ 0 := fun h => by
    have := hA0
    rw [h, map_zero, hlastE] at this
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hD this.symm
  refine ⟨hAne, ?_, ?_⟩
  · intro jt t ht htv
    have hcj := (hcol jt).mp (ht ▸ htv)
    obtain ⟨m, rfl⟩ : ∃ m, nW = m + 1 := ⟨nW - 1, by have := jt.isLt; omega⟩
    obtain ⟨k, rfl⟩ := hnat jt hcj
    rw [cofaceG_low PJ hcut k, ← hρ, ← hκ]
    have hκl : PW.zeta (Fin.last (m + 1)) = 0 := PW.zeta_last
    have hD' : (jtF (fun i => PW.xi (p.succAbove i)) (fun j => PW.zeta j.castSucc)).det ≠ 0 := by
      rw [hρ, hκ]; exact hD
    have hkt : PW.zeta k.castSucc = t := (congrFun hκ k).trans ht
    rw [cofaceG_low_eq_adj PW.xi PW.zeta hκl p k hD', ← hA0,
      algebraMap_keyedAdj PW p k.castSucc hp hkt]
  · have hr : ∀ j : Fin c, s < properCols PJ (Fin.castAdd nW j) := fun j => by
      have : ¬ properCols PJ (Fin.castAdd nW j) ≤ v := by rw [hcol]; simp
      omega
    have hnum := numerator_coefficient (properRows_strictAnti PJ) (properCols_strictAnti PJ)
      (properCols_le_rows PJ) hcut s hr
    have hsort : sortedRows (lowRows PJ) s p = PW.xi := by
      funext j
      rw [sortedRows_apply]
      have hj := j.isLt
      by_cases h1 : j.val < p.val
      · rw [ite_eq_left h1, dite_eq_left (by omega), ← hρ]
        have : p.succAbove ⟨j.val, by omega⟩ = j := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simpa using h1))]
          exact Fin.ext rfl
        change PW.xi (p.succAbove ⟨j.val, by omega⟩) = PW.xi j
        rw [this]
      · by_cases h2 : j = p
        · rw [ite_eq_right h1, ite_eq_left h2, h2, hp]
        · rw [ite_eq_right h1, ite_eq_right h2,
            dite_eq_left (by have := Fin.val_ne_of_ne h2; omega), ← hρ]
          have hjp : p.val < j.val := by have := Fin.val_ne_of_ne h2; omega
          have : p.succAbove ⟨j.val - 1, by omega⟩ = j := by
            rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]
            exact Fin.ext (by simp; omega)
          change PW.xi (p.succAbove ⟨j.val - 1, by omega⟩) = PW.xi j
          rw [this]
    have hbord : borderedCols (lowCols PJ) = PW.zeta := by
      funext j
      rw [borderedCols_apply]
      by_cases hj : j.val < nW
      · rw [dite_eq_left hj, ← hκ]
        rfl
      · rw [dite_eq_right hj]
        have : j = Fin.last nW := Fin.ext (by have := j.isLt; simp; omega)
        rw [this, PW.zeta_last]
    have hlow : lowerBlock (properRows PJ) (properCols PJ) = jtF (lowRows PJ) (lowCols PJ) := rfl
    have hcast : (fun i : Fin nW => properRows PJ (Fin.natAdd c i)) = lowRows PJ := rfl
    have hcast' : (fun j : Fin nW => properCols PJ (Fin.natAdd c j)) = lowCols PJ := rfl
    have hP : cofaceP PJ s = _ := hnum
    have hsch : algebraMap Lambda (FractionRing Lambda) PW.schur = (jtF PW.xi PW.zeta).det := by
      rw [schur_eq_det_jtMatrix, det_jtF]
    rw [hP, hlow, hcast, hcast', det_bordered_sorted, hsort, hbord, hsch, hA0, hlastE]
    have hsg : (-1 : FractionRing Lambda) ^ (nW - p.val) = (-1) ^ (p.val + nW) := by
      have h : (nW - p.val) + 2 * p.val = p.val + nW := by have := p.isLt; omega
      rw [← h, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    rw [hsg]
    have h2 : ((-1 : FractionRing Lambda) ^ (p.val + nW)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; simp
    field_simp
    rw [h2, one_mul]

end SkewRibbonRecognition
