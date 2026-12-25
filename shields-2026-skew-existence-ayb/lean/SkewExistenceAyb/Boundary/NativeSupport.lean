/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Coframe
import Mathlib.GroupTheory.Perm.Fin

/-!
# The supports of the two signals are exactly the two support labels

Formalizes `shields-2026-skew-existence-ayb.tex`, `subsec:proper` and the last paragraph of
`subsec:coefficient`: each proper input or output is, up to sign, a ratio of a feasible sorted
minor by the proper determinant.  Hence `U_A` is nonzero exactly on `Y_A`, and `V_A` vanishes
below `N` exactly on `X_A`.  Consequently the inputs determine the diagram up to translation.

**Differs from the paper's route.**  Nonvanishing is read from the sorted minors rather than
from the algebraic independence of the native coordinates.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words MvPolynomial Matrix

namespace Seats

variable {A : Diagram}

private theorem det_forcing_ne_zero (S : Seats A) (j : Fin S.rows) :
    (S.properMatrix.updateCol j S.forcing).det ≠ 0 := by
  -- the columns `0`, `y_1, …, y_{a-1}` with `y_{j+1}` deleted
  set y' : Fin S.rows → ℕ := fun i => S.y (j.succ.succAbove i) with hy'
  have hy'mono : StrictMono y' := S.y_mono.comp (Fin.strictMono_succAbove _)
  have hle : ∀ i, y' i ≤ S.properX i := by
    intro i
    have h : j.succ.succAbove i ≤ i.succ := by
      unfold Fin.succAbove
      split_ifs
      exacts [Fin.castSucc_lt_succ.le, le_rfl]
    refine (S.y_mono.monotone h).trans (S.properY_le i)
  have hne := jtDet_ne_zero S.properX_mono hy'mono hle
  -- the replaced matrix is that minor with its columns permuted
  have : NeZero S.rows := ⟨by have := j.isLt; omega⟩
  set σ : Equiv.Perm (Fin S.rows) := (Fin.cycleRange j) with hσ
  have hcol : S.properMatrix.updateCol j S.forcing
      = (Matrix.of fun i k => hh ((S.properX i : ℤ) - y' k)).submatrix id σ := by
    ext i k
    rw [updateCol_apply, submatrix_apply, of_apply, id_eq]
    have key : y' (σ k) = if k = j then 0 else S.y k.succ := by
      simp only [hy', hσ]
      split_ifs with h
      · subst h
        rw [Fin.cycleRange_self]
        rw [show k.succ.succAbove 0 = 0 from Fin.succ_succAbove_zero k, S.y_zero]
      · rcases lt_or_gt_of_ne h with hlt | hgt
        · rw [Fin.cycleRange_of_lt hlt]
          congr 1
          have hk : ((k + 1 : Fin S.rows) : ℕ) = (k : ℕ) + 1 :=
            Fin.val_add_one_of_lt' (by have := j.isLt; have : (k : ℕ) < j := hlt; omega)
          rw [Fin.succAbove_of_castSucc_lt]
          · exact Fin.ext (by simp [hk])
          · rw [Fin.lt_def]
            have : (k : ℕ) < j := hlt
            simp [hk]; omega
        · rw [Fin.cycleRange_of_gt hgt]
          congr 1
          rw [Fin.succAbove_of_le_castSucc]
          rw [Fin.le_def]
          have : (j : ℕ) < k := hgt
          simp; omega
    rw [key]
    split_ifs with h
    · rw [Nat.cast_zero, sub_zero, hh_natCast, forcing]
    · rfl
  rw [hcol, det_permute']
  refine mul_ne_zero ?_ hne
  exact_mod_cast (Equiv.Perm.sign σ).ne_zero

theorem numer_ne_zero (S : Seats A) (j : Fin S.rows) : S.numer j ≠ 0 := by
  have h : S.numer j = -(S.properMatrix.updateCol j S.forcing).det := by
    rw [numer, Pi.neg_apply, ← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
  rw [h, neg_ne_zero]
  exact det_forcing_ne_zero S j

theorem input_ne_zero (S : Seats A) {k : ℕ} (hk : k ∈ boundaryY A) : S.input k ≠ 0 := by
  obtain ⟨j, rfl⟩ := S.mem_boundaryY.mp hk
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
  · rw [S.y_zero, S.input_zero]; exact one_ne_zero
  · rw [S.input_succ]
    exact div_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective Lambda HField)).mpr
      (S.numer_ne_zero j)) S.properDet_map_ne_zero

/-- The `c`-th column is at most `m` as soon as `c` proper rows are. -/
private theorem y_le_of_le_card (S : Seats A) {m : ℕ} (i : Fin (S.rows + 1))
    (hi : (i : ℕ) ≤ (Finset.univ.filter fun j => S.properX j ≤ m).card) : S.y i ≤ m := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · rw [S.y_zero]; exact Nat.zero_le _
  refine (S.y_succ_le j).trans ?_
  change S.properX j ≤ m
  by_contra h
  have : (Finset.univ.filter fun j => S.properX j ≤ m) ⊆ Finset.Iio j := fun i hi => by
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_Iio]
    exact S.properX_mono.lt_iff_lt.mp (hi.2.trans_lt (not_le.mp h))
  have := Finset.card_le_card this
  rw [Fin.card_Iio] at this
  rw [Fin.val_succ] at hi
  omega

/-- The minor with the row `k` added to the proper rows and column `0` kept is nonzero, for
`k` outside `X_A`. -/
theorem det_snoc_ne_zero (S : Seats A) {k : ℕ} (hkx : k ∉ boundaryX A) :
    (Matrix.of fun i j : Fin (S.rows + 1) =>
      hh (((Fin.snoc S.properX k : Fin (S.rows + 1) → ℕ) i : ℤ) - S.y j)).det ≠ 0 := by
  set g : Fin (S.rows + 1) → ℕ := Fin.snoc S.properX k with hg
  have hginj : Function.Injective g := by
    refine Fin.snoc_injective_iff.mpr ⟨S.properX_mono.injective, ?_⟩
    rintro ⟨j, hj⟩
    exact hkx (S.mem_boundaryX.mpr ⟨j.castSucc, hj⟩)
  have hcard : (Finset.univ.image g).card = S.rows + 1 := by
    rw [Finset.card_image_of_injective _ hginj, Finset.card_fin]
  have hsorted : ∃ f : Fin (S.rows + 1) → ℕ, StrictMono f ∧ ∀ i, ∃ j, g j = f i := by
    refine ⟨_, ((Finset.univ.image g).orderEmbOfFin hcard).strictMono, fun i => ?_⟩
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp ((Finset.univ.image g).orderEmbOfFin_mem hcard i)
    exact ⟨j, hj⟩
  obtain ⟨x', hx'mono, hx'mem⟩ := hsorted
  choose σ hσ using hx'mem
  have hσinj : Function.Injective σ := fun a b e =>
    hx'mono.injective (by rw [← hσ a, ← hσ b, e])
  set τ : Equiv.Perm (Fin (S.rows + 1)) :=
    Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσinj) with hτ
  have hle : ∀ i, S.y i ≤ x' i := by
    intro i
    refine y_le_of_le_card S i ?_
    have h1 : Finset.Iic i ⊆ Finset.univ.filter fun j => g (σ j) ≤ x' i := fun j hj => by
      rw [Finset.mem_filter, hσ]
      exact ⟨Finset.mem_univ _, hx'mono.monotone (Finset.mem_Iic.mp hj)⟩
    have h2 : (Finset.univ.filter fun j => g (σ j) ≤ x' i).card
        ≤ (insert (Fin.last S.rows)
          ((Finset.univ.filter fun j => S.properX j ≤ x' i).image Fin.castSucc)).card := by
      refine Finset.card_le_card_of_injOn σ (fun j hj => ?_) hσinj.injOn
      rw [Finset.mem_coe, Finset.mem_filter] at hj
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_image]
      rcases Fin.eq_castSucc_or_eq_last (σ j) with ⟨l, hl⟩ | hl
      · refine Or.inr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hl.symm⟩
        simpa only [hl, hg, Fin.snoc_castSucc] using hj.2
      · exact Or.inl hl
    have h3 := (Finset.card_le_card h1).trans (h2.trans (Finset.card_insert_le _ _))
    rw [Fin.card_Iic, Finset.card_image_of_injective _ (Fin.castSucc_injective _)] at h3
    omega
  have e : (Matrix.of fun i j : Fin (S.rows + 1) => hh ((g i : ℤ) - S.y j)).submatrix τ id
      = Matrix.of fun i j => hh ((x' i : ℤ) - S.y j) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq, hτ, Equiv.ofBijective_apply, hσ]
  have hne : (Matrix.of fun i j => hh ((x' i : ℤ) - S.y j)).det ≠ 0 :=
    jtDet_ne_zero hx'mono S.y_mono hle
  rw [← e, Matrix.det_permute] at hne
  exact right_ne_zero_of_mul hne

end Seats

/-- **The support of `U_A` is `Y_A`.** -/
theorem uA_ne_zero_iff {A : Diagram} (hA : IsConnectedSkew A) {k : ℕ} :
    uA hA k ≠ 0 ↔ k ∈ boundaryY A := by
  obtain ⟨S⟩ := nonempty_seats hA
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hk
    exact h ((isInput_uA hA).support k hk)
  · rw [uA_eq_input hA S]; exact S.input_ne_zero h


/-- **Below `N` the zeros of `V_A` are exactly `X_A`.** -/
theorem vA_eq_zero_iff {A : Diagram} (hA : IsConnectedSkew A) {k : ℕ} (hk : k < span A) :
    vA hA k = 0 ↔ k ∈ boundaryX A := by
  refine ⟨fun h => ?_, fun h => vA_test hA h hk.ne⟩
  by_contra hkx
  obtain ⟨S⟩ := nonempty_seats hA
  set φ := algebraMap Lambda HField with hφ
  set M : Matrix (Fin (S.rows + 1)) (Fin (S.rows + 1)) Lambda :=
    Matrix.of fun i j => hh (((Fin.snoc S.properX k : Fin (S.rows + 1) → ℕ) i : ℤ) - S.y j)
  have hMw : M.map φ *ᵥ (fun j => uA hA (S.y j)) = 0 := by
    funext i
    have e : (M.map φ *ᵥ fun j => uA hA (S.y j)) i
        = vA hA ((Fin.snoc S.properX k : Fin (S.rows + 1) → ℕ) i) :=
      (S.heat_eq_sum (isInput_uA hA).support _).symm
    rw [e, Pi.zero_apply]
    rcases Fin.eq_castSucc_or_eq_last i with ⟨l, rfl⟩ | rfl
    · rw [Fin.snoc_castSucc]
      exact vA_test hA (S.mem_boundaryX.mpr ⟨_, rfl⟩) (S.properX_lt l).ne
    · rw [Fin.snoc_last, h]
  have hdet : (M.map φ).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero_iff _ (IsFractionRing.injective Lambda HField)).mpr
      (S.det_snoc_ne_zero hkx)
  have := congrFun (eq_zero_of_mulVec_eq_zero hdet hMw) 0
  rw [S.y_zero, uA_zero] at this
  exact one_ne_zero this

/-- **The inputs determine the diagram.**  If two connected diagrams of the same span have the
same input, then they differ by a translation: both signals agree, and so do the words. -/
theorem eq_translate_of_uA_eq {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hspan : span A = span B) (h : uA hA = uA hB) : ∃ v, B = SkewGluing.translate v A := by
  have hcA := closedWord_wordX_wordY hA
  have hcB : ClosedWord (span A) (wordX B) (wordY B) := hspan ▸ closedWord_wordX_wordY hB
  have hY : boundaryY A = boundaryY B := by
    ext k
    rw [← uA_ne_zero_iff hA, ← uA_ne_zero_iff hB, h]
  have hV : vA hA = vA hB := by unfold vA; rw [h]
  have bits : ∀ {a b : ℤ}, a = 0 ∨ a = 1 → b = 0 ∨ b = 1 → (a = 1 ↔ b = 1) → a = b := by
    intro a b ha hb hab
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp at hab ⊢
  have hw : ∀ k, k ≤ span A → wordX B k = wordX A k ∧ wordY B k = wordY A k := by
    intro k hk
    have hX : k < span A → (k ∈ boundaryX A ↔ k ∈ boundaryX B) := fun hlt => by
      rw [← vA_eq_zero_iff hA hlt, ← vA_eq_zero_iff hB (hspan ▸ hlt), hV]
    constructor
    · rcases hk.lt_or_eq with hlt | rfl
      · have := hX hlt
        simp only [boundaryX, Finset.mem_filter, Finset.mem_range, ← hspan] at this
        exact bits (hcB.binary_le hk).1 (hcA.binary_le hk).1
          (by simpa [Nat.lt_succ_of_le hk] using this.symm)
      · rw [hcB.cap_span.2, hcA.cap_span.2]
    · have : k ∈ boundaryY A ↔ k ∈ boundaryY B := by rw [hY]
      simp only [boundaryY, Finset.mem_filter, Finset.mem_range, ← hspan] at this
      exact bits (hcB.binary_le hk).2 (hcA.binary_le hk).2
        (by simpa [Nat.lt_succ_of_le hk] using this.symm)
  obtain ⟨C, -, -, -, huniq⟩ := exists_connectedSkew_of_closedWord hcA
  obtain ⟨v1, h1⟩ := huniq A hA rfl fun k _ => ⟨rfl, rfl⟩
  obtain ⟨v2, h2⟩ := huniq B hB hspan.symm hw
  refine ⟨v2 - v1, ?_⟩
  rw [h2, h1]
  simp only [SkewGluing.translate, Finset.image_image]
  exact Finset.image_congr fun x _ => by simp only [Function.comp]; abel

end SkewExistenceAyb
