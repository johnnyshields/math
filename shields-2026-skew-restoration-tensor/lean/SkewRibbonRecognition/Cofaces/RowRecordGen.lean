-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/RowRecordGen.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/RowRecordGen.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/RowRecordGen.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.RowRecordBlock
import SkewRibbonRecognition.Cofaces.LandingSupportGen

/-!
# The first-order left record at a private row, over an arbitrary field of letters

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:first-response`) and appendix "Cofaces, two-copy
identities, and native residues" (`app:cofaces`, `ph:coface-data`): `leftRecord_private_ordinary`
over any field `K` with a letter sequence `hk` (`hk m = 0` for `m < 0`) whose interlaced
Jacobi-Trudi determinants are nonzero, with the coframe of `J` built from `hk` and the nonvanishing
of `cf_{r+s}` a hypothesis.

* `cofaceGK`, `cfK`: the right coframe of a profile and the left coframe of `J` as a vector on its
  row flag.
* `cfK_relation`: the defining relation of the left null vector.
* `ordinary_blockZero_det_ne_zero_gen`: `det D₀ ≠ 0`.
* `leftRecord_private_ordinary_gen`: `[u¹] L_b = -cf_b / cf_{r+s}` at every private row.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix

section Gen

variable {K : Type*} [Field K] (hk : ℤ → K) (hneg : ∀ m < 0, hk m = 0)
  (hdetK : ∀ {k : ℕ} {ξ ζ : Fin k → ℤ}, StrictAnti ξ → StrictAnti ζ → (∀ i, ζ i ≤ ξ i) →
    (jtK hk ξ ζ).det ≠ 0)

variable {n : ℕ}

/-- The coordinate `G_j = -(T⁻¹ b)_j` of the right coframe at the column `j`, over `K`. -/
noncomputable def cofaceGK (Q : Profile n) (j : Fin n) : K :=
  -(((jtK hk (properRows Q) (properCols Q))⁻¹ *ᵥ fun i => hk (properRows Q i)) j)

/-- The left coframe of the profile `P` as a function of the row, over `K`. -/
noncomputable def cfK (P : Profile n) (x : ℤ) : K :=
  open Classical in
  if x = P.xi 0 then 1
  else if hx : ∃ j : Fin n, P.xi j.succ = x then cofaceGK hk P.rotate (Fin.rev hx.choose) else 0

theorem cfK_xi_zero (P : Profile n) : cfK hk P (P.xi 0) = 1 := by simp [cfK]

theorem cfK_xi_succ (P : Profile n) (j : Fin n) :
    cfK hk P (P.xi j.succ) = cofaceGK hk P.rotate j.rev := by
  classical
  have hne : P.xi j.succ ≠ P.xi 0 := fun h =>
    absurd (P.xi_strictAnti.injective h) (Fin.succ_ne_zero j)
  have hx : ∃ c : Fin n, P.xi c.succ = P.xi j.succ := ⟨j, rfl⟩
  unfold cfK
  rw [if_neg hne, dif_pos hx]
  have : hx.choose = j := Fin.succ_injective _ (P.xi_strictAnti.injective hx.choose_spec)
  rw [this]

include hdetK in
theorem cofaceGK_relation (Q : Profile n) (i : Fin n) :
    ∑ j, hk (properRows Q i - properCols Q j) * cofaceGK hk Q j = -hk (properRows Q i) := by
  have hdet := hdetK (properRows_strictAnti Q) (properCols_strictAnti Q)
    (fun i => Q.zeta_le_xi_succ i)
  have hu : IsUnit (jtK hk (properRows Q) (properCols Q)).det := isUnit_iff_ne_zero.mpr hdet
  have h1 : (jtK hk (properRows Q) (properCols Q)) *ᵥ
      ((jtK hk (properRows Q) (properCols Q))⁻¹ *ᵥ fun i => hk (properRows Q i)) =
      fun i => hk (properRows Q i) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have h2 := congrFun h1 i
  simp only [Matrix.mulVec, dotProduct, jtK, Matrix.of_apply] at h2
  unfold cofaceGK
  simp only [mul_neg, Finset.sum_neg_distrib]
  rw [neg_eq_iff_eq_neg, neg_neg]
  exact h2

include hdetK in
theorem cfK_relation (P : Profile n) (k : Fin n) :
    ∑ x ∈ Finset.univ.image P.xi, cfK hk P x * hk (x - P.zeta k.castSucc) = 0 := by
  rw [Finset.sum_image (fun a _ b _ h => P.xi_strictAnti.injective h), Fin.sum_univ_succ,
    cfK_xi_zero]
  have hrel := cofaceGK_relation hk hdetK P.rotate k.rev
  have hr : properRows P.rotate k.rev = P.xi 0 - P.zeta k.castSucc := by
    simp only [properRows, Profile.xi_rotate, Fin.rev_succ, Fin.rev_rev]
  rw [hr] at hrel
  have hc : ∀ j, properCols P.rotate j = P.xi 0 - P.xi j.rev.succ := fun j => by
    rw [properCols_rotate]; rfl
  simp only [hc] at hrel
  rw [← Equiv.sum_comp Fin.revPerm] at hrel
  simp only [Fin.revPerm_apply, Fin.rev_rev] at hrel
  have e : ∀ j' : Fin n, hk (P.xi 0 - P.zeta k.castSucc - (P.xi 0 - P.xi j'.succ)) =
      hk (P.xi j'.succ - P.zeta k.castSucc) := fun j' => by congr 1; ring
  simp only [e] at hrel
  simp only [cfK_xi_succ, one_mul]
  have : ∑ x : Fin n, cofaceGK hk P.rotate x.rev * hk (P.xi x.succ - P.zeta k.castSucc) =
      ∑ x : Fin n, hk (P.xi x.succ - P.zeta k.castSucc) * cofaceGK hk P.rotate x.rev :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [this, hrel]; ring

end Gen

section GenBlock

variable {K : Type*} [Field K] (hk : ℤ → K) (hneg : ∀ m < 0, hk m = 0)
  (hdetK : ∀ {k : ℕ} {ξ ζ : Fin k → ℤ}, StrictAnti ξ → StrictAnti ζ → (∀ i, ζ i ≤ ξ i) →
    (jtK hk ξ ζ).det ≠ 0)
variable {μ : MarkedInner} {s t : ℤ}
variable (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) (hph : μ.IsPhases s t)
include hμ hW hca hph hdetK

/-- **The constant block `D₀` of an ordinary finer is invertible**, for any listing of the native
rows `X ∩ (0, r)` and the native columns `(Y ∩ [0, r)) \ {t}`. -/
theorem ordinary_blockZero_det_ne_zero_gen {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hCi : Function.Injective C₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX μ.E ∧ 0 < x ∧ x < μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔ y ∈ betaY μ.E ∧ 0 ≤ y ∧ y < μ.period ∧ y ≠ t) :
    (blockZero hk B₀ C₀).det ≠ 0 := by
  classical
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hμ hW hca hph
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hhpos⟩ := ordWords hμ hW hca hph
  set R : Finset ℤ := Finset.univ.image B₀ with hRdef
  set C : Finset ℤ := Finset.univ.image C₀ with hCdef
  have hRc : R.card = k := by rw [hRdef, Finset.card_image_of_injective _ hBi]; simp
  have hCc : C.card = k := by rw [hCdef, Finset.card_image_of_injective _ hCi]; simp
  have hcount : ∀ θ, (C.filter (θ ≤ ·)).card ≤ (R.filter (θ ≤ ·)).card := by
    intro θ
    by_cases h0 : θ ≤ 0
    · have hC' : C.filter (θ ≤ ·) = C := Finset.filter_true_of_mem fun y hy => by
        have := ((hC y).1 hy).2.1; omega
      have hR' : R.filter (θ ≤ ·) = R := Finset.filter_true_of_mem fun y hy => by
        have := ((hB y).1 hy).2.1; omega
      rw [hC', hR', hRc, hCc]
    · push Not at h0
      by_cases hθr : μ.period ≤ θ
      · have : C.filter (θ ≤ ·) = ∅ := Finset.filter_false_of_mem fun y hy => by
          have := ((hC y).1 hy).2.2.1; omega
        rw [this]; exact Nat.zero_le _
      · push Not at hθr
        have hcnt := ordinary_threshold_counts hμ hW hca hph θ h0.le hθr.le
        rw [if_neg (by omega)] at hcnt
        have hpos := hhpos (θ - 1) (by omega) (by omega)
        have h1 : C.filter (θ ≤ ·) ⊆ (betaY μ.E).filter fun y => θ ≤ y ∧ y < μ.period := by
          intro y hy
          obtain ⟨hyC, hθy⟩ := Finset.mem_filter.1 hy
          obtain ⟨hyY, -, hyr, -⟩ := (hC y).1 hyC
          exact Finset.mem_filter.2 ⟨hyY, hθy, hyr⟩
        have h2 : (R.filter (θ ≤ ·)) = (betaX μ.E).filter fun x => θ ≤ x ∧ x < μ.period := by
          ext x
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hx, hθx⟩
            obtain ⟨hxX, -, hxr⟩ := (hB x).1 hx
            exact ⟨hxX, hθx, hxr⟩
          · rintro ⟨hxX, hθx, hxr⟩
            exact ⟨(hB x).2 ⟨hxX, by omega, hxr⟩, hθx⟩
        rw [h2]
        have := Finset.card_le_card h1
        have : (((betaY μ.E).filter fun y => θ ≤ y ∧ y < μ.period).card : ℤ) ≤
            (((betaX μ.E).filter fun x => θ ≤ x ∧ x < μ.period).card : ℤ) := by linarith
        exact le_trans (Finset.card_le_card h1) (by exact_mod_cast this)
  set ξ := decEnum R hRc with hξ
  set ζ := decEnum C hCc with hζ
  have hle : ∀ i, ζ i ≤ ξ i := decEnum_le_of_count hRc hCc hcount
  have hdet := hdetK (decEnum_strictAnti R hRc) (decEnum_strictAnti C hCc) hle
  obtain ⟨e, he⟩ := exists_equiv_of_values B₀ ξ hBi (decEnum_strictAnti R hRc).injective
    fun v => ⟨fun ⟨x, hx⟩ => exists_decEnum R hRc (hx ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x)),
      fun ⟨i, hi⟩ => by
        have : decEnum R hRc i ∈ Finset.univ.image B₀ := decEnum_mem R hRc i
        obtain ⟨x, -, hx⟩ := Finset.mem_image.1 this
        exact ⟨x, hx.trans hi⟩⟩
  obtain ⟨f, hf⟩ := exists_equiv_of_values C₀ ζ hCi (decEnum_strictAnti C hCc).injective
    fun v => ⟨fun ⟨x, hx⟩ => exists_decEnum C hCc (hx ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x)),
      fun ⟨i, hi⟩ => by
        have : decEnum C hCc i ∈ Finset.univ.image C₀ := decEnum_mem C hCc i
        obtain ⟨x, -, hx⟩ := Finset.mem_image.1 this
        exact ⟨x, hx.trans hi⟩⟩
  have hM : blockZero hk B₀ C₀ = ((jtK hk ξ ζ).submatrix (f.symm.trans e) id).submatrix f f := by
    ext b c
    simp only [blockZero, jtK, Matrix.of_apply, Matrix.submatrix_apply,
      Equiv.trans_apply, Equiv.symm_apply_apply, id, he, hf]
  rw [hM, Matrix.det_submatrix_equiv_self, Matrix.det_permute]
  have hs : ∀ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤˣ) : K) ≠ 0 := fun σ => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  exact mul_ne_zero (hs _) hdet

include hneg in
/-- **The first-order left record of an ordinary finer at a private row is `-cf_b / cf_{r+s}`**, with
`cf` the left coframe of `J`.  The listings `B₀`, `C₀` of the native rows and columns are arbitrary. -/
theorem leftRecord_private_ordinary_gen {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hCi : Function.Injective C₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX μ.E ∧ 0 < x ∧ x < μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔ y ∈ betaY μ.E ∧ 0 ≤ y ∧ y < μ.period ∧ y ≠ t)
    (hcf0 : cfK hk (cellProfile μ.E).2 ((μ.period : ℤ) + s) ≠ 0)
    (b : Fin k) (hb : (μ.width : ℤ) < B₀ b) :
    PowerSeries.coeff 1 (leftRecord hk μ.period.toNat s B₀ C₀ b) =
      -cfK hk (cellProfile μ.E).2 (B₀ b) / cfK hk (cellProfile μ.E).2 (μ.period + s) := by
  classical
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, -⟩ := ordWords hμ hW hca hph
  obtain ⟨hXlow, hXr, hsX, hXhigh, hWX⟩ := ordinary_row_flag hμ hW hca hph
  have hcol := ordinary_col_flag hμ hW hca hph
  have hrz : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  have hsW : s ∈ ordMarkRows μ s := mem_ordMarkRows.2 (Or.inl rfl)
  have hcard : Fintype.card {b : Fin k // (μ.width : ℤ) < B₀ b} =
      Fintype.card {c : Fin k // (μ.width : ℤ) < C₀ c} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have h1 : (Finset.univ.filter fun b : Fin k => (μ.width : ℤ) < B₀ b).card =
        ((betaX μ.E).filter fun x => (μ.width : ℤ) < x ∧ x < μ.period).card := by
      rw [← Finset.card_image_of_injective _ hBi]
      congr 1; ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨b', hb', rfl⟩
        obtain ⟨hx, -, hr⟩ := (hB _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ b'))
        exact ⟨hx, hb', hr⟩
      · rintro ⟨hx, hv, hr⟩
        obtain ⟨b', -, rfl⟩ := Finset.mem_image.1 ((hB x).2 ⟨hx, by omega, hr⟩)
        exact ⟨b', hv, rfl⟩
    have h2 : (Finset.univ.filter fun c : Fin k => (μ.width : ℤ) < C₀ c).card =
        ((betaY μ.E).filter fun y => (μ.width : ℤ) < y ∧ y < μ.period).card := by
      rw [← Finset.card_image_of_injective _ hCi]
      congr 1; ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨c', hc', rfl⟩
        obtain ⟨hy, -, hr, -⟩ := (hC _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ c'))
        exact ⟨hy, hc', hr⟩
      · rintro ⟨hy, hv, hr⟩
        obtain ⟨c', -, rfl⟩ := Finset.mem_image.1
          ((hC y).2 ⟨hy, by omega, hr, by omega⟩)
        exact ⟨c', hv, rfl⟩
    rw [h1, h2]
    exact ordinary_private_count hμ hW hca hph
  have h0 := ordinary_blockZero_det_ne_zero_gen hk hdetK hμ hW hca hph B₀ C₀ hBi hCi hB hC
  have key := leftRecord_private_of_flags hk hneg μ.period.toNat s t μ.width (by omega) hsv
    (by omega) (by omega) (betaX μ.E) (betaY μ.E) (ordMarkRows μ s) hXlow
    (by rw [hrz]; exact hXr) (by rw [hrz]; exact hXhigh) (by rw [hrz]; exact hWX)
    (fun w => mem_ordMarkRows) hsX B₀ C₀ hBi (by rw [hrz]; exact hB) (by rw [hrz]; exact hC)
    (by rw [hrz]; exact hcol) h0 hcard (cfK hk (cellProfile μ.E).2) ?_ (by rw [hrz]; exact hcf0) b hb
  · rw [hrz] at key; exact key
  · intro y hy hy0
    obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hy
    have hk' : k' ≠ Fin.last _ := fun h => hy0 (by rw [h, Profile.zeta_last])
    obtain ⟨k'', rfl⟩ := Fin.exists_castSucc_eq.2 hk'
    exact cfK_relation hk hdetK _ k''


end GenBlock


section Local

variable {K : Type*} [Field K] (hk : ℤ → K) (hneg : ∀ m < 0, hk m = 0)

variable {n : ℕ}

theorem cofaceGK_relation_det (Q : Profile n)
    (hdet : (jtK hk (properRows Q) (properCols Q)).det ≠ 0) (i : Fin n) :
    ∑ j, hk (properRows Q i - properCols Q j) * cofaceGK hk Q j = -hk (properRows Q i) := by
  have hu : IsUnit (jtK hk (properRows Q) (properCols Q)).det := isUnit_iff_ne_zero.mpr hdet
  have h1 : (jtK hk (properRows Q) (properCols Q)) *ᵥ
      ((jtK hk (properRows Q) (properCols Q))⁻¹ *ᵥ fun i => hk (properRows Q i)) =
      fun i => hk (properRows Q i) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have h2 := congrFun h1 i
  simp only [Matrix.mulVec, dotProduct, jtK, Matrix.of_apply] at h2
  unfold cofaceGK
  simp only [mul_neg, Finset.sum_neg_distrib]
  rw [neg_eq_iff_eq_neg, neg_neg]
  exact h2

theorem cfK_relation_det (P : Profile n)
    (hdet : (jtK hk (properRows P.rotate) (properCols P.rotate)).det ≠ 0) (k : Fin n) :
    ∑ x ∈ Finset.univ.image P.xi, cfK hk P x * hk (x - P.zeta k.castSucc) = 0 := by
  rw [Finset.sum_image (fun a _ b _ h => P.xi_strictAnti.injective h), Fin.sum_univ_succ,
    cfK_xi_zero]
  have hrel := cofaceGK_relation_det hk P.rotate hdet k.rev
  have hr : properRows P.rotate k.rev = P.xi 0 - P.zeta k.castSucc := by
    simp only [properRows, Profile.xi_rotate, Fin.rev_succ, Fin.rev_rev]
  rw [hr] at hrel
  have hc : ∀ j, properCols P.rotate j = P.xi 0 - P.xi j.rev.succ := fun j => by
    rw [properCols_rotate]; rfl
  simp only [hc] at hrel
  rw [← Equiv.sum_comp Fin.revPerm] at hrel
  simp only [Fin.revPerm_apply, Fin.rev_rev] at hrel
  have e : ∀ j' : Fin n, hk (P.xi 0 - P.zeta k.castSucc - (P.xi 0 - P.xi j'.succ)) =
      hk (P.xi j'.succ - P.zeta k.castSucc) := fun j' => by congr 1; ring
  simp only [e] at hrel
  simp only [cfK_xi_succ, one_mul]
  have : ∑ x : Fin n, cofaceGK hk P.rotate x.rev * hk (P.xi x.succ - P.zeta k.castSucc) =
      ∑ x : Fin n, hk (P.xi x.succ - P.zeta k.castSucc) * cofaceGK hk P.rotate x.rev :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [this, hrel]; ring

end Local

section LocalBlock

variable {K : Type*} [Field K] (hk : ℤ → K) (hneg : ∀ m < 0, hk m = 0)
variable {μ : MarkedInner} {s t : ℤ}
variable (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) (hph : μ.IsPhases s t)
include hμ hW hca hph hneg

/-- **The first-order left record of an ordinary finer at a private row is `-cf_b / cf_{r+s}`**, with
`cf` the left coframe of `J`.  The listings `B₀`, `C₀` of the native rows and columns are arbitrary. -/
theorem leftRecord_private_ordinary_det {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hCi : Function.Injective C₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX μ.E ∧ 0 < x ∧ x < μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔ y ∈ betaY μ.E ∧ 0 ≤ y ∧ y < μ.period ∧ y ≠ t)
    (h0 : (blockZero hk B₀ C₀).det ≠ 0)
    (hdetT : (jtK hk (properRows (cellProfile μ.E).2.rotate)
      (properCols (cellProfile μ.E).2.rotate)).det ≠ 0)
    (hcf0 : cfK hk (cellProfile μ.E).2 ((μ.period : ℤ) + s) ≠ 0)
    (b : Fin k) (hb : (μ.width : ℤ) < B₀ b) :
    PowerSeries.coeff 1 (leftRecord hk μ.period.toNat s B₀ C₀ b) =
      -cfK hk (cellProfile μ.E).2 (B₀ b) / cfK hk (cellProfile μ.E).2 (μ.period + s) := by
  classical
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, -⟩ := ordWords hμ hW hca hph
  obtain ⟨hXlow, hXr, hsX, hXhigh, hWX⟩ := ordinary_row_flag hμ hW hca hph
  have hcol := ordinary_col_flag hμ hW hca hph
  have hrz : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  have hsW : s ∈ ordMarkRows μ s := mem_ordMarkRows.2 (Or.inl rfl)
  have hcard : Fintype.card {b : Fin k // (μ.width : ℤ) < B₀ b} =
      Fintype.card {c : Fin k // (μ.width : ℤ) < C₀ c} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have h1 : (Finset.univ.filter fun b : Fin k => (μ.width : ℤ) < B₀ b).card =
        ((betaX μ.E).filter fun x => (μ.width : ℤ) < x ∧ x < μ.period).card := by
      rw [← Finset.card_image_of_injective _ hBi]
      congr 1; ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨b', hb', rfl⟩
        obtain ⟨hx, -, hr⟩ := (hB _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ b'))
        exact ⟨hx, hb', hr⟩
      · rintro ⟨hx, hv, hr⟩
        obtain ⟨b', -, rfl⟩ := Finset.mem_image.1 ((hB x).2 ⟨hx, by omega, hr⟩)
        exact ⟨b', hv, rfl⟩
    have h2 : (Finset.univ.filter fun c : Fin k => (μ.width : ℤ) < C₀ c).card =
        ((betaY μ.E).filter fun y => (μ.width : ℤ) < y ∧ y < μ.period).card := by
      rw [← Finset.card_image_of_injective _ hCi]
      congr 1; ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨c', hc', rfl⟩
        obtain ⟨hy, -, hr, -⟩ := (hC _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ c'))
        exact ⟨hy, hc', hr⟩
      · rintro ⟨hy, hv, hr⟩
        obtain ⟨c', -, rfl⟩ := Finset.mem_image.1
          ((hC y).2 ⟨hy, by omega, hr, by omega⟩)
        exact ⟨c', hv, rfl⟩
    rw [h1, h2]
    exact ordinary_private_count hμ hW hca hph
  have key := leftRecord_private_of_flags hk hneg μ.period.toNat s t μ.width (by omega) hsv
    (by omega) (by omega) (betaX μ.E) (betaY μ.E) (ordMarkRows μ s) hXlow
    (by rw [hrz]; exact hXr) (by rw [hrz]; exact hXhigh) (by rw [hrz]; exact hWX)
    (fun w => mem_ordMarkRows) hsX B₀ C₀ hBi (by rw [hrz]; exact hB) (by rw [hrz]; exact hC)
    (by rw [hrz]; exact hcol) h0 hcard (cfK hk (cellProfile μ.E).2) ?_ (by rw [hrz]; exact hcf0) b hb
  · rw [hrz] at key; exact key
  · intro y hy hy0
    obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hy
    have hk' : k' ≠ Fin.last _ := fun h => hy0 (by rw [h, Profile.zeta_last])
    obtain ⟨k'', rfl⟩ := Fin.exists_castSucc_eq.2 hk'
    exact cfK_relation_det hk _ hdetT k''



end LocalBlock

end SkewRibbonRecognition
