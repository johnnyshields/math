-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionPortBlock.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionPortBlock.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionPortBlock.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionBlockPos
import SkewRibbonRecognition.Completion.SourceReductionBlockInv

/-!
# The diagonal block of the inverse of the native matrix at an interior block

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The actual source blocks
and endpoint records"): the native matrix is block lower triangular for the block index
`natBlock i = pot (label i)`, so its inverse is as well (`natN_inv_zero`), and the diagonal block
of `N⁻¹` at the marked block `2X` is `JT(B₊, C₊)⁻¹` (`natN_inv_block`), the interior version of
`native_first_inv` and `native_last_inv`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset

variable {K : Type*} [Field K]

section native

variable {r v : ℤ} {Bp Bm Cp Cm : Finset ℤ} (d : NativeData r v Bp Bm Cp Cm)
include d

/-- The block index of a sorted position of the native list: the potential of its row label. -/
noncomputable def natBlock (r v : ℤ) (Bp Bm : Finset ℤ) (M : ℕ) {k : ℕ}
    (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k) (i : Fin k) : ℕ :=
  (pot r v ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI i)).toNat

theorem natBlock_cast (M : ℕ) {k : ℕ}
    (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k) (i : Fin k) :
    ((natBlock r v Bp Bm M hI i : ℕ) : ℤ) =
      pot r v ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI i) := by
  obtain ⟨a, _, ha⟩ := pot_emb_nat (r_pos d) d.hv d.hv0 d.hp d.hm hI i
  unfold natBlock
  rw [ha]; simp

theorem natN_zero_of_block_lt (h : ℤ → K) (hneg : ∀ n : ℤ, n < 0 → h n = 0) (M : ℕ) {k : ℕ}
    (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k)
    (hC : (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).card = k) (i j : Fin k)
    (hij : natBlock r v Bp Bm M hI i < natBlock r v Bp Bm M hI j) :
    natN h r Bp Bm Cp Cm M hI hC i j = 0 := by
  have h1 := natBlock_cast d M hI i
  have h2 := natBlock_cast d M hI j
  have h3 := pot_orderEmb_eq d (r_pos d) (2 * M + 1) hI hC j
  unfold natN jtMat
  simp only [Matrix.of_apply]
  apply hneg
  by_contra hge
  push Not at hge
  have := pot_mono (r_pos d) (v := v) (sub_nonneg.1 hge)
  have h4 : ((natBlock r v Bp Bm M hI i : ℕ) : ℤ) < natBlock r v Bp Bm M hI j := by exact_mod_cast hij
  omega

theorem natN_inv_zero (h : ℤ → K) (hneg : ∀ n : ℤ, n < 0 → h n = 0) (M : ℕ) {k : ℕ}
    (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k)
    (hC : (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).card = k)
    (hB : jtDet h Bp Cp ≠ 0) (hC' : jtDet h Bm Cm ≠ 0) (i j : Fin k)
    (hij : natBlock r v Bp Bm M hI i < natBlock r v Bp Bm M hI j) :
    (natN h r Bp Bm Cp Cm M hI hC)⁻¹ i j = 0 :=
  blockLower_inv _ (natBlock r v Bp Bm M hI) (natN_zero_of_block_lt d h hneg M hI hC)
    (isUnit_iff_ne_zero.2 (nat_det_ne d h hneg M hI hC hB hC')) i j hij

omit d in
theorem card_chain_mono {m n : ℕ} (hmn : m ≤ n) :
    (chainUnion (nativeBlock r Bp Bm) m).card ≤ (chainUnion (nativeBlock r Bp Bm) n).card :=
  Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono hmn))

/-- The positions of block `2X` are exactly the window `a_X ≤ c < a_X + |B₊|`. -/
theorem natBlock_eq_iff {X M : ℕ} (hXM : X ≤ M) {k : ℕ}
    (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k) (c : Fin k) :
    natBlock r v Bp Bm M hI c = 2 * X ↔
      (chainUnion (nativeBlock r Bp Bm) (2 * X)).card ≤ (c : ℕ) ∧
        (c : ℕ) < (chainUnion (nativeBlock r Bp Bm) (2 * X)).card + Bp.card := by
  have h1 := pot_row_lt_iff d (m := 2 * X) (by omega) hI c
  have h2 := pot_row_lt_iff d (m := 2 * X + 1) (by omega) hI c
  rw [card_chain_succ d X] at h2
  have h3 := natBlock_cast d M hI c
  constructor
  · intro h
    rw [h] at h3
    push_cast at h3
    constructor
    · by_contra hlt; push Not at hlt; have := h1.1 hlt; omega
    · by_contra hge; push Not at hge
      have : ¬ (c : ℕ) < (chainUnion (nativeBlock r Bp Bm) (2 * X)).card + Bp.card := by omega
      have := mt h2.2 this
      omega
  · rintro ⟨ha, hb⟩
    have := h2.1 hb
    have : ¬ pot r v ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI c) <
        2 * X := fun h => by have := h1.2 h; omega
    omega

/-- **The diagonal block of `N⁻¹` at the marked block `2X`** (`rt:principal-star`): for positions
`a_X + a'` and `a_X + a` it is `JT(B₊, C₊)⁻¹ a' a`. -/
theorem natN_inv_block (h : ℤ → K) (hneg : ∀ n : ℤ, n < 0 → h n = 0) {X M : ℕ} (hXM : X ≤ M)
    {k : ℕ} (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k)
    (hC : (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).card = k)
    (hB : jtDet h Bp Cp ≠ 0) (hC' : jtDet h Bm Cm ≠ 0) (i j : Fin k) (a' a : Fin Bp.card)
    (hi : (i : ℕ) = (chainUnion (nativeBlock r Bp Bm) (2 * X)).card + a')
    (hj : (j : ℕ) = (chainUnion (nativeBlock r Bp Bm) (2 * X)).card + a) :
    (natN h r Bp Bm Cp Cm M hI hC)⁻¹ i j = (jtMat h Bp Cp rfl d.hcp.symm)⁻¹ a' a := by
  have hle : (chainUnion (nativeBlock r Bp Bm) (2 * X)).card + Bp.card ≤ k := by
    rw [← card_chain_succ d X, ← hI]; exact card_chain_mono (by omega)
  let ι : Fin Bp.card → {c : Fin k // natBlock r v Bp Bm M hI c = 2 * X} := fun a =>
    ⟨⟨(chainUnion (nativeBlock r Bp Bm) (2 * X)).card + a, by have := a.2; omega⟩,
      (natBlock_eq_iff d hXM hI _).2 ⟨by simp, by simp⟩⟩
  have hbij : Function.Bijective ι := by
    constructor
    · intro a1 a2 h12
      have := congrArg (fun z : {c : Fin k // natBlock r v Bp Bm M hI c = 2 * X} => (z.1 : ℕ)) h12
      simp only [ι] at this
      exact Fin.ext (by omega)
    · rintro ⟨c, hc⟩
      obtain ⟨h1, h2⟩ := (natBlock_eq_iff d hXM hI c).1 hc
      exact ⟨⟨(c : ℕ) - (chainUnion (nativeBlock r Bp Bm) (2 * X)).card, by omega⟩,
        Subtype.ext (Fin.ext (by simp only [ι]; omega))⟩
  let e := Equiv.ofBijective ι hbij
  have hdet := isUnit_iff_ne_zero.2 (nat_det_ne d h hneg M hI hC hB hC')
  have hmain := inv_blockEntry (natN h r Bp Bm Cp Cm M hI hC) (natBlock r v Bp Bm M hI)
    (natN_zero_of_block_lt d h hneg M hI hC) hdet (2 * X)
  have hsub : (blockSub (natN h r Bp Bm Cp Cm M hI hC) (natBlock r v Bp Bm M hI) (2 * X)).submatrix
      e e = jtMat h Bp Cp rfl d.hcp.symm := by
    ext a1 a2
    simp only [blockSub, Matrix.submatrix_apply, e, Equiv.ofBijective_apply, natN, jtMat,
      Matrix.of_apply, ι]
    rw [native_emb_block d hXM hI _ a1 rfl,
      native_emb_block_col d hXM hC _ (Fin.cast d.hcp a2) rfl, orderEmb_cast Cp d.hcp.symm a2]
    ring_nf
  have hW : (blockSub (natN h r Bp Bm Cp Cm M hI hC)⁻¹ (natBlock r v Bp Bm M hI) (2 * X)).submatrix
      e e * jtMat h Bp Cp rfl d.hcp.symm = 1 := by
    rw [← hsub, Matrix.submatrix_mul_equiv, hmain]
    ext a1 a2
    simp [Matrix.one_apply, e.injective.eq_iff]
  have hJ := Matrix.inv_eq_left_inv hW
  rw [hJ]
  have hi' : i = (ι a').1 := Fin.ext (by simpa [ι] using hi)
  have hj' : j = (ι a).1 := Fin.ext (by simpa [ι] using hj)
  rw [hi', hj']
  rfl

end native

end SkewRibbonRecognition
