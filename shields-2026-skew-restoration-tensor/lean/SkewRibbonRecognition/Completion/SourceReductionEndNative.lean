-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionEndNative.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionEndNative.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionEndNative.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionEndSeeds
import SkewRibbonRecognition.Completion.SourceReductionJTInsert

/-!
# The first and last blocks of the native Jacobi--Trudi matrix

Formalizes the extreme-block decomposition of `shields-2026-skew-ribbon-recognition.tex`
(`rt:principal-star`, "The actual source blocks and endpoint records"): the native list
`I_M = ⨆ blocks 0..2M` splits as the first marked block `B₊` below everything else, and as
everything else below the last marked block `rM + B₊`.  Hence the inverse of the native matrix
has first diagonal block `JT(B₊, C₊)⁻¹` and last diagonal block the same matrix (the last block
is a translate of the first).  Sums of rows of `N⁻¹` against the border entries then reduce to
`JT(B₊, C₊)⁻¹` (`first_row_sum`, `last_col_sum`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset

variable {K : Type*} [Field K]

/-! ### Generic reductions to the extreme blocks -/

section generic

variable (h : ℤ → K) {I₁ I₂ C₁ C₂ : Finset ℤ}

theorem orderEmb_union_left (I : Finset ℤ) (hIe : I = I₁ ∪ I₂)
    (hIs : ∀ x ∈ I₁, ∀ y ∈ I₂, x < y) {k : ℕ}
    (hu : I.card = k) (hk : k = I₁.card + I₂.card) (i : Fin k) (i' : Fin I₁.card)
    (hi : (i : ℕ) = i') :
    I.orderEmbOfFin hu i = I₁.orderEmbOfFin rfl i' := by
  subst hIe hk
  rw [orderEmbOfFin_union hIs rfl rfl hu]
  have : i = Fin.castAdd I₂.card i' := Fin.ext (by simpa using hi)
  subst this
  simp

theorem orderEmb_union_right (I : Finset ℤ) (hIe : I = I₁ ∪ I₂)
    (hIs : ∀ x ∈ I₁, ∀ y ∈ I₂, x < y) {k : ℕ}
    (hu : I.card = k) (hk : k = I₁.card + I₂.card) (i : Fin k) (i' : Fin I₂.card)
    (hi : (i : ℕ) = I₁.card + i') :
    I.orderEmbOfFin hu i = I₂.orderEmbOfFin rfl i' := by
  subst hIe hk
  rw [orderEmbOfFin_union hIs rfl rfl hu]
  have : i = Fin.natAdd I₁.card i' := Fin.ext (by simpa using hi)
  subst this
  simp

end generic

/-! ### Translation of a Jacobi--Trudi matrix -/

theorem jtMat_shiftSet (h : ℤ → K) (c : ℤ) {I C : Finset ℤ} {k : ℕ} (hI : I.card = k)
    (hC : C.card = k) (hI' : (shiftSet c I).card = k) (hC' : (shiftSet c C).card = k) :
    jtMat h (shiftSet c I) (shiftSet c C) hI' hC' = jtMat h I C hI hC := by
  ext i j
  simp only [jtMat, Matrix.of_apply, orderEmbOfFin_shiftSet c hI, orderEmbOfFin_shiftSet c hC]
  congr 1; ring

theorem orderEmb_cast (I : Finset ℤ) {k : ℕ} (hI : I.card = k) (i : Fin k) :
    I.orderEmbOfFin hI i = I.orderEmbOfFin rfl (Fin.cast hI.symm i) := by
  subst hI; rfl

theorem orderEmb_shiftSet_cast (c : ℤ) (I : Finset ℤ) (a : Fin (shiftSet c I).card) :
    (shiftSet c I).orderEmbOfFin rfl a = I.orderEmbOfFin rfl (Fin.cast (card_shiftSet c I) a) + c :=
  by
  rw [orderEmbOfFin_shiftSet c (I := I) (card_shiftSet c I).symm rfl a,
    orderEmb_cast I (card_shiftSet c I).symm a]

/-- The inverse of a translated Jacobi--Trudi matrix is the translate of the inverse, up to the
cardinality cast. -/
theorem jtMat_shiftSet_inv (h : ℤ → K) (c : ℤ) {I C : Finset ℤ} (hc : I.card = C.card)
    (hs : (shiftSet c I).card = (shiftSet c C).card) (i j : Fin (shiftSet c I).card) :
    (jtMat h (shiftSet c I) (shiftSet c C) rfl hs.symm)⁻¹ i j =
      (jtMat h I C rfl hc.symm)⁻¹ (Fin.cast (card_shiftSet c I) i)
        (Fin.cast (card_shiftSet c I) j) := by
  have e : (shiftSet c I).card = I.card := card_shiftSet c I
  have hsub : jtMat h (shiftSet c I) (shiftSet c C) rfl hs.symm =
      (jtMat h I C rfl hc.symm).submatrix (finCongr e) (finCongr e) := by
    ext a b
    have h1 : (shiftSet c I).orderEmbOfFin rfl a = I.orderEmbOfFin rfl (Fin.cast e a) + c := by
      rw [orderEmbOfFin_shiftSet c (I := I) e.symm rfl a, orderEmb_cast I e.symm a]
    have h2 : (shiftSet c C).orderEmbOfFin hs.symm b = C.orderEmbOfFin hc.symm (Fin.cast e b) + c := by
      rw [orderEmbOfFin_shiftSet c (I := C) (by rw [← hc]; exact e.symm) hs.symm b,
        orderEmb_cast C _ b]
      rfl
    simp only [jtMat, Matrix.of_apply, Matrix.submatrix_apply, h1, h2, finCongr_apply]
    congr 1; ring
  rw [hsub, Matrix.inv_submatrix_equiv]
  rfl

/-! ### The chain decomposition -/

/-- The union of the blocks `1, …, n`. -/
def tailChain (R : ℕ → Finset ℤ) (n : ℕ) : Finset ℤ := (Finset.Ico 1 (n + 1)).biUnion R

theorem chainUnion_succ_head (R : ℕ → Finset ℤ) (n : ℕ) :
    chainUnion R (n + 1) = R 0 ∪ tailChain R n := by
  ext x
  simp only [chainUnion, tailChain, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_Ico]
  constructor
  · rintro ⟨a, ha, hx⟩
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · exact Or.inl hx
    · exact Or.inr ⟨a, ⟨hpos, ha⟩, hx⟩
  · rintro (hx | ⟨a, ⟨h1, h2⟩, hx⟩)
    · exact ⟨0, by omega, hx⟩
    · exact ⟨a, h2, hx⟩

theorem shiftSet_zero (S : Finset ℤ) : shiftSet 0 S = S := by
  simp [shiftSet]

theorem nativeBlock_zero (r : ℤ) (Bp Bm : Finset ℤ) : nativeBlock r Bp Bm 0 = Bp := by
  simp [nativeBlock, shiftSet_zero]

theorem nativeBlock_two_mul (r : ℤ) (Bp Bm : Finset ℤ) (M : ℕ) :
    nativeBlock r Bp Bm (2 * M) = shiftSet (r * M) Bp := by
  have e1 : (2 * M) % 2 = 0 := by omega
  have e2 : (2 * M) / 2 = M := by omega
  simp [nativeBlock, e1, e2]

section native

variable {r v : ℤ} {Bp Bm Cp Cm : Finset ℤ} (d : NativeData r v Bp Bm Cp Cm)
include d

theorem tail_sep (M : ℕ) :
    (∀ x ∈ Bp, ∀ y ∈ tailChain (nativeBlock r Bp Bm) (2 * M), x < y) := by
  intro x hx y hy
  obtain ⟨a, ha, hya⟩ := Finset.mem_biUnion.1 hy
  have := d.rr (a := 0) (b := a) (Finset.mem_Ico.1 ha).1 x (by rwa [nativeBlock_zero]) y hya
  exact this

theorem tail_sep_col (M : ℕ) :
    (∀ x ∈ Cp, ∀ y ∈ tailChain (nativeBlock r Cp Cm) (2 * M), x < y) := by
  intro x hx y hy
  obtain ⟨a, ha, hya⟩ := Finset.mem_biUnion.1 hy
  exact d.cc (a := 0) (b := a) (Finset.mem_Ico.1 ha).1 x (by rwa [nativeBlock_zero]) y hya

theorem tail_zero (h : ℤ → K) (hneg : ∀ n : ℤ, n < 0 → h n = 0) (M : ℕ) :
    ∀ x ∈ Bp, ∀ y ∈ tailChain (nativeBlock r Cp Cm) (2 * M), h (x - y) = 0 := by
  intro x hx y hy
  obtain ⟨a, ha, hya⟩ := Finset.mem_biUnion.1 hy
  exact hneg _ (sub_neg.2 (d.rc (a := 0) (b := a) (Finset.mem_Ico.1 ha).1 x
    (by rwa [nativeBlock_zero]) y hya))

theorem tail_disj (M : ℕ) :
    Disjoint Bp (tailChain (nativeBlock r Bp Bm) (2 * M)) :=
  Finset.disjoint_left.2 fun x hx hx' => lt_irrefl x (tail_sep d M x hx x hx')

theorem tail_disj_col (M : ℕ) :
    Disjoint Cp (tailChain (nativeBlock r Cp Cm) (2 * M)) :=
  Finset.disjoint_left.2 fun x hx hx' => lt_irrefl x (tail_sep_col d M x hx x hx')

theorem chain_card_eq (n : ℕ) :
    (chainUnion (nativeBlock r Bp Bm) n).card = (chainUnion (nativeBlock r Cp Cm) n).card := by
  rw [chainUnion_card _ (fun a b hab => d.rr hab), chainUnion_card _ (fun a b hab => d.cc hab)]
  exact Finset.sum_congr rfl fun a _ => d.card_block a

theorem tail_card (M : ℕ) :
    (tailChain (nativeBlock r Bp Bm) (2 * M)).card =
      (tailChain (nativeBlock r Cp Cm) (2 * M)).card := by
  have hcu := chain_card_eq d (2 * M + 1)
  rw [chainUnion_succ_head, chainUnion_succ_head, nativeBlock_zero, nativeBlock_zero,
    Finset.card_union_of_disjoint (tail_disj d M),
    Finset.card_union_of_disjoint (tail_disj_col d M), d.hcp] at hcu
  omega

theorem last_sep (M : ℕ) :
    ∀ x ∈ chainUnion (nativeBlock r Bp Bm) (2 * M), ∀ y ∈ shiftSet (r * M) Bp, x < y := by
  intro x hx y hy
  obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 hx
  rw [← nativeBlock_two_mul r Bp Bm M] at hy
  exact d.rr (a := a) (b := 2 * M) (Finset.mem_range.1 ha) x hxa y hy

theorem last_sep_col (M : ℕ) :
    ∀ x ∈ chainUnion (nativeBlock r Cp Cm) (2 * M), ∀ y ∈ shiftSet (r * M) Cp, x < y := by
  intro x hx y hy
  obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 hx
  rw [← nativeBlock_two_mul r Cp Cm M] at hy
  exact d.cc (a := a) (b := 2 * M) (Finset.mem_range.1 ha) x hxa y hy

theorem last_zero (h : ℤ → K) (hneg : ∀ n : ℤ, n < 0 → h n = 0) (M : ℕ) :
    ∀ x ∈ chainUnion (nativeBlock r Bp Bm) (2 * M), ∀ y ∈ shiftSet (r * M) Cp, h (x - y) = 0 := by
  intro x hx y hy
  obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 hx
  rw [← nativeBlock_two_mul r Cp Cm M] at hy
  exact hneg _ (sub_neg.2 (d.rc (a := a) (b := 2 * M) (Finset.mem_range.1 ha) x hxa y hy))

theorem last_card (M : ℕ) :
    (chainUnion (nativeBlock r Bp Bm) (2 * M)).card =
      (chainUnion (nativeBlock r Cp Cm) (2 * M)).card := chain_card_eq d (2 * M)

/-- The determinant of the whole native matrix. -/
theorem native_det (h : ℤ → K) (hneg : ∀ n : ℤ, n < 0 → h n = 0) (M : ℕ) :
    jtDet h (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
        (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) =
      jtDet h Bp Cp ^ (M + 1) * jtDet h Bm Cm ^ M :=
  det_native h hneg d.hv d.hv0 d.hp d.hm d.hp' d.hm' d.hcp d.hcm M

/-- **The first diagonal block of `N⁻¹`** (`rt:principal-star`): the inverse of the native
Jacobi--Trudi matrix has first block `JT(B₊, C₊)⁻¹` and zero from the first block to the rest. -/
theorem native_first_inv (h : ℤ → K) (hneg : ∀ n : ℤ, n < 0 → h n = 0) (M : ℕ) {k : ℕ}
    (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k)
    (hC : (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).card = k)
    (hB : jtDet h Bp Cp ≠ 0) (hC' : jtDet h Bm Cm ≠ 0) :
    (∀ (i j : Fin k) (i' j' : Fin Bp.card), (i : ℕ) = i' → (j : ℕ) = j' →
        (jtMat h _ _ hI hC)⁻¹ i j = (jtMat h Bp Cp rfl d.hcp.symm)⁻¹ i' j') ∧
    (∀ (i j : Fin k), (i : ℕ) < Bp.card → Bp.card ≤ (j : ℕ) → (jtMat h _ _ hI hC)⁻¹ i j = 0) := by
  have hIe : chainUnion (nativeBlock r Bp Bm) (2 * M + 1) =
      Bp ∪ tailChain (nativeBlock r Bp Bm) (2 * M) := by
    rw [chainUnion_succ_head, nativeBlock_zero]
  have hCe : chainUnion (nativeBlock r Cp Cm) (2 * M + 1) =
      Cp ∪ tailChain (nativeBlock r Cp Cm) (2 * M) := by
    rw [chainUnion_succ_head, nativeBlock_zero]
  have hu := jtDet_union h (tail_sep d M) (tail_sep_col d M) d.hcp (tail_card d M)
    (tail_zero d h hneg M)
  have hN := native_det d h hneg M
  rw [hIe, hCe, hu] at hN
  have hDne : jtDet h (tailChain (nativeBlock r Bp Bm) (2 * M))
      (tailChain (nativeBlock r Cp Cm) (2 * M)) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hN
    exact mul_ne_zero (pow_ne_zero _ hB) (pow_ne_zero _ hC') hN.symm
  have := jtMat_union_inv_nat h _ _ hIe hCe hI hC (tail_sep d M) (tail_sep_col d M) d.hcp
    (tail_card d M) (tail_zero d h hneg M)
    (by rw [det_jtMat]; exact isUnit_iff_ne_zero.2 hB)
    (by rw [det_jtMat]; exact isUnit_iff_ne_zero.2 hDne)
  exact ⟨this.1, this.2.1⟩

/-- **The last diagonal block of `N⁻¹`**: the inverse has last block `JT(B₊, C₊)⁻¹` (the last
native block is the translate `rM + B₊`) and zero from the first `a` indices to the last block. -/
theorem native_last_inv (h : ℤ → K) (hneg : ∀ n : ℤ, n < 0 → h n = 0) (M : ℕ) {k : ℕ}
    (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k)
    (hC : (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).card = k)
    (hB : jtDet h Bp Cp ≠ 0) (hC' : jtDet h Bm Cm ≠ 0) :
    (∀ (i j : Fin k) (i' j' : Fin Bp.card),
        (i : ℕ) = (chainUnion (nativeBlock r Bp Bm) (2 * M)).card + i' →
        (j : ℕ) = (chainUnion (nativeBlock r Bp Bm) (2 * M)).card + j' →
        (jtMat h _ _ hI hC)⁻¹ i j = (jtMat h Bp Cp rfl d.hcp.symm)⁻¹ i' j') ∧
    (∀ (i j : Fin k), (i : ℕ) < (chainUnion (nativeBlock r Bp Bm) (2 * M)).card →
        (chainUnion (nativeBlock r Bp Bm) (2 * M)).card ≤ (j : ℕ) →
        (jtMat h _ _ hI hC)⁻¹ i j = 0) := by
  have hIe : chainUnion (nativeBlock r Bp Bm) (2 * M + 1) =
      chainUnion (nativeBlock r Bp Bm) (2 * M) ∪ shiftSet (r * M) Bp := by
    rw [chainUnion_succ, nativeBlock_two_mul]
  have hCe : chainUnion (nativeBlock r Cp Cm) (2 * M + 1) =
      chainUnion (nativeBlock r Cp Cm) (2 * M) ∪ shiftSet (r * M) Cp := by
    rw [chainUnion_succ, nativeBlock_two_mul]
  have hc2 : (shiftSet (r * M) Bp).card = (shiftSet (r * M) Cp).card := by
    rw [card_shiftSet, card_shiftSet, d.hcp]
  have hu := jtDet_union h (last_sep d M) (last_sep_col d M) (last_card d M) hc2
    (last_zero d h hneg M)
  have hshift : jtDet h (shiftSet (r * M) Bp) (shiftSet (r * M) Cp) = jtDet h Bp Cp :=
    jtDet_shiftSet h _ _ _
  have hN := native_det d h hneg M
  rw [hIe, hCe, hu, hshift] at hN
  have hAne : jtDet h (chainUnion (nativeBlock r Bp Bm) (2 * M))
      (chainUnion (nativeBlock r Cp Cm) (2 * M)) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hN
    exact mul_ne_zero (pow_ne_zero _ hB) (pow_ne_zero _ hC') hN.symm
  have key0 := (jtMat_union_inv_nat h _ _ hIe hCe hI hC (last_sep d M) (last_sep_col d M)
    (last_card d M) hc2 (last_zero d h hneg M)
    (by rw [det_jtMat]; exact isUnit_iff_ne_zero.2 hAne)
    (by rw [det_jtMat, hshift]; exact isUnit_iff_ne_zero.2 hB))
  refine ⟨?_, key0.2.1⟩
  have key := key0.2.2
  intro i j i' j' hi hj
  have hh := key i j (Fin.cast (card_shiftSet _ _).symm i') (Fin.cast (card_shiftSet _ _).symm j')
    (by simpa using hi) (by simpa using hj)
  rw [hh, jtMat_shiftSet_inv h _ d.hcp hc2]
  rfl

theorem card_chain_succ (M : ℕ) :
    (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card =
      (chainUnion (nativeBlock r Bp Bm) (2 * M)).card + Bp.card := by
  have hdisj : Disjoint (chainUnion (nativeBlock r Bp Bm) (2 * M)) (shiftSet (r * M) Bp) :=
    Finset.disjoint_left.2 fun x hx hx' => lt_irrefl x (last_sep d M x hx x hx')
  rw [chainUnion_succ, nativeBlock_two_mul, Finset.card_union_of_disjoint hdisj, card_shiftSet]

theorem card_chain_succ_head (M : ℕ) :
    (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card =
      Bp.card + (tailChain (nativeBlock r Bp Bm) (2 * M)).card := by
  rw [chainUnion_succ_head, nativeBlock_zero, Finset.card_union_of_disjoint (tail_disj d M)]

/-- Sorted positions in the first block carry the labels of `B₊`. -/
theorem native_emb_first (M : ℕ) {k : ℕ}
    (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k)
    (i : Fin k) (i' : Fin Bp.card) (hi : (i : ℕ) = i') :
    (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI i =
      Bp.orderEmbOfFin rfl i' :=
  orderEmb_union_left _ (by rw [chainUnion_succ_head, nativeBlock_zero]) (tail_sep d M) hI
    (hI.symm.trans (card_chain_succ_head d M)) i i' hi

/-- Sorted positions in the first block carry the column labels of `C₊`. -/
theorem native_emb_first_col (M : ℕ) {k : ℕ}
    (hC : (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).card = k)
    (i : Fin k) (i' : Fin Cp.card) (hi : (i : ℕ) = i') :
    (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).orderEmbOfFin hC i =
      Cp.orderEmbOfFin rfl i' :=
  orderEmb_union_left _ (by rw [chainUnion_succ_head, nativeBlock_zero]) (tail_sep_col d M) hC
    (hC.symm.trans (by
      rw [chainUnion_succ_head, nativeBlock_zero,
        Finset.card_union_of_disjoint (tail_disj_col d M)])) i i' hi

/-- Sorted positions in the last block carry the labels of `rM + B₊`. -/
theorem native_emb_last (M : ℕ) {k : ℕ}
    (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k)
    (i : Fin k) (i' : Fin Bp.card)
    (hi : (i : ℕ) = (chainUnion (nativeBlock r Bp Bm) (2 * M)).card + i') :
    (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI i =
      Bp.orderEmbOfFin rfl i' + r * M := by
  have hIe : chainUnion (nativeBlock r Bp Bm) (2 * M + 1) =
      chainUnion (nativeBlock r Bp Bm) (2 * M) ∪ shiftSet (r * M) Bp := by
    rw [chainUnion_succ, nativeBlock_two_mul]
  have := orderEmb_union_right _ hIe (last_sep d M) hI
    (hI.symm.trans (by rw [card_chain_succ d M, card_shiftSet])) i
    (Fin.cast (card_shiftSet _ _).symm i') (by simpa using hi)
  rw [this, orderEmb_shiftSet_cast]
  simp

/-- Sorted positions in the last block carry the column labels of `rM + C₊`. -/
theorem native_emb_last_col (M : ℕ) {k : ℕ}
    (hC : (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).card = k)
    (i : Fin k) (i' : Fin Cp.card)
    (hi : (i : ℕ) = (chainUnion (nativeBlock r Bp Bm) (2 * M)).card + i') :
    (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).orderEmbOfFin hC i =
      Cp.orderEmbOfFin rfl i' + r * M := by
  have hIe : chainUnion (nativeBlock r Cp Cm) (2 * M + 1) =
      chainUnion (nativeBlock r Cp Cm) (2 * M) ∪ shiftSet (r * M) Cp := by
    rw [chainUnion_succ, nativeBlock_two_mul]
  have hdisj : Disjoint (chainUnion (nativeBlock r Cp Cm) (2 * M)) (shiftSet (r * M) Cp) :=
    Finset.disjoint_left.2 fun x hx hx' => lt_irrefl x (last_sep_col d M x hx x hx')
  have := orderEmb_union_right _ hIe (last_sep_col d M) hC
    (hC.symm.trans (by rw [hIe, Finset.card_union_of_disjoint hdisj, card_shiftSet])) i
    (Fin.cast (card_shiftSet _ _).symm i') (by simpa [← last_card d M] using hi)
  rw [this, orderEmb_shiftSet_cast]
  simp

theorem card_le_chain (M : ℕ) {k : ℕ} (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k) :
    Bp.card ≤ k := by
  rw [← hI, card_chain_succ_head d M]; omega

end native

end SkewRibbonRecognition
