/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.IndividualMiddle

/-!
# The three weak blocks of a child at its two private cuts

Formalizes `a25mixed:all-margin-cuts`. The complete proper matrix of a weak cap with two
square cuts, after `w` and before `p`, is block triangular for the three index ranges
`{1,…,w}`, `{w+1,…,p-1}` and `{p,…,p+w-1}`. Each range carries a complete weak block, the
lower cap is the triangular union of the first two blocks with its crossing block kept,
and the reflected upper cap is the half-turn of the triangular union of the last two.

The two coframe agreements of a bounded cap with the retained coframe of the parent are
supplied by `bounded_cap_coframe_eq_mate`: the physical coframe of the cap built by
`exists_actual_bounded_cap` agrees below `p` with the retained earlier-square coframe.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCofactorIndependence (CompleteRing betaBoard complete)
open SkewCoframeRigidity.CapRecognition (WeakCap)
open SkewCoframeRigidity.Coframe (rowPos colPos rowPos_cast colPos_cast)

section ThreeBlocks

variable {r : ℕ}

/-- The complete retained square of a set of proper slots, with its crossing entries. -/
noncomputable def capSquare (B : WeakCap r) (s : Finset (Fin r)) :
    Matrix ↥s ↥s CompleteRing :=
  (betaBoard B.X B.Y).submatrix Subtype.val Subtype.val

/-- The entries of the complete matrix with rows in `t` and columns in `s`. -/
noncomputable def capCrossing (B : WeakCap r) (s t : Finset (Fin r)) :
    Matrix ↥t ↥s CompleteRing :=
  (betaBoard B.X B.Y).submatrix Subtype.val Subtype.val

/-- The slot set `s` listed as the first slot set followed by the second. -/
noncomputable def capUnionEquiv {s₁ s₂ s : Finset (Fin r)} (hd : Disjoint s₁ s₂)
    (hu : s₁ ∪ s₂ = s) : ↥s₁ ⊕ ↥s₂ ≃ ↥s :=
  Equiv.ofBijective
    (Sum.elim
      (fun i => ⟨i.val, by rw [← hu]; exact Finset.mem_union_left _ i.property⟩)
      (fun i => ⟨i.val, by rw [← hu]; exact Finset.mem_union_right _ i.property⟩))
    (by
      constructor
      · rintro (a | a) (b | b) h
        · have h' := congrArg Subtype.val h
          change a.val = b.val at h'
          exact congrArg Sum.inl (Subtype.ext h')
        · have h' := congrArg Subtype.val h
          change a.val = b.val at h'
          exact (Finset.disjoint_left.mp hd a.property (by rw [h']; exact b.property)).elim
        · have h' := congrArg Subtype.val h
          change a.val = b.val at h'
          exact (Finset.disjoint_left.mp hd b.property (by rw [← h']; exact a.property)).elim
        · have h' := congrArg Subtype.val h
          change a.val = b.val at h'
          exact congrArg Sum.inr (Subtype.ext h')
      · intro x
        have hx : x.val ∈ s₁ ∪ s₂ := by rw [hu]; exact x.property
        rcases Finset.mem_union.mp hx with h | h
        · exact ⟨Sum.inl ⟨x.val, h⟩, rfl⟩
        · exact ⟨Sum.inr ⟨x.val, h⟩, rfl⟩)

/-- Split the complete retained square of `s = s₁ ∪ s₂` at a square cut `k`: the first slots
lie strictly before `k` and the second at or after it. The upper-right block is zero and the
lower-left crossing block is the actual crossing of the complete matrix. -/
theorem cap_square_union_blocks (B : WeakCap r) {s₁ s₂ s : Finset (Fin r)}
    (hd : Disjoint s₁ s₂) (hu : s₁ ∪ s₂ = s) {k : ℤ} (h₁ : ∀ i ∈ s₁, B.X i < k)
    (h₂ : ∀ i ∈ s₂, k ≤ B.X i) (hcut : ∀ i, B.X i < k ↔ B.Y i < k) :
    (capSquare B s).submatrix (capUnionEquiv hd hu) (capUnionEquiv hd hu) =
      Matrix.fromBlocks (capSquare B s₁) 0 (capCrossing B s₁ s₂) (capSquare B s₂) := by
  apply Matrix.ext
  rintro (i | i) (j | j)
  · rfl
  · have hj : k ≤ B.Y j.val := by
      by_contra hlt
      exact absurd ((hcut j.val).mpr (not_le.mp hlt)) (not_lt.mpr (h₂ j.val j.property))
    have hi := h₁ i.val i.property
    change complete (B.X i.val - B.Y j.val) = 0
    exact SkewCofactorIndependence.complete_of_neg (by omega)
  · rfl
  · rfl

/-- The determinant of the complete square is the product of the two diagonal blocks. -/
theorem cap_square_union_det (B : WeakCap r) {s₁ s₂ s : Finset (Fin r)}
    (hd : Disjoint s₁ s₂) (hu : s₁ ∪ s₂ = s) {k : ℤ} (h₁ : ∀ i ∈ s₁, B.X i < k)
    (h₂ : ∀ i ∈ s₂, k ≤ B.X i) (hcut : ∀ i, B.X i < k ↔ B.Y i < k) :
    (capSquare B s).det = (capSquare B s₁).det * (capSquare B s₂).det := by
  rw [← Matrix.det_submatrix_equiv_self (capUnionEquiv hd hu) (capSquare B s),
    cap_square_union_blocks B hd hu h₁ h₂ hcut, Matrix.det_fromBlocks_zero₁₂]

private noncomputable def capOrder (s : Finset (Fin r)) : Fin s.card ≃ ↥s :=
  Equiv.ofBijective (fun i => ⟨s.orderEmbOfFin rfl i, Finset.orderEmbOfFin_mem s rfl i⟩) (by
    constructor
    · intro i j h
      exact (s.orderEmbOfFin rfl).injective (congrArg Subtype.val h)
    · intro x
      have hx : x.val ∈ Set.range (s.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact x.property
      obtain ⟨i, hi⟩ := hx
      exact ⟨i, Subtype.ext hi⟩)

/-- A restricted weak cap has the determinant of its retained square. -/
theorem weak_cap_restrict_detA (B : WeakCap r) (s : Finset (Fin r)) :
    (weakCapRestrict B s).detA = (capSquare B s).det :=
  Matrix.det_submatrix_equiv_self (capOrder s) (capSquare B s)

/-- The retained square of all slots has the determinant of the cap. -/
theorem cap_square_univ_det (B : WeakCap r) :
    (capSquare B Finset.univ).det = B.detA := by
  let e : (↥(Finset.univ : Finset (Fin r))) ≃ Fin r :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Matrix.det_submatrix_equiv_self e (betaBoard B.X B.Y)

/-- The half-turn of a weak cap transposes its complete matrix and reverses both orders. -/
theorem betaBoard_weakCapReflect (B : WeakCap r) (S : ℤ) (hS : ∀ i, B.X i < S) :
    betaBoard (weakCapReflect B S hS).X (weakCapReflect B S hS).Y =
      (betaBoard B.X B.Y).transpose.submatrix Fin.revPerm Fin.revPerm := by
  apply Matrix.ext
  intro i j
  change complete ((S - B.Y i.rev) - (S - B.X j.rev)) = complete (B.X j.rev - B.Y i.rev)
  congr 1
  ring

/-- The half-turn preserves the determinant. -/
theorem child_weak_cap_reflect_detA (B : WeakCap r) (S : ℤ) (hS : ∀ i, B.X i < S) :
    (weakCapReflect B S hS).detA = B.detA := by
  rw [WeakCap.detA, betaBoard_weakCapReflect, Matrix.det_submatrix_equiv_self,
    Matrix.det_transpose]
  rfl

/-- The proper slots whose flags lie in `{1,…,w}`. -/
def blockLowSlots (B : WeakCap r) (w : ℕ) : Finset (Fin r) :=
  Finset.univ.filter (fun i => B.X i ≤ (w : ℤ))

/-- The proper slots whose flags lie at or above `p`. -/
def blockHighSlots (B : WeakCap r) (p : ℕ) : Finset (Fin r) :=
  Finset.univ.filter (fun i => (p : ℤ) ≤ B.X i)

/-- The index of the block containing a slot: first, middle, last. -/
def blockOf (B : WeakCap r) (p w : ℕ) (i : Fin r) : ℕ :=
  if B.X i ≤ (w : ℤ) then 0 else if B.X i < (p : ℤ) then 1 else 2

/-- **The three weak blocks at two square cuts.** The slot sets of the three blocks partition
the proper slots, the lower cap is the first two and the upper cap the last two. The flags of
each block lie in its index range, and the blocks are the complete weak caps
`weakCapRestrict B _`, which are square with the weak diagonal. The complete matrix has zero
entries from an earlier row block to a later column block, and every crossing in the other
direction stays in the matrices. The lower cap and the upper cap are the complete triangular
unions of their two blocks, the upper cap reflected in the top `p + w`, and the determinants
and sizes multiply and add accordingly. -/
structure ThreeBlockSplit (B : WeakCap r) (p w : ℕ)
    (hS : ∀ i, B.X i < ((p + w : ℕ) : ℤ)) : Prop where
  disjoint_low_mid : Disjoint (blockLowSlots B w) (middleSlots B p w)
  disjoint_mid_high : Disjoint (middleSlots B p w) (blockHighSlots B p)
  disjoint_low_high : Disjoint (blockLowSlots B w) (blockHighSlots B p)
  cover : blockLowSlots B w ∪ middleSlots B p w ∪ blockHighSlots B p = Finset.univ
  lower_slots : lowerCapSlots B p = blockLowSlots B w ∪ middleSlots B p w
  upper_slots : upperCapSlots B w = middleSlots B p w ∪ blockHighSlots B p
  low_range : ∀ i ∈ blockLowSlots B w, 1 ≤ B.Y i ∧ B.Y i ≤ B.X i ∧ B.X i ≤ (w : ℤ)
  mid_range : ∀ i ∈ middleSlots B p w,
    (w : ℤ) < B.Y i ∧ B.Y i ≤ B.X i ∧ B.X i < (p : ℤ)
  high_range : ∀ i ∈ blockHighSlots B p,
    (p : ℤ) ≤ B.Y i ∧ B.Y i ≤ B.X i ∧ B.X i ≤ (p : ℤ) + w - 1
  entry_zero : ∀ i j, blockOf B p w i < blockOf B p w j → betaBoard B.X B.Y i j = 0
  lower_union : ∃ e : ↥(blockLowSlots B w) ⊕ ↥(middleSlots B p w) ≃ ↥(lowerCapSlots B p),
    (capSquare B (lowerCapSlots B p)).submatrix e e =
      Matrix.fromBlocks (capSquare B (blockLowSlots B w)) 0
        (capCrossing B (blockLowSlots B w) (middleSlots B p w))
        (capSquare B (middleSlots B p w))
  upper_union : ∃ e : ↥(middleSlots B p w) ⊕ ↥(blockHighSlots B p) ≃ ↥(upperCapSlots B w),
    (capSquare B (upperCapSlots B w)).submatrix e e =
      Matrix.fromBlocks (capSquare B (middleSlots B p w)) 0
        (capCrossing B (middleSlots B p w) (blockHighSlots B p))
        (capSquare B (blockHighSlots B p))
  upper_reflect : betaBoard (upperWeakCap B p w hS).X (upperWeakCap B p w hS).Y =
    (betaBoard (weakCapRestrict B (upperCapSlots B w)).X
      (weakCapRestrict B (upperCapSlots B w)).Y).transpose.submatrix Fin.revPerm Fin.revPerm
  det_lower : (lowerWeakCap B p).detA =
    (weakCapRestrict B (blockLowSlots B w)).detA * (middleWeakCap B p w).detA
  det_upper : (upperWeakCap B p w hS).detA =
    (middleWeakCap B p w).detA * (weakCapRestrict B (blockHighSlots B p)).detA
  det_total : B.detA = (weakCapRestrict B (blockLowSlots B w)).detA *
    (middleWeakCap B p w).detA * (weakCapRestrict B (blockHighSlots B p)).detA
  card_lower : (lowerCapSlots B p).card = (blockLowSlots B w).card + (middleSlots B p w).card
  card_upper : (upperCapSlots B w).card = (middleSlots B p w).card + (blockHighSlots B p).card
  card_total : r = (blockLowSlots B w).card + (middleSlots B p w).card +
    (blockHighSlots B p).card

/-- Two square cuts, after `w` and before `p`, split every weak cap into three weak blocks. -/
theorem three_block_split (B : WeakCap r) {p w : ℕ} (hwp : w < p)
    (hS : ∀ i, B.X i < ((p + w : ℕ) : ℤ))
    (hcp : ∀ i, B.X i < (p : ℤ) ↔ B.Y i < (p : ℤ))
    (hcw : ∀ i, (w : ℤ) < B.X i ↔ (w : ℤ) < B.Y i) :
    ThreeBlockSplit B p w hS := by
  have hwpz : (w : ℤ) < p := by exact_mod_cast hwp
  have hSz : ∀ i, B.X i < (p : ℤ) + w := fun i => by simpa using hS i
  have hdLM : Disjoint (blockLowSlots B w) (middleSlots B p w) := by
    rw [Finset.disjoint_left]
    intro i hi hm
    simp only [blockLowSlots, middleSlots, Finset.mem_filter, Finset.mem_univ, true_and] at hi hm
    omega
  have hdMH : Disjoint (middleSlots B p w) (blockHighSlots B p) := by
    rw [Finset.disjoint_left]
    intro i hm hh
    simp only [blockHighSlots, middleSlots, Finset.mem_filter, Finset.mem_univ, true_and] at hh hm
    omega
  have hLowerSlots : lowerCapSlots B p = blockLowSlots B w ∪ middleSlots B p w := by
    ext i
    simp only [lowerCapSlots, blockLowSlots, middleSlots, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    omega
  have hUpperSlots : upperCapSlots B w = middleSlots B p w ∪ blockHighSlots B p := by
    ext i
    simp only [upperCapSlots, blockHighSlots, middleSlots, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    omega
  have hdLowerHigh : Disjoint (lowerCapSlots B p) (blockHighSlots B p) := by
    rw [Finset.disjoint_left]
    intro i hl hh
    simp only [lowerCapSlots, blockHighSlots, Finset.mem_filter, Finset.mem_univ,
      true_and] at hl hh
    omega
  have hCover : lowerCapSlots B p ∪ blockHighSlots B p = Finset.univ := by
    ext i
    simp only [lowerCapSlots, blockHighSlots, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    omega
  have hcw' : ∀ i, B.X i < (w : ℤ) + 1 ↔ B.Y i < (w : ℤ) + 1 := fun i => by
    have := hcw i
    omega
  have hLowerLM : ∀ i ∈ blockLowSlots B w, B.X i < (w : ℤ) + 1 := fun i hi => by
    simp only [blockLowSlots, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    omega
  have hMidLM : ∀ i ∈ middleSlots B p w, (w : ℤ) + 1 ≤ B.X i := fun i hi => by
    simp only [middleSlots, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    omega
  have hMidMH : ∀ i ∈ middleSlots B p w, B.X i < (p : ℤ) := fun i hi => by
    simp only [middleSlots, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    omega
  have hHighMH : ∀ i ∈ blockHighSlots B p, (p : ℤ) ≤ B.X i := fun i hi => by
    simp only [blockHighSlots, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    omega
  have hLowerAll : ∀ i ∈ lowerCapSlots B p, B.X i < (p : ℤ) := fun i hi => by
    simp only [lowerCapSlots, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    omega
  have hDetLM := cap_square_union_det B hdLM hLowerSlots.symm hLowerLM hMidLM hcw'
  have hDetMH := cap_square_union_det B hdMH hUpperSlots.symm hMidMH hHighMH hcp
  have hDetLH := cap_square_union_det B hdLowerHigh hCover hLowerAll hHighMH hcp
  have hdLH : Disjoint (blockLowSlots B w) (blockHighSlots B p) := by
    rw [Finset.disjoint_left]
    intro i hl hh
    simp only [blockLowSlots, blockHighSlots, Finset.mem_filter, Finset.mem_univ,
      true_and] at hl hh
    omega
  have hcover3 : blockLowSlots B w ∪ middleSlots B p w ∪ blockHighSlots B p = Finset.univ := by
    rw [← hLowerSlots]
    exact hCover
  have hdetLower : (lowerWeakCap B p).detA =
      (weakCapRestrict B (blockLowSlots B w)).detA * (middleWeakCap B p w).detA := by
    unfold lowerWeakCap middleWeakCap
    rw [weak_cap_restrict_detA, weak_cap_restrict_detA, weak_cap_restrict_detA]
    exact hDetLM
  have hdetUpper : ∀ hS' : (∀ i, B.X i < ((p + w : ℕ) : ℤ)),
      (upperWeakCap B p w hS').detA =
        (middleWeakCap B p w).detA * (weakCapRestrict B (blockHighSlots B p)).detA := by
    intro hS'
    unfold middleWeakCap
    refine (child_weak_cap_reflect_detA _ _ _).trans ?_
    rw [weak_cap_restrict_detA, weak_cap_restrict_detA, weak_cap_restrict_detA]
    exact hDetMH
  refine
    { disjoint_low_mid := hdLM
      disjoint_mid_high := hdMH
      disjoint_low_high := hdLH
      cover := hcover3
      lower_slots := hLowerSlots
      upper_slots := hUpperSlots
      low_range := ?_
      mid_range := ?_
      high_range := ?_
      entry_zero := ?_
      lower_union := ⟨capUnionEquiv hdLM hLowerSlots.symm,
        cap_square_union_blocks B hdLM hLowerSlots.symm hLowerLM hMidLM hcw'⟩
      upper_union := ⟨capUnionEquiv hdMH hUpperSlots.symm,
        cap_square_union_blocks B hdMH hUpperSlots.symm hMidMH hHighMH hcp⟩
      upper_reflect := betaBoard_weakCapReflect _ _ _
      det_lower := hdetLower
      det_upper := hdetUpper hS
      det_total := ?_
      card_lower := ?_
      card_upper := ?_
      card_total := ?_ }
  · intro i hi
    simp only [blockLowSlots, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨B.Y_pos i, B.Y_le i, hi⟩
  · intro i hi
    simp only [middleSlots, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have h1 := hcw i
    have h2 := B.Y_le i
    exact ⟨h1.mp hi.1, h2, hi.2⟩
  · intro i hi
    simp only [blockHighSlots, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have h1 := hcp i
    have h2 := B.Y_le i
    have h3 := hSz i
    refine ⟨?_, h2, by omega⟩
    by_contra hlt
    have := h1.mpr (not_le.mp hlt)
    omega
  · intro i j hij
    have h1 := hcw j
    have h2 := hcp j
    have h3 := hSz i
    change complete (B.X i - B.Y j) = 0
    refine SkewCofactorIndependence.complete_of_neg ?_
    unfold blockOf at hij
    split_ifs at hij <;> omega
  · rw [← cap_square_univ_det B, hDetLH, hDetLM]
    unfold middleWeakCap
    rw [weak_cap_restrict_detA, weak_cap_restrict_detA, weak_cap_restrict_detA]
  · rw [hLowerSlots, Finset.card_union_of_disjoint hdLM]
  · rw [hUpperSlots, Finset.card_union_of_disjoint hdMH]
  · have h := congrArg Finset.card hcover3
    rw [Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdLH, hdMH⟩),
      Finset.card_union_of_disjoint hdLM] at h
    exact h.symm

end ThreeBlocks

section Child

/-- Every proper flag of a connected diagram lies strictly below its span. -/
theorem profileProperCap_top_lt {D : Diagram} (hD : IsConnectedSkew D)
    (i : Fin (cellProfile D).1) :
    (profileProperCap (cellProfile D).2).X i < (span D : ℤ) := by
  rw [SkewRibbonPeriod.span_eq_xi_zero hD]
  exact (cellProfile D).2.xi_strictAnti (Fin.succ_pos i)

/-- A unit height at `q - 1` is a square cut of the complete proper flag lists before `q`. -/
theorem profileProperCap_cut {D : Diagram} (hD : IsConnectedSkew D)
    {q : ℕ} (hq : 0 < q) (hqs : q ≤ span D) (hH : hwd D ((q : ℤ) - 1) = 1) :
    ∀ i, (profileProperCap (cellProfile D).2).X i < (q : ℤ) ↔
      (profileProperCap (cellProfile D).2).Y i < (q : ℤ) := by
  let P := (cellProfile D).2
  let B := profileBetaDiagram P
  intro i
  have h := nativeCut_of_hwd_pred hD hq hqs hH i
  have hr := rowPos_cast B i
  have hc := colPos_cast B i
  change (rowPos B i : ℤ) = P.xi i.succ - P.zeta (Fin.last _) at hr
  change (colPos B i : ℤ) = P.zeta i.castSucc - P.zeta (Fin.last _) at hc
  rw [P.zeta_last, sub_zero] at hr hc
  change rowPos B i < q ↔ colPos B i < q at h
  change P.xi i.succ < (q : ℤ) ↔ P.zeta i.castSucc < (q : ℤ)
  omega

private theorem matching_betas_words {D E : Diagram} (hD : IsConnectedSkew D)
    (hE : IsConnectedSkew E) {k : ℤ} (hk : 0 < k) (hd : k < (span D : ℤ))
    (he : k < (span E : ℤ)) (hx : k ∈ betaX D ↔ k ∈ betaX E)
    (hy : k ∈ betaY D ↔ k ∈ betaY E) : Xw D k = Xw E k ∧ Yw D k = Yw E k := by
  rw [SkewRibbonPeriod.betaX_iff_word hD, SkewRibbonPeriod.betaX_iff_word hE,
    ← Xw_of_mem (by omega) hd, ← Xw_of_mem (by omega) he] at hx
  rw [SkewRibbonPeriod.betaY_iff_word hD, SkewRibbonPeriod.betaY_iff_word hE,
    ← Yw_of_mem (by omega) hd, ← Yw_of_mem (by omega) he] at hy
  simp only [show k ≠ (span D : ℤ) by omega, show k ≠ (span E : ℤ) by omega, hk.ne',
    show 1 ≤ k by omega, hd, he, false_or, true_and] at hx hy
  constructor
  · rcases Xw_bit hD hk.le hd.le with h | h <;> rcases Xw_bit hE hk.le he.le with g | g
    · exact h.trans g.symm
    · have := hx.mpr g; omega
    · have := hx.mp h; omega
    · exact h.trans g.symm
  · rcases Yw_bit hD hk.le hd.le with h | h <;> rcases Yw_bit hE hk.le he.le with g | g
    · exact h.trans g.symm
    · have := hy.mpr g; omega
    · have := hy.mp h; omega
    · exact h.trans g.symm

/-- The physical coframe of the bounded cap built from the parent's flags agrees, below `p`, with
the retained earlier-square coframe of the parent. Both are the creation solve of the same
complete matrix on the flags before `p`, and the cap's words below `p` are the parent's. -/
theorem bounded_cap_coframe_eq_mate {H C : Diagram} (hH : IsConnectedSkew H)
    (hC : IsConnectedSkew C) {p : ℕ} (hp : 0 < p) (hpH : p ≤ span H) (hs : span C = p)
    (hX : betaX C = insert (p : ℤ) ((betaX H).filter (· < (p : ℤ))))
    (hZ : betaY C = (betaY H).filter (· < (p : ℤ)))
    (hcap : hwd H ((p : ℤ) - 1) = 1) :
    TruncEq p (cellPhysicalCoframe C) (cellCoframeBeforeCut H p) := by
  have hw (k : ℕ) (hk : k < p) : Xw C (k : ℤ) = Xw H (k : ℤ) ∧ Yw C (k : ℤ) = Yw H (k : ℤ) := by
    by_cases hz : k = 0
    · subst hz
      simp only [Nat.cast_zero, Xw_zero, Yw_zero, and_self]
    · have hk' : (k : ℤ) < (p : ℤ) := by exact_mod_cast hk
      exact matching_betas_words hC hH (by omega) (by omega) (by omega)
        (by simp [hX, hk', ne_of_lt hk']) (by simp [hZ, hk'])
  have hdC : hwd C ((p : ℤ) - 1) = 1 := by
    have hsum : hwd C ((p : ℤ) - 1) = hwd H ((p : ℤ) - 1) := by
      unfold hwd
      apply Finset.sum_congr rfl
      intro i hi
      have hh := Finset.mem_Icc.mp hi
      obtain ⟨a, b⟩ := hw i.toNat (by omega)
      rw [Int.toNat_of_nonneg hh.1] at a b
      rw [a, b]
    rw [hsum]
    exact hcap
  have hcH : HasPhysicalSquareCutBefore H p := nativeCut_of_hwd_pred hH hp hpH hcap
  intro t ht
  have h1 := cell_coframe_window_of_words hC hH hp (by omega) hpH hdC hcap (fun k hk => hw k hk) ht
  exact h1.trans (physical_coframe_coeff_eq_before_cut (profileBetaDiagram_connected _) hcH ht)

/-- **`a25mixed:all-margin-cuts`.** Let `Y` be connected of span `p + w` with `w < p`, and let
its physical coframe and that of its half-turn agree below `p` with the retained earlier-square
coframes of a parent `H` whose two caps at `p` have unit height. Then the complete proper matrix
of `Y` has the two square cuts, after `w` and before `p`, and splits into the three weak blocks
of `ThreeBlockSplit`. The two agreements are the outputs of the synchronization theorem, and the
bounded caps are built inside. -/
theorem child_all_margin_cuts {Y H : Diagram} (hY : IsConnectedSkew Y) (hH : IsConnectedSkew H)
    {p w : ℕ} (hwp : w < p) (hYspan : span Y = p + w) (hpH : p ≤ span H)
    (hcap : hwd H ((p : ℤ) - 1) = 1) (hcap' : hwd (rotate H) ((p : ℤ) - 1) = 1)
    (hlo : TruncEq p (cellPhysicalCoframe Y) (cellCoframeBeforeCut H p))
    (hhi : TruncEq p (cellPhysicalCoframe (rotate Y)) (cellCoframeBeforeCut (rotate H) p)) :
    let B := profileProperCap (cellProfile Y).2
    (∀ i, B.X i < (p : ℤ) ↔ B.Y i < (p : ℤ)) ∧
    (∀ i, (w : ℤ) < B.X i ↔ (w : ℤ) < B.Y i) ∧
    ∀ hS : (∀ i, B.X i < ((p + w : ℕ) : ℤ)), ThreeBlockSplit B p w hS := by
  intro B
  have hp : 0 < p := by omega
  have hpHr : p ≤ span (rotate H) := by rwa [span_rotate]
  obtain ⟨C, hC, hCs, hCX, hCY⟩ := exists_actual_bounded_cap hH hp hpH hcap
  obtain ⟨D, hD, hDs, hDX, hDY⟩ :=
    exists_actual_bounded_cap (isConnectedSkew_rotate hH) hp hpHr hcap'
  have hlo' : ∀ k < p, (cellPhysicalCoframe Y).coeff k = (cellPhysicalCoframe C).coeff k :=
    fun k hk => (hlo k hk).trans
      (bounded_cap_coframe_eq_mate hH hC hp hpH hCs hCX hCY hcap k hk).symm
  have hhi' : ∀ k < p, (cellPhysicalCoframe (rotate Y)).coeff k =
      (cellPhysicalCoframe D).coeff k :=
    fun k hk => (hhi k hk).trans
      (bounded_cap_coframe_eq_mate (isConnectedSkew_rotate hH) hD hp hpHr hDs hDX hDY hcap'
        k hk).symm
  obtain ⟨hW, hP, -⟩ := child_central_cuts_of_bounded_caps hY hH hC hD hwp hYspan hpH hcap hcap'
    hCs hDs hCX hCY hDX hDY hlo' hhi'
  have hcp : ∀ i, B.X i < (p : ℤ) ↔ B.Y i < (p : ℤ) :=
    profileProperCap_cut hY hp (by omega) hP
  have hcw1 : ∀ i, B.X i < ((w + 1 : ℕ) : ℤ) ↔ B.Y i < ((w + 1 : ℕ) : ℤ) :=
    profileProperCap_cut hY (q := w + 1) (by omega) (by omega)
      (by rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; exact hW)
  have hcw : ∀ i, (w : ℤ) < B.X i ↔ (w : ℤ) < B.Y i := fun i => by
    have := hcw1 i
    push_cast at this
    omega
  exact ⟨hcp, hcw, fun hS => three_block_split B hwp hS hcp hcw⟩

/-- **`a25mixed:all-margin-cuts` in the pure-cell setting.** For a legal marked inner of period
at least two and a discrete nonempty interior, the actual child `Y` of the parent with the
Schur function of the native inner has the two square cuts and the three weak blocks. No
coframe agreement is assumed; synchronization supplies both. -/
theorem child_all_margin_cuts_of_discrete {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC2 : 2 ≤ C.card)
    (hd : SkewAreaInduction.HasDiscreteInterior C) (hne : (interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C)) :
    ∃ Y ∈ edgeComponents (interior H), cellSchur Y = cellSchur η.E ∧
      span Y = η.period.toNat + η.width ∧
      let B := profileProperCap (cellProfile Y).2
      (∀ i, B.X i < (η.period.toNat : ℤ) ↔ B.Y i < (η.period.toNat : ℤ)) ∧
      (∀ i, (η.width : ℤ) < B.X i ↔ (η.width : ℤ) < B.Y i) ∧
      ∀ hS : (∀ i, B.X i < ((η.period.toNat + η.width : ℕ) : ℤ)),
        ThreeBlockSplit B η.period.toNat η.width hS := by
  obtain ⟨Y, hY, hYs, hYspan, hl, hr, hlo, hhi, -, -⟩ :=
    pure_cell_synchronization_of_discrete hη hq hC hC2 hd hne hH hwhole
  obtain ⟨hpH, -, -⟩ :=
    pure_cell_original_end_heights hη hq hC (two_le_span_of_two_le_card hC hC2) hH hwhole
  have hYc : IsConnectedSkew Y :=
    isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hY
  have hwpz : (η.width : ℤ) < η.period := hη.2.2.1.2
  have hpc : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  exact ⟨Y, hY, hYs, hYspan,
    child_all_margin_cuts hYc hH (by omega) hYspan hpH hl hr hlo hhi⟩

/-- Rows `5, 3, 1` and columns `4, 3, 1`. -/
private def witnessCap : WeakCap 3 where
  X := ![5, 3, 1]
  Y := ![4, 3, 1]
  X_anti := by decide
  Y_anti := by decide
  Y_pos := by decide
  Y_le := by decide

/-- The hypotheses of `three_block_split` are met with all three blocks nonempty: rows `5, 3, 1`
and columns `4, 3, 1` with `p = 4`, `w = 2`. -/
theorem three_block_split_witness :
    ∃ B : WeakCap 3, (∀ i, B.X i < ((4 + 2 : ℕ) : ℤ)) ∧
      (∀ i, B.X i < ((4 : ℕ) : ℤ) ↔ B.Y i < ((4 : ℕ) : ℤ)) ∧
      (∀ i, ((2 : ℕ) : ℤ) < B.X i ↔ ((2 : ℕ) : ℤ) < B.Y i) ∧
      (blockLowSlots B 2).Nonempty ∧ (middleSlots B 4 2).Nonempty ∧
      (blockHighSlots B 4).Nonempty := by
  refine ⟨witnessCap, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide

/-- A connected diagram with both private cuts is its own parent: the hypotheses of
`child_all_margin_cuts` are met with `H = Y`, so the theorem is not vacuous. -/
theorem child_all_margin_cuts_self {Y : Diagram} (hY : IsConnectedSkew Y) {p w : ℕ}
    (hwp : w < p) (hYspan : span Y = p + w) (hcp : hwd Y ((p : ℤ) - 1) = 1)
    (hcw : hwd Y (w : ℤ) = 1) :
    hwd (rotate Y) ((p : ℤ) - 1) = 1 ∧
      TruncEq p (cellPhysicalCoframe Y) (cellCoframeBeforeCut Y p) ∧
      TruncEq p (cellPhysicalCoframe (rotate Y)) (cellCoframeBeforeCut (rotate Y) p) := by
  have hp : 0 < p := by omega
  have hrot : hwd (rotate Y) ((p : ℤ) - 1) = 1 := by
    rw [hwd_eq_height (isConnectedSkew_rotate hY) (by omega) (by rw [span_rotate]; omega),
      SkewRibbonPeriod.height_rotate_at hY,
      show (span Y : ℤ) - 1 - ((p : ℤ) - 1) = (w : ℤ) by omega,
      ← hwd_eq_height hY (by omega) (by omega)]
    exact hcw
  have hc : HasPhysicalSquareCutBefore Y p := nativeCut_of_hwd_pred hY hp (by omega) hcp
  have hcr : HasPhysicalSquareCutBefore (rotate Y) p :=
    nativeCut_of_hwd_pred (isConnectedSkew_rotate hY) hp (by rw [span_rotate]; omega) hrot
  exact ⟨hrot,
    fun i hi => physical_coframe_coeff_eq_before_cut (profileBetaDiagram_connected _) hc hi,
    fun i hi => physical_coframe_coeff_eq_before_cut (profileBetaDiagram_connected _) hcr hi⟩

end Child

end SkewRestorationBash
