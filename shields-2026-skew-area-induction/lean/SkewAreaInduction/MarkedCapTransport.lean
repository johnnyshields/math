/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewAreaInduction.HalfBandRank
import SkewAreaInduction.MarkedFlagCalibration

/-!
# Transport of the actual marked terminal cap

The identities here use the full finite physical lists, including the last partial period.
Reference labels of selectors remain unchanged when a physical terminal row moves.
-/

namespace SkewAreaInduction

open SkewGluing SkewCoframeRigidity.Coframe
open scoped Matrix

private theorem terminalRowLabel_add (N d k : ℤ) (t : ℕ) :
    terminalRowLabel (N + d) t (k + d) = terminalRowLabel N t k + d := by
  unfold terminalRowLabel
  by_cases h : k = N
  · rw [ite_eq_left (congrArg (· + d) h), ite_eq_left h]
    ring
  · rw [ite_eq_right (fun he => h (add_right_cancel he)), ite_eq_right h]

/-- The true capped suffix is the physical matrix of the shorter calibration with
exactly the same length of cap. Its terminal residue is not rounded up to the end
of a period. The row and column equivalences are unchanged at every cap length. -/
theorem markedGenericFlags_suffix_matrix_rightCap {η : MarkedInner}
    (hη : η.IsLegal) (hf : 2 ≤ η.period) {s t : ℤ} (hph : η.HasPhases s t)
    (a b : ℕ) (hb : 0 < b) :
    let d := (a : ℤ) * η.period
    let B := markedGenericFlags η s t b
    let A := markedGenericFlags η s t (a + b)
    let NB := (span (markedRowCells η b) : ℤ)
    let NA := (span (markedRowCells η (a + b)) : ℤ)
    ∃ (eR : ↥B.1 ≃ ↥(A.1.filter (d ≤ ·))) (eC : ↥B.2 ≃ ↥(A.2.filter (d ≤ ·))),
      (∀ i, (eR i : ℤ) = (i : ℤ) + d) ∧
      (∀ j, (eC j : ℤ) = (j : ℤ) + d) ∧
      ∀ cap : ℕ,
        (Matrix.of (fun (i : ↥A.1) (j : ↥A.2) =>
          letterOf physicalCoframeLetters (terminalRowLabel NA cap i - j))).submatrix
          (fun i => ⟨(eR i : ℤ), (Finset.mem_filter.mp (eR i).property).1⟩)
          (fun j => ⟨(eC j : ℤ), (Finset.mem_filter.mp (eC j).property).1⟩) =
        Matrix.of (fun (i : ↥B.1) (j : ↥B.2) =>
          letterOf physicalCoframeLetters (terminalRowLabel NB cap i - j)) := by
  intro d B A NB NA
  obtain ⟨eR, eC, hr, hc, _⟩ := markedGenericFlags_suffix_matrix hη hf hph a b hb
  have hp : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  have hN : NA = NB + d := by
    unfold NA NB d
    rw [markedRowCells_span hη (show 0 < a + b by omega), markedRowCells_span hη hb]
    push_cast
    rw [hp, add_mul]
    ring
  refine ⟨eR, eC, hr, hc, fun cap => ?_⟩
  ext i j
  change letterOf physicalCoframeLetters
      (terminalRowLabel NA cap (eR i : ℤ) - (eC j : ℤ)) =
    letterOf physicalCoframeLetters (terminalRowLabel NB cap (i : ℤ) - (j : ℤ))
  rw [hN, hr, hc, terminalRowLabel_add]
  congr 1
  ring

/-- Translating a selector with its coordinate leaves the selector unchanged. If the
port is raw instead, translation leaves its actual capped raw index unchanged. -/
theorem markedCappedPortEntry_add (raw : Bool) (N d x y : ℤ) (cap : ℕ) :
    (if raw then letterOf physicalCoframeLetters (terminalRowLabel (N + d) cap (x + d) - (y + d))
      else if x + d = y + d then 1 else 0) =
    (if raw then letterOf physicalCoframeLetters (terminalRowLabel N cap x - y)
      else if x = y then 1 else 0) := by
  cases raw
  · simp only [Bool.false_eq_true, ite_false, add_right_cancel_iff]
  · simp only [ite_true, terminalRowLabel_add]
    congr 1
    ring

/-- Strictly earlier coordinates neither read a later raw port nor meet its selector.
This is still true after adding a physical cap after the cut. -/
theorem markedCappedPortEntry_zero_of_cut (raw : Bool) {c N x y : ℤ}
    (hx : x < c) (hy : c ≤ y) (hN : c ≤ N) (cap : ℕ) :
    (if raw then letterOf physicalCoframeLetters (terminalRowLabel N cap x - y)
      else if x = y then 1 else 0) = 0 := by
  have hxy : x < y := hx.trans_le hy
  cases raw
  · simp only [Bool.false_eq_true, ite_false, ite_eq_right hxy.ne]
  · simp only [ite_true, terminalRowLabel, ite_eq_right (hx.trans_le hN).ne]
    exact letterOf_of_neg _ (sub_neg.mpr hxy)

/-- A selected left port strictly before the cut cannot meet any unknown in the
later block, whether its mode is a raw row or a column selector. -/
theorem markedUncappedPortEntry_zero_of_cut (raw : Bool) {c x y : ℤ}
    (hx : x < c) (hy : c ≤ y) :
    (if raw then letterOf physicalCoframeLetters (x - y)
      else if x = y then 1 else 0) = 0 := by
  simpa [terminalRowLabel] using
    markedCappedPortEntry_zero_of_cut raw hx hy (N := c) le_rfl 0

/-- An earlier left port annihilates the inverse of a supported later input. This is
the finite causality assertion used both for the terminal update and for negative
coarse separations; the last block may be shorter than a full period. -/
theorem markedEarlierPort_annihilates_laterSolve {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I I PhysicalCoframeField) (C : Matrix J I PhysicalCoframeField)
    (D : Matrix J J PhysicalCoframeField) (v : J → PhysicalCoframeField)
    (h : (Matrix.fromBlocks A 0 C D).det ≠ 0)
    (Y : I ⊕ J → ℤ) {x cut : ℤ} (hx : x < cut) (hY : ∀ j, cut ≤ Y (.inr j))
    (raw : Bool) :
    (fun j => if raw then letterOf physicalCoframeLetters (x - Y j)
      else if x = Y j then 1 else 0) ⬝ᵥ
      ((Matrix.fromBlocks A 0 C D)⁻¹ *ᵥ Sum.elim (0 : I → PhysicalCoframeField) v) = 0 := by
  rw [markedTerminalBlock_solve A C D v h]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, zero_add, Sum.elim_inr]
  apply Finset.sum_eq_zero
  intro j _
  rw [markedUncappedPortEntry_zero_of_cut raw hx (hY j), zero_mul]

/-- At a zero-height cut, decreasing physical row and column arrays split at the
same index. Thus a square cut need not identify the numerical row and column flags. -/
theorem markedSquareCut_common {n : ℕ} (X Y : Fin n → ℤ)
    (hX : StrictAnti X) (hY : StrictAnti Y) (c : ℤ)
    (hc : SkewRibbonPeriod.height (Finset.univ.image X) (Finset.univ.image Y) (c - 1) = 0) :
    ∀ i, X i < c ↔ Y i < c := by
  intro i
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hx := SkewRibbonPeriod.lt_iff_lt_card hX (c - 1) i
    have hy := SkewRibbonPeriod.lt_iff_lt_card hY (c - 1) i
    rw [SkewRibbonPeriod.height_image hX hY] at hc
    omega

/-- Split the native basis at a square cut before the terminal flag. The unchanged
prefix is literally the old matrix, the upper-right block is zero, and the lower
blocks retain their actual capped entries. -/
theorem markedCappedBasis_split {n : ℕ} (X Y : Fin n → ℤ) {c N : ℤ}
    (hc : ∀ i, X i < c ↔ Y i < c) (hN : c ≤ N) (cap : ℕ) :
    let e := Equiv.sumCompl (fun i : Fin n => X i < c)
    let A (d : ℕ) : Matrix (Fin n) (Fin n) PhysicalCoframeField :=
      Matrix.of fun i j => letterOf physicalCoframeLetters (terminalRowLabel N d (X i) - Y j)
    (A cap).submatrix e e = Matrix.fromBlocks
      ((A 0).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)) 0
      ((A cap).submatrix (e ∘ Sum.inr) (e ∘ Sum.inl))
      ((A cap).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)) := by
  intro e A
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · change letterOf physicalCoframeLetters (terminalRowLabel N cap (X i.val) - Y j.val) =
      letterOf physicalCoframeLetters (terminalRowLabel N 0 (X i.val) - Y j.val)
    have hn : X i.val ≠ N := (i.property.trans_le hN).ne
    simp only [terminalRowLabel, ite_eq_right hn]
  · change letterOf physicalCoframeLetters (terminalRowLabel N cap (X i.val) - Y j.val) = 0
    have hy : c ≤ Y j.val := le_of_not_gt (fun h => j.property ((hc j.val).mpr h))
    simpa only [ite_true] using markedCappedPortEntry_zero_of_cut true i.property hy hN cap
  · rfl
  · rfl

/-- The exact positive suffix cut of a marked calibration is square. The final
partial block is present in both counts and cancels only by the translated flags. -/
theorem markedGenericFlags_suffix_square {η : MarkedInner}
    (hη : η.IsLegal) (hf : 2 ≤ η.period) {s t : ℤ} (hph : η.HasPhases s t)
    (a b : ℕ) (hb : 0 < b) :
    let d := (a : ℤ) * η.period
    let A := markedGenericFlags η s t (a + b)
    SkewRibbonPeriod.height A.1 A.2 (d - 1) = 0 := by
  intro d A
  let B := markedGenericFlags η s t b
  obtain ⟨hr, hc⟩ := markedGenericFlags_suffix hη hf hph a b hb
  have hrs : (A.1.filter (d ≤ ·)).card = B.1.card := by
    rw [hr, Finset.card_image_of_injective _ (add_left_injective d)]
  have hcs : (A.2.filter (d ≤ ·)).card = B.2.card := by
    rw [hc, Finset.card_image_of_injective _ (add_left_injective d)]
  have hA : A.1.card = A.2.card := (markedGenericFlags_height hη hph (show 0 < a + b by omega)).1
  have hB : B.1.card = B.2.card := (markedGenericFlags_height hη hph hb).1
  have hsplit (S : Finset ℤ) :
      (S.filter (· ≤ d - 1)).card + (S.filter (d ≤ ·)).card = S.card := by
    have he : S.filter (fun z : ℤ => ¬ z ≤ d - 1) = S.filter (d ≤ ·) :=
      Finset.filter_congr fun _ _ => by omega
    rw [← he]
    exact Finset.card_filter_add_card_filter_not (s := S) (· ≤ d - 1)
  have h1 := hsplit A.1
  have h2 := hsplit A.2
  unfold SkewRibbonPeriod.height
  omega

/-- The exact uncapped prefix through the whole retained short cap is also square. -/
theorem markedGenericFlags_prefix_square {η : MarkedInner}
    (hη : η.IsLegal) (hf : 2 ≤ η.period) {s t : ℤ} (hph : η.HasPhases s t)
    {a m : ℕ} (ha : 0 < a) (ham : a ≤ m) :
    let d := (a : ℤ) * η.period + η.widthZ
    let A := markedGenericFlags η s t m
    SkewRibbonPeriod.height A.1 A.2 d = 0 := by
  intro d A
  obtain ⟨hr, hc⟩ := markedGenericFlags_prefix hη hf hph ha ham
  unfold SkewRibbonPeriod.height
  have he : (markedGenericFlags η s t a).1.card = (markedGenericFlags η s t a).2.card :=
    (markedGenericFlags_height hη hph ha).1
  rw [hr, hc, he, sub_self]

/-- The ratio of two finite basis determinants forgets independent row and column
reindexing only because the same two signs are used for the whole and capped bases. -/
theorem markedBasis_detRatio_reindex {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A B : Matrix I I PhysicalCoframeField) (eR eC : J ≃ I) (hA : A.det ≠ 0) :
    (B.submatrix eR eC).det / (A.submatrix eR eC).det = B.det / A.det := by
  let f := eC.trans eR.symm
  let a : PhysicalCoframeField := (Equiv.Perm.sign f : ℤ)
  have ha : a ≠ 0 := Int.cast_ne_zero.mpr (Equiv.Perm.sign f).ne_zero
  have h (M : Matrix I I PhysicalCoframeField) :
      (M.submatrix eR eC).det = a * M.det := by
    have he : M.submatrix eR eC = (M.submatrix eR eR).submatrix id f := by
      ext i j
      change M (eR i) (eC j) = M (eR i) (eR (eR.symm (eC j)))
      rw [Equiv.apply_symm_apply]
    rw [he, Matrix.det_permute', Matrix.det_submatrix_equiv_self]
  rw [h A, h B]
  field_simp [ha, hA]

/-- The literal translated flags induce an equivalence onto their filtered indices. -/
theorem exists_translatedFilteredOrder {m n : ℕ} (X : Fin m → ℤ) (U : Fin n → ℤ)
    (hX : Function.Injective X) (hU : Function.Injective U) {d : ℤ}
    (p : ℤ → Prop) [DecidablePred p]
    (h : (Finset.univ.image X).filter p = (Finset.univ.image U).image (· + d)) :
    ∃ e : Fin n ≃ {i : Fin m // p (X i)}, ∀ j, X (e j).val = U j + d := by
  have hpoint (j : Fin n) : ∃ i : {i : Fin m // p (X i)}, X i.val = U j + d := by
    have hm : U j + d ∈ (Finset.univ.image X).filter p := by
      rw [h]
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    obtain ⟨hi, hd⟩ := Finset.mem_filter.mp hm
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp hi
    exact ⟨⟨i, he.symm ▸ hd⟩, he⟩
  choose f hf using hpoint
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, hf⟩
  · intro i j hij
    apply hU
    exact add_right_cancel (calc
      U i + d = X (f i).val := (hf i).symm
      _ = X (f j).val := congrArg (fun k => X k.val) hij
      _ = U j + d := hf j)
  · intro i
    have hi : X i.val ∈ (Finset.univ.image X).filter p :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i.val), i.property⟩
    rw [h] at hi
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨j, Subtype.ext (hX ((hf j).trans he))⟩

/-- Reindex the actual square suffix in an independently sorted shorter calibration.
Both orders use the same restricted square index type, but row and column
coordinates retain their separate physical flags. -/
theorem markedGenericFlags_suffix_orders {η : MarkedInner}
    (hη : η.IsLegal) (hf : 2 ≤ η.period) {s t : ℤ} (hph : η.HasPhases s t)
    (a b : ℕ) (hb : 0 < b) {m n : ℕ} (X Y : Fin m → ℤ) (U V : Fin n → ℤ)
    (hX : StrictAnti X) (hY : StrictAnti Y) (hU : Function.Injective U)
    (hV : Function.Injective V)
    (hSX : Finset.univ.image X = (markedGenericFlags η s t (a + b)).1)
    (hSY : Finset.univ.image Y = (markedGenericFlags η s t (a + b)).2)
    (hSU : Finset.univ.image U = (markedGenericFlags η s t b).1)
    (hSV : Finset.univ.image V = (markedGenericFlags η s t b).2) :
    let d := (a : ℤ) * η.period
    let J := {i : Fin m // ¬ X i < d}
    ∃ eR eC : Fin n ≃ J,
      (∀ i, X (eR i).val = U i + d) ∧ ∀ j, Y (eC j).val = V j + d := by
  intro d J
  have hh := markedGenericFlags_suffix_square hη hf hph a b hb
  have hh' : SkewRibbonPeriod.height (Finset.univ.image X) (Finset.univ.image Y) (d - 1) = 0 := by
    rw [hSX, hSY]
    exact hh
  have hXY := markedSquareCut_common X Y hX hY d hh'
  obtain ⟨h1, h2⟩ := markedGenericFlags_suffix hη hf hph a b hb
  have h1' : (Finset.univ.image X).filter (d ≤ ·) = (Finset.univ.image U).image (· + d) := by
    rw [hSX, hSU]
    exact h1
  have h2' : (Finset.univ.image Y).filter (d ≤ ·) = (Finset.univ.image V).image (· + d) := by
    rw [hSY, hSV]
    exact h2
  obtain ⟨eR, hr⟩ := exists_translatedFilteredOrder X U hX.injective hU (d ≤ ·) h1'
  obtain ⟨eC, hc⟩ := exists_translatedFilteredOrder Y V hY.injective hV (d ≤ ·) h2'
  let er : {i : Fin m // d ≤ X i} ≃ J :=
    { toFun := fun i => ⟨i.val, not_lt_of_ge i.property⟩
      invFun := fun i => ⟨i.val, le_of_not_gt i.property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  let ec : {i : Fin m // d ≤ Y i} ≃ J :=
    { toFun := fun i => ⟨i.val, fun h => (not_lt_of_ge i.property) ((hXY i.val).mp h)⟩
      invFun := fun i => ⟨i.val, le_of_not_gt fun h => i.property ((hXY i.val).mpr h)⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  exact ⟨eR.trans er, eC.trans ec, hr, hc⟩

set_option maxHeartbeats 1300000 in
/-- A genuine terminal change has the same basis determinant multiplier after the
exact positive suffix restriction. Prefix determinants and the two ordering signs
cancel separately; no partial block is replaced by a periodic surrogate. -/
theorem markedGenericFlags_suffix_detRatio {η : MarkedInner}
    (hη : η.IsLegal) (hf : 2 ≤ η.period) {s t : ℤ} (hph : η.HasPhases s t)
    (a b : ℕ) (hb : 0 < b) {m n : ℕ} (X Y : Fin m → ℤ) (U V : Fin n → ℤ)
    (hX : StrictAnti X) (hY : StrictAnti Y) (hU : Function.Injective U)
    (hV : Function.Injective V)
    (hSX : Finset.univ.image X = (markedGenericFlags η s t (a + b)).1)
    (hSY : Finset.univ.image Y = (markedGenericFlags η s t (a + b)).2)
    (hSU : Finset.univ.image U = (markedGenericFlags η s t b).1)
    (hSV : Finset.univ.image V = (markedGenericFlags η s t b).2)
    (cap : ℕ) :
    let NA := (span (markedRowCells η (a + b)) : ℤ)
    let NB := (span (markedRowCells η b) : ℤ)
    let A (k : ℕ) : Matrix (Fin m) (Fin m) PhysicalCoframeField :=
      Matrix.of fun i j => letterOf physicalCoframeLetters (terminalRowLabel NA k (X i) - Y j)
    let B (k : ℕ) : Matrix (Fin n) (Fin n) PhysicalCoframeField :=
      Matrix.of fun i j => letterOf physicalCoframeLetters (terminalRowLabel NB k (U i) - V j)
    (A cap).det / (A 0).det = (B cap).det / (B 0).det := by
  intro NA NB A B
  let d := (a : ℤ) * η.period
  let e := Equiv.sumCompl (fun i : Fin m => X i < d)
  let L (k : ℕ) := (A k).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
  let P := (A 0).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
  have hab : 0 < a + b := by omega
  have hhp (k : ℤ) : 0 ≤ SkewRibbonPeriod.height (Finset.univ.image X) (Finset.univ.image Y) k := by
    rw [hSX, hSY]
    exact markedGenericFlags_height_nonnegative hη hph hab k
  have hA₀ : (A 0).det ≠ 0 := by
    have h := physicalBetaMatrix_ne_zero_of_heights X Y hX hY hhp
    change (Matrix.of fun i j => letterOf physicalCoframeLetters (X i - Y j)).det ≠ 0 at h
    simpa [A, terminalRowLabel] using h
  have hN : NA = NB + d := by
    have hp : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
    unfold NA NB d
    rw [markedRowCells_span hη hab, markedRowCells_span hη hb]
    push_cast
    rw [hp, add_mul]
    ring
  have hd : d ≤ NA := by
    have hNB : 0 ≤ NB := Int.natCast_nonneg _
    omega
  have hsq : SkewRibbonPeriod.height (Finset.univ.image X) (Finset.univ.image Y) (d - 1) = 0 := by
    rw [hSX, hSY]
    exact markedGenericFlags_suffix_square hη hf hph a b hb
  have hc := markedSquareCut_common X Y hX hY d hsq
  have hFact (k : ℕ) : (A k).det = P.det * (L k).det := by
    calc
      _ = ((A k).submatrix e e).det := (Matrix.det_submatrix_equiv_self e _).symm
      _ = _ := by
        have h := markedCappedBasis_split X Y hc hd k
        change (A k).submatrix e e = Matrix.fromBlocks P 0
          ((A k).submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)) (L k) at h
        rw [h, Matrix.det_fromBlocks_zero₁₂]
  have hNZ : P.det ≠ 0 ∧ (L 0).det ≠ 0 := by
    rw [hFact 0] at hA₀
    exact mul_ne_zero_iff.mp hA₀
  obtain ⟨eR, eC, hr, hcol⟩ := markedGenericFlags_suffix_orders hη hf hph a b hb X Y U V
    hX hY hU hV hSX hSY hSU hSV
  have he (k : ℕ) : (L k).submatrix eR eC = B k := by
    ext i j
    change letterOf physicalCoframeLetters
        (terminalRowLabel NA k (X (eR i).val) - Y (eC j).val) =
      letterOf physicalCoframeLetters (terminalRowLabel NB k (U i) - V j)
    rw [hN, hr, hcol, terminalRowLabel_add]
    congr 1
    ring
  have hRatio := markedBasis_detRatio_reindex (L 0) (L cap) eR eC hNZ.2
  rw [he 0, he cap] at hRatio
  rw [hFact cap, hFact 0, hRatio]
  field_simp [hNZ.1, hNZ.2]

/-- The actual raw entry, or the unshifted unit selector in the same label space. -/
noncomputable def cappedOperation (raw : Bool) (N : ℤ) (cap : ℕ) (x y : ℤ) :
    PhysicalCoframeField :=
  if raw then letterOf physicalCoframeLetters (terminalRowLabel N cap x - y)
  else if x = y then 1 else 0

/-- The raw or selector response at two actual operation labels, before applying the
determinant multiplier of the changed generic basis. -/
noncomputable def markedRightResponse {n : ℕ} (X Y : Fin n → ℤ)
    (N x y : ℤ) (cap : ℕ) (b c : Bool) : PhysicalCoframeField :=
  let A : Matrix (Fin n) (Fin n) PhysicalCoframeField :=
    Matrix.of fun i j => letterOf physicalCoframeLetters (terminalRowLabel N cap (X i) - Y j)
  let w := fun j => cappedOperation b N cap x (Y j)
  let v := fun i => cappedOperation c N cap (X i) y
  let z := if b && c then letterOf physicalCoframeLetters (terminalRowLabel N cap x - y) else 0
  z - w ⬝ᵥ (A⁻¹ *ᵥ v)

/-- Matrix multiplication in the common port border reads precisely the specified
pair of operations; the rest of the actual coarse outer ports do not enter this
single inverse contraction. -/
theorem markedPortEffective_eq_rightResponse {n r : ℕ} (X Y : Fin n → ℤ)
    (x y : Fin r → ℤ) (b c : Bool) (N : ℤ) (cap : ℕ) (i j : Fin r) :
    markedPortEffective (coordinatePortBorder (fun i j =>
      letterOf physicalCoframeLetters (terminalRowLabel N cap i - j)) X Y x y b c) i j =
      markedRightResponse X Y N (x i) (y j) cap b c := by
  unfold markedPortEffective markedRightResponse
  rw [Matrix.sub_apply, Matrix.mul_assoc, Matrix.mul_apply]
  have hSel (k : Fin n) :
      (if Y k = x i then (1 : PhysicalCoframeField) else 0) =
        if x i = Y k then 1 else 0 := by
    by_cases h : Y k = x i
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  cases b
  · simp only [coordinatePortBorder, cappedOperation, Matrix.submatrix_apply,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply, Bool.false_eq_true, ite_false, hSel]
    rfl
  · simp only [coordinatePortBorder, cappedOperation, Matrix.submatrix_apply,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply, ite_true]
    rfl

/-- An actual ordered calibration has a nonsingular basis at every cap length. -/
theorem actualCappedBasis_ne_zero {η : MarkedInner} (hη : η.IsLegal)
    {s t : ℤ} (hph : η.HasPhases s t) {m n : ℕ} (hm : 0 < m)
    (X Y : Fin n → ℤ) (hX : StrictAnti X) (hY : StrictAnti Y)
    (hSX : Finset.univ.image X = (markedGenericFlags η s t m).1)
    (hSY : Finset.univ.image Y = (markedGenericFlags η s t m).2) (cap : ℕ) :
    (Matrix.of (fun i j => letterOf physicalCoframeLetters
      (terminalRowLabel (span (markedRowCells η m) : ℤ) cap (X i) - Y j))).det ≠ 0 := by
  have hTop (i : Fin n) : X i ≤ (span (markedRowCells η m) : ℤ) := by
    have hx : X i ∈ (markedGenericFlags η s t m).1 := by
      rw [← hSX]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    exact (Finset.mem_Icc.mp ((markedGenericFlags_bounds hη hph hm).1 hx)).2
  have hheight (k : ℤ) :
      0 ≤ SkewRibbonPeriod.height (Finset.univ.image X) (Finset.univ.image Y) k := by
    rw [hSX, hSY]
    exact markedGenericFlags_height_nonnegative hη hph hm k
  exact markedTerminalBasis_ne_zero X Y hX hY hTop hheight cap

set_option maxHeartbeats 2000000 in
/-- The actual right cap operation at coarse separation `b > 0` has precisely the
inverse contraction of the genuine shorter row calibration, for every added cap
length. The prefix is excluded by its causal zero; no boundary data are inferred
from a periodic limit. -/
theorem markedRightResponse_suffix_ports {η : MarkedInner}
    (hη : η.IsLegal) (hf : 2 ≤ η.period) {s t : ℤ} (hph : η.HasPhases s t)
    (a b : ℕ) (hb : 0 < b) {m n : ℕ} (X Y : Fin m → ℤ) (U V : Fin n → ℤ)
    (hX : StrictAnti X) (hY : StrictAnti Y) (hU : StrictAnti U) (hV : StrictAnti V)
    (hSX : Finset.univ.image X = (markedGenericFlags η s t (a + b)).1)
    (hSY : Finset.univ.image Y = (markedGenericFlags η s t (a + b)).2)
    (hSU : Finset.univ.image U = (markedGenericFlags η s t b).1)
    (hSV : Finset.univ.image V = (markedGenericFlags η s t b).2)
    (x y : ℤ) (hy₀ : 0 ≤ y) (cap : ℕ) :
    let d := (a : ℤ) * η.period
    let NA := (span (markedRowCells η (a + b)) : ℤ)
    let NB := (span (markedRowCells η b) : ℤ)
    markedRightResponse X Y NA (x + d) (y + d) cap (markedInsertRow η) (markedInsertCol η) =
      markedRightResponse U V NB x y cap (markedInsertRow η) (markedInsertCol η) := by
  intro d NA NB
  let br := markedInsertRow η
  let bc := markedInsertCol η
  let A (k : ℕ) : Matrix (Fin m) (Fin m) PhysicalCoframeField :=
    Matrix.of fun i j => letterOf physicalCoframeLetters (terminalRowLabel NA k (X i) - Y j)
  let B : Matrix (Fin n) (Fin n) PhysicalCoframeField :=
    Matrix.of fun i j => letterOf physicalCoframeLetters (terminalRowLabel NB cap (U i) - V j)
  let w (j : Fin m) := cappedOperation br NA cap (x + d) (Y j)
  let v (i : Fin m) := cappedOperation bc NA cap (X i) (y + d)
  let w' (j : Fin n) := cappedOperation br NB cap x (V j)
  let v' (i : Fin n) := cappedOperation bc NB cap (U i) y
  let e := Equiv.sumCompl (fun i : Fin m => X i < d)
  let P := (A 0).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
  let C := (A cap).submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)
  let L := (A cap).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
  have hab : 0 < a + b := by omega
  have hA : (A cap).det ≠ 0 := actualCappedBasis_ne_zero hη hph hab X Y hX hY hSX hSY cap
  have hB : B.det ≠ 0 := actualCappedBasis_ne_zero hη hph hb U V hU hV hSU hSV cap
  have hN : NA = NB + d := by
    have hp : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
    unfold NA NB d
    rw [markedRowCells_span hη hab, markedRowCells_span hη hb]
    push_cast
    rw [hp, add_mul]
    ring
  have hd : d ≤ NA := by
    have hNB : 0 ≤ NB := Int.natCast_nonneg _
    omega
  have hy : d ≤ y + d := by omega
  have hsq : SkewRibbonPeriod.height (Finset.univ.image X) (Finset.univ.image Y) (d - 1) = 0 := by
    rw [hSX, hSY]
    exact markedGenericFlags_suffix_square hη hf hph a b hb
  have hc := markedSquareCut_common X Y hX hY d hsq
  have hSplit : (A cap).submatrix e e = Matrix.fromBlocks P 0 C L :=
    markedCappedBasis_split X Y hc hd cap
  have hAe : ((A cap).submatrix e e).det ≠ 0 := by
    rw [Matrix.det_submatrix_equiv_self]
    exact hA
  have hT : (Matrix.fromBlocks P 0 C L).det ≠ 0 := hSplit ▸ hAe
  have hL : L.det ≠ 0 := by
    rw [Matrix.det_fromBlocks_zero₁₂] at hT
    exact (mul_ne_zero_iff.mp hT).2
  have hv : v ∘ e = Sum.elim (0 : {i : Fin m // X i < d} → PhysicalCoframeField)
      ((v ∘ e) ∘ Sum.inr) := by
    funext i
    rcases i with i | i
    · exact markedCappedPortEntry_zero_of_cut bc i.property hy hd cap
    · rfl
  have hcon : w ⬝ᵥ ((A cap)⁻¹ *ᵥ v) =
      ((w ∘ e) ∘ Sum.inr) ⬝ᵥ (L⁻¹ *ᵥ ((v ∘ e) ∘ Sum.inr)) := by
    rw [← markedResponse_reindex (A cap) e e v w hA hAe, hSplit, hv,
      markedTerminalBlock_solve P C L _ hT]
    simp [dotProduct, Fintype.sum_sum_type, Function.comp_apply]
  obtain ⟨eR, eC, hr, hcol⟩ := markedGenericFlags_suffix_orders hη hf hph a b hb X Y U V
    hX hY hU.injective hV.injective hSX hSY hSU hSV
  have hM : L.submatrix eR eC = B := by
    ext i j
    change letterOf physicalCoframeLetters
        (terminalRowLabel NA cap (X (eR i).val) - Y (eC j).val) =
      letterOf physicalCoframeLetters (terminalRowLabel NB cap (U i) - V j)
    rw [hN, hr, hcol, terminalRowLabel_add]
    congr 1
    ring
  have hv' : (((v ∘ e) ∘ Sum.inr) ∘ eR) = v' := by
    funext i
    change cappedOperation bc NA cap (X (eR i).val) (y + d) =
      cappedOperation bc NB cap (U i) y
    rw [hN, hr]
    exact markedCappedPortEntry_add bc NB d (U i) y cap
  have hw' : (((w ∘ e) ∘ Sum.inr) ∘ eC) = w' := by
    funext i
    change cappedOperation br NA cap (x + d) (Y (eC i).val) =
      cappedOperation br NB cap x (V i)
    rw [hN, hcol]
    exact markedCappedPortEntry_add br NB d x (V i) cap
  have hRe := markedResponse_reindex L eR eC ((v ∘ e) ∘ Sum.inr) ((w ∘ e) ∘ Sum.inr)
    hL (hM.symm ▸ hB)
  rw [hv', hw', hM] at hRe
  change (if br && bc then letterOf physicalCoframeLetters
      (terminalRowLabel NA cap (x + d) - (y + d)) else 0) - w ⬝ᵥ ((A cap)⁻¹ *ᵥ v) =
    (if br && bc then letterOf physicalCoframeLetters
      (terminalRowLabel NB cap x - y) else 0) - w' ⬝ᵥ (B⁻¹ *ᵥ v')
  rw [hcon, ← hRe, hN, terminalRowLabel_add]
  have hraw : terminalRowLabel NB cap x + d - (y + d) = terminalRowLabel NB cap x - y := by ring
  rw [hraw]

/-- The positive-separation terminal port of an actual row reads the shorter cap. -/
theorem markedRightResponse_suffix {η : MarkedInner}
    (hη : η.IsLegal) (hf : 2 ≤ η.period) {s t : ℤ} (hph : η.HasPhases s t)
    (a b : ℕ) (hb : 0 < b) {m n : ℕ} (X Y : Fin m → ℤ) (U V : Fin n → ℤ)
    (hX : StrictAnti X) (hY : StrictAnti Y) (hU : StrictAnti U) (hV : StrictAnti V)
    (hSX : Finset.univ.image X = (markedGenericFlags η s t (a + b)).1)
    (hSY : Finset.univ.image Y = (markedGenericFlags η s t (a + b)).2)
    (hSU : Finset.univ.image U = (markedGenericFlags η s t b).1)
    (hSV : Finset.univ.image V = (markedGenericFlags η s t b).2) (cap : ℕ) :
    let x := (b : ℤ) * η.period + s
    let d := (a : ℤ) * η.period
    let NA := (span (markedRowCells η (a + b)) : ℤ)
    let NB := (span (markedRowCells η b) : ℤ)
    markedRightResponse X Y NA (x + d) (t + d) cap (markedInsertRow η) (markedInsertCol η) =
      markedRightResponse U V NB x t cap (markedInsertRow η) (markedInsertCol η) :=
  markedRightResponse_suffix_ports hη hf hph a b hb X Y U V hX hY hU hV hSX hSY hSU hSV
    _ t (hph.facts hη).1.2.2.1 cap

@[simp] theorem terminalRowLabel_zero (N x : ℤ) : terminalRowLabel N 0 x = x := by
  simp [terminalRowLabel]

set_option maxHeartbeats 2000000 in
/-- Before the terminal row moves, an observation in a shorter prefix uses exactly
that actual prefix calibration, including its final partial block. The input at
`y` is unrestricted: if it comes from a later level, the prefix reads zero. -/
theorem markedRightResponse_prefix {η : MarkedInner}
    (hη : η.IsLegal) (hf : 2 ≤ η.period) {s t : ℤ} (hph : η.HasPhases s t)
    {a m : ℕ} (ha : 0 < a) (ham : a ≤ m) {r n : ℕ} (X Y : Fin r → ℤ) (U V : Fin n → ℤ)
    (hX : StrictAnti X) (hY : StrictAnti Y) (hU : StrictAnti U) (hV : StrictAnti V)
    (hSX : Finset.univ.image X = (markedGenericFlags η s t m).1)
    (hSY : Finset.univ.image Y = (markedGenericFlags η s t m).2)
    (hSU : Finset.univ.image U = (markedGenericFlags η s t a).1)
    (hSV : Finset.univ.image V = (markedGenericFlags η s t a).2)
    {x y : ℤ} (hx : x ≤ (a : ℤ) * η.period + η.widthZ) :
    markedRightResponse X Y (span (markedRowCells η m)) x y 0 (markedInsertRow η) (markedInsertCol η) =
      markedRightResponse U V (span (markedRowCells η a)) x y 0 (markedInsertRow η) (markedInsertCol η) := by
  let d := (a : ℤ) * η.period + η.widthZ
  let c := d + 1
  let br := markedInsertRow η
  let bc := markedInsertCol η
  let A : Matrix (Fin r) (Fin r) PhysicalCoframeField :=
    Matrix.of fun i j => letterOf physicalCoframeLetters (X i - Y j)
  let B : Matrix (Fin n) (Fin n) PhysicalCoframeField :=
    Matrix.of fun i j => letterOf physicalCoframeLetters (U i - V j)
  let port (raw : Bool) (u v : ℤ) := cappedOperation raw 0 0 u v
  let w (j : Fin r) := port br x (Y j)
  let v (i : Fin r) := port bc (X i) y
  let w' (j : Fin n) := port br x (V j)
  let v' (i : Fin n) := port bc (U i) y
  let e := Equiv.sumCompl (fun i : Fin r => X i < c)
  let P := A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
  let C := A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)
  let L := A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
  have hA : A.det ≠ 0 := by
    simpa only [A, terminalRowLabel_zero] using
      actualCappedBasis_ne_zero hη hph (ha.trans_le ham) X Y hX hY hSX hSY 0
  have hB : B.det ≠ 0 := by
    simpa only [B, terminalRowLabel_zero] using
      actualCappedBasis_ne_zero hη hph ha U V hU hV hSU hSV 0
  have hh : SkewRibbonPeriod.height (Finset.univ.image X) (Finset.univ.image Y) (c - 1) = 0 := by
    rw [hSX, hSY, show c - 1 = d by dsimp only [c]; omega]
    exact markedGenericFlags_prefix_square hη hf hph ha ham
  have hc := markedSquareCut_common X Y hX hY c hh
  have hSplit : A.submatrix e e = Matrix.fromBlocks P 0 C L := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · have hy : c ≤ Y j.val := le_of_not_gt (fun he => j.property ((hc j.val).mpr he))
      exact markedUncappedPortEntry_zero_of_cut true i.property hy
    · rfl
    · rfl
  have hAe : (A.submatrix e e).det ≠ 0 := by
    rw [Matrix.det_submatrix_equiv_self]
    exact hA
  have hT : (Matrix.fromBlocks P 0 C L).det ≠ 0 := hSplit ▸ hAe
  have hP : P.det ≠ 0 := by
    rw [Matrix.det_fromBlocks_zero₁₂] at hT
    exact (mul_ne_zero_iff.mp hT).1
  have hw : w ∘ e = Sum.elim ((w ∘ e) ∘ Sum.inl) 0 := by
    funext j
    rcases j with j | j
    · rfl
    · have hy : c ≤ Y j.val := le_of_not_gt (fun he => j.property ((hc j.val).mpr he))
      change cappedOperation br 0 0 x (Y j.val) = 0
      unfold cappedOperation
      rw [terminalRowLabel_zero]
      exact markedUncappedPortEntry_zero_of_cut br (show x < c by dsimp only [c, d]; omega) hy
  have hcon : w ⬝ᵥ (A⁻¹ *ᵥ v) =
      ((w ∘ e) ∘ Sum.inl) ⬝ᵥ (P⁻¹ *ᵥ ((v ∘ e) ∘ Sum.inl)) := by
    rw [← markedResponse_reindex A e e v w hA hAe, hSplit, hw]
    have hh' := markedPrefixResponse P C L (v ∘ e) ((w ∘ e) ∘ Sum.inl) 0 hT
    simpa only [zero_sub, neg_inj, Function.comp_def, Sum.elim_inl] using hh'
  obtain ⟨h1, h2⟩ := markedGenericFlags_prefix hη hf hph ha ham
  have crop (S : Finset ℤ) : S.filter (· < c) = S.filter (· ≤ d) :=
    Finset.filter_congr fun z _ => (show z < d + 1 ↔ z ≤ d by omega)
  have h1' : (Finset.univ.image X).filter (· < c) = (Finset.univ.image U).image (· + 0) := by
    rw [crop, hSX, hSU]
    simpa using h1
  have h2' : (Finset.univ.image Y).filter (· < c) = (Finset.univ.image V).image (· + 0) := by
    rw [crop, hSY, hSV]
    simpa using h2
  obtain ⟨eR, hr⟩ := exists_translatedFilteredOrder X U hX.injective hU.injective (· < c) h1'
  obtain ⟨eY, hcol⟩ := exists_translatedFilteredOrder Y V hY.injective hV.injective (· < c) h2'
  let f : {i : Fin r // Y i < c} ≃ {i : Fin r // X i < c} :=
    { toFun := fun i => ⟨i.val, (hc i.val).mpr i.property⟩
      invFun := fun i => ⟨i.val, (hc i.val).mp i.property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  let eC := eY.trans f
  have hy' (j : Fin n) : Y (eC j).val = V j := by
    change Y (eY j).val = V j
    simpa only [add_zero] using hcol j
  have hx' (i : Fin n) : X (eR i).val = U i := by simpa only [add_zero] using hr i
  have hM : P.submatrix eR eC = B := by
    ext i j
    change letterOf physicalCoframeLetters (X (eR i).val - Y (eC j).val) =
      letterOf physicalCoframeLetters (U i - V j)
    rw [hx', hy']
  have hv' : (((v ∘ e) ∘ Sum.inl) ∘ eR) = v' := by
    funext i
    change port bc (X (eR i).val) y = port bc (U i) y
    rw [hx']
  have hw' : (((w ∘ e) ∘ Sum.inl) ∘ eC) = w' := by
    funext i
    change port br x (Y (eC i).val) = port br x (V i)
    rw [hy']
  have he := markedResponse_reindex P eR eC ((v ∘ e) ∘ Sum.inl) ((w ∘ e) ∘ Sum.inl)
    hP (hM.symm ▸ hB)
  rw [hv', hw', hM] at he
  have hout : w ⬝ᵥ (A⁻¹ *ᵥ v) = w' ⬝ᵥ (B⁻¹ *ᵥ v') := hcon.trans he.symm
  unfold markedRightResponse
  simp only [w, v, w', v', port, cappedOperation, terminalRowLabel_zero] at hout
  simp only [cappedOperation, terminalRowLabel_zero]
  exact congrArg (fun z => (if br && bc then letterOf physicalCoframeLetters (x - y) else 0) - z) hout

set_option maxHeartbeats 1700000 in
/-- An uncapped effective entry with positive coarse separation is the response of
the actual row of that length. The prefix handles the true shortened final block;
the suffix transports the true lower port back to its own initial seam. -/
theorem markedRightResponse_uncapped_positive {η : MarkedInner}
    (hη : η.IsLegal) (hf : 2 ≤ η.period) {s t : ℤ} (hph : η.HasPhases s t)
    {p q m : ℕ} (hqp : q < p) (hpm : p ≤ m) {r n : ℕ}
    (X Y : Fin r → ℤ) (U V : Fin n → ℤ)
    (hX : StrictAnti X) (hY : StrictAnti Y) (hU : StrictAnti U) (hV : StrictAnti V)
    (hSX : Finset.univ.image X = (markedGenericFlags η s t m).1)
    (hSY : Finset.univ.image Y = (markedGenericFlags η s t m).2)
    (hSU : Finset.univ.image U = (markedGenericFlags η s t (p - q)).1)
    (hSV : Finset.univ.image V = (markedGenericFlags η s t (p - q)).2) :
    markedRightResponse X Y (span (markedRowCells η m))
        ((p : ℤ) * η.period + s) ((q : ℤ) * η.period + t) 0
        (markedInsertRow η) (markedInsertCol η) =
      markedRightResponse U V (span (markedRowCells η (p - q)))
        (((p - q : ℕ) : ℤ) * η.period + s) t 0 (markedInsertRow η) (markedInsertCol η) := by
  have hp : 0 < p := by omega
  have hb : 0 < p - q := by omega
  have hpb : q + (p - q) = p := by omega
  obtain ⟨_, R, C, hR, hC, hSR, hSC, _⟩ := exists_markedGenericFlags_basis hη hph hp
  obtain ⟨⟨_, hs, _, _⟩, _, _, _, _, _⟩ := hph.facts hη
  have hxs : (p : ℤ) * η.period + s ≤ (p : ℤ) * η.period + η.widthZ := by omega
  have hpre := markedRightResponse_prefix hη hf hph hp hpm X Y R C hX hY hR hC
    hSX hSY hSR hSC (y := (q : ℤ) * η.period + t) hxs
  have hSR' : Finset.univ.image R = (markedGenericFlags η s t (q + (p - q))).1 := by
    rw [hpb]
    exact hSR
  have hSC' : Finset.univ.image C = (markedGenericFlags η s t (q + (p - q))).2 := by
    rw [hpb]
    exact hSC
  have htail := markedRightResponse_suffix hη hf hph q (p - q) hb R C U V hR hC hU hV
    hSR' hSC' hSU hSV 0
  have hx : ((p - q : ℕ) : ℤ) * η.period + s + (q : ℤ) * η.period = (p : ℤ) * η.period + s := by
    have hcast : (q : ℤ) + ((p - q : ℕ) : ℤ) = (p : ℤ) := by exact_mod_cast hpb
    rw [← hcast]
    ring
  have htail' : markedRightResponse R C (span (markedRowCells η p))
        ((p : ℤ) * η.period + s) ((q : ℤ) * η.period + t) 0
        (markedInsertRow η) (markedInsertCol η) =
      markedRightResponse U V (span (markedRowCells η (p - q)))
        (((p - q : ℕ) : ℤ) * η.period + s) t 0 (markedInsertRow η) (markedInsertCol η) := by
    dsimp only at htail
    rw [hpb, hx, add_comm t] at htail
    exact htail
  exact hpre.trans htail'

set_option maxHeartbeats 1900000 in
/-- A true terminal cap leaves a strictly earlier effective row unchanged. The
prefix sees exactly the original raw and selector inputs, and keeps its square
finite basis even when the genuine last period is only partially occupied. -/
theorem markedRightResponse_cap_before_prefix {η : MarkedInner}
    (hη : η.IsLegal) (hf : 2 ≤ η.period) {s t : ℤ} (hph : η.HasPhases s t)
    {p m : ℕ} (hp : 0 < p) (hpm : p < m) {r : ℕ} (X Y : Fin r → ℤ)
    (hX : StrictAnti X) (hY : StrictAnti Y)
    (hSX : Finset.univ.image X = (markedGenericFlags η s t m).1)
    (hSY : Finset.univ.image Y = (markedGenericFlags η s t m).2)
    {x y : ℤ} (hx : x ≤ (p : ℤ) * η.period + η.widthZ) (cap : ℕ) :
    markedRightResponse X Y (span (markedRowCells η m)) x y cap (markedInsertRow η) (markedInsertCol η) =
      markedRightResponse X Y (span (markedRowCells η m)) x y 0 (markedInsertRow η) (markedInsertCol η) := by
  let N := (span (markedRowCells η m) : ℤ)
  let d := (p : ℤ) * η.period + η.widthZ
  let c := d + 1
  let br := markedInsertRow η
  let bc := markedInsertCol η
  let A (k : ℕ) : Matrix (Fin r) (Fin r) PhysicalCoframeField :=
    Matrix.of fun i j => letterOf physicalCoframeLetters (terminalRowLabel N k (X i) - Y j)
  let w (j : Fin r) := cappedOperation br N 0 x (Y j)
  let v (k : ℕ) (i : Fin r) := cappedOperation bc N k (X i) y
  let e := Equiv.sumCompl (fun i : Fin r => X i < c)
  let P := (A 0).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
  let z := if br && bc then letterOf physicalCoframeLetters (x - y) else 0
  have hm : 0 < m := by omega
  have hN : N = (m : ℤ) * η.period + η.width := by
    unfold N
    rw [markedRowCells_span hη hm]
    push_cast
    rw [Int.toNat_of_nonneg hη.period_pos.le]
  have hcN : c ≤ N := by
    have hl := mul_le_mul_of_nonneg_right (show (p : ℤ) + 1 ≤ m by omega) hη.period_pos.le
    rw [add_mul, one_mul] at hl
    change (p : ℤ) * η.period + (η.width : ℤ) + 1 ≤ N
    omega
  have hxc : x < c := by
    change x ≤ d at hx
    dsimp only [c]
    omega
  have hxn : x ≠ N := (hxc.trans_le hcN).ne
  have hh : SkewRibbonPeriod.height (Finset.univ.image X) (Finset.univ.image Y) (c - 1) = 0 := by
    rw [hSX, hSY, show c - 1 = d by dsimp only [c]; omega]
    exact markedGenericFlags_prefix_square hη hf hph hp hpm.le
  have hc := markedSquareCut_common X Y hX hY c hh
  have hw : w ∘ e = Sum.elim ((w ∘ e) ∘ Sum.inl) 0 := by
    funext j
    rcases j with j | j
    · rfl
    · have hy : c ≤ Y j.val := le_of_not_gt (fun he => j.property ((hc j.val).mpr he))
      exact markedCappedPortEntry_zero_of_cut br hxc hy hcN 0
  have hv (k : ℕ) : (v k ∘ e) ∘ Sum.inl = (v 0 ∘ e) ∘ Sum.inl := by
    funext i
    change cappedOperation bc N k (X i.val) y = cappedOperation bc N 0 (X i.val) y
    unfold cappedOperation
    simp only [terminalRowLabel, ite_eq_right (i.property.trans_le hcN).ne]
  have hresponse (k : ℕ) : markedRightResponse X Y N x y k br bc =
      z - ((w ∘ e) ∘ Sum.inl) ⬝ᵥ (P⁻¹ *ᵥ ((v 0 ∘ e) ∘ Sum.inl)) := by
    let C := (A k).submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)
    let L := (A k).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
    have hA := actualCappedBasis_ne_zero hη hph hm X Y hX hY hSX hSY k
    have hAe : ((A k).submatrix e e).det ≠ 0 := by
      rw [Matrix.det_submatrix_equiv_self]
      exact hA
    have hSplit : (A k).submatrix e e = Matrix.fromBlocks P 0 C L :=
      markedCappedBasis_split X Y hc hcN k
    have hT : (Matrix.fromBlocks P 0 C L).det ≠ 0 := hSplit ▸ hAe
    have horig : markedRightResponse X Y N x y k br bc = z - w ⬝ᵥ ((A k)⁻¹ *ᵥ v k) := by
      simp only [markedRightResponse, cappedOperation, w, v, A, z, terminalRowLabel, ite_eq_right hxn]
    rw [horig, ← markedResponse_reindex (A k) e e (v k) w hA hAe, hSplit, hw]
    have hpre := markedPrefixResponse P C L (v k ∘ e) ((w ∘ e) ∘ Sum.inl) z hT
    rw [hv k] at hpre
    simpa only [Function.comp_def, Sum.elim_inl] using hpre
  exact (hresponse cap).trans (hresponse 0).symm

private theorem markedRightResponse_zero_of_cut {n : ℕ} (X Y : Fin n → ℤ)
    {d N x y : ℤ} (hX : ∀ i, X i < d) (hx : x < d) (hy : d ≤ y) (b c : Bool) :
    markedRightResponse X Y N x y 0 b c = 0 := by
  unfold markedRightResponse
  have hv : (fun i => cappedOperation c N 0 (X i) y) = 0 := by
    funext i
    unfold cappedOperation
    rw [terminalRowLabel_zero]
    exact markedUncappedPortEntry_zero_of_cut c (hX i) hy
  have hz : (if b && c then letterOf physicalCoframeLetters (terminalRowLabel N 0 x - y)
      else 0) = 0 := by
    rw [terminalRowLabel_zero]
    split
    · exact letterOf_of_neg _ (sub_neg.mpr (hx.trans_le hy))
    · rfl
  rw [hv, hz]
  dsimp only
  rw [Matrix.mulVec_zero, dotProduct_zero, sub_zero]

/-- An uncapped effective entry at negative coarse separation is an actual zero.
The finite prefix contains no nonzero part of the selected or raw later input. -/
theorem markedRightResponse_uncapped_negative {η : MarkedInner}
    (hη : η.IsLegal) (hf : 2 ≤ η.period) {s t : ℤ} (hph : η.HasPhases s t)
    {p q m : ℕ} (hp : 0 < p) (hpq : p < q) (hpm : p ≤ m) {r : ℕ}
    (X Y : Fin r → ℤ) (hX : StrictAnti X) (hY : StrictAnti Y)
    (hSX : Finset.univ.image X = (markedGenericFlags η s t m).1)
    (hSY : Finset.univ.image Y = (markedGenericFlags η s t m).2) :
    markedRightResponse X Y (span (markedRowCells η m))
      ((p : ℤ) * η.period + s) ((q : ℤ) * η.period + t) 0
      (markedInsertRow η) (markedInsertCol η) = 0 := by
  let d := (p : ℤ) * η.period + η.widthZ
  obtain ⟨_, U, V, hU, hV, hSU, hSV, _⟩ := exists_markedGenericFlags_basis hη hph hp
  obtain ⟨⟨_, hs, ht, _⟩, _, _, _, _, hwidth⟩ := hph.facts hη
  have hxs : (p : ℤ) * η.period + s ≤ d := by dsimp only [d]; omega
  have hy : d + 1 ≤ (q : ℤ) * η.period + t := by
    have hh := mul_le_mul_of_nonneg_right (show (p : ℤ) + 1 ≤ q by omega) hη.period_pos.le
    rw [add_mul, one_mul] at hh
    dsimp only [d]
    omega
  have hN : (span (markedRowCells η p) : ℤ) = d := by
    unfold d
    rw [markedRowCells_span hη hp]
    push_cast
    rw [Int.toNat_of_nonneg hη.period_pos.le]
    rfl
  have hU' (i : Fin _) : U i < d + 1 := by
    have hi : U i ∈ (markedGenericFlags η s t p).1 := by
      rw [← hSU]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hi' := (Finset.mem_Icc.mp ((markedGenericFlags_bounds hη hph hp).1 hi)).2
    omega
  have h := markedRightResponse_prefix hη hf hph hp hpm X Y U V hX hY hU hV
    hSX hSY hSU hSV (y := (q : ℤ) * η.period + t) hxs
  exact h.trans (markedRightResponse_zero_of_cut U V hU' (by omega) hy _ _)

/-- Two decreasing restrictions to the same ordinal slots use the same reindexing. -/
theorem orderedTranslations_eq {m n : ℕ} {p : Fin m → Prop}
    (X Y : Fin m → ℤ) (U V : Fin n → ℤ) {d : ℤ}
    (hX : StrictAnti X) (hY : StrictAnti Y) (hU : StrictAnti U) (hV : StrictAnti V)
    (eR eC : Fin n ≃ {i : Fin m // p i})
    (hr : ∀ i, X (eR i).val = U i + d) (hc : ∀ j, Y (eC j).val = V j + d) :
    eR = eC := by
  let J := {i : Fin m // p i}
  have mono (L : Fin m → ℤ) (K : Fin n → ℤ) (hL : StrictAnti L) (hK : StrictAnti K)
      (e : Fin n ≃ J) (he : ∀ i, L (e i).val = K i + d) :
      StrictMono (fun i => (e i).val) := by
    intro i j hij
    by_contra! h
    have hn : (e j).val ≠ (e i).val :=
      fun hval => hij.ne (e.injective (Subtype.ext hval.symm))
    have hlt : (e j).val < (e i).val := lt_of_le_of_ne h hn
    have h1 := hL hlt
    have h2 := hK hij
    rw [he i, he j] at h1
    omega
  let z (i : J) := -((i.val.val : ℕ) : ℤ)
  have hzinj : Function.Injective z := by
    intro i j h
    apply Subtype.ext
    apply Fin.ext
    dsimp only [z] at h
    omega
  have anti (e : Fin n ≃ J) (he : StrictMono (fun i => (e i).val)) :
      StrictAnti (z ∘ e) := by
    intro i j h
    have h' := he h
    change (e i).val.val < (e j).val.val at h'
    change -((e j).val.val : ℤ) < -((e i).val.val : ℤ)
    omega
  exact sortingEquiv_eq_of_label_change z hzinj id
    (by intro _ _ _ _ h; exact h) eR eC
    (anti eR (mono X U hX hU eR hr)) (anti eC (mono Y V hY hV eC hc))

/-- When both shorter arrays are in decreasing order, the two restricted suffix
permutations coincide as ordinal maps. Thus the uncapped suffix determinant is
transported with no unexplained sign in the generic basis. -/
theorem markedGenericFlags_suffix_orders_common {η : MarkedInner}
    (hη : η.IsLegal) (hf : 2 ≤ η.period) {s t : ℤ} (hph : η.HasPhases s t)
    (a b : ℕ) (hb : 0 < b) {m n : ℕ} (X Y : Fin m → ℤ) (U V : Fin n → ℤ)
    (hX : StrictAnti X) (hY : StrictAnti Y) (hU : StrictAnti U) (hV : StrictAnti V)
    (hSX : Finset.univ.image X = (markedGenericFlags η s t (a + b)).1)
    (hSY : Finset.univ.image Y = (markedGenericFlags η s t (a + b)).2)
    (hSU : Finset.univ.image U = (markedGenericFlags η s t b).1)
    (hSV : Finset.univ.image V = (markedGenericFlags η s t b).2) :
    let d := (a : ℤ) * η.period
    let J := {i : Fin m // ¬ X i < d}
    ∃ e : Fin n ≃ J, (∀ i, X (e i).val = U i + d) ∧ ∀ j, Y (e j).val = V j + d := by
  intro d J
  obtain ⟨eR, eC, hr, hc⟩ := markedGenericFlags_suffix_orders hη hf hph a b hb X Y U V
    hX hY hU.injective hV.injective hSX hSY hSU hSV
  have h := orderedTranslations_eq X Y U V hX hY hU hV eR eC hr hc
  exact ⟨eR, hr, h.symm ▸ hc⟩

set_option maxHeartbeats 1300000 in
/-- Remove exactly the first whole period from the actual generic basis. Its
determinant factors by the literal first-period block; the shorter factor still
contains the complete final partial block. -/
theorem markedGenericFlags_det_removeFirst {η : MarkedInner}
    (hη : η.IsLegal) (hf : 2 ≤ η.period) {s t : ℤ} (hph : η.HasPhases s t)
    {b : ℕ} (hb : 0 < b) {m n : ℕ} (X Y : Fin m → ℤ) (U V : Fin n → ℤ)
    (hX : StrictAnti X) (hY : StrictAnti Y) (hU : StrictAnti U) (hV : StrictAnti V)
    (hSX : Finset.univ.image X = (markedGenericFlags η s t (1 + b)).1)
    (hSY : Finset.univ.image Y = (markedGenericFlags η s t (1 + b)).2)
    (hSU : Finset.univ.image U = (markedGenericFlags η s t b).1)
    (hSV : Finset.univ.image V = (markedGenericFlags η s t b).2) :
    let e := Equiv.sumCompl (fun i : Fin m => X i < η.period)
    let A : Matrix (Fin m) (Fin m) PhysicalCoframeField :=
      Matrix.of fun i j => letterOf physicalCoframeLetters (X i - Y j)
    let B : Matrix (Fin n) (Fin n) PhysicalCoframeField :=
      Matrix.of fun i j => letterOf physicalCoframeLetters (U i - V j)
    A.det = (A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)).det * B.det := by
  intro e A B
  have hh : SkewRibbonPeriod.height (Finset.univ.image X) (Finset.univ.image Y) (η.period - 1) = 0 := by
    rw [hSX, hSY]
    unfold SkewRibbonPeriod.height
    have he (S : Finset ℤ) : S.filter (· ≤ η.period - 1) = S.filter (· < η.period) :=
      Finset.filter_congr fun _ _ => by omega
    rw [he, he, markedGenericFlags_prefix_card_eq hη hf hph (show 0 < 1 + b by omega), sub_self]
  have hc := markedSquareCut_common X Y hX hY η.period hh
  let L := A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
  have hSplit : A.submatrix e e = Matrix.fromBlocks
      (A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)) 0
      (A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)) L := by
    simpa only [terminalRowLabel_zero] using
      markedCappedBasis_split X Y hc (N := η.period) le_rfl 0
  have hOrder := markedGenericFlags_suffix_orders_common hη hf hph 1 b hb X Y U V
    hX hY hU hV hSX hSY hSU hSV
  obtain ⟨f₀, hr₀, hcol₀⟩ := hOrder
  let e₀ : {i : Fin m // ¬ X i < (1 : ℤ) * η.period} ≃
      {i : Fin m // ¬ X i < η.period} :=
    Equiv.subtypeEquivRight (fun _ => by rw [one_mul])
  let f := f₀.trans e₀
  have hr (i : Fin n) : X (f i).val = U i + η.period := by
    change X (f₀ i).val = U i + η.period
    simpa only [Nat.cast_one, one_mul] using hr₀ i
  have hcol (j : Fin n) : Y (f j).val = V j + η.period := by
    change Y (f₀ j).val = V j + η.period
    simpa only [Nat.cast_one, one_mul] using hcol₀ j
  have hL : L.submatrix f f = B := by
    ext i j
    change letterOf physicalCoframeLetters (X (f i).val - Y (f j).val) =
      letterOf physicalCoframeLetters (U i - V j)
    rw [hr, hcol]
    congr 1
    ring
  calc
    A.det = (A.submatrix e e).det := (Matrix.det_submatrix_equiv_self e A).symm
    _ = (A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)).det * L.det := by
      rw [hSplit, Matrix.det_fromBlocks_zero₁₂]
    _ = _ := by rw [← Matrix.det_submatrix_equiv_self f L, hL]

/-- The literal first-period determinant is independent of the number of complete
outer periods retained. The same ordered equivalence works on the row and column
axes, so no sign is absorbed into this finite determinant factor. -/
theorem markedGenericFlags_firstPeriod_det {η : MarkedInner}
    (hη : η.IsLegal) (hf : 2 ≤ η.period) {s t : ℤ} (hph : η.HasPhases s t)
    {b : ℕ} (hb : 0 < b) {m n : ℕ} (X Y : Fin m → ℤ) (U V : Fin n → ℤ)
    (hX : StrictAnti X) (hY : StrictAnti Y) (hU : StrictAnti U) (hV : StrictAnti V)
    (hSX : Finset.univ.image X = (markedGenericFlags η s t b).1)
    (hSY : Finset.univ.image Y = (markedGenericFlags η s t b).2)
    (hSU : Finset.univ.image U = (markedGenericFlags η s t 1).1.filter (· < η.period))
    (hSV : Finset.univ.image V = (markedGenericFlags η s t 1).2.filter (· < η.period)) :
    let e := Equiv.sumCompl (fun i : Fin m => X i < η.period)
    let A : Matrix (Fin m) (Fin m) PhysicalCoframeField :=
      Matrix.of fun i j => letterOf physicalCoframeLetters (X i - Y j)
    let B : Matrix (Fin n) (Fin n) PhysicalCoframeField :=
      Matrix.of fun i j => letterOf physicalCoframeLetters (U i - V j)
    (A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)).det = B.det := by
  intro e A B
  have hh : SkewRibbonPeriod.height (Finset.univ.image X) (Finset.univ.image Y) (η.period - 1) = 0 := by
    rw [hSX, hSY]
    unfold SkewRibbonPeriod.height
    have he (S : Finset ℤ) : S.filter (· ≤ η.period - 1) = S.filter (· < η.period) :=
      Finset.filter_congr fun _ _ => by omega
    rw [he, he, markedGenericFlags_prefix_card_eq hη hf hph hb, sub_self]
  have hc := markedSquareCut_common X Y hX hY η.period hh
  obtain ⟨hx, hy⟩ := markedGenericFlags_first_period hη hf hph hb
  have h1 : (Finset.univ.image X).filter (· < η.period) = (Finset.univ.image U).image (· + 0) := by
    rw [hSX, hSU]
    simpa using hx
  have h2 : (Finset.univ.image Y).filter (· < η.period) = (Finset.univ.image V).image (· + 0) := by
    rw [hSY, hSV]
    simpa using hy
  obtain ⟨eR, hr⟩ := exists_translatedFilteredOrder X U hX.injective hU.injective (· < η.period) h1
  obtain ⟨eY, hC⟩ := exists_translatedFilteredOrder Y V hY.injective hV.injective (· < η.period) h2
  let f : {i : Fin m // Y i < η.period} ≃ {i : Fin m // X i < η.period} :=
    { toFun := fun i => ⟨i.val, (hc i.val).mpr i.property⟩
      invFun := fun i => ⟨i.val, (hc i.val).mp i.property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  let eC := eY.trans f
  have hcol (j : Fin n) : Y (eC j).val = V j + (0 : ℤ) := hC j
  have he := orderedTranslations_eq X Y U V hX hY hU hV eR eC hr hcol
  have hM : ((A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)).submatrix eR eR) = B := by
    ext i j
    change letterOf physicalCoframeLetters (X (eR i).val - Y (eR j).val) =
      letterOf physicalCoframeLetters (U i - V j)
    rw [hr, he, hcol, add_zero, add_zero]
  rw [← Matrix.det_submatrix_equiv_self eR _, hM]

set_option maxHeartbeats 1800000 in
/-- The complete uncapped basis determinant has its genuine geometric period
factor. The length-one determinant contains the final partial block, so this
formula is valid without inventing a connected length-zero outer. -/
theorem markedGenericFlags_det_geometric {η : MarkedInner}
    (hη : η.IsLegal) (hf : 2 ≤ η.period) {s t : ℤ} (hph : η.HasPhases s t)
    {ℓ n₁ : ℕ} (U V : Fin ℓ → ℤ) (R C : Fin n₁ → ℤ)
    (hU : StrictAnti U) (hV : StrictAnti V) (hR : StrictAnti R) (hC : StrictAnti C)
    (hSU : Finset.univ.image U = (markedGenericFlags η s t 1).1.filter (· < η.period))
    (hSV : Finset.univ.image V = (markedGenericFlags η s t 1).2.filter (· < η.period))
    (hSR : Finset.univ.image R = (markedGenericFlags η s t 1).1)
    (hSC : Finset.univ.image C = (markedGenericFlags η s t 1).2) :
    let Δ := (Matrix.of (fun i j => letterOf physicalCoframeLetters (U i - V j))).det
    let D := (Matrix.of (fun i j => letterOf physicalCoframeLetters (R i - C j))).det
    ∀ m > 0, ∀ (n : ℕ) (X Y : Fin n → ℤ),
      StrictAnti X → StrictAnti Y →
      Finset.univ.image X = (markedGenericFlags η s t m).1 →
      Finset.univ.image Y = (markedGenericFlags η s t m).2 →
      (Matrix.of (fun i j => letterOf physicalCoframeLetters (X i - Y j))).det =
        Δ ^ (m - 1) * D := by
  intro Δ D m
  induction m with
  | zero => omega
  | succ m ih =>
    intro hm n X Y hX hY hSX hSY
    by_cases hm₀ : m = 0
    · subst m
      have hRows := hSX.trans hSR.symm
      have hCols := hSY.trans hSC.symm
      have he := congrArg Finset.card hRows
      rw [Finset.card_image_of_injective _ hX.injective,
        Finset.card_image_of_injective _ hR.injective, Finset.card_univ, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin] at he
      subst n
      have eq_ordered (a b : Fin n₁ → ℤ) (ha : StrictAnti a) (hb : StrictAnti b)
          (he : Finset.univ.image a = Finset.univ.image b) : a = b := by
        apply strictAnti_eq_of_range_eq ha hb
        ext z
        simpa [Finset.mem_image, Set.mem_range] using Finset.ext_iff.mp he z
      have hr := eq_ordered X R hX hR hRows
      have hc := eq_ordered Y C hY hC hCols
      rw [hr, hc]
      simp [D]
    · have hm' : 0 < m := Nat.pos_of_ne_zero hm₀
      obtain ⟨k, A, B, hA, hB, hSA, hSB, _⟩ := exists_markedGenericFlags_basis hη hph hm'
      have hx : Finset.univ.image X = (markedGenericFlags η s t (1 + m)).1 := by
        simpa only [Nat.add_comm] using hSX
      have hy : Finset.univ.image Y = (markedGenericFlags η s t (1 + m)).2 := by
        simpa only [Nat.add_comm] using hSY
      have hremove := markedGenericFlags_det_removeFirst hη hf hph hm' X Y A B
        hX hY hA hB hx hy hSA hSB
      have hperiod := markedGenericFlags_firstPeriod_det hη hf hph hm X Y U V
        hX hY hU hV hSX hSY hSU hSV
      have htail := ih hm' k A B hA hB hSA hSB
      dsimp only at hremove hperiod
      rw [hperiod, htail] at hremove
      rw [hremove]
      change Δ * (Δ ^ (m - 1) * D) = Δ ^ m * D
      rw [← mul_assoc, ← pow_succ', show m - 1 + 1 = m by omega]

set_option maxHeartbeats 2200000 in
/-- The changed terminal response, with the determinant multiplier from the entire
actual basis, is the physical right cap of the genuine shorter row, divided by
its ordinary basis determinant. The displayed sign is independent of the cap length. -/
theorem markedTerminalResponse_ratio_calibration {η : MarkedInner}
    (hη : η.IsLegal) (hf : 2 ≤ η.period) {s t : ℤ} (hph : η.HasPhases s t)
    (a b : ℕ) (hb : 0 < b) {m n : ℕ} (X Y : Fin m → ℤ) (U V : Fin n → ℤ)
    (hX : StrictAnti X) (hY : StrictAnti Y) (hU : StrictAnti U) (hV : StrictAnti V)
    (hSX : Finset.univ.image X = (markedGenericFlags η s t (a + b)).1)
    (hSY : Finset.univ.image Y = (markedGenericFlags η s t (a + b)).2)
    (hSU : Finset.univ.image U = (markedGenericFlags η s t b).1)
    (hSV : Finset.univ.image V = (markedGenericFlags η s t b).2) :
    let d := (a : ℤ) * η.period
    let x := (b : ℤ) * η.period + s
    let NA := (span (markedRowCells η (a + b)) : ℤ)
    let A (k : ℕ) : Matrix (Fin m) (Fin m) PhysicalCoframeField :=
      Matrix.of fun i j => letterOf physicalCoframeLetters (terminalRowLabel NA k (X i) - Y j)
    let B : Matrix (Fin n) (Fin n) PhysicalCoframeField :=
      Matrix.of fun i j => letterOf physicalCoframeLetters (U i - V j)
    let f := algebraMap SkewGluing.Lambda PhysicalCoframeField
    let norm := f (SkewMarkedFactor.normalizerRow η) *
      (f (SkewMarkedFactor.normalizerColumn η) * f (SkewMarkedFactor.normalizerDiagonal η)) ^ b
    ∃ ε : ℤˣ, ∀ cap : ℕ,
      (A cap).det / (A 0).det *
        markedRightResponse X Y NA (x + d) (t + d) cap (markedInsertRow η) (markedInsertCol η) =
      ((ε : ℤ) : PhysicalCoframeField) * (norm / B.det) *
        (markedRowHeadFactor η b * markedRowCap η b cap false) := by
  intro d x NA A B f norm
  let O := rowCells 0 (b : ℤ)
  let P := (cellProfile O).2
  let NB := (span (markedRowCells η b) : ℤ)
  let D (k : ℕ) : Matrix (Fin n) (Fin n) PhysicalCoframeField :=
    Matrix.of fun i j => letterOf physicalCoframeLetters (terminalRowLabel NB k (U i) - V j)
  have hO : IsConnectedSkew O := isConnectedSkew_rowCells (by exact_mod_cast hb)
  have hP : P.xi 0 = (b : ℤ) := by
    have hspan : span O = b := SkewMarkedFactor.span_rowCells'
    exact (SkewRibbonPeriod.span_eq_xi_zero hO).symm.trans (congrArg (Nat.cast : ℕ → ℤ) hspan)
  have hRank : (cellProfile O).1 = 0 := by
    have h := (cellProfile_spec hO).1
    have hcols : numRows O = 1 := SkewMarkedFactor.numRows_rowCells hb
    omega
  have hLast : (Fin.last (cellProfile O).1 : Fin ((cellProfile O).1 + 1)) = 0 :=
    Fin.ext (by simp [hRank])
  have hQ : P.zeta 0 = 0 := by rw [← hLast, P.zeta_last]
  have hR : ((cellProfile (markedRowCells η b)).2.xi 0) = NB :=
    (SkewRibbonPeriod.span_eq_xi_zero (hη.isConnectedSkew_compose hO)).symm
  have hTop (i : Fin n) : U i ≤ NB := by
    have hi : U i ∈ (markedGenericFlags η s t b).1 := by
      rw [← hSU]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    exact (Finset.mem_Icc.mp ((markedGenericFlags_bounds hη hph hb).1 hi)).2
  obtain ⟨ε, hε⟩ := markedRightCalibration_effective hη hf hph hb U V hU hV hSU hSV hTop
  refine ⟨ε, fun cap => ?_⟩
  have hcal := hε cap
  rw [markedPortEffective_eq_rightResponse, hR, hP, hQ, zero_mul, zero_add] at hcal
  change (D cap).det * markedRightResponse U V NB x t cap (markedInsertRow η) (markedInsertCol η) =
    ((ε : ℤ) : PhysicalCoframeField) * norm *
      (markedRowHeadFactor η b * markedRowCap η b cap false) at hcal
  have hB : D 0 = B := by
    ext i j
    change letterOf physicalCoframeLetters (terminalRowLabel NB 0 (U i) - V j) =
      letterOf physicalCoframeLetters (U i - V j)
    rw [terminalRowLabel_zero]
  have hRatio := markedGenericFlags_suffix_detRatio hη hf hph a b hb X Y U V hX hY hU.injective
    hV.injective hSX hSY hSU hSV cap
  change (A cap).det / (A 0).det = (D cap).det / (D 0).det at hRatio
  rw [hB] at hRatio
  have hResp := markedRightResponse_suffix hη hf hph a b hb X Y U V hX hY hU hV
    hSX hSY hSU hSV cap
  change markedRightResponse X Y NA (x + d) (t + d) cap (markedInsertRow η) (markedInsertCol η) =
    markedRightResponse U V NB x t cap (markedInsertRow η) (markedInsertCol η) at hResp
  rw [hRatio, hResp]
  rw [div_mul_eq_mul_div, hcal]
  ring

/-- Independent row and column weights contribute a single determinant factor. -/
theorem markedDet_of_row_column_weights {K I : Type*} [CommRing K] [Fintype I]
    [DecidableEq I] (D E : Matrix I I K) (l r : I → K)
    (h : ∀ i j, D i j = l i * E i j * r j) :
    D.det = ((Matrix.diagonal l).det * (Matrix.diagonal r).det) * E.det := by
  have he : D = Matrix.diagonal l * E * Matrix.diagonal r := by
    ext i j
    rw [h i j]
    simp [Matrix.mul_apply, Matrix.diagonal_apply]
  rw [he, Matrix.det_mul, Matrix.det_mul]
  ring

set_option maxHeartbeats 2200000 in
/-- Assemble the exact physical terminal cap from the proved weights on its modified
effective row and its retained effective rows. Diagonal, negative, and positive
responses must all be accounted for in `hOrd`; no terms may be omitted. The output is
the entire physical determinant with a scalar independent of `cap`. -/
theorem markedActualRightCap_det_from_weights {η : MarkedInner} (hη : η.IsLegal)
    (hf : 2 ≤ η.period) {s t : ℤ} (hph : η.HasPhases s t) {O : Diagram} (hO : IsConnectedSkew O)
    {n : ℕ} (X Y : Fin n → ℤ) (hX : StrictAnti X) (hY : StrictAnti Y)
    (hSX : Finset.univ.image X = (markedGenericFlags η s t (span O)).1)
    (hSY : Finset.univ.image Y = (markedGenericFlags η s t (span O)).2)
    (l r : Fin ((cellProfile O).1 + 1) → PhysicalCoframeField) :
    let P := (cellProfile O).2
    let R := (cellProfile (η.compose O)).2
    let a := fun k => markedCapFieldMap hη (physicalCoframeLetters k)
    let x := fun i => P.xi i * η.period + s
    let y := fun i => P.zeta i * η.period + t
    let D (cap : ℕ) := coordinatePortBorder (fun i j =>
      letterOf physicalCoframeLetters (terminalRowLabel (R.xi 0) cap i - j))
        X Y x y (markedInsertRow η) (markedInsertCol η)
    let A (cap : ℕ) := (D cap).submatrix Sum.inl Sum.inl
    let target (cap : ℕ) :=
      (fullMatrixOf a (profileBetaDiagram P)).updateRow 0 (fun j =>
        letterOf (fun k => markedRowHeadFactor η k * markedRowCap η k cap false)
          (P.xi 0 - P.zeta j))
    (∀ cap i j, i ≠ 0 →
      markedPortEffective (D cap) i j = l i * target cap i j * r j) →
    (∀ cap j, (A cap).det / (A 0).det * markedPortEffective (D cap) 0 j =
      l 0 * target cap 0 j * r j) →
    ∃ S : PhysicalCoframeField, ∀ cap : ℕ,
      algebraMap Lambda PhysicalCoframeField (cellSchur (rowProbeProfile R cap).cells) =
        S * (target cap).det := by
  intro P R a x y D A target hOrd hTerm
  let m := span O
  have hm : 0 < m := Finset.card_pos.mpr (hO.2.1.image SkewGluing.content)
  have hSpan : (span (η.compose O) : ℤ) = (m : ℤ) * η.period + η.width :=
    MarkedInner.span_compose hO hη
  have hp : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  have hR : R.xi 0 = (span (markedRowCells η m) : ℤ) := by
    have hr : R.xi 0 = (span (η.compose O) : ℤ) :=
      (SkewRibbonPeriod.span_eq_xi_zero (hη.isConnectedSkew_compose hO)).symm
    rw [hr, hSpan, markedRowCells_span hη hm]
    push_cast
    rw [hp]
  have hA (cap : ℕ) : (A cap).det ≠ 0 := by
    change (Matrix.of (fun i j => letterOf physicalCoframeLetters
      (terminalRowLabel (R.xi 0) cap (X i) - Y j))).det ≠ 0
    rw [hR]
    exact actualCappedBasis_ne_zero hη hph hm X Y hX hY hSX hSY cap
  obtain ⟨ε, hε⟩ := markedActualBorder_rightCap_signed hη hf hph hO X Y
    hX.injective hY.injective hSX hSY
  let σ : PhysicalCoframeField := (ε : ℤ)
  have hs : σ ≠ 0 := Int.cast_ne_zero.mpr ε.ne_zero
  refine ⟨σ⁻¹ * ((A 0).det * ((Matrix.diagonal l).det * (Matrix.diagonal r).det)), fun cap => ?_⟩
  let E := markedPortEffective (D cap)
  let ρ := (A cap).det / (A 0).det
  let F := E.updateRow 0 (ρ • E.row 0)
  have hW (i j) : F i j = l i * target cap i j * r j := by
    by_cases hi : i = 0
    · subst i
      change (E.updateRow 0 (ρ • E.row 0)) 0 j = _
      rw [Matrix.updateRow_self]
      exact hTerm cap j
    · change (E.updateRow 0 (ρ • E.row 0)) i j = _
      rw [Matrix.updateRow_ne hi]
      exact hOrd cap i j hi
  have hF : F.det = ρ * E.det := by
    have he : E.updateRow 0 (E.row 0) = E := by
      ext i j
      by_cases hi : i = 0
      · subst i
        rw [Matrix.updateRow_self, Matrix.row_apply]
      · rw [Matrix.updateRow_ne hi]
    rw [show F = E.updateRow 0 (ρ • E.row 0) from rfl, Matrix.det_updateRow_smul, he]
  have hNative : (D cap).det = (A 0).det * F.det := by
    rw [markedPortEffective_det (D cap) (hA cap), hF]
    change (A cap).det * E.det = (A 0).det * ((A cap).det / (A 0).det * E.det)
    field_simp [hA 0]
  have he : (D cap).det = σ * algebraMap Lambda PhysicalCoframeField
      (cellSchur (rowProbeProfile R cap).cells) := hε cap
  rw [hNative, markedDet_of_row_column_weights F (target cap) l r hW] at he
  apply (mul_left_cancel₀ hs)
  rw [← he]
  field_simp [hs]

/-- Read the effective response from any exact square suffix containing the active
right input. This includes a cut at the start of the genuine last partial period,
and does not require the two port levels to be distinct. -/
theorem markedRightResponse_crop_suffix {n : ℕ} (X Y : Fin n → ℤ)
    {N x y cut : ℤ} (hc : ∀ i, X i < cut ↔ Y i < cut) (hN : cut ≤ N) (hy : cut ≤ y)
    (cap : ℕ) (b c : Bool) :
    let A : Matrix (Fin n) (Fin n) PhysicalCoframeField :=
      Matrix.of fun i j => letterOf physicalCoframeLetters (terminalRowLabel N cap (X i) - Y j)
    let J := {i : Fin n // ¬ X i < cut}
    let B : Matrix J J PhysicalCoframeField :=
      Matrix.of fun i j => letterOf physicalCoframeLetters (terminalRowLabel N cap (X i.val) - Y j.val)
    let w : J → PhysicalCoframeField := fun j => cappedOperation b N cap x (Y j.val)
    let v : J → PhysicalCoframeField := fun i => cappedOperation c N cap (X i.val) y
    let z := if b && c then letterOf physicalCoframeLetters (terminalRowLabel N cap x - y) else 0
    A.det ≠ 0 → B.det ≠ 0 ∧
      markedRightResponse X Y N x y cap b c = z - w ⬝ᵥ (B⁻¹ *ᵥ v) := by
  intro A J B w v z hA
  let I := {i : Fin n // X i < cut}
  let e := Equiv.sumCompl (fun i : Fin n => X i < cut)
  let A₀ : Matrix (Fin n) (Fin n) PhysicalCoframeField :=
    Matrix.of fun i j => letterOf physicalCoframeLetters (terminalRowLabel N 0 (X i) - Y j)
  let P := A₀.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
  let C := A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)
  let W (j : Fin n) := cappedOperation b N cap x (Y j)
  let V (i : Fin n) := cappedOperation c N cap (X i) y
  have hSplit : A.submatrix e e = Matrix.fromBlocks P 0 C B :=
    markedCappedBasis_split X Y hc hN cap
  have he : (A.submatrix e e).det ≠ 0 := by
    rw [Matrix.det_submatrix_equiv_self]
    exact hA
  have hT : (Matrix.fromBlocks P 0 C B).det ≠ 0 := hSplit ▸ he
  have hk : B.det ≠ 0 := by
    rw [Matrix.det_fromBlocks_zero₁₂] at hT
    exact (mul_ne_zero_iff.mp hT).2
  have hv : V ∘ e = Sum.elim (0 : I → PhysicalCoframeField) v := by
    funext i
    rcases i with i | i
    · exact markedCappedPortEntry_zero_of_cut c i.property hy hN cap
    · rfl
  refine ⟨hk, ?_⟩
  change z - W ⬝ᵥ (A⁻¹ *ᵥ V) = _
  rw [← markedResponse_reindex A e e V W hA he, hSplit, hv]
  have hh := markedSuffixResponse P C C B B v (W ∘ e) z hT hT
  rw [div_self hT, div_self hk, one_mul, one_mul] at hh
  exact hh

end SkewAreaInduction
