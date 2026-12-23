/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewAreaInduction.AnchorHeadResidue
import SkewCoframeRigidity.UnitRestoration.SpliceNonzeroMain.CellTop

/-!
# Literal cuts at a positioned proper block

In the decreasing beta order, the upper cap is the upper exterior spliced to the block,
and the lower cap is the block spliced to the lower exterior. These are the two
one-sided minors of `hi:actual-minors`, in native rather than increasing-content order.
-/

namespace SkewAreaInduction

open SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.FixedCap
open SkewCoframeRigidity.UnitRestoration (SameLists)

section Positioned

variable {n s a : ℕ} {K : BetaDiagram (n + 1)} {A : BetaDiagram (a + 1)} {z : ℤ}

/-- Complete the retained upper proper slots at the first row of the block. -/
def positionedUpperExterior (h : BlockRel K s a A z) (hs : CutAt K s) : BetaDiagram (s + 1) :=
  have hsz := h.hr
  have hx : A.row 0 + z = K.row ⟨s + 1, by omega⟩ := h.row 0
  capOf K s (by omega) (A.row 0 + z)
    (by
      rw [hx]
      exact K.row_strictAnti (show (⟨s, by omega⟩ : Fin (n + 1)) < ⟨s + 1, by omega⟩ from
        Nat.lt_succ_self s))
    (fun i hi => by
      have e : (⟨i.val, by omega⟩ : Fin n).castSucc = i := Fin.ext rfl
      rw [hx, ← e]
      exact hs ⟨s, by omega⟩ ⟨i.val, by omega⟩ (le_refl _) hi)

theorem positionedUpperExterior_norm (h : BlockRel K s a A z) (hs : CutAt K s) :
    IsNorm (positionedUpperExterior h hs) := by
  unfold positionedUpperExterior
  apply capOf_isNorm

private abbrev lowerCutIndex (h : BlockRel K s a A z)
    (i : Fin (n - (s + a + 1) + 1)) : Fin (n + 1) :=
  ⟨s + a + 1 + i.val, by have := h.hr; have := i.isLt; omega⟩

private def lowerCutRow (h : BlockRel K s a A z)
    (i : Fin (n - (s + a + 1) + 1)) : ℤ :=
  if i = 0 then z else K.row (lowerCutIndex h i)

/-- Complete the retained lower proper slots at the last column of the block. -/
def positionedLowerExterior (h : BlockRel K s a A z) (hA : IsNorm A)
    (he : CutAt K (s + a + 1)) : BetaDiagram (n - (s + a + 1) + 1) where
  row := lowerCutRow h
  col i := K.col (lowerCutIndex h i)
  row_strictAnti := by
    have hsz := h.hr
    have hz := h.col (Fin.last a)
    rw [hA, zero_add] at hz
    intro i j hij
    have hij' : i.val < j.val := hij
    have hj : j ≠ 0 := fun e => by
      rw [e, Fin.val_zero] at hij'
      omega
    by_cases hi : i = 0
    · simp only [lowerCutRow, ite_eq_left hi, ite_eq_right hj]
      let k : Fin n := ⟨s + a + j.val, by have := j.isLt; omega⟩
      have hkj : k.succ = lowerCutIndex h j := Fin.ext (by
        change s + a + j.val + 1 = s + a + 1 + j.val
        omega)
      rw [← hkj]
      have hjv : 0 < j.val := by
        by_contra! h0
        exact hj (Fin.ext (by omega))
      exact (he k ⟨s + a, by omega⟩ (by change s + a + 1 ≤ s + a + j.val; omega)
        (Nat.lt_succ_self _)).trans_eq hz.symm
    · simp only [lowerCutRow, ite_eq_right hi, ite_eq_right hj]
      exact K.row_strictAnti (show s + a + 1 + i.val < s + a + 1 + j.val by omega)
  col_strictAnti := by
    intro i j hij
    have hij' : i.val < j.val := hij
    exact K.col_strictAnti (show s + a + 1 + i.val < s + a + 1 + j.val by omega)
  row_nonempty := by
    have hsz := h.hr
    intro i
    by_cases hi : i = 0
    · have hz := h.col (Fin.last a)
      rw [hA, zero_add] at hz
      rw [lowerCutRow, ite_eq_left hi]
      apply lt_of_lt_of_eq _ hz.symm
      exact K.col_strictAnti (show s + a < s + a + 1 + i.val by omega)
    · rw [lowerCutRow, ite_eq_right hi]
      exact K.row_nonempty _

theorem positionedLowerExterior_norm (h : BlockRel K s a A z) (hK : IsNorm K)
    (hA : IsNorm A) (he : CutAt K (s + a + 1)) :
    IsNorm (positionedLowerExterior h hA he) := by
  have := h.hr
  have eq : lowerCutIndex h (Fin.last _) = Fin.last n := Fin.ext (by
    simp only [Fin.val_last]
    omega)
  change K.col (lowerCutIndex h (Fin.last _)) = 0
  rw [eq, hK]

private theorem positionedLowerExterior_connected (h : BlockRel K s a A z)
    (hK : K.Connected) (hA : IsNorm A) (he : CutAt K (s + a + 1)) :
    (positionedLowerExterior h hA he).Connected := by
  refine ⟨Nat.succ_pos _, fun i hi => ?_⟩
  have hsz := h.hr
  have hn : (⟨i.val + 1, hi⟩ : Fin (n - (s + a + 1) + 1)) ≠ 0 := fun e => by
    have hv := congrArg Fin.val e
    change i.val + 1 = 0 at hv
    omega
  change K.col (lowerCutIndex h i) ≤ lowerCutRow h ⟨i.val + 1, hi⟩
  rw [lowerCutRow, ite_eq_right hn]
  have hlt : (lowerCutIndex h i).val + 1 < n + 1 := by
    change s + a + 1 + i.val + 1 < n + 1
    omega
  exact hK.2 (lowerCutIndex h i) hlt

/-- The upper one-sided cap, with the block's first row removed at the splice. -/
def positionedUpperCap (h : BlockRel K s a A z) (hA : IsNorm A) (hs : CutAt K s) :
    BetaDiagram (s + a + 1) :=
  splice (positionedUpperExterior h hs) A (positionedUpperExterior_norm h hs) hA

/-- The lower one-sided cap, with the block's last column removed at the splice. -/
def positionedLowerCap (h : BlockRel K s a A z) (hK : IsNorm K) (hA : IsNorm A)
    (he : CutAt K (s + a + 1)) : BetaDiagram (a + (n - (s + a + 1)) + 1) :=
  splice A (positionedLowerExterior h hA he) hA (positionedLowerExterior_norm h hK hA he)

theorem positionedLowerCap_norm (h : BlockRel K s a A z) (hK : IsNorm K) (hA : IsNorm A)
    (he : CutAt K (s + a + 1)) : IsNorm (positionedLowerCap h hK hA he) :=
  splice_norm A _ hA (positionedLowerExterior_norm h hK hA he)

/-- Every row survives in order after dropping the parent rows above the selected block. -/
theorem positionedLowerCap_row (h : BlockRel K s a A z) (hK : IsNorm K) (hA : IsNorm A)
    (he : CutAt K (s + a + 1)) (i : Fin (a + (n - (s + a + 1)) + 1)) :
    (positionedLowerCap h hK hA he).row i =
      K.row ⟨s + 1 + i.val, by have := h.hr; have := i.isLt; omega⟩ := by
  let W := positionedLowerExterior h hA he
  have hsz := h.hr
  have hi := i.isLt
  have hw : W.row 0 = z := by change lowerCutRow h 0 = z; simp [lowerCutRow]
  change spliceRow A W i = _
  by_cases ht : i.val < a + 1
  · rw [spliceRow_top A W i ht, hw]
    exact (add_comm _ _).trans (h.row ⟨i.val, ht⟩)
  · rw [spliceRow_bot A W i ht]
    change lowerCutRow h ⟨i.val - a, _⟩ = _
    rw [lowerCutRow, ite_eq_right (by
      intro e
      have hv := congrArg Fin.val e
      change i.val - a = 0 at hv
      omega)]
    apply congrArg K.row
    exact Fin.ext (by change s + a + 1 + (i.val - a) = s + 1 + i.val; omega)

/-- The lower cap keeps the columns from the start of the block down, skipping its last column. -/
theorem positionedLowerCap_col (h : BlockRel K s a A z) (hK : IsNorm K) (hA : IsNorm A)
    (he : CutAt K (s + a + 1)) (i : Fin (a + (n - (s + a + 1)) + 1)) :
    (positionedLowerCap h hK hA he).col i =
      K.col ⟨s + i.val + (if i.val < a then 0 else 1), by
        have := h.hr; have := i.isLt; split <;> omega⟩ := by
  let W := positionedLowerExterior h hA he
  have hsz := h.hr
  have hv := i.isLt
  have hw : W.row 0 = z := by change lowerCutRow h 0 = z; simp [lowerCutRow]
  change spliceCol A W i = _
  by_cases ht : i.val < a
  · rw [spliceCol_top A W i ht, hw]
    have e : (⟨s + i.val + (if i.val < a then 0 else 1), by split <;> omega⟩ :
        Fin (n + 1)) = ⟨s + i.val, by omega⟩ := Fin.ext (by
          change s + i.val + (if i.val < a then 0 else 1) = s + i.val
          rw [ite_eq_left ht, Nat.add_zero])
    rw [e]
    exact (add_comm _ _).trans (h.col ⟨i.val, by omega⟩)
  · rw [spliceCol_bot A W i ht]
    change K.col (lowerCutIndex h ⟨i.val - a, _⟩) = _
    apply congrArg K.col
    exact Fin.ext (by
      change s + a + 1 + (i.val - a) = s + i.val + (if i.val < a then 0 else 1)
      rw [ite_eq_right ht]
      omega)

/-- The upper cap retains the parent rows above and within the block, except its first row. -/
theorem positionedUpperCap_row (h : BlockRel K s a A z) (hA : IsNorm A)
    (hs : CutAt K s) (i : Fin (s + a + 1)) :
    (positionedUpperCap h hA hs).row i =
      K.row ⟨i.val + (if i.val ≤ s then 0 else 1), by
        have := h.hr; have := i.isLt; split <;> omega⟩ - z := by
  let V := positionedUpperExterior h hs
  have hsz := h.hr
  have hi' := i.isLt
  change spliceRow V A i = _
  by_cases hi : i.val ≤ s
  · rw [spliceRow_top V A i (by omega)]
    have e : (⟨i.val + (if i.val ≤ s then 0 else 1), by split <;> omega⟩ :
        Fin (n + 1)) = ⟨i.val, by omega⟩ := Fin.ext (by
          change i.val + (if i.val ≤ s then 0 else 1) = i.val
          rw [ite_eq_left hi, Nat.add_zero])
    rw [e]
    let x := K.row ⟨i.val, by omega⟩
    change A.row 0 + (x - (A.row 0 + z)) = x - z
    omega
  · rw [spliceRow_bot V A i (by omega)]
    have hx := h.row ⟨i.val - s, by omega⟩
    have e : (⟨s + 1 + (i.val - s), by omega⟩ : Fin (n + 1)) =
        ⟨i.val + (if i.val ≤ s then 0 else 1), by split <;> omega⟩ := Fin.ext (by
          change s + 1 + (i.val - s) = i.val + (if i.val ≤ s then 0 else 1)
          rw [ite_eq_right hi]
          omega)
    change A.row ⟨i.val - s, _⟩ + z = K.row ⟨s + 1 + (i.val - s), _⟩ at hx
    rw [e] at hx
    exact eq_sub_of_add_eq hx

/-- The upper cap retains the parent columns through the block's last column. -/
theorem positionedUpperCap_col (h : BlockRel K s a A z) (hA : IsNorm A)
    (hs : CutAt K s) (i : Fin (s + a + 1)) :
    (positionedUpperCap h hA hs).col i =
      K.col ⟨i.val, by have := h.hr; have := i.isLt; omega⟩ - z := by
  let V := positionedUpperExterior h hs
  have hsz := h.hr
  have hi' := i.isLt
  change spliceCol V A i = _
  by_cases hi : i.val < s
  · rw [spliceCol_top V A i hi]
    change A.row 0 + (if i.val < s then K.col ⟨i.val, _⟩ - (A.row 0 + z) else 0) = _
    rw [ite_eq_left hi]
    let y := K.col ⟨i.val, by omega⟩
    change A.row 0 + (y - (A.row 0 + z)) = y - z
    omega
  · rw [spliceCol_bot V A i hi]
    have hx := h.col ⟨i.val - s, by omega⟩
    have e : (⟨s + (i.val - s), by omega⟩ : Fin (n + 1)) =
        ⟨i.val, by omega⟩ := Fin.ext (by change s + (i.val - s) = i.val; omega)
    change A.col ⟨i.val - s, _⟩ + z = K.col ⟨s + (i.val - s), _⟩ at hx
    rw [e] at hx
    exact eq_sub_of_add_eq hx

/-- Both one-sided frames are genuine connected, normalized diagrams; the four
projection lemmas identify their complete ordered lists with the literal deletions. -/
theorem positioned_cap_frames (h : BlockRel K s a A z) (hK : IsNorm K) (hA : IsNorm A)
    (hKc : K.Connected) (hAc : A.Connected) (hs : CutAt K s) (he : CutAt K (s + a + 1)) :
    let U := positionedUpperCap h hA hs
    let L := positionedLowerCap h hK hA he
    U.Connected ∧ IsNorm U ∧ L.Connected ∧ IsNorm L := by
  intro U L
  let V := positionedUpperExterior h hs
  have hVc : V.Connected := by
    unfold V positionedUpperExterior
    exact capOf_connected _ _ _ _ _ _ hKc
  exact ⟨splice_connected V A (positionedUpperExterior_norm h hs) hA hVc hAc,
    splice_norm V A (positionedUpperExterior_norm h hs) hA,
    splice_connected A _ hA (positionedLowerExterior_norm h hK hA he) hAc
      (positionedLowerExterior_connected h hKc hA he),
    positionedLowerCap_norm h hK hA he⟩

end Positioned

/-- Appending a head below the block leaves the complete upper cap unchanged,
since normalization removes the head's shift from both retained lists. -/
theorem positioned_upper_cap_splice {n m s a : ℕ}
    {K : BetaDiagram (n + 1)} {B : BetaDiagram (m + 1)} {A : BetaDiagram (a + 1)} {z : ℤ}
    (hK : IsNorm K) (hB : IsNorm B) (hA : IsNorm A) (h : BlockRel K s a A z)
    (hs : CutAt K s) (he : CutAt K (s + a + 1)) :
    let p := splice_retains_upper_block hK hB h hs he
    positionedUpperCap p.1 hA p.2.1 = positionedUpperCap h hA hs := by
  intro p
  have hsz := h.hr
  apply SkewCoframeRigidity.UnitRestoration.BetaDiagram.eq_of_rows_cols
  · funext i
    have hi := i.isLt
    rw [positionedUpperCap_row, positionedUpperCap_row]
    have htop : i.val + (if i.val ≤ s then 0 else 1) < n + 1 := by split <;> omega
    change spliceRow K B ⟨i.val + (if i.val ≤ s then 0 else 1), _⟩ - (z + B.row 0) = _
    rw [spliceRow_top K B _ htop]
    let x := K.row ⟨i.val + (if i.val ≤ s then 0 else 1), htop⟩
    change B.row 0 + x - (z + B.row 0) = x - z
    omega
  · funext i
    have hi := i.isLt
    rw [positionedUpperCap_col, positionedUpperCap_col]
    change spliceCol K B ⟨i.val, _⟩ - (z + B.row 0) = _
    rw [spliceCol_top K B _ (by change i.val < n; omega)]
    let y := K.col ⟨i.val, by omega⟩
    change B.row 0 + y - (z + B.row 0) = y - z
    omega

/-- Cutting the extended parent at the retained block on the lower side commutes
with appending the head below it. The result identifies every ordered beta entry;
`SameLists.schur_eq` therefore needs no additional flag or determinant premise. -/
theorem positioned_lower_cap_splice {n m s a : ℕ}
    {K : BetaDiagram (n + 1)} {B : BetaDiagram (m + 1)} {A : BetaDiagram (a + 1)} {z : ℤ}
    (hK : IsNorm K) (hB : IsNorm B) (hA : IsNorm A) (h : BlockRel K s a A z)
    (hs : CutAt K s) (he : CutAt K (s + a + 1)) :
    let p := splice_retains_upper_block hK hB h hs he
    SameLists (positionedLowerCap p.1 (splice_norm K B hK hB) hA p.2.2)
      (splice (positionedLowerCap h hK hA he) B (positionedLowerCap_norm h hK hA he) hB) := by
  intro p
  let L := positionedLowerCap h hK hA he
  have hsz := h.hr
  have heq : a + (n - (s + a + 1)) + s + 1 = n := by omega
  have e : a + (n + m - (s + a + 1)) + 1 = a + (n - (s + a + 1)) + m + 1 := by omega
  refine ⟨e, ?_, ?_⟩
  · intro i
    let j := Fin.cast e i
    have hj : j.val = i.val := rfl
    have hi := i.isLt
    rw [positionedLowerCap_row]
    change spliceRow K B ⟨s + 1 + i.val, _⟩ = spliceRow L B j
    by_cases ht : i.val < a + (n - (s + a + 1)) + 1
    · rw [spliceRow_top K B _ (by change s + 1 + i.val < n + 1; omega),
        spliceRow_top L B j (by omega)]
      change _ = B.row 0 + (positionedLowerCap h hK hA he).row _
      rw [positionedLowerCap_row]; rfl
    · rw [spliceRow_bot K B _ (by change ¬ s + 1 + i.val < n + 1; omega),
        spliceRow_bot L B j (by omega)]
      exact congrArg B.row (Fin.ext (by
        change s + 1 + i.val - n = j.val - (a + (n - (s + a + 1)))
        omega))
  · intro i
    let j := Fin.cast e i
    have hj : j.val = i.val := rfl
    have hi := i.isLt
    rw [positionedLowerCap_col]
    change spliceCol K B ⟨s + i.val + (if i.val < a then 0 else 1), _⟩ = spliceCol L B j
    by_cases ht : i.val < a + (n - (s + a + 1))
    · have htop : s + i.val + (if i.val < a then 0 else 1) < n := by split <;> omega
      rw [spliceCol_top K B _ htop, spliceCol_top L B j (by omega)]
      change _ = B.row 0 + (positionedLowerCap h hK hA he).col _
      rw [positionedLowerCap_col]; rfl
    · have hna : ¬ i.val < a := by omega
      simp only [ite_eq_right hna]
      rw [spliceCol_bot K B _ (by change ¬ s + i.val + 1 < n; omega),
        spliceCol_bot L B j (by omega)]
      exact congrArg B.col (Fin.ext (by
        change s + i.val + 1 - n = j.val - (a + (n - (s + a + 1)))
        omega))

open SkewGluing (Lambda)
open SkewCornerDescent.Matrix (SelectedCoordinate)
open scoped Matrix

private noncomputable abbrev nativeCutMatrix {d : ℕ} (r c : Fin d → ℤ) : Matrix (Fin d) (Fin d) Lambda :=
  Matrix.of fun i j => complete (r i - c j)

/-- A native split uses the same consecutive embedding for rows and columns,
so neither side spends a permutation sign. -/
private noncomputable def nativeHallAt {d u v : ℕ} (hd : u + v = d)
    (r c : Fin d → ℤ) (r₁ c₁ : Fin u → ℤ) (r₂ c₂ : Fin v → ℤ)
    (hr₁ : ∀ i : Fin u, r ⟨i.val, by have := i.isLt; omega⟩ = r₁ i)
    (hc₁ : ∀ i : Fin u, c ⟨i.val, by have := i.isLt; omega⟩ = c₁ i)
    (hr₂ : ∀ i : Fin v, r ⟨u + i.val, by have := i.isLt; omega⟩ = r₂ i)
    (hc₂ : ∀ i : Fin v, c ⟨u + i.val, by have := i.isLt; omega⟩ = c₂ i)
    (hsep : ∀ (i : Fin v) (j : Fin u), r₂ i < c₁ j) :
    OrderedHallSplit 1 (nativeCutMatrix r c) (nativeCutMatrix r₁ c₁) (nativeCutMatrix r₂ c₂) := by
  let e : Fin u ⊕ Fin v ≃ Fin d := finSumFinEquiv.trans (finCongr hd)
  have h₁ (i : Fin u) : e (.inl i) = ⟨i.val, by have := i.isLt; omega⟩ := by
    apply Fin.ext
    simp [e]
  have h₂ (i : Fin v) : e (.inr i) = ⟨u + i.val, by have := i.isLt; omega⟩ := by
    apply Fin.ext
    simp [e]
  have H := OrderedHallSplit.of_beta_arrays 1 r c r₁ c₁ r₂ c₂ e e 0 0
    (fun i => by rw [h₁, hr₁, add_zero]) (fun i => by rw [h₁, hc₁, add_zero])
    (fun i => by rw [h₂, hr₂, add_zero]) (fun i => by rw [h₂, hc₂, add_zero])
    (fun i j => by simpa only [add_zero] using hsep i j) (by simp)
  change OrderedHallSplit 1 (Matrix.of fun i j => SkewJacobiNegative.complete (r i - c j))
    (Matrix.of fun i j => SkewJacobiNegative.complete (r₁ i - c₁ j))
    (Matrix.of fun i j => SkewJacobiNegative.complete (r₂ i - c₂ j))
  simpa only [SkewRibbonPeriod.hh_eq_complete] using H

private theorem cut_lt_of_native_slots {n t : ℕ} {D : BetaDiagram (n + 1)}
    (ht : CutAt D t) (r c : Fin (n + 1)) (hr : t < r.val) (hc : c.val < t) :
    D.row r < D.col c := by
  let i : Fin n := ⟨r.val - 1, by have := r.isLt; omega⟩
  let j : Fin n := ⟨c.val, by have := r.isLt; omega⟩
  have hi : i.succ = r := Fin.ext (by change r.val - 1 + 1 = r.val; omega)
  have hj : j.castSucc = c := Fin.ext rfl
  rw [← hi, ← hj]
  exact ht i j (by change t ≤ r.val - 1; omega) hc

private theorem native_skip_val {n : ℕ} (p : Fin (n + 1)) (x : Fin n) :
    (p.succAbove x).val = x.val + (if x.val < p.val then 0 else 1) := by
  by_cases hx : x.val < p.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ hx]
    change x.val = x.val + (if x.val < p.val then 0 else 1)
    rw [ite_eq_left hx, Nat.add_zero]
  · rw [Fin.succAbove_of_le_castSucc _ _ (by change p.val ≤ x.val; omega)]
    change x.val + 1 = x.val + (if x.val < p.val then 0 else 1)
    rw [ite_eq_right hx]

private theorem nativeCutMatrix_add {d : ℕ} (r c : Fin d → ℤ) (t : ℤ) :
    nativeCutMatrix (fun i => r i + t) (fun i => c i + t) = nativeCutMatrix r c := by
  apply Matrix.ext
  intro i j
  change complete (r i + t - (c j + t)) = complete (r i - c j)
  congr 1
  omega

set_option maxHeartbeats 1200000 in
/-- Condensation at the selected proper block, with the exterior Hall factors
removed. The remaining mixed minor deletes the first row and last column of
the positioned block from the full parent. The corner here is unsigned. -/
private theorem positioned_anchor_hall_identities {n s a : ℕ} {K : BetaDiagram (n + 1)}
    {A : BetaDiagram (a + 1)} {z : ℤ} (h : BlockRel K s a A z)
    (hK : IsNorm K) (hA : IsNorm A) (hKc : K.Connected)
    (hs : CutAt K s) (he : CutAt K (s + a + 1)) :
    let i : Fin (n + 1) := ⟨s + 1, by have := h.hr; omega⟩
    let j : Fin (n + 1) := ⟨s + a, by have := h.hr; omega⟩
    (K.schur * A.cornerPolynomial + A.schur * (K.matrix.submatrix i.succAbove j.succAbove).det =
      (positionedLowerCap h hK hA he).schur * (positionedUpperCap h hA hs).schur) ∧
    K.cornerPolynomial = (positionedUpperExterior h hs).cornerPolynomial *
      (A.schur * (positionedLowerExterior h hA he).cornerPolynomial) := by
  cases n with
  | zero => have := h.hr; omega
  | succ n =>
    intro ix jx
    have hsize := h.hr
    let l := n + 1 - (s + a + 1)
    have hl₀ : s + a + 1 ≤ n + 1 := hsize
    have hl : s + a + 1 + l = n + 1 := Nat.add_sub_of_le hl₀
    let i : Fin (n + 1) := ⟨s, by omega⟩
    let j : Fin (n + 1) := ⟨s + a, by omega⟩
    let V := positionedUpperExterior h hs
    let W := positionedLowerExterior h hA he
    let U := positionedUpperCap h hA hs
    let L := positionedLowerCap h hK hA he
    let vr (x : Fin s) := K.row ⟨x.val + 1, by have := x.isLt; omega⟩
    let vc (x : Fin s) := K.col ⟨x.val, by have := x.isLt; omega⟩
    let wr (x : Fin l) := K.row ⟨s + a + 1 + (x.val + 1), by have := x.isLt; omega⟩
    let wc (x : Fin l) := K.col ⟨s + a + 1 + x.val, by have := x.isLt; omega⟩
    let tr (x : Fin (a + 1 + l)) := K.row ⟨s + 1 + x.val, by have := x.isLt; omega⟩
    let tc (x : Fin (a + 1 + l)) := K.col ⟨s + x.val, by have := x.isLt; omega⟩
    let ir (x : Fin (a + l)) := K.row ⟨s + 1 + (x.val + 1), by have := x.isLt; omega⟩
    let ic (x : Fin (a + l)) :=
      K.col ⟨s + x.val + (if x.val < a then 0 else 1), by have := x.isLt; split <;> omega⟩
    let ur (x : Fin (s + a + 1)) := U.row x + z
    let uc (x : Fin (s + a + 1)) := U.col x + z
    have huR (x : Fin (s + a + 1)) :
        ur x = K.row ⟨x.val + (if x.val ≤ s then 0 else 1), by
          have := x.isLt; split <;> omega⟩ := by
      change (positionedUpperCap h hA hs).row x + z = _
      rw [positionedUpperCap_row, sub_add_cancel]
    have huC (x : Fin (s + a + 1)) :
        uc x = K.col ⟨x.val, by have := x.isLt; omega⟩ := by
      change (positionedUpperCap h hA hs).col x + z = _
      rw [positionedUpperCap_col, sub_add_cancel]
    have hVc : V.Connected := by
      unfold V positionedUpperExterior
      exact capOf_connected _ _ _ _ _ _ hKc
    have hVm : V.cornerBoard = nativeCutMatrix vr vc := by
      apply Matrix.ext
      intro x y
      have hy : V.col y.castSucc = vc y - (A.row 0 + z) := by
        change (if y.val < s then vc y - (A.row 0 + z) else 0) = _
        rw [ite_eq_left y.isLt]
      change complete (V.row x.succ - V.col y.castSucc) = complete (vr x - vc y)
      have hx : V.row x.succ = vr x - (A.row 0 + z) := rfl
      rw [hx, hy]
      congr 1
      omega
    have hWm : W.cornerBoard = nativeCutMatrix wr wc := by
      apply Matrix.ext
      intro x y
      change complete (lowerCutRow h x.succ - wc y) = complete (wr x - wc y)
      rw [lowerCutRow, ite_eq_right (Fin.succ_ne_zero x)]; rfl
    have hV : (nativeCutMatrix vr vc).det ≠ 0 := by
      rw [← hVm]
      exact V.cornerPolynomial_ne_zero hVc
    have hW : (nativeCutMatrix wr wc).det ≠ 0 := by
      rw [← hWm]
      exact W.cornerPolynomial_ne_zero (positionedLowerExterior_connected h hKc hA he)
    have hT := nativeHallAt (by omega : (a + 1) + l = a + 1 + l)
      tr tc (fun x : Fin (a + 1) => A.row x + z) (fun x => A.col x + z) wr wc
      (fun x => (h.row x).symm) (fun x => (h.col x).symm)
      (fun x => congrArg K.row (Fin.ext (by
        change s + 1 + (a + 1 + x.val) = s + a + 1 + (x.val + 1); omega)))
      (fun x => congrArg K.col (Fin.ext (by change s + (a + 1 + x.val) = s + a + 1 + x.val; omega)))
      (fun x y => by
        rw [h.col y]
        exact cut_lt_of_native_slots he _ _ (by change _ < s + a + 1 + (x.val + 1); omega)
          (by have := y.isLt; change s + y.val < _; omega))
    have hI := nativeHallAt (by rfl : a + l = a + l)
      ir ic (fun x : Fin a => A.row x.succ + z) (fun x => A.col x.castSucc + z) wr wc
      (fun x => (h.row x.succ).symm)
      (fun x => by
        rw [h.col x.castSucc]
        apply congrArg K.col
        apply Fin.ext
        change s + x.val + (if x.val < a then 0 else 1) = s + x.val
        rw [ite_eq_left x.isLt, Nat.add_zero])
      (fun x => congrArg K.row (Fin.ext (by
        change s + 1 + (a + x.val + 1) = s + a + 1 + (x.val + 1); omega)))
      (fun x => congrArg K.col (Fin.ext (by
        change s + (a + x.val) + (if a + x.val < a then 0 else 1) = s + a + 1 + x.val
        rw [ite_eq_right (by omega : ¬ a + x.val < a)]
        omega)))
      (fun x y => by
        rw [h.col y.castSucc]
        exact cut_lt_of_native_slots he _ _ (by change _ < s + a + 1 + (x.val + 1); omega)
          (by have := y.isLt; change s + y.val < _; omega))
    have hA' := nativeHallAt (by omega : s + (a + 1 + l) = n + 1)
      (fun x : Fin (n + 1) => K.row x.succ) (fun x => K.col x.castSucc) vr vc tr tc
      (fun _ => rfl) (fun _ => rfl)
      (fun x => congrArg K.row (Fin.ext (by
        change s + x.val + 1 = s + 1 + x.val; omega)))
      (fun _ => rfl)
      (fun x y => cut_lt_of_native_slots hs _ _
        (by change s < s + 1 + x.val; omega) (by exact y.isLt))
    have hK' := nativeHallAt (by omega : s + (a + l) = n)
      (fun x : Fin n => K.row (i.succAbove x).succ)
      (fun x => K.col (j.succAbove x).castSucc) vr vc ir ic
      (fun x => congrArg K.row (Fin.ext (by
        simp only [Fin.val_succ, native_skip_val]
        change x.val + (if x.val < s then 0 else 1) + 1 = x.val + 1
        rw [ite_eq_left x.isLt, Nat.add_zero])))
      (fun x => congrArg K.col (Fin.ext (by
        simp only [Fin.val_castSucc, native_skip_val]
        change x.val + (if x.val < s + a then 0 else 1) = x.val
        rw [ite_eq_left (by have := x.isLt; omega : x.val < s + a), Nat.add_zero])))
      (fun x => congrArg K.row (Fin.ext (by
        simp only [Fin.val_succ, native_skip_val]
        change s + x.val + (if s + x.val < s then 0 else 1) + 1 =
          s + 1 + (x.val + 1)
        rw [ite_eq_right (by omega : ¬ s + x.val < s)]
        omega)))
      (fun x => congrArg K.col (Fin.ext (by
        simp only [Fin.val_castSucc, native_skip_val]
        change s + x.val + (if s + x.val < s + a then 0 else 1) =
          s + x.val + (if x.val < a then 0 else 1)
        split_ifs <;> omega)))
      (fun x y => cut_lt_of_native_slots hs _ _
        (by change s < s + 1 + (x.val + 1); omega) (by exact y.isLt))
    have hP := nativeHallAt (by omega : s + (a + l + 1) = n + 1)
      (fun x : Fin (n + 1) => K.row x.succ)
      (fun x => K.col (j.castSucc.succAbove x)) vr vc L.row L.col
      (fun _ => rfl)
      (fun x => congrArg K.col (Fin.ext (by
        simp only [native_skip_val, Fin.val_castSucc]
        change x.val + (if x.val < s + a then 0 else 1) = x.val
        rw [ite_eq_left (by have := x.isLt; omega : x.val < s + a), Nat.add_zero])))
      (fun x => by
        change _ = (positionedLowerCap h hK hA he).row x
        rw [positionedLowerCap_row]
        exact congrArg K.row (Fin.ext (by change s + x.val + 1 = s + 1 + x.val; omega)))
      (fun x => by
        change _ = (positionedLowerCap h hK hA he).col x
        rw [positionedLowerCap_col]
        apply congrArg K.col
        apply Fin.ext
        simp only [native_skip_val, Fin.val_castSucc]
        change s + x.val + (if s + x.val < s + a then 0 else 1) =
          s + x.val + (if x.val < a then 0 else 1)
        split_ifs <;> omega)
      (fun x y => by
        change (positionedLowerCap h hK hA he).row x < _
        rw [positionedLowerCap_row]
        exact cut_lt_of_native_slots hs _ _ (by change s < s + 1 + x.val; omega)
          (by exact y.isLt))
    have hQ := nativeHallAt (by omega : (s + a + 1) + l = n + 1)
      (fun x : Fin (n + 1) => K.row (i.succ.succAbove x))
      (fun x => K.col x.castSucc) ur uc wr wc
      (fun x => by
        rw [huR]
        apply congrArg K.row
        apply Fin.ext
        simp only [native_skip_val, Fin.val_succ]
        change x.val + (if x.val < s + 1 then 0 else 1) =
          x.val + (if x.val ≤ s then 0 else 1)
        split_ifs <;> omega)
      (fun x => (huC x).symm)
      (fun x => congrArg K.row (Fin.ext (by
        simp only [native_skip_val, Fin.val_succ]
        change s + a + 1 + x.val + (if s + a + 1 + x.val < s + 1 then 0 else 1) =
          s + a + 1 + (x.val + 1)
        rw [ite_eq_right (by omega : ¬ s + a + 1 + x.val < s + 1)]
        omega)))
      (fun _ => rfl)
      (fun x y => by
        rw [huC]
        exact cut_lt_of_native_slots he _ _ (by change _ < s + a + 1 + (x.val + 1); omega)
          (by exact y.isLt))
    rw [nativeCutMatrix_add] at hT hI hQ
    refine ⟨?_, ?_⟩
    · exact positioned_anchor_condensation_of_hall K.matrix i j
        (nativeCutMatrix wr wc) A.matrix (nativeCutMatrix vr vc) A.cornerBoard
        L.matrix U.matrix (nativeCutMatrix tr tc) (nativeCutMatrix ir ic)
        hT hI hA' hK' hP hQ hW hV
    · have htd := hT.determinant
      have had := hA'.determinant
      simp only [Units.val_one, one_mul] at htd had
      change (nativeCutMatrix (fun x : Fin (n + 1) => K.row x.succ)
        (fun x => K.col x.castSucc)).det = _
      rw [had, htd, ← hVm, ← hWm]
      rfl

/-- The exact three-minor identity at a positioned block, before residue. -/
theorem positioned_anchor_condensation {n s a : ℕ} {K : BetaDiagram (n + 1)}
    {A : BetaDiagram (a + 1)} {z : ℤ} (h : BlockRel K s a A z)
    (hK : IsNorm K) (hA : IsNorm A) (hKc : K.Connected)
    (hs : CutAt K s) (he : CutAt K (s + a + 1)) :
    let i : Fin (n + 1) := ⟨s + 1, by have := h.hr; omega⟩
    let j : Fin (n + 1) := ⟨s + a, by have := h.hr; omega⟩
    K.schur * A.cornerPolynomial + A.schur * (K.matrix.submatrix i.succAbove j.succAbove).det =
      (positionedLowerCap h hK hA he).schur * (positionedUpperCap h hA hs).schur :=
  (positioned_anchor_hall_identities h hK hA hKc hs he).1

/-- The complete proper determinant factors into the two native exterior
determinants and the selected block's whole. No unit blocks are discarded. -/
theorem positioned_anchor_corner_factor {n s a : ℕ} {K : BetaDiagram (n + 1)}
    {A : BetaDiagram (a + 1)} {z : ℤ} (h : BlockRel K s a A z)
    (hK : IsNorm K) (hA : IsNorm A) (hKc : K.Connected)
    (hs : CutAt K s) (he : CutAt K (s + a + 1)) :
    K.cornerPolynomial = (positionedUpperExterior h hs).cornerPolynomial *
      (A.schur * (positionedLowerExterior h hA he).cornerPolynomial) :=
  (positioned_anchor_hall_identities h hK hA hKc hs he).2

/-- The lower cap uses the exact signed splice product in the native order. -/
theorem positioned_lower_cap_corner_factor {n s a : ℕ} {K : BetaDiagram (n + 1)}
    {A : BetaDiagram (a + 1)} {z : ℤ} (h : BlockRel K s a A z)
    (hK : IsNorm K) (hA : IsNorm A) (he : CutAt K (s + a + 1)) :
    (positionedLowerCap h hK hA he).cornerCoefficient =
      A.cornerCoefficient * (positionedLowerExterior h hA he).cornerCoefficient :=
  cornerCoefficient_splice A _ hA (positionedLowerExterior_norm h hK hA he)

/-- Modulo the actual whole of the selected proper block, the two genuine
one-sided caps give the factorization of the parent's whole times the block's
unsigned corner. No exterior determinant is divided out in the residue field. -/
theorem positioned_anchor_residue_factor {Y : SkewGluing.Diagram}
    {hY : SkewGluing.IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    {n s a : ℕ} {K : BetaDiagram (n + 1)} {A : BetaDiagram (a + 1)} {z : ℤ}
    (h : BlockRel K s a A z) (hK : IsNorm K) (hA : IsNorm A) (hKc : K.Connected)
    (hs : CutAt K s) (he : CutAt K (s + a + 1))
    (hown : A.schur = CornerGluing.cellSchur Y hY.1) :
    c.residueMap K.schur * c.residueMap A.cornerPolynomial =
      c.residueMap (positionedUpperCap h hA hs).schur *
        c.residueMap (positionedLowerCap h hK hA he).schur := by
  have hzero : c.residueMap A.schur = 0 := by
    apply (c.residueMap_eq_zero_iff _).2
    rw [hown]
  have hc := congrArg c.residueMap (positioned_anchor_condensation h hK hA hKc hs he)
  simp only [map_add, map_mul, hzero, zero_mul, add_zero] at hc
  rw [mul_comm (c.residueMap (positionedUpperCap h hA hs).schur)]
  exact hc

/-- The upper factor is fixed when a head is appended, while the lower factor
is the whole of the native lower cap followed by that head. -/
theorem positioned_anchor_residue_factor_splice {Y : SkewGluing.Diagram}
    {hY : SkewGluing.IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    {n m s a : ℕ} {K : BetaDiagram (n + 1)} {B : BetaDiagram (m + 1)}
    {A : BetaDiagram (a + 1)} {z : ℤ} (h : BlockRel K s a A z)
    (hK : IsNorm K) (hB : IsNorm B) (hA : IsNorm A) (hKc : K.Connected) (hBc : B.Connected)
    (hs : CutAt K s) (he : CutAt K (s + a + 1))
    (hown : A.schur = CornerGluing.cellSchur Y hY.1) :
    let L := positionedLowerCap h hK hA he
    c.residueMap (splice K B hK hB).schur * c.residueMap A.cornerPolynomial =
      c.residueMap (positionedUpperCap h hA hs).schur *
        c.residueMap (splice L B (positionedLowerCap_norm h hK hA he) hB).schur := by
  intro L
  let p := splice_retains_upper_block hK hB h hs he
  have hr := positioned_anchor_residue_factor c p.1 (splice_norm K B hK hB) hA
    (splice_connected K B hK hB hKc hBc) p.2.1 p.2.2 hown
  have hu : positionedUpperCap p.1 hA p.2.1 = positionedUpperCap h hA hs :=
    positioned_upper_cap_splice hK hB hA h hs he
  have hl : (positionedLowerCap p.1 (splice_norm K B hK hB) hA p.2.2).schur =
      (splice L B (positionedLowerCap_norm h hK hA he) hB).schur :=
    (positioned_lower_cap_splice hK hB hA h hs he).schur_eq
  rwa [hu, hl] at hr

/-- The span of the native lower cap is the anchor span plus the
absolute content of its last column. -/
theorem positioned_lower_cap_largestLabel {n s a : ℕ} {K : BetaDiagram (n + 1)}
    {A : BetaDiagram (a + 1)} {z : ℤ} (h : BlockRel K s a A z)
    (hK : IsNorm K) (hA : IsNorm A) (he : CutAt K (s + a + 1)) :
    (positionedLowerCap h hK hA he).largestLabel = A.largestLabel + z := by
  have hrow := positionedLowerCap_row h hK hA he 0
  change (positionedLowerCap h hK hA he).row 0 = K.row ⟨s + 1, _⟩ at hrow
  have ha : A.row 0 + z = K.row ⟨s + 1, by have := h.hr; omega⟩ := h.row 0
  simp only [BetaDiagram.largestLabel, positionedLowerCap_norm h hK hA he, hA, sub_zero]
  exact hrow.trans ha.symm

/-- The upper cap has the parent's first row and the selected block's last
column before normalization. -/
theorem positioned_upper_cap_largestLabel {n s a : ℕ} {K : BetaDiagram (n + 1)}
    {A : BetaDiagram (a + 1)} {z : ℤ} (h : BlockRel K s a A z)
    (hA : IsNorm A) (hs : CutAt K s) :
    (positionedUpperCap h hA hs).largestLabel = K.row 0 - z := by
  have hr' : (positionedUpperCap h hA hs).row 0 = K.row 0 - z := by
    refine (positionedUpperCap_row h hA hs 0).trans ?_
    apply congrArg (fun x : ℤ => x - z)
    apply congrArg K.row
    apply Fin.ext
    simp only [Fin.val_zero, Nat.zero_le, ite_true, Nat.zero_add]
  change (positionedUpperCap h hA hs).row 0 - (positionedUpperCap h hA hs).col (Fin.last _) = _
  have hn := splice_norm (positionedUpperExterior h hs) A (positionedUpperExterior_norm h hs) hA
  change IsNorm (positionedUpperCap h hA hs) at hn
  rw [hn, sub_zero, hr']

end SkewAreaInduction
