/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsSameIndex
import SkewRestorationBash.NativePower

/-!
# The paired Riccati equation at the raw `h_0`

The derivative identity of a normalized inverse in a positive raw `h_a` has the shift-defect form
`Q T_a Q + [Q, M_{Q e_a}]`.  The shift defect makes sense at `a = 0`, and the weighted sum of the
shift defects over all raws, with the fixed unit at `h_0`, is `Q 𝐡 𝐡 Q = -Q`.  Applied to the
four reads of the original pair sum, the positive-raw equations then give the equation at zero.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The pair-sum identity at the raw zero.**  Four actual caps whose normalized inverses satisfy
`Q₁ + Q₂ = Q₃ + Q₄` have equal shift defects at zero. -/
theorem four_read_defect_zero {n : ℕ} (hn : 0 < n) (Q₁ Q₂ Q₃ Q₄ : PhysicalCoframeCap n)
    (hsum : Q₁.normalized + Q₂.normalized = Q₃.normalized + Q₄.normalized) :
    physicalShiftDefect (0 : Fin (n + 1)) Q₁.normalized +
        physicalShiftDefect (0 : Fin (n + 1)) Q₂.normalized =
      physicalShiftDefect (0 : Fin (n + 1)) Q₃.normalized +
        physicalShiftDefect (0 : Fin (n + 1)) Q₄.normalized := by
  classical
  let t1 : Fin (n + 1) := ⟨1, by omega⟩
  have ht1 : t1 ≠ 0 := fun h => by have := congrArg Fin.val h; simp [t1] at this
  have st : ∀ Q : PhysicalCoframeCap n,
      Q.normalized * physicalRawMatrix (n + 1) * Q.normalized = -Q.normalized ∧
        Q.normalized *ᵥ physicalRawColumn n = 0 := fun Q =>
    ⟨(physical_cap_identities Q t1 ht1).2.1, (physical_cap_identities Q t1 ht1).2.2⟩
  have hS : ∀ Q : PhysicalCoframeCap n,
      ∑ t : Fin (n + 1), physicalRawColumn n t • physicalShiftDefect t Q.normalized =
        -Q.normalized := fun Q => by
    rw [sum_raw_shift_defect _ (st Q).2]; exact (st Q).1
  have hder : ∀ t : Fin (n + 1), t ≠ 0 →
      physicalShiftDefect t Q₁.normalized + physicalShiftDefect t Q₂.normalized =
        physicalShiftDefect t Q₃.normalized + physicalShiftDefect t Q₄.normalized := by
    intro t ht
    have h := congrArg (matrixDerivativeAdd (n := n) t.val) hsum
    simp only [map_add, matrix_derivative_add_apply] at h
    rw [(physical_cap_identities Q₁ t ht).1, (physical_cap_identities Q₂ t ht).1,
      (physical_cap_identities Q₃ t ht).1, (physical_cap_identities Q₄ t ht).1] at h
    exact h
  let E : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) CohField := fun t =>
    physicalShiftDefect t Q₁.normalized + physicalShiftDefect t Q₂.normalized -
      (physicalShiftDefect t Q₃.normalized + physicalShiftDefect t Q₄.normalized)
  have hE : ∑ t : Fin (n + 1), physicalRawColumn n t • E t = 0 := by
    simp only [E, smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hS]
    have hs' : Q₁.normalized + Q₂.normalized - (Q₃.normalized + Q₄.normalized) = 0 :=
      sub_eq_zero.mpr hsum
    have e : -Q₁.normalized + -Q₂.normalized - (-Q₃.normalized + -Q₄.normalized) =
        -(Q₁.normalized + Q₂.normalized - (Q₃.normalized + Q₄.normalized)) := by abel
    rw [e, hs', neg_zero]
  have h0 : ∑ t : Fin (n + 1), physicalRawColumn n t • E t = E 0 := by
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · have : physicalRawColumn n 0 = 1 := by simp [physicalRawColumn, physicalLetters]
      rw [this, one_smul]
    · intro t _ ht
      have : E t = 0 := by simp only [E]; rw [hder t ht, sub_self]
      rw [this, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h0] at hE
  exact sub_eq_zero.mp hE

/-- The shift defect at zero of a read's normalized inverse, on the window of the grid `g`. -/
theorem read_entry_same_index_zero {D : Diagram} {n p w g : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hs : 0 * p + 0 + (w + 1) ≤ n + 1) (hg : g * p + 0 + (w + 1) ≤ n + 1)
    (hcut : ∀ c ∈ ({g * p, g * p + 0 + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore D c)
    (k l : Fin (w + 1)) :
    physicalShiftDefect (0 : Fin (n + 1))
        (wholePhysicalCoframeCap (cellProfile D).2 hT).normalized
        (strideWindow hg k) (strideWindow hg l) =
      (headWin hT p w g * ordinaryStrideShift CohField (w + 1) 0 * headWin hT p w g +
        (headWin hT p w g * connMat (fun j => headWin hT p w 0 j 0) -
          connMat (fun j => headWin hT p w 0 j 0) * headWin hT p w g)) k l := by
  have hmo : g * p + 0 = 0 * p + 0 + (g * p + 0) := by simp
  have hQ : CutLower ({0 * p + 0, g * p + 0, g * p + 0 + w + 1} : Finset ℕ)
      (wholePhysicalCoframeCap (cellProfile D).2 hT).normalized := by
    have h1 := whole_cap_cutLower hT (Cs := {g * p, g * p + 0 + w + 1}) hcut
    have h2 := cutLower_insert_zero (c := 0 * p + 0) (by simp) h1
    simpa using h2
  have h := entry_derivative_window (Q := (wholePhysicalCoframeCap (cellProfile D).2 hT).normalized)
    hmo hs hg hg hQ (0 : Fin (w + 1)) k l
  have hsw : strideWindow hs (0 : Fin (w + 1)) = (0 : Fin (n + 1)) :=
    Fin.ext (by show 0 * p + 0 + 0 = 0; simp)
  rw [hsw] at h
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · unfold headWin
    rw [cellsWin_pos hT hs, cellsWin_pos hT hg]
    rfl

/-- **The paired Riccati equation at the raw `h_0`** (`a18local:paired-riccati`, `a = 0`).  The
identity is the same as for positive `a`, with the shift `T_0` and the column `\bar D_0 e_0`; it is
obtained from the equations at positive raws and the fixed unit at `h_0`, not by an observation at
`h_0`. -/
theorem cells_same_index_zero {F H : Diagram} {n p w g : ℕ} (hn : 0 < n)
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hs : 0 * p + 0 + (w + 1) ≤ n + 1) (hg : g * p + 0 + (w + 1) ≤ n + 1)
    (cH : ∀ c ∈ ({g * p, g * p + 0 + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore H c)
    (cHr : ∀ c ∈ ({g * p, g * p + 0 + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore (rotate H) c)
    (cF : ∀ c ∈ ({g * p, g * p + 0 + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore F c)
    (cFr : ∀ c ∈ ({g * p, g * p + 0 + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore (rotate F) c)
    (hL0 : headWin hHT p w 0 = headWin hFT p w 0)
    (hR0 : headWin hHrT p w 0 = headWin hFrT p w 0) :
    let T := ordinaryStrideShift CohField (w + 1) 0
    let X := headWin hHT p w g - headWin hFT p w g
    let Db := headWin hFT p w g - headWin hFrT p w g
    Db * T * X + X * T * Db + (2 : ℕ) • (X * T * X) +
      (X * connMat (fun j => (headWin hFT p w 0 - headWin hFrT p w 0) j 0) -
        connMat (fun j => (headWin hFT p w 0 - headWin hFrT p w 0) j 0) * X) = 0 := by
  intro T X Db
  have hsum := original_four_read_normalized_sum hF hH hwhole hFT hFrT hHT hHrT
  have hd := four_read_defect_zero hn _ _ _ _ hsum
  have hpair : headWin hHT p w g + headWin hHrT p w g = headWin hFT p w g + headWin hFrT p w g :=
    cells_head_pair_sum hF hH hwhole hFT hFrT hHT hHrT hg
  have hmat : (headWin hHT p w g * T * headWin hHT p w g +
      (headWin hHT p w g * connMat (fun j => headWin hHT p w 0 j 0) -
        connMat (fun j => headWin hHT p w 0 j 0) * headWin hHT p w g)) +
      (headWin hHrT p w g * T * headWin hHrT p w g +
      (headWin hHrT p w g * connMat (fun j => headWin hHrT p w 0 j 0) -
        connMat (fun j => headWin hHrT p w 0 j 0) * headWin hHrT p w g)) =
    (headWin hFT p w g * T * headWin hFT p w g +
      (headWin hFT p w g * connMat (fun j => headWin hFT p w 0 j 0) -
        connMat (fun j => headWin hFT p w 0 j 0) * headWin hFT p w g)) +
      (headWin hFrT p w g * T * headWin hFrT p w g +
      (headWin hFrT p w g * connMat (fun j => headWin hFrT p w 0 j 0) -
        connMat (fun j => headWin hFrT p w 0 j 0) * headWin hFrT p w g)) := by
    ext k l
    have h2 := congrArg (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField =>
      A (strideWindow hg k) (strideWindow hg l)) hd
    simp only [Matrix.add_apply] at h2
    rw [read_entry_same_index_zero hHT hs hg cH k l, read_entry_same_index_zero hHrT hs hg cHr k l,
      read_entry_same_index_zero hFT hs hg cF k l, read_entry_same_index_zero hFrT hs hg cFr k l]
      at h2
    simpa only [Matrix.add_apply] using h2
  rw [hL0, hR0] at hmat
  have hR : headWin hHrT p w g = headWin hFrT p w g - X := by
    have : headWin hHrT p w g = headWin hFT p w g + headWin hFrT p w g - headWin hHT p w g :=
      eq_sub_of_add_eq' hpair
    rw [this]
    simp only [X]
    abel
  have hLH : headWin hHT p w g = headWin hFT p w g + X := by simp only [X]; abel
  rw [hR, hLH] at hmat
  have hc : ∀ M N : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField,
      connMat (fun j => (M - N) j 0) = connMat (fun j => M j 0) - connMat (fun j => N j 0) :=
    fun M N => connMat_sub (fun j => M j 0) (fun j => N j 0)
  rw [hc]
  exact paired_riccati_algebra T _ _ X _ _ hmat

theorem matrix_two_torsion_free {d : ℕ} (M : Matrix (Fin d) (Fin d) CohField) (h : 2 • M = 0) :
    M = 0 := by
  ext i j
  have := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply, Matrix.zero_apply, two_nsmul] at this
  simpa using add_self_eq_zero.mp this

/-- **The paired Riccati equation at one grid, for every column `a`** (`a18local:paired-riccati`):
`a = 0` is the homogeneous extension of the equations at positive raws. -/
theorem cells_same_index_all {F H : Diagram} {n p w g : ℕ} (hn : 0 < n)
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (a : Fin (w + 1))
    (hs : 0 * p + 0 + (w + 1) ≤ n + 1) (hg : g * p + 0 + (w + 1) ≤ n + 1)
    (cH : ∀ c ∈ ({g * p, g * p + 0 + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore H c)
    (cHr : ∀ c ∈ ({g * p, g * p + 0 + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore (rotate H) c)
    (cF : ∀ c ∈ ({g * p, g * p + 0 + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore F c)
    (cFr : ∀ c ∈ ({g * p, g * p + 0 + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore (rotate F) c)
    (hL0 : headWin hHT p w 0 = headWin hFT p w 0)
    (hR0 : headWin hHrT p w 0 = headWin hFrT p w 0) :
    let T := ordinaryStrideShift CohField (w + 1) a.val
    let X := headWin hHT p w g - headWin hFT p w g
    let Db := headWin hFT p w g - headWin hFrT p w g
    Db * T * X + X * T * Db + (2 : ℕ) • (X * T * X) +
      (X * connMat (fun j => (headWin hFT p w 0 - headWin hFrT p w 0) j a) -
        connMat (fun j => (headWin hFT p w 0 - headWin hFrT p w 0) j a) * X) = 0 := by
  by_cases ha : 0 < a.val
  · exact cells_same_index hF hH hwhole hFT hFrT hHT hHrT a ha hs hg cH cHr cF cFr hL0 hR0
  · have h0 : a = 0 := Fin.ext (by have := a.isLt; simp only [Fin.val_zero]; omega)
    subst h0
    simpa using cells_same_index_zero hn hF hH hwhole hFT hFrT hHT hHrT hs hg cH cHr cF cFr hL0 hR0

/-- **The reference index is free** (`a18local:paired-riccati`).  If the connection column
`\bar D_s e_a` of a native reference pair at the grid `s` differs from that of the grid `0` by a
scalar multiple of the identity, the commutator term, hence the equation, is unchanged. -/
theorem cells_same_index_ref {F H : Diagram} {n p w g s : ℕ} (hn : 0 < n)
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (a : Fin (w + 1))
    (hs : 0 * p + 0 + (w + 1) ≤ n + 1) (hg : g * p + 0 + (w + 1) ≤ n + 1)
    (cH : ∀ c ∈ ({g * p, g * p + 0 + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore H c)
    (cHr : ∀ c ∈ ({g * p, g * p + 0 + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore (rotate H) c)
    (cF : ∀ c ∈ ({g * p, g * p + 0 + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore F c)
    (cFr : ∀ c ∈ ({g * p, g * p + 0 + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore (rotate F) c)
    (hL0 : headWin hHT p w 0 = headWin hFT p w 0)
    (hR0 : headWin hHrT p w 0 = headWin hFrT p w 0)
    (c : CohField)
    (hnat : connMat (fun j => (headWin hFT p w s - headWin hFrT p w s) j a) =
      connMat (fun j => (headWin hFT p w 0 - headWin hFrT p w 0) j a) + c • (1 : Matrix _ _ CohField)) :
    let T := ordinaryStrideShift CohField (w + 1) a.val
    let X := headWin hHT p w g - headWin hFT p w g
    let Db := headWin hFT p w g - headWin hFrT p w g
    Db * T * X + X * T * Db + (2 : ℕ) • (X * T * X) +
      (X * connMat (fun j => (headWin hFT p w s - headWin hFrT p w s) j a) -
        connMat (fun j => (headWin hFT p w s - headWin hFrT p w s) j a) * X) = 0 := by
  intro T X Db
  have h := cells_same_index_all hn hF hH hwhole hFT hFrT hHT hHrT a hs hg cH cHr cF cFr hL0 hR0
  rw [hnat]
  have e : X * (connMat (fun j => (headWin hFT p w 0 - headWin hFrT p w 0) j a) +
        c • (1 : Matrix _ _ CohField)) -
      (connMat (fun j => (headWin hFT p w 0 - headWin hFrT p w 0) j a) +
        c • (1 : Matrix _ _ CohField)) * X =
      X * connMat (fun j => (headWin hFT p w 0 - headWin hFrT p w 0) j a) -
        connMat (fun j => (headWin hFT p w 0 - headWin hFrT p w 0) j a) * X := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul]
    abel
  rw [e]
  exact h

/-- A coefficient column supported at the first coordinate multiplies as a scalar identity. -/
theorem connMat_single_zero {w : ℕ} (v : Fin (w + 1) → CohField) (hv : ∀ j, j ≠ 0 → v j = 0) :
    connMat v = v 0 • (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) := by
  ext i j
  simp only [connMat, Shields.toeplitzLower_apply, columnCoefficients, Matrix.smul_apply,
    Matrix.one_apply]
  by_cases hji : j.val ≤ i.val
  · have hd : i.val - j.val < w + 1 := lt_of_le_of_lt (Nat.sub_le _ _) i.isLt
    rw [if_pos hji, dif_pos hd]
    by_cases hij : i = j
    · subst hij
      simp
    · have hne : (⟨i.val - j.val, hd⟩ : Fin (w + 1)) ≠ 0 := by
        intro h
        apply hij
        apply Fin.ext
        have := congrArg Fin.val h
        simp at this
        omega
      simp [hv _ hne, hij]
  · rw [if_neg hji]
    have : i ≠ j := fun h => hji (h ▸ le_refl _)
    simp [this]

/-- **The native contact identity at the grid `s`**, in matrix form: the normalized windows of the
two source reads at the grid `s` differ from those at the grid `0` only in the first row (the local
native contact identity `Q_s - Q_0 = δ e_0 ρ`). -/
def NativeContactAt {F : Diagram} {n : ℕ}
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (p w s : ℕ) : Prop :=
  (∀ i j : Fin (w + 1), i ≠ 0 → headWin hFT p w s i j = headWin hFT p w 0 i j) ∧
    ∀ i j : Fin (w + 1), i ≠ 0 → headWin hFrT p w s i j = headWin hFrT p w 0 i j

/-- A native reference pair changes the connection column only by a multiple of `e_0`, so the
multiplication matrix changes by a scalar identity. -/
theorem native_contact_scalar {F : Diagram} {n : ℕ}
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {p w s : ℕ}
    (hnc : NativeContactAt hFT hFrT p w s) (a : Fin (w + 1)) :
    ∃ c : CohField, connMat (fun j => (headWin hFT p w s - headWin hFrT p w s) j a) =
      connMat (fun j => (headWin hFT p w 0 - headWin hFrT p w 0) j a) +
        c • (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) := by
  let v : Fin (w + 1) → CohField := fun j =>
    (headWin hFT p w s - headWin hFrT p w s) j a - (headWin hFT p w 0 - headWin hFrT p w 0) j a
  have hv : ∀ j, j ≠ 0 → v j = 0 := by
    intro j hj
    simp only [v, Matrix.sub_apply]
    rw [hnc.1 j a hj, hnc.2 j a hj]
    ring
  refine ⟨v 0, ?_⟩
  rw [← connMat_single_zero v hv, ← connMat_add]
  congr 1
  funext j
  simp only [v, Pi.add_apply]
  ring

/-- **`a18local:paired-riccati` at a native reference pair.**  For every column `a` and every
grid `s` at which the source reads satisfy the native contact identity, the equation holds with
`M_{\bar D_se_a}` in the multiplication term. -/
theorem cells_same_index_native {F H : Diagram} {n p w g s : ℕ} (hn : 0 < n)
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (a : Fin (w + 1))
    (hs : 0 * p + 0 + (w + 1) ≤ n + 1) (hg : g * p + 0 + (w + 1) ≤ n + 1)
    (cH : ∀ c ∈ ({g * p, g * p + 0 + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore H c)
    (cHr : ∀ c ∈ ({g * p, g * p + 0 + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore (rotate H) c)
    (cF : ∀ c ∈ ({g * p, g * p + 0 + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore F c)
    (cFr : ∀ c ∈ ({g * p, g * p + 0 + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore (rotate F) c)
    (hL0 : headWin hHT p w 0 = headWin hFT p w 0)
    (hR0 : headWin hHrT p w 0 = headWin hFrT p w 0)
    (hnc : NativeContactAt hFT hFrT p w s) :
    let T := ordinaryStrideShift CohField (w + 1) a.val
    let X := headWin hHT p w g - headWin hFT p w g
    let Db := headWin hFT p w g - headWin hFrT p w g
    Db * T * X + X * T * Db + (2 : ℕ) • (X * T * X) +
      (X * connMat (fun j => (headWin hFT p w s - headWin hFrT p w s) j a) -
        connMat (fun j => (headWin hFT p w s - headWin hFrT p w s) j a) * X) = 0 := by
  obtain ⟨c, hc⟩ := native_contact_scalar hFT hFrT hnc a
  exact cells_same_index_ref hn hF hH hwhole hFT hFrT hHT hHrT a hs hg cH cHr cF cFr hL0 hR0 c hc

end SkewRestorationBash
