/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SameChildMatrix
import SkewRestorationBash.SameChildGauge
import SkewRestorationBash.ResidueNormalizedAction

/-!
# The reference action on a leading window of complete periods

A profile whose inverse has a physical cut at `K` restricts to the leading window `[0, K)`: the
retained rows and columns below `K`, the leading block of the inverse, and the leading block of the
gauge are the data of a profile in the ambient window `Fin K`.  The coframe quotient of two such
profiles holds only below `K` (a number of complete periods), and the action of the normalized
inverses on the spectator `δ(raw)` is then compared on the leading window.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCornerDescent.Matrix

section Restrict

variable {n K : ℕ} {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]

/-- The rows of a profile below `K`, as rows in the window `Fin K`. -/
def restrictRows (rows : I ↪ Fin (n + 1)) (K : ℕ) : {i : I // (rows i).val < K} ↪ Fin K where
  toFun i := ⟨(rows i.1).val, i.2⟩
  inj' a b h := Subtype.ext (rows.injective (Fin.ext (by
    have := congrArg Fin.val h
    simpa using this)))

/-- The columns of a profile below `K`, as columns in the window `Fin K`. -/
def restrictCols (cols : C ↪ Fin (n + 1)) (K : ℕ) : {j : C // (cols j).val < K} ↪ Fin K where
  toFun j := ⟨(cols j.1).val, j.2⟩
  inj' a b h := Subtype.ext (cols.injective (Fin.ext (by
    have := congrArg Fin.val h
    simpa using this)))

variable {F : Type*} [Field F]

/-- The leading block of the inverse of a profile at the cut `K`. -/
def restrictB (rows : I ↪ Fin (n + 1)) (cols : C ↪ Fin (n + 1)) (K : ℕ) (B : Matrix C I F) :
    Matrix {j : C // (cols j).val < K} {i : I // (rows i).val < K} F :=
  B.submatrix Subtype.val Subtype.val

theorem restrict_AB (raw : ℕ → F) (rows : I ↪ Fin (n + 1)) (cols : C ↪ Fin (n + 1))
    (B : Matrix C I F)
    (hAB : (Shields.toeplitzLower raw (n + 1)).submatrix rows cols * B = 1) :
    (Shields.toeplitzLower raw K).submatrix (restrictRows rows K) (restrictCols cols K) *
      restrictB rows cols K B = 1 := by
  ext i i₂
  have h := congrFun (congrFun hAB i.1) i₂.1
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Shields.toeplitzLower_apply,
    Matrix.one_apply] at h
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Shields.toeplitzLower_apply,
    Matrix.one_apply, restrictRows, restrictCols, restrictB, Function.Embedding.coeFn_mk]
  have hzero : ∀ j : C, ¬ (cols j).val < K →
      (if (cols j).val ≤ (rows i.1).val then raw ((rows i.1).val - (cols j).val) else 0) *
        B j i₂.1 = 0 := by
    intro j hj
    have : ¬ (cols j).val ≤ (rows i.1).val := by
      have := i.2
      omega
    simp [this]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j : C => (cols j).val < K)] at h
  rw [Finset.sum_eq_zero (s := (Finset.univ : Finset {j : C // ¬ (cols j).val < K}))
    (fun j _ => hzero j.1 j.2), add_zero] at h
  convert h using 1
  by_cases hii : i = i₂
  · subst hii; simp
  · have : i.1 ≠ i₂.1 := fun hh => hii (Subtype.ext hh)
    simp [hii, this]

theorem restrict_BA (raw : ℕ → F) (rows : I ↪ Fin (n + 1)) (cols : C ↪ Fin (n + 1))
    (B : Matrix C I F)
    (hBA : B * (Shields.toeplitzLower raw (n + 1)).submatrix rows cols = 1)
    (hN : HasPhysicalInverseCut (embeddedNegativeInverse rows cols B) K) :
    restrictB rows cols K B *
      (Shields.toeplitzLower raw K).submatrix (restrictRows rows K) (restrictCols cols K) = 1 := by
  ext j j₂
  have h := congrFun (congrFun hBA j.1) j₂.1
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Shields.toeplitzLower_apply,
    Matrix.one_apply] at h
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Shields.toeplitzLower_apply,
    Matrix.one_apply, restrictRows, restrictCols, restrictB, Function.Embedding.coeFn_mk]
  have hzero : ∀ i : I, ¬ (rows i).val < K →
      B j.1 i * (if (cols j₂.1).val ≤ (rows i).val then raw ((rows i).val - (cols j₂.1).val)
        else 0) = 0 := by
    intro i hi
    have h1 := embedded_entry_at_flags rows cols B j.1 i
    have h2 := hN (cols j.1) (rows i) j.2 (not_lt.mp hi)
    rw [h2] at h1
    have : B j.1 i = 0 := by simpa using h1.symm
    rw [this, zero_mul]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i : I => (rows i).val < K)] at h
  rw [Finset.sum_eq_zero (s := (Finset.univ : Finset {i : I // ¬ (rows i).val < K}))
    (fun i _ => hzero i.1 i.2), add_zero] at h
  convert h using 1
  by_cases hjj : j = j₂
  · subst hjj; simp
  · have : j.1 ≠ j₂.1 := fun hh => hjj (Subtype.ext hh)
    simp [hjj, this]

theorem restrict_inverse (hK : K ≤ n + 1) (hK0 : 0 < K)
    (rows : I ↪ Fin (n + 1)) (cols : C ↪ Fin (n + 1)) (B : Matrix C I F)
    (x y : Fin K) :
    embeddedNegativeInverse (restrictRows rows K) (restrictCols cols K) (restrictB rows cols K B) x y =
      embeddedNegativeInverse rows cols B (Fin.castLE hK x) (Fin.castLE hK y) := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  by_cases hx : x ∈ Set.range (restrictCols cols (k + 1))
  · by_cases hy : y ∈ Set.range (restrictRows rows (k + 1))
    · obtain ⟨j, rfl⟩ := hx
      obtain ⟨i, rfl⟩ := hy
      have e1 : Fin.castLE hK (restrictCols cols (k + 1) j) = cols j.1 := Fin.ext rfl
      have e2 : Fin.castLE hK (restrictRows rows (k + 1) i) = rows i.1 := Fin.ext rfl
      rw [e1, e2, embedded_entry_at_flags, embedded_entry_at_flags]
      rfl
    · rw [embedded_entry_zero _ _ _ _ _ (Or.inr hy), embedded_entry_zero]
      right
      rintro ⟨i, hi⟩
      apply hy
      refine ⟨⟨i, ?_⟩, Fin.ext ?_⟩
      · have := congrArg Fin.val hi
        have h2 : (rows i).val = y.val := this
        rw [h2]; exact y.2
      · have := congrArg Fin.val hi
        exact this
  · rw [embedded_entry_zero _ _ _ _ _ (Or.inl hx), embedded_entry_zero]
    left
    rintro ⟨j, hj⟩
    apply hx
    refine ⟨⟨j, ?_⟩, Fin.ext ?_⟩
    · have := congrArg Fin.val hj
      have h2 : (cols j).val = x.val := this
      rw [h2]; exact x.2
    · have := congrArg Fin.val hj
      exact this

theorem restrict_creation {k : ℕ} (raw : ℕ → F) (hK : k + 1 ≤ n + 1)
    (rows : I ↪ Fin (n + 1)) (cols : C ↪ Fin (n + 1)) (B : Matrix C I F)
    (hN : HasPhysicalInverseCut (embeddedNegativeInverse rows cols B) (k + 1)) (m : ℕ)
    (hm : m < k + 1) :
    columnCoefficients (creationColumn
      (embeddedNegativeInverse (restrictRows rows (k + 1)) (restrictCols cols (k + 1))
        (restrictB rows cols (k + 1) B)) (Shields.toeplitzLower raw (k + 1)) (Pi.single 0 1)) m =
    columnCoefficients (creationColumn (embeddedNegativeInverse rows cols B)
      (Shields.toeplitzLower raw (n + 1)) (Pi.single 0 1)) m := by
  have hm' : m < n + 1 := lt_of_lt_of_le hm hK
  simp only [columnCoefficients, hm, hm', dif_pos]
  simp only [creationColumn, Pi.add_apply]
  congr 1
  · by_cases h0 : m = 0
    · subst h0; simp
    · have h1 : (⟨m, hm⟩ : Fin (k + 1)) ≠ 0 := fun h => h0 (congrArg Fin.val h)
      have h2 : (⟨m, hm'⟩ : Fin (n + 1)) ≠ 0 := fun h => h0 (congrArg Fin.val h)
      simp [Pi.single_apply, h1, h2]
  · have hrow : Shields.toeplitzLower raw (k + 1) *ᵥ (Pi.single 0 1 : Fin (k + 1) → F) =
        fun y : Fin (k + 1) => raw y.val := funext fun y => by rw [toeplitz_lower_mulVec_first]
    have hrow' : Shields.toeplitzLower raw (n + 1) *ᵥ (Pi.single 0 1 : Fin (n + 1) → F) =
        fun y : Fin (n + 1) => raw y.val := funext fun y => by rw [toeplitz_lower_mulVec_first]
    rw [hrow, hrow']
    simp only [Matrix.mulVec, dotProduct]
    refine Fintype.sum_of_injective (Fin.castLE hK) (Fin.castLE_injective hK) _ _ ?_ ?_
    · intro y hy
      have hyK : (k + 1) ≤ y.val := by
        by_contra h
        exact hy ⟨⟨y.val, not_le.mp h⟩, Fin.ext rfl⟩
      rw [hN ⟨m, hm'⟩ y hm hyK, zero_mul]
    · intro y
      rw [restrict_inverse hK (Nat.succ_pos k) rows cols B]
      rfl

end Restrict

section Transfer

variable {F : Type*} [Field F] {n k : ℕ}

theorem restrict_submatrix {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
    (hK : k + 1 ≤ n + 1) (rows : I ↪ Fin (n + 1))
    (cols : C ↪ Fin (n + 1)) (B : Matrix C I F) :
    (embeddedNegativeInverse rows cols B).submatrix
        (strideWindow (by omega : 0 + (k + 1) ≤ n + 1))
        (strideWindow (by omega : 0 + (k + 1) ≤ n + 1)) =
      embeddedNegativeInverse (restrictRows rows (k + 1)) (restrictCols cols (k + 1))
        (restrictB rows cols (k + 1) B) := by
  ext x y
  rw [restrict_inverse hK (Nat.succ_pos k) rows cols B x y]
  have e1 : strideWindow (by omega : 0 + (k + 1) ≤ n + 1) x = Fin.castLE hK x :=
    Fin.ext (by simp [strideWindow])
  have e2 : strideWindow (by omega : 0 + (k + 1) ≤ n + 1) y = Fin.castLE hK y :=
    Fin.ext (by simp [strideWindow])
  simp only [Matrix.submatrix_apply, e1, e2]

/-- The window gauge of a Toeplitz gauge is the Toeplitz matrix of its first coefficients. -/
theorem refWindowGauge_toeplitz {F' : Type*} [CommRing F'] {N len : ℕ}
    (hw : 0 + len ≤ N) (G : (Matrix (Fin N) (Fin N) F')ˣ)
    (hlower : (↑G : Matrix (Fin N) (Fin N) F').IsLowerTriangular) (g : ℕ → F')
    (hG : (G : Matrix (Fin N) (Fin N) F') = Shields.toeplitzLower g N) :
    (regularWindowGauge (start := 0) hw G hlower : Matrix (Fin len) (Fin len) F') =
      Shields.toeplitzLower g len := by
  change (G : Matrix (Fin N) (Fin N) F').submatrix (strideWindow hw) (strideWindow hw) = _
  ext i j
  rw [hG]
  simp only [Matrix.submatrix_apply, Shields.toeplitzLower_apply]
  change (if 0 + j.val ≤ 0 + i.val then g (0 + i.val - (0 + j.val)) else 0) = _
  simp


/-- **The leading `k + 1` rows of a normalized action are the action of the leading window.**  The
gauge is lower triangular and the inverse has a physical cut at `k + 1`. -/
theorem window_action_transfer (hK : k + 1 ≤ n + 1)
    (G : (Matrix (Fin (n + 1)) (Fin (n + 1)) F)ˣ)
    (hG : (↑G : Matrix (Fin (n + 1)) (Fin (n + 1)) F).IsLowerTriangular)
    (P : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (hP : HasPhysicalInverseCut P (k + 1))
    (v : Fin (n + 1) → F) (i : Fin (k + 1)) :
    (normalizedInverse G P *ᵥ v) (Fin.castLE hK i) =
      (normalizedInverse (regularWindowGauge (start := 0) (by omega : 0 + (k + 1) ≤ n + 1) G hG)
        (P.submatrix (strideWindow (by omega : 0 + (k + 1) ≤ n + 1))
          (strideWindow (by omega : 0 + (k + 1) ≤ n + 1))) *ᵥ
        (v ∘ strideWindow (by omega : 0 + (k + 1) ≤ n + 1))) i := by
  have h : 0 + (k + 1) ≤ n + 1 := by omega
  have hQ : HasPhysicalInverseCut (normalizedInverse G P) (0 + (k + 1)) := by
    simpa using normalized_physical_cut G hG P hP
  have e : Fin.castLE hK i = strideWindow h i := Fin.ext (by simp [strideWindow])
  rw [e, regular_window_spectator_action h (normalizedInverse G P) hQ v
    (fun j hj => absurd hj (Nat.not_lt_zero _)) i, normalized_regular_window h G P hG
    (fun x y hx => absurd hx (Nat.not_lt_zero _)) (by simpa using hP)]

end Transfer

section Main

variable {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
  (c : SelectedCoordinate X hX)

theorem refToeplitz_congr_lt {F : Type*} [CommRing F] {a b : ℕ → F} {m : ℕ}
    (h : ∀ i < m, a i = b i) : Shields.toeplitzLower a m = Shields.toeplitzLower b m := by
  ext i j
  simp only [Shields.toeplitzLower_apply]
  split_ifs with hji
  · exact h _ ((Nat.sub_le _ _).trans_lt i.isLt)
  · rfl

theorem toeplitzLower_lower {F : Type*} [CommRing F] (a : ℕ → F) (m : ℕ) :
    (Shields.toeplitzLower a m).IsLowerTriangular := by
  intro i j hij
  have hij' : i.val < j.val := hij
  rw [Shields.toeplitzLower_apply, if_neg (not_le.mpr hij')]

/-- **The reference action on the leading window of complete periods.**  Two profiles of one
ambient window with physical cuts at `k + 1`, whose creation coefficients below `k + 1` differ by a
grid-supported unit quotient `b` held fixed by the derivation `δ`, have the same normalized action on the
spectator `δ(raw)` in the rows below `k + 1`. -/
theorem reference_action_prefix {n k : ℕ} (hK : k + 1 ≤ n + 1)
    {I C I₀ C₀ : Type*} [Fintype I] [Fintype C] [Fintype I₀] [Fintype C₀]
    [DecidableEq I] [DecidableEq C] [DecidableEq I₀] [DecidableEq C₀]
    (rows : I ↪ Fin (n + 1)) (cols : C ↪ Fin (n + 1)) (B : Matrix C I (OtherField c.top))
    (rows₀ : I₀ ↪ Fin (n + 1)) (cols₀ : C₀ ↪ Fin (n + 1)) (B₀ : Matrix C₀ I₀ (OtherField c.top))
    (h0 : 0 ∉ Set.range cols) (h0₀ : 0 ∉ Set.range cols₀)
    (hAB : (residuePhysicalRawMatrix c (n + 1)).submatrix rows cols * B = 1)
    (hBA : B * (residuePhysicalRawMatrix c (n + 1)).submatrix rows cols = 1)
    (hAB₀ : (residuePhysicalRawMatrix c (n + 1)).submatrix rows₀ cols₀ * B₀ = 1)
    (hBA₀ : B₀ * (residuePhysicalRawMatrix c (n + 1)).submatrix rows₀ cols₀ = 1)
    (hN : HasPhysicalInverseCut (embeddedNegativeInverse rows cols B) (k + 1))
    (hN₀ : HasPhysicalInverseCut (embeddedNegativeInverse rows₀ cols₀ B₀) (k + 1))
    (δ : Derivation ℚ (OtherField c.top) (OtherField c.top)) (b : ℕ → OtherField c.top)
    (hb0 : b 0 = 1) (hfix : ∀ m < k + 1, δ (b m) = 0)
    (hq : ∀ m < k + 1,
      columnCoefficients (creationColumn (embeddedNegativeInverse rows cols B)
        (residuePhysicalRawMatrix c (n + 1)) (Pi.single 0 1)) m =
      Shields.convCoeff (columnCoefficients (creationColumn (embeddedNegativeInverse rows₀ cols₀ B₀)
        (residuePhysicalRawMatrix c (n + 1)) (Pi.single 0 1))) b m) :
    let H := residuePhysicalRawMatrix c (n + 1)
    let v : Fin (n + 1) → OtherField c.top := fun j => δ (residuePhysicalLetters c j.val)
    ∀ i : Fin (n + 1), i.val < k + 1 →
      (normalizedInverse (physicalCapGauge H rows cols B h0) (embeddedNegativeInverse rows cols B)
          *ᵥ v) i =
        (normalizedInverse (physicalCapGauge H rows₀ cols₀ B₀ h0₀)
          (embeddedNegativeInverse rows₀ cols₀ B₀) *ᵥ v) i := by
  intro H v i hi
  classical
  let raw := residuePhysicalLetters c
  have hW : 0 + (k + 1) ≤ n + 1 := by omega
  let gc : ℕ → OtherField c.top := columnCoefficients (creationColumn
    (embeddedNegativeInverse rows cols B) H (Pi.single 0 1))
  let gc₀ : ℕ → OtherField c.top := columnCoefficients (creationColumn
    (embeddedNegativeInverse rows₀ cols₀ B₀) H (Pi.single 0 1))
  -- the restricted profiles
  have hAB' := restrict_AB (K := k + 1) raw rows cols B hAB
  have hBA' := restrict_BA (K := k + 1) raw rows cols B hBA hN
  have hAB₀' := restrict_AB (K := k + 1) raw rows₀ cols₀ B₀ hAB₀
  have hBA₀' := restrict_BA (K := k + 1) raw rows₀ cols₀ B₀ hBA₀ hN₀
  have h0' : 0 ∉ Set.range (restrictCols cols (k + 1)) := by
    rintro ⟨j, hj⟩
    have h := congrArg Fin.val hj
    change (cols j.1).val = (0 : Fin (k + 1)).val at h
    exact h0 ⟨j.1, Fin.ext (by simpa using h)⟩
  have h0₀' : 0 ∉ Set.range (restrictCols cols₀ (k + 1)) := by
    rintro ⟨j, hj⟩
    have h := congrArg Fin.val hj
    change (cols₀ j.1).val = (0 : Fin (k + 1)).val at h
    exact h0₀ ⟨j.1, Fin.ext (by simpa using h)⟩
  let Hk := residuePhysicalRawMatrix c (k + 1)
  have hcr : ∀ m < k + 1, columnCoefficients (creationColumn
      (embeddedNegativeInverse (restrictRows rows (k + 1)) (restrictCols cols (k + 1))
        (restrictB rows cols (k + 1) B)) Hk (Pi.single 0 1)) m = gc m :=
    fun m hm => restrict_creation raw hK rows cols B hN m hm
  have hcr₀ : ∀ m < k + 1, columnCoefficients (creationColumn
      (embeddedNegativeInverse (restrictRows rows₀ (k + 1)) (restrictCols cols₀ (k + 1))
        (restrictB rows₀ cols₀ (k + 1) B₀)) Hk (Pi.single 0 1)) m = gc₀ m :=
    fun m hm => restrict_creation raw hK rows₀ cols₀ B₀ hN₀ m hm
  have hquot : physicalCapGauge Hk (restrictRows rows (k + 1)) (restrictCols cols (k + 1))
      (restrictB rows cols (k + 1) B) h0' =
      physicalCapGauge Hk (restrictRows rows₀ (k + 1)) (restrictCols cols₀ (k + 1))
        (restrictB rows₀ cols₀ (k + 1) B₀) h0₀' * toeplitzGaugeUnit (k + 1) hb0 := by
    apply Units.ext
    change Shields.toeplitzLower _ (k + 1) = Shields.toeplitzLower _ (k + 1) *
      Shields.toeplitzLower b (k + 1)
    rw [Shields.toeplitzLower_mul]
    apply refToeplitz_congr_lt
    intro m hm
    rw [hcr m hm]
    refine (hq m hm).trans ?_
    unfold Shields.convCoeff
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hcr₀ (m - j) (lt_of_le_of_lt (Nat.sub_le _ _) hm)]
  have key := residue_actual_normalized_response_of_fixed_quotient c (n := k)
    (restrictRows rows (k + 1)) (restrictCols cols (k + 1)) (restrictB rows cols (k + 1) B)
    (restrictRows rows₀ (k + 1)) (restrictCols cols₀ (k + 1)) (restrictB rows₀ cols₀ (k + 1) B₀)
    h0' h0₀' hAB' hBA' hAB₀' hBA₀' δ b hb0 hfix hquot
  let G := physicalCapGauge H rows cols B h0
  let G₀ := physicalCapGauge H rows₀ cols₀ B₀ h0₀
  have hGc : (G : Matrix (Fin (n + 1)) (Fin (n + 1)) (OtherField c.top)) =
      Shields.toeplitzLower gc (n + 1) := rfl
  have hGc₀ : (G₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) (OtherField c.top)) =
      Shields.toeplitzLower gc₀ (n + 1) := rfl
  have hGl : (G : Matrix (Fin (n + 1)) (Fin (n + 1)) (OtherField c.top)).IsLowerTriangular := by
    rw [hGc]; exact toeplitzLower_lower _ _
  have hGl₀ : (G₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) (OtherField c.top)).IsLowerTriangular := by
    rw [hGc₀]; exact toeplitzLower_lower _ _
  have hGu : regularWindowGauge (start := 0) hW G hGl =
      physicalCapGauge Hk (restrictRows rows (k + 1)) (restrictCols cols (k + 1))
        (restrictB rows cols (k + 1) B) h0' := by
    apply Units.ext
    rw [refWindowGauge_toeplitz hW G hGl gc hGc]
    change _ = Shields.toeplitzLower _ (k + 1)
    exact (refToeplitz_congr_lt fun m hm => (hcr m hm).symm)
  have hGu₀ : regularWindowGauge (start := 0) hW G₀ hGl₀ =
      physicalCapGauge Hk (restrictRows rows₀ (k + 1)) (restrictCols cols₀ (k + 1))
        (restrictB rows₀ cols₀ (k + 1) B₀) h0₀' := by
    apply Units.ext
    rw [refWindowGauge_toeplitz hW G₀ hGl₀ gc₀ hGc₀]
    change _ = Shields.toeplitzLower _ (k + 1)
    exact (refToeplitz_congr_lt fun m hm => (hcr₀ m hm).symm)
  have hv : v ∘ strideWindow hW = fun j : Fin (k + 1) => δ (residuePhysicalLetters c j.val) := by
    funext j
    simp [v, strideWindow]
  let i' : Fin (k + 1) := ⟨i.val, hi⟩
  have hi' : i = Fin.castLE hK i' := Fin.ext rfl
  rw [hi', window_action_transfer hK G hGl _ hN v i',
    window_action_transfer hK G₀ hGl₀ _ hN₀ v i', hGu, hGu₀, restrict_submatrix hK rows cols B, restrict_submatrix hK rows₀ cols₀ B₀, hv]
  exact congrFun key i'

end Main

end SkewRestorationBash
