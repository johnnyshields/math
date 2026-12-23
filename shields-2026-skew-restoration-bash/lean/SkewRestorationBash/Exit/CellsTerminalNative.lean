/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TerminalBlockInverse
import SkewRestorationBash.Exit.CellsTerminalBlock
import SkewRestorationBash.Exit.CellsCorners
import SkewRestorationBash.Exit.CellsTerminalKill
import SkewRestorationBash.Exit.CellsThreeBandProof
import SkewRestorationBash.OrdinaryNoTailsNativePole
import SkewRestorationBash.Exit.CellsIntrinsicColumns

/-!
# The terminal block of a run is native: the matrix-level assembly

For a run with zero exterior values, the block differences `Y_j` of the normalized windows are the
conjugates `Y_j = G⁻¹ D_j G` of the raw differences `D_j = Π_j - Π_*` of the intrinsic inverses by the
common cap gauge `G`, and `G T_L G⁻¹ = T_L`.  The energy of the `Y_j` is therefore the conjugate of the
energy of the `D_j`.  `terminal_native_nodes` is the application of
`terminal_native_of_matrix_energy` to the `D_j`: the terminal column and initial row of `D_j`
are the coframe differences over the common monic, and the intrinsic products agree.
-/

open scoped Matrix

namespace SkewRestorationBash

variable {K : Type*} [Field K]

/-- The energy of conjugated matrices is the conjugate of the energy, when the conjugation fixes
the terminal shift. -/
theorem energy_conj {L : ℕ} (G Gi T : Matrix (Fin (L + 1)) (Fin (L + 1)) K)
    (hG : G * Gi = 1) (hT : Gi * T * G = T)
    (Y D : ℕ → Matrix (Fin (L + 1)) (Fin (L + 1)) K) (hY : ∀ j, Y j = Gi * D j * G) (r : ℕ)
    (hen : ∑ j ∈ Finset.range (r + 1), Y (j + 1) * T * (Y (j + 1) - Y j) = 0) :
    ∑ j ∈ Finset.range (r + 1), D (j + 1) * T * (D (j + 1) - D j) = 0 := by
  have hD : ∀ j, D j = G * Y j * Gi := fun j => by
    rw [hY j]
    calc D j = (G * Gi) * D j * (G * Gi) := by rw [hG]; simp
      _ = G * (Gi * D j * G) * Gi := by simp only [Matrix.mul_assoc]
  have hT' : G * T * Gi = T := by
    have := congrArg (fun M => G * M * Gi) hT
    simp only [Matrix.mul_assoc] at this
    calc G * T * Gi = G * (Gi * T * G) * Gi := by
          rw [hT]
      _ = (G * Gi) * T * (G * Gi) := by simp only [Matrix.mul_assoc]
      _ = T := by rw [hG]; simp
  have key : ∀ j, D (j + 1) * T * (D (j + 1) - D j) =
      G * (Y (j + 1) * T * (Y (j + 1) - Y j)) * Gi := by
    intro j
    have e : G * Y (j + 1) * Gi - G * Y j * Gi = G * (Y (j + 1) - Y j) * Gi := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [hD (j + 1), hD j, e]
    calc G * Y (j + 1) * Gi * T * (G * (Y (j + 1) - Y j) * Gi)
        = G * Y (j + 1) * (Gi * T * G) * (Y (j + 1) - Y j) * Gi := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hT]; simp only [Matrix.mul_assoc]
  simp only [key]
  have hs : ∑ j ∈ Finset.range (r + 1), G * (Y (j + 1) * T * (Y (j + 1) - Y j)) * Gi =
      G * (∑ j ∈ Finset.range (r + 1), Y (j + 1) * T * (Y (j + 1) - Y j)) * Gi := by
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hs, hen]
  simp

/-- **The terminal block of a run is native.**  Nodes `1, ..., r` have intrinsic inverses `Π_j` whose
terminal column and initial row are the coframes `g_j`, `c_j` over the common monic `p`; the native
reference has `g'`, `c'`.  With zero exterior differences, vanishing energy of the differences
`D_j = Π_j - Π_*` with `T_L` and equal intrinsic products below `L`, every node has the native
coframes below `L`. -/
theorem terminal_native_nodes [IsFormallyReal K] (L r : ℕ) (p : K) (hp : p ≠ 0)
    (D Pi : ℕ → Matrix (Fin (L + 1)) (Fin (L + 1)) K) (Pst : Matrix (Fin (L + 1)) (Fin (L + 1)) K)
    (g c : ℕ → ℕ → K) (g' c' : ℕ → K)
    (hg0 : ∀ j, g j 0 = 1) (hc0 : ∀ j, c j 0 = 1) (hg'0 : g' 0 = 1) (hc'0 : c' 0 = 1)
    (hD : ∀ j, 1 ≤ j → j ≤ r → D j = Pi j - Pst) (hD0 : D 0 = 0) (hDr : D (r + 1) = 0)
    (hcolP : ∀ j, 1 ≤ j → j ≤ r → ∀ a : Fin (L + 1), Pi j a (Fin.last L) = -(g j a) / p)
    (hcolS : ∀ a : Fin (L + 1), Pst a (Fin.last L) = -(g' a) / p)
    (hrowP : ∀ j, 1 ≤ j → j ≤ r → ∀ b : Fin (L + 1), Pi j 0 b = -(c j (L - b)) / p)
    (hrowS : ∀ b : Fin (L + 1), Pst 0 b = -(c' (L - b)) / p)
    (hb0 : ∀ k, g 0 k = g' k) (hbr : ∀ k, g (r + 1) k = g' k)
    (hc0' : ∀ k, c 0 k = c' k) (hcr : ∀ k, c (r + 1) k = c' k)
    (hen : ∑ j ∈ Finset.range (r + 1),
      D (j + 1) * terminalShift K L * (D (j + 1) - D j) = 0)
    (hprod : ∀ j, j ≤ r + 1 → ∀ k < L,
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, g j q.1 * c j q.2 =
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, g' q.1 * c' q.2) :
    ∀ k < L, ∀ j ≤ r + 1, g j k = g' k ∧ c j k = c' k := by
  classical
  let Dt : ℕ → Matrix (Fin (L + 1)) (Fin (L + 1)) K := fun j => if j ≤ r + 1 then D j else 0
  let gt : ℕ → ℕ → K := fun j k => if j ≤ r + 1 then g j k else g' k
  let ct : ℕ → ℕ → K := fun j k => if j ≤ r + 1 then c j k else c' k
  have hDt : ∀ j, j ≤ r + 1 → Dt j = D j := fun j hj => by simp [Dt, hj]
  have hgt : ∀ j, j ≤ r + 1 → gt j = g j := fun j hj => by funext k; simp [gt, hj]
  have hct : ∀ j, j ≤ r + 1 → ct j = c j := fun j hj => by funext k; simp [ct, hj]
  have hmain := terminal_native_of_matrix_energy L r Dt gt ct g' c' p hp
    (fun j => by by_cases hj : j ≤ r + 1 <;> simp [gt, hj, hg0, hg'0])
    (fun j => by by_cases hj : j ≤ r + 1 <;> simp [ct, hj, hc0, hc'0])
    hg'0 hc'0
    (fun j a => by
      by_cases hj : j ≤ r + 1
      · rw [hDt j hj, hgt j hj]
        by_cases hj0 : j = 0
        · subst hj0; rw [hD0, Matrix.zero_apply, hb0]; simp
        by_cases hjr : j = r + 1
        · subst hjr; rw [hDr, Matrix.zero_apply, hbr]; simp
        rw [hD j (by omega) (by omega), Matrix.sub_apply, hcolP j (by omega) (by omega), hcolS]
        ring
      · simp [Dt, gt, hj])
    (fun j b => by
      by_cases hj : j ≤ r + 1
      · rw [hDt j hj, hct j hj]
        by_cases hj0 : j = 0
        · subst hj0; rw [hD0, Matrix.zero_apply, hc0']; simp
        by_cases hjr : j = r + 1
        · subst hjr; rw [hDr, Matrix.zero_apply, hcr]; simp
        rw [hD j (by omega) (by omega), Matrix.sub_apply, hrowP j (by omega) (by omega), hrowS]
        ring
      · simp [Dt, ct, hj])
    (by
      rw [← hen]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [hDt (j + 1) (by omega), hDt j (by omega)])
    (fun j hj k hk => by rw [hgt j hj, hct j hj]; exact hprod j hj k hk)
    (fun k => by simp [gt, hb0])
    (fun k => by simp [gt, hbr])
  intro k hk j hj
  have := hmain k hk j hj
  rwa [hgt j hj, hct j hj] at this

section Window

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- The terminal shift is fixed by conjugation by a normalized Toeplitz gauge. -/
theorem gauge_terminalShift {L : ℕ} (a : ℕ → CohField) (ha : a 0 = 1) :
    (↑(toeplitzGaugeUnit (a := a) (L + 1) ha)⁻¹ : Matrix (Fin (L + 1)) (Fin (L + 1)) CohField) *
        terminalShift CohField L *
      (↑(toeplitzGaugeUnit (a := a) (L + 1) ha) : Matrix (Fin (L + 1)) (Fin (L + 1)) CohField) =
      terminalShift CohField L := by
  ext x y
  have h1 : (↑(toeplitzGaugeUnit (a := a) (L + 1) ha)⁻¹ : Matrix (Fin (L + 1)) (Fin (L + 1)) CohField)
      x (Fin.last L) = if x = Fin.last L then 1 else 0 := by
    change Shields.toeplitzLower (Shields.recipCoeff a) (L + 1) x (Fin.last L) = _
    rw [Shields.toeplitzLower_apply]
    by_cases hx : x = Fin.last L
    · subst hx; simp
    · have : ¬ (Fin.last L).val ≤ x.val := by
        intro h
        apply hx
        exact Fin.ext (le_antisymm (Nat.lt_succ_iff.mp x.isLt) h)
      rw [ite_eq_right this, ite_eq_right hx]
  have h2 : (↑(toeplitzGaugeUnit (a := a) (L + 1) ha) : Matrix (Fin (L + 1)) (Fin (L + 1)) CohField)
      0 y = if y = 0 then 1 else 0 := by
    change Shields.toeplitzLower a (L + 1) 0 y = _
    rw [Shields.toeplitzLower_apply]
    by_cases hy : y = 0
    · subst hy; simp [ha]
    · have : ¬ y.val ≤ (0 : Fin (L + 1)).val := by
        intro h
        apply hy
        exact Fin.ext (by simpa using h)
      rw [ite_eq_right this, ite_eq_right hy]
  have e : ∀ u v : Fin (L + 1), (terminalShift CohField L) u v =
      (if u = Fin.last L then (1 : CohField) else 0) * (if v = 0 then 1 else 0) := by
    intro u v
    simp only [terminalShift, Matrix.of_apply]
    by_cases hu : u = Fin.last L <;> by_cases hv : v = 0 <;> simp [hu, hv]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, terminalShift, Matrix.of_apply]
  rw [Finset.sum_eq_single (0 : Fin (L + 1))]
  · rw [Finset.sum_eq_single (Fin.last L)]
    · rw [h1, h2]
      simp only [ite_and, Matrix.of_apply]
      by_cases hx : x = Fin.last L <;> by_cases hy : y = 0 <;> simp [hx, hy]
    · intro b _ hb
      simp [hb]
    · simp
  · intro b _ hb
    rw [Finset.sum_eq_zero]
    · simp
    · intro c _
      simp [hb]
  · simp

/-- **The block of a head window is the window of the whole at the block.** -/
theorem blk_window {n p w s L g : ℕ} (D : NoTailRead n) (hs : s + L = w)
    (h : g * p + 0 + (w + 1) ≤ n + 1) (hb : g * p + s + (L + 1) ≤ n + 1) :
    termBlk hs (headWin D.top p w g) = D.Q.submatrix (strideWindow hb) (strideWindow hb) := by
  have hQ : D.Q = (wholePhysicalCoframeCap (cellProfile D.diagram).2 D.top).normalized :=
    (corner_normalized_eq_physicalQ D.top).symm
  ext a b
  simp only [termBlk, headWin, cellsWin, Matrix.of_apply, h, ↓reduceDIte, Matrix.submatrix_apply,
    hQ]
  congr 1 <;> exact Fin.ext (by simp only [strideWindow]; omega)

/-- A strict cut at `g p + s` makes the head window block lower triangular at `s`. -/
theorem window_block_lower {D : Diagram} {n p w s g : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hcut : HasPhysicalSquareCutBefore D (g * p + s)) (a u : Fin (w + 1))
    (ha : a.val < s) (hu : s ≤ u.val) : headWin hT p w g a u = 0 := by
  unfold headWin cellsWin
  by_cases h : g * p + 0 + (w + 1) ≤ n + 1
  · simp only [h, ↓reduceDIte, Matrix.submatrix_apply]
    have := whole_cap_cutLower (Cs := {g * p + s}) hT (fun c hc => by
      rw [Finset.mem_singleton] at hc; subst hc; exact hcut)
    exact this _ _ ⟨g * p + s, Finset.mem_singleton_self _, by simp only [strideWindow]; omega,
      by simp only [strideWindow]; omega⟩
  · simp only [h, ↓reduceDIte, Matrix.zero_apply]

/-- A block lower triangular matrix with zero terminal block kills the terminal interval. -/
theorem terminalKill_of_block {w L s : ℕ} (hs : s + L = w)
    (A : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hlow : ∀ a u : Fin (w + 1), a.val < s → s ≤ u.val → A a u = 0)
    (hblk : termBlk hs A = 0) : TerminalKill L A := by
  intro u hu
  funext a
  rw [Matrix.mulVec_single_one]
  change A a u = 0
  by_cases ha : a.val < s
  · exact hlow a u ha (by omega)
  · have h := congrFun (congrFun hblk ⟨a.val - s, by have := a.isLt; omega⟩)
      ⟨u.val - s, by have := u.isLt; omega⟩
    simp only [termBlk, Matrix.of_apply, Matrix.zero_apply] at h
    have e1 : (⟨s + (a.val - s), by have := a.isLt; omega⟩ : Fin (w + 1)) = a :=
      Fin.ext (by simp only; omega)
    have e2 : (⟨s + (u.val - s), by have := u.isLt; omega⟩ : Fin (w + 1)) = u :=
      Fin.ext (by simp only; omega)
    rwa [e1, e2] at h

/-- **Equal coframes below the span give equal intrinsic inverses.**  Two profiles of top `L` whose
physical coframes agree in degrees below `L` have the same beta lists, hence the same intrinsic
inverse. -/
theorem intrinsic_eq_of_coframe {n m L : ℕ} (P : Profile n) (Q : Profile m)
    (hP : P.xi 0 = (L : ℤ)) (hQ : Q.xi 0 = (L : ℤ))
    (hc : ∀ k < L, (physicalCoframe (profileBetaDiagram P)).coeff k =
      (physicalCoframe (profileBetaDiagram Q)).coeff k) :
    noTailIntrinsicInverse P hP = noTailIntrinsicInverse Q hQ := by
  have hDn : (profileBetaDiagram P).col (Fin.last n) = 0 := P.zeta_last
  have hEn : (profileBetaDiagram Q).col (Fin.last m) = 0 := Q.zeta_last
  have hsP : SkewCoframeRigidity.Coframe.span (profileBetaDiagram P) = L := by
    have h1 := profileBetaDiagram_span P
    have h2 := SkewGluing.Profile.span_cells P
    rw [hP] at h2
    have : SkewGluing.span P.cells = L := by exact_mod_cast h2
    rw [← this]; exact h1
  have hsQ : SkewCoframeRigidity.Coframe.span (profileBetaDiagram Q) = L := by
    have h1 := profileBetaDiagram_span Q
    have h2 := SkewGluing.Profile.span_cells Q
    rw [hQ] at h2
    have : SkewGluing.span Q.cells = L := by exact_mod_cast h2
    rw [← this]; exact h1
  have hcf : SkewCoframeRigidity.Coframe.coframe (profileBetaDiagram P) =
      SkewCoframeRigidity.Coframe.coframe (profileBetaDiagram Q) := by
    apply Polynomial.ext
    intro k
    by_cases hk : k < L
    · rw [← physicalCoframe_map, ← physicalCoframe_map, Polynomial.coeff_map, Polynomial.coeff_map,
        hc k hk]
    · rw [SkewCoframeRigidity.FixedCap.coframe_coeff_eq_zero _ hDn (by omega),
        SkewCoframeRigidity.FixedCap.coframe_coeff_eq_zero _ hEn (by omega)]
  obtain ⟨hnm, hDE⟩ := SkewCoframeRigidity.Coframe.eq_of_coframe_eq hDn hEn
    (profileBetaDiagram_connected P) (profileBetaDiagram_connected Q) (hsP.trans hsQ.symm) hcf
  subst hnm
  have hDE' := eq_of_heq hDE
  have hxi : P.xi = Q.xi := congrArg SkewCofactorIndependence.BetaDiagram.row hDE'
  have hzeta : P.zeta = Q.zeta := congrArg SkewCofactorIndependence.BetaDiagram.col hDE'
  have := SkewGluing.Profile.eq_of_beta_eq hxi hzeta
  subst this
  rfl

/-- Conjugation by a normalized Toeplitz gauge fixes the top-right entry. -/
theorem gauge_corner {L : ℕ} (a : ℕ → CohField) (ha : a 0 = 1)
    (M : Matrix (Fin (L + 1)) (Fin (L + 1)) CohField) :
    ((↑(toeplitzGaugeUnit (a := a) (L + 1) ha)⁻¹ : Matrix (Fin (L + 1)) (Fin (L + 1)) CohField) * M *
      (↑(toeplitzGaugeUnit (a := a) (L + 1) ha) : Matrix (Fin (L + 1)) (Fin (L + 1)) CohField))
      0 (Fin.last L) = M 0 (Fin.last L) := by
  have h1 : ∀ y : Fin (L + 1), (↑(toeplitzGaugeUnit (a := a) (L + 1) ha)⁻¹ :
      Matrix (Fin (L + 1)) (Fin (L + 1)) CohField) 0 y = if y = 0 then 1 else 0 := by
    intro y
    change Shields.toeplitzLower (Shields.recipCoeff a) (L + 1) 0 y = _
    rw [Shields.toeplitzLower_apply]
    by_cases hy : y = 0
    · subst hy; simp
    · have : ¬ y.val ≤ (0 : Fin (L + 1)).val := by
        intro h; apply hy; exact Fin.ext (by simpa using h)
      rw [ite_eq_right this, ite_eq_right hy]
  have h2 : ∀ x : Fin (L + 1), (↑(toeplitzGaugeUnit (a := a) (L + 1) ha) :
      Matrix (Fin (L + 1)) (Fin (L + 1)) CohField) x (Fin.last L) = if x = Fin.last L then 1 else 0 := by
    intro x
    change Shields.toeplitzLower a (L + 1) x (Fin.last L) = _
    rw [Shields.toeplitzLower_apply]
    by_cases hx : x = Fin.last L
    · subst hx; simp [ha]
    · have : ¬ (Fin.last L).val ≤ x.val := by
        intro h; apply hx; exact Fin.ext (le_antisymm (Nat.lt_succ_iff.mp x.isLt) h)
      rw [ite_eq_right this, ite_eq_right hx]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, h1, h2]
  simp

end Window

end SkewRestorationBash
