/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.EmbeddedFlagSolution
import SkewRestorationBash.OrdinarySeatGeometry

/-!
# Windows of a flag solution

A diagonal window of a flag solution `W` between two seat cuts is a flag solution for the window of
the lower triangular matrix `H`, with the preimages of the flag sets.  Windows of a lower Toeplitz
matrix at different starts are equal, and a strictly lower matrix conjugated by lower triangular
matrices stays strictly lower.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

variable {K : Type*} [Field K] {N : ℕ}

/-- A lower triangular matrix has every seat cut. -/
theorem seatCut_of_lower {H : Matrix (Fin N) (Fin N) K} (hH : ∀ i j, i < j → H i j = 0) (s : ℕ) :
    ordinarySeatCut H s := fun i j hi hj => hH i j (by
  rw [Fin.lt_def]; omega)

/-- A product of two matrices with the same seat cut has it. -/
theorem seatCut_mul {A B : Matrix (Fin N) (Fin N) K} {s : ℕ} (hA : ordinarySeatCut A s)
    (hB : ordinarySeatCut B s) : ordinarySeatCut (A * B) s := by
  intro i j hi hj
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : k.val < s
  · rw [hB k j h hj, mul_zero]
  · rw [hA i k hi (by omega), zero_mul]

/-- The window of the identity is the identity. -/
theorem one_window {a d : ℕ} (h : a + d ≤ N) :
    (1 : Matrix (Fin N) (Fin N) K).submatrix (strideWindow h) (strideWindow h) = 1 := by
  ext i j
  have hinj : Function.Injective (strideWindow h) := by
    intro x y hxy
    apply Fin.ext
    have := congrArg Fin.val hxy
    change a + x.val = a + y.val at this
    omega
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.one_apply, hij, hinj.ne hij]

/-- **A window of a flag solution is a flag solution.** -/
theorem FlagSolution.window {a d : ℕ} (h : a + d ≤ N) {H W : Matrix (Fin N) (Fin N) K}
    {R C : Set (Fin N)} (hH : ∀ i j, i < j → H i j = 0) (hW : FlagSolution H W R C)
    (hl : ordinarySeatCut W a) (hr : ordinarySeatCut W (a + d)) :
    FlagSolution (H.submatrix (strideWindow h) (strideWindow h))
      (W.submatrix (strideWindow h) (strideWindow h)) (strideWindow h ⁻¹' R)
      (strideWindow h ⁻¹' C) where
  support := fun i j hne => by
    obtain ⟨h1, h2⟩ := hW.support _ _ hne
    exact ⟨h1, h2⟩
  rows := by
    intro r hr' j
    have e := congrFun (congrFun (ordinary_window_product H W h (seatCut_of_lower hH _) hl) r) j
    simp only [Matrix.submatrix_apply] at e
    have e2 := hW.rows _ hr' (strideWindow h j)
    have e3 := congrFun (congrFun (one_window (K := K) h) r) j
    simp only [Matrix.submatrix_apply] at e3
    rw [← e, e2, ← e3]
  cols := by
    intro c hc i
    have e := congrFun (congrFun (ordinary_window_product W H h hr (seatCut_of_lower hH _)) i) c
    simp only [Matrix.submatrix_apply] at e
    have e2 := hW.cols _ hc (strideWindow h i)
    have e3 := congrFun (congrFun (one_window (K := K) h) i) c
    simp only [Matrix.submatrix_apply] at e3
    rw [← e, e2, ← e3]

/-- The window of a lower triangular matrix is lower triangular. -/
theorem lower_window {a d : ℕ} (h : a + d ≤ N) {H : Matrix (Fin N) (Fin N) K}
    (hH : ∀ i j, i < j → H i j = 0) :
    ∀ i j : Fin d, i < j → H.submatrix (strideWindow h) (strideWindow h) i j = 0 := by
  intro i j hij
  apply hH
  rw [Fin.lt_def] at hij ⊢
  change a + i.val < a + j.val
  omega

/-- A lower Toeplitz matrix has the same window at every start. -/
theorem toeplitz_matrix_window_eq {g : ℕ → K} {G : Matrix (Fin N) (Fin N) K}
    (hG : ∀ i j : Fin N, G i j = if j.val ≤ i.val then g (i.val - j.val) else 0) {a b d : ℕ}
    (ha : a + d ≤ N) (hb : b + d ≤ N) :
    G.submatrix (strideWindow ha) (strideWindow ha) =
      G.submatrix (strideWindow hb) (strideWindow hb) := by
  ext i j
  simp only [Matrix.submatrix_apply, hG]
  change (if a + j.val ≤ a + i.val then g (a + i.val - (a + j.val)) else 0) =
    if b + j.val ≤ b + i.val then g (b + i.val - (b + j.val)) else 0
  have h1 : a + i.val - (a + j.val) = i.val - j.val := by omega
  have h2 : b + i.val - (b + j.val) = i.val - j.val := by omega
  have h3 : a + j.val ≤ a + i.val ↔ j.val ≤ i.val := by omega
  have h4 : b + j.val ≤ b + i.val ↔ j.val ≤ i.val := by omega
  simp only [h1, h2, h3, h4]

/-- Conjugating a matrix that vanishes on and above the diagonal by lower triangular matrices keeps
it vanishing on and above the diagonal. -/
theorem strict_lower_conj {d : ℕ} {A B Θ : Matrix (Fin d) (Fin d) K}
    (hA : ∀ i j, i < j → A i j = 0) (hB : ∀ i j, i < j → B i j = 0)
    (hΘ : ∀ i j, i ≤ j → Θ i j = 0) : ∀ i j, i ≤ j → (A * Θ * B) i j = 0 := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hki : k ≤ i
  · by_cases hkl : k ≤ l
    · rw [hΘ k l hkl, mul_zero, zero_mul]
    · by_cases hjl : j ≤ l
      · exact absurd (lt_of_le_of_lt hjl (lt_of_lt_of_le (not_le.mp hkl) (le_trans hki hij)))
          (lt_irrefl j)
      · rw [hB l j (not_le.mp hjl), mul_zero]
  · rw [hA i k (not_le.mp hki), zero_mul, zero_mul]

/-- A diagonal window of a triple product with lower triangular outer factors. -/
theorem window_normalized {a d : ℕ} (h : a + d ≤ N) {Gi W G : Matrix (Fin N) (Fin N) K}
    (hGi : ∀ i j, i < j → Gi i j = 0) (hG : ∀ i j, i < j → G i j = 0)
    (hl : ordinarySeatCut W a) (hr : ordinarySeatCut W (a + d)) :
    (Gi * W * G).submatrix (strideWindow h) (strideWindow h) =
      Gi.submatrix (strideWindow h) (strideWindow h) *
        W.submatrix (strideWindow h) (strideWindow h) *
        G.submatrix (strideWindow h) (strideWindow h) := by
  rw [ordinary_window_product (Gi * W) G h (seatCut_mul (seatCut_of_lower hGi _) hr)
    (seatCut_of_lower hG _), ordinary_window_product Gi W h (seatCut_of_lower hGi _) hl]

/-- **Upper-triangle stationarity gives equality of the normalized windows.**  Let `W` solve the
flag equations for a lower triangular `H`, let `G` and `Gi` be inverse lower Toeplitz matrices, and
let `W` have the seat cuts at both ends of two windows.  If the normalized windows `Gi W G` agree on
and above the diagonal, they are equal. -/
theorem normalized_window_eq_of_upper {H W G Gi : Matrix (Fin N) (Fin N) K} {R C : Set (Fin N)}
    {g gi p : ℕ → K}
    (hHt : ∀ i j : Fin N, H i j = if j.val ≤ i.val then p (i.val - j.val) else 0)
    (hGt : ∀ i j : Fin N, G i j = if j.val ≤ i.val then g (i.val - j.val) else 0)
    (hGit : ∀ i j : Fin N, Gi i j = if j.val ≤ i.val then gi (i.val - j.val) else 0)
    (hGGi : G * Gi = 1) (hGiG : Gi * G = 1) (hW : FlagSolution H W R C) {a b d : ℕ}
    (ha : a + d ≤ N) (hb : b + d ≤ N) (hla : ordinarySeatCut W a) (hra : ordinarySeatCut W (a + d))
    (hlb : ordinarySeatCut W b) (hrb : ordinarySeatCut W (b + d))
    (hup : ∀ i j : Fin d, i ≤ j → (Gi * W * G).submatrix (strideWindow ha) (strideWindow ha) i j =
      (Gi * W * G).submatrix (strideWindow hb) (strideWindow hb) i j) :
    (Gi * W * G).submatrix (strideWindow ha) (strideWindow ha) =
      (Gi * W * G).submatrix (strideWindow hb) (strideWindow hb) := by
  have lower : ∀ (T : Matrix (Fin N) (Fin N) K) (q : ℕ → K),
      (∀ i j : Fin N, T i j = if j.val ≤ i.val then q (i.val - j.val) else 0) →
      ∀ i j, i < j → T i j = 0 := by
    intro T q hT i j hij
    rw [hT, if_neg]
    rw [Fin.lt_def] at hij
    omega
  have hHl := lower H p hHt
  have hGl := lower G g hGt
  have hGil := lower Gi gi hGit
  have wa := hW.window ha hHl hla hra
  have wb := hW.window hb hHl hlb hrb
  have hHw : H.submatrix (strideWindow ha) (strideWindow ha) =
      H.submatrix (strideWindow hb) (strideWindow hb) := toeplitz_matrix_window_eq hHt ha hb
  have hGw := toeplitz_matrix_window_eq hGt ha hb
  have hGiw := toeplitz_matrix_window_eq hGit ha hb
  have hwa := window_normalized ha hGil hGl hla hra
  have hwb := window_normalized hb hGil hGl hlb hrb
  -- the windows of `G` and `Gi` are inverse
  have e1 : ∀ {s : ℕ} (hs : s + d ≤ N),
      G.submatrix (strideWindow hs) (strideWindow hs) *
        Gi.submatrix (strideWindow hs) (strideWindow hs) = 1 := by
    intro s hs
    rw [← ordinary_window_product G Gi hs (seatCut_of_lower hGl _) (seatCut_of_lower hGil _), hGGi,
      one_window]
  have e2 : ∀ {s : ℕ} (hs : s + d ≤ N),
      Gi.submatrix (strideWindow hs) (strideWindow hs) *
        G.submatrix (strideWindow hs) (strideWindow hs) = 1 := by
    intro s hs
    rw [← ordinary_window_product Gi G hs (seatCut_of_lower hGil _) (seatCut_of_lower hGl _), hGiG,
      one_window]
  set Ga := G.submatrix (strideWindow ha) (strideWindow ha) with hGa
  set Gia := Gi.submatrix (strideWindow ha) (strideWindow ha) with hGia
  set Pa := W.submatrix (strideWindow ha) (strideWindow ha) with hPa
  set Pb := W.submatrix (strideWindow hb) (strideWindow hb) with hPb
  have hGb : G.submatrix (strideWindow hb) (strideWindow hb) = Ga := hGw.symm
  have hGib : Gi.submatrix (strideWindow hb) (strideWindow hb) = Gia := hGiw.symm
  rw [hwa] at hup ⊢
  rw [hwb, hGb, hGib] at hup ⊢
  -- recover the raw windows
  have hPaEq : Pa = Ga * (Gia * Pa * Ga) * Gia := by
    have := e1 ha
    have h2 := e2 ha
    calc Pa = (Ga * Gia) * Pa * (Ga * Gia) := by rw [this, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hPbEq : Pb = Ga * (Gia * Pb * Ga) * Gia := by
    have := e1 ha
    calc Pb = (Ga * Gia) * Pb * (Ga * Gia) := by rw [this, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hΔ : ∀ i j : Fin d, i ≤ j → Pa i j = Pb i j := by
    intro i j hij
    have hs := strict_lower_conj (A := Ga) (B := Gia) (Θ := Gia * Pa * Ga - Gia * Pb * Ga)
      (lower_window ha hGl) (lower_window ha hGil)
      (fun i j hij => by rw [Matrix.sub_apply, hup i j hij, sub_self]) i j hij
    have h3 : Ga * (Gia * Pa * Ga - Gia * Pb * Ga) * Gia = Pa - Pb := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      rw [← hPaEq, ← hPbEq]
    rw [h3, Matrix.sub_apply, sub_eq_zero] at hs
    exact hs
  have hsol := flag_reconstruction (lower_window ha hHl) wa
    (hHw ▸ wb) hΔ
  rw [hsol.1]

end SkewRestorationBash
