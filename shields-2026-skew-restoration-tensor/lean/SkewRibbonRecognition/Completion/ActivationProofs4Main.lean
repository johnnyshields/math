-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs4Main.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs4Main.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs4Main.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs4Values
import SkewRibbonRecognition.Completion.ActivationProofs4Sign
import SkewRibbonRecognition.Completion.ActivationProofs4Reindex

/-!
# `ph:ordinary-activation` on the value data of an ordinary source

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-activation` (`app:physical`):
`B 𝒢_Q = 𝒲 s_{Row₂ ∘_ω E} + (∂_{h_w} B) s_E²` at positive width, for an ordinary type-(a) source
given by its value data (`OrdVals`): the lists `B₊, C₊, B₋, C₋`, the period `r = Q`, the width `w`
and the phases `s`, `t`.

Sorry-free.
-/

namespace SkewRibbonRecognition

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {R F : Type*} [CommRing R] [Field F]

/-- The mark matrix `W`: `(h_{b_i - c_j})` bordered by the phase row `s` and column `t`. -/
def actMarkMat (hh : ℤ → R) (b c : ι → ℤ) (s t : ℤ) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R :=
  portMat hh b c s t

omit [DecidableEq ι] [DecidableEq κ] in
theorem D_intCast_mul (D : Derivation ℤ R R) (z : ℤ) (x : R) : D ((z : R) * x) = z * D x := by
  rw [Derivation.leibniz, Derivation.map_intCast, smul_zero, add_zero, smul_eq_mul]

/-- The derivative of a letter of the mark matrix is the indicator of the corner. -/
theorem OrdVals.markMat_deriv {b c : ι → ℤ} {b' c' : κ → ℤ} {r w s t : ℤ}
    (h : OrdVals b c b' c' r w s t) (hh : ℤ → R) (D : Derivation ℤ R R)
    (hD : ∀ k, D (hh k) = if k = w then 1 else 0) (rs cs : ι ⊕ Unit)
    (hrs : Sum.elim b (fun _ => s) rs = w) (hcs : Sum.elim c (fun _ => t) cs = 0)
    (x y : ι ⊕ Unit) : D (actMarkMat hh b c s t x y) = if x = rs ∧ y = cs then 1 else 0 := by
  have hs := h.hs
  have ht := h.ht
  unfold actMarkMat portMat
  simp only [Matrix.of_apply, hD]
  have hx : ∀ x : ι ⊕ Unit, Sum.elim b (fun _ => s) x ≤ w := fun x => by
    rcases x with i | ⟨⟩
    · exact (h.b_rng i).2
    · exact hs.2
  have hy : ∀ y : ι ⊕ Unit, 0 ≤ Sum.elim c (fun _ => t) y := fun y => by
    rcases y with j | ⟨⟩
    · exact (h.c_rng j).1
    · exact ht.1
  have hxi : Function.Injective (Sum.elim b (fun _ : Unit => s)) := by
    refine Function.Injective.sumElim h.b_inj (fun _ _ _ => Subsingleton.elim _ _) ?_
    intro i u hiu; exact h.b_ne i hiu
  have hyi : Function.Injective (Sum.elim c (fun _ : Unit => t)) := by
    refine Function.Injective.sumElim h.c_inj (fun _ _ _ => Subsingleton.elim _ _) ?_
    intro i u hiu; exact h.c_ne i hiu
  by_cases hxy : x = rs ∧ y = cs
  · obtain ⟨rfl, rfl⟩ := hxy
    simp [hrs, hcs]
  · rw [if_neg hxy, if_neg]
    intro heq
    apply hxy
    have h1 : Sum.elim b (fun _ : Unit => s) x = w := by have := hx x; have := hy y; omega
    have h2 : Sum.elim c (fun _ : Unit => t) y = 0 := by have := hx x; have := hy y; omega
    exact ⟨hxi (h1.trans hrs.symm), hyi (h2.trans hcs.symm)⟩

/-- The sorting sign `(-1)^{α+β}` of the mark: `α = #{i : b_i < s}`, `β = #{j : c_j < t}`. -/
def actMarkSign (b c : ι → ℤ) (s t : ℤ) : ℤ :=
  (-1) ^ ((Finset.univ.filter fun i => b i < s).card + (Finset.univ.filter fun j => c j < t).card)

/-- The contact minor `B = (-1)^{α+β} det JT(B₊, C₊)`. -/
def contactB (hh : ℤ → R) (b c : ι → ℤ) (s t : ℤ) : R :=
  (actMarkSign b c s t : R) * (Matrix.of fun i j => hh (b i - c j)).det

/-- The mark determinant `A = s_W = (-1)^{α+β} det (mark matrix)`. -/
def markA (hh : ℤ → R) (b c : ι → ℤ) (s t : ℤ) : R :=
  (actMarkSign b c s t : R) * (actMarkMat hh b c s t).det

/-- The Wronskian `𝒲 = B ∂A - A ∂B`. -/
def wronskian (D : Derivation ℤ R R) (B A : R) : R := B * D A - A * D B

/-- **`ph:ordinary-activation` on value data.**  The global scalar of the matrix `M` of the source
at the extreme coordinates satisfies `B 𝒢 = 𝒲 s_Z + (∂B) (det M)²`, `s_Z` the sorted determinant
of the two-copy diagram. -/
theorem ordinary_activation_values {b c : ι → ℤ} {b' c' : κ → ℤ} {r w s t : ℤ}
    (h : OrdVals b c b' c' r w s t) (hh : ℤ → R) (hneg : ∀ k < 0, hh k = 0)
    (D : Derivation ℤ R R) (hD : ∀ k, D (hh k) = if k = w then 1 else 0)
    (φ : R →+* F) (hφ : Function.Injective φ)
    (hH : φ (Matrix.of fun i j => hh (b i - c j)).det ≠ 0)
    (hP : φ (Matrix.of fun m n => hh (b' m - c' n)).det ≠ 0)
    (rs cs : ι ⊕ Unit) (hrs : Sum.elim b (fun _ => s) rs = w)
    (hcs : Sum.elim c (fun _ => t) cs = 0)
    {N : ℕ} (ξ ζ : Fin N → ℤ) (hξ : StrictAnti ξ) (hζ : StrictAnti ζ)
    (er ec : ZIx ι κ ≃ Fin N) (hr : ∀ x, ξ (er x) = zRowVal b b' r s x)
    (hc : ∀ y, ζ (ec y) = zColVal c c' r t y) :
    contactB hh b c s t *
        (adjugate (srcMat hh b c b' c' r s t) * srcRaised hh b c b' c' r s t *
          adjugate (srcMat hh b c b' c' r s t)) (colEmb cs) (rowEmb rs) =
      wronskian D (contactB hh b c s t) (markA hh b c s t) *
          (Matrix.of fun i j => hh (ξ i - ζ j)).det +
        D (contactB hh b c s t) * (srcMat hh b c b' c' r s t).det ^ 2 := by
  classical
  have hw := h.hw
  have hs := h.hs
  set M := srcMat hh b c b' c' r s t with hM
  set Kr := srcRaised hh b c b' c' r s t with hKr
  set H0 : Matrix ι ι R := Matrix.of fun i j => hh (b i - c j) with hH0
  have hBlk := h.ordBlocks hh φ hneg hH hP
  set MF := φ.mapMatrix M with hMF
  set KF := φ.mapMatrix Kr with hKF
  have hmark : markBlock MF = φ.mapMatrix H0 := by
    ext i j
    simp only [markBlock, hMF, hM, RingHom.mapMatrix_apply, Matrix.map_apply, srcMat,
      Matrix.of_apply, rowVal, colVal, Sum.elim_inl, hH0]
    congr 2; ring
  have hMAmark : (Matrix.of fun i j => actMarkMat hh b c s t (Sum.inl i) (Sum.inl j)) = H0 := by
    ext i j; rfl
  have hH' : φ (Matrix.of fun i j => actMarkMat hh b c s t (Sum.inl i) (Sum.inl j)).det ≠ 0 := by
    rw [hMAmark]; exact hH
  have hDm := h.markMat_deriv hh D hD rs cs hrs hcs
  have hW := wronskian_eq φ D (actMarkMat hh b c s t) rs cs hDm hH'
  have hDB := D_mark_det φ D (actMarkMat hh b c s t) rs cs hDm hH'
  rw [hMAmark] at hW hDB
  have hq : (fun i => MF (Sum.inl (Sum.inr i)) (Sum.inr ())) =
      fun i => φ (actMarkMat hh b c s t (Sum.inl i) (Sum.inr ())) := by
    funext i
    simp [hMF, hM, srcMat, rowVal, colVal, actMarkMat, portMat]
  have hp : (fun j => MF (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl j)))) =
      fun j => φ (actMarkMat hh b c s t (Sum.inr ()) (Sum.inl j)) := by
    funext j
    simp only [hMF, hM, RingHom.mapMatrix_apply, Matrix.map_apply, srcMat, Matrix.of_apply,
      rowVal, colVal, actMarkMat, portMat, Sum.elim_inl, Sum.elim_inr]
    congr 2; ring
  have hU := recU_colEmb hBlk cs
  have hV := recV_rowEmb hBlk rs
  rw [hmark, hq] at hU
  rw [hmark, hp] at hV
  have hG := G_core_all hBlk cs rs
  have hZ := det_mark_mul_zMat hBlk
  rw [h.twoCopyMat_eq hh φ hneg, hmark] at hZ
  -- the sorted determinant of the two-copy diagram
  have hzv : zValMat hh b c b' c' r s t = portMat hh (fun x => zRowVal b b' r s (Sum.inl x))
      (fun y => zColVal c c' r t (Sum.inl y)) (2 * r + s) t := by
    ext x y
    rcases x with x | ⟨⟩ <;> rcases y with y | ⟨⟩ <;> rfl
  have hρi : Function.Injective fun x : Jt ι κ ⊕ (ι ⊕ κ) => zRowVal b b' r s (Sum.inl x) :=
    fun x y hxy => Sum.inl_injective (h.zRow_inj hxy)
  have hκi : Function.Injective fun y : Jt ι κ ⊕ (ι ⊕ κ) => zColVal c c' r t (Sum.inl y) :=
    fun x y hxy => Sum.inl_injective (h.zCol_inj hxy)
  have hρ0 : (2 * r + s) ∉ Finset.univ.image fun x : Jt ι κ ⊕ (ι ⊕ κ) =>
      zRowVal b b' r s (Sum.inl x) := by
    intro hm
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hm
    have := h.zRow_inj (show zRowVal b b' r s (Sum.inl x) = zRowVal b b' r s (Sum.inr ()) from hx)
    cases this
  have hγ0 : t ∉ Finset.univ.image fun y : Jt ι κ ⊕ (ι ⊕ κ) => zColVal c c' r t (Sum.inl y) := by
    intro hm
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hm
    have := h.zCol_inj (show zColVal c c' r t (Sum.inl x) = zColVal c c' r t (Sum.inr ()) from hx)
    cases this
  have hsort := det_sorted_eq_portMat hh _ _ hρi hκi h.zVals_iff (2 * r + s) t hρ0 hγ0 ξ ζ hξ hζ
    er ec (fun x => by rw [hr]; rcases x with x | ⟨⟩ <;> rfl)
    (fun y => by rw [hc]; rcases y with y | ⟨⟩ <;> rfl)
  rw [h.count_row, h.count_col, ← hzv] at hsort
  have hε : (-1 : ℤ) ^ (2 * (Fintype.card ι + Fintype.card κ) +
      (Finset.univ.filter fun i => b i < s).card + (Finset.univ.filter fun j => c j < t).card) =
      actMarkSign b c s t := by
    unfold actMarkSign
    rw [add_assoc, pow_add, pow_mul]
    simp
  have hmapG : φ ((adjugate M * Kr * adjugate M) (colEmb cs) (rowEmb rs)) =
      (adjugate MF * KF * adjugate MF) (colEmb cs) (rowEmb rs) := by
    have : φ.mapMatrix (adjugate M * Kr * adjugate M) = adjugate MF * KF * adjugate MF := by
      simp only [map_mul, RingHom.map_adjugate, hMF, hKF]
    rw [← this]; rfl
  have hdetM : φ M.det = MF.det := RingHom.map_det φ M
  have hdetH0 : φ H0.det = (markBlock MF).det := by rw [hmark]; exact RingHom.map_det φ H0
  have hdetZ : φ (zValMat hh b c b' c' r s t).det = (φ.mapMatrix (zValMat hh b c b' c' r s t)).det :=
    RingHom.map_det φ _
  have key : H0.det * (adjugate M * Kr * adjugate M) (colEmb cs) (rowEmb rs) =
      (H0.det * D (actMarkMat hh b c s t).det - (actMarkMat hh b c s t).det * D H0.det) *
        (zValMat hh b c b' c' r s t).det + D H0.det * M.det ^ 2 := by
    apply hφ
    simp only [map_mul, map_add, map_sub, map_pow]
    simp only [map_mul, map_sub] at hW
    rw [hmapG, hG, hmark, hU, hV]
    have hdetH0' : (φ.mapMatrix H0).det = φ H0.det := (RingHom.map_det φ H0).symm
    have hdetZ' : (φ.mapMatrix (zValMat hh b c b' c' r s t)).det =
        φ (zValMat hh b c b' c' r s t).det := (RingHom.map_det φ _).symm
    rw [hdetH0', hdetZ'] at hZ
    have h4 : MF.det ^ 2 = φ M.det ^ 2 := by rw [hdetM]
    linear_combination (-(φ (zValMat hh b c b' c' r s t).det)) * hW +
      (-(φ H0.det * markU (φ.mapMatrix H0)
        (fun i => φ (actMarkMat hh b c s t (Sum.inl i) (Sum.inr ()))) cs *
        markV (φ.mapMatrix H0) (fun j => φ (actMarkMat hh b c s t (Sum.inr ()) (Sum.inl j))) rs)) * hZ +
      (φ H0.det * etaV (φ.mapMatrix H0)⁻¹ cs rs) * h4 + (-(φ M.det ^ 2)) * hDB
  have hsZ : (Matrix.of fun i j => hh (ξ i - ζ j)).det =
      (actMarkSign b c s t : R) * (zValMat hh b c b' c' r s t).det := by
    rw [hzv, hsort, ← hε]
    push_cast
    rfl
  have hsq : (actMarkSign b c s t : R) * (actMarkSign b c s t : R) = 1 := by
    rw [← Int.cast_mul]
    unfold actMarkSign
    rw [← mul_pow]
    simp
  unfold contactB markA wronskian
  rw [D_intCast_mul, D_intCast_mul, hsZ]
  linear_combination (actMarkSign b c s t : R) * key -
    ((actMarkSign b c s t : R) * ((H0.det * D (actMarkMat hh b c s t).det -
      (actMarkMat hh b c s t).det * D H0.det) * (zValMat hh b c b' c' r s t).det)) * hsq

end SkewRibbonRecognition
