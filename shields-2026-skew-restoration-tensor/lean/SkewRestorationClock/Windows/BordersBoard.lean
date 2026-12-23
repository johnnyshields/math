/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersBoard.lean (border matching and window readout)
import SkewRestorationClock.Windows.BordersMates
import SkewRestorationClock.Windows.BordersDeriv
import SkewRestorationClock.Operators.Bordered
import SkewRestorationClock.Operators.SelectionInv
import SkewRestorationClock.Operators.ChiDet

/-!
# The border boards as selections of `M_H`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`eq:borders`): the entry from `a_{i-1}` to `b_i` is the monic of the board `Z_i`, and its
reduced monic `χ = [z^m] V` is the Schur complement of the full square over the proper one.

For injective index lists `u, v : Fin n → Fin (m + 1)` selecting the proper rows and columns of a
board of `M_H`, `H = jtSeries`, `border_det_select` is the bordered determinant formula for the
selection with the border row `m` and the border column `0`:
`det F = (-1)^n det P · χ`.  For the window of a mate (`MateData.border_board`), `F` is the
bordered window and `P` the window of `Q`, so `χ · c_i = Z_i`.  `matched_G_small` and
`mates_G_small`: matched borders of two mates have products `G = U^* U` of the end inputs that agree
modulo `f` below degree `m - s`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon Matrix PowerSeries

section Select

variable {m n : ℕ} (u v : Fin n → Fin (m + 1))

/-- The selected proper square of `M_H`. -/
noncomputable def properSel : Matrix (Fin n) (Fin n) LambdaField :=
  Matrix.of fun i j => mulMat m jtSeries (u i) (v j)

/-- The full square: border row `m` first, border column `0` last. -/
noncomputable def fullSel : Matrix (Fin (n + 1)) (Fin (n + 1)) LambdaField :=
  Matrix.of fun i j => mulMat m jtSeries (Fin.cons (α := fun _ => Fin (m + 1)) (Fin.last m) u i)
    (Fin.snoc (α := fun _ => Fin (m + 1)) v 0 j)

theorem fullSel_submatrix : (fullSel u v).submatrix Fin.succ Fin.castSucc = properSel u v := by
  ext i j
  simp [fullSel, properSel]

variable {u v}

/-- **The bordered determinant of a selection**: `det F = (-1)^n det P · χ`, `χ` the Schur
complement `borderChi` of the padded inverse of the selected square. -/
theorem border_det_select (hu : Function.Injective u) (hv : Function.Injective v)
    (hdet : (properSel u v).det ≠ 0) :
    (fullSel u v).det = (-1) ^ n * (properSel u v).det *
      borderChi (mulMat m jtSeries) (paddedInv (mulMat m jtSeries) (selectEquiv u v hu hv)) 0
        (Fin.last m) := by
  have hP : IsUnit ((fullSel u v).submatrix Fin.succ Fin.castSucc).det := by
    rw [fullSel_submatrix]; exact isUnit_iff_ne_zero.2 hdet
  have hsq : (squareOf (mulMat m jtSeries) (selectEquiv u v hu hv)).det ≠ 0 := by
    rw [det_squareOf_selectEquiv]; exact hdet
  have hL := isPaddedInverse_paddedInv (mulMat m jtSeries) (selectEquiv u v hu hv) hsq
  rw [det_bordered (fullSel u v) hP, fullSel_submatrix]
  congr 1
  unfold borderChi
  have h1 : (fullSel u v) 0 (Fin.last n) = mulMat m jtSeries (Fin.last m) 0 := by
    simp [fullSel]
  rw [h1]
  congr 1
  simp only [dotProduct, Matrix.mulVec]
  rw [sum_over_selection u v hu hv (paddedInv (mulMat m jtSeries) (selectEquiv u v hu hv))
    hL.row_eq_zero hL.col_eq_zero (fun c => mulMat m jtSeries (Fin.last m) c)
    (fun i => mulMat m jtSeries i 0)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (fullSel u v) 0 j.castSucc = mulMat m jtSeries (Fin.last m) (v j) := by
    simp only [fullSel, Matrix.of_apply, Fin.cons_zero, Fin.snoc_castSucc]
  rw [hj]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have := paddedInv_apply_select (mulMat m jtSeries) u v hu hv j i
  have hi : (fullSel u v) i.succ (Fin.last n) = mulMat m jtSeries (u i) 0 := by
    simp only [fullSel, Matrix.of_apply, Fin.cons_succ, Fin.snoc_last]
  rw [this, hi]
  rfl

end Select

section Rot

theorem det_rot {R : Type*} [CommRing R] {n : ℕ} (S : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    (S.submatrix (finRotate (n + 1)).symm (finRotate (n + 1))).det = S.det := by
  have h : S.submatrix (finRotate (n + 1)).symm (finRotate (n + 1)) =
      (S.submatrix (finRotate (n + 1)).symm id).submatrix id (finRotate (n + 1)) := by
    ext i j; rfl
  have hsq : ∀ u : ℤˣ, ((u : ℤ) : R) * ((u : ℤ) : R) = 1 := fun u => by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  rw [h, Matrix.det_permute', Matrix.det_permute, Equiv.Perm.sign_symm, ← mul_assoc, hsq, one_mul]

end Rot

section Window

variable {n m : ℕ} (rW cW : Fin n → ℕ) (e a : ℕ)

/-- The row `x` of a window shifted by `a`, as an index of `Fin (m + 1)`. -/
def shiftIdx (m x a : ℕ) (h : x - a ≤ m) : Fin (m + 1) := ⟨x - a, Nat.lt_succ_of_le h⟩

theorem shiftIdx_val (m x a : ℕ) (h : x - a ≤ m) : (shiftIdx m x a h : ℕ) = x - a := rfl

/-- The rows of the window board, as indices of `Fin (m + 1)`. -/
def winU (hr : ∀ i, rW i - a ≤ m) : Fin n → Fin (m + 1) := fun i => shiftIdx m (rW i) a (hr i)

/-- The columns of the window board, as indices of `Fin (m + 1)`. -/
def winV (hc : ∀ i, cW i - a ≤ m) : Fin n → Fin (m + 1) := fun i => shiftIdx m (cW i) a (hc i)

variable {rW cW e a}

theorem winU_injective (hr : StrictMono rW) (h1 : ∀ i, a ≤ rW i) (hr' : ∀ i, rW i - a ≤ m) :
    Function.Injective (winU rW a hr') := by
  intro i j hij
  have := congrArg Fin.val hij
  simp only [winU, shiftIdx_val] at this
  exact hr.injective (by have := h1 i; have := h1 j; omega)

theorem winV_injective (hc : StrictMono cW) (h1 : ∀ i, a ≤ cW i) (hc' : ∀ i, cW i - a ≤ m) :
    Function.Injective (winV cW a hc') := by
  intro i j hij
  have := congrArg Fin.val hij
  simp only [winV, shiftIdx_val] at this
  exact hc.injective (by have := h1 i; have := h1 j; omega)

theorem properSel_eq (h1 : ∀ i, a ≤ rW i) (h2 : ∀ j, a ≤ cW j) (hr' : ∀ i, rW i - a ≤ m)
    (hc' : ∀ i, cW i - a ≤ m) :
    properSel (winU rW a hr') (winV cW a hc') =
      (Matrix.of fun i j => toep (rW i) (cW j)).map (algebraMap Lambda LambdaField) := by
  ext i j
  simp only [properSel, Matrix.of_apply, Matrix.map_apply, mulMat_jt_apply, winU, winV,
    shiftIdx_val, toep]
  congr 2
  have := h1 i
  have := h2 j
  omega

theorem fullSel_eq (hm : e - a = m) (hae : a ≤ e) (h1 : ∀ i, a ≤ rW i) (h2 : ∀ j, a ≤ cW j)
    (hr' : ∀ i, rW i - a ≤ m) (hc' : ∀ i, cW i - a ≤ m) :
    fullSel (winU rW a hr') (winV cW a hc') =
      (Matrix.of fun (i j : Fin (n + 1)) => toep (Fin.cons (α := fun _ => ℕ) e rW i)
        (Fin.snoc (α := fun _ => ℕ) cW a j)).map (algebraMap Lambda LambdaField) := by
  ext i j
  simp only [fullSel, Matrix.of_apply, Matrix.map_apply, mulMat_jt_apply, toep]
  congr 2
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.lastCases with
    | last => simp; omega
    | cast j =>
      simp only [Fin.cons_zero, Fin.snoc_castSucc, winV, shiftIdx_val, Fin.val_last]
      have := h2 j
      omega
  | succ i =>
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.cons_succ, Fin.snoc_last, winU, shiftIdx_val, Fin.val_zero]
      have := h1 i
      omega
    | cast j =>
      simp only [Fin.cons_succ, Fin.snoc_castSucc, winU, winV, shiftIdx_val]
      have := h1 i
      have := h2 j
      omega

theorem finRotate_castSucc' (i : Fin n) : finRotate (n + 1) i.castSucc = i.succ := by
  rw [finRotate_apply, Fin.coeSucc_eq_succ]

theorem cons_snoc_eq_submatrix {R : Type*} [CommRing R] (T : ℕ → ℕ → R) (rW cW : Fin n → ℕ)
    (e a : ℕ) :
    (Matrix.of fun (i j : Fin (n + 1)) => T (Fin.cons (α := fun _ => ℕ) e rW i)
        (Fin.snoc (α := fun _ => ℕ) cW a j)) =
      (Matrix.of fun (i j : Fin (n + 1)) => T (Fin.snoc (α := fun _ => ℕ) rW e i)
        (Fin.cons (α := fun _ => ℕ) a cW j)).submatrix (finRotate (n + 1)).symm
          (finRotate (n + 1)) := by
  ext i j
  simp only [Matrix.of_apply, Matrix.submatrix_apply]
  congr 1
  · induction i using Fin.cases with
    | zero =>
      have : (finRotate (n + 1)).symm 0 = Fin.last n := by
        rw [Equiv.symm_apply_eq, finRotate_last]
      simp [this]
    | succ i =>
      have : (finRotate (n + 1)).symm i.succ = i.castSucc := by
        rw [Equiv.symm_apply_eq, finRotate_castSucc']
      simp [this]
  · induction j using Fin.lastCases with
    | last => simp
    | cast j => simp

/-- **The determinant of the border board**: `χ · c = Z` for the bordered window. -/
theorem window_det {W W' : Finset ℕ} {n m : ℕ} (hW : W.card = n) (hW' : W'.card = n) {e a : ℕ}
    (hm : e - a = m) (hae : a ≤ e) (h1 : ∀ w ∈ W, a ≤ w) (h1' : ∀ w ∈ W', a ≤ w)
    (h2 : ∀ w ∈ W, w < e) (h2' : ∀ w ∈ W', w ≤ e) (hb : ∀ w ∈ W', a < w)
    (hne : bd toep W W' ≠ 0) :
    ∃ L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField, ∃ C I : Finset (Fin (m + 1)),
      IsPaddedInverse (mulMat m jtSeries) L C I ∧
      algebraMap Lambda LambdaField (bd toep (insert e W) (insert a W')) =
        (-1) ^ n * algebraMap Lambda LambdaField (bd toep W W') *
          coeff m (valueV m L jtSeries) := by
  set rW : Fin n → ℕ := fun i => W.orderEmbOfFin hW i with hrW
  set cW : Fin n → ℕ := fun i => W'.orderEmbOfFin hW' i with hcW
  have hrmem : ∀ i, rW i ∈ W := fun i => Finset.orderEmbOfFin_mem W hW i
  have hcmem : ∀ i, cW i ∈ W' := fun i => Finset.orderEmbOfFin_mem W' hW' i
  have hr1 : ∀ i, a ≤ rW i := fun i => h1 _ (hrmem i)
  have hc1 : ∀ i, a ≤ cW i := fun i => h1' _ (hcmem i)
  have hr' : ∀ i, rW i - a ≤ m := fun i => by have := h2 _ (hrmem i); omega
  have hc' : ∀ i, cW i - a ≤ m := fun i => by have := h2' _ (hcmem i); omega
  have hrmono : StrictMono rW := (W.orderEmbOfFin hW).strictMono
  have hcmono : StrictMono cW := (W'.orderEmbOfFin hW').strictMono
  have hu := winU_injective hrmono hr1 hr'
  have hv := winV_injective hcmono hc1 hc'
  have hP : properSel (winU rW a hr') (winV cW a hc') =
      (Matrix.of fun i j => toep (rW i) (cW j)).map (algebraMap Lambda LambdaField) :=
    properSel_eq hr1 hc1 hr' hc'
  have hPdet : (properSel (winU rW a hr') (winV cW a hc')).det =
      algebraMap Lambda LambdaField (bd toep W W') := by
    rw [hP, ← RingHom.mapMatrix_apply, ← RingHom.map_det, bd_eq_det toep hW hW']
  have hdet : (properSel (winU rW a hr') (winV cW a hc')).det ≠ 0 := by
    rw [hPdet]
    exact fun h => hne ((IsFractionRing.injective Lambda LambdaField) (h.trans (map_zero _).symm))
  have hF : fullSel (winU rW a hr') (winV cW a hc') =
      (Matrix.of fun (i j : Fin (n + 1)) => toep (Fin.cons (α := fun _ => ℕ) e rW i)
        (Fin.snoc (α := fun _ => ℕ) cW a j)).map (algebraMap Lambda LambdaField) :=
    fullSel_eq hm hae hr1 hc1 hr' hc'
  have hFdet : (fullSel (winU rW a hr') (winV cW a hc')).det =
      algebraMap Lambda LambdaField (bd toep (insert e W) (insert a W')) := by
    rw [hF, ← RingHom.mapMatrix_apply, ← RingHom.map_det, cons_snoc_eq_submatrix, det_rot,
      bd_border_eq_det hW hW' h2 hb]
  have hsq : (squareOf (mulMat m jtSeries) (selectEquiv (winU rW a hr') (winV cW a hc') hu hv)).det
      ≠ 0 := by
    rw [det_squareOf_selectEquiv]; exact hdet
  refine ⟨paddedInv (mulMat m jtSeries) (selectEquiv (winU rW a hr') (winV cW a hc') hu hv),
    Finset.univ.image (winV cW a hc'), Finset.univ.image (winU rW a hr'),
    isPaddedInverse_paddedInv _ _ hsq, ?_⟩
  have := border_det_select hu hv hdet
  rw [hFdet, hPdet, borderChi_eq_coeff] at this
  exact this

end Window

section Matched

open Finset

variable {f : Lambda} {s : ℕ}

theorem MateData.zMinor_eq (D : MateData f s) {i : ℕ} (hi : i ≤ D.r) :
    zMinor toep D.Qr D.Qc D.a D.e i =
      bd toep (insert (D.e i) (window D.Qr (D.a i) (D.e i + 1)))
        (insert (D.a i) (window D.Qc (D.a i) (D.e i + 1))) := by
  have hlt := D.a_lt_e hi
  unfold zMinor
  rw [window_insert_row hlt.le, window_insert_col hlt.le]

/-- The border `i` of a mate is a board of `M_H` of span `m = e_i - a_i`, with
`χ · c_i = Z_i`. -/
theorem MateData.border_board (D : MateData f s) {i : ℕ} (hi : i ≤ D.r) {m : ℕ}
    (hm : D.e i - D.a i = m) :
    ∃ L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField, ∃ C I : Finset (Fin (m + 1)),
      IsPaddedInverse (mulMat m jtSeries) L C I ∧
      coeff m (valueV m L jtSeries) * algebraMap Lambda LambdaField (D.cof i) =
        algebraMap Lambda LambdaField (zMinor toep D.Qr D.Qc D.a D.e i) := by
  have hlt := D.a_lt_e hi
  have hei : D.e i ∉ D.Qr := D.data.e_not_mem i hi
  have hai : D.a i ∉ D.Qc := D.data.a_not_mem i hi
  have hinner : innerMinor toep D.Qr D.Qc D.a D.e i ≠ 0 := fun h =>
    D.inner_ne i hi (h ▸ Ideal.zero_mem _)
  have he : ∀ w ∈ window D.Qr (D.a i) (D.e i + 1), w < D.e i := by
    intro w hw
    simp only [window, above, mem_filter] at hw
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hw.2) with h | h
    · exact h
    · exact absurd (h ▸ hw.1.1) hei
  have ha : ∀ w ∈ window D.Qc (D.a i) (D.e i + 1), D.a i < w := by
    intro w hw
    simp only [window, above, mem_filter] at hw
    rcases lt_or_eq_of_le hw.1.2 with h | h
    · exact h
    · exact absurd (h ▸ hw.1.1) hai
  obtain ⟨L, C, I, hL, hdet⟩ := window_det (W := window D.Qr (D.a i) (D.e i + 1))
    (W' := window D.Qc (D.a i) (D.e i + 1)) rfl (D.window_card_eq hi).symm hm hlt.le
    (fun w hw => by simp only [window, above, mem_filter] at hw; exact hw.1.2)
    (fun w hw => by simp only [window, above, mem_filter] at hw; exact hw.1.2) he
    (fun w hw => by
      simp only [window, above, mem_filter] at hw; exact Nat.lt_succ_iff.1 hw.2) ha hinner
  refine ⟨L, C, I, hL, ?_⟩
  rw [D.zMinor_eq hi, hdet]
  unfold MateData.cof innerMinor
  simp only [map_mul, map_pow, map_neg, map_one]
  ring

/-- **Matched borders have equal end-input products modulo `f`.**  If the borders `i` of a mate and
`j` of another have the same span `m` and the same reduced monic modulo `f`, their boards of `M_H`
have products `G = U^* U` of the end inputs that agree modulo `f` in every degree `d < m` with
`m - d` above every letter of `f`. -/
theorem matched_G_small (hf : Prime f) (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s) (D₁ D₂ : MateData f s)
    {i j : ℕ} (hi : i ≤ D₁.r) (hj : j ≤ D₂.r)
    (hrel : Border.Related f (D₁.border i) (D₂.border j)) {m : ℕ} (hm₁ : D₁.e i - D₁.a i = m)
    (hm₂ : D₂.e j - D₂.a j = m) :
    ∃ (L₁ L₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (C₁ I₁ C₂ I₂ : Finset (Fin (m + 1))),
      IsPaddedInverse (mulMat m jtSeries) L₁ C₁ I₁ ∧ IsPaddedInverse (mulMat m jtSeries) L₂ C₂ I₂ ∧
      ∀ d, d < m → s < m - d →
        FSmall f (coeff d (gOf m jtSeries L₁) - coeff d (gOf m jtSeries L₂)) := by
  obtain ⟨L₁, C₁, I₁, hL₁, h₁⟩ := D₁.border_board hi hm₁
  obtain ⟨L₂, C₂, I₂, hL₂, h₂⟩ := D₂.border_board hj hm₂
  refine ⟨L₁, L₂, C₁, I₁, C₂, I₂, hL₁, hL₂, fun d hd hds => ?_⟩
  refine gOf_small hf hfs hL₁ hL₂ ?_ hd hds
  have hv₁ := D₁.valid_border hfs hi
  have hv₂ := D₂.valid_border hfs hj
  have hc₁ : D₁.cof i ∉ Ideal.span {f} := hv₁.c_ne
  have hc₂ : D₂.cof j ∉ Ideal.span {f} := hv₂.c_ne
  have hprime : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).2 hf
  have hform₁ : zMinor toep D₁.Qr D₁.Qc D₁.a D₁.e i =
      D₁.cof i * MvPolynomial.X (D₁.top i) + D₁.rest i :=
    (D₁.form_border i).symm
  have hform₂ : zMinor toep D₂.Qr D₂.Qc D₂.a D₂.e j =
      D₂.cof j * MvPolynomial.X (D₂.top j) + D₂.rest j :=
    (D₂.form_border j).symm
  have htop : D₁.top i = D₂.top j := hrel.1
  rw [hform₁] at h₁
  rw [hform₂, ← htop] at h₂
  refine ⟨D₁.rest i * D₂.cof j - D₂.rest j * D₁.cof i, D₁.cof i * D₂.cof j, hrel.2,
    fun h => (hprime.mem_or_mem h).elim hc₁ hc₂, ?_⟩
  simp only [map_add, map_mul, map_sub] at h₁ h₂ ⊢
  linear_combination (algebraMap Lambda LambdaField (D₂.cof j)) * h₁ -
    (algebraMap Lambda LambdaField (D₁.cof i)) * h₂

theorem rel_right_exists {α β : Type*} {r : α → β → Prop} {S : Multiset α} {T : Multiset β}
    (h : Multiset.Rel r S T) {b : β} (hb : b ∈ T) : ∃ a ∈ S, r a b := by
  induction h with
  | zero => exact absurd hb (Multiset.notMem_zero _)
  | cons hab hrest ih =>
    rename_i a' b' as bs
    rcases Multiset.mem_cons.1 hb with rfl | hb'
    · exact ⟨a', Multiset.mem_cons_self _ _, hab⟩
    · obtain ⟨a, ha, hr⟩ := ih hb'
      exact ⟨a, Multiset.mem_cons_of_mem ha, hr⟩

/-- **Every border of the second mate has a matched border of the first with equal end-input
products modulo `f`.** -/
theorem mates_G_small (hf : Prime f) (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s) (D₁ D₂ : MateData f s)
    (hrel : Multiset.Rel (Border.Related f) D₁.borders D₂.borders) {j : ℕ} (hj : j ≤ D₂.r) :
    ∃ i ≤ D₁.r, ∃ m : ℕ, D₁.e i - D₁.a i = m ∧ D₂.e j - D₂.a j = m ∧
      ∃ (L₁ L₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
        (C₁ I₁ C₂ I₂ : Finset (Fin (m + 1))),
        IsPaddedInverse (mulMat m jtSeries) L₁ C₁ I₁ ∧
        IsPaddedInverse (mulMat m jtSeries) L₂ C₂ I₂ ∧
        ∀ d, d < m → s < m - d →
          FSmall f (coeff d (gOf m jtSeries L₁) - coeff d (gOf m jtSeries L₂)) := by
  have hmem : D₂.border j ∈ D₂.borders :=
    Multiset.mem_map.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩
  obtain ⟨t, ht, hr⟩ := rel_right_exists hrel hmem
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 ht
  have hi' : i ≤ D₁.r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have htop : D₁.top i = D₂.top j := hr.1
  have hm : D₁.e i - D₁.a i = D₂.e j - D₂.a j := by
    rw [← D₁.top_coe hi', ← D₂.top_coe hj, htop]
  obtain ⟨L₁, L₂, C₁, I₁, C₂, I₂, h1, h2, h3⟩ :=
    matched_G_small hf hfs D₁ D₂ hi' hj hr rfl hm.symm
  exact ⟨i, hi', _, rfl, hm.symm, L₁, L₂, C₁, I₁, C₂, I₂, h1, h2, h3⟩

end Matched

end SkewRestorationClock.Windows
