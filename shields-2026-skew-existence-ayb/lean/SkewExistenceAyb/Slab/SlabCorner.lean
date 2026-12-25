/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CoreA.SlabCorner

/-!
# The surviving corner on the individual kernels

`lem:slab-corner` on two windows of two words.  A window is the set of positions `s + 1, …, s + n`
between two separations of the proper inverse (actual cuts, or the ends of the word).  With common
lower units on the window, if the two individual kernels agree on the visible entries except at
corners `(x, x + c)` with `x` in one class modulo `D`, then:

* a difference at `(i, j)` requires a corner with `j - c ≤ x ≤ i`;
* at `0 ≤ i - j + c < D` that corner is unique and `eq:corner-factor` holds;
* without any corner difference the two windows carry the same masks.
-/

namespace SkewExistenceAyb.Slab

open SkewGluing SkewRestorationClock.Words Finset Matrix
open PowerSeries (coeff)

/-! ### Linear algebra -/

section LinearAlgebra

variable {F : Type*} [Field F] {n k : ℕ}

/-- A matrix of rank at most `k` with an invertible `k × k` submatrix is recovered from the rows
and columns of that submatrix. -/
lemma eq_of_rank_le (M : Matrix (Fin n) (Fin n) F) (X Y : Fin k → Fin n) (hr : M.rank ≤ k)
    (hW : (M.submatrix X Y).det ≠ 0) (i j : Fin n) :
    M i j = ∑ l, ∑ m, M i (Y l) * (M.submatrix X Y)⁻¹ l m * M (X m) j := by
  set W := M.submatrix X Y with hWdef
  have hu : IsUnit W.det := isUnit_iff_ne_zero.2 hW
  have := W.invertibleOfIsUnitDet hu
  set X' : Fin k ⊕ Fin 1 → Fin n := Sum.elim X fun _ => i with hX'
  set Y' : Fin k ⊕ Fin 1 → Fin n := Sum.elim Y fun _ => j with hY'
  have hblock : M.submatrix X' Y' = fromBlocks W (of fun a (_ : Fin 1) => M (X a) j)
      (of fun (_ : Fin 1) b => M i (Y b)) (of fun _ _ => M i j) := by
    ext a b
    rcases a with a | a <;> rcases b with b | b <;> rfl
  have hdet : (M.submatrix X' Y').det = 0 := by
    by_contra h
    have h1 := rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h))
    have h2 := rank_submatrix_le M X' Y'
    rw [h1, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h2
    omega
  rw [hblock, det_fromBlocks₁₁, det_fin_one, invOf_eq_nonsing_inv] at hdet
  have h0 := (mul_eq_zero.1 hdet).resolve_left hW
  rw [Matrix.sub_apply, sub_eq_zero] at h0
  refine h0.trans ?_
  simp only [mul_apply, of_apply, sum_mul]
  rw [sum_comm]

/-- **The surviving corners.**  `M` has rank at most the number of corners, its visible entries
vanish outside the corners `(x, x + c)`, and corners are more than `c` apart.  Then `M i j` is a
sum over pairs of corners between `j - c` and `i`. -/
theorem corner_expansion (M : Matrix (Fin n) (Fin n) F) (X Y : Fin k → Fin n) {c : ℕ}
    (hX : StrictMono X) (hY : ∀ l, (Y l : ℕ) = X l + c)
    (vis : ∀ i j : Fin n, i ≤ j → M i j ≠ 0 → ∃ l, i = X l ∧ j = Y l)
    (nz : ∀ l, M (X l) (Y l) ≠ 0) (hr : M.rank ≤ k) :
    ∃ V : Matrix (Fin k) (Fin k) F,
      (∀ i j, M i j = ∑ l, ∑ m, M i (Y l) * V l m * M (X m) j) ∧
      (∀ l m, l < m → V l m = 0) ∧ (∀ l, V l l = (M (X l) (Y l))⁻¹) := by
  set W := M.submatrix X Y with hWdef
  have hlow : W.BlockTriangular OrderDual.toDual := by
    intro a b hab
    replace hab : a < b := hab
    by_contra h
    have h1 : (X a : ℕ) < X b := hX hab
    obtain ⟨l, h2, h3⟩ := vis (X a) (Y b) (by
      rw [Fin.le_def, hY]
      omega) h
    have h4 := hY b
    have h5 := hY l
    rw [← h3, h4] at h5
    rw [← h2] at h5
    omega
  have hdet : W.det ≠ 0 := by
    rw [det_of_isLowerTriangular W hlow]
    exact prod_ne_zero_iff.2 fun l _ => nz l
  have hu : IsUnit W.det := isUnit_iff_ne_zero.2 hdet
  have := W.invertibleOfIsUnitDet hu
  have hinv : W⁻¹.BlockTriangular OrderDual.toDual := blockTriangular_inv_of_blockTriangular hlow
  have hupper : ∀ l m, l < m → W⁻¹ l m = 0 := fun l m h => hinv h
  refine ⟨W⁻¹, eq_of_rank_le M X Y hr hdet, hupper, fun l => ?_⟩
  have h1 : (W * W⁻¹) l l = 1 := by rw [mul_nonsing_inv _ hu, one_apply_eq]
  rw [mul_apply, sum_eq_single l] at h1
  · exact eq_inv_of_mul_eq_one_right h1
  · intro m _ hm
    rcases lt_or_gt_of_ne hm with h | h
    · rw [hupper m l h, mul_zero]
    · have : W l m = 0 := hlow h
      rw [this, zero_mul]
  · exact fun h => absurd (mem_univ l) h

end LinearAlgebra

/-! ### Windows of a word -/

variable {N n s : ℕ} {A : Diagram}

/-- The proper inverse does not link positions through `p` with positions after `p`. -/
def Sep (hA : IsConnectedSkew A) (hN : span A = N) (p : ℕ) : Prop :=
  ∀ y x : Fin (N + 1), y.val ≤ p → p < x.val → lM hA hN y x = 0

lemma sep_of_isCut (hA : IsConnectedSkew A) (hN : span A = N) {p : ℕ} (h : IsCut A p) :
    Sep hA hN p := fun _ _ hy hx => lM_eq_zero_of_cut hA hN h hy hx

lemma sep_zero (hA : IsConnectedSkew A) (hN : span A = N) : Sep hA hN 0 :=
  fun y x hy _ => (isProperInv_lM hA hN).row_eq_zero (fun h => h.2 (by omega)) x

lemma sep_end (hA : IsConnectedSkew A) (hN : span A = N) : Sep hA hN N :=
  fun _ x _ hx => absurd x.isLt (by omega)

/-- A window: the positions `s + 1, …, s + n` between two separations. -/
structure Window (hA : IsConnectedSkew A) (hN : span A = N) (s n : ℕ) : Prop where
  le : s + n ≤ N
  left : Sep hA hN s
  right : Sep hA hN (s + n)

/-- The position `s + 1 + i` of the word. -/
def pos {hA : IsConnectedSkew A} {hN : span A = N} (w : Window hA hN s n) (i : Fin n) :
    Fin (N + 1) :=
  ⟨s + 1 + i, by have := w.le; have := i.isLt; omega⟩

@[simp] lemma pos_val {hA : IsConnectedSkew A} {hN : span A = N} (w : Window hA hN s n)
    (i : Fin n) : (pos w i).val = s + 1 + i := rfl

/-- A sum supported on the window. -/
lemma sum_window {hA : IsConnectedSkew A} {hN : span A = N} (w : Window hA hN s n)
    (g : Fin (N + 1) → HField) (hg : ∀ q : Fin (N + 1), q.val ≤ s ∨ s + n < q.val → g q = 0) :
    ∑ q, g q = ∑ p, g (pos w p) := by
  symm
  refine Fintype.sum_of_injective (pos w) (fun a b h => ?_) _ g (fun q hq => ?_) fun _ => rfl
  · have h' := congrArg Fin.val h
    simp only [pos_val] at h'
    exact Fin.ext (by omega)
  · refine hg q ?_
    by_contra h
    push Not at h
    exact hq ⟨⟨q.val - s - 1, by omega⟩, Fin.ext (by simp only [pos_val]; omega)⟩

/-- The lower triangular matrix of a power series on a window. -/
noncomputable def lower (n : ℕ) (f : PowerSeries HField) : Matrix (Fin n) (Fin n) HField :=
  of fun i j => if j.val ≤ i.val then coeff (i.val - j.val) f else 0

/-- The proper inverse on a window. -/
noncomputable def wL {hA : IsConnectedSkew A} {hN : span A = N} (w : Window hA hN s n) :
    Matrix (Fin n) (Fin n) HField :=
  (lM hA hN).submatrix (pos w) (pos w)

open Classical in
/-- The input mask of a window. -/
noncomputable def wS {hA : IsConnectedSkew A} {hN : span A = N} (w : Window hA hN s n) :
    Finset (Fin n) :=
  univ.filter fun i => (pos w i).val ∈ boundaryY A

open Classical in
/-- The output mask of a window. -/
noncomputable def wP {hA : IsConnectedSkew A} {hN : span A = N} (w : Window hA hN s n) :
    Finset (Fin n) :=
  univ.filter fun i => (pos w i).val ∈ boundaryX A ∧ (pos w i).val ≠ N

/-- The individual kernel on a window, in output coordinates. -/
noncomputable def wK {hA : IsConnectedSkew A} {hN : span A = N} (w : Window hA hN s n) :
    Matrix (Fin n) (Fin n) HField :=
  of fun i j => ent (cM hA hN) (s + 1 + i) (N - (s + 1 + j))

/-- **The window square.**  The proper inverse on a window is the padded inverse of the weak
square of its two masks. -/
theorem isPaddedInverse_window {hA : IsConnectedSkew A} {hN : span A = N}
    (w : Window hA hN s n) : IsPaddedInverse (lower n hS) (wS w) (wP w) (wL w) := by
  have h := isProperInv_lM hA hN
  have hmemS : ∀ i, i ∈ wS w ↔ (pos w i).val ∈ boundaryY A := fun i => by
    unfold wS
    rw [mem_filter]
    exact and_iff_right (mem_univ i)
  have hmemP : ∀ i, i ∈ wP w ↔ (pos w i).val ∈ boundaryX A ∧ (pos w i).val ≠ N := fun i => by
    unfold wP
    rw [mem_filter]
    exact and_iff_right (mem_univ i)
  have htoep : ∀ a b : Fin n, lower n hS a b = toep N hS (pos w a) (pos w b) := by
    intro a b
    simp only [lower, toep, of_apply, pos_val]
    refine if_congr (by rw [Fin.le_def, pos_val, pos_val]; omega) ?_ rfl
    congr 2
    omega
  have h0 : ∀ q q' : Fin (N + 1), q.val < q'.val → toep N hS q q' = 0 := fun q q' hq => by
    simp only [toep, of_apply]
    exact ite_eq_right (by omega)
  have one_iff : ∀ a b : Fin n, (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) (pos w a) (pos w b)
      = if a = b then 1 else 0 := by
    intro a b
    rw [one_apply]
    refine if_congr ⟨fun e => ?_, fun e => by rw [e]⟩ rfl rfl
    have := congrArg Fin.val e
    simp only [pos_val] at this
    exact Fin.ext (by omega)
  refine ⟨fun x y hxy => ?_, fun x hx x' hx' => ?_, fun y hy y' hy' => ?_⟩
  · have := h.support _ _ hxy
    exact ⟨(hmemS x).2 this.1.1, (hmemP y).2 this.2⟩
  · have hne : ∀ a : Fin n, (pos w a).val ≠ 0 := fun a => by simp only [pos_val]; omega
    rw [← one_iff, ← h.left _ _ ((hmemS x).1 hx) (hne x) ((hmemS x').1 hx') (hne x'), mul_apply,
      mul_apply, sum_window w]
    · exact sum_congr rfl fun p _ => by rw [htoep]; rfl
    · rintro q (hq | hq)
      · rw [h0 q _ (by simp only [pos_val]; omega), mul_zero]
      · rw [w.right _ q (by have := x.isLt; simp only [pos_val]; omega) hq, zero_mul]
  · have hy1 := (hmemP y).1 hy
    have hy2 := (hmemP y').1 hy'
    rw [← one_iff, ← h.right _ _ hy1.1 hy1.2 hy2.1 hy2.2, mul_apply, mul_apply, sum_window w]
    · exact sum_congr rfl fun p _ => by rw [htoep]; rfl
    · rintro q (hq | hq)
      · rw [w.left q _ hq (by simp only [pos_val]; omega), mul_zero]
      · rw [h0 _ q (by have := y.isLt; simp only [pos_val]; omega), zero_mul]

/-- `eq:individual` on a window: the units and the proper inverse restrict. -/
theorem wK_eq {hA : IsConnectedSkew A} {hN : span A = N} (w : Window hA hN s n) :
    wK w = -(lower n (uS hA)⁻¹ * wL w * lower n (uS (isConnectedSkew_rotate hA))⁻¹) := by
  have hle := w.le
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  rw [wK, of_apply, ent_of_lt _ (by omega) (by omega), cM_eq hA hN, Matrix.neg_apply,
    Matrix.neg_apply, submatrix_apply, id_eq]
  have hrev : (⟨N - (s + 1 + j), by omega⟩ : Fin (N + 1)).rev = pos w j :=
    Fin.ext (by simp only [Fin.val_rev, pos_val]; omega)
  have hpi : (⟨s + 1 + i, by omega⟩ : Fin (N + 1)) = pos w i := rfl
  rw [hrev, hpi]
  congr 1
  have hT : ∀ (f : PowerSeries HField) (a b : Fin n),
      lower n f a b = toep N f (pos w a) (pos w b) := by
    intro f a b
    simp only [lower, toep, of_apply, pos_val]
    refine if_congr (by rw [Fin.le_def, pos_val, pos_val]; omega) ?_ rfl
    congr 2
    omega
  have h0 : ∀ (f : PowerSeries HField) (q q' : Fin (N + 1)), q.val < q'.val →
      toep N f q q' = 0 := fun f q q' hq => by
    simp only [toep, of_apply]
    exact ite_eq_right (by omega)
  rw [mul_apply, mul_apply]
  have inner : ∀ q : Fin (N + 1), (pos w j).val ≤ q.val → q.val ≤ s + n →
      (toep N (uS hA)⁻¹ * lM hA hN) (pos w i) q
        = ∑ p, toep N (uS hA)⁻¹ (pos w i) (pos w p) * lM hA hN (pos w p) q := by
    intro q hq _
    rw [mul_apply, sum_window w]
    rintro p (hp | hp)
    · rw [w.left p q hp (by simp only [pos_val] at hq; omega), mul_zero]
    · rw [h0 _ _ p (by simp only [pos_val]; omega), zero_mul]
  rw [sum_window w]
  · refine sum_congr rfl fun q _ => ?_
    rw [hT]
    by_cases hq : j.val ≤ q.val
    swap
    · rw [h0 _ (pos w q) (pos w j) (by simp only [pos_val]; omega), mul_zero, mul_zero]
    have hq' := q.isLt
    rw [inner (pos w q) (by simp only [pos_val]; omega) (by simp only [pos_val]; omega),
      mul_apply]
    refine congrArg (· * _) (sum_congr rfl fun p _ => ?_)
    rw [hT]
    rfl
  · rintro q (hq | hq)
    · rw [h0 _ q (pos w j) (by simp only [pos_val]; omega), mul_zero]
    · rw [mul_apply, sum_eq_zero, zero_mul]
      intro p _
      by_cases hp : p.val ≤ (pos w i).val
      · rw [(w.right p q (by simp only [pos_val] at hp; omega) hq), mul_zero]
      · rw [h0 _ _ p (by omega), zero_mul]

/-- The two masks of a window square have the same size. -/
lemma card_eq_of_padded {F : Type*} [Field F] {m : ℕ} {T L : Matrix (Fin m) (Fin m) F}
    {S P : Finset (Fin m)} (h : IsPaddedInverse T S P L) : S.card = P.card := by
  have key : ∀ (L T : Matrix (Fin m) (Fin m) F) (S P : Finset (Fin m)),
      (∀ x y, x ∈ S → L x y ≠ 0 → y ∈ P) →
      (∀ x ∈ S, ∀ x' ∈ S, (L * T) x x' = if x = x' then 1 else 0) → S.card ≤ P.card := by
    intro L T S P supp inv
    have h1 : L.submatrix (Subtype.val : S → Fin m) (Subtype.val : P → Fin m)
        * T.submatrix (Subtype.val : P → Fin m) (Subtype.val : S → Fin m) = 1 := by
      ext a b
      rw [mul_apply, one_apply]
      have h2 := inv a a.2 b b.2
      rw [mul_apply] at h2
      simp only [Subtype.ext_iff]
      rw [← h2]
      simp only [submatrix_apply]
      rw [sum_coe_sort P fun p => L a p * T p b]
      refine sum_subset (subset_univ P) fun p _ hp => ?_
      have : L a p = 0 := by
        by_contra hne
        exact hp (supp _ _ a.2 hne)
      rw [this, zero_mul]
    have h3 := rank_mul_le_left (L.submatrix (Subtype.val : S → Fin m) (Subtype.val : P → Fin m))
      (T.submatrix (Subtype.val : P → Fin m) (Subtype.val : S → Fin m))
    rw [h1, rank_one, Fintype.card_coe] at h3
    exact h3.trans ((rank_le_card_width _).trans_eq (Fintype.card_coe P))
  refine le_antisymm (key L T S P (fun x y _ hne => (h.support x y hne).2) h.left) ?_
  refine key Lᵀ Tᵀ P S (fun x y _ hne => (h.support y x hne).1) fun y hy y' hy' => ?_
  rw [← transpose_mul, transpose_apply, h.right y' hy' y hy]
  exact if_congr eq_comm rfl rfl

/-! ### Two windows -/

variable {M s' c D φ : ℕ} {B : Diagram} {hA : IsConnectedSkew A} {hN : span A = N}
  {hB : IsConnectedSkew B} {hM : span B = M}

/-- Common lower units through the width of a window. -/
structure CommonUnits (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) (n : ℕ) : Prop where
  left : ∀ k < n, uA hA k = uA hB k
  right : ∀ k < n, uA (isConnectedSkew_rotate hA) k = uA (isConnectedSkew_rotate hB) k

private lemma lower_inv_congr {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (h : ∀ k < n, uA hA k = uA hB k) : lower n (uS hA)⁻¹ = lower n (uS hB)⁻¹ := by
  have c0 : ∀ {E : Diagram} (hE : IsConnectedSkew E),
      PowerSeries.constantCoeff (uS hE) ≠ 0 := fun hE => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, uS, PowerSeries.coeff_mk, uA_zero]
    exact one_ne_zero
  have h1 : (PowerSeries.X : PowerSeries HField) ^ n ∣ uS hB - uS hA := by
    refine PowerSeries.X_pow_dvd_iff.2 fun k hk => ?_
    rw [map_sub, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, h k hk, sub_self]
  have h2 : (uS hA)⁻¹ - (uS hB)⁻¹ = (uS hA)⁻¹ * (uS hB)⁻¹ * (uS hB - uS hA) := by
    have e1 := PowerSeries.inv_mul_cancel _ (c0 hA)
    have e2 := PowerSeries.inv_mul_cancel _ (c0 hB)
    linear_combination (-(uS hA)⁻¹) * e2 + (uS hB)⁻¹ * e1
  have h3 : ∀ k < n, coeff k (uS hA)⁻¹ = coeff k (uS hB)⁻¹ := by
    intro k hk
    have := PowerSeries.X_pow_dvd_iff.1 (h2 ▸ h1.mul_left ((uS hA)⁻¹ * (uS hB)⁻¹)) k hk
    rwa [map_sub, sub_eq_zero] at this
  ext i j
  simp only [lower, of_apply]
  split
  · exact h3 _ (by omega)
  · rfl

private lemma lower_det_ne_zero {E : Diagram} (hE : IsConnectedSkew E) :
    (lower n (uS hE)⁻¹).det ≠ 0 := by
  have h : (lower n (uS hE)⁻¹).BlockTriangular OrderDual.toDual := by
    intro a b hab
    replace hab : a < b := hab
    simp only [lower, of_apply]
    exact ite_eq_right (by rw [Fin.lt_def] at hab; omega)
  rw [det_of_isLowerTriangular _ h]
  refine prod_ne_zero_iff.2 fun i _ => ?_
  simp only [lower, of_apply, le_refl, ite_true, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv]
  refine inv_ne_zero ?_
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, uS, PowerSeries.coeff_mk, uA_zero]
  exact one_ne_zero

/-- **The rank bound.**  The difference of the two window kernels has rank at most the number of
dyads of any completion of its visible entries. -/
theorem rank_sub_le (w : Window hA hN s n) (w' : Window hB hM s' n) (hU : CommonUnits hA hB n)
    (hn : 0 < n) (C : Matrix (Fin n) (Fin n) HField)
    (hC : ∀ i j, i ≤ j → C i j = (wK w - wK w') i j) : (wK w - wK w').rank ≤ C.rank := by
  set Dm := lower n (uS hA)⁻¹ with hDm
  set Em := lower n (uS (isConnectedSkew_rotate hA))⁻¹ with hEm
  have hD' : Dm = lower n (uS hB)⁻¹ := lower_inv_congr hA hB hU.left
  have hE' : Em = lower n (uS (isConnectedSkew_rotate hB))⁻¹ :=
    lower_inv_congr _ _ hU.right
  have hdiff : wK w - wK w' = Dm * wL w' * Em - Dm * wL w * Em := by
    rw [wK_eq w, wK_eq w', ← hD', ← hE', ← hDm, ← hEm]
    abel
  have htri : ∀ (f : PowerSeries HField) (i j : Fin n), i < j → lower n f i j = 0 := by
    intro f i j hij
    simp only [lower, of_apply]
    exact ite_eq_right (by rw [Fin.lt_def] at hij; omega)
  have hdiag : ∀ {E : Diagram} (hE : IsConnectedSkew E) (i : Fin n),
      lower n (uS hE)⁻¹ i i ≠ 0 := by
    intro E hE i
    simp only [lower, of_apply, le_refl, ite_true, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv]
    refine inv_ne_zero ?_
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, uS, PowerSeries.coeff_mk, uA_zero]
    exact one_ne_zero
  have data : HeadRankData (lower n hS) Dm Em (wL w) (wL w') (wS w) (wP w) (wS w') (wP w') ∅ ∅
      (⟨0, hn⟩ : Fin n) :=
    { hT := htri _
      hD := htri _
      hD' := hdiag hA
      hE := htri _
      hE' := hdiag (isConnectedSkew_rotate hA)
      squareA := by rw [sdiff_empty]; exact isPaddedInverse_window w
      squareB := by rw [sdiff_empty]; exact isPaddedInverse_window w'
      head := fun z hz => absurd hz (notMem_empty z)
      balA := by rw [card_empty, add_zero]; exact card_eq_of_padded (isPaddedInverse_window w)
      term := fun z hz => absurd hz (notMem_empty z)
      balB := fun h => absurd h.symm (singleton_ne_empty _)
      input := fun h => absurd h not_nonempty_empty
      unit := fun h => absurd h.symm (singleton_ne_empty _) }
  have h1 := data.le_completion_rank C (fun i j hij _ _ => hdiff ▸ hC i j hij)
  have h2 := data.head_rank_le
  rw [← hdiff] at h2
  have h3 := h2.trans h1
  have full : ∀ X : Matrix (Fin n) (Fin n) HField,
      rectRank X (∅ : Finset (Fin n))ᶜ (∅ : Finset (Fin n))ᶜ = X.rank := by
    intro X
    unfold rectRank
    have e : ∀ a : Fin n, a ∈ (∅ : Finset (Fin n))ᶜ := fun a => by simp
    refine le_antisymm (rank_submatrix_le _ _ _) ?_
    exact rank_submatrix_le (X.submatrix (Subtype.val : ((∅ : Finset (Fin n))ᶜ : Finset _) → Fin n)
      (Subtype.val : ((∅ : Finset (Fin n))ᶜ : Finset _) → Fin n)) (fun a => ⟨a, e a⟩)
      (fun a => ⟨a, e a⟩)
  rwa [full, full] at h3

/-- The visible entries of the difference of two window kernels vanish except at corners
`(x, x + c)` with `D ∣ φ + x`. -/
def CornersOnly (w : Window hA hN s n) (w' : Window hB hM s' n) (c D φ : ℕ) : Prop :=
  ∀ i j : Fin n, i ≤ j → (wK w - wK w') i j ≠ 0 → j.val = i.val + c ∧ D ∣ φ + i.val

/-- **`lem:slab-corner`.**  On two windows with common units whose visible entries differ only at
corners `(x, x + c)`, `D ∣ φ + x`:

1. a difference at `(i, j)` requires a corner with a nonzero difference and `j - c ≤ x ≤ i`;
2. at `0 ≤ i - j + c < D` there is exactly one corner between `j - c` and `i`, its difference is
nonzero, and `eq:corner-factor` holds. -/
theorem slab_corner (w : Window hA hN s n) (w' : Window hB hM s' n) (hU : CommonUnits hA hB n)
    (vis : CornersOnly w w' c D φ) {i j : Fin n}
    (hne : (wK w - wK w') i j ≠ 0) :
    (∃ x y : Fin n, y.val = x.val + c ∧ D ∣ φ + x.val ∧ j.val ≤ x.val + c ∧ x.val ≤ i.val ∧
      (wK w - wK w') x y ≠ 0) ∧
    (j.val ≤ i.val + c → i.val + c - j.val < D →
      ∃ x y : Fin n, y.val = x.val + c ∧ D ∣ φ + x.val ∧ j.val ≤ x.val + c ∧ x.val ≤ i.val ∧
        (wK w - wK w') i j * (wK w - wK w') x y
          = (wK w - wK w') i y * (wK w - wK w') x j ∧
        (wK w - wK w') x y ≠ 0 ∧ (wK w - wK w') i y ≠ 0 ∧ (wK w - wK w') x j ≠ 0 ∧
        ∀ x' : Fin n, D ∣ φ + x'.val → j.val ≤ x'.val + c → x'.val ≤ i.val → x' = x) := by
  classical
  have hn : 0 < n := by have := i.isLt; omega
  set Δ := wK w - wK w' with hΔ
  set K : Finset (Fin n) := univ.filter fun x =>
    ∃ y : Fin n, y.val = x.val + c ∧ Δ x y ≠ 0 with hK
  set X : Fin K.card → Fin n := fun l => K.orderEmbOfFin rfl l with hXdef
  have hXK : ∀ l, X l ∈ K := fun l => K.orderEmbOfFin_mem rfl l
  have hXmono : StrictMono X := (K.orderEmbOfFin rfl).strictMono
  have hXsurj : ∀ x ∈ K, ∃ l, X l = x := by
    intro x hx
    have : x ∈ Set.range (K.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hx
    exact this
  have hY : ∀ l, ∃ y : Fin n, y.val = (X l).val + c ∧ Δ (X l) y ≠ 0 := fun l => by
    have := hXK l
    rw [hK, mem_filter] at this
    exact this.2
  choose Y hYval hYne using hY
  have hcor : ∀ i j : Fin n, i ≤ j → Δ i j ≠ 0 → ∃ l, i = X l ∧ j = Y l := by
    intro a b hab hne'
    have h1 := vis a b hab hne'
    have hmem : a ∈ K := by
      rw [hK, mem_filter]
      exact ⟨mem_univ _, b, h1.1, hne'⟩
    obtain ⟨l, hl⟩ := hXsurj a hmem
    refine ⟨l, hl.symm, Fin.ext ?_⟩
    rw [hYval, hl]
    exact h1.1
  have hdvd : ∀ l, D ∣ φ + (X l).val := fun l =>
    (vis (X l) (Y l) (by rw [Fin.le_def, hYval]; omega) (hYne l)).2
  -- the rank is at most the number of varying corners
  have hrank : Δ.rank ≤ K.card := by
    set P : Matrix (Fin n) (Fin K.card) HField :=
      of fun a l => if a = X l then Δ (X l) (Y l) else 0 with hP
    set Q : Matrix (Fin K.card) (Fin n) HField := of fun l b => if b = Y l then 1 else 0 with hQ
    refine (rank_sub_le w w' hU hn (P * Q) fun a b hab => ?_).trans
      ((rank_mul_le_left P Q).trans (rank_le_width P))
    change (P * Q) a b = Δ a b
    rw [mul_apply]
    by_cases h0 : Δ a b = 0
    · rw [h0]
      refine sum_eq_zero fun l _ => ?_
      simp only [hP, hQ, of_apply]
      split_ifs with h1 h2
      · exact absurd (h1 ▸ h2 ▸ h0) (hYne l)
      · rw [mul_zero]
      · rw [zero_mul]
      · rw [zero_mul]
    obtain ⟨l, h1, h2⟩ := hcor a b hab h0
    rw [sum_eq_single l]
    · simp only [hP, hQ, of_apply, ite_eq_left h1, ite_eq_left h2, mul_one]
      rw [h1, h2]
    · intro m _ hm
      simp only [hP, of_apply]
      rw [ite_eq_right fun h => hm (hXmono.injective (h.symm.trans h1)), zero_mul]
    · exact fun h => absurd (mem_univ l) h
  obtain ⟨V, hexp, hupper, hdiag⟩ := corner_expansion Δ X Y hXmono hYval hcor hYne hrank
  -- a nonzero term sits between `j - c` and `i`
  have term : ∀ l m, Δ i (Y l) * V l m * Δ (X m) j ≠ 0 →
      j.val ≤ (X m).val + c ∧ (X m).val ≤ (X l).val ∧ (X l).val ≤ i.val := by
    intro l m h
    have h1 : Δ i (Y l) ≠ 0 := fun e => h (by rw [e, zero_mul, zero_mul])
    have h2 : V l m ≠ 0 := fun e => h (by rw [e, mul_zero, zero_mul])
    have h3 : Δ (X m) j ≠ 0 := fun e => h (by rw [e, mul_zero])
    have hml : m ≤ l := le_of_not_gt fun h' => h2 (hupper l m h')
    refine ⟨?_, Fin.le_def.1 (hXmono.monotone hml), ?_⟩
    · rcases le_or_gt (X m) j with hle | hlt
      · obtain ⟨p, hp1, hp2⟩ := hcor _ _ hle h3
        rw [hp2, hYval, hp1]
      · rw [Fin.lt_def] at hlt
        omega
    · rcases le_or_gt i (Y l) with hle | hlt
      · obtain ⟨p, hp1, hp2⟩ := hcor _ _ hle h1
        have e1 := congrArg Fin.val hp2
        rw [hYval, hYval] at e1
        rw [hp1]
        omega
      · rw [Fin.lt_def, hYval] at hlt
        omega
  have hex : ∃ l m, Δ i (Y l) * V l m * Δ (X m) j ≠ 0 := by
    by_contra h
    push Not at h
    exact hne ((hexp i j).trans (sum_eq_zero fun l _ => sum_eq_zero fun m _ => h l m))
  obtain ⟨l, m, hlm⟩ := hex
  obtain ⟨t1, t2, t3⟩ := term l m hlm
  refine ⟨⟨X m, Y m, hYval m, hdvd m, t1, by omega, hYne m⟩, fun hj hD => ?_⟩
  -- only one multiple of `D` lies between `j - c` and `i`
  have uniq : ∀ a b : ℕ, D ∣ φ + a → D ∣ φ + b → j.val ≤ a + c → a ≤ i.val → j.val ≤ b + c →
      b ≤ i.val → a = b := by
    intro a b ha hb a1 a2 b1 b2
    have key : ∀ a b : ℕ, D ∣ φ + a → D ∣ φ + b → a ≤ b → j.val ≤ a + c → b ≤ i.val → a = b := by
      intro a b ha hb hab h1 h2
      have h3 : D ∣ b - a := by
        have := Nat.dvd_sub hb ha
        rwa [Nat.add_sub_add_left] at this
      rcases Nat.eq_zero_or_pos (b - a) with h | h
      · omega
      · have := Nat.le_of_dvd h h3
        omega
    rcases le_total a b with h | h
    · exact key a b ha hb h a1 b2
    · exact (key b a hb ha h b1 a2).symm
  have only : ∀ p q, Δ i (Y p) * V p q * Δ (X q) j ≠ 0 → p = m ∧ q = m := by
    intro p q hpq
    obtain ⟨u1, u2, u3⟩ := term p q hpq
    have eq := uniq _ _ (hdvd q) (hdvd m) u1 (by omega) t1 (by omega)
    have ep := uniq _ _ (hdvd p) (hdvd m) (by omega) u3 t1 (by omega)
    exact ⟨hXmono.injective (Fin.ext ep), hXmono.injective (Fin.ext eq)⟩
  have hval : Δ i j = Δ i (Y m) * V m m * Δ (X m) j := by
    rw [hexp i j, sum_eq_single m, sum_eq_single m]
    · intro q _ hq
      by_contra h
      exact hq (only m q h).2
    · exact fun h => absurd (mem_univ m) h
    · intro p _ hp
      refine sum_eq_zero fun q _ => ?_
      by_contra h
      exact hp (only p q h).1
    · exact fun h => absurd (mem_univ m) h
  have hfac : Δ i j * Δ (X m) (Y m) = Δ i (Y m) * Δ (X m) j := by
    rw [hval, hdiag]
    have := hYne m
    field_simp
  have hprod := hfac ▸ mul_ne_zero hne (hYne m)
  refine ⟨X m, Y m, hYval m, hdvd m, t1, by omega, hfac, hYne m, left_ne_zero_of_mul hprod,
    right_ne_zero_of_mul hprod, fun x' hx' h1 h2 => Fin.ext ?_⟩
  exact uniq _ _ hx' (hdvd m) h1 h2 t1 (by omega)

/-- With no corner difference the two window kernels agree. -/
theorem wK_eq_of_corners (w : Window hA hN s n) (w' : Window hB hM s' n)
    (hU : CommonUnits hA hB n) (vis : CornersOnly w w' c D φ)
    (h0 : ∀ x y : Fin n, y.val = x.val + c → D ∣ φ + x.val → wK w x y = wK w' x y) :
    wK w = wK w' := by
  refine sub_eq_zero.1 (Matrix.ext fun i j => ?_)
  by_contra hne
  obtain ⟨⟨x, y, h1, h2, -, -, h3⟩, -⟩ := slab_corner w w' hU vis hne
  rw [Matrix.sub_apply, h0 x y h1 h2, sub_self] at h3
  exact h3 rfl

/-- **Identical masks.**  Windows with common units and equal individual kernels carry the same
input and output masks. -/
theorem masks_eq_of_wK_eq (w : Window hA hN s n) (w' : Window hB hM s' n)
    (hU : CommonUnits hA hB n) (h : wK w = wK w') : wS w = wS w' ∧ wP w = wP w' := by
  have hD : lower n (uS hA)⁻¹ = lower n (uS hB)⁻¹ := lower_inv_congr hA hB hU.left
  have hE : lower n (uS (isConnectedSkew_rotate hA))⁻¹
      = lower n (uS (isConnectedSkew_rotate hB))⁻¹ := lower_inv_congr _ _ hU.right
  have hL : wL w = wL w' := by
    rw [wK_eq w, wK_eq w', neg_inj, ← hD, ← hE] at h
    have hDu : IsUnit (lower n (uS hA)⁻¹) :=
      (isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (lower_det_ne_zero hA))
    have hEu : IsUnit (lower n (uS (isConnectedSkew_rotate hA))⁻¹) :=
      (isUnit_iff_isUnit_det _).2
        (isUnit_iff_ne_zero.2 (lower_det_ne_zero (isConnectedSkew_rotate hA)))
    exact hDu.mul_left_cancel (hEu.mul_right_cancel h)
  have p := isPaddedInverse_window w
  have p' := isPaddedInverse_window w'
  rw [← hL] at p'
  have rows : ∀ {S P : Finset (Fin n)}, IsPaddedInverse (lower n hS) S P (wL w) →
      (∀ i, i ∈ S ↔ ∃ j, wL w i j ≠ 0) ∧ (∀ j, j ∈ P ↔ ∃ i, wL w i j ≠ 0) := by
    intro S P q
    refine ⟨fun i => ⟨fun hi => ?_, fun ⟨j, hj⟩ => (q.support i j hj).1⟩,
      fun j => ⟨fun hj => ?_, fun ⟨i, hi⟩ => (q.support i j hi).2⟩⟩
    · by_contra c'
      push Not at c'
      have := q.left i hi i hi
      rw [ite_eq_left rfl, mul_apply, sum_eq_zero fun a _ => by rw [c' a, zero_mul]] at this
      exact zero_ne_one this
    · by_contra c'
      push Not at c'
      have := q.right j hj j hj
      rw [ite_eq_left rfl, mul_apply, sum_eq_zero fun a _ => by rw [c' a, mul_zero]] at this
      exact zero_ne_one this
  refine ⟨?_, ?_⟩
  · ext i
    rw [(rows p).1, (rows p').1]
  · ext j
    rw [(rows p).2, (rows p').2]

/-- **The masks of `lem:short-slab`.**  If the visible differences sit on the corners and all
corner entries agree, the two windows have the same supports: position `s + 1 + i` of `A` carries
the labels of position `s' + 1 + i` of `B`. -/
theorem masks_of_corners (w : Window hA hN s n) (w' : Window hB hM s' n)
    (hU : CommonUnits hA hB n) (vis : CornersOnly w w' c D φ)
    (h0 : ∀ x y : Fin n, y.val = x.val + c → D ∣ φ + x.val → wK w x y = wK w' x y)
    (i : Fin n) :
    (s + 1 + i.val ∈ boundaryY A ↔ s' + 1 + i.val ∈ boundaryY B) ∧
      ((s + 1 + i.val ∈ boundaryX A ∧ s + 1 + i.val ≠ N) ↔
        (s' + 1 + i.val ∈ boundaryX B ∧ s' + 1 + i.val ≠ M)) := by
  classical
  obtain ⟨h1, h2⟩ := masks_eq_of_wK_eq w w' hU (wK_eq_of_corners w w' hU vis h0)
  have a := Finset.ext_iff.1 h1 i
  have b := Finset.ext_iff.1 h2 i
  unfold wS at a
  unfold wP at b
  rw [mem_filter, mem_filter] at a b
  exact ⟨by simpa only [mem_univ, true_and, pos_val] using a,
    by simpa only [mem_univ, true_and, pos_val] using b⟩

/-! ### Whole words -/

/-- The whole word is a window. -/
lemma wholeWindow (hA : IsConnectedSkew A) (hN : span A = N) : Window hA hN 0 N :=
  ⟨(Nat.zero_add N).le, sep_zero hA hN, (Nat.zero_add N).symm ▸ sep_end hA hN⟩

/-- A `CornerPair` with common units satisfies `CornersOnly` on the whole words. -/
lemma cornersOnly_of_cornerPair {B : Diagram} {d : ℕ} (h : CornerPair A B N c d) :
    CornersOnly (wholeWindow h.left h.span_left) (wholeWindow h.right h.span_right) c d 1 := by
  intro i j hij hne
  by_contra hc
  refine hne ?_
  have hi := i.isLt
  have hj := j.isLt
  rw [Matrix.sub_apply, wK, wK, of_apply, of_apply, sub_eq_zero]
  refine h.upper _ _ (by rw [Fin.le_def] at hij; omega) (by omega) fun k => hc ⟨by omega, ?_⟩
  rw [add_comm]
  simpa [add_comm] using k.2

end SkewExistenceAyb.Slab
