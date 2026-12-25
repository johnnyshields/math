/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.Relocation

/-!
# The forced solve on a natural head

`lem:two-offsets`.  A natural head at `Q` has its mask inside the initial mask.  A column of the
proper inverse on the head differs from the same column on the initial fragment by a multiple of
the input, which the left unit kills on positive rows.  Hence the individual entries at positive
starts inside the head are those of the initial fragment, and relocation by `Q` holds at every
reach.

* `lM_head`: the columns differ by the value at the opening times the input.
* `head_entry`: `c(i, j) = c(Q + i, Q + j)` for `0 < i ≤ c`, `j ≤ c`.
* `relocate_open_all`, `relocate_close_all`: relocation at every reach.
-/

namespace SkewExistenceAyb.Placements

open Matrix SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Slab SkewGluing SkewRestorationClock SkewRestorationClock.Words Finset
open PowerSeries (coeff)

variable {A : Diagram} {N Q c b T X : ℕ}

/-- The mask containment of a natural head, position by position. -/
theorem head_mask (H : NaturalHead A N Q c b) {p : ℕ} (pc : p ≤ c) :
    (Q + p ∈ boundaryY A → p ∈ boundaryY A) ∧ (p ∈ boundaryX A → Q + p ∈ boundaryX A) := by
  constructor
  · intro m
    have : (p, true) ∈ Caps.labels A Q c := Caps.mem_labels_true.2 ⟨pc, m⟩
    have := (Caps.mem_labels_true.1 (H.contained this)).2
    rwa [Nat.zero_add] at this
  · intro m
    by_contra n
    have mem : (p, false) ∈ Caps.labels A Q c := by
      unfold Caps.labels
      rw [mem_filter, mem_product, mem_range]
      exact ⟨⟨by omega, mem_univ _⟩, n⟩
    have := H.contained mem
    unfold Caps.labels at this
    rw [mem_filter] at this
    exact this.2 (by rwa [Nat.zero_add])

/-- The entry of the proper inverse, zero outside the word. -/
noncomputable def lAt (hA : IsConnectedSkew A) (hN : SkewGluing.span A = N) (y x : ℕ) : HField :=
  if h : y < N + 1 ∧ x < N + 1 then lM hA hN ⟨y, h.1⟩ ⟨x, h.2⟩ else 0

theorem lAt_fin (hA : IsConnectedSkew A) (hN : SkewGluing.span A = N) (y x : Fin (N + 1)) :
    lAt hA hN y x = lM hA hN y x := by
  unfold lAt
  rw [dite_eq_left ⟨y.isLt, x.isLt⟩]

theorem lAt_support (hA : IsConnectedSkew A) (hN : SkewGluing.span A = N) {y x : ℕ}
    (ne : lAt hA hN y x ≠ 0) :
    (y ∈ boundaryY A ∧ y ≠ 0) ∧ (x ∈ boundaryX A ∧ x ≠ N) ∧ y < N + 1 ∧ x < N + 1 := by
  unfold lAt at ne
  split_ifs at ne with h
  · have := (isProperInv_lM hA hN).support _ _ ne
    exact ⟨this.1, this.2, h.1, h.2⟩
  · exact absurd rfl ne

theorem lAt_sep (hA : IsConnectedSkew A) (hN : SkewGluing.span A = N) {p y x : ℕ}
    (cut : IsCut A p) (yp : y ≤ p) (px : p < x) : lAt hA hN y x = 0 := by
  unfold lAt
  split_ifs with h
  · exact sep_of_isCut hA hN cut ⟨y, h.1⟩ ⟨x, h.2⟩ yp px
  · rfl

/-- The right inverse, as a causal system at a test `k`. -/
theorem lAt_right (hA : IsConnectedSkew A) (hN : SkewGluing.span A = N) {k x : ℕ}
    (kt : k ∈ boundaryX A) (kN : k < N) (xt : x ∈ boundaryX A) (xN : x < N) :
    ∑ y ∈ range (k + 1), coeff (k - y) hS * lAt hA hN y x = if k = x then 1 else 0 := by
  have r := (isProperInv_lM hA hN).right ⟨k, by omega⟩ ⟨x, by omega⟩ kt (by
    change k ≠ N; omega) xt (by change x ≠ N; omega)
  have e : (if k = x then (1 : HField) else 0)
      = (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) ⟨k, by omega⟩ ⟨x, by omega⟩ := by
    simp only [Matrix.one_apply, Fin.mk.injEq]
  rw [e, ← r, mul_apply]
  have term : ∀ j : Fin (N + 1), toep N hS ⟨k, by omega⟩ j * lM hA hN j ⟨x, by omega⟩
      = if j.val ∈ range (k + 1) then coeff (k - j.val) hS * lAt hA hN j.val x else 0 := by
    intro j
    have l : lAt hA hN j.val x = lM hA hN j ⟨x, by omega⟩ := lAt_fin hA hN j ⟨x, by omega⟩
    rw [l]
    simp only [toep, of_apply, mem_range]
    by_cases le : j.val ≤ k
    · rw [ite_eq_left (show j ≤ ⟨k, by omega⟩ from le), ite_eq_left (by omega)]
    · rw [ite_eq_right (show ¬j ≤ ⟨k, by omega⟩ from le), ite_eq_right (by omega), zero_mul]
  rw [sum_congr rfl fun j _ => term j,
    Fin.sum_univ_eq_sum_range (fun j => if j ∈ range (k + 1)
      then coeff (k - j) hS * lAt hA hN j x else 0) (N + 1), ← sum_filter]
  refine (sum_congr ?_ fun _ _ => rfl).symm
  ext j
  simp only [mem_filter, mem_range]
  omega

/-- **The columns on the head and on the initial fragment** differ by the value at the opening
times the input. -/
theorem lM_head (hA : IsConnectedSkew A) (hN : SkewGluing.span A = N)
    (H : NaturalHead A N Q c b) (bQ : b ≤ Q) (cb : c < b) (room : Q + c < N) {p q : ℕ}
    (pc : p ≤ c) (qc : q ≤ c) :
    lAt hA hN (Q + p) (Q + q) = lAt hA hN p q + lAt hA hN Q (Q + q) * uA hA p := by
  have cutc : IsCut A c := ⟨by omega, H.initial_cut⟩
  have cutQ : IsCut A (Q - 1) := ⟨by omega, H.cut_before⟩
  have input := isInput_uA hA
  set lam := lAt hA hN Q (Q + q) with hlam
  set w : ℕ → HField := fun y =>
    if y ≤ c then lAt hA hN (Q + y) (Q + q) - lAt hA hN y q - lam * uA hA y else 0 with hw
  have l0 : ∀ x, lAt hA hN 0 x = 0 := fun x => by
    by_contra ne
    exact (lAt_support hA hN ne).1.2 rfl
  have w0 : w 0 = 0 := by
    simp only [hw, ite_eq_left (Nat.zero_le c), Nat.add_zero, l0, sub_zero, uA_zero, mul_one,
      ← hlam, sub_self]
  -- `w` lives on the inputs of the initial fragment
  have supp : ∀ y, w y ≠ 0 → y ∈ boundaryY A ∧ y ≠ 0 ∧ y ≤ c := by
    intro y ne
    have yc : y ≤ c := by
      by_contra c'
      exact ne (ite_eq_right c')
    have y0 : y ≠ 0 := fun e => ne (e ▸ w0)
    refine ⟨?_, y0, yc⟩
    by_contra ny
    refine ne ?_
    have a : lAt hA hN (Q + y) (Q + q) = 0 := by
      by_contra n
      exact ny ((head_mask H yc).1 (lAt_support hA hN n).1.1)
    have b' : lAt hA hN y q = 0 := by
      by_contra n
      exact ny (lAt_support hA hN n).1.1
    simp only [hw, ite_eq_left yc, a, b', input.support y ny, mul_zero, sub_zero]
  -- and solves the homogeneous system at its tests
  have homog : ∀ k ∈ boundaryX A, k ≤ c → ∑ y ∈ range (k + 1), coeff (k - y) hS * w y = 0 := by
    intro k kt kc
    have kQ := (head_mask H kc).2 kt
    have first : ∑ y ∈ range (k + 1), coeff (k - y) hS * lAt hA hN (Q + y) (Q + q)
        = ∑ y ∈ range (Q + k + 1), coeff (Q + k - y) hS * lAt hA hN y (Q + q) := by
      rw [show Q + k + 1 = Q + (k + 1) by omega, sum_range_add _ Q (k + 1),
        sum_eq_zero (s := range Q) fun y hy => by
          rw [mem_range] at hy
          rw [lAt_sep hA hN cutQ (by omega) (by omega), mul_zero], zero_add]
      exact sum_congr rfl fun y _ => by rw [show Q + k - (Q + y) = k - y by omega]
    have heatu : ∑ y ∈ range (k + 1), coeff (k - y) hS * uA hA y = 0 := by
      have t := input.test k kt (by rw [hN]; omega)
      rw [← t]
      unfold heat
      refine sum_congr rfl fun y _ => ?_
      rw [hS, PowerSeries.coeff_mk]
    have split : ∑ y ∈ range (k + 1), coeff (k - y) hS * w y
        = ∑ y ∈ range (k + 1), coeff (k - y) hS * lAt hA hN (Q + y) (Q + q)
          - ∑ y ∈ range (k + 1), coeff (k - y) hS * lAt hA hN y q
          - lam * ∑ y ∈ range (k + 1), coeff (k - y) hS * uA hA y := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun y hy => ?_
      rw [mem_range] at hy
      simp only [hw, ite_eq_left (show y ≤ c by omega)]
      ring
    rw [split, first, heatu, mul_zero, sub_zero, sub_eq_zero]
    have kN : k < N := by omega
    have QkN : Q + k < N := by omega
    by_cases qt : q ∈ boundaryX A
    · have qQ := (head_mask H qc).2 qt
      rw [lAt_right hA hN kQ QkN qQ (by omega), lAt_right hA hN kt kN qt (by omega)]
      exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl
    have z : ∑ y ∈ range (k + 1), coeff (k - y) hS * lAt hA hN y q = 0 :=
      sum_eq_zero fun y _ => by
        have : lAt hA hN y q = 0 := by
          by_contra n
          exact qt (lAt_support hA hN n).2.1.1
        rw [this, mul_zero]
    rw [z]
    by_cases qQ : Q + q ∈ boundaryX A
    · rw [lAt_right hA hN kQ QkN qQ (by omega), ite_eq_right]
      intro e
      exact qt ((show k = q by omega) ▸ kt)
    · exact sum_eq_zero fun y _ => by
        have : lAt hA hN y (Q + q) = 0 := by
          by_contra n
          exact qQ (lAt_support hA hN n).2.1.1
        rw [this, mul_zero]
  -- the left inverse on the initial fragment
  have zero : ∀ y, w y = 0 := by
    intro y
    by_contra ne
    obtain ⟨yY, y0, yc⟩ := supp y ne
    have P := isProperInv_lM hA hN
    have yN : y < N + 1 := by omega
    set v : Fin (N + 1) → HField := fun j => w j.val with hv
    have recover : ((lM hA hN * toep N hS) *ᵥ v) ⟨y, yN⟩ = w y := by
      change ∑ j, (lM hA hN * toep N hS) ⟨y, yN⟩ j * v j = w y
      rw [Finset.sum_eq_single ⟨y, yN⟩]
      · rw [P.left _ _ yY y0 yY y0, one_apply_eq, one_mul]
      · intro j _ jy
        by_cases vj : v j = 0
        · rw [vj, mul_zero]
        obtain ⟨jY, j0, -⟩ := supp j.val vj
        rw [P.left _ _ yY y0 jY j0, one_apply_ne fun e => jy e.symm, zero_mul]
      · simp
    refine ne (recover ▸ ?_)
    rw [← mulVec_mulVec]
    change ∑ x, lM hA hN ⟨y, yN⟩ x * (toep N hS *ᵥ v) x = 0
    refine sum_eq_zero fun x _ => ?_
    by_cases lz : lM hA hN ⟨y, yN⟩ x = 0
    · rw [lz, zero_mul]
    have sx := (P.support _ _ lz).2
    have xc : x.val ≤ c := by
      by_contra c'
      exact lz (sep_of_isCut hA hN cutc ⟨y, yN⟩ x yc (by omega))
    have eq : (toep N hS *ᵥ v) x = ∑ j ∈ range (x.val + 1), coeff (x.val - j) hS * w j := by
      change ∑ j : Fin (N + 1), toep N hS x j * v j = _
      have term : ∀ j : Fin (N + 1), toep N hS x j * v j
          = if j.val ∈ range (x.val + 1) then coeff (x.val - j.val) hS * w j.val else 0 := by
        intro j
        simp only [toep, of_apply, mem_range, hv]
        by_cases le : j.val ≤ x.val
        · rw [ite_eq_left (show j ≤ x from le), ite_eq_left (by omega)]
        · rw [ite_eq_right (show ¬j ≤ x from le), ite_eq_right (by omega), zero_mul]
      rw [sum_congr rfl fun j _ => term j,
        Fin.sum_univ_eq_sum_range (fun j => if j ∈ range (x.val + 1)
          then coeff (x.val - j) hS * w j else 0) (N + 1), ← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      have := x.isLt
      ext j
      simp only [mem_filter, mem_range]
      omega
    rw [eq, homog x.val sx.1 xc, mul_zero]
  have := zero p
  simp only [hw, ite_eq_left pc] at this
  linear_combination this

/-- **The entries on the head are those of the initial fragment** on positive rows. -/
theorem head_entry (hA : IsConnectedSkew A) (hN : SkewGluing.span A = N)
    (H : NaturalHead A N Q c b) (bQ : b ≤ Q) (cb : c < b) (room : Q + c < N) {i j : ℕ}
    (i0 : 0 < i) (ic : i ≤ c) (jc : j ≤ c) :
    SkewExistenceAyb.ent (cM hA hN) i (N - j)
      = SkewExistenceAyb.ent (cM hA hN) (Q + i) (N - (Q + j)) := by
  have cutc : IsCut A c := ⟨by omega, H.initial_cut⟩
  have cutQ : IsCut A (Q - 1) := ⟨by omega, H.cut_before⟩
  have cutQc : IsCut A (Q + c) := ⟨by omega, H.cut_after⟩
  set α : ℕ → HField := fun m => coeff m (uS hA)⁻¹ with hα
  set β : ℕ → HField := fun m => coeff m (uS (isConnectedSkew_rotate hA))⁻¹ with hβ
  -- the entry as a sum over columns
  have expand : ∀ r s : ℕ, r ≤ N → s ≤ N → SkewExistenceAyb.ent (cM hA hN) r (N - s)
      = -∑ x ∈ range (N + 1), (∑ y ∈ range (r + 1), α (r - y) * lAt hA hN y x)
          * (if s ≤ x then β (x - s) else 0) := by
    intro r s rN sN
    rw [ent_of_lt _ (by omega) (by omega), cM_eq hA hN, Matrix.neg_apply, submatrix_apply, id_eq,
      mul_apply]
    have hrev : (⟨N - s, by omega⟩ : Fin (N + 1)).rev = ⟨s, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    rw [hrev, ← Fin.sum_univ_eq_sum_range]
    refine congrArg Neg.neg (sum_congr rfl fun x _ => ?_)
    congr 1
    · rw [mul_apply]
      have term : ∀ y : Fin (N + 1), toep N (uS hA)⁻¹ ⟨r, by omega⟩ y * lM hA hN y x
          = if y.val ∈ range (r + 1) then α (r - y.val) * lAt hA hN y.val x.val else 0 := by
        intro y
        rw [lAt_fin]
        simp only [toep, of_apply, mem_range, hα]
        by_cases le : y.val ≤ r
        · rw [ite_eq_left (show y ≤ ⟨r, by omega⟩ from le), ite_eq_left (by omega)]
        · rw [ite_eq_right (show ¬y ≤ ⟨r, by omega⟩ from le), ite_eq_right (by omega), zero_mul]
      rw [sum_congr rfl fun y _ => term y,
        Fin.sum_univ_eq_sum_range (fun y => if y ∈ range (r + 1)
          then α (r - y) * lAt hA hN y x.val else 0) (N + 1), ← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext y
      simp only [mem_filter, mem_range]
      omega
  have l0 : ∀ x, lAt hA hN 0 x = 0 := fun x => by
    by_contra ne
    exact (lAt_support hA hN ne).1.2 rfl
  -- the unit kills the input on positive rows
  have unit : ∑ y ∈ range (i + 1), α (i - y) * uA hA y = 0 := by
    have e : uS hA * (uS hA)⁻¹ = 1 := uS_mul_inv hA
    have := congrArg (coeff i) e
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_one, ite_eq_right (by omega)] at this
    refine Eq.trans (sum_congr rfl fun y _ => ?_) this
    rw [uS, PowerSeries.coeff_mk, mul_comm]
    rfl
  -- column by column
  have col : ∀ q ≤ c, ∑ y ∈ range (Q + i + 1), α (Q + i - y) * lAt hA hN y (Q + q)
      = ∑ y ∈ range (i + 1), α (i - y) * lAt hA hN y q := by
    intro q qc
    rw [show Q + i + 1 = Q + (i + 1) by omega, sum_range_add _ Q (i + 1),
      sum_eq_zero (s := range Q) fun y hy => by
        rw [mem_range] at hy
        rw [lAt_sep hA hN cutQ (by omega) (by omega), mul_zero], zero_add]
    have e : ∀ y ∈ range (i + 1), α (Q + i - (Q + y)) * lAt hA hN (Q + y) (Q + q)
        = α (i - y) * lAt hA hN y q + lAt hA hN Q (Q + q) * (α (i - y) * uA hA y) := by
      intro y hy
      rw [mem_range] at hy
      rw [show Q + i - (Q + y) = i - y by omega,
        lM_head hA hN H bQ cb room (p := y) (by omega) qc]
      ring
    rw [sum_congr rfl e, sum_add_distrib, ← mul_sum, unit, mul_zero, add_zero]
  rw [expand i j (by omega) (by omega), expand (Q + i) (Q + j) (by omega) (by omega)]
  refine congrArg Neg.neg ?_
  have cutcol : ∀ x, c < x → ∑ y ∈ range (i + 1), α (i - y) * lAt hA hN y x = 0 := fun x cx =>
    sum_eq_zero fun y hy => by
      rw [mem_range] at hy
      rw [lAt_sep hA hN cutc (by omega) cx, mul_zero]
  have cutcol' : ∀ x, Q + c < x →
      ∑ y ∈ range (Q + i + 1), α (Q + i - y) * lAt hA hN y x = 0 := fun x cx =>
    sum_eq_zero fun y hy => by
      rw [mem_range] at hy
      rw [lAt_sep hA hN cutQc (by omega) cx, mul_zero]
  have left : ∑ x ∈ range (N + 1), (∑ y ∈ range (i + 1), α (i - y) * lAt hA hN y x)
        * (if j ≤ x then β (x - j) else 0)
      = ∑ q ∈ range (c + 1), (∑ y ∈ range (i + 1), α (i - y) * lAt hA hN y q)
        * (if j ≤ q then β (q - j) else 0) := by
    refine (sum_subset (range_mono (by omega)) fun x _ hx => ?_).symm
    rw [cutcol x (by rw [mem_range] at hx; omega), zero_mul]
  have right : ∑ x ∈ range (N + 1), (∑ y ∈ range (Q + i + 1), α (Q + i - y) * lAt hA hN y x)
        * (if Q + j ≤ x then β (x - (Q + j)) else 0)
      = ∑ q ∈ range (c + 1),
          (∑ y ∈ range (Q + i + 1), α (Q + i - y) * lAt hA hN y (Q + q))
            * (if Q + j ≤ Q + q then β (Q + q - (Q + j)) else 0) := by
    have low : ∑ x ∈ range (Q + (c + 1)),
          (∑ y ∈ range (Q + i + 1), α (Q + i - y) * lAt hA hN y x)
            * (if Q + j ≤ x then β (x - (Q + j)) else 0)
        = ∑ q ∈ range (c + 1),
          (∑ y ∈ range (Q + i + 1), α (Q + i - y) * lAt hA hN y (Q + q))
            * (if Q + j ≤ Q + q then β (Q + q - (Q + j)) else 0) := by
      rw [sum_range_add _ Q (c + 1), sum_eq_zero (s := range Q) fun x hx => by
        rw [mem_range] at hx
        rw [ite_eq_right (show ¬Q + j ≤ x by omega), mul_zero], zero_add]
    rw [← low]
    refine (sum_subset (range_mono (by omega)) fun x _ hx => ?_).symm
    rw [cutcol' x (by rw [mem_range] at hx; omega), zero_mul]
  rw [left, right]
  refine sum_congr rfl fun q hq => ?_
  rw [mem_range] at hq
  rw [col q (by omega)]
  congr 1
  refine ite_congr (propext (by omega)) (fun _ => ?_) fun _ => rfl
  rw [show Q + q - (Q + j) = q - j by omega]

/-- **Relocation on the initial strip at every reach.** -/
theorem relocate_open_all (hA : IsConnectedSkew A) (hN : SkewGluing.span A = N)
    (H : NaturalHead A N Q c b) (bQ : b ≤ Q) (cb : c < b) (room : Q + c < N) (X0 : 0 < X)
    (Xb : X < b) (fit : Q + X + T ≤ N) :
    SkewExistenceAyb.ent (cM hA hN) X (N - (X + T))
      = SkewExistenceAyb.ent (cM hA hN) (Q + X) (N - (Q + X + T)) := by
  by_cases inside : X + T ≤ c
  · rw [show Q + X + T = Q + (X + T) by omega]
    exact head_entry hA hN H bQ cb room X0 (by omega) inside
  obtain ⟨L, cL, bL, LN, cutL, words, -⟩ := H.continuation
  have cutc : IsCut A c := ⟨by omega, H.initial_cut⟩
  have cutQc : IsCut A (Q + c) := ⟨by omega, H.cut_after⟩
  by_cases head : X ≤ c
  · rw [cM_eq_zero_of_cut hA hN cutc head (by omega) (by omega),
      cM_eq_zero_of_cut hA hN cutQc (by omega) (by omega) fit]
  by_cases small : c < T
  · exact relocate_open hA hN H Xb small fit
  -- after the head, at a short reach: the same windows as for a long one
  have height : ∀ k, c ≤ k → k < L → heightB A (Q + k) = heightB A k := by
    intro k ck
    induction k, ck using Nat.le_induction with
    | base => intro _; rw [H.cut_after, H.initial_cut]
    | succ k ck ih =>
      intro kL
      have step := wordHeight_succ (wordX A) (wordY A)
      have w := words (k + 1) (by omega) kL
      change wordHeight (wordX A) (wordY A) (Q + k + 1) = wordHeight (wordX A) (wordY A) (k + 1)
      rw [step, step k, show Q + k + 1 = Q + (k + 1) by omega, w.1, w.2]
      have := ih (by omega)
      change wordHeight (wordX A) (wordY A) (Q + k) = wordHeight (wordX A) (wordY A) k at this
      rw [this]
  have cutQL : IsCut A (Q + (L - 1)) :=
    ⟨by rw [hN]; omega, by rw [height (L - 1) (by omega) (by omega)]; exact cutL.2⟩
  by_cases leave : L ≤ X + T
  · rw [cM_eq_zero_of_cut hA hN cutL (by omega) (by omega) (by omega),
      cM_eq_zero_of_cut hA hN cutQL (by omega) (by omega) fit]
  set n := L - 1 - c with hn
  have w : Window hA hN c n := by
    refine ⟨by omega, sep_of_isCut _ _ cutc, ?_⟩
    rw [show c + n = L - 1 by omega]
    exact sep_of_isCut _ _ cutL
  have w' : Window hA hN (Q + c) n := by
    refine ⟨by omega, sep_of_isCut _ _ cutQc, ?_⟩
    rw [show Q + c + n = Q + (L - 1) by omega]
    exact sep_of_isCut _ _ cutQL
  have mem : ∀ {s : ℕ} (v : Window hA hN s n) (i : Fin n), s + 1 + i.val < N →
      (i ∈ Slab.wS v ↔ wordY A (s + 1 + i.val) = 1) ∧
      (i ∈ Slab.wP v ↔ wordX A (s + 1 + i.val) = 1) := by
    intro s v i lt
    constructor
    · unfold Slab.wS boundaryY
      rw [mem_filter, mem_filter, mem_range, pos_val, hN]
      exact ⟨fun h => h.2.2, fun h => ⟨mem_univ _, by omega, h⟩⟩
    · unfold Slab.wP boundaryX
      rw [mem_filter, mem_filter, mem_range, pos_val, hN]
      exact ⟨fun h => h.2.1.2, fun h => ⟨mem_univ _, ⟨by omega, h⟩, by omega⟩⟩
  have ker : wK w = wK w' := by
    refine wK_congr w w' (Finset.ext fun i => ?_) (Finset.ext fun i => ?_)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    · have hi := i.isLt
      have e := words (c + 1 + i.val) (by omega) (by omega)
      rw [(mem w i (by omega)).1, (mem w' i (by omega)).1,
        show Q + c + 1 + i.val = Q + (c + 1 + i.val) by omega, e.2]
    · have hi := i.isLt
      have e := words (c + 1 + i.val) (by omega) (by omega)
      rw [(mem w i (by omega)).2, (mem w' i (by omega)).2,
        show Q + c + 1 + i.val = Q + (c + 1 + i.val) by omega, e.1]
  by_cases atEnd : X + T = c
  · omega
  have e := congrFun (congrFun ker ⟨X - c - 1, by omega⟩) ⟨X + T - c - 1, by omega⟩
  change SkewExistenceAyb.ent (cM hA hN) (c + 1 + (X - c - 1)) (N - (c + 1 + (X + T - c - 1)))
    = SkewExistenceAyb.ent (cM hA hN) (Q + c + 1 + (X - c - 1))
      (N - (Q + c + 1 + (X + T - c - 1))) at e
  rwa [show c + 1 + (X - c - 1) = X by omega, show c + 1 + (X + T - c - 1) = X + T by omega,
    show Q + c + 1 + (X - c - 1) = Q + X by omega,
    show Q + c + 1 + (X + T - c - 1) = Q + X + T by omega] at e

/-- **Relocation on the final strip at every reach**, away from the closing position. -/
theorem relocate_close_all (hA : IsConnectedSkew A) (hN : SkewGluing.span A = N)
    (H : NaturalHead (rotate A) N Q c b) (bQ : b ≤ Q) (cb : c < b) (room : Q + c < N)
    (strip : N - b < X + T) (QX : Q ≤ X) (fit : X + T < N) :
    SkewExistenceAyb.ent (cM hA hN) X (N - (X + T))
      = SkewExistenceAyb.ent (cM hA hN) (X - Q) (N - (X - Q + T)) := by
  have hA' := isConnectedSkew_rotate hA
  have hN' : SkewGluing.span (rotate A) = N := span_rotate.trans hN
  have turn : ∀ i j : ℕ, SkewExistenceAyb.ent (cM hA' hN') i j
      = SkewExistenceAyb.ent (cM hA hN) j i := fun i j => by
    rw [show cM hA' hN' = (cM hA hN)ᵀ from cM_rotate hA hN hN', Placements.ent_transpose]
  have key := relocate_open_all hA' hN' H bQ cb room (X := N - (X + T)) (T := T) (by omega)
    (by omega) (by omega)
  rw [turn, turn] at key
  rw [show N - (N - (X + T) + T) = X by omega,
    show N - (Q + (N - (X + T)) + T) = X - Q by omega,
    show Q + (N - (X + T)) = N - (X - Q + T) by omega] at key
  exact key

end SkewExistenceAyb.Placements
