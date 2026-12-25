/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMateGradeThreePostDefect

/-! Address and adjoint checks for the closing-port post comparison. -/

namespace SkewExistenceAyb.CyclicPass

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Clocks.StripRows SkewExistenceAyb.Forces SkewExistenceAyb.ForceInputs
  SkewExistenceAyb.History

/-- At a genuine reflected coordinate an input becomes a test and a test
becomes an input. This is a statement at the reflected address, not at the
same post index on a second heading. -/
theorem final_grade_three_post_turn_labels {A : Diagram} (hA : IsConnectedSkew A)
    {k : ℕ} (hk : k ≤ span A) :
    (span A - k ∈ boundaryX (rotate A) ↔ k ∈ boundaryY A) ∧
      (span A - k ∈ boundaryY (rotate A) ↔ k ∈ boundaryX A) := by
  rw [mem_boundaryX_rotate hA, mem_boundaryY_rotate hA, Nat.sub_sub_self hk]
  simp

/-- Where the physical kernel moves under turning. The row and incoming
column are both reflected and interchanged. -/
theorem final_grade_three_post_turn_entry {A : Diagram} {N i j : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N) (hi : i ≤ N) (hj : j ≤ N) :
    kernelEntry (isConnectedSkew_rotate hA) (span_rotate.trans hN) (N - j) (N - i) =
      kernelEntry hA hN i j := by
  unfold kernelEntry
  rw [Nat.sub_sub_self hi, cM_rotate hA hN (span_rotate.trans hN)]
  rw [ent_of_lt _ (by omega) (by omega), ent_of_lt _ (by omega) (by omega), transpose_apply]

/-- On the actual attached holder, a reflected post address is outside the
entire other post interval. If the holder were as short as `2D` the
address is before it; otherwise it is after it. This excludes using the
turn even before trying to switch from `rotate F` to `rotate G`. -/
theorem final_grade_three_post_turn_actual_disjoint {N D c r : ℕ}
    (DN : D ∣ N) (two : 2 * D ≤ N) (hc : 2 * c < D) (rfit : r < c) :
    (N = 2 * D ∧ N - (D + 1 + r) < D + 1) ∨
      (3 * D ≤ N ∧ D + c < N - (D + 1 + r)) := by
  by_cases eq : N = 2 * D
  · exact Or.inl ⟨eq, by omega⟩
  · have dp : D ∣ N - 2 * D := Nat.dvd_sub DN (dvd_mul_left D 2)
    have le := Nat.le_of_dvd (show 0 < N - 2 * D by omega) dp
    exact Or.inr ⟨by omega, by omega⟩

/-- The neutral private fragment turns to a genuine private fragment of a
possibly different cell. Its raw row read, however, turns to the next
head with a fixed row and a varying incoming column. Both are fitted. -/
theorem final_grade_three_post_turn_neutral_addresses {J f c r : ℕ}
    (J3 : 3 ≤ J) (c4 : 4 ≤ c) (cf : c + 4 ≤ f) (rfit : r ≤ f - c - 2) :
    let S := J * f + c
    let e := f + c
    let e' := (J - 2) * f + c
    let r' := f - c - 2 - r
    S - (e + 1 + r) = e' + 1 + r' ∧
      S - (e - 2) = (J - 1) * f + 2 ∧
      e' + 1 + r' < (J - 1) * f + 2 ∧
      (J - 1) * f + 2 < S ∧ e + 1 + r < S := by
  dsimp only
  have L : (J - 2) * f + 2 * f = J * f := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have M : (J - 1) * f + f = J * f := by
    calc
      (J - 1) * f + f = (J - 1 + 1) * f := by rw [Nat.add_mul, Nat.one_mul]
      _ = J * f := by rw [Nat.sub_add_cancel (by omega)]
  have B : 3 * f ≤ J * f := Nat.mul_le_mul_right f J3
  omega

private theorem post_turn_cut {A : Diagram} (hA : IsConnectedSkew A) {k : ℕ}
    (cut : IsCut A k) : IsCut (rotate A) (span A - 1 - k) := by
  refine ⟨by have := cut.1; rw [span_rotate]; omega, ?_⟩
  have kfit := cut.1
  rw [heightB_rotate hA (by omega), show span A - 1 - (span A - 1 - k) = k by omega]
  exact cut.2

/-- A cut-to-cut fragment turns to a cut-to-cut fragment at the reflected
position. Both cuts are transported from the original physical word. -/
theorem final_grade_three_post_turn_block_cuts {A : Diagram} {N a n : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N) (a0 : 0 < a)
    (before : IsCut A (a - 1)) (stop : IsCut A (a + n)) :
    let b := N - (a + n)
    0 < b ∧ IsCut (rotate A) (b - 1) ∧ IsCut (rotate A) (b + n) := by
  dsimp only
  have fit : a + n < N := hN ▸ stop.1
  have before' := post_turn_cut hA stop
  have stop' := post_turn_cut hA before
  rw [hN, show N - 1 - (a + n) = N - (a + n) - 1 by omega] at before'
  rw [hN, show N - 1 - (a - 1) = N - (a + n) + n by omega] at stop'
  exact ⟨by omega, before', stop'⟩

/-- A reflected physical gap has the antidiagonal transpose inverse.
In particular an original first-row weight becomes a **last-column**
weight, not a new first-row weight. -/
theorem final_grade_three_post_turn_block_inverse {A : Diagram} {N a n : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N) (a0 : 0 < a)
    (before : IsCut A (a - 1)) (stop : IsCut A (a + n))
    (b0 : 0 < N - (a + n)) (before' : IsCut (rotate A) (N - (a + n) - 1))
    (stop' : IsCut (rotate A) (N - (a + n) + n)) (x y : Fin (n + 1)) :
    (gapMask (isConnectedSkew_rotate hA) b0 before' stop').inverse x y =
      (gapMask hA a0 before stop).inverse y.rev x.rev := by
  have hN' : span (rotate A) = N := span_rotate.trans hN
  have fit : a + n < N := hN ▸ stop.1
  have fit' : N - (a + n) + n < N := by omega
  rw [gapMask_inverse _ hN' b0 before' stop' fit', gapMask_inverse _ hN a0 before stop fit,
    lM_rotate hA hN hN', submatrix_apply, transpose_apply]
  have pfit (k : Fin (n + 1)) : N - (a + n) + k.val < N + 1 := by have := k.isLt; omega
  have qfit (k : Fin (n + 1)) : a + k.val < N + 1 := by have := k.isLt; omega
  let p (k : Fin (n + 1)) : Fin (N + 1) := ⟨_, pfit k⟩
  let q (k : Fin (n + 1)) : Fin (N + 1) := ⟨_, qfit k⟩
  have vals (k : Fin (n + 1)) : (p k).rev = q k.rev := by
    apply Fin.ext
    simp only [p, q, Fin.val_rev]
    have := k.isLt
    omega
  change lM hA hN (p y).rev (p x).rev = lM hA hN (q y.rev) (q x.rev)
  rw [vals x, vals y]

/-- Both exact weights in a disputed bit charge, transported by the same
finite turn. The product against the heat matrix reverses order as well. -/
theorem final_grade_three_post_turn_weights {n : ℕ} {B Q : WeakMask n}
    (turn : ∀ x y, Q.inverse x y = B.inverse y.rev x.rev) (j : Fin (n + 1)) :
    B.inverse 0 j = Q.inverse j.rev (Fin.last n) ∧
      ((B.inverse * heatSquare n) 0 j - if (0 : Fin (n + 1)) = j then 1 else 0) =
        ((heatSquare n * Q.inverse) j.rev (Fin.last n) - if j.rev = Fin.last n then 1 else 0) := by
  classical
  have last : (Fin.last n).rev = 0 := Fin.rev_last n
  have inv : ∀ k : Fin (n + 1), Q.inverse k.rev (Fin.last n) = B.inverse 0 k := by
    intro k
    rw [turn, last, Fin.rev_rev]
  refine ⟨(inv j).symm, ?_⟩
  have H (i k : Fin (n + 1)) : heatSquare n i.rev k.rev = heatSquare n k i := by
    rw [heatSquare_apply, heatSquare_apply, Fin.val_rev, Fin.val_rev]
    have ii := i.isLt
    have ki := k.isLt
    congr 2
    omega
  have prod : (B.inverse * heatSquare n) 0 j = (heatSquare n * Q.inverse) j.rev (Fin.last n) := by
    simp only [mul_apply]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
    rw [Fin.revPerm_apply, H, inv, mul_comm]
  rw [prod]
  congr 1
  by_cases hj : j.rev = Fin.last n
  · have e := congrArg Fin.rev hj
    rw [Fin.rev_rev, last] at e
    simp [e]
  · have j0 : (0 : Fin (n + 1)) ≠ j := fun e => hj (e ▸ Fin.rev_zero n)
    simp [hj, j0]

/-- An earlier disputed entry cannot acquire first-row weight under this
reciprocity, even when the two genuine reflected blocks have equal length. -/
theorem final_grade_three_post_turn_weight_not_first {n : ℕ} (j k : Fin (n + 1))
    (early : j.val < n) : (j.rev, Fin.last n) ≠ ((0 : Fin (n + 1)), k) := by
  intro h
  have h₀ : j.rev.val = 0 := congrArg (fun p : Fin (n + 1) × Fin (n + 1) => p.1.val) h
  rw [Fin.val_rev] at h₀
  omega

/-- The balanced-block reciprocity law for a difference of two fitted
solves. It evaluates the reflected **last-column impulse** against the
reversed load; it is not the other first-row solve on its own load. -/
theorem final_grade_three_post_turn_common_stop {n : ℕ}
    {B Q Br Qr : WeakMask n}
    (tB : ∀ i j, Br.inverse i j = B.inverse j.rev i.rev)
    (tQ : ∀ i j, Qr.inverse i j = Q.inverse j.rev i.rev) (g : Fin (n + 1) → HField) :
    (B.inverse *ᵥ g) 0 - (Q.inverse *ᵥ g) 0 =
      ∑ j, g j.rev * (Br.inverse j (Fin.last n) - Qr.inverse j (Fin.last n)) := by
  change (∑ j, B.inverse 0 j * g j) - (∑ j, Q.inverse 0 j * g j) = _
  rw [← sum_sub_distrib]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
  rw [Fin.revPerm_apply, tB, tQ, Fin.rev_last, Fin.rev_rev]
  ring

private abbrev postAdj {N : ℕ} (X : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) :=
  Xᵀ.submatrix Fin.rev Fin.rev

private theorem postAdj_mul {N : ℕ} (X Y : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) :
    postAdj (X * Y) = postAdj Y * postAdj X := by
  ext i j
  change (X * Y) j.rev i.rev = (postAdj Y * postAdj X) i j
  simp only [mul_apply, postAdj, submatrix_apply, transpose_apply]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
  rw [Fin.revPerm_apply, Fin.rev_rev, mul_comm]

private theorem postAdj_toep (N : ℕ) (v : PowerSeries HField) :
    postAdj (toep N v) = toep N v := by
  ext i j
  change toep N v j.rev i.rev = toep N v i j
  exact toep_rev _ _ _

/-- The actual column amplitude and heat-test defect under turning. An
input amplitude turns into a left-unit-weighted **row** of the turned
inverse. A heat-test error turns into the row's **dual heat defect**, not
into a different incoming column's input amplitude. -/
theorem final_grade_three_post_turn_measured {A : Diagram} {N : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N) (x y : Fin (N + 1)) :
    let v := kernelLoad hA y
    let z := lM hA hN *ᵥ v
    let U := toep N (uS (isConnectedSkew_rotate hA))⁻¹
    let L := lM (isConnectedSkew_rotate hA) (span_rotate.trans hN)
    (z x = (U * L) y.rev x.rev) ∧
      (v x - (toep N hS *ᵥ z) x = (U * (1 - L * toep N hS)) y.rev x.rev) := by
  dsimp only
  let U := toep N (uS (isConnectedSkew_rotate hA))⁻¹
  let H := toep N hS
  let K := lM hA hN
  let L := lM (isConnectedSkew_rotate hA) (span_rotate.trans hN)
  have turnK : postAdj K = L := (lM_rotate hA hN (span_rotate.trans hN)).symm
  have turnU : postAdj U = U := postAdj_toep _ _
  have turnH : postAdj H = H := postAdj_toep _ _
  have t₁ : postAdj (K * U) = U * L := by rw [postAdj_mul, turnU, turnK]
  have t₂ : postAdj (H * (K * U)) = U * (L * H) := by
    rw [postAdj_mul, t₁, turnH, mul_assoc]
  have p₁ : (K * U) x y = (U * L) y.rev x.rev := by
    have eq := congrFun (congrFun t₁ y.rev) x.rev
    simpa only [submatrix_apply, transpose_apply, Fin.rev_rev] using eq
  have p₂ : (H * (K * U)) x y = (U * (L * H)) y.rev x.rev := by
    have eq := congrFun (congrFun t₂ y.rev) x.rev
    simpa only [submatrix_apply, transpose_apply, Fin.rev_rev] using eq
  have u : U x y = U y.rev x.rev := (toep_rev _ _ _).symm
  have amp : ∀ k, (K *ᵥ kernelLoad hA y) k = (K * U) k y := fun _ => rfl
  refine ⟨p₁, ?_⟩
  change U x y - (H *ᵥ (K *ᵥ kernelLoad hA y)) x = (U * (1 - L * H)) y.rev x.rev
  rw [show K *ᵥ kernelLoad hA y = (fun k => (K * U) k y) from funext amp]
  change U x y - (H * (K * U)) x y = _
  rw [u, p₂, mul_sub, mul_one, Matrix.sub_apply]

/-- The full neutral post block of the true chart is balanced and its
reflected mask is read at the reflected private address, with no cut
imposed at the preclosing site. For a three-cell outer, both genuine post
blocks begin at `f+c+1`, but reciprocity still exchanges the first row
with the last column. -/
theorem final_grade_three_post_neutral_block {χ : Chart} {f : ℕ}
    (hχ : χ.IsProperLegal) (hf : χ.period = f)
    {R : Diagram} (hR : RowWords R (span χ.D))
    (J3 : 3 ≤ span χ.D) (c4 : 4 ≤ χ.ω.width) (cf : χ.ω.width + 4 ≤ f) :
    let c := χ.ω.width
    let n := f - c - 2
    let A := χ.ω.compose R
    let a := f + c + 1
    let b := (span χ.D - 2) * f + c + 1
    ∃ (Q Qr : WeakMask n),
      IsCut A (a - 1) ∧ IsCut A (a + n) ∧
      IsCut (rotate A) (b - 1) ∧ IsCut (rotate A) (b + n) ∧
      Q.S = gapS A a n ∧ Q.P = gapP A a n ∧
      Qr.S = gapS (rotate A) b n ∧ Qr.P = gapP (rotate A) b n ∧
      ∀ i j, Qr.inverse i j = Q.inverse j.rev i.rev := by
  dsimp only
  let c := χ.ω.width
  let n := f - c - 2
  let A := χ.ω.compose R
  let a := f + c + 1
  let b := (span χ.D - 2) * f + c + 1
  let hA : IsConnectedSkew A := hχ.2.2.2.isConnectedSkew_compose hR.1
  have sp : span A = span χ.D * f + c := by
    rw [span_compose_nat hχ.2.2.2 hf hR.1, hR.2.1]
  obtain ⟨_, center, stop⟩ := final_grade_three_wrap_private_stop hχ hf hR (by omega)
  have a0 : 0 < a := by dsimp [a]; omega
  have before : IsCut A (a - 1) := by simpa [a, c] using center
  have after : IsCut A (a + n) := by
    rw [show a + n = 2 * f - 1 by dsimp [a, n, c]; omega]
    exact stop
  have eq : span A - (a + n) = b := by
    have e := (final_grade_three_post_turn_neutral_addresses J3 (c := c) (f := f)
      (r := n) c4 cf (by rfl)).1
    simpa [sp, a, b, n, Nat.sub_self] using e
  obtain ⟨b0, before', after'⟩ := final_grade_three_post_turn_block_cuts hA rfl a0 before after
  refine ⟨gapMask hA a0 before after, gapMask (isConnectedSkew_rotate hA) b0 before' after',
    before, after, ?_, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · change IsCut (rotate A) (b - 1)
    rwa [← eq]
  · change IsCut (rotate A) (b + n)
    rwa [← eq]
  · change gapS (rotate A) (span A - (a + n)) n = gapS (rotate A) b n
    rw [eq]
  · change gapP (rotate A) (span A - (a + n)) n = gapP (rotate A) b n
    rw [eq]
  · exact final_grade_three_post_turn_block_inverse hA rfl a0 before after b0 before' after'

/-- A balanced physical prefix removes all later loads from the first
response row. This is the cut's inverse identity on the measured load,
not formal truncation of a different mask. -/
private theorem post_first_row_cut {A : Diagram} {a m n : ℕ}
    (hA : IsConnectedSkew A) (a0 : 0 < a) (before : IsCut A (a - 1))
    (short : IsCut A (a + m)) (long : IsCut A (a + n)) (mn : m ≤ n) (g : ℕ → HField) :
    ((gapMask hA a0 before long).inverse *ᵥ fun j => g j.val) 0 =
      ((gapMask hA a0 before short).inverse *ᵥ fun j => g j.val) 0 := by
  let shortM := gapMask hA a0 before short
  let longM := gapMask hA a0 before long
  change (∑ j, longM.inverse 0 j * g j.val) = ∑ j, shortM.inverse 0 j * g j.val
  let emb (j : Fin (m + 1)) : Fin (n + 1) := ⟨j.val, by have := j.isLt; omega⟩
  symm
  refine sum_of_injOn emb (fun a _ b _ h => Fin.ext (congrArg (fun k : Fin (n + 1) => k.val) h))
    (fun _ _ => mem_univ _) (fun j _ no => ?_) (fun j _ => ?_)
  · have out : m < j.val := by
      by_contra hm
      exact no ⟨⟨j.val, by omega⟩, mem_univ _, Fin.ext rfl⟩
    have z : longM.inverse 0 j = 0 := by
      dsimp only [longM]
      rw [gapMask_inverse hA rfl a0 before long long.1]
      exact lM_eq_zero_of_cut hA rfl short (by change a + 0 ≤ a + m; omega)
        (by change a + m < a + j.val; omega)
    rw [z, zero_mul]
  · have same : shortM.inverse 0 j = longM.inverse 0 (emb j) := by
      dsimp only [shortM, longM]
      rw [gapMask_inverse hA rfl a0 before short short.1, gapMask_inverse hA rfl a0 before long long.1]
      rfl
    rw [same]

/-- A balanced block whose only mismatched letter is its last has a
genuine common cut just before that letter. A discrepancy there must be
the change `00 ↔ 11`, not an opening or a closing of an unbalanced block. -/
theorem final_grade_three_post_last_bit_common_cut {F A : Diagram} {a b n : ℕ}
    (hF : IsConnectedSkew F) (hA : IsConnectedSkew A) (a0 : 0 < a) (b0 : 0 < b)
    (n0 : 0 < n) (beforeF : IsCut F (a - 1)) (beforeA : IsCut A (b - 1))
    (stopF : IsCut F (a + n)) (stopA : IsCut A (b + n))
    (same : ∀ j < n, wordX F (a + j) = wordX A (b + j) ∧ wordY F (a + j) = wordY A (b + j))
    (diff : wordX F (a + n) ≠ wordX A (b + n) ∨ wordY F (a + n) ≠ wordY A (b + n)) :
    IsCut F (a + (n - 1)) ∧ IsCut A (b + (n - 1)) := by
  have synced (j : ℕ) (hj : j ≤ n) : heightB F (a - 1 + j) = heightB A (b - 1 + j) := by
    induction j with
    | zero => simpa using beforeF.2.trans beforeA.2.symm
    | succ j ih =>
      have bits := same j (by omega)
      rw [show a - 1 + (j + 1) = (a - 1 + j) + 1 by omega,
        show b - 1 + (j + 1) = (b - 1 + j) + 1 by omega,
        heightB_succ, heightB_succ, ih (by omega),
        show a - 1 + j + 1 = a + j by omega, show b - 1 + j + 1 = b + j by omega,
        bits.1, bits.2]
  have rel := synced n le_rfl
  rw [show a - 1 + n = a + (n - 1) by omega,
    show b - 1 + n = b + (n - 1) by omega] at rel
  have ff : a + (n - 1) < span F := by have := stopF.1; omega
  have fa : b + (n - 1) < span A := by have := stopA.1; omega
  have hf := stopF.2
  have ha := stopA.2
  nth_rewrite 1 [show a + n = a + (n - 1) + 1 by omega] at hf
  nth_rewrite 1 [show b + n = b + (n - 1) + 1 by omega] at ha
  rw [heightB_succ, show a + (n - 1) + 1 = a + n by omega] at hf
  rw [heightB_succ, show b + (n - 1) + 1 = b + n by omega] at ha
  have pos := (closedWord_wordX_wordY hF).height_pos _ ff
  change 0 < heightB F (a + (n - 1)) at pos
  have xF := (closedWord_wordX_wordY hF).binary_le (k := a + n) stopF.1.le
  have xA := (closedWord_wordX_wordY hA).binary_le (k := b + n) stopA.1.le
  have cut : heightB F (a + (n - 1)) = 1 := by
    rcases xF with ⟨x | x, y | y⟩ <;> rcases xA with ⟨x' | x', y' | y'⟩ <;>
      rw [x, y, x', y'] at diff <;> rw [x, y] at hf <;> rw [x', y'] at ha <;>
      simp at diff <;> omega
  exact ⟨⟨ff, cut⟩, ⟨fa, rel.symm.trans cut⟩⟩

/-- A first mismatch only at the final letter of a genuine common block
does not contribute to the loaded first row. This is a fitted subcase
with distinct masks; it uses the common cuts before the mismatch, not a
test or input charge cancellation at the disputed letter. -/
theorem final_grade_three_post_last_bit_no_charge {F A : Diagram} {a b n : ℕ}
    (hF : IsConnectedSkew F) (hA : IsConnectedSkew A) (a0 : 0 < a) (b0 : 0 < b)
    (n0 : 0 < n) (beforeF : IsCut F (a - 1)) (beforeA : IsCut A (b - 1))
    (stopF : IsCut F (a + n)) (stopA : IsCut A (b + n))
    (same : ∀ j < n, wordX F (a + j) = wordX A (b + j) ∧ wordY F (a + j) = wordY A (b + j))
    (diff : wordX F (a + n) ≠ wordX A (b + n) ∨ wordY F (a + n) ≠ wordY A (b + n))
    (g : ℕ → HField) :
    ∑ j, gradeThreePostDefectAt (gapMask hF a0 beforeF stopF) (gapMask hA b0 beforeA stopA) g j = 0 := by
  obtain ⟨cF, cA⟩ := final_grade_three_post_last_bit_common_cut hF hA a0 b0 n0 beforeF beforeA
    stopF stopA same diff
  rw [← final_grade_three_post_defect_sum,
    post_first_row_cut hF a0 beforeF cF stopF (Nat.sub_le _ _) g,
    post_first_row_cut hA b0 beforeA cA stopA (Nat.sub_le _ _) g]
  have eq : (gapMask hF a0 beforeF cF).inverse = (gapMask hA b0 beforeA cA).inverse := by
    apply inverse_congr <;> ext j
    all_goals
      have jn : j.val < n := by have := j.isLt; omega
      obtain ⟨x, y⟩ := same j.val jn
      have ff : a + j.val ≤ span F := by have := cF.1; omega
      have fa : b + j.val ≤ span A := by have := cA.1; omega
      simp [gapMask, gapS, gapP, boundaryX, boundaryY, ff, fa, x, y]
  rw [eq, sub_self]

/-- Actual common-stop reciprocity, tested on two genuine cut blocks.
Their reflected inverse difference occurs on the last column of the two
reflected blocks. Equality with another first-row load is not asserted. -/
theorem final_grade_three_post_genuine_common_stop {F A : Diagram} {N L a b n : ℕ}
    (hF : IsConnectedSkew F) (hN : span F = N)
    (hA : IsConnectedSkew A) (hL : span A = L) (a0 : 0 < a) (b0 : 0 < b)
    (beforeF : IsCut F (a - 1)) (beforeA : IsCut A (b - 1))
    (stopF : IsCut F (a + n)) (stopA : IsCut A (b + n))
    (g : Fin (n + 1) → HField) :
    let a' := N - (a + n)
    let b' := L - (b + n)
    ∃ (Br Qr : WeakMask n),
      Br.S = gapS (rotate F) a' n ∧ Br.P = gapP (rotate F) a' n ∧
      Qr.S = gapS (rotate A) b' n ∧ Qr.P = gapP (rotate A) b' n ∧
      ((gapMask hF a0 beforeF stopF).inverse *ᵥ g) 0 -
        ((gapMask hA b0 beforeA stopA).inverse *ᵥ g) 0 =
          ∑ j, g j.rev * (Br.inverse j (Fin.last n) - Qr.inverse j (Fin.last n)) := by
  dsimp only
  obtain ⟨af', bf', sf'⟩ := final_grade_three_post_turn_block_cuts hF hN a0 beforeF stopF
  obtain ⟨aa', ba', sa'⟩ := final_grade_three_post_turn_block_cuts hA hL b0 beforeA stopA
  refine ⟨gapMask (isConnectedSkew_rotate hF) af' bf' sf',
    gapMask (isConnectedSkew_rotate hA) aa' ba' sa', rfl, rfl, rfl, rfl, ?_⟩
  exact final_grade_three_post_turn_common_stop
    (final_grade_three_post_turn_block_inverse hF hN a0 beforeF stopF af' bf' sf')
    (final_grade_three_post_turn_block_inverse hA hL b0 beforeA stopA aa' ba' sa') g

end SkewExistenceAyb.CyclicPass
