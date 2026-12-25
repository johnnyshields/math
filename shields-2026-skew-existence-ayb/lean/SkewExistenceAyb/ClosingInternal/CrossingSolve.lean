/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ClosingInternal.BoundaryJoin
import SkewExistenceAyb.ForceInputs.Incoming
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Crossing solves against the initial head

The positive rows of a free head and its actual following weak portion, compared with the
initial copy, are determined by the closing-column response when all other visible entries
agree (`subsec:intermediate-overshoot`). The two translates are compared by subtracting these
reference comparisons after confinement; the two rank-one differences need not have the same
column ratios.
-/

namespace SkewExistenceAyb.ClosingInternal

open Finset Matrix SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Forces SkewExistenceAyb.ForceInputs

/-- A nonzero column of a rank-one matrix detects every nonzero row. -/
private theorem reference_column {ι κ : Type*} [Finite ι] [Fintype κ]
    {M : Matrix ι κ HField} {c : κ} (rr : M.rank ≤ 1)
    (active : ∃ a, M a c ≠ 0) (i : ι) (j : κ) (z : M i c = 0) : M i j = 0 := by
  classical
  let _ := Fintype.ofFinite ι
  let V := LinearMap.range M.mulVecLin
  obtain ⟨v, hv⟩ := (finrank_le_one_iff (K := HField) (V := V)).1 rr
  have col (q : κ) : (fun x => M x q) ∈ V := ⟨Pi.single q 1, by ext; simp⟩
  obtain ⟨a, ha⟩ := hv ⟨_, col c⟩
  obtain ⟨s, hs⟩ := hv ⟨_, col j⟩
  have a0 : a ≠ 0 := by
    obtain ⟨k, hk⟩ := active
    intro h
    exact hk (by simpa [h] using (congrFun (congrArg Subtype.val ha) k).symm)
  have vi : v.val i = 0 := by
    have eq : a * v.val i = 0 := (congrFun (congrArg Subtype.val ha) i).trans z
    exact (mul_eq_zero.1 eq).resolve_left a0
  exact (congrFun (congrArg Subtype.val hs) i).symm.trans (by
    change s * v.val i = 0
    rw [vi, mul_zero])

private theorem rank_eq_zero_entry {ι κ : Type*} [Finite ι] [Fintype κ]
    {M : Matrix ι κ HField} (r : M.rank = 0) (i : ι) (j : κ) : M i j = 0 := by
  classical
  let _ := Fintype.ofFinite ι
  have eq : LinearMap.range M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 r
  have hx : M.mulVecLin (Pi.single j 1) ∈ LinearMap.range M.mulVecLin := ⟨_, rfl⟩
  rw [eq, Submodule.mem_bot] at hx
  simpa using congrFun hx i

/-- The retained free-head comparison, on an actual cut window containing the head and the
following weak piece. `visible` leaves only the closing column on the retained upper triangle.
The full cut square uses the same column load at the two placements. The homogeneous union
bound (including the initial line, killed on positive rows) and its sharp visible completion
are the two halves of `lem:head-rank`. -/
theorem free_crossing_at {A : Diagram} {M G n : ℕ} (hA : IsConnectedSkew A) (hM : span A = M)
    (G0 : 0 < G) (before : IsCut A (G - 1)) (stop : IsCut A (G + n)) (Gn : G + n < M)
    (initial : IsCut A n) (c : Fin (n + 1))
    (visible : ∀ i j : Fin (n + 1), i ≤ j → i ≠ 0 → j ≠ c →
      kernelEntry hA hM (G + i.val) (G + j.val) = kernelEntry hA hM i.val j.val)
    (i j : Fin (n + 1)) (i0 : i ≠ 0)
    (close : kernelEntry hA hM (G + i.val) (G + c.val) = kernelEntry hA hM i.val c.val) :
    kernelEntry hA hM (G + i.val) (G + j.val) = kernelEntry hA hM i.val j.val := by
  classical
  obtain ⟨u0, mem, total⟩ := initial_window hA initial
  obtain ⟨W, WS, WP, head⟩ := initial_square total u0 mem
  let I := gapMask hA G0 before stop
  let U := toep n (uS hA)⁻¹
  let V := toep n (rightUnit hA)⁻¹
  let X := U * I.inverse * V - U * W.inverse * V
  have vn : PowerSeries.coeff 0 (rightUnit hA) = 1 := by
    rw [rightUnit, uS, PowerSeries.coeff_mk, uA_zero]
  have data := free_head_data total u0 mem I W WS WP head (E := V)
    (fun a b ab => by
      change toep n (rightUnit hA)⁻¹ a b = 0
      rw [toep, of_apply, ite_eq_right (not_le.2 ab)])
    (fun a => by
      change toep n (rightUnit hA)⁻¹ a a ≠ 0
      rw [toep, of_apply, ite_eq_left le_rfl, Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, vn, _root_.inv_one]
      exact one_ne_zero)
  have entry (a b : Fin (n + 1)) : kernelEntry hA hM (G + a.val) (G + b.val)
      - kernelEntry hA hM a.val b.val = -X a b := by
    obtain ⟨L, hL, eL⟩ := initial_entry hA hM initial (by omega) b
    have same : L = W.inverse := by
      refine paddedInverse_unique hL ?_
      have eq : initialS A n = (gapS A 0 n).erase 0 := by
        ext x
        rw [mem_erase]
        change x ∈ univ.filter _ ↔ x ≠ 0 ∧ x ∈ univ.filter _
        simp only [mem_filter, zero_add, mem_univ, true_and, and_comm, ne_eq]
        have ez : x.val = 0 ↔ x = 0 :=
          ⟨fun e => Fin.ext (show x.val = (0 : Fin (n + 1)).val from e), congrArg Fin.val⟩
        rw [ez]
      rw [eq, ← WS, ← WP]
      exact W.isPaddedInverse
    have col (L : Matrix (Fin (n + 1)) (Fin (n + 1)) HField) :
        (U *ᵥ -(L *ᵥ columnForcing hA n b)) a = -(U * L * V) a b := by
      rw [mulVec_neg, Pi.neg_apply, mulVec_mulVec]
      rfl
    rw [head_entry hA hM G0 before stop Gn b a, eL, same]
    change (U *ᵥ -(I.inverse *ᵥ columnForcing hA n b)) a -
      (U *ᵥ -(W.inverse *ᵥ columnForcing hA n b)) a = _
    rw [col, col, show X a b = (U * I.inverse * V) a b - (U * W.inverse * V) a b from rfl]
    ring
  let R : Finset (Fin (n + 1)) := ({0} : Finset (Fin (n + 1)))ᶜ
  let Y : Matrix R (Fin (n + 1)) HField := X.submatrix Subtype.val id
  have zi : i ∈ R := by simpa [R] using i0
  have complete (B : Matrix (Fin (n + 1)) (Fin (n + 1)) HField)
      (eq : ∀ a b, a ≤ b → a ≠ 0 → B a b = X a b) : Y.rank ≤ B.rank := by
    have r : rectRank X R (∅ : Finset (Fin (n + 1)))ᶜ ≤ B.rank :=
      ((data.head_rank).1.trans_le ((data.head_rank).2 B fun a b ab a0 _ =>
        eq a b ab (fun z => a0 (mem_singleton.2 z)))).trans (rank_submatrix_le _ _ _)
    let f : Fin (n + 1) → ((∅ : Finset (Fin (n + 1)))ᶜ : Finset (Fin (n + 1))) :=
      fun a => ⟨a, by simp⟩
    exact (rank_submatrix_le (X.submatrix (Subtype.val : R → Fin (n + 1)) Subtype.val) id f).trans r
  have off (a b : Fin (n + 1)) (ab : a ≤ b) (a0 : a ≠ 0) (bc : b ≠ c) : X a b = 0 := by
    have e := entry a b
    rw [visible a b ab a0 bc, sub_self, eq_comm, neg_eq_zero] at e
    exact e
  have eq : X i c = 0 := by simpa [close] using (entry i c).symm
  suffices X i j = 0 by rw [← sub_eq_zero, entry, this, neg_zero]
  by_cases active : ∃ a : R, Y a c ≠ 0
  · let B : Matrix (Fin (n + 1)) (Fin (n + 1)) HField :=
      Matrix.of fun a b => if b = c then X a c else 0
    have le : Y.rank ≤ 1 := by
      refine (complete B (fun a b ab a0 => ?_)).trans ?_
      · by_cases e : b = c
        · subst b
          simp [B]
        · simpa [B, e] using (off a b ab a0 e).symm
      let L : Matrix (Fin (n + 1)) (Fin 1) HField := Matrix.of fun a _ => X a c
      let E : Matrix (Fin 1) (Fin (n + 1)) HField := Matrix.of fun _ b => if b = c then 1 else 0
      have hB : B = L * E := by ext a b; simp [B, L, E, mul_apply, mul_ite]
      rw [hB]
      exact (rank_mul_le_left _ _).trans (rank_le_width _)
    exact reference_column le active ⟨i, zi⟩ j eq
  · push Not at active
    have z : Y.rank ≤ (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) HField).rank := by
      refine complete 0 fun a b ab a0 => ?_
      obtain rfl | bc := eq_or_ne b c
      · exact (active ⟨a, by simpa [R] using a0⟩).symm
      · exact (off a b ab a0 bc).symm
    rw [rank_zero, Nat.le_zero] at z
    exact rank_eq_zero_entry z ⟨i, zi⟩ j

private theorem two_mul_le_of_dvd_lt {D b : ℕ} (Db : D ∣ b) (lt : D < b) : 2 * D ≤ b := by
  obtain ⟨t, ht⟩ := Db
  have t2 : 2 ≤ t := by
    by_contra nt
    interval_cases t <;> simp at ht <;> omega
  rw [ht, mul_comm 2 D]
  exact Nat.mul_le_mul_left _ t2

private theorem kernel_cut_zero {A : Diagram} {M k i j : ℕ} (hA : IsConnectedSkew A)
    (hM : span A = M) (cut : IsCut A k) (ik : i ≤ k) (kj : k < j) (jM : j ≤ M) :
    kernelEntry hA hM i j = 0 :=
  cM_eq_zero_of_cut hA hM cut ik kj jM

/-- The actual cut window of a free head through a true stop of its following weak piece.
Only the head's retained visible entries are compared in the hypotheses; visibility on the
proper following piece and across the head's after-cut is derived. -/
theorem free_crossing_of_common_following {A : Diagram} {M G c n : ℕ}
    (hA : IsConnectedSkew A) (hM : span A = M)
    (G0 : 0 < G) (before : IsCut A (G - 1)) (after : IsCut A (G + c))
    (stop : IsCut A (G + n)) (Gn : G + n < M)
    (initialHead : IsCut A c) (initialStop : IsCut A n) (cn : c ≤ n)
    (s : gapS A (G + c + 1) (n - c - 1) = gapS A (c + 1) (n - c - 1))
    (p : gapP A (G + c + 1) (n - c - 1) = gapP A (c + 1) (n - c - 1))
    (visible : ∀ i j : ℕ, 0 < i → i ≤ j → j < c →
      kernelEntry hA hM (G + i) (G + j) = kernelEntry hA hM i j)
    {i j : ℕ} (i0 : 0 < i) (in_ : i ≤ n) (jn : j ≤ n)
    (close : kernelEntry hA hM (G + i) (G + c) = kernelEntry hA hM i c) :
    kernelEntry hA hM (G + i) (G + j) = kernelEntry hA hM i j := by
  refine free_crossing_at hA hM G0 before stop Gn initialStop ⟨c, by omega⟩ ?_
    ⟨i, by omega⟩ ⟨j, by omega⟩ (by intro e; have := congrArg Fin.val e; exact i0.ne' this) close
  intro a b ab a0 bc
  have al : a.val ≤ n := Nat.le_of_lt_succ a.isLt
  have bl : b.val ≤ n := Nat.le_of_lt_succ b.isLt
  have av : 0 < a.val := Nat.pos_of_ne_zero fun e => a0 (Fin.ext e)
  have bv : b.val ≠ c := fun e => bc (Fin.ext e)
  have ab' : a.val ≤ b.val := ab
  rcases lt_or_gt_of_ne bv with bhead | btail
  · exact visible _ _ av ab' bhead
  by_cases across : a.val ≤ c
  · exact (kernel_cut_zero hA hM after (by omega) (by omega) (by omega)).trans
      (kernel_cut_zero hA hM initialHead across btail (by omega)).symm
  set m := n - c - 1 with hm
  let x : Fin (m + 1) := ⟨a.val - (c + 1), by omega⟩
  let y : Fin (m + 1) := ⟨b.val - (c + 1), by omega⟩
  have stop₁ : IsCut A (G + c + 1 + m) := by rwa [show G + c + 1 + m = G + n by omega]
  have stop₂ : IsCut A (c + 1 + m) := by rwa [show c + 1 + m = n by omega]
  have before₁ : IsCut A (G + c + 1 - 1) := by simpa using after
  have before₂ : IsCut A (c + 1 - 1) := by simpa using initialHead
  have h₁ := head_entry hA hM (by omega) before₁ stop₁ (by omega) y x
  have h₂ := head_entry hA hM (by omega) before₂ stop₂ (by omega) y x
  have same := inverse_congr
    (W := gapMask hA (by omega) before₁ stop₁) (W' := gapMask hA (by omega) before₂ stop₂) s p
  rw [same, ← h₂] at h₁
  have xv : (x : ℕ) = a.val - (c + 1) := rfl
  have yv : (y : ℕ) = b.val - (c + 1) := rfl
  rwa [show G + c + 1 + x.val = G + a.val by omega,
    show G + c + 1 + y.val = G + b.val by omega,
    show c + 1 + x.val = a.val by omega, show c + 1 + y.val = b.val by omega] at h₁

/-- Subtract the two actual comparisons only after vanishing of each of the two responses
against the initial head, on a given positive row. This is not a rank bound on the difference
of the translates. -/
theorem translate_crossing_of_reference {A : Diagram} {M G G' n : ℕ}
    (hA : IsConnectedSkew A) (hM : span A = M) (initial : IsCut A n)
    (G0 : 0 < G) (before : IsCut A (G - 1)) (after : IsCut A (G + n)) (Gn : G + n < M)
    (G'0 : 0 < G') (before' : IsCut A (G' - 1)) (after' : IsCut A (G' + n)) (G'n : G' + n < M)
    (c i j : Fin (n + 1)) (i0 : i ≠ 0)
    (visible : ∀ a b : Fin (n + 1), a ≤ b → a ≠ 0 → b ≠ c →
      kernelEntry hA hM (G + a.val) (G + b.val) = kernelEntry hA hM a.val b.val)
    (visible' : ∀ a b : Fin (n + 1), a ≤ b → a ≠ 0 → b ≠ c →
      kernelEntry hA hM (G' + a.val) (G' + b.val) = kernelEntry hA hM a.val b.val)
    (close : kernelEntry hA hM (G + i.val) (G + c.val) = kernelEntry hA hM i.val c.val)
    (close' : kernelEntry hA hM (G' + i.val) (G' + c.val) = kernelEntry hA hM i.val c.val) :
    kernelEntry hA hM (G + i.val) (G + j.val) = kernelEntry hA hM (G' + i.val) (G' + j.val) :=
  (free_crossing_at hA hM G0 before after Gn initial c visible i j i0 close).trans
    (free_crossing_at hA hM G'0 before' after' G'n initial c visible' i j i0 close').symm

open SkewExistenceAyb.History in
/-- A preopening column at a free head uses its actual incoming load. The same load on each
placement, and equality of the earlier normalized term, let us pass to the auxiliary initial
square and then subtract. The earlier term is retained; it is not replaced by zero. -/
theorem incoming_crossing_of_reference {A : Diagram} {M G G' n : ℕ}
    (hA : IsConnectedSkew A) (hM : span A = M) (initial : IsCut A n)
    (G0 : 0 < G) (before : IsCut A (G - 1)) (after : IsCut A (G + n)) (Gn : G + n < M)
    (G'0 : 0 < G') (before' : IsCut A (G' - 1)) (after' : IsCut A (G' + n)) (G'n : G' + n < M)
    (c i : Fin (n + 1)) (i0 : i ≠ 0) (j j' : Fin (M + 1))
    (visible : ∀ a b : Fin (n + 1), a ≤ b → a ≠ 0 → b ≠ c →
      kernelEntry hA hM (G + a.val) (G + b.val) = kernelEntry hA hM a.val b.val)
    (visible' : ∀ a b : Fin (n + 1), a ≤ b → a ≠ 0 → b ≠ c →
      kernelEntry hA hM (G' + a.val) (G' + b.val) = kernelEntry hA hM a.val b.val)
    (close : kernelEntry hA hM (G + i.val) (G + c.val) = kernelEntry hA hM i.val c.val)
    (close' : kernelEntry hA hM (G' + i.val) (G' + c.val) = kernelEntry hA hM i.val c.val)
    (load : gapLoad hA hM G n Gn (kernelLoad hA j) = gapLoad hA hM G' n G'n (kernelLoad hA j'))
    (early : earlierTerm hA hM G j i.val = earlierTerm hA hM G' j' i.val) :
    kernelEntry hA hM (G + i.val) j.val = kernelEntry hA hM (G' + i.val) j'.val := by
  let I := gapMask hA G0 before after
  let I' := gapMask hA G'0 before' after'
  let U := toep n (uS hA)⁻¹
  let E := toep n (rightUnit hA)⁻¹
  have ev (a : Fin (n + 1)) :
      (U * I.inverse * E) i a = (U * I'.inverse * E) i a := by
    have e := translate_crossing_of_reference hA hM initial G0 before after Gn G'0 before' after'
      G'n c i a i0 visible visible' close close'
    rw [head_entry hA hM G0 before after Gn a i, head_entry hA hM G'0 before' after' G'n a i,
      mulVec_neg, mulVec_neg, Pi.neg_apply, Pi.neg_apply, neg_inj,
      mulVec_mulVec, mulVec_mulVec] at e
    exact e
  have Eunit : E * toep n (rightUnit hA) = 1 := by
    change toep n (rightUnit hA)⁻¹ * toep n (rightUnit hA) = 1
    rw [toep_mul, PowerSeries.inv_mul_cancel, toep_one]
    rw [rightUnit, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, uS,
      PowerSeries.coeff_mk, uA_zero]
    exact one_ne_zero
  have er (a : Fin (n + 1)) : (U * I.inverse) i a = (U * I'.inverse) i a := by
    have eq : (U * I.inverse * E * toep n (rightUnit hA)) i a =
        (U * I'.inverse * E * toep n (rightUnit hA)) i a := by
      rw [mul_apply, mul_apply]
      exact sum_congr rfl fun k _ => by rw [ev k]
    rwa [Matrix.mul_assoc (U * I.inverse), Matrix.mul_assoc (U * I'.inverse), Eunit,
      Matrix.mul_one, Matrix.mul_one] at eq
  rw [entry_on_gap hA hM G0 before after Gn j i, entry_on_gap hA hM G'0 before' after' G'n j' i,
    load, early, add_left_inj, mulVec_neg, mulVec_neg, Pi.neg_apply, Pi.neg_apply, neg_inj,
    mulVec_mulVec, mulVec_mulVec]
  change ∑ k, (U * I.inverse) i k * _ = ∑ k, (U * I'.inverse) i k * _
  exact sum_congr rfl fun k _ => by rw [er k]

open SkewExistenceAyb.History in
open PowerSeries (coeff) in
/-- Two cut-off preceding weak tails with the same masks give the same actual corrected load
and the same contribution from below the opening. `p` measures from the opening back to the
incoming input. The loads include every solution coefficient in the preceding tail. -/
theorem common_tail_forcing {A : Diagram} {M t t' w n p : ℕ}
    (hA : IsConnectedSkew A) (hM : span A = M)
    (t0 : 0 < t) (t'0 : 0 < t')
    (before : IsCut A (t - 1)) (before' : IsCut A (t' - 1))
    (after : IsCut A (t + w)) (after' : IsCut A (t' + w))
    (fit : t + w + 1 + n < M) (fit' : t' + w + 1 + n < M)
    (s : gapS A t w = gapS A t' w) (q : gapP A t w = gapP A t' w)
    (p0 : 0 < p) (pw : p ≤ w + 1) :
    let j : Fin (M + 1) := ⟨t + w + 1 - p, by omega⟩
    let j' : Fin (M + 1) := ⟨t' + w + 1 - p, by omega⟩
    gapLoad hA hM (t + w + 1) n fit (kernelLoad hA j) =
      gapLoad hA hM (t' + w + 1) n fit' (kernelLoad hA j') ∧
    ∀ i, earlierTerm hA hM (t + w + 1) j i = earlierTerm hA hM (t' + w + 1) j' i := by
  dsimp only
  let j (a : ℕ) (fits : a + w + 1 + n < M) : Fin (M + 1) :=
    ⟨a + w + 1 - p, by omega⟩
  have col (a : ℕ) (fits : a + w + 1 + n < M) :
      lM hA hM *ᵥ kernelLoad hA (j a fits) = colSol hA hM (a + w + 1 - p) := by
    unfold colSol
    congr 1
    exact funext fun k => toep_apply_col _ k _
  have past (a : ℕ) (a0 : 0 < a) (bcut : IsCut A (a - 1)) (acut : IsCut A (a + w))
      (fits : a + w + 1 + n < M) (v : PowerSeries HField) (k : ℕ) :
      ∑ x ∈ univ.filter (fun x : Fin (M + 1) => x.val < a + w + 1),
          coeff (a + w + 1 + k - x.val) v * (lM hA hM *ᵥ kernelLoad hA (j a fits)) x =
        ∑ x : Fin (w + 1), coeff (w + 1 + k - x.val) v *
          ((gapMask hA a0 bcut acut).inverse *ᵥ
            fun u => coeff u.val ((rightUnit hA)⁻¹ * PowerSeries.X ^ (w + 1 - p))) x := by
    rw [col a fits]
    let emb (x : Fin (w + 1)) : Fin (M + 1) := ⟨a + x.val, by have := x.isLt; omega⟩
    have val (x : Fin (w + 1)) : (emb x).val = a + x.val := rfl
    have hinj : Function.Injective emb := fun x y e =>
      Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
    symm
    refine sum_of_injOn emb hinj.injOn (fun x _ => ?_) (fun x hx hx' => ?_) (fun x _ => ?_)
    · have := x.isLt
      exact mem_filter.2 ⟨mem_univ _, by rw [val]; omega⟩
    · have hx₁ := (mem_filter.1 hx).2
      have lt : x.val < a := by
        by_contra h
        have e : x.val - a < w + 1 := by omega
        exact hx' ⟨⟨x.val - a, e⟩, mem_univ _,
          Fin.ext (show a + (x.val - a) = x.val by omega)⟩
      rw [colSol_eq_zero_of_cut hA hM bcut (by omega) x (by omega), mul_zero]
    · rw [val, show a + w + 1 + k - (a + x.val) = w + 1 + k - x.val by omega]
      exact congrArg (_ * ·) (colSol_block hA hM a0 bcut acut (by omega) pw x).symm
  have old (v : PowerSeries HField) (k : ℕ) :
      ∑ x ∈ univ.filter (fun x : Fin (M + 1) => x.val < t + w + 1),
          coeff (t + w + 1 + k - x.val) v * (lM hA hM *ᵥ kernelLoad hA (j t fit)) x =
        ∑ x ∈ univ.filter (fun x : Fin (M + 1) => x.val < t' + w + 1),
          coeff (t' + w + 1 + k - x.val) v * (lM hA hM *ᵥ kernelLoad hA (j t' fit')) x := by
    rw [past t t0 before after fit, past t' t'0 before' after' fit',
      inverse_congr (W := gapMask hA t0 before after) (W' := gapMask hA t'0 before' after') s q]
  constructor
  · funext k
    unfold gapLoad
    have heat (a : ℕ) (r : a + w + 1 + n < M) (x : Fin (M + 1))
        (hx : x.val < a + w + 1) :
        toep M hS ⟨a + w + 1 + k.val, by have := k.isLt; omega⟩ x =
          coeff (a + w + 1 + k.val - x.val) hS := by
      rw [toep, of_apply, ite_eq_left (by change x.val ≤ a + w + 1 + k.val; omega)]
    have rhs (a : ℕ) (r : a + w + 1 + n < M) :
        kernelLoad hA (j a r) ⟨a + w + 1 + k.val, by have := k.isLt; omega⟩ =
          coeff (k.val + p) (rightUnit hA)⁻¹ := by
      unfold kernelLoad
      rw [toep, of_apply, ite_eq_left (by change a + w + 1 - p ≤ a + w + 1 + k.val; omega)]
      rw [show a + w + 1 + k.val - (a + w + 1 - p) = k.val + p by omega, rightUnit]
    change kernelLoad hA (j t fit) _ - _ = kernelLoad hA (j t' fit') _ - _
    rw [rhs t fit, rhs t' fit']
    congr 1
    refine (sum_congr rfl fun x hx => ?_).trans ((old hS k.val).trans
      (sum_congr rfl fun x hx => ?_))
    · rw [heat t fit x (mem_filter.1 hx).2]
    · rw [heat t' fit' x (mem_filter.1 hx).2]
  · intro i
    change earlierTerm hA hM (t + w + 1) (j t fit) i =
      earlierTerm hA hM (t' + w + 1) (j t' fit') i
    unfold earlierTerm
    rw [old _ i]

/-- At the true terminal, a strictly preterminal column satisfies the omitted heat test. The
test is recovered by pairing over the entire actual preceding solution with the reversed right
unit (`lem:head-rank`); the last column itself is not covered. -/
theorem actual_terminal_test {A : Diagram} {M : ℕ} (hA : IsConnectedSkew A)
    (hM : span A = M) (j : Fin (M + 1)) (preterminal : j ≠ Fin.last M) :
    (toep M hS *ᵥ colSol hA hM j.val) (Fin.last M) =
      PowerSeries.coeff M ((rightUnit hA)⁻¹ * PowerSeries.X ^ j.val) := by
  classical
  let v := rightUnit hA
  let w : Fin (M + 1) → HField := fun x => PowerSeries.coeff x.rev.val v
  let y := colSol hA hM j.val
  let f := toep M v⁻¹ *ᵥ Pi.single j 1
  have pair (a : PowerSeries HField) (s : Fin (M + 1)) :
      (w ᵥ* toep M a) s = PowerSeries.coeff s.rev.val (a * v) := by
    have coefficient : (toep M a *ᵥ vec M v) s.rev = PowerSeries.coeff s.rev.val (a * v) := by
      rw [toep_mulVec_vec]
      rfl
    rw [← coefficient]
    change ∑ x, w x * toep M a x s = ∑ x, toep M a s.rev x * vec M v x
    rw [← Equiv.sum_comp Fin.revPerm fun x => toep M a s.rev x * vec M v x]
    refine sum_congr rfl fun x _ => ?_
    have anti : toep M a x s = toep M a s.rev x.rev := by
      simp only [toep, of_apply, Fin.rev_le_rev]
      refine if_congr Iff.rfl (congrArg (fun k => PowerSeries.coeff k a) ?_) rfl
      rw [Fin.val_rev, Fin.val_rev]
      have := x.isLt
      have := s.isLt
      omega
    rw [anti, mul_comm]
    rfl
  have reverse_val (x : Fin (M + 1)) : x.rev.val = M - x.val := by
    rw [Fin.val_rev]
    omega
  have fin_val (x : Fin (M + 1)) : M - x.rev.val = x.val := by
    rw [reverse_val]
    have := x.isLt
    omega
  have unit (k : Fin (M + 1)) (hx : k.val ∉ boundaryX A) : w k = 0 := by
    change PowerSeries.coeff k.rev.val (uS (isConnectedSkew_rotate hA)) = 0
    rw [uS, PowerSeries.coeff_mk]
    apply (isInput_uA (isConnectedSkew_rotate hA)).support
    rw [mem_boundaryY_rotate hA, hM, fin_val]
    exact fun h => hx h.2
  have v0 : PowerSeries.coeff 0 v = 1 := by
    change PowerSeries.coeff 0 (uS (isConnectedSkew_rotate hA)) = 1
    rw [uS, PowerSeries.coeff_mk, uA_zero]
  have heat0 : w ⬝ᵥ (toep M hS *ᵥ y) = 0 := by
    rw [dotProduct_mulVec]
    refine sum_eq_zero fun x _ => ?_
    by_cases valid : x.val ∈ boundaryY A ∧ x.val ≠ 0
    · have tst : x.rev.val ∈ boundaryX (rotate A) := by
        rw [mem_boundaryX_rotate hA, hM, fin_val]
        exact ⟨Nat.le_of_lt_succ x.rev.isLt, valid.1⟩
      rw [pair, show v = uS (isConnectedSkew_rotate hA) from rfl, coeff_hS_mul_uS,
        vA_test (isConnectedSkew_rotate hA) tst (by rw [span_rotate, hM, reverse_val]; omega),
        zero_mul]
    · have z : y x = 0 := (sum_eq_zero fun k _ => by
        rw [(isProperInv_lM hA hM).row_eq_zero valid, zero_mul] :
        ∑ k, lM hA hM x k * vec M ((rightUnit hA)⁻¹ * PowerSeries.X ^ j.val) k = 0)
      rw [z, mul_zero]
  have force0 : w ⬝ᵥ f = 0 := by
    have vc : PowerSeries.constantCoeff v ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, v0]
      exact one_ne_zero
    have pos : j.rev.val ≠ 0 := fun e => preterminal
      (Fin.rev_injective (Fin.ext (by rw [Fin.rev_last, Fin.val_zero]; exact e)))
    rw [show f = toep M v⁻¹ *ᵥ Pi.single j 1 from rfl, dotProduct_mulVec, dotProduct_single_one,
      pair, PowerSeries.inv_mul_cancel _ vc, PowerSeries.coeff_one, ite_eq_right pos]
  have fval (k : Fin (M + 1)) :
      f k = PowerSeries.coeff k.val ((rightUnit hA)⁻¹ * PowerSeries.X ^ j.val) := by
    change (toep M v⁻¹ *ᵥ Pi.single j 1) k = _
    rw [mulVec_single_one]
    exact toep_apply_col _ k j
  have e : w ⬝ᵥ (toep M hS *ᵥ y - f) =
      w (Fin.last M) * ((toep M hS *ᵥ y) (Fin.last M) - f (Fin.last M)) := by
    refine sum_eq_single (Fin.last M) (fun k _ kk => ?_) fun ne => absurd (mem_univ _) ne
    by_cases hx : k.val ∈ boundaryX A
    · have kn : k.val ≠ M := fun e => kk (Fin.ext e)
      rw [Pi.sub_apply, colSol_test hA hM j.val k hx kn, fval, sub_self, mul_zero]
    · rw [unit k hx, zero_mul]
  have wlast : w (Fin.last M) = 1 := by
    change PowerSeries.coeff (Fin.last M).rev.val v = 1
    rw [Fin.rev_last, Fin.val_zero, v0]
  rwa [dotProduct_sub, heat0, force0, sub_zero, wlast, one_mul, fval, Fin.val_last,
    eq_comm, sub_eq_zero] at e

/-- The instance of boundary confinement required for each actual initial-reference comparison.
The cycle is for a family containing the reference differences, not the already-subtracted
translate differences. -/
theorem reference_close_of_cycle {A : Diagram} {M b c d D H : ℕ} [NeZero b]
    {Q : ℕ → ZMod b → HField} {ι : Type*} {r : ι → ℕ → HField}
    (hA : IsConnectedSkew A) (hM : span A = M)
    (lists : SkewExistenceAyb.Slab.SlabLists b d c 0 Q)
    (step : SkewExistenceAyb.Slab.SlabStep b d c 0 Q D)
    (cycle : BoundaryCycle c 0 D Q r) (site : ι)
    (actual : ∀ i, 0 < i → i < D →
      r site i = kernelEntry hA hM (H + i) (H + c) - kernelEntry hA hM i c)
    {i : ℕ} (i0 : 0 < i) (iD : i < D) :
    kernelEntry hA hM (H + i) (H + c) = kernelEntry hA hM i c := by
  have z := boundary_confine_cycle lists step cycle site i i0 iD
  rw [actual i i0 iD] at z
  exact sub_eq_zero.1 z

/-- The geometric continuation needed by the free-head solve: cuts at actual stops and common
labels, through a stop at or beyond the last tested row. -/
def HeadContinuation (A : Diagram) (G c D : ℕ) : Prop :=
  ∃ m, D ≤ m + 1 ∧ G + m < span A ∧ IsCut A (G + m) ∧ IsCut A m ∧
    gapS A (G + c + 1) (m - c - 1) = gapS A (c + 1) (m - c - 1) ∧
    gapP A (G + c + 1) (m - c - 1) = gapP A (c + 1) (m - c - 1)

section Windows

open SkewExistenceAyb.Placements SkewExistenceAyb.Slab

variable {F G : Diagram} {l b c D N q q' : ℕ} {h : Coequal F G l}
  {hr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0}

/-- Compare actual translates after confinement against the initial reference at each head.
This closes both the row and the continued-column conclusion needed by `EndInputs`. -/
theorem window_crossing_of_reference [NeZero b] (cb : c < D) (Db : D < b)
    (cuts : HeadCuts F l b c)
    (phase : ((q + 1 : ℕ) : ZMod b) = 0) (phase' : ((q' + 1 : ℕ) : ZMod b) = 0)
    (low : 8 * b ≤ q) (low' : 8 * b ≤ q')
    (room : q + N * b + 8 * b + c < l) (room' : q' + N * b + 8 * b + c < l)
    (visible : HeadsAgainstInitial h.left h.span_left b c D N q)
    (visible' : HeadsAgainstInitial h.left h.span_left b c D N q')
    (continuation : ∀ H, b ∣ H → q + 1 ≤ H + 8 * b → H < q + 1 + (N * b + 8 * b) →
      HeadContinuation F H c D)
    (continuation' : ∀ H, b ∣ H → q' + 1 ≤ H + 8 * b → H < q' + 1 + (N * b + 8 * b) →
      HeadContinuation F H c D)
    (close : ∀ r, r = q ∨ r = q' → ∀ H, b ∣ H → r + 1 ≤ H + 8 * b →
      H < r + 1 + (N * b + 8 * b) → ∀ i, 0 < i → i < D →
        kernelEntry h.left h.span_left (H + i) (H + c) = kernelEntry h.left h.span_left i c) :
    RowsVanish (Near b N) b c (winDiff h h hr hr q q') D ∧
      CrossingClosing (Near b N) b c (winDiff h h hr hr q q') D := by
  have init : IsCut F c := by simpa using cuts.after 0 (by omega)
  have entry : ∀ z, IsHead b N z → ∀ i j : ℕ, 0 < i → i < D → j ≤ c →
      winDiff h h hr hr q q' (z + i) (z + j) = 0 := by
    intro z hz i j i0 iD jc
    obtain ⟨H, hH, H0, hbefore, hafter, _, bH, aH, uH⟩ :=
      head_of_window cuts phase low room hz.1 hz.2.1 hz.2.2
    obtain ⟨H', hH', H'0, hbefore', hafter', _, bH', aH', uH'⟩ :=
      head_of_window cuts phase' low' room' hz.1 hz.2.1 hz.2.2
    have one (K : ℕ) (K0 : 0 < K) (kb : IsCut F (K - 1)) (ka : IsCut F (K + c))
        (v : AgainstInitial h.left h.span_left c D K) (w : HeadContinuation F K c D)
        (e : kernelEntry h.left h.span_left (K + i) (K + c) = kernelEntry h.left h.span_left i c) :
        kernelEntry h.left h.span_left (K + i) (K + j) = kernelEntry h.left h.span_left i j := by
      obtain ⟨m, Dm, fits, stop, initialStop, s, p⟩ := w
      rw [h.span_left] at fits
      refine free_crossing_of_common_following h.left h.span_left K0 kb ka stop fits init
        initialStop (by omega) s p ?_ i0 (by omega) (by omega) e
      intro a a' a0 aa ac
      by_contra ne
      have le := Nat.le_of_dvd a0 (v.1 a a' a0 aa ac ne).1
      omega
    have a := one H H0 hbefore hafter (visible H bH aH uH) (continuation H bH aH uH)
      (close q (Or.inl rfl) H bH aH uH i i0 iD)
    have a' := one H' H'0 hbefore' hafter' (visible' H' bH' aH' uH')
      (continuation' H' bH' aH' uH') (close q' (Or.inr rfl) H' bH' aH' uH' i i0 iD)
    have ent (x y : ℕ) (yl : y ≤ l) :
        (h.board 0 hr).ent (x : ℕ) (y : ℕ) = kernelEntry h.left h.span_left x y := by
      change cint (SkewExistenceAyb.ent (cM h.left h.span_left)) _ ((l : ℤ) - y) = _
      unfold cint kernelEntry
      rw [ite_eq_left (by omega), Int.toNat_natCast, show ((l : ℤ) - y).toNat = l - y by omega]
    unfold winDiff
    rw [show (q : ℤ) + 1 + (z + i) = ((H + i : ℕ) : ℤ) by omega,
      show (q : ℤ) + 1 + (z + j) = ((H + j : ℕ) : ℤ) by omega,
      show (q' : ℤ) + 1 + (z + i) = ((H' + i : ℕ) : ℤ) by omega,
      show (q' : ℤ) + 1 + (z + j) = ((H' + j : ℕ) : ℤ) by omega,
      ent _ _ (by omega), ent _ _ (by omega), sub_eq_zero, a, a']
  have col : ∀ z, IsHead b N z → ∀ i : ℕ, 0 < i → i < D →
      winDiff h h hr hr q q' (z + i) (z + c) = 0 :=
    fun z hz i i0 iD => entry z hz i c i0 iD le_rfl
  exact ⟨rowsVanish_of_span (by omega) cb col
    (fun z hz i j i0 iD jc ne => False.elim (ne (entry z hz i j i0 iD jc.le))),
    crossingClosing_of_column cb Db col⟩

/-- On rotation the actual turned translate is the difference of the two physical
turned windows, not an abstract reflected mask. -/
theorem turned_window_crossing_of_reference {s : ℕ}
    (fit : q + s + 2 ≤ l) (fit' : q' + s + 2 ≤ l)
    (actual : RowsVanish (Near b N) b c
        (winDiff h.rot h.rot (reach_rot hr) (reach_rot hr)
          (l - (q + s + 2)) (l - (q' + s + 2))) D ∧
      CrossingClosing (Near b N) b c
        (winDiff h.rot h.rot (reach_rot hr) (reach_rot hr)
          (l - (q + s + 2)) (l - (q' + s + 2))) D) :
    RowsVanish (Near b N) b c (turned s (winDiff h h hr hr q q')) D ∧
      CrossingClosing (Near b N) b c (turned s (winDiff h h hr hr q q')) D := by
  have e := winDiff_rot (h := h) (h' := h) (hreach := hr) (hreach' := hr)
    (m := s) fit fit'
  simpa only [← e, Nat.add_assoc] using actual

end Windows

section SlabArm

open SkewExistenceAyb.Slab

private theorem kernelEntry_actual_turn {A : Diagram} {M : ℕ} (hA : IsConnectedSkew A)
    (hM : span A = M) (hT : span (rotate A) = M) {i j : ℕ} (iM : i ≤ M) (jM : j ≤ M) :
    kernelEntry (isConnectedSkew_rotate hA) hT (M - j) (M - i) = kernelEntry hA hM i j := by
  unfold kernelEntry
  rw [show M - (M - i) = i by omega, cM_rotate hA hM hT]
  rw [ent_of_lt _ (by omega) (by omega), ent_of_lt _ (by omega) (by omega), transpose_apply]

/-- The second arm within a physical slab has the two prescribed least residues. The common
lower units and visible comparison are for whole cut squares. The two nonzero witnesses are
kernel entries against the same reference, at the actual varying column and its actual turn;
the varying start is an interior multiple of `D`, not necessarily a period head. -/
theorem slab_boundary_arm {A B : Diagram} {M M' s s' n b c D x k g u : ℕ}
    {hA : IsConnectedSkew A} {hM : span A = M} {hB : IsConnectedSkew B} {hM' : span B = M'}
    (w : Window hA hM s n) (w' : Window hB hM' s' n)
    (units : CommonUnits hA hB n) (visible : CornersOnly w w' c D x)
    (Db : D ∣ b) (D0 : 0 < D) (kD : k < D) (uk : u ≤ k)
    (g0 : 0 < g) (ib : k + g < b)
    {i j : Fin n} (ri : x + i.val = k + g) (cj : x + j.val = g + c + u)
    (ne : (wK w - wK w') i j ≠ 0) :
    ∃ z y : Fin n, y.val = z.val + c ∧ D ∣ x + z.val ∧
      z.val ≤ i.val ∧ j.val ≤ y.val ∧
      i.val - z.val = ((g : ZMod b) + (k : ZMod b)).val % D ∧
      y.val - j.val = (-(g : ZMod b) - (u : ZMod b)).val % D ∧
      (i.val - z.val) + (y.val - j.val) = k - u ∧
      kernelEntry hA hM (s + 1 + i.val) (s + 1 + y.val) ≠
        kernelEntry hB hM' (s' + 1 + i.val) (s' + 1 + y.val) ∧
      kernelEntry (isConnectedSkew_rotate hA) (span_rotate.trans hM)
          (M - (s + 1 + j.val)) (M - (s + 1 + z.val)) ≠
        kernelEntry (isConnectedSkew_rotate hB) (span_rotate.trans hM')
          (M' - (s' + 1 + j.val)) (M' - (s' + 1 + z.val)) := by
  obtain ⟨z, y, yz, dz, jz, zi, -, -, right, left, -⟩ :=
    (slab_corner w w' units visible ne).2 (by omega) (by omega)
  have α : i.val - z.val < D := by omega
  have β : y.val - j.val < D := by omega
  have res {a d : ℕ} (ad : D ∣ a) (dd : d < D) : (a + d) % D = d := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd ad, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt dd]
  have c1 : i.val - z.val = ((g : ZMod b) + (k : ZMod b)).val % D := by
    rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by omega : g + k < b),
      show g + k = (x + z.val) + (i.val - z.val) by omega, res dz α]
  have cast : -(g : ZMod b) - (u : ZMod b) = ((b - (g + u) : ℕ) : ZMod b) := by
    have e := congrArg (Nat.cast : ℕ → ZMod b) (show b - (g + u) + (g + u) = b by omega)
    rw [Nat.cast_add, Nat.cast_add, ZMod.natCast_self] at e
    linear_combination -e
  have c2 : y.val - j.val = (-(g : ZMod b) - (u : ZMod b)).val % D := by
    rw [cast, ZMod.val_natCast_of_lt (by omega : b - (g + u) < b),
      show b - (g + u) = (b - (x + z.val)) + (y.val - j.val) by omega,
      res (Nat.dvd_sub Db dz) β]
  refine ⟨z, y, yz, dz, zi, by omega, c1, c2, by omega, ?_, ?_⟩
  · exact sub_ne_zero.mp right
  · have sw := w.le
    have sw' := w'.le
    rw [kernelEntry_actual_turn hA hM _ (by have := z.isLt; omega) (by have := j.isLt; omega),
      kernelEntry_actual_turn hB hM' _ (by have := z.isLt; omega) (by have := j.isLt; omega)]
    exact sub_ne_zero.mp left

/-- The open slab, from the actual cut after a head to the actual cut before the next head. -/
theorem openSlabWindow {A : Diagram} {M G b c : ℕ} (hA : IsConnectedSkew A) (hM : span A = M)
    (after : IsCut A (G + c)) (next : IsCut A (G + b - 1)) (cb : c + 1 < b) :
    Window hA hM (G + c) (b - c - 1) := by
  have e : G + c + (b - c - 1) = G + b - 1 := by omega
  refine ⟨?_, sep_of_isCut hA hM after, sep_of_isCut hA hM (e.symm ▸ next)⟩
  rw [e]
  exact (hM ▸ next.1).le

/-- In a boundary-row equation (`x = 0`) a nonzero second arm lands entirely in the
following slab. The true cuts discard the two other cases; `slab_boundary_arm` then
produces actual responses at the interior corner and its turn. `G' = 0` is allowed. -/
theorem boundary_arm_at_cuts {A B : Diagram} {M M' G G' b c D k g u : ℕ}
    (hA : IsConnectedSkew A) (hM : span A = M) (hB : IsConnectedSkew B) (hM' : span B = M')
    (after : IsCut A (G + c)) (after' : IsCut B (G' + c))
    (next : IsCut A (G + b - 1)) (next' : IsCut B (G' + b - 1))
    (fit : G + g + c + u ≤ M) (fit' : G' + g + c + u ≤ M')
    (cb : c + 1 < b) (Db : D ∣ b) (D0 : 0 < D) (kD : k < D) (uk : u ≤ k)
    (g0 : 0 < g) (ib : k + g < b)
    (units : CommonUnits hA hB (b - c - 1))
    (visible : CornersOnly (openSlabWindow hA hM after next cb)
      (openSlabWindow hB hM' after' next' cb) c D (c + 1))
    (ne : kernelEntry hA hM (G + k + g) (G + g + c + u) ≠
      kernelEntry hB hM' (G' + k + g) (G' + g + c + u)) :
    ∃ z, c < z ∧ z + c < b ∧ D ∣ z ∧ z ≤ k + g ∧ g + u ≤ z ∧
      k + g - z = ((g : ZMod b) + (k : ZMod b)).val % D ∧
      z - (g + u) = (-(g : ZMod b) - (u : ZMod b)).val % D ∧
      (k + g - z) + (z - (g + u)) = k - u ∧
      kernelEntry hA hM (G + k + g) (G + z + c) ≠
        kernelEntry hB hM' (G' + k + g) (G' + z + c) ∧
      kernelEntry (isConnectedSkew_rotate hA) (span_rotate.trans hM)
          (M - (G + g + c + u)) (M - (G + z)) ≠
        kernelEntry (isConnectedSkew_rotate hB) (span_rotate.trans hM')
          (M' - (G' + g + c + u)) (M' - (G' + z)) := by
  have lo : c < k + g := by
    by_contra nc
    exact ne ((kernel_cut_zero hA hM after (by omega) (by omega) fit).trans
      (kernel_cut_zero hB hM' after' (by omega) (by omega) fit').symm)
  have hi : g + c + u < b := by
    by_contra nb
    exact ne ((kernel_cut_zero hA hM next (by omega) (by omega) fit).trans
      (kernel_cut_zero hB hM' next' (by omega) (by omega) fit').symm)
  let i : Fin (b - c - 1) := ⟨k + g - (c + 1), by omega⟩
  let j : Fin (b - c - 1) := ⟨g + c + u - (c + 1), by omega⟩
  have ri : c + 1 + i.val = k + g := by dsimp [i]; omega
  have cj : c + 1 + j.val = g + c + u := by dsimp [j]; omega
  obtain ⟨z, y, yz, dz, zi, jz, h1, h2, e, a, a'⟩ :=
    slab_boundary_arm _ _ units visible Db D0 kD uk g0 ib ri cj (by
      apply sub_ne_zero.mpr
      change kernelEntry hA hM (G + c + 1 + i.val) (G + c + 1 + j.val) ≠
        kernelEntry hB hM' (G' + c + 1 + i.val) (G' + c + 1 + j.val)
      rw [show G + c + 1 + i.val = G + k + g by omega,
        show G + c + 1 + j.val = G + g + c + u by omega,
        show G' + c + 1 + i.val = G' + k + g by omega,
        show G' + c + 1 + j.val = G' + g + c + u by omega]
      exact ne)
  refine ⟨c + 1 + z.val, by omega, by have := y.isLt; omega, dz, by omega, by omega,
    by omega, by omega, by omega, ?_, ?_⟩
  · rwa [show G + c + 1 + i.val = G + k + g by omega,
      show G' + c + 1 + i.val = G' + k + g by omega,
      show G + c + 1 + y.val = G + (c + 1 + z.val) + c by omega,
      show G' + c + 1 + y.val = G' + (c + 1 + z.val) + c by omega] at a
  · rwa [show G + c + 1 + j.val = G + g + c + u by omega,
      show G' + c + 1 + j.val = G' + g + c + u by omega,
      show G + c + 1 + z.val = G + (c + 1 + z.val) by omega,
      show G' + c + 1 + z.val = G' + (c + 1 + z.val) by omega] at a'

/-- Build the second-arm part of a boundary cycle for a head compared against its reference.
`cover` labels the actual slab columns and their turns in the same response family as the heads.
In contrast to `BoundaryResidues`, the family can contain responses at any varying slab corner. -/
theorem reference_boundary_arm_support
    {A B : Diagram} {M M' G G' b c D : ℕ} [NeZero b] {ι : Type*} {r : ι → ℕ → HField}
    (hA : IsConnectedSkew A) (hM : span A = M) (hB : IsConnectedSkew B) (hM' : span B = M')
    (after : IsCut A (G + c)) (after' : IsCut B (G' + c))
    (next : IsCut A (G + b - 1)) (next' : IsCut B (G' + b - 1))
    (cb : c < D) (Db : D ∣ b) (proper : D < b)
    (units : CommonUnits hA hB (b - c - 1))
    (visible : CornersOnly (openSlabWindow hA hM after next (by omega))
      (openSlabWindow hB hM' after' next' (by omega)) c D (c + 1))
    (cover : ∀ z, c < z → z + c < b → D ∣ z → ∀ a, 0 < a → a < D →
      (kernelEntry hA hM (G + z + a) (G + z + c) ≠
        kernelEntry hB hM' (G' + z + a) (G' + z + c) → ∃ t, r t a ≠ 0) ∧
      (kernelEntry (isConnectedSkew_rotate hA) (span_rotate.trans hM)
          (M - (G + z + c) + a) (M - (G + z)) ≠
        kernelEntry (isConnectedSkew_rotate hB) (span_rotate.trans hM')
          (M' - (G' + z + c) + a) (M' - (G' + z)) → ∃ t, r t a ≠ 0)) :
    ∀ k g u : ℕ, k < D → u ≤ k → 1 ≤ g → g ≤ D →
      G + g + c + u ≤ M → G' + g + c + u ≤ M' →
      kernelEntry hA hM (G + k + g) (G + g + c + u) ≠
        kernelEntry hB hM' (G' + k + g) (G' + g + c + u) →
      ((g : ZMod b) + (k : ZMod b)).val % D + (-(g : ZMod b) - (u : ZMod b)).val % D = k - u ∧
      (0 < ((g : ZMod b) + (k : ZMod b)).val % D →
        ∃ t, r t (((g : ZMod b) + (k : ZMod b)).val % D) ≠ 0) ∧
      (0 < (-(g : ZMod b) - (u : ZMod b)).val % D →
        ∃ t, r t ((-(g : ZMod b) - (u : ZMod b)).val % D) ≠ 0) := by
  intro k g u kD uk g1 gD fit fit' ne
  have twoD := two_mul_le_of_dvd_lt Db proper
  obtain ⟨z, zc, zb, Dz, zi, zj, ea, ea', adds, arm, arm'⟩ :=
    boundary_arm_at_cuts hA hM hB hM' after after' next next' fit fit'
      (by omega) Db (by omega) kD uk (by omega) (by omega) units visible ne
  rw [← ea, ← ea']
  refine ⟨adds, fun a0 => (cover z zc zb Dz _ a0 (by omega)).1 ?_,
    fun a0 => (cover z zc zb Dz _ a0 (by omega)).2 ?_⟩
  · rwa [show G + z + (k + g - z) = G + k + g by omega,
      show G' + z + (k + g - z) = G' + k + g by omega]
  · have f : G + z + c ≤ M := by have := next.1; rw [hM] at this; omega
    have f' : G' + z + c ≤ M' := by have := next'.1; rw [hM'] at this; omega
    rwa [show M - (G + z + c) + (z - (g + u)) = M - (G + g + c + u) by omega,
      show M' - (G' + z + c) + (z - (g + u)) = M' - (G' + g + c + u) by omega]

end SlabArm

section InitialAxis

open SkewExistenceAyb.Placements SkewExistenceAyb.Slab

variable {F G : Diagram} {l b c d D : ℕ} [NeZero b] {h : Coequal F G l}
  {hr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0}
  {Q : ℕ → ZMod b → HField} {ι : Type*} {r : ι → ℕ → HField}

private theorem board_ent_kernel (x y : ℕ) (yl : y ≤ l) :
    (h.board 0 hr).ent (x : ℕ) (y : ℕ) = kernelEntry h.left h.span_left x y := by
  change cint (SkewExistenceAyb.ent (cM h.left h.span_left)) _ ((l : ℤ) - y) = _
  unfold cint kernelEntry
  rw [ite_eq_left (by omega), Int.toNat_natCast, show ((l : ℤ) - y).toNat = l - y by omega]

/-- The boundary-cycle equation against the literal initial reference. The omitted opening-side
tail at origin zero is evaluated at negative rows, hence gives zero; the other first arm
above grade `k` vanishes by the actual before-cut. Above grade `k` the second arms are compared
at upper reach, not inferred from a low-rank completion. -/
theorem initial_reference_site (hQ : SlabLists b d c 0 Q)
    (data : BoundaryRowData h h hr hr b c D Q)
    (slabs : SlabsAgree (h.board 0 hr) (h.board 0 hr) b c)
    (cD : c < D) (Db : D ∣ b) (ltD : D < b)
    (free : ∀ u < b, 0 < u → ((c : ℤ) - (0 : ℕ) + u : ZMod b) = 0 →
      (h.board 0 hr).arm u (l - c) = -Q u ((c : ZMod b) - (0 : ℕ)))
    (letters : ∀ v < b, ∀ z : ZMod b, ∀ m : ℕ, b + v < m → dh m.toPNat' (Q v z) = 0)
    {H : ℕ} (room : H + 2 * b + c + c ≤ l) (phase : (H : ZMod b) = 0)
    (H0 : 0 < H) (before : IsCut F (H - 1))
    (site : ι) (response : ∀ j < D,
      r site j = kernelEntry h.left h.span_left (H + j) (H + c) -
        kernelEntry h.left h.span_left j c)
    (support : ∀ k g u : ℕ, k < D → u ≤ k → 1 ≤ g → g ≤ D →
      kernelEntry h.left h.span_left (H + k + g) (H + g + c + u) ≠
        kernelEntry h.left h.span_left (k + g) (g + c + u) →
      ((g : ZMod b) + (k : ZMod b)).val % D + (-(g : ZMod b) - (u : ZMod b)).val % D = k - u ∧
      (0 < ((g : ZMod b) + (k : ZMod b)).val % D →
        ∃ t, r t (((g : ZMod b) + (k : ZMod b)).val % D) ≠ 0) ∧
      (0 < (-(g : ZMod b) - (u : ZMod b)).val % D →
        ∃ t, r t ((-(g : ZMod b) - (u : ZMod b)).val % D) ≠ 0)) :
    BoundarySite c 0 D Q r site := by
  intro k k0 kD
  let z (u : ℕ) := originDiff h h hr hr H 0 ((k : ℤ) - u) c
  let m (u g : ℕ) := originDiff h h hr hr H 0 ((k : ℤ) + g) ((g : ℤ) + c + u)
  have m_eq (u g : ℕ) (fit : H + g + c + u ≤ l) :
      m u g = kernelEntry h.left h.span_left (H + k + g) (H + g + c + u) -
        kernelEntry h.left h.span_left (k + g) (g + c + u) := by
    unfold m originDiff
    push_cast
    simp only [zero_add, ← add_assoc, ← Nat.cast_add]
    exact congrArg₂ (· - ·) (board_ent_kernel _ _ (by omega)) (board_ent_kernel _ _ (by omega))
  refine ⟨z, m, ?_, ?_, ?_, ?_⟩
  · intro u uk
    rw [response _ (by omega)]
    unfold z originDiff
    rw [← Nat.cast_sub uk, ← Nat.cast_add, Nat.cast_zero, zero_add, zero_add, ← Nat.cast_add,
      board_ent_kernel _ _ (by omega), board_ent_kernel _ _ (by omega)]
  · intro u ub ku
    have e : (h.board 0 hr).ent ((k : ℤ) - u) c = 0 := board_ent_outside (Or.inl (by omega))
    unfold z originDiff
    rw [Nat.cast_zero, zero_add, zero_add, e, sub_zero]
    by_cases neg : (H : ℤ) + ((k : ℤ) - u) < 0
    · exact board_ent_outside (Or.inl neg)
    · obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = (H : ℤ) + ((k : ℤ) - u) :=
        ⟨((H : ℤ) + ((k : ℤ) - u)).toNat, by omega⟩
      rw [← hi, ← Nat.cast_add]
      exact board_ent_cut before (by omega) (by omega) (by omega)
  · intro u uk g g1 gD nz
    rw [m_eq u g (by omega), sub_ne_zero] at nz
    exact support k g u kD uk g1 gD nz
  · intro g g1 gD _
    have twoD := two_mul_le_of_dvd_lt Db ltD
    have eq := (boundary_row_at_origin hQ data room (a' := 0) (by omega)
      (fun u ub u0 e => ⟨free u ub u0 e, free u ub u0 e⟩) letters phase (by simp)
      (by omega) cD Db ltD (by omega) (Nat.zero_le _) g1 gD kD).2
    change 0 = ∑ u ∈ range b, (z u * _ + m u g * _) at eq
    have second : ∑ u ∈ range b, m u g * (Q u ((c : ZMod b) - (0 : ℕ)) + Q u g)
        = ∑ u ∈ range (k + 1), m u g * (Q u ((c : ZMod b) - (0 : ℕ)) + Q u g) := by
      symm
      refine sum_subset (range_mono (by omega)) fun u ub nu => ?_
      rw [mem_range] at ub nu
      have ht := ent_high_eq (h := h) (h' := h) (hreach := hr) (hreach' := hr) data.cuts
        data.cuts' (by omega) slabs (x := (H : ℤ) + k + g) (x' := (k : ℤ) + g)
        (r := (c : ℤ) + u - k) (by push_cast; rw [phase, zero_add])
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have zm : m u g = 0 := by
        unfold m originDiff
        rw [show (H : ℤ) + k + g + ((c : ℤ) + u - k) = H + (g + c + u) by ring,
          show (k : ℤ) + g + ((c : ℤ) + u - k) = g + c + u by ring] at ht
        simpa only [Nat.cast_zero, zero_add, add_assoc, sub_eq_zero] using ht
      rw [zm, zero_mul]
    rw [sum_add_distrib, second] at eq
    exact eq

/-- A head equation is produced by the actual initial-axis subtraction and the two residue
witnesses in its cut following slab. The covering family indexes the real slab columns,
including those with starts strictly between the period heads. -/
theorem initial_reference_site_of_slabs (hQ : SlabLists b d c 0 Q)
    (data : BoundaryRowData h h hr hr b c D Q)
    (slabs : SlabsAgree (h.board 0 hr) (h.board 0 hr) b c)
    (cD : c < D) (Db : D ∣ b) (ltD : D < b)
    (free : ∀ u < b, 0 < u → ((c : ℤ) - (0 : ℕ) + u : ZMod b) = 0 →
      (h.board 0 hr).arm u (l - c) = -Q u ((c : ZMod b) - (0 : ℕ)))
    (letters : ∀ v < b, ∀ z : ZMod b, ∀ m : ℕ, b + v < m → dh m.toPNat' (Q v z) = 0)
    {H : ℕ} (room : H + 2 * b + c + c ≤ l) (phase : (H : ZMod b) = 0)
    (H0 : 0 < H) (before : IsCut F (H - 1)) (after : IsCut F (H + c))
    (next : IsCut F (H + b - 1)) (initial : IsCut F c) (next₀ : IsCut F (b - 1))
    (visible : CornersOnly (openSlabWindow h.left h.span_left after next (by omega))
      (openSlabWindow h.left h.span_left (G := 0) (by simpa using initial)
        (by simpa using next₀) (by omega)) c D (c + 1))
    (site : ι) (response : ∀ j < D,
      r site j = kernelEntry h.left h.span_left (H + j) (H + c) -
        kernelEntry h.left h.span_left j c)
    (cover : ∀ z, c < z → z + c < b → D ∣ z → ∀ a, 0 < a → a < D →
      (kernelEntry h.left h.span_left (H + z + a) (H + z + c) ≠
        kernelEntry h.left h.span_left (z + a) (z + c) → ∃ t, r t a ≠ 0) ∧
      (kernelEntry h.rot.left h.rot.span_left (l - (H + z + c) + a) (l - (H + z)) ≠
        kernelEntry h.rot.left h.rot.span_left (l - (z + c) + a) (l - z) → ∃ t, r t a ≠ 0)) :
    BoundarySite c 0 D Q r site := by
  refine initial_reference_site hQ data slabs cD Db ltD free letters room phase H0 before
    site response fun k g u hk uk g1 gD ne => ?_
  exact reference_boundary_arm_support h.left h.span_left h.left h.span_left after
    (G' := 0) (by simpa using initial) next (by simpa using next₀) cD Db ltD
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ visible (by simpa using cover)
    k g u hk uk g1 gD (by omega) (by omega) (by simpa using ne)

end InitialAxis

section MixedConfinement

open SkewExistenceAyb.Slab

variable {b c d D D' : ℕ} [NeZero b] {Q : ℕ → ZMod b → HField} {Head Slab : Type*}
  {x : Slab → ℕ} {r : Head ⊕ Slab → ℕ → HField}

private def siteAnchor (x : Slab → ℕ) : Head ⊕ Slab → ℕ := Sum.elim (fun _ => 0) x

private theorem mixed_test (hQ : SlabLists b d c 0 Q) (cD : c < D)
    (hdD : d ∣ D) (Db : D ∣ b) (DD' : D ∣ D')
    (head : ∀ i, BoundarySite c 0 D Q r (.inl i))
    (slab : ∀ i, PositionedSite c 0 D D' Q (x i) r (.inr i))
    (xd : ∀ i, D ∣ x i) (xp : ∀ i, (x i : ZMod b) ≠ 0)
    {U E l v K : ℕ} (UE : U ∣ E) (ED : E ∣ D) (Ul : U ∣ l) (El : ¬E ∣ l)
    (vU : v < U) (lvK : l + v < K) (KD : K ≤ D) (UD : U ∣ D)
    {i : Head ⊕ Slab} (ne : r i l ≠ 0)
    (conf : ∀ t j, 0 < j → j < K → r t j ≠ 0 → U ∣ j)
    (least : ∀ t j, 0 < j → j < K → r t j ≠ 0 → ¬E ∣ j → l ≤ j)
    (p : 0 < v → Preserves c 0 U Q (E : ZMod b))
    (period : ∀ u < l + v, r i (l + v - u) ≠ 0 → ∀ s t : ZMod b, t - s ∈ H b D →
      s - (c : ZMod b) ∉ H b E →
      (0 < v → ¬((U : ℤ) ∣ (c : ℤ) + v ∧ s - (c : ZMod b) ∈ H b U)) →
      s + (l + v : ℕ) ∉ H b E →
      Q u (t + (((l + v : ℕ) : ZMod b) - u)) - Q u t =
        Q u (s + (((l + v : ℕ) : ZMod b) - u)) - Q u s) :
    ∃ z : ℕ → HField, z v ≠ 0 ∧
      (∀ u < b, u ≠ v → z u ≠ 0 → (siteAnchor x i : ZMod b) + (l + v : ℕ) - u ∈ H b E) ∧
      (∀ s : ZMod b, s + (l + v : ℕ) ∉ H b E → s - (c : ZMod b) ∉ H b E →
        (0 < v → ¬((U : ℤ) ∣ (c : ℤ) + v ∧ s - (c : ZMod b) ∈ H b U)) →
        firstSum Q z (fun u => (siteAnchor x i : ZMod b) + (l + v : ℕ) - u) s = 0) := by
  cases i with
  | inl i =>
    let Adm (s : ZMod b) : Prop := s - (c : ZMod b) ∉ H b E ∧
      (0 < v → ¬((U : ℤ) ∣ (c : ℤ) + v ∧ s - (c : ZMod b) ∈ H b U))
    have inv (s t : ZMod b) (st : t - s ∈ H b D) (h : Adm s) : Adm t := by
      refine ⟨fun z => h.1 ?_, fun v0 ⟨dv, z⟩ => h.2 v0 ⟨dv, ?_⟩⟩
      · convert sub_mem z (H_mono ED st) using 1
        ring
      · convert sub_mem z (H_mono UD st) using 1
        ring
    obtain ⟨z, zv, moves, zero⟩ := cycle_test hQ hdD Db UE ED Ul El vU lvK KD UD ne
      (head i) conf least p Adm inv (by simpa using fun s (hs : Adm s) => hs.2)
      (fun u hu ru s t st hs hsk => period u hu ru s t st hs.1 hs.2 hsk)
    refine ⟨z, zv, ?_, ?_⟩
    · simpa [siteAnchor] using moves
    · intro s hs hc hv
      simpa [siteAnchor] using zero s hs ⟨hc, hv⟩
  | inr i =>
    have priv : (((c : ℤ) - (c % D : ℕ) - x i : ℤ) : ZMod b) ≠ 0 := by
      simpa [Nat.mod_eq_of_lt cD] using xp i
    obtain ⟨z, zv, moves, bad⟩ := offset_test (x := siteAnchor x)
      hQ hdD Db DD' UE ED Ul El vU lvK KD UD ne
      (xd i) priv (slab i) conf least p
    refine ⟨z, zv, moves, fun s hs hc hv => ?_⟩
    by_contra nz
    have loss := bad s hs (by simpa using hc) (by simpa using hv) nz
    obtain ⟨a, m, le, -, -⟩ := loss
    omega

private theorem leading_period_of_test (hQ : SlabLists b d c 0 Q) (Db : D ∣ b) (hdD : d ∣ D)
    {a l : ℕ} (ad : D ∣ a) {z : ℕ → HField} (z0 : z 0 ≠ 0)
    (moves : ∀ u < b, u ≠ 0 → z u ≠ 0 → (a : ZMod b) + (l : ZMod b) - u ∈ H b d)
    (zero : ∀ s : ZMod b, s + (l : ZMod b) ∉ H b d → s - (c : ZMod b) ∉ H b d →
      firstSum Q z (fun u => (a : ZMod b) + (l : ZMod b) - u) s = 0) : d ∣ l := by
  classical
  let Δ (s : ZMod b) := Q 0 (s + l) - Q 0 s
  have aH : (a : ZMod b) ∈ H b d := H_mono hdD ((mem_H_nat Db a).2 ad)
  have period (s t : ZMod b) (st : t - s ∈ H b d) : Δ t = Δ s := by
    have v := hQ.lead_mem st s
    have v' := hQ.lead_mem st (s + l)
    rw [add_sub_cancel] at v
    rw [show s + (l : ZMod b) + (t - s) = t + l by ring] at v'
    simp only [Δ, v, v']
  have increment (s : ZMod b) :
      Q 0 (s + ((a : ZMod b) + (l : ZMod b) - (0 : ℕ))) - Q 0 s = Δ s := by
    simp only [Nat.cast_zero, sub_zero, Δ]
    rw [add_comm (a : ZMod b), ← add_assoc, hQ.lead_mem aH]
  have off (s : ZMod b) (sl : s + (l : ZMod b) ∉ H b d) (sc : s - (c : ZMod b) ∉ H b d) :
      Δ s = 0 := by
    have v := increment_of_class Q z (fun u => (a : ZMod b) + (l : ZMod b) - u)
      (E := d) (v := 0) (s₀ := s) hQ.b_pos z0 moves
      (fun t st => zero t (fun h => sl (by convert sub_mem h st using 1; ring))
        (fun h => sc (by convert sub_mem h st using 1; ring)))
      (fun t st => by rw [increment, increment, period s t st])
    rwa [increment] at v
  have skew : Δ c = Δ (-(l : ZMod b)) := by
    have p := hQ.lead_skew (-(l : ZMod b))
    have q := hQ.lead_skew 0
    simp only [Nat.cast_zero, sub_zero, Int.cast_natCast, sub_neg_eq_add] at p q
    simp only [Δ, neg_add_cancel, p, q]
    ring
  let T := cls d (-(l : ZMod b)) ∪ cls d (c : ZMod b)
  have const (s : ZMod b) (st : s ∈ T) : Δ s = Δ (-(l : ZMod b)) := by
    rcases mem_union.1 st with h | h
    · exact period _ s (mem_cls.1 h)
    · exact (period _ s (mem_cls.1 h)).trans skew
  have sums : ∑ s, Δ s = 0 := by
    simp only [Δ, sum_sub_distrib, sub_eq_zero]
    exact Equiv.sum_comp (Equiv.addRight (l : ZMod b)) (Q 0)
  rw [← sum_subset (subset_univ T) (fun s _ st => ?_), sum_congr rfl const,
    sum_const, nsmul_eq_mul] at sums
  swap
  · refine off s (fun h => st (mem_union_left _ (mem_cls.2 ?_)))
      (fun h => st (mem_union_right _ (mem_cls.2 h)))
    rwa [sub_neg_eq_add]
  have zT : Δ (-(l : ZMod b)) = 0 :=
    (mul_eq_zero.1 sums).resolve_left (Nat.cast_ne_zero.2
      (card_pos.2 ((cls_nonempty d _).mono subset_union_left)).ne')
  refine hQ.lead_least l fun s => sub_eq_zero.1 ?_
  by_cases st : s ∈ T
  · exact (const s st).trans zT
  · refine off s (fun h => st (mem_union_left _ (mem_cls.2 ?_)))
      (fun h => st (mem_union_right _ (mem_cls.2 h)))
    rwa [sub_neg_eq_add]

private theorem increment_of_mixed_test (hQ : SlabLists b d c 0 Q)
    {a l v U E : ℕ} (Eb : E ∣ b) (UE : U ∣ E) (Ea : E ∣ a) (Ul : U ∣ l)
    (vU : v < U) (p : Preserves c 0 U Q (E : ZMod b))
    {z : ℕ → HField} (zv : z v ≠ 0)
    (moves : ∀ u < b, u ≠ v → z u ≠ 0 → (a : ZMod b) + (l + v : ℕ) - u ∈ H b E)
    (zero : ∀ s : ZMod b, s + (l + v : ℕ) ∉ H b E → s - (c : ZMod b) ∉ H b E →
      (0 < v → ¬((U : ℤ) ∣ (c : ℤ) + v ∧ s - (c : ZMod b) ∈ H b U)) →
      firstSum Q z (fun u => (a : ZMod b) + (l + v : ℕ) - u) s = 0)
    (s₀ : ZMod b) (h₀ : ¬((U : ℤ) ∣ (c : ℤ) + v ∧ s₀ - (c : ZMod b) ∈ H b U)) :
    Q v (s₀ + l) = Q v s₀ := by
  have Ub := UE.trans Eb
  have EU := H_mono (b := b) UE
  have aE := (mem_H_nat Eb a).2 Ea
  have lU := (mem_H_nat Ub l).2 Ul
  have vb := vU.trans_le (Nat.le_of_dvd hQ.b_pos Ub)
  have adm (s : ZMod b) (sU : s - s₀ ∈ H b U) :
      ¬((U : ℤ) ∣ (c : ℤ) + v ∧ s - (c : ZMod b) ∈ H b U) := by
    rintro ⟨h₁, h₂⟩
    refine h₀ ⟨h₁, ?_⟩
    convert sub_mem h₂ sU using 1
    ring
  have cannot (s t : ZMod b) (hs : s - s₀ ∈ H b U) (ht : t - s₀ ∈ H b U)
      (hk : s + (l + v : ℕ) ∈ H b E) (hc : t - (c : ZMod b) ∈ H b E) : False := by
    have st : s - t ∈ H b U := by convert sub_mem hs ht using 1; ring
    have clv : (c : ZMod b) + (l + v : ℕ) ∈ H b U := by
      convert sub_mem (sub_mem (EU hk) st) (EU hc) using 1
      ring
    have cv : (c : ZMod b) + (v : ZMod b) ∈ H b U := by
      convert sub_mem clv lU using 1
      push_cast
      ring
    refine adm s hs ⟨?_, ?_⟩
    · have mem : (((c : ℤ) + v : ℤ) : ZMod b) ∈ H b U := by push_cast; exact cv
      exact (mem_H Ub _).1 mem
    · convert sub_mem (EU hk) clv using 1
      ring
  have off (s : ZMod b) (hs : s - s₀ ∈ H b U)
      (nz : firstSum Q z (fun u => (a : ZMod b) + (l + v : ℕ) - u) s ≠ 0) :
      s + (l + v : ℕ) ∈ H b E ∨ s - (c : ZMod b) ∈ H b E := by
    by_contra! h
    exact nz (zero s h.1 h.2 (fun _ => adm s hs))
  have τ : (a : ZMod b) + (l + v : ℕ) - v = (a : ZMod b) + l := by push_cast; ring
  have held (s : ZMod b) (hs : s - s₀ ∈ H b U) (h : ZMod b) (hE : h ∈ H b E) :
      Q v (s + h) = Q v s :=
    (p.of_mem UE hE) v vU s (by simpa using adm s hs)
  have test := increment_of_restore Q z (fun u => (a : ZMod b) + (l + v : ℕ) - u)
    (E := E) (v := v) (s₀ := s₀) UE vb zv moves (τ ▸ add_mem (EU aE) lU) held
    (by
      intro s t hs ht nz nt
      rcases off s hs nz with sk | sc <;> rcases off t ht nt with tk | tc
      · convert sub_mem sk tk using 1
        ring
      · exact (cannot s t hs ht sk tc).elim
      · exact (cannot t s ht hs tk sc).elim
      · convert sub_mem sc tc using 1
        ring)
  rwa [τ, add_comm (a : ZMod b), ← add_assoc,
    held (s₀ + l) (by rwa [add_sub_cancel_left]) _ aE, sub_eq_zero] at test

/-- The simultaneous confinement of head and slab responses in `subsec:intermediate-overshoot`.
The minimum and the cutoff minima run over the disjoint union. The selected site's boundary
or positioned equation is used, but its shorter witnesses still range over the union. -/
theorem mixed_reference_confine (hQ : SlabLists b d c 0 Q) (cD : c < D)
    (stepD : SlabStep b d c 0 Q D) (DD' : D ∣ D')
    (head : ∀ i, BoundarySite c 0 D Q r (.inl i))
    (slab : ∀ i, PositionedSite c 0 D D' Q (x i) r (.inr i))
    (xd : ∀ i, D ∣ x i) (xp : ∀ i, (x i : ZMod b) ≠ 0) :
    ∀ i j, 0 < j → j < D → r i j = 0 := by
  classical
  obtain ⟨hdD, Db⟩ := stepD.dvd hQ.d_dvd
  have anchor (i : Head ⊕ Slab) : D ∣ siteAnchor x i := by
    cases i with
    | inl i => exact dvd_zero D
    | inr i => exact xd i
  intro i j j0 jD
  by_contra ne
  have ex : ∃ j, 0 < j ∧ j < D ∧ ∃ i, r i j ≠ 0 := ⟨j, j0, jD, i, ne⟩
  let m := Nat.find ex
  obtain ⟨m0, mD, i₀, ne₀⟩ : 0 < m ∧ m < D ∧ ∃ i, r i m ≠ 0 := Nat.find_spec ex
  have low (i : Head ⊕ Slab) (a : ℕ) (a0 : 0 < a) (aD : a < D) (nz : r i a ≠ 0) :
      m ≤ a := Nat.find_min' ex ⟨a0, aD, i, nz⟩
  have lead_period (τ s t : ZMod b) (st : t - s ∈ H b D) :
      Q 0 (t + τ) - Q 0 t = Q 0 (s + τ) - Q 0 s := by
    have H := H_mono hdD st
    have e := hQ.lead_mem H s
    have e' := hQ.lead_mem H (s + τ)
    rw [add_sub_cancel] at e
    rw [show s + τ + (t - s) = t + τ by ring] at e'
    rw [e, e']
  have dm : d ∣ m := by
    by_contra dm
    obtain ⟨z, z0, moves, zero⟩ := mixed_test hQ cD hdD Db DD' head slab xd xp
      (U := 1) (E := d) (l := m) (v := 0) (K := m + 1) (one_dvd _) hdD (one_dvd _) dm
      one_pos (by omega) (by omega) (one_dvd _) ne₀ (fun _ _ _ _ _ => one_dvd _)
      (fun i a a0 aK an _ => low i a a0 (by omega) an) (fun h => absurd h (lt_irrefl _))
      (fun u um un s t st _ _ _ => by
        have eq : u = 0 := by
          have := low i₀ (m + 0 - u) (by omega) (by omega) un
          omega
        subst u
        exact lead_period _ _ _ st)
    simp only [Nat.add_zero] at moves zero
    exact dm (leading_period_of_test hQ Db hdD (anchor i₀) z0 moves
      (fun s h h' => zero s h h' (fun hv => absurd hv (lt_irrefl _))))
  have last {U : ℕ} (step : SlabStep b d c 0 Q U) (off : ¬U ∣ m) :
      ∃ A A', SlabStep b d c 0 Q A ∧ IsSucc c 0 Q A A' ∧ A ∣ m ∧ ¬A' ∣ m ∧ A' ∣ U := by
    induction step with
    | base => exact (off dm).elim
    | @succ U V hU hUV ih =>
      by_cases h : U ∣ m
      · exact ⟨U, V, hU, hUV, h, off, dvd_rfl⟩
      · obtain ⟨A, A', a, s, am, am', aU⟩ := ih h
        exact ⟨A, A', a, s, am, am', aU.trans hUV.dvd⟩
  obtain ⟨A, A', stepA, succA, Am, A'm, A'D⟩ :=
    last stepD (fun h => by have := Nat.le_of_dvd m0 h; omega)
  have AD : A ∣ D := succA.dvd.trans A'D
  have Ab : A ∣ b := AD.trans Db
  have dA : d ∣ A := (stepA.dvd hQ.d_dvd).1
  let K := m + A
  have KD : K ≤ D := by
    have := Nat.le_of_dvd (show 0 < D - m by omega) (Nat.dvd_sub AD Am)
    dsimp [K]
    omega
  have PD : Preserves c 0 A Q (D : ZMod b) :=
    succA.preserves.of_mem succA.dvd ((mem_H_nat (A'D.trans Db) D).2 A'D)
  have period (u : ℕ) (uA : u < A) (τ s t : ZMod b) (ts : t - s ∈ H b D)
      (h₁ : ¬((A : ℤ) ∣ (c : ℤ) + u ∧ s - (c : ZMod b) ∈ H b A))
      (h₂ : ¬((A : ℤ) ∣ (c : ℤ) + u ∧ s + τ - (c : ZMod b) ∈ H b A)) :
      Q u (t + τ) - Q u t = Q u (s + τ) - Q u s := by
    have P := PD.of_mem AD ts
    have p := P u uA s (by simpa using h₁)
    have p' := P u uA (s + τ) (by simpa using h₂)
    rw [add_sub_cancel] at p
    rw [show s + τ + (t - s) = t + τ by ring] at p'
    rw [p, p']
  have grade {i : Head ⊕ Slab} {k u : ℕ} (uk : u < k) (kK : k < K)
      (nz : r i (k - u) ≠ 0) : u < A := by
    have := low i (k - u) (by omega) (by omega) nz
    dsimp [K] at kK
    omega
  have base (i : Head ⊕ Slab) (a : ℕ) (a0 : 0 < a) (aK : a < K) (nz : r i a ≠ 0) : d ∣ a := by
    by_contra ad
    have ex₁ : ∃ l, 0 < l ∧ l < K ∧ ¬d ∣ l ∧ ∃ i, r i l ≠ 0 := ⟨a, a0, aK, ad, i, nz⟩
    let l := Nat.find ex₁
    obtain ⟨l0, lK, dl, site, rl⟩ : 0 < l ∧ l < K ∧ ¬d ∣ l ∧ ∃ i, r i l ≠ 0 :=
      Nat.find_spec ex₁
    have least (t : Head ⊕ Slab) (a : ℕ) (a0 : 0 < a) (aK : a < K) (nz : r t a ≠ 0)
        (ad : ¬d ∣ a) : l ≤ a := Nat.find_min' ex₁ ⟨a0, aK, ad, t, nz⟩
    obtain ⟨z, z0, moves, zero⟩ := mixed_test hQ cD hdD Db DD' head slab xd xp
      (U := 1) (E := d) (l := l) (v := 0) (K := K) (one_dvd _) hdD (one_dvd _) dl
      one_pos (by omega) KD (one_dvd _) rl (fun _ _ _ _ _ => one_dvd _) least
      (fun h => absurd h (lt_irrefl _)) (fun u ul un s t ts sr _ _ => by
        rcases Nat.eq_zero_or_pos u with rfl | u0
        · exact lead_period _ _ _ ts
        have uA := grade ul (by omega : l + 0 < K) un
        have dτ : d ∣ l - u := by
          by_contra h
          have := least site (l - u) (by omega) (by omega) (by simpa using un) h
          omega
        have τ : ((l + 0 : ℕ) : ZMod b) - u ∈ H b d := by
          rw [Nat.add_zero, ← Nat.cast_sub (by omega)]
          exact (mem_H_nat hQ.d_dvd _).2 dτ
        refine period u uA _ s t ts (fun e => sr (H_mono dA e.2)) (fun e => sr ?_)
        convert sub_mem (H_mono dA e.2) τ using 1
        ring)
    simp only [Nat.add_zero] at moves zero
    exact dl (leading_period_of_test hQ Db hdD (anchor site) z0 moves
      (fun s h h' => zero s h h' (fun hv => absurd hv (lt_irrefl _))))
  have advance {U E : ℕ} (st : SlabStep b d c 0 Q U) (succ : IsSucc c 0 Q U E)
      (UA : U ∣ A) (ED : E ∣ D)
      (conf : ∀ i a, 0 < a → a < K → r i a ≠ 0 → U ∣ a) :
      ∀ i a, 0 < a → a < K → r i a ≠ 0 → E ∣ a := by
    intro i a a0 aK nz
    by_contra off
    have ex₁ : ∃ l, 0 < l ∧ l < K ∧ ¬E ∣ l ∧ ∃ i, r i l ≠ 0 := ⟨a, a0, aK, off, i, nz⟩
    let l := Nat.find ex₁
    obtain ⟨l0, lK, El, site, rl⟩ : 0 < l ∧ l < K ∧ ¬E ∣ l ∧ ∃ i, r i l ≠ 0 :=
      Nat.find_spec ex₁
    have Ul := conf site l l0 lK rl
    have Eb := ED.trans Db
    have Ub := succ.dvd.trans Eb
    have lU := (mem_H_nat Ub l).2 Ul
    refine El ((mem_H_nat Eb l).1 (succ.least _ lU fun v vU h hadm => ?_))
    rcases Nat.eq_zero_or_pos v with rfl | v0
    · exact hQ.lead_mem (H_mono (st.dvd hQ.d_dvd).1 lU) h
    have lvK : l + v < K := by
      have div : U ∣ K := dvd_add (UA.trans Am) UA
      have := Nat.le_of_dvd (show 0 < K - l by omega) (Nat.dvd_sub div Ul)
      omega
    obtain ⟨z, zv, moves, zero⟩ := mixed_test hQ cD hdD Db DD' head slab xd xp
      succ.dvd ED Ul El vU lvK KD (succ.dvd.trans ED) rl conf
      (fun t a a0 aK nz ne => Nat.find_min' ex₁ ⟨a0, aK, ne, t, nz⟩) (fun _ => succ.preserves)
      (fun u uk un s t ts _ adm _ => by
        let τ : ZMod b := ((l + v : ℕ) : ZMod b) - u
        have uA := grade uk lvK un
        have τU : τ ∈ H b U := by
          change ((l + v : ℕ) : ZMod b) - u ∈ H b U
          rw [← Nat.cast_sub uk.le]
          exact (mem_H_nat Ub _).2 (conf site _ (by omega) (by omega) un)
        have uv : (u : ZMod b) - v ∈ H b U := by
          convert sub_mem lU τU using 1
          dsimp [τ]
          push_cast
          ring
        have ex (e : (A : ℤ) ∣ (c : ℤ) + u) (sr : s - (c : ZMod b) ∈ H b U) : False := by
          have cu : (c : ZMod b) + (u : ZMod b) ∈ H b U := by
            have := (mem_H Ab _).2 e
            push_cast at this
            exact H_mono UA this
          have cv := sub_mem cu uv
          exact adm v0 ⟨(mem_H Ub _).1 (by
            push_cast
            convert cv using 1
            ring), sr⟩
        refine period u uA τ s t ts (fun e => ex e.1 (H_mono UA e.2)) (fun e => ex e.1 ?_)
        convert sub_mem (H_mono UA e.2) τU using 1
        ring)
    exact increment_of_mixed_test hQ Eb succ.dvd (ED.trans (anchor site)) Ul vU succ.preserves
      zv moves zero h (by simpa using hadm)
  have confined {U : ℕ} (st : SlabStep b d c 0 Q U) (UA : U ∣ A) :
      ∀ i a, 0 < a → a < K → r i a ≠ 0 → U ∣ a := by
    induction st with
    | base => exact base
    | @succ U E st succ ih =>
      exact advance st succ (succ.dvd.trans UA) (UA.trans AD) (ih (succ.dvd.trans UA))
  have A0 := Nat.pos_of_dvd_of_pos AD (by omega : 0 < D)
  exact A'm (advance stepA succA dvd_rfl A'D (confined stepA dvd_rfl) i₀ m m0
    (by dsimp [K]; omega) ne₀)

end MixedConfinement

section OrientedLists

open SkewExistenceAyb.Slab

variable {b c D D' : ℕ} [NeZero b] {Q : ℕ → ZMod b → HField} {ι : Type*} {r : ι → ℕ → HField}

omit [NeZero b] in
private theorem first_sum_neg (z : ℕ → HField) (τ : ℕ → ZMod b) (s : ZMod b) :
    firstSum (fun u t => -Q u t) z τ s = -firstSum Q z τ s := by
  unfold firstSum
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun u _ => by ring

/-- The ordered boundary equation on a turned board is the same test after removing the
common sign of its list. The measured responses themselves are not negated. -/
theorem boundary_site_of_negative_lists {i : ι}
    (site : BoundarySite c 0 D (fun u s => -Q u s) r i) : BoundarySite c 0 D Q r i := by
  intro k k0 kD
  obtain ⟨z, m, hz, high, short, eq⟩ := site k k0 kD
  refine ⟨z, m, hz, high, short, fun g g1 gD x => ?_⟩
  have e := eq g g1 gD x
  rw [first_sum_neg, show ∑ u ∈ range (k + 1), m u g * (-Q u ((c : ZMod b) - (0 : ℕ)) + -Q u g)
      = -∑ u ∈ range (k + 1), m u g * (Q u ((c : ZMod b) - (0 : ℕ)) + Q u g) by
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun u _ => by ring, ← neg_add, eq_comm, neg_eq_zero, eq_comm] at e
  exact e

/-- The analogous common-sign removal for a turned slab. -/
theorem positioned_site_of_negative_lists {a : ℕ} {i : ι}
    (site : PositionedSite c 0 D D' (fun u s => -Q u s) a r i) :
    PositionedSite c 0 D D' Q a r i := by
  intro k k0 kD
  obtain ⟨μ, z, m, bound, hz, high, short, eq⟩ := site k k0 kD
  refine ⟨μ, z, m, bound, hz, high, short, fun s off ok => ?_⟩
  have e := eq s off ok
  let j : ZMod b := (a : ZMod b) + ((c % D : ℕ) : ZMod b) - (0 : ℕ)
  change 0 = firstSum (fun u t => -Q u t) z (fun u => (a : ZMod b) + k - u) s +
    ∑ u ∈ range (k + 1), m u s * (-Q u j + -Q u s) at e
  rw [first_sum_neg, show ∑ u ∈ range (k + 1), m u s * (-Q u j + -Q u s)
      = -∑ u ∈ range (k + 1), m u s * (Q u j + Q u s) by
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun u _ => by ring, ← neg_add, eq_comm, neg_eq_zero, eq_comm] at e
  exact e

end OrientedLists

section Assemble

open SkewExistenceAyb.Placements SkewExistenceAyb.Slab

/-- The actual locations, visible comparisons and continuation stops for a pair of translates
on one oriented diagram. No response vanishing is included. -/
structure ActualHeadWindows {F G : Diagram} {l : ℕ} (h : Coequal F G l)
    (b c D N q q' : ℕ) : Prop where
  /-- Each head is separated. -/
  cuts : HeadCuts F l b c
  /-- The first window starts at an aligned head. -/
  phase : ((q + 1 : ℕ) : ZMod b) = 0
  /-- The second window starts at an aligned head. -/
  phase' : ((q' + 1 : ℕ) : ZMod b) = 0
  /-- The first window has a left collar. -/
  low : 8 * b ≤ q
  /-- The second window has a left collar. -/
  low' : 8 * b ≤ q'
  /-- The first window has a right collar. -/
  room : q + N * b + 8 * b + c < l
  /-- The second window has a right collar. -/
  room' : q' + N * b + 8 * b + c < l
  /-- The first window has the retained visible comparison. -/
  visible : HeadsAgainstInitial h.left h.span_left b c D N q
  /-- The second window has the retained visible comparison. -/
  visible' : HeadsAgainstInitial h.left h.span_left b c D N q'
  /-- Continuation through a common weak piece at every head of either window. -/
  continuation : ∀ a, a = q ∨ a = q' → ∀ H, b ∣ H → a + 1 ≤ H + 8 * b →
    H < a + 1 + (N * b + 8 * b) → HeadContinuation F H c D

/-- The common response family contains the continued actual boundary columns of both windows. -/
def CoversReferenceWindows {F G : Diagram} {l : ℕ} (h : Coequal F G l)
    (b c D N q q' : ℕ) {ι : Type*} (r : ι → ℕ → HField) : Prop :=
  ∀ a, a = q ∨ a = q' → ∀ H, b ∣ H → a + 1 ≤ H + 8 * b → H < a + 1 + (N * b + 8 * b) →
    ∃ i, ∀ j, 0 < j → j < D →
      r i j = kernelEntry h.left h.span_left (H + j) (H + c) - kernelEntry h.left h.span_left j c

private theorem actual_windows_of_confined {F G : Diagram} {l b c D N q q' : ℕ} [NeZero b]
    {h : Coequal F G l} {hr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0}
    {ι : Type*} {r : ι → ℕ → HField} (cD : c < D) (Db : D < b)
    (w : ActualHeadWindows h b c D N q q') (cover : CoversReferenceWindows h b c D N q q' r)
    (zero : ∀ i j, 0 < j → j < D → r i j = 0) :
    RowsVanish (Near b N) b c (winDiff h h hr hr q q') D ∧
      CrossingClosing (Near b N) b c (winDiff h h hr hr q q') D := by
  refine window_crossing_of_reference cD Db w.cuts w.phase w.phase' w.low w.low' w.room w.room'
    w.visible w.visible' (w.continuation q (Or.inl rfl)) (w.continuation q' (Or.inr rfl)) ?_
  intro a which H bH lH hH j j0 jD
  obtain ⟨i, e⟩ := cover a which H bH lH hH
  exact sub_eq_zero.1 ((e j j0 jD).symm.trans (zero i j j0 jD))

/-- The boundary outputs for both actual inputs of the translate comparison. Head equations
for both orientations and slab equations are confined simultaneously; each window is then
compared to its own oriented initial reference before subtracting the two translates. -/
theorem actual_windows_of_mixed_confine {F G : Diagram} {l b c d D D' N q q' : ℕ} [NeZero b]
    {h : Coequal F G l} {hr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0}
    {Q : ℕ → ZMod b → HField} {Head Slab : Type*} {x : Slab → ℕ} {r : Head ⊕ Slab → ℕ → HField}
    (hQ : SlabLists b d c 0 Q) (cD : c < D) (proper : D < b)
    (step : SlabStep b d c 0 Q D) (DD' : D ∣ D')
    (head : ∀ i, BoundarySite c 0 D Q r (.inl i))
    (slab : ∀ i, PositionedSite c 0 D D' Q (x i) r (.inr i))
    (xd : ∀ i, D ∣ x i) (xp : ∀ i, (x i : ZMod b) ≠ 0)
    (w : ActualHeadWindows h b c D N q q')
    (cover : CoversReferenceWindows h b c D N q q' (fun i => r (.inl i)))
    (fit : q + (c + N * b) + 2 ≤ l) (fit' : q' + (c + N * b) + 2 ≤ l)
    (wT : ActualHeadWindows h.rot b c D N (l - (q + (c + N * b) + 2))
      (l - (q' + (c + N * b) + 2)))
    (coverT : CoversReferenceWindows h.rot b c D N (l - (q + (c + N * b) + 2))
      (l - (q' + (c + N * b) + 2)) (fun i => r (.inl i))) :
    (RowsVanish (Near b N) b c (winDiff h h hr hr q q') D ∧
      CrossingClosing (Near b N) b c (winDiff h h hr hr q q') D) ∧
    (RowsVanish (Near b N) b c (turned (c + N * b) (winDiff h h hr hr q q')) D ∧
      CrossingClosing (Near b N) b c (turned (c + N * b) (winDiff h h hr hr q q')) D) := by
  have zero := mixed_reference_confine hQ cD step DD' head slab xd xp
  exact ⟨actual_windows_of_confined cD proper w cover (fun i => zero (.inl i)),
    turned_window_crossing_of_reference fit fit'
      (actual_windows_of_confined cD proper wT coverT (fun i => zero (.inl i)))⟩

end Assemble

/-- The crossing implication alone does not imply the second-arm residue rule. The nonzero
entry is in an open slab, so neither head crossing tests it. This does not assert the example
satisfies the ordered row equation. -/
theorem boundary_residues_independent_of_span :
    ∃ Δ : ℤ → ℤ → HField, CrossingSpan 8 1 4 1 Δ ∧ CrossingSpan 8 1 4 1 0 ∧
      ¬ BoundaryResidues 8 1 4 1 Δ 0 := by
  let Δ : ℤ → ℤ → HField := fun x y => if x = 2 ∧ y = 2 then 1 else 0
  refine ⟨Δ, ?_, by simp [CrossingSpan], ?_⟩
  · intro z hz a β _ _ βc ne
    have e : β = 0 := by omega
    subst β
    have eq : z = 2 := by
      by_contra zh
      exact ne (by simp [Δ, zh])
    have dvd := hz.1
    rw [eq] at dvd
    norm_num at dvd
  · intro res
    have e := (res Δ (Or.inl rfl) 0 ⟨dvd_zero _, by norm_num, by norm_num⟩
      1 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by simp [Δ])).1
    have bad : ¬(((1 : ZMod 8) + (1 : ZMod 8)).val % 4
      + (-(1 : ZMod 8) - (0 : ZMod 8)).val % 4 = 1 - 0) := by decide
    exact bad e

/-- Two genuine free-head placements can have the same last-column entry but different
preclosing entries. The word has isolated simultaneous input/test labels at `1`, `4`, and `16`.
The heads start at `4` and `8` with `c = 1`; their following weak portions through `7` and `11`
are empty. This is a local counterexample, not a tuple satisfying the proposition's other
coequal-profile hypotheses. -/
theorem pairwise_crossing_fails_at_free_heads :
    ∃ (A : Diagram) (hA : IsConnectedSkew A) (hM : span A = 17),
      (∀ k < 17, IsCut A k) ∧ kernelEntry hA hM 5 5 = kernelEntry hA hM 9 9 ∧
      kernelEntry hA hM 5 4 ≠ kernelEntry hA hM 9 8 := by
  let X : ℕ → ℤ := fun k => if k = 1 ∨ k = 4 ∨ k = 16 ∨ k = 17 then 1 else 0
  let Y : ℕ → ℤ := fun k => if k = 0 ∨ k = 1 ∨ k = 4 ∨ k = 16 then 1 else 0
  have height : ∀ k < 17, wordHeight X Y k = 1 := by
    intro k hk
    induction k with
    | zero => norm_num [wordHeight_zero, X, Y]
    | succ k ih =>
      rw [wordHeight_succ, ih (by omega)]
      have e0 : k + 1 ≠ 0 := by omega
      have e17 : k + 1 ≠ 17 := by omega
      simp only [X, Y, e0, e17, false_or, or_false, sub_self, add_zero]
  have cw : ClosedWord 17 X Y := by
    refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
    · intro k _ _
      dsimp only [X, Y]
      constructor <;> split <;> simp
    · intro k hk
      rw [height k hk]
      decide
    · rw [wordHeight_succ, height 16 (by decide)]
      decide
  obtain ⟨A, hA, hM, hword, -⟩ := exists_connectedSkew_of_closedWord cw
  have cut : ∀ k < 17, IsCut A k := by
    intro k hk
    refine ⟨hM.symm ▸ hk, ?_⟩
    change wordHeight (wordX A) (wordY A) k = 1
    rw [← height k hk, wordHeight, wordHeight]
    refine sum_congr rfl fun r hr => ?_
    have rr := (mem_range.1 hr)
    rw [(hword r (by omega)).1, (hword r (by omega)).2]
  have in1 : 1 ∈ boundaryY A := by
    unfold boundaryY
    rw [mem_filter, mem_range, hM, (hword 1 (by decide)).2]
    norm_num [Y]
  let T := gapMask hA (s := 4) (n := 1) (by decide) (cut 3 (by decide)) (cut 5 (by decide))
  let T' := gapMask hA (s := 8) (n := 1) (by decide) (cut 7 (by decide)) (cut 9 (by decide))
  have s : T.S = {0} := by
    ext k
    fin_cases k <;> simp [T, gapMask, gapS, boundaryY, hM, (hword 4 (by decide)).2,
      (hword 5 (by decide)).2, Y]
  have p : T.P = {0} := by
    ext k
    fin_cases k <;> simp [T, gapMask, gapP, boundaryX, hM, (hword 4 (by decide)).1,
      (hword 5 (by decide)).1, X]
  have p' : T'.P = ∅ := by
    ext k
    fin_cases k <;> simp [T', gapMask, gapP, boundaryX, hM, (hword 8 (by decide)).1,
      (hword 9 (by decide)).1, X]
  have inv' : T'.inverse = 0 := by
    ext a b
    by_contra ne
    have := (T'.isPaddedInverse.support a b ne).2
    rw [p'] at this
    exact (notMem_empty b) this
  have inv : T.inverse = Matrix.of (fun a b => if a = 0 ∧ b = 0 then 1 else 0) := by
    ext a b
    by_cases e : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := e
      simp only [of_apply, true_and]
      have h := T.isPaddedInverse.right 0 (by simp [p]) 0 (by simp [p])
      rw [Matrix.mul_apply, Fin.sum_univ_two, ite_eq_left rfl] at h
      have z : T.inverse 1 0 = 0 := by
        by_contra ne
        have := (T.isPaddedInverse.support 1 0 ne).1
        simp [s] at this
      rw [z, mul_zero, add_zero, heatSquare_apply, Fin.val_zero, Nat.cast_zero, sub_zero,
        show hh 0 = 1 by simp [hh], map_one, one_mul] at h
      exact h
    · rw [of_apply, ite_eq_right e]
      by_contra ne
      obtain ⟨aT, bT⟩ := T.isPaddedInverse.support a b ne
      exact e ⟨by simpa [s] using aT, by simpa [p] using bT⟩
  have u0 : PowerSeries.coeff 0 (uS hA) = 1 := by rw [uS, PowerSeries.coeff_mk, uA_zero]
  have v0 : PowerSeries.coeff 0 (rightUnit hA) = 1 := by
    rw [rightUnit, uS, PowerSeries.coeff_mk, uA_zero]
  have i0 (u : PowerSeries HField) (h : PowerSeries.coeff 0 u = 1) :
      PowerSeries.coeff 0 u⁻¹ = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h, _root_.inv_one]
  have inv1 : PowerSeries.coeff 1 (uS hA)⁻¹ ≠ 0 := by
    have u1 : PowerSeries.coeff 1 (uS hA) ≠ 0 := by
      rw [uS, PowerSeries.coeff_mk]
      exact (uA_ne_zero_iff hA).2 in1
    have uc : PowerSeries.constantCoeff (uS hA) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, u0]
      exact one_ne_zero
    have e := congrArg (PowerSeries.coeff 1) (PowerSeries.inv_mul_cancel (uS hA) uc)
    rw [PowerSeries.coeff_one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, u0, i0 _ u0, mul_one, mul_one,
      PowerSeries.coeff_one, ite_eq_right (by decide : (1 : ℕ) ≠ 0)] at e
    exact fun h => u1 (by rwa [h, zero_add] at e)
  have first (j : Fin 2) : kernelEntry hA hM 5 (4 + j.val) =
      (toep 1 (uS hA)⁻¹ *ᵥ -(T.inverse *ᵥ columnForcing hA 1 j)) 1 :=
    head_entry hA hM (by decide) (cut 3 (by decide)) (cut 5 (by decide)) (by decide) j 1
  have second (j : Fin 2) : kernelEntry hA hM 9 (8 + j.val) = 0 := by
    have e : kernelEntry hA hM 9 (8 + j.val) =
        (toep 1 (uS hA)⁻¹ *ᵥ -(T'.inverse *ᵥ columnForcing hA 1 j)) 1 :=
      head_entry hA hM (by decide) (cut 7 (by decide)) (cut 9 (by decide)) (by decide) j 1
    rw [e, inv', zero_mulVec, neg_zero, mulVec_zero]
    rfl
  have calc₁ (j : Fin 2) :
      kernelEntry hA hM 5 (4 + j.val) =
        -(PowerSeries.coeff 1 (uS hA)⁻¹ * columnForcing hA 1 j 0) := by
    rw [first, inv]
    simp [mulVec, dotProduct, Fin.sum_univ_two, toep]
  have cl : columnForcing hA 1 1 0 = 0 := by
    change toep 1 (rightUnit hA)⁻¹ 0 1 = 0
    rw [toep, of_apply, ite_eq_right (by decide)]
  have init : columnForcing hA 1 0 0 = 1 := by
    change toep 1 (rightUnit hA)⁻¹ 0 0 = 1
    simp [toep, i0 _ v0]
  refine ⟨A, hA, hM, cut, ?_, ?_⟩
  · have e := calc₁ 1
    rw [cl, mul_zero, neg_zero] at e
    exact e.trans (second 1).symm
  · have e := calc₁ 0
    rw [init, mul_one] at e
    rw [show kernelEntry hA hM 5 4 = _ from e, show kernelEntry hA hM 9 8 = 0 from second 0]
    exact neg_ne_zero.mpr inv1

end SkewExistenceAyb.ClosingInternal
