/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SymmetricEdges

/-!
# The non-first rows of the cap-to-band change vanish through row `d`, for every start

The first half of `symmetric_pivot` does not use `c ≤ d`.  With `E` of zero first row and upper
ceiling `d - 1`, the last-column pivot `D_{c,w} ≠ 0` and the edge identity at `q = w` alone give
`E e_w = 0` and then `E_{n,j} = 0` for `n ≤ d` and every column `j`.  This is the paper's "\(E\) has
zero rows \(0,\ldots,d\) for all \(c,d>0\)" (`rs:two-cap-traces`).

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

variable {K : Type*} [Field K] {w : ℕ}

/-- **Zero rows through `d`, for every start.** -/
theorem symmetric_pivot_rows (D E : Matrix (Fin (w + 1)) (Fin (w + 1)) K) {c d : ℕ}
    (hcd : c + d = w) (hE0 : ∀ j, E 0 j = 0)
    (hceil : ∀ i j : Fin (w + 1), i.val + d ≤ j.val → E i j = 0)
    (hDcw : ∀ a b : Fin (w + 1), a.val = c → b.val = w → D a b ≠ 0)
    (hDw : ∀ a b : Fin (w + 1), a.val < c → b.val = w → D a b = 0)
    (hid : (D * ordinaryStrideShift K (w + 1) w - lowerToeplitz w (colFn D (Fin.last w))) * E =
        toepComm D E (Fin.last w)) :
    ∀ j n, n ≤ d → colFn E j n = 0 := by
  have hc : c < w + 1 := by omega
  have hsym : ∀ i j, toepComm D E (Fin.last w) i j = toepComm D E j i (Fin.last w) :=
    toepComm_symm D E (Fin.last w) hid
  have hE0' : ∀ j n, n = 0 → colFn E j n = 0 := by
    intro j n hn
    subst hn
    simpa [colFn] using hE0 j
  set wF : Fin (w + 1) := Fin.last w with hwF
  have hcw : c ≤ wF.val := by simp [hwF]; omega
  have hDcw' : D ⟨c, hc⟩ wF ≠ 0 := hDcw _ _ rfl rfl
  have hDw' : ∀ k : Fin (w + 1), k.val < c → D k wF = 0 := fun k hk => hDw _ _ hk rfl
  have hmulw : ∀ j (i : Fin (w + 1)), (D * lowerToeplitz w (colFn E j)) i wF = 0 := by
    intro j i
    refine mul_toep_apply_eq_zero D _ _ _ fun b hb => ?_
    have : b.val - wF.val = 0 := by simp [hwF]; omega
    rw [this]; exact hE0' j 0 rfl
  have hu_w : ∀ n, n ≤ c → colFn E wF n = 0 := by
    intro n hn
    simp only [colFn]
    split_ifs with hh
    · exact hceil ⟨n, hh⟩ wF (by simp [hwF]; omega)
    · rfl
  have hv_w : ∀ j, toepComm D E j ⟨c, hc⟩ wF = 0 := by
    intro j
    simp only [toepComm, Matrix.sub_apply]
    rw [hmulw j, sub_eq_zero]
    symm
    rw [toep_mul_apply]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm' : m < c + 1 := Finset.mem_range.mp hm
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hm') with hlt | heq
    · have : colFn D wF m = 0 := by
        simp only [colFn]
        split_ifs with hh
        · exact hDw' ⟨m, hh⟩ hlt
        · rfl
      rw [this, mul_zero]
    · have h0 : c - m = 0 := by omega
      rw [h0, hE0' j 0 rfl, zero_mul]
  have hcolw : ∀ n, n ≤ w → colFn E wF n = 0 :=
    col_zero_of_row D E hc hDcw' wF hsym hu_w hv_w
  intro j n hn
  refine toeplitz_order_lemma D c wF hc hDw' hDcw' (colFn E j) (fun i => ?_) n (by omega)
  have h1 := hsym i j
  have h2 : toepComm D E wF i j = 0 := by
    simp only [toepComm, Matrix.sub_apply]
    rw [mul_toep_apply_eq_zero D _ i j (fun b hb => hcolw _ (by omega)),
      toep_mul_apply_eq_zero D _ i j (fun n hn => hcolw n (by omega)), sub_zero]
  rw [h2] at h1
  simp only [toepComm, Matrix.sub_apply] at h1
  rw [hmulw j i, zero_sub] at h1
  exact neg_eq_zero.mp h1.symm

/-- **The change from the cap to the first band has zero non-first rows through `d`, for every
start.** -/
theorem symmetric_E_rows {c d : ℕ} (hcd : c + d = w)
    (Zf If Zt It Zfs Ifs Zts Its : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hedge : (toepComm Zf (Zf - If) (Fin.last w) - edgeOp Zf (Fin.last w) * (Zf - If)) +
        (toepComm Zt (Zt - It) (Fin.last w) - edgeOp Zt (Fin.last w) * (Zt - It)) =
      (toepComm Zfs (Zfs - Ifs) (Fin.last w) - edgeOp Zfs (Fin.last w) * (Zfs - Ifs)) +
        (toepComm Zts (Zts - Its) (Fin.last w) - edgeOp Zts (Fin.last w) * (Zts - Its)))
    (hsrc : ∀ i j, i ≠ 0 → (Zfs - Ifs) i j = 0 ∧ (Zts - Its) i j = 0)
    (hpair : (Zf - If) + (Zt - It) = (Zfs - Ifs) + (Zts - Its))
    (hceil : ∀ i j : Fin (w + 1), i.val + d ≤ j.val → dropFirstRow (Zf - If) i j = 0)
    (hDcw : ∀ a b : Fin (w + 1), a.val = c → b.val = w → (Zf - Zt) a b ≠ 0)
    (hDw : ∀ a b : Fin (w + 1), a.val < c → b.val = w → (Zf - Zt) a b = 0) :
    ∀ i j : Fin (w + 1), i.val ≤ d → dropFirstRow (Zf - If) i j = 0 := by
  intro i j hi
  have h := symmetric_pivot_rows (Zf - Zt) (dropFirstRow (Zf - If)) hcd
    (fun j => by simp [dropFirstRow]) hceil hDcw hDw
    (symmetric_identity (Fin.last w) Zf If Zt It Zfs Ifs Zts Its hedge hsrc hpair) j i.val hi
  rw [colFn_apply] at h
  simpa using h

end SkewRestorationBash
