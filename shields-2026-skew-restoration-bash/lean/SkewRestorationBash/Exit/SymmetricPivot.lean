/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CommutantOfETO

/-!
# The symmetric pivot

Let `D` have last column `D e_w` with earliest nonzero entry `D_{c,w}` and nonzero entry
`D_{0,d}`, where `c + d = w` and `c ≤ d`.  Let `E` have zero first row and upper ceiling `d - 1`,
meaning `E_{i,j} = 0` for `j - i ≥ d`.  If the edge identity
`(D T_q - M_{D e_q}) E = D M_{E e_q} - M_{E e_q} D` holds for every `q ≥ c`, then `E = 0`.

The paper (`rs:symmetric-pivot`): "Two real pivots kill the symmetric defect.  First take
\(q=w\).  Write \(v=Ee_j\), \(u=Ee_w\); \(v_0=0\), and \(u\) starts at degree at least
\(c+1\) by the ceiling \(d-1\).  Since \(M_v e_w=0\) and \(D e_w\) starts at \(c\), the
row-\(c\) right-hand side is zero.  On the left \(M_u D\) has no row \(c\), so
\((D M_u e_j)_c=0\) for every \(j\).  If \(u\ne0\), at its first degree \(a\) take
\(j=w-a\); this reads the single nonzero \((D)_{c,w}u_a\), contradiction.  Thus \(Ee_w=0\).
The same symmetry now gives \(M_v D e_w=0\) as a whole vector for each \(v=Ee_j\).  The first
physical coefficient at \(c\) of \(D e_w\) implies that every such \(v\) has order at least
\(w-c+1=d+1\).

For each \(q\ge c=w-d\), all those \(M_v e_q\) vanish by their degree bound.  Since
\(c\le d\), every \(v\), and in particular \(u=Ee_q\), has order \(>c\).  Taking row \(c\)
in the same symmetry again gives \((D M_u e_j)_c=0\) for every \(j\), so the last-column pivot
\(D_{c,w}\) forces \(Ee_q=0\).  In particular \(Ee_d=0\).  The symmetry at \(q=d\) now yields
\(M_v D e_d=0\) for every \(v=Ee_j\); \(D e_d\) has nonzero constant \(D_{0,d}\), so
\(v=0\), and hence \(E=0\)."

The theorem `symmetric_pivot` is conditional on the edge identity, the ceiling and the two pivots;
it derives none of them.  Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

variable {K : Type*} [Field K] {w : ℕ}

/-- An entry of the product of a lower Toeplitz matrix with a matrix. -/
theorem toep_mul_apply (u : ℕ → K) (A : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (i j : Fin (w + 1)) :
    (lowerToeplitz w u * A) i j = ∑ m ∈ Finset.range (i.val + 1), u (i.val - m) * colFn A j m := by
  rw [Matrix.mul_apply]
  simp only [lowerToeplitz, Matrix.of_apply]
  have hl : ∀ m : Fin (w + 1), (if m.val ≤ i.val then u (i.val - m.val) else 0) * A m j =
      (if m.val ≤ i.val then u (i.val - m.val) * colFn A j m.val else 0) := by
    intro m
    rw [colFn_apply A j m]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun m _ => hl m, sum_fin_le i (fun m => u (i.val - m) * colFn A j m)]

/-- **Order of a Toeplitz product.**  If the column `j` of `D` vanishes above the row `c'` and is
nonzero at `c'`, and `M_v D` vanishes in the column `j`, then `v` vanishes up to `w - c'`. -/
theorem toeplitz_order_lemma (D : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (c' : ℕ) (j : Fin (w + 1))
    (hc' : c' < w + 1) (hD : ∀ k : Fin (w + 1), k.val < c' → D k j = 0)
    (hDc : D ⟨c', hc'⟩ j ≠ 0) (v : ℕ → K)
    (h : ∀ i : Fin (w + 1), (lowerToeplitz w v * D) i j = 0) :
    ∀ n, c' + n ≤ w → v n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have hi : c' + n < w + 1 := by omega
    have h1 := h ⟨c' + n, hi⟩
    rw [toep_mul_apply] at h1
    rw [Finset.sum_eq_single c'] at h1
    · simp only [show c' + n - c' = n by omega, colFn, hc', ↓reduceDIte] at h1
      exact (mul_eq_zero.mp h1).resolve_right hDc
    · intro m hm hmc
      have hmi : m < c' + n + 1 := Finset.mem_range.mp hm
      rcases lt_or_gt_of_ne hmc with hlt | hgt
      · have : colFn D j m = 0 := by
          simp only [colFn]
          split_ifs with hh
          · exact hD ⟨m, hh⟩ hlt
          · rfl
        rw [this, mul_zero]
      · rw [ih (c' + n - m) (by omega) (by omega), zero_mul]
    · intro hh
      exact absurd (Finset.mem_range.mpr (by simp)) hh

/-- **The last-column pivot.**  If `u` vanishes up to `c`, `D_{c,w} ≠ 0`, and `(D M_u)_{c,j} = 0`
for
every `j`, then `u = 0`. -/
theorem pivot_row_lemma (D : Matrix (Fin (w + 1)) (Fin (w + 1)) K) {c : ℕ} (hc : c < w + 1)
    (hDcw : D ⟨c, hc⟩ ⟨w, by omega⟩ ≠ 0) (u : ℕ → K) (hu : ∀ n, n ≤ c → u n = 0)
    (h : ∀ j : Fin (w + 1), (D * lowerToeplitz w u) ⟨c, hc⟩ j = 0) : ∀ n, n ≤ w → u n = 0 := by
  classical
  by_contra hne
  push Not at hne
  have hex : ∃ n, n ≤ w ∧ u n ≠ 0 := hne
  let a := Nat.find hex
  have ha : a ≤ w ∧ u a ≠ 0 := Nat.find_spec hex
  have hmin : ∀ n, n < a → u n = 0 := by
    intro n hn
    by_contra hh
    exact Nat.find_min hex hn ⟨by omega, hh⟩
  have hac : c < a := by
    by_contra hh
    exact ha.2 (hu a (by omega))
  let j : Fin (w + 1) := ⟨w - a, by omega⟩
  have h1 := h j
  rw [Matrix.mul_apply] at h1
  simp only [lowerToeplitz, Matrix.of_apply] at h1
  rw [Finset.sum_eq_single (⟨w, by omega⟩ : Fin (w + 1))] at h1
  · have : j.val ≤ w := by simp only [j]; omega
    have hja : w - j.val = a := by simp only [j]; omega
    simp only [this, ↓reduceIte, hja] at h1
    exact (mul_eq_zero.mp h1).elim (fun h0 => hDcw h0) (fun h0 => ha.2 h0)
  · intro b _ hb
    by_cases hjb : j.val ≤ b.val
    · have hbw : b.val < w := by
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp b.isLt) with h' | h'
        · exact h'
        · exact absurd (Fin.ext h') hb
      have : b.val - j.val < a := by simp only [j]; omega
      simp only [hjb, ↓reduceIte, hmin _ this, mul_zero]
    · simp [hjb]
  · intro hh; exact absurd (Finset.mem_univ _) hh


/-- An entry of `D M_u` vanishes when `u` vanishes at every offset the column reads. -/
theorem mul_toep_apply_eq_zero (D : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u : ℕ → K)
    (i j : Fin (w + 1)) (h : ∀ b : Fin (w + 1), j.val ≤ b.val → u (b.val - j.val) = 0) :
    (D * lowerToeplitz w u) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  simp only [lowerToeplitz, Matrix.of_apply]
  split_ifs with hb
  · rw [h b hb, mul_zero]
  · rw [mul_zero]

/-- An entry of `M_u D` vanishes when `u` vanishes up to the row. -/
theorem toep_mul_apply_eq_zero (D : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u : ℕ → K)
    (i j : Fin (w + 1)) (h : ∀ n, n ≤ i.val → u n = 0) : (lowerToeplitz w u * D) i j = 0 := by
  rw [toep_mul_apply]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [h (i.val - m) (by omega), zero_mul]

/-- The Toeplitz commutator of `D` with the column `j` of `E`. -/
def toepComm (D E : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (j : Fin (w + 1)) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) K :=
  D * lowerToeplitz w (colFn E j) - lowerToeplitz w (colFn E j) * D

/-- The symmetry of the commutators, from the matrix identity at `q`. -/
theorem toepComm_symm (D E : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (q : Fin (w + 1))
    (hid : (D * ordinaryStrideShift K (w + 1) q.val - lowerToeplitz w (colFn D q)) * E =
      toepComm D E q) (i j : Fin (w + 1)) :
    toepComm D E q i j = toepComm D E j i q := by
  have h := congrFun (congrFun hid i) j
  rw [eto_entry D E q i j] at h
  exact h.symm

/-- **The row-`c` pivot.**  If `Ee_q` vanishes up to `c`, the symmetry holds at `q`, the column `q`
of every commutator vanishes in row `c`, and `D_{c,w} ≠ 0` with `D e_w` vanishing above `c`, then
`Ee_q = 0`. -/
theorem col_zero_of_row (D E : Matrix (Fin (w + 1)) (Fin (w + 1)) K) {c : ℕ} (hc : c < w + 1)
    (hDcw : D ⟨c, hc⟩ ⟨w, by omega⟩ ≠ 0) (q : Fin (w + 1))
    (hsym : ∀ i j, toepComm D E q i j = toepComm D E j i q)
    (hu : ∀ n, n ≤ c → colFn E q n = 0)
    (hv : ∀ j, toepComm D E j ⟨c, hc⟩ q = 0) : ∀ n, n ≤ w → colFn E q n = 0 := by
  refine pivot_row_lemma D hc hDcw _ hu fun j => ?_
  have h1 := hsym ⟨c, hc⟩ j
  rw [hv j] at h1
  have h2 : (lowerToeplitz w (colFn E q) * D) ⟨c, hc⟩ j = 0 :=
    toep_mul_apply_eq_zero D _ _ _ (fun n hn => hu n hn)
  simp only [toepComm, Matrix.sub_apply] at h1
  rw [h2] at h1
  simpa using h1

/-- **The symmetric pivot.**  Let `c + d = w` with `c ≤ d`.  If `E` has zero first row and upper
ceiling `d - 1`, `D_{0,d} ≠ 0`, `D_{c,w} ≠ 0` with `D e_w` vanishing above `c`, and the edge
identity `(D T_q - M_{D e_q}) E = D M_{E e_q} - M_{E e_q} D` holds for every `q ≥ c`, then `E = 0`.
The two pivots are the real corners of the paper; the conclusion is conditional on the identity. -/
theorem symmetric_pivot (D E : Matrix (Fin (w + 1)) (Fin (w + 1)) K) {c d : ℕ} (hcd : c + d = w)
    (hcle : c ≤ d) (hE0 : ∀ j, E 0 j = 0)
    (hceil : ∀ i j : Fin (w + 1), i.val + d ≤ j.val → E i j = 0)
    (hD0d : ∀ a b : Fin (w + 1), a.val = 0 → b.val = d → D a b ≠ 0)
    (hDcw : ∀ a b : Fin (w + 1), a.val = c → b.val = w → D a b ≠ 0)
    (hDw : ∀ a b : Fin (w + 1), a.val < c → b.val = w → D a b = 0)
    (hid : ∀ q : Fin (w + 1), c ≤ q.val →
      (D * ordinaryStrideShift K (w + 1) q.val - lowerToeplitz w (colFn D q)) * E =
        toepComm D E q) : E = 0 := by
  have hc : c < w + 1 := by omega
  have hd : d < w + 1 := by omega
  have hsym : ∀ q : Fin (w + 1), c ≤ q.val → ∀ i j, toepComm D E q i j = toepComm D E j i q :=
    fun q hq => toepComm_symm D E q (hid q hq)
  have hE0' : ∀ j n, n = 0 → colFn E j n = 0 := by
    intro j n hn
    subst hn
    simpa [colFn] using hE0 j
  set wF : Fin (w + 1) := ⟨w, by omega⟩ with hwF
  have hcw : c ≤ wF.val := by simp [hwF]; omega
  -- the column `w`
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
    col_zero_of_row D E hc hDcw' wF (hsym wF hcw) hu_w hv_w
  -- every column has order at least `d + 1`
  have hord : ∀ j n, n ≤ d → colFn E j n = 0 := by
    intro j n hn
    refine toeplitz_order_lemma D c wF hc hDw' hDcw' (colFn E j) (fun i => ?_) n (by omega)
    have h1 := hsym wF hcw i j
    have h2 : toepComm D E wF i j = 0 := by
      simp only [toepComm, Matrix.sub_apply]
      rw [mul_toep_apply_eq_zero D _ i j (fun b hb => hcolw _ (by omega)),
        toep_mul_apply_eq_zero D _ i j (fun n hn => hcolw n (by omega)), sub_zero]
    rw [h2] at h1
    simp only [toepComm, Matrix.sub_apply] at h1
    rw [hmulw j i, zero_sub] at h1
    exact neg_eq_zero.mp h1.symm
  -- every column `q ≥ c` vanishes
  have hcol : ∀ q : Fin (w + 1), c ≤ q.val → ∀ n, n ≤ w → colFn E q n = 0 := by
    intro q hq
    have hDcw'' : D ⟨c, hc⟩ ⟨w, by omega⟩ ≠ 0 := hDcw' 
    refine col_zero_of_row D E hc hDcw'' q (hsym q hq) (fun n hn => hord q n (by omega)) fun j => ?_
    simp only [toepComm, Matrix.sub_apply]
    rw [mul_toep_apply_eq_zero D _ _ _ (fun b hb => hord j (b.val - q.val)
        (by have := b.isLt; omega)),
      toep_mul_apply_eq_zero D _ _ _ (fun n hn => hord j n (by have h' : n ≤ c := hn; omega)),
      sub_zero]
  -- the column `d`
  set dF : Fin (w + 1) := ⟨d, hd⟩ with hdF
  have hcd' : c ≤ dF.val := by simp [hdF]; omega
  have hDd : D 0 dF ≠ 0 := hD0d _ _ rfl rfl
  have hall : ∀ j n, n ≤ w → colFn E j n = 0 := by
    intro j n hn
    refine toeplitz_order_lemma D 0 dF (by omega) (fun k hk => absurd hk (by omega)) hDd
      (colFn E j) (fun i => ?_) n (by omega)
    have h1 := hsym dF hcd' i j
    have h2 : toepComm D E dF i j = 0 := by
      simp only [toepComm, Matrix.sub_apply]
      rw [mul_toep_apply_eq_zero D _ i j (fun b hb => hcol dF hcd' (b.val - j.val)
          (by have := b.isLt; omega)),
        toep_mul_apply_eq_zero D _ i j (fun n hn => hcol dF hcd' n (by have := i.isLt; omega)),
        sub_zero]
    rw [h2] at h1
    simp only [toepComm, Matrix.sub_apply] at h1
    have h3 : (D * lowerToeplitz w (colFn E j)) i dF = 0 :=
      mul_toep_apply_eq_zero D _ i dF fun b hb => hord j (b.val - dF.val)
        (by have := b.isLt; have hdv : dF.val = d := rfl; omega)
    rw [h3, zero_sub] at h1
    exact neg_eq_zero.mp h1.symm
  ext i j
  have := hall j i.val (by omega)
  rw [colFn_apply] at this
  simpa using this

/-- The hypotheses of `symmetric_pivot` are jointly satisfiable at `w = 2`, `c = d = 1`; the
conclusion forces `E = 0`, so the instance shows consistency of the pivots and the identity, not a
nonzero defect. -/
example : (0 : Matrix (Fin 3) (Fin 3) ℚ) = 0 := by
  let D : Matrix (Fin 3) (Fin 3) ℚ := !![1, 1, 0; 0, 1, 1; 0, 0, 1]
  refine symmetric_pivot (w := 2) (c := 1) (d := 1) D 0 rfl le_rfl (fun j => rfl)
    (fun i j _ => rfl) ?_ ?_ ?_ ?_
  · intro a b ha hb
    have ha' : a = 0 := Fin.ext ha
    have hb' : b = 1 := Fin.ext hb
    subst ha' hb'
    simp [D]
  · intro a b ha hb
    have ha' : a = 1 := Fin.ext ha
    have hb' : b = 2 := Fin.ext hb
    subst ha' hb'
    simp [D]
  · intro a b ha hb
    have ha' : a = 0 := Fin.ext (by have : a.val = 0 := by omega
                                    simpa using this)
    have hb' : b = 2 := Fin.ext hb
    subst ha' hb'
    simp [D]
  · intro q _
    have h0 : colFn (0 : Matrix (Fin 3) (Fin 3) ℚ) q = 0 := by
      funext n
      simp [colFn]
    have h1 : lowerToeplitz 2 (0 : ℕ → ℚ) = 0 := by
      ext i j
      simp [lowerToeplitz]
    rw [Matrix.mul_zero]
    simp [toepComm, h0, h1]

end SkewRestorationBash

