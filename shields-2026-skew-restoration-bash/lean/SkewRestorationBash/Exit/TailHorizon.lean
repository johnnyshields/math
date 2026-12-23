/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleFaithfulRecognition

/-!
# The common-tail horizon

Two whole-equal parents have complete matrices
\(A_i=\begin{pmatrix}B_i&0\\D_i&T_0\end{pmatrix}\), where all prefix rows and columns lie below a
cut \(a\), all tail columns are at least \(a\), all tail rows are above \(a\), and the two tails
are literally equal.  With \(C=N-a\), the terminal solve on the tail does not see \(B_i,D_i\), so
the upper coframes \(L_{H_i}\) agree modulo \(z^{C+1}\) (`tail_srcL_truncEq`).  The original
gradient product then gives \(R_{H_1}=R_{H_0}\pmod{z^{C+1}}\) (`tail_srcR_truncEq`), and the lower
coframe of each parent below \(a\) is that of its prefix forest
(`tail_srcR_prefix_truncEq`).
-/

namespace SkewRestorationBash

open SkewRibbonPeriod SkewRibbonPeriod.Response SkewGluing Polynomial

/-- The block form of a parent at a cut `a` with `m` tail entries: the proper lists of the
parent, read in decreasing order, begin with the tail, whose columns are at least `a` and whose
rows are above `a`; every prefix row and column is below `a`. -/
structure TailBlock {r : ℕ} (N : ℤ) (a : ℕ) (I C : Fin r → ℤ) (m : ℕ) : Prop where
  anti_I : StrictAnti I
  anti_C : StrictAnti C
  le : ∀ i, C i ≤ I i
  pos : ∀ j, 0 < C j
  top : ∀ i, I i < N
  m_le : m ≤ r
  tail_cols : ∀ j : Fin r, (j : ℕ) < m → (a : ℤ) ≤ C j
  tail_rows : ∀ i : Fin r, (i : ℕ) < m → (a : ℤ) < I i
  pre_rows : ∀ i : Fin r, m ≤ (i : ℕ) → I i < a
  pre_cols : ∀ j : Fin r, m ≤ (j : ℕ) → C j < a

/-- The two tails are literally the same positioned lists. -/
def SameTail {r r' : ℕ} (m : ℕ) (I C : Fin r → ℤ) (I' C' : Fin r' → ℤ) : Prop :=
  ∀ (i : ℕ) (hi : i < r) (hi' : i < r'), i < m → I ⟨i, hi⟩ = I' ⟨i, hi'⟩ ∧ C ⟨i, hi⟩ = C' ⟨i, hi'⟩

theorem TailBlock.sep {r : ℕ} {N : ℤ} {a : ℕ} {I C : Fin r → ℤ} {m : ℕ}
    (h : TailBlock N a I C m) : SeparatedAt I C m :=
  fun i j hj hi => lt_of_lt_of_le (h.pre_rows i hi) (h.tail_cols j hj)

/-- **The upper coframes of the two parents agree modulo `z^{C+1}`** (`hi:tail-block`): the
terminal solve on the tail is independent of the prefix blocks and of the incoming block. -/
theorem tail_srcL_truncEq {r r' m Cc : ℕ} {N : ℤ} {a : ℕ} {I C : Fin r → ℤ}
    {I' C' : Fin r' → ℤ} (h : TailBlock N a I C m) (h' : TailBlock N a I' C' m)
    (hsame : SameTail m I C I' C') (hCa : (a : ℤ) + Cc = N) :
    TruncEq (Cc + 1) (srcL I C N) (srcL I' C' N) := by
  refine srcL_truncEq_common_prefix (m := m) h.anti_I h.anti_C h.le h.top h'.anti_I h'.anti_C
    h'.le h'.top h.m_le h'.m_le (fun i hi => ?_) h.sep h'.sep (fun i hi => ?_) (fun i hi => ?_)
  · have := h.m_le
    have := h'.m_le
    obtain ⟨e1, e2⟩ := hsame i (by omega) (by omega) hi
    exact ⟨by rw [e2], by rw [e1]⟩
  · have := h.pre_rows i hi
    omega
  · have := h'.pre_rows i hi
    omega

/-- The common coefficients of the gradient product below the span, from equal normalized wholes. -/
theorem srcF_eq_product_truncEq {r r' : ℕ} {N : ℤ} {I C : Fin r → ℤ} {I' C' : Fin r' → ℤ}
    (hI : StrictAnti I) (hC : StrictAnti C) (hle : ∀ i, C i ≤ I i) (hpos : ∀ j, 0 < C j)
    (htop : ∀ i, I i < N)
    (hI' : StrictAnti I') (hC' : StrictAnti C') (hle' : ∀ i, C' i ≤ I' i)
    (hpos' : ∀ j, 0 < C' j) (htop' : ∀ i, I' i < N)
    (hF : srcF I C N = srcF I' C' N) {q : ℕ} (hq : (q : ℤ) ≤ N) :
    TruncEq q (srcR I C * srcL I C N) (srcR I' C' * srcL I' C' N) := by
  intro t ht
  have hN : (0 : ℤ) < N - t := by omega
  let m : ℕ+ := ⟨(N - t).toNat, by omega⟩
  have hm : ((m : ℕ) : ℤ) = N - t := by
    change (((N - t).toNat : ℕ) : ℤ) = N - t
    omega
  have e1 := gradient_product I C N (jt_det_ne_zero hI hC hle) (fun j => (hpos j).le)
    (fun i => (htop i).le) m (by omega)
  have e2 := gradient_product I' C' N (jt_det_ne_zero hI' hC' hle') (fun j => (hpos' j).le)
    (fun i => (htop' i).le) m (by omega)
  have ht' : (N - ((m : ℕ) : ℤ)).toNat = t := by omega
  rw [← ht'] at *
  rw [← e1, ← e2, hF]

/-- **The lower coframes of the two parents agree modulo `z^{C+1}`** (`hi:tail-horizon`).  The
original gradient product, which holds because the wholes are equal, and the agreement of
`L` modulo `z^{C+1}` give the agreement of `R` there, since `L` has constant term one. -/
theorem tail_srcR_truncEq {r r' m Cc : ℕ} {N : ℤ} {a : ℕ} {I C : Fin r → ℤ}
    {I' C' : Fin r' → ℤ} (h : TailBlock N a I C m) (h' : TailBlock N a I' C' m)
    (hsame : SameTail m I C I' C') (hCa : (a : ℤ) + Cc = N)
    (hF : srcF I C N = srcF I' C' N) (ha : 1 ≤ a) :
    TruncEq (Cc + 1) (srcR I C) (srcR I' C') := by
  have hL := tail_srcL_truncEq h h' hsame hCa
  have hprod := srcF_eq_product_truncEq h.anti_I h.anti_C h.le h.pos h.top h'.anti_I h'.anti_C
    h'.le h'.pos h'.top hF (q := Cc + 1) (by omega)
  have hL0 : (srcL I C N).coeff 0 = 1 := by
    unfold srcL
    rw [Polynomial.coeff_sub, Polynomial.coeff_one_zero, Polynomial.finsetSum_coeff,
      Finset.sum_eq_zero, sub_zero]
    intro j _
    have := h.top j
    have hne : ¬ (0 = (N - I j).toNat) := by omega
    simp [Polynomial.coeff_X_pow, hne]
  -- R L = R' L' = R' L  (mod z^{C+1}), then cancel L
  have h1 : ∀ k < Cc + 1, (srcL I C N * srcR I C).coeff k = (srcL I C N * srcR I' C').coeff k := by
    intro k hk
    have e1 := hprod k hk
    have e2 : ((srcR I' C') * (srcL I' C' N)).coeff k = ((srcR I' C') * (srcL I C N)).coeff k :=
      TruncEq.mul (fun t _ => rfl) (hL.symm) k hk
    rw [mul_comm (srcL I C N) (srcR I C), mul_comm (srcL I C N) (srcR I' C')]
    exact e1.trans e2
  exact Faithful.cancel_coframe hL0 (Cc + 1) h1

/-- **The lower coframe of each parent below the cut is that of its prefix forest.** -/
theorem tail_srcR_prefix_truncEq {r m : ℕ} {N : ℤ} {a : ℕ} {I C : Fin r → ℤ}
    (h : TailBlock N a I C m) (ha : 1 ≤ a) :
    TruncEq a (srcR I C) (srcR (I ∘ tailIdx r m h.m_le) (C ∘ tailIdx r m h.m_le)) := by
  refine (srcR_truncEq_tail h.anti_I h.anti_C h.le h.pos h.m_le h.sep (q := a) ha
    (fun j => ?_)).1
  constructor
  · intro hj
    by_contra hlt
    have := h.tail_cols j (by omega)
    omega
  · intro hj
    exact h.pre_cols j hj

end SkewRestorationBash
